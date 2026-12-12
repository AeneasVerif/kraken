/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Perceus.LowerSoundMutCore
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap

/-!
# Declaration, Module, Recursive-SCC, and Tier-H/Tier-P Bridge Soundness (`LowerSoundMut`)

Builds on `LowerSoundMutCore` (`inFirstOrderMutFragment`, `HWpMut`, `lowerCodeMut_sound`) to prove:
1. **Declaration lowering soundness**: `lowerDeclMut_sound_spec`, `lowerDeclMut_sound`,
   `lowerDeclMut_sound_loop`.
2. **Whole-module & recursive-SCC lowering soundness**:
   - `lowerModuleMut_moduleOk` & `lowerModuleMut_moduleOk_idx` (acyclic `ModuleOk`),
   - `lowerModuleMut_moduleSccOk` & `lowerModuleMut_semScc` (mutually-recursive `ModuleSccOk` /
     fixed-point `Env.semScc`).
3. **Bridges from `Sem.H` and `Sem.Perceus`**:
   - `hwp_to_hwpMut_of_osetOnly`, `hModuleOk_to_hModuleMutOk_of_osetOnly`,
     `hModuleOkIdx_to_hModuleMutOkIdx_of_osetOnly` (unconditional for `.isShared` + `.oset`),
   - `hwp_to_hwpMut_of_objsWf`, `hModuleOk_hOfP_to_hModuleMutOk`,
     `hModuleOkIdx_hOfPIdx_to_hModuleMutOkIdx` (full `.isShared` + `.oset`/`.uset`/`.sset`/
     `.setTag`/`.del` via `hOfP` / `hOfPIdx` heap-well-formedness invariants),
   - `hOfP_retTyped`, `hOfPIdx_retTyped` (automatic `HEnv.RetTyped` discharge for `hOfP`/`hOfPIdx`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Perceus

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open Std.ExtHashMap

/-- Index of `fn` by name in `xs` (used for `rtC0CoreMod` prefix indexing in `ModuleSccOk`). -/
private def posFnMut (xs : List Fn) (fn : Fn) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => if x.name == fn.name then 0 else 1 + posFnMut rest fn

/-- Heap-object well-formedness preservation predicate on Tier-H call environments `Δ`. -/
private def HEnvPreservesObjsWf (decls : List LcDecl) (Δ : HEnv) : Prop :=
  ∀ f, (decls.find? (·.name == f)).isSome = true →
    ∀ ws σ P E, (∀ o ∈ σ.objs, o.Wf) → Δ f ws σ P E →
      Δ f ws σ (fun r σ' => (∀ o ∈ σ'.objs, o.Wf) ∧ P r σ') E

/-! ## 1. `lowerModule`, Declaration, `ModuleOk`, and `semScc` Soundness -/

mutual
private theorem codeMut_no_closures_and_lits {decls : List LcDecl} :
    ∀ {jps : List (Nat × List LcTy)} (c : LcCode),
      c.inFirstOrderMut decls jps = true →
      c.refs.2.1 = [] ∧ c.refs.2.2 = 0 ∧ c.lits = ([], [])
  | _, .let_ _ _ v k, h => by
    dsimp only [LcCode.inFirstOrderMut] at h; rw [Bool.and_eq_true] at h
    obtain ⟨ihP, ihA, ihL⟩ := codeMut_no_closures_and_lits k h.2
    cases v with
    | isShared _ =>
      dsimp only [LcCode.refs, LcCode.lits]
      rw [ihP, ihA, ihL]; exact ⟨rfl, rfl, rfl⟩
    | pap _ _ | ap _ _ => cases h.1
    | lit l =>
      cases l with
      | nat n =>
        dsimp only [LcVal.inFirstOrderMut, LcVal.inFirstOrder] at h
        have hlt : n < 2 ^ 63 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h.1).1
        dsimp only [LcCode.refs, LcCode.lits]
        rw [ihP, ihA, ihL, ite_eq_left hlt]
        exact ⟨rfl, rfl, rfl⟩
      | scalar _ =>
        dsimp only [LcCode.refs, LcCode.lits]
        rw [ihP, ihA, ihL]; exact ⟨rfl, rfl, rfl⟩
      | str _ => cases h.1
    | erased | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | reset _ _ | reuse _ _ _ _ | box _ _ | unbox _ =>
      dsimp only [LcCode.refs, LcCode.lits]
      rw [ihP, ihA, ihL]; exact ⟨rfl, rfl, rfl⟩
  | _, .jp _ _ b k, h => by
    dsimp only [LcCode.inFirstOrderMut] at h; rw [Bool.and_eq_true] at h
    obtain ⟨p1, a1, l1⟩ := codeMut_no_closures_and_lits b h.1
    obtain ⟨p2, a2, l2⟩ := codeMut_no_closures_and_lits k h.2
    dsimp only [LcCode.refs, LcCode.lits]
    rw [p1, a1, l1, p2, a2, l2]; exact ⟨rfl, rfl, rfl⟩
  | _, .cases _ alts, h => altsMut_no_closures_and_lits alts h
  | _, .jmp _ _, _ | _, .ret _, _ | _, .unreach, _ => ⟨rfl, rfl, rfl⟩
  | _, .oset _ _ _ k, h | _, .uset _ _ _ k, h | _, .inc _ _ _ k, h
  | _, .dec _ _ _ k, h | _, .del _ k, h => by
    dsimp only [LcCode.inFirstOrderMut] at h
    dsimp only [LcCode.refs, LcCode.lits]
    exact codeMut_no_closures_and_lits k h
  | _, .sset _ _ _ _ _ k, h => by
    dsimp only [LcCode.inFirstOrderMut] at h; rw [Bool.and_eq_true] at h
    dsimp only [LcCode.refs, LcCode.lits]
    exact codeMut_no_closures_and_lits k h.2
  | _, .setTag _ _ k, h => by
    dsimp only [LcCode.inFirstOrderMut] at h; rw [Bool.and_eq_true] at h
    dsimp only [LcCode.refs, LcCode.lits]
    exact codeMut_no_closures_and_lits k h.2

private theorem altsMut_no_closures_and_lits {decls : List LcDecl} :
    ∀ {jps : List (Nat × List LcTy)} (alts : List (LcPat × LcCode)),
      LcAlts.inFirstOrderMut decls jps alts = true →
      (LcCode.altsRefs alts).2.1 = [] ∧ (LcCode.altsRefs alts).2.2 = 0 ∧
        LcCode.altsLits alts = ([], [])
  | _, [], _ => ⟨rfl, rfl, rfl⟩
  | _, (_, b) :: rest, h => by
    dsimp only [LcAlts.inFirstOrderMut] at h; simp only [Bool.and_eq_true] at h
    obtain ⟨p1, a1, l1⟩ := codeMut_no_closures_and_lits b h.1.2
    obtain ⟨p2, a2, l2⟩ := altsMut_no_closures_and_lits rest h.2
    dsimp only [LcCode.altsRefs, LcCode.altsLits]
    rw [p1, a1, l1, p2, a2, l2]; exact ⟨rfl, rfl, rfl⟩
end

private theorem lowerModule_firstOrderMut_decls {m : LcModule} {tfs : List Frontend.C0.TFlatFn}
    (hfrag : m.inFirstOrderMutFragment = true) (hlow : lowerModule m = .ok tfs) :
    m.decls.mapM (lowerDecl (firstOrderLEnv m)) = .ok tfs := by
  simp only [LcModule.inFirstOrderMutFragment, Bool.and_eq_true, List.all_eq_true] at hfrag
  have hall : ∀ d ∈ m.decls,
      d.body.refs.2.1 = [] ∧ d.body.refs.2.2 = 0 ∧ d.body.lits = ([], []) := by
    intro d hd
    have hdi := hfrag.2 d hd
    simp only [LcDecl.inFirstOrderMut, Bool.and_eq_true] at hdi
    exact codeMut_no_closures_and_lits d.body hdi.2
  have hpap : m.papTargets = [] := by
    unfold LcModule.papTargets
    have hflat : (m.decls.flatMap fun d => d.body.refs.2.1) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
        obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hs
        rw [(hall d hd).1] at hm; cases hm
    simp [hflat, dedupStr]
  have hmax : m.maxAp = 0 := by
    unfold LcModule.maxAp
    suffices hgo : ∀ (ds : List LcDecl), (∀ d ∈ ds, d.body.refs.2.2 = 0) →
        ds.foldl (fun a d => Nat.max a d.body.refs.2.2) 0 = 0 from
      hgo m.decls fun d hd => (hall d hd).2.1
    intro ds hds
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      simp only [List.foldl_cons, hds d List.mem_cons_self, Nat.max_self]
      exact ih fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')
  have hconsts : (m.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    have hdi := hfrag.2 d hd
    simp only [LcDecl.inFirstOrderMut, Bool.and_eq_true, Bool.not_eq_true'] at hdi
    simpa using hdi.1.1.2
  have hlits1 : (m.decls.map (·.body.lits)).flatMap (·.1) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
      obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp hs
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      rw [(hall d hd).2.2] at hmem; cases hmem
  have hlits2 : (m.decls.map (·.body.lits)).flatMap (·.2) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun n hn => by
      obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp hn
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      rw [(hall d hd).2.2] at hmem; cases hmem
  have hclo : m.cloTargets = .ok [] := by
    simp [LcModule.cloTargets, hpap, Pure.pure, Except.pure]
  unfold lowerModule at hlow
  rw [hclo] at hlow
  simp only [Bind.bind, Except.bind, hconsts, hlits1, hlits2, hpap, hmax, dedupStr, dedupNat,
    List.zip_nil_left, List.foldl_nil, List.length_nil, List.isEmpty_nil, List.range_zero,
    List.mapM_nil, List.append_nil, ↓reduceIte, Pure.pure, Except.pure] at hlow
  have h0lt : ¬(0 + 0 + 0 > rtMaxGlobalSlots) := by decide
  rw [ite_eq_right h0lt] at hlow
  unfold firstOrderLEnv
  cases hmap : m.decls.mapM (lowerDecl
      { decls := m.decls.foldl (fun s d => (d.name, d) :: s) []
        funIds := [], globals := [], strLits := [], bigNatLits := [] }) with
  | error _ => rw [hmap] at hlow; cases hlow
  | ok fns =>
    rw [hmap] at hlow
    dsimp only at hlow
    split at hlow
    · cases hlow
    · cases hlow; rfl

private theorem withParams_run_mut (tys : List Ty) (k : LArg → List LArg → LM LExpr)
    {ps : List Frontend.C0.LVar} {body : LExpr} {nEnd : Nat}
    (h : (withParams tys k).run 1 = .ok ((ps, body), nEnd)) :
    let rtV : Frontend.C0.LVar := { id := 1, name := "", ty := i64 }
    let regVs : List Frontend.C0.LVar := mkFreshVars (tys.take regArgs) 2
    ps = rtV :: regVs ∧
    (loadExtras (vArg rtV) 0 (tys.drop regArgs) fun extras =>
      k (vArg rtV) (regVs.map vArg ++ extras)).run (2 + (tys.take regArgs).length) =
      .ok (body, nEnd) := by
  unfold withParams at h
  simp only [lm_bind_run, freshVar_run, mapM_freshVar_run, lm_pure_run,
    Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rtV, n1, ⟨rfl, rfl⟩, regVs, n2, ⟨rfl, rfl⟩, body0, n3, hle, ⟨rfl, rfl⟩, rfl⟩
  exact ⟨rfl, hle⟩

private theorem paramsMatch_of_wordsOfTup_mut :
    ∀ {ps : List LcParam} (xs : Tup Val (ps.map (·.ty.toTTy))),
      paramsMatch ps (wordsOfTup xs)
  | [], () => trivial
  | _ :: _, (_, xs) => ⟨rfl, paramsMatch_of_wordsOfTup_mut xs⟩

private theorem evalArgs_cons_eq_some_mut {ρ : Frontend.C0.VEnv} {t : Ty} {ts : List Ty}
    {a : LArg} {as : List LArg} {x : Val t} {xs : Tup Val ts}
    (h : evalArgs ρ (t :: ts) (a :: as) = some (x, xs)) :
    LArg.eval ρ t a = some x ∧ evalArgs ρ ts as = some xs := by
  unfold evalArgs at h
  cases ha : LArg.eval ρ t a with
  | none => rw [ha] at h; cases h
  | some v =>
    cases has : evalArgs ρ ts as with
    | none => rw [ha, has] at h; cases h
    | some vs => rw [ha, has] at h; cases h; exact ⟨rfl, rfl⟩

private theorem evalArgs_append_mut {ρ : Frontend.C0.VEnv} :
    ∀ {ts₁ ts₂ : List Ty} {as₁ as₂ : List LArg}
      {xs₁ : Tup Val ts₁} {xs₂ : Tup Val ts₂},
      evalArgs ρ ts₁ as₁ = some xs₁ → evalArgs ρ ts₂ as₂ = some xs₂ →
      ∃ xs : Tup Val (ts₁ ++ ts₂),
        evalArgs ρ (ts₁ ++ ts₂) (as₁ ++ as₂) = some xs ∧
        wordsOfTup xs = wordsOfTup xs₁ ++ wordsOfTup xs₂
  | [], _, [], _, (), xs₂, _, h2 => ⟨xs₂, h2, rfl⟩
  | [], _, _ :: _, _, _, _, h1, _ => by cases h1
  | _ :: _, _, [], _, _, _, h1, _ => by cases h1
  | t :: ts₁, ts₂, a :: as₁, as₂, (x, xs₁), xs₂, h1, h2 => by
    obtain ⟨ha, has⟩ := evalArgs_cons_eq_some_mut h1
    obtain ⟨xs, hev, hws⟩ := evalArgs_append_mut has h2
    exact ⟨(x, xs), by simp [List.cons_append, evalArgs, ha, hev], by simp [wordsOfTup, hws]⟩

private theorem varRel_bindAll_of_evalArgs_mut :
    ∀ {ps : List LcParam} {as : List LArg} {xs : Tup Val (ps.map (·.ty.toTTy))}
      {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv},
      VarRel c ρH ρL → evalArgs ρL (ps.map (·.ty.toTTy)) as = some xs →
      VarRel (c.bindAll ps as) (ρH.bindAll ps (wordsOfTup xs)) ρL
  | [], [], (), _, _, _, hvr, _ => hvr
  | [], _ :: _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | p :: ps, a :: as, (x, xs), c, ρH, ρL, hvr, h => by
    obtain ⟨ha, has⟩ := evalArgs_cons_eq_some_mut (t := p.ty.toTTy) (ts := ps.map (·.ty.toTTy)) h
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons, HValEnv.bindAll, wordsOfTup]
    exact varRel_bindAll_of_evalArgs_mut
      (hvr.bind_lcVar (x := p.id) (a := a) (ty := p.ty) (w := ⟨p.ty.toTTy, x⟩) rfl ha) has

private theorem evalArgs_cast_mut {ρ : Frontend.C0.VEnv} {ts₁ ts₂ : List Ty} (h : ts₁ = ts₂)
    {as : List LArg} {xs : Tup Val ts₁} (he : evalArgs ρ ts₁ as = some xs) :
    evalArgs ρ ts₂ as = some (h ▸ xs) := by
  cases h; exact he

private theorem wordsOfTup_cast_mut {ts₁ ts₂ : List Ty} (h : ts₁ = ts₂) (xs : Tup Val ts₁) :
    wordsOfTup (h ▸ xs) = wordsOfTup xs := by
  cases h; rfl

private theorem lexpr_wp_cast_rs_mut {Γ : Env} {rs₁ rs₂ : List Ty} (h : rs₁ = rs₂)
    {Q : Post rs₂} {X : XPost} {e : LExpr} {ρ : Frontend.C0.VEnv} {J : JEnv} {m : Mem 64}
    (hw : LExpr.wp Γ (h.symm ▸ Q) X e ρ J m) : LExpr.wp Γ Q X e ρ J m := by
  cases h; exact hw

private theorem hpostRel_cast_mut {rt : BitVec 64} {t₁ t₂ : LcTy} (h : t₁ = t₂)
    {R : Mem 64 → Prop} {QH : HPost} {QT : Post [t₂.toTTy]}
    (hp : HPostRel rt t₂ R QH QT) :
    HPostRel rt t₁ R QH ((congrArg (fun t => [t.toTTy]) h).symm ▸ QT) := by
  cases h; exact hp

private theorem hwpMut_cast_retTy {Δ : HEnv} {rt : BitVec 64} {t₁ t₂ : LcTy} (h : t₁ = t₂)
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {code : LcCode} {σ : HState}
    (hw : HWpMut Δ rt t₂ J ρ Q X code σ) : HWpMut Δ rt t₁ J ρ Q X code σ := by
  cases h; exact hw

private theorem withParams_decl_mut_bridge {env : LEnv} {d : LcDecl} {fn : Frontend.C0.TFlatFn}
    (hlow : lowerDecl env d = .ok fn)
    {Γ : Env} {S : HSpec}
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {m : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hspec : liftDeclSpec S d.params d.retTy xs m Q X)
    (hbody : ∀ (rt : BitVec 64) (σ : HState) (R : Mem 64 → Prop)
      (pargs : List LArg) (n2 n3 : Nat) (e : LExpr) (ρL : Frontend.C0.VEnv)
      (allXs : Tup Val (d.params.map (·.ty.toTTy))),
      HInv rt σ → (σ.mem rt ⋆ R) m →
      S (wordsOfTup allXs) σ
        (fun r σ' =>
          ∃ h : r.1 = d.retTy.toTTy, ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m')
        (fun c σ' =>
          ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m') →
      argIdsBelow (vArg { id := 1, name := "", ty := i64 }) n2 →
      LArg.eval ρL i64 (vArg { id := 1, name := "", ty := i64 }) = some rt →
      (∀ a ∈ pargs, argIdsBelow a n2) →
      evalArgs ρL (d.params.map (·.ty.toTTy)) pargs = some allXs →
      (if hasSelfTail d.name d.params.length d.body then
        do
          let lbl ← fresh
          let lvs ← (d.params.map (·.ty.toTTy)).mapM freshVar
          let c0 : LCtx :=
            { fn := d.name, rt := vArg { id := 1, name := "", ty := i64 },
              retTy := d.retTy, params := d.params.map (·.ty) }
          let b ← lowerCode env ({ c0 with loop? := some lbl }.bindAll d.params (lvs.map vArg))
            d.body
          pure (.group [(lbl, lvs, b)] (.jump lbl (d.params.map (·.ty.toTTy)) pargs))
       else
        let c0 : LCtx :=
          { fn := d.name, rt := vArg { id := 1, name := "", ty := i64 },
            retTy := d.retTy, params := d.params.map (·.ty) }
        lowerCode env (c0.bindAll d.params pargs) d.body).run n2 = .ok (e, n3) →
      LExpr.wp Γ Q X e ρL JEnv.empty m) :
    ∀ (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs)
      (hr : fn.toFn.rs = [d.retTy.toTTy]),
      Func.wp Γ fn.toFn.body (ha.symm ▸ xs) m (hr.symm ▸ Q) X := by
  intro ha hr
  unfold lowerDecl at hlow
  simp only [Bind.bind, Except.bind] at hlow
  split at hlow
  · cases hlow
  · rename_i res hact
    rcases res with ⟨⟨ps, body⟩, nEnd⟩
    obtain ⟨_, haFin, hrFin, hwpFin⟩ := finishFn_wp_of_lExpr hlow
    obtain ⟨rfl, hle⟩ := withParams_run_mut _ _ hact
    let tys := d.params.map (·.ty.toTTy)
    let rtV : Frontend.C0.LVar := { id := 1, name := "", ty := i64 }
    let regVs : List Frontend.C0.LVar := mkFreshVars (tys.take regArgs) 2
    let n1 : Nat := 2 + (tys.take regArgs).length
    have hpsMap : (rtV :: regVs).map (·.ty) = i64 :: tys.take regArgs := by
      simp [rtV, regVs, mkFreshVars_map_ty]
    have hcast : haFin ▸ (ha.symm ▸ xs) = hpsMap.symm ▸ xs := by
      cases fn; dsimp only [Frontend.C0.TFlatFn.toFn] at ha haFin ⊢
      subst ha; have : haFin = hpsMap.symm := rfl; rw [this]
    have hQeq : (hrFin ▸ (hr.symm ▸ Q)) = Q := by
      cases fn; dsimp only [Frontend.C0.TFlatFn.toFn] at hr hrFin ⊢; subst hr; rfl
    refine hwpFin Γ (ha.symm ▸ xs) m (hr.symm ▸ Q) X ?_
    rw [hcast, hQeq]
    rcases xs with ⟨rt, regXs⟩
    rcases hspec with ⟨σ, R, hspLen, hinv, hm, hS⟩
    have hbindEq : Frontend.C0.VEnv.empty.bind (rtV :: regVs) ((rtV :: regVs).map (·.ty))
        (hpsMap.symm ▸ ((rt, regXs) : Tup Val (i64 :: tys.take regArgs))) =
        (Frontend.C0.VEnv.empty.set 1 i64 rt).bind regVs (tys.take regArgs) regXs := by
      have haux : ∀ (ts : List Ty) (hts : regVs.map (·.ty) = ts) (rxs : Tup Val ts)
          (hh : (rtV :: regVs).map (·.ty) = i64 :: ts),
          Frontend.C0.VEnv.empty.bind (rtV :: regVs) ((rtV :: regVs).map (·.ty))
            (hh.symm ▸ ((rt, rxs) : Tup Val (i64 :: ts))) =
            (Frontend.C0.VEnv.empty.set 1 i64 rt).bind regVs ts rxs := by
        intro ts hts rxs hh; subst hts; rfl
      exact haux (tys.take regArgs) (mkFreshVars_map_ty _ _) regXs hpsMap
    rw [hbindEq]
    let ρ0 := (Frontend.C0.VEnv.empty.set 1 i64 rt).bind regVs (tys.take regArgs) regXs
    have hrtEv0 : LArg.eval ρ0 i64 (vArg rtV) = some rt := by
      dsimp only [ρ0, regVs]
      rw [LArg.eval_bind_mkFreshVars_lt (a := vArg rtV) (n := 2)
        (by dsimp [rtV, argIdsBelow, vArg]; omega) regXs]
      exact LArg.eval_vArg_set_self Frontend.C0.VEnv.empty rtV rt
    have hregEv0 : evalArgs ρ0 (tys.take regArgs) (regVs.map vArg) = some regXs :=
      evalArgs_bind_mkFreshVars (tys.take regArgs) 2 (Frontend.C0.VEnv.empty.set 1 i64 rt) regXs
    have hdropMap : tys.drop regArgs =
        ((d.params.drop regArgs).map (·.ty)).map LcTy.toTTy := by
      simp [tys, List.map_drop, List.map_map, Function.comp_def]
    have hspLen' : 0 + ((d.params.drop regArgs).map (·.ty)).length ≤ σ.st.extraArgs.length := by
      simpa [tys, List.length_drop, List.length_map] using hspLen
    rw [hdropMap] at hle
    refine loadExtras_wp hm 0 ((d.params.drop regArgs).map (·.ty)) _ n1 nEnd body ρ0
      JEnv.empty hle (by dsimp [rtV, n1, argIdsBelow, vArg]; omega) hrtEv0 hspLen' ?_
    intro extras ek ρ2 nk hnk hrunBody _ hexLt hpres2 ⟨spXs, hspEv, hspWords⟩
    have hrtEv2 : LArg.eval ρ2 i64 (vArg rtV) = some rt := by
      rw [hpres2 (vArg rtV) i64 (by dsimp [rtV, n1, argIdsBelow, vArg]; omega)]; exact hrtEv0
    have hregLt1 : ∀ a ∈ regVs.map vArg, argIdsBelow a n1 := mkFreshVars_vArg_ltBound
    have hregEv2 : evalArgs ρ2 (tys.take regArgs) (regVs.map vArg) = some regXs := by
      have hcongr : ∀ {ts' : List Ty} {as' : List LArg},
          (∀ a ∈ as', argIdsBelow a n1) → evalArgs ρ2 ts' as' = evalArgs ρ0 ts' as' := by
        intro ts' as' has'
        induction ts' generalizing as' with
        | nil => cases as' <;> rfl
        | cons _ _ ih =>
          cases as' with
          | nil => rfl
          | cons a' as'' =>
            simp only [evalArgs, hpres2 a' _ (has' a' List.mem_cons_self),
              ih (fun b hb => has' b (List.mem_cons_of_mem _ hb))]
      rw [hcongr hregLt1]; exact hregEv0
    have hspEv' : evalArgs ρ2 (tys.drop regArgs) extras = some (hdropMap.symm ▸ spXs) :=
      evalArgs_cast_mut hdropMap.symm hspEv
    obtain ⟨allXsRaw, hallEvRaw, hallWordsRaw⟩ := evalArgs_append_mut hregEv2 hspEv'
    have hsplit : tys.take regArgs ++ tys.drop regArgs = tys := List.take_append_drop regArgs tys
    let allXs : Tup Val tys := hsplit ▸ allXsRaw
    have hallEv : evalArgs ρ2 tys (regVs.map vArg ++ extras) = some allXs :=
      evalArgs_cast_mut hsplit hallEvRaw
    have hallWords : wordsOfTup allXs =
        wordsOfTup regXs ++ spilledWords σ.st.extraArgs (tys.drop regArgs) := by
      rw [wordsOfTup_cast_mut hsplit allXsRaw, hallWordsRaw,
        wordsOfTup_cast_mut hdropMap.symm spXs, hspWords]
      simp [hdropMap]
    have hpargsLt : ∀ a ∈ regVs.map vArg ++ extras, argIdsBelow a nk := by
      intro a ha
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact argIdsBelow_mono hnk (hregLt1 a ha1)
      · exact hexLt a ha2
    rw [← hallWords] at hS
    exact hbody rt σ R (regVs.map vArg ++ extras) nk nEnd ek ρ2 allXs hinv hm hS
      (by dsimp [rtV, argIdsBelow, vArg]; omega) hrtEv2 hpargsLt hallEv hrunBody

private theorem func_wp_cast_roundtrip_mut {Γ : Env} {as1 as2 rs1 rs2 : List Ty}
    (ha : as1 = as2) (hr : rs1 = rs2) {body : Func as1 rs1}
    {xs : Tup Val as1} {mem : Mem 64} {Q : Post rs1} {X : XPost}
    (hwp : Func.wp Γ body (ha.symm ▸ (ha ▸ xs)) mem (hr.symm ▸ (hr ▸ Q)) X) :
    Func.wp Γ body xs mem Q X := by
  subst ha; subst hr; exact hwp

/-- Spec-parametric declaration lowering soundness for non-self-tail FBIP functions. -/
private theorem lowerDeclMut_sound_spec {m : LcModule} {d : LcDecl} {fn : Frontend.C0.TFlatFn}
    {Δ : HEnv} {Γ : Env} {S : HSpec}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hΓ : HCallEnvOk m Δ Γ)
    (hret : HEnv.RetTyped m Δ)
    (hd : d.inFirstOrderMut m.decls = true)
    (hnoLoop : hasSelfTail d.name d.params.length d.body = false)
    (hlow : lowerDecl (firstOrderLEnv m) d = .ok fn)
    (hbody : ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as → S as σ Q' X' →
      HWpMut Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hs : liftDeclSpec S d.params d.retTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs) :=
      (lowerDecl_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDecl_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X := by
  refine withParams_decl_mut_bridge hlow hs ?_ ha hr
  intro rt σ R pargs n2 n3 e ρL allXs hinv hm hSrun hrtLt hrtEv hpargsLt hallEv hrun
  simp only [hnoLoop, Bool.false_eq_true, ↓reduceIte] at hrun
  let rtArg : LArg := vArg { id := 1, name := "", ty := i64 }
  let c0 : LCtx := { fn := d.name, rt := rtArg, retTy := d.retTy, params := d.params.map (·.ty) }
  let QH : HPost := fun r σ' =>
    ∃ h : r.1 = d.retTy.toTTy, ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m'
  let XH : HXPost := fun c σ' =>
    ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m'
  have hpm : paramsMatch d.params (wordsOfTup allXs) := paramsMatch_of_wordsOfTup_mut allXs
  have hwpH := hbody rt (wordsOfTup allXs) σ QH XH hinv hpm hSrun
  have hc0Ids : ctxIdsBelow c0 n2 :=
    ⟨hrtLt, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  obtain ⟨hJps, hLoop, _, _, hRetEq, hRtEq⟩ := bindAll_fields_mut d.params pargs c0
  have hQRel0 : HPostRel rt d.retTy R QH Q := fun r σ' ⟨h0, hk⟩ h m' hinv' hm' => by
    have : h = h0 := rfl; exact hk m' hinv' hm'
  have hinvSim : HSimInv Δ rt R (c0.bindAll d.params pargs) n2 QH XH
      ((congrArg (fun t => [t.toTTy]) hRetEq).symm ▸ Q) X
      HJEnv.empty (HValEnv.empty.bindAll d.params (wordsOfTup allXs)) ρL JEnv.empty :=
    { idsOk := ctxIdsBelow_bindAll hc0Ids hpargsLt
      rtOk := by rw [hRtEq]; exact hrtEv
      varRel := varRel_bindAll_of_evalArgs_mut (VarRel.empty c0 ρL) hallEv
      jpRel := JpRel.empty rt R _ hJps HJEnv.empty JEnv.empty
      loopRel := LoopRel.none Δ rt R _ hLoop QH XH JEnv.empty
      postRel := hpostRel_cast_mut hRetEq hQRel0
      xpostRel := fun code σ' hx m' hm' => hx m' hm' }
  simp only [LcDecl.inFirstOrderMut, Bool.and_eq_true] at hd
  have hdFrag' : d.body.inFirstOrderMut m.decls
      ((c0.bindAll d.params pargs).jps.map fun p => (p.1, p.2.2)) = true := by
    rw [hJps]; exact hd.2
  exact lexpr_wp_cast_rs_mut (congrArg (fun t => [t.toTTy]) hRetEq)
    (lowerCodeMut_sound hfrag Δ Γ rt R (c0.bindAll d.params pargs) n2 n3 d.body e
      QH XH ((congrArg (fun t => [t.toTTy]) hRetEq).symm ▸ Q) X
      HJEnv.empty (HValEnv.empty.bindAll d.params (wordsOfTup allXs)) ρL JEnv.empty σ mem
      hΓ hret hdFrag' hrun hinvSim (fun _ hlbl => by rw [hLoop] at hlbl; cases hlbl)
      hinv hm (hwpMut_cast_retTy hRetEq hwpH))

/-- Per-declaration lowering soundness for non-self-tail FBIP functions. -/
public theorem lowerDeclMut_sound {m : LcModule} {d : LcDecl} {fn : Frontend.C0.TFlatFn}
    {Δ : HEnv} {Γ : Env}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hΓ : HCallEnvOk m Δ Γ)
    (hret : HEnv.RetTyped m Δ)
    (hd : d.inFirstOrderMut m.decls = true)
    (hnoLoop : hasSelfTail d.name d.params.length d.body = false)
    (hlow : lowerDecl (firstOrderLEnv m) d = .ok fn)
    (hbody : ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as → Δ d.name as σ Q' X' →
      HWpMut Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hs : liftDeclSpec (Δ d.name) d.params d.retTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs) :=
      (lowerDecl_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDecl_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X :=
  lowerDeclMut_sound_spec hfrag hΓ hret hd hnoLoop hlow hbody hs ha hr

/-- Declaration lowering soundness for self-tail loop FBIP functions. -/
public theorem lowerDeclMut_sound_loop {m : LcModule} {d : LcDecl} {fn : Frontend.C0.TFlatFn}
    {Δ : Nat → HEnv} {Γ : Env} {k : Nat}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hrt : Env.le rtCoreCallEnv Γ)
    (hΓ : ∀ j, j < k → HCallEnvOk m (Δ j) Γ)
    (hret : ∀ j, j < k → HEnv.RetTyped m (Δ j))
    (hd : d.inFirstOrderMut m.decls = true)
    (hmFind : m.decls.find? (·.name == d.name) = some d)
    (hTail : hasSelfTail d.name d.params.length d.body = true)
    (hlow : lowerDecl (firstOrderLEnv m) d = .ok fn)
    (hstep : ∀ j, j ≤ k → ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as →
      Δ j d.name as σ Q' X' →
      HWpMut (match j with | 0 => HEnv.bot | j' + 1 => Δ j')
        rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hs : liftDeclSpec (Δ k d.name) d.params d.retTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs) :=
      (lowerDecl_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDecl_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X := by
  refine withParams_decl_mut_bridge hlow hs ?_ ha hr
  intro rt σ0 R pargs n2 n3 e ρL initXs hinv0 hm0 hS0 hrtLt hrtEv hpargsLt hallEv hrun
  simp only [hTail, ↓reduceIte, lm_bind_run, fresh_run, mapM_freshVar_run,
    lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
  let tys := d.params.map (·.ty.toTTy)
  let rtArg : LArg := vArg { id := 1, name := "", ty := i64 }
  let c0 : LCtx := { fn := d.name, rt := rtArg, retTy := d.retTy, params := d.params.map (·.ty) }
  let lvsV : List Frontend.C0.LVar := mkFreshVars tys (n2 + 1)
  let cLoop : LCtx := ({ c0 with loop? := some n2 }).bindAll d.params (lvsV.map vArg)
  rcases hrun with ⟨lbl, n1, ⟨rfl, rfl⟩, lvs, nBody0, ⟨rfl, rfl⟩, bExpr, nEnd, hbRun, rfl, rfl⟩
  dsimp only [LExpr.wp]
  intro Js hcl
  rcases Js with ⟨kLoopRaw, ⟨⟩⟩
  have hlvsMap : lvsV.map (·.ty) = tys := mkFreshVars_map_ty tys (n2 + 1)
  let kLoop : Cont tys := hlvsMap ▸ kLoopRaw
  have hsetCast : ∀ {t1 t2 : List Ty} (hh : t1 = t2) (kr : Cont t1),
      JEnv.empty.bind [n2] [t1] (kr, ()) = JEnv.empty.set n2 t2 (hh ▸ kr) := by
    intro _ _ hh _; cases hh; rfl
  have hbindJ : JEnv.empty.bind (lBlockIds [(n2, lvsV, bExpr)])
      (lBlockSig [(n2, lvsV, bExpr)]) (kLoopRaw, ()) = JEnv.empty.set n2 tys kLoop :=
    hsetCast hlvsMap kLoopRaw
  have hclLoop : ∀ (xs' : Tup Val tys) (m' : Mem 64),
      LExpr.wp Γ Q X bExpr (ρL.bind lvsV tys xs') (JEnv.empty.set n2 tys kLoop) m' →
      kLoop xs' m' := by
    intro xs' m' hwpB
    have hcastApp : ∀ {t1 t2 : List Ty} (hh : t1 = t2) (kr : Cont t1) (v : Tup Val t2),
        kr (hh.symm ▸ v) m' → (hh ▸ kr) v m' := by
      intro _ _ hh _ _; cases hh; exact id
    refine hcastApp hlvsMap kLoopRaw xs' ?_
    have h1 := hcl.1 (hlvsMap.symm ▸ xs') m'
    dsimp only [lvsV, tys] at hbindJ
    rw [hbindJ] at h1
    have hbindEq : ρL.bind lvsV (lvsV.map (·.ty)) (hlvsMap.symm ▸ xs') =
        ρL.bind lvsV tys xs' := by
      have haux : ∀ {t1 t2 : List Ty} (hh : t1 = t2) (v : Tup Val t2),
          ρL.bind lvsV t1 (hh.symm ▸ v) = ρL.bind lvsV t2 v := by
        intro _ _ hh _; cases hh; rfl
      exact haux hlvsMap xs'
    rw [hbindEq] at h1
    exact h1 hwpB
  simp only [LcDecl.inFirstOrderMut, Bool.and_eq_true] at hd
  obtain ⟨hJps, hLoopEq, hFnEq, hParamsEq, hRetEq, hRtEq⟩ :=
    bindAll_fields_mut d.params (lvsV.map vArg) { c0 with loop? := some n2 }
  have hdFrag' : d.body.inFirstOrderMut m.decls (cLoop.jps.map fun p => (p.1, p.2.2)) = true := by
    rw [hJps]; exact hd.2
  have hparamsEq : cLoop.params.map LcTy.toTTy = tys := by
    rw [hParamsEq]; simp [c0, tys, List.map_map, Function.comp_def]
  have hc0Ids : ctxIdsBelow { c0 with loop? := some n2 } (n2 + 1 + tys.length) :=
    ⟨argIdsBelow_mono (by omega) hrtLt,
     fun _ h => (by cases h),
     fun _ h => (by cases h),
     fun _ h => (by cases h; omega)⟩
  have hcLoopIds : ctxIdsBelow cLoop (n2 + 1 + tys.length) :=
    ctxIdsBelow_bindAll hc0Ids mkFreshVars_vArg_ltBound
  have hloopMeta : ∀ lbl, cLoop.loop? = some lbl →
      ∃ d0, m.decls.find? (·.name == cLoop.fn) = some d0 ∧
        cLoop.params = d0.params.map (·.ty) := by
    intro lbl hlbl
    rw [hLoopEq] at hlbl; injection hlbl with hlblEq; subst hlblEq
    rw [hFnEq, hParamsEq]
    exact ⟨d, hmFind, rfl⟩
  have hloopGetCast : ∀ {ts1 ts2 : List Ty} (hh : ts1 = ts2) (kl : Cont ts2),
      (JEnv.empty.set n2 ts2 kl).get n2 ts1 = some (hh.symm ▸ kl) := by
    intro _ _ hh kl; cases hh; exact JEnv.get_set_self JEnv.empty n2 _ kl
  have hloopInd : ∀ (j : Nat), j ≤ k →
      ∀ (ws : List Word) (σ : HState) (QH : HPost) (XH : HXPost),
        HInv rt σ →
        HPostRel rt d.retTy R QH Q →
        HXPostRel rt R XH X →
        Δ j d.name ws σ QH XH →
        ∀ (xs' : Tup Val tys), wordsOfTup xs' = ws →
          ∀ m', (σ.mem rt ⋆ R) m' → kLoop xs' m' := by
    intro j
    induction j with
    | zero =>
      intro hj ws σ QH XH hinv hQRel hXRel hΔ xs' hws m' hm'
      refine hclLoop xs' m' ?_
      have hpm : paramsMatch d.params ws := hws ▸ paramsMatch_of_wordsOfTup_mut xs'
      have hwpH := hstep 0 hj rt ws σ QH XH hinv hpm hΔ
      have hevLvs := evalArgs_bind_mkFreshVars tys (n2 + 1) ρL xs'
      have hrtEvB : LArg.eval (ρL.bind lvsV tys xs') i64 cLoop.rt = some rt := by
        rw [hRtEq]
        dsimp only [c0, lvsV]
        rw [LArg.eval_bind_mkFreshVars_lt (a := rtArg) (n := n2 + 1)
          (argIdsBelow_mono (by omega) hrtLt) xs']
        exact hrtEv
      have hvarB : VarRel cLoop (HValEnv.empty.bindAll d.params ws) (ρL.bind lvsV tys xs') := by
        rw [← hws]
        exact varRel_bindAll_of_evalArgs_mut (VarRel.empty _ _) hevLvs
      have hloopRel0 : LoopRel HEnv.bot rt R cLoop QH XH (JEnv.empty.set n2 tys kLoop) := by
        intro lbl hlbl
        rw [hLoopEq] at hlbl; injection hlbl with hlblEq; subst hlblEq
        exact ⟨hparamsEq.symm ▸ kLoop, hloopGetCast hparamsEq kLoop,
          fun _ _ _ _ hf => False.elim hf⟩
      have hinvSim : HSimInv HEnv.bot rt R cLoop (n2 + 1 + tys.length) QH XH
          ((congrArg (fun t => [t.toTTy]) hRetEq).symm ▸ Q) X
          HJEnv.empty (HValEnv.empty.bindAll d.params ws)
          (ρL.bind lvsV tys xs') (JEnv.empty.set n2 tys kLoop) :=
        { idsOk := hcLoopIds
          rtOk := hrtEvB
          varRel := hvarB
          jpRel := JpRel.empty rt R _ hJps HJEnv.empty _
          loopRel := hloopRel0
          postRel := hpostRel_cast_mut hRetEq hQRel
          xpostRel := hXRel }
      exact lexpr_wp_cast_rs_mut (congrArg (fun t => [t.toTTy]) hRetEq)
        (lowerCodeMut_sound hfrag HEnv.bot Γ rt R cLoop (n2 + 1 + tys.length) nEnd
          d.body bExpr QH XH ((congrArg (fun t => [t.toTTy]) hRetEq).symm ▸ Q) X
          HJEnv.empty (HValEnv.empty.bindAll d.params ws)
          (ρL.bind lvsV tys xs') (JEnv.empty.set n2 tys kLoop) σ m'
          (HCallEnvOk_bot hrt) (HEnv.RetTyped_bot m) hdFrag' hbRun hinvSim hloopMeta
          hinv hm' (hwpMut_cast_retTy hRetEq hwpH))
    | succ j' ih =>
      intro hj ws σ QH XH hinv hQRel hXRel hΔ xs' hws m' hm'
      refine hclLoop xs' m' ?_
      have hpm : paramsMatch d.params ws := hws ▸ paramsMatch_of_wordsOfTup_mut xs'
      have hwpH := hstep (j' + 1) hj rt ws σ QH XH hinv hpm hΔ
      have hevLvs := evalArgs_bind_mkFreshVars tys (n2 + 1) ρL xs'
      have hrtEvB : LArg.eval (ρL.bind lvsV tys xs') i64 cLoop.rt = some rt := by
        rw [hRtEq]
        dsimp only [c0, lvsV]
        rw [LArg.eval_bind_mkFreshVars_lt (a := rtArg) (n := n2 + 1)
          (argIdsBelow_mono (by omega) hrtLt) xs']
        exact hrtEv
      have hvarB : VarRel cLoop (HValEnv.empty.bindAll d.params ws) (ρL.bind lvsV tys xs') := by
        rw [← hws]
        exact varRel_bindAll_of_evalArgs_mut (VarRel.empty _ _) hevLvs
      have hloopRelS : LoopRel (Δ j') rt R cLoop QH XH (JEnv.empty.set n2 tys kLoop) := by
        intro lbl hlbl
        rw [hLoopEq] at hlbl; injection hlbl with hlblEq; subst hlblEq
        refine ⟨hparamsEq.symm ▸ kLoop, hloopGetCast hparamsEq kLoop, ?_⟩
        intro wsC σC PC EC hcallC hinvC hPC hEC xsC hwsC mC hmC
        have hfnD : cLoop.fn = d.name := hFnEq
        rw [hfnD] at hcallC
        have hQRelC : HPostRel rt d.retTy R PC Q := by
          intro r1 σ1 hrP hty1 m1 hinv1 hm1
          obtain ⟨rw1, hrw1, hQH1⟩ := hPC r1 σ1 hrP
          have hretW : cLoop.retTy.width = d.retTy.width := congrArg LcTy.width hRetEq
          rw [hretW] at hrw1
          have hrwEq : rw1 = r1 := by
            rcases r1 with ⟨rt1, rv1⟩
            dsimp only at hty1; subst hty1
            have haux : ∀ (t : LcTy) (v : Val t.toTTy) (w : Word),
                Word.toWidth t.width ⟨t.toTTy, v⟩ = some w → w = ⟨t.toTTy, v⟩ := by
              intro t v w hw
              cases t <;> (
                dsimp only [LcTy.toTTy, LcTy.width, Word.toWidth] at hw
                injection hw with h; rw [← h]; rfl)
            exact haux d.retTy rv1 rw1 hrw1
          subst hrwEq
          exact hQRel rw1 σ1 hQH1 hty1 m1 hinv1 hm1
        have hXRelC : HXPostRel rt R EC X := fun c1 σ1 hE1 => hXRel c1 σ1 (hEC c1 σ1 hE1)
        have hxsCast : ∀ {t1 t2 : List Ty} (hh : t1 = t2) (kl : Cont t2) (xc : Tup Val t1),
            wordsOfTup xc = wsC →
            ∃ xsT : Tup Val t2, wordsOfTup xsT = wsC ∧ (hh.symm ▸ kl) xc mC = kl xsT mC := by
          intro _ _ hh kl xc hwc; cases hh; exact ⟨xc, hwc, rfl⟩
        obtain ⟨xsT, hwsT, happEq⟩ := hxsCast hparamsEq kLoop xsC hwsC
        rw [happEq]
        exact ih (by omega) wsC σC PC EC hinvC hQRelC hXRelC hcallC xsT hwsT mC hmC
      have hinvSim : HSimInv (Δ j') rt R cLoop (n2 + 1 + tys.length) QH XH
          ((congrArg (fun t => [t.toTTy]) hRetEq).symm ▸ Q) X
          HJEnv.empty (HValEnv.empty.bindAll d.params ws)
          (ρL.bind lvsV tys xs') (JEnv.empty.set n2 tys kLoop) :=
        { idsOk := hcLoopIds
          rtOk := hrtEvB
          varRel := hvarB
          jpRel := JpRel.empty rt R _ hJps HJEnv.empty _
          loopRel := hloopRelS
          postRel := hpostRel_cast_mut hRetEq hQRel
          xpostRel := hXRel }
      exact lexpr_wp_cast_rs_mut (congrArg (fun t => [t.toTTy]) hRetEq)
        (lowerCodeMut_sound hfrag (Δ j') Γ rt R cLoop (n2 + 1 + tys.length) nEnd
          d.body bExpr QH XH ((congrArg (fun t => [t.toTTy]) hRetEq).symm ▸ Q) X
          HJEnv.empty (HValEnv.empty.bindAll d.params ws)
          (ρL.bind lvsV tys xs') (JEnv.empty.set n2 tys kLoop) σ m'
          (hΓ j' (by omega)) (hret j' (by omega)) hdFrag' hbRun hinvSim hloopMeta
          hinv hm' (hwpMut_cast_retTy hRetEq hwpH))
  have hQRel0 : HPostRel rt d.retTy R
      (fun r σ' => ∃ h : r.1 = d.retTy.toTTy,
        ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m') Q :=
    fun r σ' ⟨h0, hk⟩ h m' hinv' hm' => by have : h = h0 := rfl; exact hk m' hinv' hm'
  have hXRel0 : HXPostRel rt R
      (fun c σ' => ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m') X :=
    fun _ _ hx m' hm' => hx m' hm'
  dsimp only [lvsV, tys] at hbindJ
  rw [hbindJ]
  exact ⟨kLoop, initXs, JEnv.get_set_self JEnv.empty n2 tys kLoop, hallEv,
    hloopInd k (Nat.le_refl k) (wordsOfTup initXs) σ0 _ _ hinv0 hQRel0 hXRel0 hS0
      initXs rfl mem hm0⟩

private theorem mem_mapM_ok_mut {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      (∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y)
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ hx => (by cases hx), fun _ hy => (by cases hy)⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hx : f x with
    | error _ => simp [hx] at h
    | ok y =>
      simp only [hx] at h
      cases hxs : xs.mapM f with
      | error _ => simp [hxs] at h
      | ok ys' =>
        simp only [hxs, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨ihL, ihR⟩ := mem_mapM_ok_mut hxs
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨y, List.mem_cons_self, hx⟩
          · obtain ⟨b, hbMem, hbOk⟩ := ihL a ha'
            exact ⟨b, List.mem_cons_of_mem _ hbMem, hbOk⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨a, haMem, haOk⟩ := ihR b hb'
            exact ⟨a, List.mem_cons_of_mem _ haMem, haOk⟩

private theorem eq_of_map_eq_nodup_mut {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x y : α}, x ∈ xs → y ∈ xs → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: rest, hn, x, y, hx, hy, heq => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hy') hn.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem hx') hn.1
    · exact eq_of_map_eq_nodup_mut f hn.2 hx' hy' heq

private theorem find_name_eq_some_nodup_mut :
    ∀ {xs : List LcDecl}, (xs.map (·.name)).Nodup → ∀ {d : LcDecl},
      d ∈ xs → xs.find? (·.name == d.name) = some d
  | [], _, _, hd => by cases hd
  | a :: rest, hn, d, hd => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hd with rfl | hd'
    · simp [List.find?]
    · have hne : a.name ≠ d.name := fun heq => hn.1 (heq ▸ List.mem_map_of_mem hd')
      simp [List.find?, beq_false_of_ne hne, find_name_eq_some_nodup_mut hn.2 hd']

private theorem not_rtCoreFnNames_of_decl_mut {m : LcModule}
    {progTfs : List Frontend.C0.TFlatFn}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hlow : lowerModule m = .ok progTfs)
    (hnodup : (linkLcnfWithRtC0 progTfs).namesNodup)
    {d : LcDecl} (hd : d ∈ m.decls) :
    ¬mangleLc d.name ∈ rtCoreFnNames := by
  have hmapM := lowerModule_firstOrderMut_decls hfrag hlow
  obtain ⟨tf, htfMem, htfOk⟩ := (mem_mapM_ok_mut hmapM).1 d hd
  have hsig := lowerDecl_sig htfOk
  have hprogMem := tflatFn_toFn_mem_progMod htfMem
  have hdisj := lcnfProgMod_disjoint_rt_of_nodup hnodup tf.toFn hprogMem
  change ¬tf.name ∈ rtCoreFnNames at hdisj
  rw [hsig.1] at hdisj
  exact hdisj

private theorem progFn_wp_from_decl_mut {m : LcModule}
    {progTfs : List Frontend.C0.TFlatFn} {fn : Fn}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hlow : lowerModule m = .ok progTfs)
    (hfnMem : fn ∈ (lcnfProgMod progTfs).fns)
    {xs : Tup Val fn.as} {mem : Mem 64} {Q : Post fn.rs} {X : XPost}
    {Δs : HEnv}
    (hspec : liftEnv m Δs fn.name fn.as fn.rs xs mem Q X) :
    ∃ (d : LcDecl) (tf : Frontend.C0.TFlatFn),
      d ∈ m.decls ∧ tf ∈ progTfs ∧ tf.toFn = fn ∧
        lowerDecl (firstOrderLEnv m) d = .ok tf ∧
        d.inFirstOrderMut m.decls = true ∧
        m.decls.find? (·.name == d.name) = some d ∧
        ∃ (ha : fn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
          (hr : fn.rs = [d.retTy.toTTy]),
          liftDeclSpec (Δs d.name) d.params d.retTy (ha ▸ xs) mem (hr ▸ Q) X := by
  dsimp only [lcnfProgMod, Frontend.C0.tflatFnsToFns] at hfnMem
  rw [List.mem_map] at hfnMem
  obtain ⟨tf, htfMem, htfEq⟩ := hfnMem
  have hmapM := lowerModule_firstOrderMut_decls hfrag hlow
  obtain ⟨d0, hd0Mem, hd0Low⟩ := (mem_mapM_ok_mut hmapM).2 tf htfMem
  rcases hspec with ⟨d, hdMem, hnm, ha, hr, hdl⟩
  have hsig0 := lowerDecl_sig hd0Low
  have heqName : mangleLc d0.name = mangleLc d.name := by
    calc mangleLc d0.name = tf.name := hsig0.1.symm
      _ = tf.toFn.name := rfl
      _ = fn.name := congrArg Fn.name htfEq
      _ = mangleLc d.name := hnm.symm
  simp only [LcModule.inFirstOrderMutFragment, Bool.and_eq_true, List.all_eq_true] at hfrag
  have hdEq : d0 = d :=
    eq_of_map_eq_nodup_mut (fun x => mangleLc x.name)
      (nodup_of_symsNodup hfrag.1.2) hd0Mem hdMem heqName
  subst hdEq
  exact ⟨d0, tf, hd0Mem, htfMem, htfEq, hd0Low, hfrag.2 d0 hd0Mem,
    find_name_eq_some_nodup_mut (nodup_of_symsNodup hfrag.1.1) hd0Mem,
    ha.symm, hr.symm, hdl⟩

private theorem HEnv.le_of_step_mut {Δ : Nat → HEnv} (hstep : ∀ k, (Δ k).le (Δ (k + 1))) :
    ∀ {a b : Nat}, a ≤ b → (Δ a).le (Δ b)
  | a, 0, hab => by
    have : a = 0 := Nat.le_zero.mp hab
    subst this; exact fun _ _ _ _ _ h => h
  | a, b + 1, hab => by
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · have ih := HEnv.le_of_step_mut hstep (Nat.lt_succ_iff.mp hlt)
      exact fun f as σ Q X h => hstep b f as σ Q X (ih f as σ Q X h)
    · exact fun _ _ _ _ _ h => h

/-- Whole-module `ModuleOk` soundness for loop-free acyclic FBIP `inFirstOrderMutFragment`
modules linked against `rtC0CoreMod`. -/
public theorem lowerModuleMut_moduleOk {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δ : HEnv}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hret : HEnv.RetTyped m Δ)
    (hmOk : HModuleMutOk Δ m)
    (hnoLoop : ∀ d ∈ m.decls, hasSelfTail d.name d.params.length d.body = false) :
    ModuleOk (linkRtC0Env (liftEnv m Δ)) (linkLcnfWithRtC0 progTfs) := by
  have hnodup := linkLcnfWithRtC0_nodup_of_checkAcyclic hacyc
  have hnotRt : ∀ d ∈ m.decls, ¬mangleLc d.name ∈ rtCoreFnNames :=
    fun d hd => not_rtCoreFnNames_of_decl_mut hfrag hlow hnodup hd
  have hΓ : HCallEnvOk m Δ (linkRtC0Env (liftEnv m Δ)) := HCallEnvOk_linkRtC0Env hnotRt
  refine linkLcnfWithRtC0_moduleOk (liftEnv m Δ) hacyc (fun fn hfnMem xs mem Q X hspec => ?_)
  obtain ⟨d, tf, hdMem, _, rfl, hlowD, hdFo, _, ha, hr, hdl⟩ :=
    progFn_wp_from_decl_mut hfrag hlow hfnMem hspec
  have hsig := lowerDecl_sig hlowD
  have hwp := lowerDeclMut_sound_spec hfrag hΓ hret hdFo (hnoLoop d hdMem) hlowD
    (fun rt as σ Q' X' hinv hpm hs => hmOk d hdMem rt as σ Q' X' hinv hpm hs)
    hdl hsig.2.1 hsig.2.2
  exact func_wp_cast_roundtrip_mut ha hr hwp

/-- Whole-module `ModuleOk` soundness for acyclic FBIP `inFirstOrderMutFragment` modules
including self-tail loop declarations, via indexed `HModuleMutOkIdx Δ m`. -/
public theorem lowerModuleMut_moduleOk_idx {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {Δ : Nat → HEnv}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs).checkAcyclic = true)
    (hret : ∀ j, HEnv.RetTyped m (Δ j))
    (hmOk : HModuleMutOkIdx Δ m)
    (k : Nat) :
    ModuleOk (linkRtC0Env (liftEnv m (Δ k))) (linkLcnfWithRtC0 progTfs) := by
  have hnodup := linkLcnfWithRtC0_nodup_of_checkAcyclic hacyc
  have hnotRt : ∀ d ∈ m.decls, ¬mangleLc d.name ∈ rtCoreFnNames :=
    fun d hd => not_rtCoreFnNames_of_decl_mut hfrag hlow hnodup hd
  have hΓk : HCallEnvOk m (Δ k) (linkRtC0Env (liftEnv m (Δ k))) := HCallEnvOk_linkRtC0Env hnotRt
  have hΓlt : ∀ j, j < k → HCallEnvOk m (Δ j) (linkRtC0Env (liftEnv m (Δ k))) := fun j hj =>
    HCallEnvOk_env_mono (HEnv.le_of_step_mut hmOk.1 (Nat.le_of_lt hj)) hΓk
  refine linkLcnfWithRtC0_moduleOk (liftEnv m (Δ k)) hacyc
    (fun fn hfnMem xs mem Q X hspec => ?_)
  obtain ⟨d, tf, hdMem, _, rfl, hlowD, hdFo, hfind, ha, hr, hdl⟩ :=
    progFn_wp_from_decl_mut hfrag hlow hfnMem hspec
  have hsig := lowerDecl_sig hlowD
  cases hself : hasSelfTail d.name d.params.length d.body with
  | false =>
    cases k with
    | zero =>
      have hΓ0 : HCallEnvOk m HEnv.bot (linkRtC0Env (liftEnv m (Δ 0))) :=
        HCallEnvOk_bot hΓk.2
      have hwp := lowerDeclMut_sound_spec hfrag hΓ0 (HEnv.RetTyped_bot m) hdFo hself hlowD
        (fun rt as σ Q' X' hinv hpm hs => hmOk.2 0 d hdMem rt as σ Q' X' hinv hpm hs)
        hdl hsig.2.1 hsig.2.2
      exact func_wp_cast_roundtrip_mut ha hr hwp
    | succ k' =>
      have hΓ' := hΓlt k' (Nat.lt_succ_self k')
      have hwp := lowerDeclMut_sound_spec hfrag hΓ' (hret k') hdFo hself hlowD
        (fun rt as σ Q' X' hinv hpm hs => hmOk.2 (k' + 1) d hdMem rt as σ Q' X' hinv hpm hs)
        hdl hsig.2.1 hsig.2.2
      exact func_wp_cast_roundtrip_mut ha hr hwp
  | true =>
    have hwp := lowerDeclMut_sound_loop hfrag hΓk.2 hΓlt (fun j _ => hret j)
      hdFo hfind hself hlowD
      (fun j _ rt as σ Q' X' hinv hpm hs => hmOk.2 j d hdMem rt as σ Q' X' hinv hpm hs)
      hdl hsig.2.1 hsig.2.2
    exact func_wp_cast_roundtrip_mut ha hr hwp

private theorem rtCoreCallSigs_subset_rtC0CoreMod_sigs_mut :
    rtCoreCallSigs.all (fun s => decide (s ∈ rtC0CoreMod.fns.map Fn.sig)) = true := by
  decide

private theorem posFnMut_lt_length :
    ∀ {xs : List Fn} {fn : Fn}, fn ∈ xs → posFnMut xs fn < xs.length
  | [], _, hfn => by cases hfn
  | x :: rest, fn, hfn => by
    dsimp only [posFnMut, List.length_cons]
    by_cases hbeq : (x.name == fn.name) = true
    · simp only [hbeq, ↓reduceIte]; omega
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hfn with rfl | hrest
      · simp at hbeq
      · have hlt := posFnMut_lt_length hrest; omega

private theorem mem_take_succ_posFnMut :
    ∀ {xs : List Fn}, (xs.map Fn.name).Nodup → ∀ {fn : Fn},
      fn ∈ xs → fn ∈ xs.take (posFnMut xs fn + 1)
  | [], _, _, hfn => by cases hfn
  | x :: rest, hn, fn, hfn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    dsimp only [posFnMut]
    by_cases hbeq : (x.name == fn.name) = true
    · simp only [hbeq, ↓reduceIte, List.take_succ_cons]
      have hnm : x.name = fn.name := beq_iff_eq.mp hbeq
      rcases List.mem_cons.mp hfn with rfl | hrest
      · exact List.mem_cons_self
      · exact absurd (hnm ▸ List.mem_map_of_mem hrest) hn.1
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hfn with rfl | hrest
      · simp at hbeq
      · rw [Nat.add_comm 1 (posFnMut rest fn), Nat.add_assoc, List.take_succ_cons]
        exact List.mem_cons_of_mem _ (mem_take_succ_posFnMut hn.2 hrest)

private theorem split_at_posFnMut :
    ∀ {xs : List Fn}, (xs.map Fn.name).Nodup → ∀ {fn : Fn},
      fn ∈ xs → xs = xs.take (posFnMut xs fn) ++ fn :: xs.drop (posFnMut xs fn + 1)
  | [], _, _, hfn => by cases hfn
  | x :: rest, hn, fn, hfn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    dsimp only [posFnMut]
    by_cases hbeq : (x.name == fn.name) = true
    · simp only [hbeq, ↓reduceIte, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.nil_append]
      have hnm : x.name = fn.name := beq_iff_eq.mp hbeq
      rcases List.mem_cons.mp hfn with rfl | hrest
      · rfl
      · exact absurd (hnm ▸ List.mem_map_of_mem hrest) hn.1
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hfn with rfl | hrest
      · simp at hbeq
      · rw [Nat.add_comm 1 (posFnMut rest fn), List.take_succ_cons, List.cons_append,
          List.drop_succ_cons]
        exact congrArg (x :: ·) (split_at_posFnMut hn.2 hrest)

private theorem not_mem_take_of_lt_posFnMut :
    ∀ {xs : List Fn} {fn : Fn}, fn ∈ xs → ∀ {i : Nat},
      i < posFnMut xs fn → fn.name ∉ (xs.take (i + 1)).map Fn.name
  | [], _, hfn, _, _ => by cases hfn
  | x :: rest, fn, hfn, i, hi => by
    dsimp only [posFnMut] at hi
    by_cases hbeq : (x.name == fn.name) = true
    · simp only [hbeq, ↓reduceIte] at hi; omega
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hi
      rcases List.mem_cons.mp hfn with rfl | hrest
      · simp at hbeq
      · have hne : fn.name ≠ x.name := fun heq => hbeq (beq_iff_eq.mpr heq.symm)
        cases i with
        | zero =>
          simp only [Nat.zero_add, List.take_succ_cons, List.take_zero, List.map_cons,
            List.map_nil, List.mem_singleton]
          exact hne
        | succ j =>
          simp only [List.take_succ_cons, List.map_cons, List.mem_cons, not_or]
          exact ⟨hne, not_mem_take_of_lt_posFnMut hrest (by omega)⟩

private theorem mem_take_posFnMut_lt :
    ∀ {xs : List Fn}, (xs.map Fn.name).Nodup → ∀ {fn g : Fn},
      g ∈ xs.take (posFnMut xs fn) → g ∈ xs ∧ posFnMut xs g < posFnMut xs fn
  | [], _, _, _, hg => by simp at hg
  | x :: rest, hn, fn, g, hg => by
    simp only [List.map_cons, List.nodup_cons] at hn
    dsimp only [posFnMut] at hg ⊢
    by_cases hbeq : (x.name == fn.name) = true
    · simp only [hbeq, ↓reduceIte, List.take_zero] at hg
      cases hg
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hg ⊢
      rw [Nat.add_comm 1 (posFnMut rest fn), List.take_succ_cons] at hg
      rcases List.mem_cons.mp hg with rfl | hgRest
      · simp; omega
      · obtain ⟨hgMem, hlt⟩ := mem_take_posFnMut_lt hn.2 hgRest
        have hne : x.name ≠ g.name := fun heq => hn.1 (heq ▸ List.mem_map_of_mem hgMem)
        have hbg : (x.name == g.name) = false := beq_false_of_ne hne
        simp only [hbg, Bool.false_eq_true, ↓reduceIte]
        exact ⟨List.mem_cons_of_mem _ hgMem, by omega⟩

private theorem rtCoreCallEnv_le_sccStep_mut {m : LcModule}
    {progTfs : List Frontend.C0.TFlatFn} {Δ : Nat → HEnv} {Γ : Env} {k : Nat}
    (hRec : ∀ g ∈ (linkLcnfWithRtC0 progTfs).fns, ∀ i' < rtC0CoreMod.fns.length + k,
      ∀ {xs : Tup Val g.as} {mem : Mem 64} {Q : Post g.rs} {X : XPost},
        lowerSccRecEnv m Δ i' g.name g.as g.rs xs mem Q X → Γ g.name g.as g.rs xs mem Q X) :
    rtCoreCallEnv.le Γ := by
  intro f as rs xs mem Q X ⟨hsig, hcore⟩
  have hall :=
    (List.all_eq_true.mp rtCoreCallSigs_subset_rtC0CoreMod_sigs_mut) (f, as, rs) hsig
  have hmemSig : (f, as, rs) ∈ rtC0CoreMod.fns.map Fn.sig := decide_eq_true_iff.mp hall
  rw [List.mem_map] at hmemSig
  obtain ⟨g, hgMem, hgSig⟩ := hmemSig
  have hgPosLt : posFnMut rtC0CoreMod.fns g < rtC0CoreMod.fns.length := posFnMut_lt_length hgMem
  have hgInTake : g ∈ rtC0CoreMod.fns.take (posFnMut rtC0CoreMod.fns g + 1) :=
    mem_take_succ_posFnMut rtC0CoreMod_fns_names_nodup hgMem
  have hgRec : lowerSccRecEnv m Δ (posFnMut rtC0CoreMod.fns g) g.name g.as g.rs
      (by cases hgSig; exact xs) mem (by cases hgSig; exact Q) X := by
    simp only [lowerSccRecEnv, hgPosLt, ↓reduceIte, Env.restrict]
    refine ⟨List.mem_map_of_mem hgInTake, ?_⟩
    cases hgSig; exact hcore
  have hgLinked : g ∈ (linkLcnfWithRtC0 progTfs).fns := by
    rw [linkLcnfWithRtC0_fns_eq]; exact List.mem_append_left _ hgMem
  have hres := hRec g hgLinked (posFnMut rtC0CoreMod.fns g) (by omega) hgRec
  cases hgSig; exact hres

private theorem liftEnv_le_sccStep_mut {m : LcModule}
    {progTfs : List Frontend.C0.TFlatFn} {Δ : Nat → HEnv} {Γ : Env} {j k : Nat}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hlow : lowerModule m = .ok progTfs)
    (hnodup : (linkLcnfWithRtC0 progTfs).namesNodup)
    (hjk : j < k)
    (hRec : ∀ g ∈ (linkLcnfWithRtC0 progTfs).fns, ∀ i' < rtC0CoreMod.fns.length + k,
      ∀ {xs : Tup Val g.as} {mem : Mem 64} {Q : Post g.rs} {X : XPost},
        lowerSccRecEnv m Δ i' g.name g.as g.rs xs mem Q X → Γ g.name g.as g.rs xs mem Q X) :
    (liftEnv m (Δ j)).le Γ := by
  intro sym as rs xs mem Q X hspec
  rcases hspec with ⟨d, hdMem, hnm, ha, hr, hdl⟩
  have hmapM := lowerModule_firstOrderMut_decls hfrag hlow
  obtain ⟨tf, htfMem, htfOk⟩ := (mem_mapM_ok_mut hmapM).1 d hdMem
  have hsig := lowerDecl_sig htfOk
  have hfnMem : tf.toFn ∈ (linkLcnfWithRtC0 progTfs).fns := tflatFn_toFn_mem_linked htfMem
  have hnotRt : ¬tf.toFn.name ∈ rtCoreFnNames := by
    change ¬tf.name ∈ rtCoreFnNames
    rw [hsig.1]; exact not_rtCoreFnNames_of_decl_mut hfrag hlow hnodup hdMem
  have hasEq : tf.toFn.as = as := Eq.trans hsig.2.1 ha
  have hrsEq : tf.toFn.rs = rs := Eq.trans hsig.2.2 hr
  have hnmEq : tf.toFn.name = sym := hsig.1.trans hnm
  have hrecSpec : lowerSccRecEnv m Δ (rtC0CoreMod.fns.length + j)
      tf.toFn.name tf.toFn.as tf.toFn.rs (hasEq ▸ xs) mem (hrsEq ▸ Q) X := by
    have hnotLt : ¬(rtC0CoreMod.fns.length + j < rtC0CoreMod.fns.length) := by omega
    simp only [lowerSccRecEnv, hnotLt, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [linkRtC0Env_prog _ hnotRt]
    refine ⟨d, hdMem, hsig.1.symm, hsig.2.1.symm, hsig.2.2.symm, ?_⟩
    subst hasEq; subst hrsEq; exact hdl
  have hres := hRec tf.toFn hfnMem (rtC0CoreMod.fns.length + j) (by omega) hrecSpec
  subst hnmEq; subst hasEq; subst hrsEq
  exact hres

/-- Whole-module `LinkScc.ModuleSccOk` soundness for arbitrary cyclic/mutually-recursive FBIP
`inFirstOrderMutFragment` modules linked against `rtC0CoreMod`. -/
public theorem lowerModuleMut_moduleSccOk {m : LcModule}
    {progTfs : List Frontend.C0.TFlatFn} {Δ : Nat → HEnv}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hlow : lowerModule m = .ok progTfs)
    (hcyc : LinkRec.checkCyclic (linkLcnfWithRtC0 progTfs) = true)
    (hret : ∀ k, HEnv.RetTyped m (Δ k))
    (hmOk : HModuleMutOkIdx Δ m)
    (Γext : Env := fun _ _ _ _ _ _ _ => False) :
    LinkScc.ModuleSccOk LinkScc.natRecIdx (lowerSccRecEnv m Δ) Γext false
      (linkLcnfWithRtC0 progTfs) := by
  have hnodup : (linkLcnfWithRtC0 progTfs).namesNodup := by
    simp only [LinkRec.checkCyclic, Bool.and_eq_true] at hcyc
    exact Module.namesNodup_of_checkNamesNodup hcyc.1
  refine LinkScc.moduleSccOk_of_step LinkScc.natRecIdx hcyc
    (linkLcnfWithRtC0_fns_wf progTfs) (fun i fn hfnMem Γ hRec _ xs mem Q X hspec => ?_)
  have hRec' : ∀ g ∈ (linkLcnfWithRtC0 progTfs).fns, ∀ i' < i,
      ∀ {xs' : Tup Val g.as} {m' : Mem 64} {Q' : Post g.rs} {X' : XPost},
        lowerSccRecEnv m Δ i' g.name g.as g.rs xs' m' Q' X' →
          Γ g.name g.as g.rs xs' m' Q' X' :=
    fun g hgMem i' hlt _ _ _ _ hs => hRec g hgMem i' hlt (Or.inl rfl) _ _ _ _ hs
  rw [linkLcnfWithRtC0_fns_eq] at hfnMem
  rcases List.mem_append.mp hfnMem with hrtMem | hprogMem
  · have hpLt : posFnMut rtC0CoreMod.fns fn < rtC0CoreMod.fns.length := posFnMut_lt_length hrtMem
    by_cases hip : i < posFnMut rtC0CoreMod.fns fn
    · have hiRt : i < rtC0CoreMod.fns.length := Nat.lt_trans hip hpLt
      simp only [lowerSccRecEnv, hiRt, ↓reduceIte, Env.restrict] at hspec
      obtain ⟨hsigMem, _⟩ := hspec
      rw [List.mem_map] at hsigMem
      obtain ⟨g, hgTake, hgSig⟩ := hsigMem
      have hnmTake : fn.name ∈ (rtC0CoreMod.fns.take (i + 1)).map Fn.name := by
        rw [List.mem_map]
        exact ⟨g, hgTake, congrArg Prod.fst hgSig⟩
      exact absurd hnmTake (not_mem_take_of_lt_posFnMut hrtMem hip)
    · have hpi : posFnMut rtC0CoreMod.fns fn ≤ i := Nat.le_of_not_lt hip
      have hspecCore : rtC0CoreEnv fn.name fn.as fn.rs xs mem Q X := by
        by_cases hiRt : i < rtC0CoreMod.fns.length
        · simp only [lowerSccRecEnv, hiRt, ↓reduceIte, Env.restrict] at hspec
          exact hspec.2
        · simp only [lowerSccRecEnv, hiRt, ↓reduceIte] at hspec
          have hnmRt : fn.name ∈ rtCoreFnNames := List.mem_map_of_mem hrtMem
          exact (linkRtC0Env_rt _ hnmRt).mp hspec
      have hsplit := split_at_posFnMut rtC0CoreMod_fns_names_nodup hrtMem
      have hwpRestr := rtC0CoreMod_moduleOk.wp_restrict hsplit hspecCore
      dsimp only [Func.wp] at hwpRestr ⊢
      refine wp_env_mono (fun g as bs xs' m' P E hrestr => ?_) (fn.body Val Cont xs) mem hwpRestr
      dsimp only [Env.restrict] at hrestr
      obtain ⟨hsigMem, hcore⟩ := hrestr
      have hsigEmpty : (rtC0CoreMod.externs.map Extern.sig) = [] := rfl
      rw [hsigEmpty, List.append_nil, List.mem_map] at hsigMem
      obtain ⟨gfn, hgPre, hgSig⟩ := hsigMem
      obtain ⟨hgRt, hgPosLt⟩ := mem_take_posFnMut_lt rtC0CoreMod_fns_names_nodup hgPre
      have hgPosLen : posFnMut rtC0CoreMod.fns gfn < rtC0CoreMod.fns.length :=
        posFnMut_lt_length hgRt
      have hgInTake : gfn ∈ rtC0CoreMod.fns.take (posFnMut rtC0CoreMod.fns gfn + 1) :=
        mem_take_succ_posFnMut rtC0CoreMod_fns_names_nodup hgRt
      have hrecSpec : lowerSccRecEnv m Δ (posFnMut rtC0CoreMod.fns gfn)
          gfn.name gfn.as gfn.rs
          (by cases hgSig; exact xs') m' (by cases hgSig; exact P) E := by
        simp only [lowerSccRecEnv, hgPosLen, ↓reduceIte, Env.restrict]
        refine ⟨List.mem_map_of_mem hgInTake, ?_⟩
        cases hgSig; exact hcore
      have hgLinked : gfn ∈ (linkLcnfWithRtC0 progTfs).fns := by
        rw [linkLcnfWithRtC0_fns_eq]; exact List.mem_append_left _ hgRt
      have hres := hRec' gfn hgLinked (posFnMut rtC0CoreMod.fns gfn)
        (Nat.lt_of_lt_of_le hgPosLt hpi) hrecSpec
      cases hgSig; exact hres
  · by_cases hiRt : i < rtC0CoreMod.fns.length
    · simp only [lowerSccRecEnv, hiRt, ↓reduceIte, Env.restrict] at hspec
      obtain ⟨hsigMem, _⟩ := hspec
      rw [List.mem_map] at hsigMem
      obtain ⟨g, hgTake, hgSig⟩ := hsigMem
      have hgRt : g ∈ rtC0CoreMod.fns := List.mem_of_mem_take hgTake
      have hnmEq : g.name = fn.name := congrArg Prod.fst hgSig
      have hnmRt : fn.name ∈ rtCoreFnNames := by
        change fn.name ∈ rtC0CoreMod.fns.map Fn.name
        rw [← hnmEq]
        exact List.mem_map_of_mem hgRt
      exact absurd hnmRt (lcnfProgMod_disjoint_rt_of_nodup hnodup fn hprogMem)
    · let k := i - rtC0CoreMod.fns.length
      simp only [lowerSccRecEnv, hiRt, ↓reduceIte] at hspec
      have hdisj : ¬fn.name ∈ rtCoreFnNames :=
        lcnfProgMod_disjoint_rt_of_nodup hnodup fn hprogMem
      have hspecLift : liftEnv m (Δ k) fn.name fn.as fn.rs xs mem Q X :=
        (linkRtC0Env_prog _ hdisj).mp hspec
      have hRecK : ∀ g ∈ (linkLcnfWithRtC0 progTfs).fns, ∀ i' < rtC0CoreMod.fns.length + k,
          ∀ {xs' : Tup Val g.as} {m' : Mem 64} {Q' : Post g.rs} {X' : XPost},
            lowerSccRecEnv m Δ i' g.name g.as g.rs xs' m' Q' X' →
              Γ g.name g.as g.rs xs' m' Q' X' := by
        intro g hgMem i' hlt _ _ _ _ hs
        exact hRec' g hgMem i' (by omega) hs
      have hrtΓ : rtCoreCallEnv.le Γ := rtCoreCallEnv_le_sccStep_mut hRecK
      have hΓlt : ∀ j, j < k → HCallEnvOk m (Δ j) Γ := fun j hj =>
        ⟨liftEnv_le_sccStep_mut hfrag hlow hnodup hj hRecK, hrtΓ⟩
      obtain ⟨d, tf, hdMem, _, rfl, hlowD, hdFo, hfind, ha, hr, hdl⟩ :=
        progFn_wp_from_decl_mut hfrag hlow hprogMem hspecLift
      have hsig := lowerDecl_sig hlowD
      cases hself : hasSelfTail d.name d.params.length d.body with
      | false =>
        cases hk : k with
        | zero =>
          have hdl0 : liftDeclSpec (Δ 0 d.name) d.params d.retTy (ha ▸ xs) mem (hr ▸ Q) X := by
            rw [← hk]; exact hdl
          have hΓ0 : HCallEnvOk m HEnv.bot Γ := HCallEnvOk_bot hrtΓ
          have hwp := lowerDeclMut_sound_spec hfrag hΓ0 (HEnv.RetTyped_bot m) hdFo hself hlowD
            (fun rt as σ Q' X' hinv hpm hs => hmOk.2 0 d hdMem rt as σ Q' X' hinv hpm hs)
            hdl0 hsig.2.1 hsig.2.2
          exact func_wp_cast_roundtrip_mut ha hr hwp
        | succ k' =>
          have hΓ' := hΓlt k' (by omega)
          have hdlSucc : liftDeclSpec (Δ (k' + 1) d.name) d.params d.retTy
              (ha ▸ xs) mem (hr ▸ Q) X := by
            rw [← hk]; exact hdl
          have hwp := lowerDeclMut_sound_spec hfrag hΓ' (hret k') hdFo hself hlowD
            (fun rt as σ Q' X' hinv hpm hs =>
              hmOk.2 (k' + 1) d hdMem rt as σ Q' X' hinv hpm hs)
            hdlSucc hsig.2.1 hsig.2.2
          exact func_wp_cast_roundtrip_mut ha hr hwp
      | true =>
        have hwp := lowerDeclMut_sound_loop hfrag hrtΓ hΓlt (fun j _ => hret j)
          hdFo hfind hself hlowD
          (fun j _ rt as σ Q' X' hinv hpm hs => hmOk.2 j d hdMem rt as σ Q' X' hinv hpm hs)
          hdl hsig.2.1 hsig.2.2
        exact func_wp_cast_roundtrip_mut ha hr hwp

/-- Fixed-point `Env.semScc` soundness for arbitrary cyclic/mutually-recursive FBIP
`inFirstOrderMutFragment` modules linked against `rtC0CoreMod`. -/
public theorem lowerModuleMut_semScc {m : LcModule}
    {progTfs : List Frontend.C0.TFlatFn} {Δ : Nat → HEnv}
    (hfrag : m.inFirstOrderMutFragment = true)
    (hlow : lowerModule m = .ok progTfs)
    (hcyc : LinkRec.checkCyclic (linkLcnfWithRtC0 progTfs) = true)
    (hret : ∀ k, HEnv.RetTyped m (Δ k))
    (hmOk : HModuleMutOkIdx Δ m)
    (Γext : Env := fun _ _ _ _ _ _ _ => False) :
    (∀ k, HCallEnvOk m (Δ k) (Env.semScc (linkLcnfWithRtC0 progTfs) Γext)) ∧
      (∀ d ∈ m.decls, ∀ tf ∈ progTfs, lowerDecl (firstOrderLEnv m) d = .ok tf →
        ∀ k xs mem Q X,
          liftDeclSpec (Δ k d.name) d.params d.retTy xs mem Q X →
          ∀ (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs))
            (hr : tf.toFn.rs = [d.retTy.toTTy]),
            Func.wp (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) tf.toFn.body
              (ha.symm ▸ xs) mem (hr.symm ▸ Q) X) := by
  have hsccOk := lowerModuleMut_moduleSccOk hfrag hlow hcyc hret hmOk Γext
  have hle := moduleSccOk_le_semScc hsccOk
  have hnodup : (linkLcnfWithRtC0 progTfs).namesNodup := by
    simp only [LinkRec.checkCyclic, Bool.and_eq_true] at hcyc
    exact Module.namesNodup_of_checkNamesNodup hcyc.1
  have hmapM := lowerModule_firstOrderMut_decls hfrag hlow
  have hΓ : ∀ k, HCallEnvOk m (Δ k) (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) := by
    intro k
    refine ⟨?_, ?_⟩
    · intro sym as rs xs mem Q X hspec
      rcases hspec with ⟨d, hdMem, hnm, ha, hr, hdl⟩
      obtain ⟨tf, htfMem, htfOk⟩ := (mem_mapM_ok_mut hmapM).1 d hdMem
      have hsig := lowerDecl_sig htfOk
      have hnotRt : ¬mangleLc d.name ∈ rtCoreFnNames :=
        not_rtCoreFnNames_of_decl_mut hfrag hlow hnodup hdMem
      have hfnMem : tf.toFn ∈ (linkLcnfWithRtC0 progTfs).fns := tflatFn_toFn_mem_linked htfMem
      have hasEq : tf.toFn.as = as := hsig.2.1.trans ha
      have hrsEq : tf.toFn.rs = rs := hsig.2.2.trans hr
      have hsigMem : (sym, as, rs) ∈ (linkLcnfWithRtC0 progTfs).fns.map Fn.sig := by
        rw [List.mem_map]
        refine ⟨tf.toFn, hfnMem, ?_⟩
        change (tf.toFn.name, tf.toFn.as, tf.toFn.rs) = (sym, as, rs)
        rw [hasEq, hrsEq]
        change (tf.name, as, rs) = (sym, as, rs)
        rw [hsig.1, hnm]
      refine hle (rtC0CoreMod.fns.length + k) sym as rs xs mem Q X ⟨hsigMem, ?_⟩
      have hnotLt : ¬(rtC0CoreMod.fns.length + k < rtC0CoreMod.fns.length) := by omega
      simp only [lowerSccRecEnv, hnotLt, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [← hnm]
      exact (linkRtC0Env_prog _ hnotRt).mpr ⟨d, hdMem, rfl, ha, hr, hdl⟩
    · intro f as rs xs mem Q X ⟨hsig, hcore⟩
      have hall :=
        (List.all_eq_true.mp rtCoreCallSigs_subset_rtC0CoreMod_sigs_mut) (f, as, rs) hsig
      have hmemSig : (f, as, rs) ∈ rtC0CoreMod.fns.map Fn.sig := decide_eq_true_iff.mp hall
      rw [List.mem_map] at hmemSig
      obtain ⟨g, hgMem, hgSig⟩ := hmemSig
      have hgPosLt : posFnMut rtC0CoreMod.fns g < rtC0CoreMod.fns.length :=
        posFnMut_lt_length hgMem
      have hgInTake : g ∈ rtC0CoreMod.fns.take (posFnMut rtC0CoreMod.fns g + 1) :=
        mem_take_succ_posFnMut rtC0CoreMod_fns_names_nodup hgMem
      have hgLinked : g ∈ (linkLcnfWithRtC0 progTfs).fns := by
        rw [linkLcnfWithRtC0_fns_eq]; exact List.mem_append_left _ hgMem
      have hsigM : (f, as, rs) ∈ (linkLcnfWithRtC0 progTfs).fns.map Fn.sig := by
        rw [List.mem_map]
        exact ⟨g, hgLinked, hgSig⟩
      refine hle (posFnMut rtC0CoreMod.fns g) f as rs xs mem Q X ⟨hsigM, ?_⟩
      simp only [lowerSccRecEnv, hgPosLt, ↓reduceIte, Env.restrict]
      rw [← hgSig]
      exact ⟨List.mem_map_of_mem hgInTake, by cases hgSig; exact hcore⟩
  refine ⟨hΓ, fun d hdMem tf _ hlowD k xs mem Q X hspec ha hr => ?_⟩
  have hfrag' := hfrag
  simp only [LcModule.inFirstOrderMutFragment, Bool.and_eq_true, List.all_eq_true] at hfrag'
  have hdFo := hfrag'.2 d hdMem
  have hfind := find_name_eq_some_nodup_mut (nodup_of_symsNodup hfrag'.1.1) hdMem
  cases hself : hasSelfTail d.name d.params.length d.body with
  | false =>
    cases k with
    | zero =>
      have hΓ0 : HCallEnvOk m HEnv.bot (Env.semScc (linkLcnfWithRtC0 progTfs) Γext) :=
        HCallEnvOk_bot (hΓ 0).2
      exact lowerDeclMut_sound_spec hfrag hΓ0 (HEnv.RetTyped_bot m) hdFo hself hlowD
        (fun rt as σ Q' X' hinv hpm hs => hmOk.2 0 d hdMem rt as σ Q' X' hinv hpm hs)
        hspec ha hr
    | succ k' =>
      exact lowerDeclMut_sound_spec hfrag (hΓ k') (hret k') hdFo hself hlowD
        (fun rt as σ Q' X' hinv hpm hs => hmOk.2 (k' + 1) d hdMem rt as σ Q' X' hinv hpm hs)
        hspec ha hr
  | true =>
    exact lowerDeclMut_sound_loop hfrag (hΓ k).2 (fun j _ => hΓ j) (fun j _ => hret j)
      hdFo hfind hself hlowD
      (fun j _ rt as σ Q' X' hinv hpm hs => hmOk.2 j d hdMem rt as σ Q' X' hinv hpm hs)
      hspec ha hr

/-! ## 2. Bridges From `Sem.H.HWp`, `HModuleOk`, `hOfP`, and `hOfPIdx` -/

mutual
/-- On code whose mutations use only `.isShared` and `.oset`, `HWp` implies `HWpMut` directly. -/
private theorem hwp_to_hwpMut_of_osetOnly {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} :
    ∀ (c : LcCode) {J₁ J₂ : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {σ : HState},
      c.isOsetOnlyMut = true →
      HJEnv.le J₁ J₂ →
      HWp Δ rt retTy J₁ ρ Q X c σ →
      HWpMut Δ rt retTy J₂ ρ Q X c σ
  | .let_ x ty v k, _, _, ρ, Q, X, σ, hc, hJ, hwp => by
    dsimp only [LcCode.isOsetOnlyMut] at hc
    dsimp only [HWp] at hwp
    dsimp only [HWpMut]
    exact HVal.wp_conseq (fun _ _ _ _ _ h => h)
      (fun r σ' hr => hwp_to_hwpMut_of_osetOnly k hc hJ hr)
      (fun _ _ hx => hx) hwp
  | .jp j ps body k, J₁, J₂, ρ, Q, X, σ, hc, hJ, hwp => by
    dsimp only [LcCode.isOsetOnlyMut] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [HWp] at hwp
    dsimp only [HWpMut]
    intro Jj hJj
    have hJ' : HJEnv.le (J₁.set j Jj) (J₂.set j Jj) := HJEnv.le_set hJ j Jj
    refine hwp_to_hwpMut_of_osetOnly k hc.2 hJ' (hwp Jj fun as σ' hpm hb => ?_)
    exact hJj as σ' hpm (hwp_to_hwpMut_of_osetOnly body hc.1 hJ' hb)
  | .jmp j as, _, _, ρ, _, _, σ, _, hJ, hwp => by
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases hev : ρ.evalArgsOwn as with
    | none => rw [hev] at hwp; exact False.elim hwp
    | some ws => rw [hev] at hwp; exact hJ j ws σ hwp
  | .cases x alts, _, _, ρ, Q, X, σ, hc, hJ, hwp => by
    dsimp only [LcCode.isOsetOnlyMut] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    rcases hwp with ⟨tag, htag, halts⟩
    obtain ⟨hd, hcAlts⟩ := hwpAlts_to_hwpMutAlts_of_osetOnly tag alts hc hJ
    exact ⟨tag, htag, hcAlts (fun σ' h => hd σ' h) σ halts⟩
  | .ret _, _, _, _, _, _, _, _, _, hwp => hwp
  | .unreach, _, _, _, _, _, _, _, _, hwp => hwp
  | .oset x i y k, _, _, ρ, Q, X, σ, hc, hJ, hwp => by
    dsimp only [LcCode.isOsetOnlyMut] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      cases hgy : (ρ.evalArgAt y .tobject).bind Word.toBV64? with
      | none => rw [hgx, hgy] at hwp; exact False.elim hwp
      | some yv =>
        rw [hgx, hgy] at hwp; dsimp only at hwp ⊢
        rcases hwp with ⟨idx, hidx, ha, ht, hi, hk⟩
        exact ⟨idx, hidx, ha, ht, hi, hwp_to_hwpMut_of_osetOnly k hc hJ hk⟩
  | .uset _ _ _ _, _, _, _, _, _, _, hc, _, _ => by cases hc
  | .sset _ _ _ _ _ _, _, _, _, _, _, _, hc, _, _ => by cases hc
  | .setTag _ _ _, _, _, _, _, _, _, hc, _, _ => by cases hc
  | .del _ _, _, _, _, _, _, _, hc, _, _ => by cases hc
  | .inc x n chk k, _, _, ρ, Q, X, σ, hc, hJ, hwp => by
    dsimp only [LcCode.isOsetOnlyMut] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases h : ρ.getTypedBV64? x with
    | none => rw [h] at hwp; exact False.elim hwp
    | some p =>
      rcases p with ⟨ty, addr⟩
      rw [h] at hwp; dsimp only at hwp ⊢
      by_cases h1 : (!ty.needsRc || n == 0) = true
      · rw [ite_eq_left h1] at hwp ⊢
        exact hwp_to_hwpMut_of_osetOnly k hc hJ hwp
      · rw [ite_eq_right h1] at hwp ⊢
        by_cases h2 : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left h2] at hwp ⊢
          exact ⟨hwp.1, hwp.2.1, hwp_to_hwpMut_of_osetOnly k hc hJ hwp.2.2⟩
        · rw [ite_eq_right h2] at hwp ⊢
          rcases hwp with ⟨idx, hidx, ha, hwf, hrc, hk⟩
          exact ⟨idx, hidx, ha, hwf, hrc, hwp_to_hwpMut_of_osetOnly k hc hJ hk⟩
  | .dec x n chk k, _, _, ρ, Q, X, σ, hc, hJ, hwp => by
    dsimp only [LcCode.isOsetOnlyMut] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases h : ρ.getTypedBV64? x with
    | none => rw [h] at hwp; exact False.elim hwp
    | some p =>
      rcases p with ⟨ty, addr⟩
      rw [h] at hwp; dsimp only at hwp ⊢
      exact HDecN_mono (fun _ hk => hwp_to_hwpMut_of_osetOnly k hc hJ hk) n σ hwp

private theorem hwpAlts_to_hwpMutAlts_of_osetOnly {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J₁ J₂ : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)),
      LcAlts.isOsetOnlyMut alts = true →
      HJEnv.le J₁ J₂ →
      (∀ σ', HWpDfltAlts Δ rt retTy J₁ ρ Q X alts σ' →
        HWpMutDfltAlts Δ rt retTy J₂ ρ Q X alts σ') ∧
      ∀ {k1 k2 : HState → Prop}, (∀ σ', k1 σ' → k2 σ') →
        ∀ σ', HWpCtorAlts Δ rt retTy J₁ ρ Q X tag alts k1 σ' →
          HWpMutCtorAlts Δ rt retTy J₂ ρ Q X tag alts k2 σ'
  | [], _, _ => ⟨fun _ h => h, fun hk σ' h => hk σ' h⟩
  | (p, b) :: rest, hc, hJ => by
    dsimp only [LcAlts.isOsetOnlyMut] at hc; rw [Bool.and_eq_true] at hc
    obtain ⟨hd, hcRest⟩ := hwpAlts_to_hwpMutAlts_of_osetOnly tag rest hc.2 hJ
    constructor
    · intro σ' h
      cases p with
      | dflt => exact hwp_to_hwpMut_of_osetOnly b hc.1 hJ h
      | ctor _ _ => exact hd σ' h
    · intro k1 k2 hk σ' h
      cases p with
      | dflt => exact hcRest hk σ' h
      | ctor ci _ =>
        dsimp only [HWpCtorAlts, HWpMutCtorAlts] at h ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at h ⊢
          exact hwp_to_hwpMut_of_osetOnly b hc.1 hJ h
        · rw [ite_eq_right hci] at h ⊢
          exact hcRest hk σ' h
end

/-- Bridge from `HModuleOk` to `HModuleMutOk` for `.isShared` + `.oset` modules. -/
public theorem hModuleOk_to_hModuleMutOk_of_osetOnly {Δ : HEnv} {m : LcModule}
    (hoset : m.isOsetOnlyMut = true) (hok : HModuleOk Δ m) :
    HModuleMutOk Δ m := by
  intro d hd rt as σ Q X hinv hpm hΔ
  simp only [LcModule.isOsetOnlyMut, List.all_eq_true] at hoset
  exact hwp_to_hwpMut_of_osetOnly d.body (hoset d hd) (fun _ _ _ h => h)
    (hok d hd rt as σ Q X hinv hpm hΔ)

/-- Bridge from `HModuleOkIdx` to `HModuleMutOkIdx` for `.isShared` + `.oset` modules. -/
public theorem hModuleOkIdx_to_hModuleMutOkIdx_of_osetOnly {Δ : Nat → HEnv} {m : LcModule}
    (hoset : m.isOsetOnlyMut = true) (hok : HModuleOkIdx Δ m) :
    HModuleMutOkIdx Δ m := by
  simp only [LcModule.isOsetOnlyMut, List.all_eq_true] at hoset
  refine ⟨hok.1, fun k d hd rt as σ Q X hinv hpm hΔ => ?_⟩
  exact hwp_to_hwpMut_of_osetOnly d.body (hoset d hd) (fun _ _ _ h => h)
    (hok.2 k d hd rt as σ Q X hinv hpm hΔ)

private theorem evalArgsOwn_length_mut {ρ : HValEnv} :
    ∀ {as : List LcArg} {ws : List Word},
      ρ.evalArgsOwn as = some ws → ws.length = as.length
  | [], ws, h => by simp [HValEnv.evalArgsOwn] at h; subst h; rfl
  | a :: rest, ws, h => by
    dsimp only [HValEnv.evalArgsOwn] at h
    cases ha : ρ.evalArgOwn a with
    | none => simp [ha] at h
    | some w =>
      cases hr : ρ.evalArgsOwn rest with
      | none => simp [ha, hr] at h
      | some ws' =>
        simp only [ha, hr, Option.some.injEq] at h
        subst h
        simp [evalArgsOwn_length_mut hr]

private theorem lcnfObj_ctor_wf_mut {p : BitVec 64} {ci : LcCtor} {vs : List (BitVec 64)}
    {scal : List UInt8}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0) (hvlen : vs.length = ci.size)
    (hcidx : ci.cidx ≤ 244) (hsz : ci.size < 256)
    (hmin : rtMinObjBytes ≤ ci.byteSize) (hmax : ci.byteSize < 65536)
    (hscal : scal.length = 8 * ci.usize + ci.ssize) :
    ({ addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
       fields := vs, scalarData := scal } : LcnfObj).Wf := by
  have h1 : ci.cidx ≠ closureTag := by unfold closureTag; omega
  have h2 : ci.cidx ≠ arrayTag := by unfold arrayTag; omega
  have h3 : ci.cidx ≠ sarrayTag := by unfold sarrayTag; omega
  have h4 : ci.cidx ≠ stringTag := by unfold stringTag; omega
  have h5 : ci.cidx ≠ mpzTag := by unfold mpzTag; omega
  have hbAlign : ci.byteSize % 8 = 0 := by
    unfold LcCtor.byteSize
    omega
  have hbGe : 8 + 8 * vs.length + scal.length ≤ ci.byteSize := by
    unfold LcCtor.byteSize
    omega
  unfold LcnfObj.Wf LcnfObj.totalBytes
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  exact ⟨hp0, hp8, by decide, hmax, hsz, by omega, hmin,
    by unfold rtMaxObjBytes; omega, hbAlign, hcidx, hvlen, hbGe, hbAlign⟩

private theorem lcnfObj_boxU64_wf_mut {p : BitVec 64} {v : BitVec 64}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0) :
    ({ addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
       scalarData := writeNatLE v.toNat 8 } : LcnfObj).Wf := by
  have hlen8 : (writeNatLE v.toNat 8).length = 8 := writeNatLE_length _ 8
  unfold LcnfObj.Wf LcnfObj.totalBytes
  simp only [closureTag, arrayTag, sarrayTag, stringTag, mpzTag, Nat.reduceEqDiff, ↓reduceIte,
    List.length_nil, hlen8]
  exact ⟨hp0, hp8, by decide, by decide, by decide, by decide,
    by unfold rtMinObjBytes; decide, by unfold rtMaxObjBytes; decide,
    by decide, by decide, trivial, by decide, by decide⟩

private theorem lcnfObj_wf_set_fields {o : LcnfObj} (hwf : o.Wf) (i : Nat) (yv : BitVec 64) :
    ({ o with fields := o.fields.set i yv } : LcnfObj).Wf := by
  unfold LcnfObj.Wf LcnfObj.totalBytes at hwf ⊢
  simpa [List.length_set] using hwf

private theorem lcnfObj_wf_set_scalar {o : LcnfObj} (hwf : o.Wf)
    {bOff : Nat} {patch : List UInt8} (hoff : bOff + patch.length ≤ o.scalarData.length) :
    ({ o with scalarData := writeBytesAt o.scalarData bOff patch } : LcnfObj).Wf := by
  have hlen := writeBytesAt_length hoff
  unfold LcnfObj.Wf LcnfObj.totalBytes at hwf ⊢
  simpa [hlen] using hwf

private theorem lcnfObj_wf_set_tag {o : LcnfObj} (hwf : o.Wf) (htag : o.tag ≤ 244)
    {cidx : Nat} (hcidx : cidx ≤ 244) :
    ({ o with tag := cidx } : LcnfObj).Wf := by
  have ho1 : o.tag ≠ closureTag := by unfold closureTag; omega
  have ho2 : o.tag ≠ arrayTag := by unfold arrayTag; omega
  have ho3 : o.tag ≠ sarrayTag := by unfold sarrayTag; omega
  have ho4 : o.tag ≠ stringTag := by unfold stringTag; omega
  have ho5 : o.tag ≠ mpzTag := by unfold mpzTag; omega
  have hc1 : cidx ≠ closureTag := by unfold closureTag; omega
  have hc2 : cidx ≠ arrayTag := by unfold arrayTag; omega
  have hc3 : cidx ≠ sarrayTag := by unfold sarrayTag; omega
  have hc4 : cidx ≠ stringTag := by unfold stringTag; omega
  have hc5 : cidx ≠ mpzTag := by unfold mpzTag; omega
  unfold LcnfObj.Wf LcnfObj.totalBytes at hwf ⊢
  simp only [ho1, ho2, ho3, ho4, ho5, hc1, hc2, hc3, hc4, hc5, ↓reduceIte] at hwf ⊢
  exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, by omega,
    hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1,
    hcidx, hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1,
    hwf.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem objs_wf_set {objs : List LcnfObj} (hwf : ∀ o ∈ objs, o.Wf)
    (idx : Nat) {o' : LcnfObj} (ho' : o'.Wf) :
    ∀ o ∈ objs.set idx o', o.Wf := by
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
  rw [List.length_set] at hk
  by_cases hki : k = idx
  · subst hki; rw [List.getElem_set_self]; exact ho'
  · rw [List.getElem_set_ne (Ne.symm hki)]; exact hwf _ (List.getElem_mem hk)

private theorem objs_wf_eraseIdx {objs : List LcnfObj} (hwf : ∀ o ∈ objs, o.Wf) (idx : Nat) :
    ∀ o ∈ objs.eraseIdx idx, o.Wf := by
  rw [List.eraseIdx_eq_take_drop_succ]
  intro o ho
  rcases List.mem_append.mp ho with h1 | h2
  · exact hwf o (List.mem_of_mem_take h1)
  · exact hwf o (List.mem_of_mem_drop h2)

private theorem hDecN_objsWf_step {addr : BitVec 64} {ty : LcTy} {chk : Bool}
    {K₁ K₂ : HState → Prop}
    (hK : ∀ σ', (∀ o ∈ σ'.objs, o.Wf) → K₁ σ' → K₂ σ') :
    ∀ (n : Nat) {σ : HState}, (∀ o ∈ σ.objs, o.Wf) →
      HDecN addr ty chk n K₁ σ → HDecN addr ty chk n K₂ σ
  | 0, σ, hwf, h => hK σ hwf h
  | n + 1, σ, hwf, ⟨hpre, hcont⟩ => by
    refine ⟨hpre, fun σ' hrel => hDecN_objsWf_step hK n ?_ (hcont σ' hrel)⟩
    dsimp only [HDec1Rel] at hrel
    by_cases h1 : (!ty.needsRc) = true
    · simp only [h1, ↓reduceIte] at hrel; subst hrel; exact hwf
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrel
      by_cases h2 : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left h2] at hrel; subst hrel; exact hwf
      · rw [ite_eq_right h2] at hrel
        rcases hrel with ⟨_, _, _, _, rfl⟩ | ⟨idx, hidx, _, hgt1, rfl⟩ | ⟨_, _, _, _, _, hcold⟩
        · exact hwf
        · refine objs_wf_set hwf idx (lcnfObjWf_withRc (hwf _ (List.getElem_mem hidx)) ?_)
          rw [BitVec.toInt_eq_toNat_cond] at hgt1 ⊢
          have hgtNat : 1 < (σ.objs[idx]'hidx).rc.toNat := by split at hgt1 <;> omega
          have hlt231 : (σ.objs[idx]'hidx).rc.toNat < 2 ^ 31 := by split at hgt1 <;> omega
          have hsubNat : ((σ.objs[idx]'hidx).rc - 1#32).toNat =
              (σ.objs[idx]'hidx).rc.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le]
            · rfl
            · rw [BitVec.le_def]; change 1 ≤ _; omega
          rw [hsubNat]
          split <;> omega
        · exact fun o' ho' => (hcold.2.2.2.2.1 o' ho').1

private theorem dite_opt_some_mut {α : Type} {c : Prop} [Decidable c]
    {t : c → Option α} {e : ¬c → Option α} {v : α} {P : Prop}
    (ht : ∀ hc : c, t hc = some v → P) (he : ∀ hnc : ¬c, e hnc = some v → P)
    (h : dite c t e = some v) : P := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private theorem uintWidth?_cases_mut {ty : String} {w : Nat} (hw : uintWidth? ty = some w) :
    (ty = "UInt8" ∧ w = 8) ∨ (ty = "UInt16" ∧ w = 16) ∨
    (ty = "UInt32" ∧ w = 32) ∨ (ty = "UInt64" ∧ w = 64) ∨
    (ty = "USize" ∧ w = 64) := by
  unfold uintWidth? uintWidth?.match_1 at hw
  exact dite_opt_some_mut (fun h hw => by subst h; cases hw; exact Or.inl ⟨rfl, rfl⟩) (fun _ =>
    dite_opt_some_mut (fun h hw => by subst h; cases hw; exact Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ =>
    dite_opt_some_mut (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun _ =>
    dite_opt_some_mut (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (fun _ =>
    dite_opt_some_mut (fun h hw => by
      subst h; cases hw; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      (fun _ hw => by cases hw))))) hw

private theorem isObjsWfSafePrim_cases {f : String} {n : Nat}
    (h : isObjsWfSafePrim f n = true) :
    splitDot f = ["System", "Platform", "getNumBits"] ∨
    splitDot f = ["getObjTagNat"] ∨
    splitDot f = ["outOfBounds", "_redArg"] ∨
    ∃ ty op w, splitDot f = [ty, op] ∧ uintWidth? ty = some w ∧
      op ≠ "ofNat" ∧ op ≠ "ofNatLT" ∧ op ≠ "ofBitVec" ∧
      op ≠ "repr" ∧ op ≠ "toNat" ∧ op ≠ "toBitVec" := by
  unfold isObjsWfSafePrim at h
  rcases hsp : splitDot f with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
    rw [hsp] at h <;> dsimp only at h
  · cases h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inr (Or.inl (h.1 ▸ rfl))
  · by_cases hob : (p0 == "outOfBounds" && p1 == "_redArg") = true
    · simp only [ Bool.and_eq_true, beq_iff_eq] at hob
      exact Or.inr (Or.inr (Or.inl (hob.1 ▸ hob.2 ▸ rfl)))
    · simp only [hob, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : uintWidth? p0 with
      | none => rw [hu] at h; cases h
      | some w =>
        rw [hu] at h; dsimp only at h
        simp only [Bool.and_eq_true, bne_iff_ne] at h
        rcases h with ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
        exact Or.inr (Or.inr (Or.inr ⟨p0, p1, w, rfl, hu, c1, c2, c3, c4, c5, c6⟩))
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩
    exact Or.inl rfl
  · cases h

private theorem hUintPrimWp_pure_objsWf {rt : BitVec 64} {w : Nat} {op : String}
    {ws : List Word} {K : HPost} {σ : HState}
    (h1 : op ≠ "ofNat") (h2 : op ≠ "ofNatLT") (h3 : op ≠ "ofBitVec")
    (h5 : op ≠ "toNat") (h6 : op ≠ "toBitVec")
    (hwf : ∀ o ∈ σ.objs, o.Wf)
    (hwp : HUintPrimWp rt w op ws K σ) :
    HUintPrimWp rt w op ws (fun r σ' => (∀ o ∈ σ'.objs, o.Wf) ∧ K r σ') σ := by
  unfold HUintPrimWp at hwp ⊢
  cases hpure : uintPure? w op ws with
  | some r => dsimp only; exact ⟨hwf, by rw [hpure] at hwp; exact hwp⟩
  | none =>
    rw [hpure] at hwp
    dsimp only at hwp
    unfold HUintPrimWp.match_3 at hwp
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
      dite_eq_right h5, dite_eq_right h6] at hwp
    exact False.elim hwp

private theorem hPrim_objsWfSafe_step {rt : BitVec 64} {f : String} {ws : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (hprim : isObjsWfSafePrim f ws.length = true)
    (hwf : ∀ o ∈ σ.objs, o.Wf)
    (hwp : HPrim.wp rt f ws K X σ) :
    HPrim.wp rt f ws (fun r σ' => (∀ o ∈ σ'.objs, o.Wf) ∧ K r σ') X σ := by
  rcases isObjsWfSafePrim_cases hprim with
    hsp | hsp | hsp | ⟨ty, op, w, hsp, hu, c1, c2, c3, c4, c5, c6⟩
  · unfold HPrim.wp at hwp ⊢
    rw [hsp] at hwp ⊢
    exact ⟨hwf, hwp⟩
  · unfold HPrim.wp at hwp ⊢
    rw [hsp] at hwp ⊢
    have hstep : ∀ wx? : Option Word,
        (match wx?.bind Word.toBV64? with
         | some x =>
           if (x &&& 1#64) ≠ 0#64 then K (Word.i64 x) σ
           else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
             K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ
         | none => False) →
        (match wx?.bind Word.toBV64? with
         | some x =>
           if (x &&& 1#64) ≠ 0#64 then (∀ o ∈ σ.objs, o.Wf) ∧ K (Word.i64 x) σ
           else ∃ o ∈ σ.objs, o.addr = x ∧ o.Wf ∧
             ((∀ o' ∈ σ.objs, o'.Wf) ∧
               K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ)
         | none => False) := by
      intro wx? h'
      cases hw : wx?.bind Word.toBV64? with
      | none => rw [hw] at h'; exact False.elim h'
      | some x =>
        rw [hw] at h'; dsimp only at h' ⊢
        by_cases hsc : (x &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h' ⊢; exact ⟨hwf, h'⟩
        · rw [ite_eq_right hsc] at h' ⊢
          rcases h' with ⟨o, hm, ha, how, hk⟩
          exact ⟨o, hm, ha, how, hwf, hk⟩
    exact hstep _ hwp
  · unfold HPrim.wp at hwp ⊢
    rw [hsp] at hwp ⊢
    cases ws with
    | nil => exact False.elim hwp
    | cons w0 rest =>
      cases rest with
      | cons _ _ => exact False.elim hwp
      | nil =>
        change (match w0.toBV64? with | none => False | some v => _) at hwp ⊢
        cases hv : w0.toBV64? with
        | none => rw [hv] at hwp; exact False.elim hwp
        | some v =>
          rw [hv] at hwp; dsimp only at hwp ⊢
          refine ⟨hwp.1, ?_, hwp.2⟩
          by_cases hsc : v = 0#64 ∨ (v &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hsc]; exact hwf
          · rw [ite_eq_right hsc]; simp only [List.mem_map]
            rintro _ ⟨o, ho, rfl⟩
            by_cases ha : o.addr = v
            · rw [ite_eq_left ha]
              unfold incRcVal
              by_cases hrc : 0 < o.rc.toInt ∧ o.rc.toInt < 2147483647
              · rw [ite_eq_left hrc]
                refine lcnfObjWf_withRc (hwf o ho) ?_
                rcases hrc with ⟨hgt0, hltMax⟩
                rw [BitVec.toInt_eq_toNat_cond] at hgt0 hltMax ⊢
                have hlt : o.rc.toNat < 2147483647 := by split at hgt0 <;> split at hltMax <;> omega
                have hadd : (o.rc + 1#32).toNat = o.rc.toNat + 1 := by
                  rw [BitVec.toNat_add]; change (o.rc.toNat + 1) % 4294967296 = _; omega
                rw [hadd]
                split <;> omega
              · rw [ite_eq_right hrc]
                exact hwf o ho
            · rw [ite_eq_right ha]
              exact hwf o ho
  · have hr : (op == "repr") = false := beq_false_of_ne c4
    have hEq : ∀ K', HPrim.wp rt f ws K' X σ = HUintPrimWp rt w op ws K' σ := fun K' => by
      unfold HPrim.wp; rw [hsp]
      rcases uintWidth?_cases_mut hu with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (change (if op == "repr" then _ else HUintPrimWp rt _ op ws K' σ) = _
         rw [hr]; rfl)
    rw [hEq] at hwp ⊢
    exact hUintPrimWp_pure_objsWf c1 c2 c3 c5 c6 hwf hwp

private theorem hVal_objsWfSafe_step {decls : List LcDecl} {Δ : HEnv} {rt : BitVec 64}
    {ρ : HValEnv} {ty : LcTy} {v : LcVal} {K : HPost} {X : HXPost} {σ : HState}
    (hΔ : HEnvPreservesObjsWf decls Δ)
    (hv : v.objsWfSafe decls = true)
    (hwf : ∀ o ∈ σ.objs, o.Wf)
    (hwp : HVal.wp Δ rt ρ ty v K X σ) :
    HVal.wp Δ rt ρ ty v (fun r σ' => (∀ o ∈ σ'.objs, o.Wf) ∧ K r σ') X σ := by
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [HVal.wp] at hwp ⊢
      by_cases hlt : n < 2 ^ 63
      · simp only [hlt, ↓reduceIte] at hwp ⊢; exact ⟨hwf, hwp⟩
      · simp only [hlt, ↓reduceIte] at hwp ⊢
        rcases hwp with ⟨h1, h2, h3, h4, h5, hk⟩
        refine ⟨h1, h2, h3, h4, h5, fun p st' objs' a1 a2 a3 a4 a5 a6 a7 =>
          ⟨?_, hk p st' objs' a1 a2 a3 a4 a5 a6 a7⟩⟩
        rcases a7 with ⟨rfl, _⟩ | ⟨newObj, rfl, _, hnewWf, _⟩
        · exact hwf
        · intro o ho; rcases List.mem_cons.mp ho with rfl | ho'
          · exact hnewWf
          · exact hwf o ho'
    | scalar _ => exact ⟨hwf, hwp⟩
    | str _ =>
      dsimp only [HVal.wp] at hwp ⊢
      rcases hwp with ⟨h1, h2, h3, h4, h5, h6, hk⟩
      refine ⟨h1, h2, h3, h4, h5, h6, fun p st' objs' a1 a2 a3 a4 a5 a6 =>
        ⟨?_, hk p st' objs' a1 a2 a3 a4 a5 a6⟩⟩
      rcases a6 with ⟨rfl, _⟩ | ⟨newObj, rfl, _, hnewWf, _⟩
      · exact hwf
      · intro o ho; rcases List.mem_cons.mp ho with rfl | ho'
        · exact hnewWf
        · exact hwf o ho'
  | erased => exact ⟨hwf, hwp⟩
  | ctor ci as =>
    dsimp only [HVal.wp] at hwp ⊢
    by_cases hsc : ci.isScalar = true
    · simp only [hsc, ↓reduceIte] at hwp ⊢; exact ⟨hwf, hwp⟩
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hwp ⊢
      cases hev : ρ.evalObjArgs as with
      | none => rw [hev] at hwp; exact False.elim hwp
      | some vs =>
        rw [hev] at hwp; dsimp only at hwp ⊢
        rcases hwp with ⟨h1, h2, h3, h4, h5, h6, hk⟩
        refine ⟨h1, h2, h3, h4, h5, h6, fun p st' scal a1 a2 a3 a4 a5 a6 a7 =>
          ⟨?_, hk p st' scal a1 a2 a3 a4 a5 a6 a7⟩⟩
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho'
        · exact lcnfObj_ctor_wf_mut a1 a2 h1 h2 h3 h4 h5 a7
        · exact hwf o ho'
  | oproj _ x =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      rw [hgx] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨o, ho, ha, ht, hi, hk⟩
      exact ⟨o, ho, ha, ht, hi, hwf, hk⟩
  | uproj _ x =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      rw [hgx] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨o, ho, ha, how, ht, hle, hoff, hk⟩
      exact ⟨o, ho, ha, how, ht, hle, hoff, hwf, hk⟩
  | sproj _ _ x =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      rw [hgx] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨o, ho, ha, how, ht, hle, hoff, hk⟩
      exact ⟨o, ho, ha, how, ht, hle, hoff, hwf, hk⟩
  | unbox x =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      rw [hgx] at hwp; dsimp only at hwp ⊢
      cases ty <;> try exact ⟨hwf, hwp⟩
      all_goals
        rcases hwp with ⟨o, ho, ha, how, ht, hf, hs, hk⟩
        exact ⟨o, ho, ha, how, ht, hf, hs, hwf, hk⟩
  | isShared x =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      rw [hgx] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨o, ho, ha, hk⟩
      exact ⟨o, ho, ha, hwf, hk⟩
  | box t x =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hev : ρ.evalArgAt (.var x) t with
    | none => rw [hev] at hwp; exact False.elim hwp
    | some w =>
      rw [hev] at hwp; dsimp only at hwp ⊢
      cases t <;> try exact ⟨hwf, hwp⟩
      case uint8 | uint16 | uint32 =>
        dsimp only at hwp ⊢
        cases hw : (w.toWidth 64).bind Word.toBV64? with
        | none => rw [hw] at hwp; exact False.elim hwp
        | some x64 => rw [hw] at hwp; exact ⟨hwf, hwp⟩
      case uint64 | usize | float =>
        dsimp only at hwp ⊢
        cases hw : w.toBV64? with
        | none => rw [hw] at hwp; exact False.elim hwp
        | some v =>
          rw [hw] at hwp; dsimp only at hwp ⊢
          rcases hwp with ⟨h1, hk⟩
          refine ⟨h1, fun p st' a1 a2 a3 a4 a5 a6 => ⟨?_, hk p st' a1 a2 a3 a4 a5 a6⟩⟩
          intro o ho
          rcases List.mem_cons.mp ho with rfl | ho'
          · exact lcnfObj_boxU64_wf_mut a1 a2
          · exact hwf o ho'
  | fap f as =>
    dsimp only [LcVal.objsWfSafe] at hv
    dsimp only [HVal.wp] at hwp ⊢
    cases hev : ρ.evalArgsOwn as with
    | none => rw [hev] at hwp; exact False.elim hwp
    | some ws =>
      rw [hev] at hwp; dsimp only at hwp ⊢
      by_cases hfind : (decls.find? (·.name == f)).isSome = true
      · rw [ite_eq_left hfind, Bool.not_eq_true'] at hv
        rw [hv] at hwp ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hwp ⊢
        by_cases hreg : as.length ≤ regArgs
        · rw [ite_eq_left hreg] at hwp ⊢
          rcases hwp with ⟨P, E, hcall, hP, hE⟩
          refine ⟨fun r σ' => (∀ o ∈ σ'.objs, o.Wf) ∧ P r σ', E,
            hΔ f hfind ws σ P E hwf hcall, ?_, hE⟩
          intro r σ' ⟨hwf', hrP⟩
          obtain ⟨r', hrw, hK⟩ := hP r σ' hrP
          exact ⟨r', hrw, hwf', hK⟩
        · rw [ite_eq_right hreg] at hwp ⊢
          intro extraArgs' hlen
          obtain ⟨P, E, hcall, hP, hE⟩ := hwp extraArgs' hlen
          refine ⟨fun r σ' => (∀ o ∈ σ'.objs, o.Wf) ∧ P r σ', E,
            hΔ f hfind ws _ P E hwf hcall, ?_, hE⟩
          intro r σ' ⟨hwf', hrP⟩
          obtain ⟨r', hrw, hK⟩ := hP r σ' hrP
          exact ⟨r', hrw, hwf', hK⟩
      · rw [ite_eq_right hfind] at hv
        have hisPrim : isPrimName f = true := by
          rcases isObjsWfSafePrim_cases hv with hsp | hsp | hsp | ⟨ty, op, w, hsp, hu, _⟩
          · unfold isPrimName; rw [hsp]; rfl
          · unfold isPrimName; rw [hsp]; rfl
          · unfold isPrimName; rw [hsp]; rfl
          · unfold isPrimName; rw [hsp]
            rcases uintWidth?_cases_mut hu with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        have hlenEq : ws.length = as.length := evalArgsOwn_length_mut hev
        rw [ite_eq_left hisPrim] at hwp ⊢
        exact hPrim_objsWfSafe_step (hlenEq.symm ▸ hv) hwf hwp
  | ap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ => cases hv

mutual
/-- For any `c.objsWfSafe decls = true` code running from a heap satisfying `∀ o ∈ σ.objs, o.Wf`
under a `HEnvPreservesObjsWf` call environment, `HWp` implies `HWpMut` across all 6 FBIP ops
(`.isShared`, `.oset`, `.uset`, `.sset`, `.setTag`, `.del`). -/
private theorem hwp_to_hwpMut_of_objsWf {decls : List LcDecl} {Δ : HEnv}
    (hΔ : HEnvPreservesObjsWf decls Δ) {rt : BitVec 64} {retTy : LcTy} :
    ∀ (c : LcCode) {J₁ J₂ : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {σ : HState},
      c.objsWfSafe decls = true →
      (∀ j ws σ', J₁ j ws σ' → (∀ o ∈ σ'.objs, o.Wf) → J₂ j ws σ') →
      (∀ o ∈ σ.objs, o.Wf) →
      HWp Δ rt retTy J₁ ρ Q X c σ →
      HWpMut Δ rt retTy J₂ ρ Q X c σ
  | .let_ x ty v k, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    have hstep := hVal_objsWfSafe_step hΔ hc.1 hwf hwp
    exact HVal.wp_conseq (HEnv.le_refl Δ)
      (fun r σ' ⟨hwf', hk⟩ => hwp_to_hwpMut_of_objsWf hΔ k hc.2 hJ hwf' hk)
      (fun _ _ hx => hx) hstep
  | .jp j ps body k, J₁, J₂, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    intro Jj hJj
    let Jj_src : List Word → HState → Prop := fun as σ' =>
      (∀ o ∈ σ'.objs, o.Wf) → Jj as σ'
    have hJ' : ∀ i ws σ', (J₁.set j Jj_src) i ws σ' → (∀ o ∈ σ'.objs, o.Wf) →
        (J₂.set j Jj) i ws σ' := by
      intro i ws σ' hi hwf'
      dsimp only [HJEnv.set] at hi ⊢
      by_cases hij : i = j
      · simp [hij] at hi ⊢; exact hi hwf'
      · simp [hij] at hi ⊢; exact hJ i ws σ' hi hwf'
    refine hwp_to_hwpMut_of_objsWf hΔ k hc.2 hJ' hwf (hwp Jj_src fun as σ' hpm hb hwf' => ?_)
    exact hJj as σ' hpm (hwp_to_hwpMut_of_objsWf hΔ body hc.1 hJ' hwf' hb)
  | .jmp j as, _, _, ρ, _, _, σ, _, hJ, hwf, hwp => by
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases hev : ρ.evalArgsOwn as with
    | none => rw [hev] at hwp; exact False.elim hwp
    | some ws => rw [hev] at hwp; exact hJ j ws σ hwp hwf
  | .cases x alts, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    rcases hwp with ⟨tag, htag, halts⟩
    obtain ⟨hd, hcAlts⟩ := hwpAlts_to_hwpMutAlts_of_objsWf hΔ tag alts hc hJ
    exact ⟨tag, htag, hcAlts (fun σ' hwf' h => hd σ' hwf' h) σ hwf halts⟩
  | .ret _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .unreach, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .oset x i y k, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      cases hgy : (ρ.evalArgAt y .tobject).bind Word.toBV64? with
      | none => rw [hgx, hgy] at hwp; exact False.elim hwp
      | some yv =>
        rw [hgx, hgy] at hwp; dsimp only at hwp ⊢
        rcases hwp with ⟨idx, hidx, ha, ht, hi, hk⟩
        have hoWf := hwf _ (List.getElem_mem hidx)
        have hwf' := objs_wf_set hwf idx (lcnfObj_wf_set_fields hoWf i yv)
        exact ⟨idx, hidx, ha, ht, hi, hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf' hk⟩
  | .uset x i y k, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      cases hgy : ρ.getBV64? y with
      | none => rw [hgx, hgy] at hwp; exact False.elim hwp
      | some yv =>
        rw [hgx, hgy] at hwp; dsimp only at hwp ⊢
        rcases hwp with ⟨idx, hidx, ha, ht, hle, hoff, hk⟩
        have hoWf := hwf _ (List.getElem_mem hidx)
        have hwf' := objs_wf_set hwf idx
          (lcnfObj_wf_set_scalar hoWf (by rw [writeNatLE_length yv.toNat 8]; exact hoff))
        exact ⟨idx, hidx, hoWf, ha, ht, hle, hoff, hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf' hk⟩
  | .sset x mOff off y ty k, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      cases hgy : (ρ.evalArgAt (.var y) ty).bind Word.toNat? with
      | none => rw [hgx, hgy] at hwp; exact False.elim hwp
      | some yNat =>
        rw [hgx, hgy] at hwp; dsimp only at hwp ⊢
        rcases hwp with ⟨idx, hidx, ha, ht, hle, hoff, hk⟩
        have hoWf := hwf _ (List.getElem_mem hidx)
        have hwf' := objs_wf_set hwf idx
          (lcnfObj_wf_set_scalar hoWf (by rw [writeNatLE_length yNat ty.toTTy.bytes]; exact hoff))
        exact ⟨idx, hidx, hoWf, ha, ht, hle, hoff, hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf' hk⟩
  | .setTag x cidx k, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      rw [hgx] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨idx, hidx, ha, ht, hcidx, hk⟩
      have hoWf := hwf _ (List.getElem_mem hidx)
      have hwf' := objs_wf_set hwf idx (lcnfObj_wf_set_tag hoWf ht hcidx)
      exact ⟨idx, hidx, hoWf, ha, ht, hcidx, hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf' hk⟩
  | .inc x n chk k, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases h : ρ.getTypedBV64? x with
    | none => rw [h] at hwp; exact False.elim hwp
    | some p =>
      rcases p with ⟨ty, addr⟩
      rw [h] at hwp; dsimp only at hwp ⊢
      by_cases h1 : (!ty.needsRc || n == 0) = true
      · rw [ite_eq_left h1] at hwp ⊢
        exact hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf hwp
      · rw [ite_eq_right h1] at hwp ⊢
        by_cases h2 : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left h2] at hwp ⊢
          exact ⟨hwp.1, hwp.2.1, hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf hwp.2.2⟩
        · rw [ite_eq_right h2] at hwp ⊢
          rcases hwp with ⟨idx, hidx, ha, how, hrc, hk⟩
          have hrcGe0 : 0 ≤ (if 0 < (σ.objs[idx]'hidx).rc.toInt then
              (σ.objs[idx]'hidx).rc + BitVec.ofNat 32 n else (σ.objs[idx]'hidx).rc).toInt := by
            by_cases hp : 0 < (σ.objs[idx]'hidx).rc.toInt
            · rw [ite_eq_left hp]
              have hlt := hrc hp
              rw [BitVec.toInt_eq_toNat_cond] at hp ⊢
              have hrcLt : (σ.objs[idx]'hidx).rc.toNat < 2 ^ 31 := by split at hp <;> omega
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : (σ.objs[idx]'hidx).rc.toNat + n < 2 ^ 32)]
              split <;> omega
            · rw [ite_eq_right hp]; exact how.2.2.1
          have hwf' := objs_wf_set hwf idx (lcnfObjWf_withRc how hrcGe0)
          exact ⟨idx, hidx, ha, how, hrc, hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf' hk⟩
  | .dec x n chk k, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases h : ρ.getTypedBV64? x with
    | none => rw [h] at hwp; exact False.elim hwp
    | some p =>
      rcases p with ⟨ty, addr⟩
      rw [h] at hwp; dsimp only at hwp ⊢
      exact hDecN_objsWf_step
        (fun _ hwf' hk => hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf' hk) n hwf hwp
  | .del x k, _, _, ρ, Q, X, σ, hc, hJ, hwf, hwp => by
    dsimp only [LcCode.objsWfSafe] at hc
    dsimp only [HWp] at hwp; dsimp only [HWpMut]
    cases hgx : ρ.getBV64? x with
    | none => rw [hgx] at hwp; exact False.elim hwp
    | some addr =>
      rw [hgx] at hwp; dsimp only at hwp ⊢
      by_cases hsc : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hsc] at hwp ⊢
        exact hwp_to_hwpMut_of_objsWf hΔ k hc hJ hwf hwp
      · rw [ite_eq_right hsc] at hwp ⊢
        obtain ⟨idx, hidx, ha, hk⟩ := hwp
        exact ⟨idx, hidx, hwf _ (List.getElem_mem hidx), ha, fun st' hpm hrem hwb =>
          hwp_to_hwpMut_of_objsWf hΔ k hc hJ (objs_wf_eraseIdx hwf idx) (hk st' hpm hrem hwb)⟩

private theorem hwpAlts_to_hwpMutAlts_of_objsWf {decls : List LcDecl} {Δ : HEnv}
    (hΔ : HEnvPreservesObjsWf decls Δ) {rt : BitVec 64} {retTy : LcTy}
    {J₁ J₂ : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)),
      LcAlts.objsWfSafe decls alts = true →
      (∀ j ws σ', J₁ j ws σ' → (∀ o ∈ σ'.objs, o.Wf) → J₂ j ws σ') →
      (∀ σ', (∀ o ∈ σ'.objs, o.Wf) → HWpDfltAlts Δ rt retTy J₁ ρ Q X alts σ' →
        HWpMutDfltAlts Δ rt retTy J₂ ρ Q X alts σ') ∧
      ∀ {k1 k2 : HState → Prop}, (∀ σ', (∀ o ∈ σ'.objs, o.Wf) → k1 σ' → k2 σ') →
        ∀ σ', (∀ o ∈ σ'.objs, o.Wf) → HWpCtorAlts Δ rt retTy J₁ ρ Q X tag alts k1 σ' →
          HWpMutCtorAlts Δ rt retTy J₂ ρ Q X tag alts k2 σ'
  | [], _, _ => ⟨fun _ _ h => h, fun hk σ' hwf' h => hk σ' hwf' h⟩
  | (p, b) :: rest, hc, hJ => by
    dsimp only [LcAlts.objsWfSafe] at hc; rw [Bool.and_eq_true] at hc
    obtain ⟨hd, hcRest⟩ := hwpAlts_to_hwpMutAlts_of_objsWf hΔ tag rest hc.2 hJ
    constructor
    · intro σ' hwf' h
      cases p with
      | dflt => exact hwp_to_hwpMut_of_objsWf hΔ b hc.1 hJ hwf' h
      | ctor _ _ => exact hd σ' hwf' h
    · intro k1 k2 hk σ' hwf' h
      cases p with
      | dflt => exact hcRest hk σ' hwf' h
      | ctor ci _ =>
        dsimp only [HWpCtorAlts, HWpMutCtorAlts] at h ⊢
        by_cases hci : ci = tag
        · rw [ite_eq_left hci] at h ⊢
          exact hwp_to_hwpMut_of_objsWf hΔ b hc.1 hJ hwf' h
        · rw [ite_eq_right hci] at h ⊢
          exact hcRest hk σ' hwf' h
end

/-- `hOfP m Δp` preserves `∀ o ∈ σ'.objs, o.Wf` across every user call return (`HeapClean`). -/
private theorem hOfP_preservesObjsWf (m : LcModule) (Δp : PEnv) :
    HEnvPreservesObjsWf m.decls (hOfP m Δp) := by
  intro f _ ws σ P E _ h
  let ⟨rt, h⟩ := h; let ⟨d, h⟩ := h; let ⟨Δr, h⟩ := h; let ⟨pvs, h⟩ := h
  let ⟨extH, h⟩ := h; let ⟨ghostH, h⟩ := h; let ⟨rem₀, h⟩ := h; let ⟨wr₀, h⟩ := h
  let ⟨rcr₀, h⟩ := h; let ⟨Qp, h⟩ := h; let ⟨Xp, h⟩ := h; let ⟨Pr, h⟩ := h; let ⟨Er, h⟩ := h
  exact ⟨rt, d, Δr, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    fun r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcp =>
      ⟨hc'.1.2.1, h.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcp⟩,
    h.2.2.2.2.2.2.2.2.2.2⟩

/-- `hOfPIdx m Δp k` preserves `∀ o ∈ σ'.objs, o.Wf` across every user call return. -/
private theorem hOfPIdx_preservesObjsWf (m : LcModule) (Δp : Nat → PEnv) (k : Nat) :
    HEnvPreservesObjsWf m.decls (hOfPIdx m Δp k) := by
  intro f _ ws σ P E _ h
  let ⟨rt, h⟩ := h; let ⟨d, h⟩ := h; let ⟨Δr, h⟩ := h; let ⟨pvs, h⟩ := h
  let ⟨extH, h⟩ := h; let ⟨ghostH, h⟩ := h; let ⟨rem₀, h⟩ := h; let ⟨wr₀, h⟩ := h
  let ⟨rcr₀, h⟩ := h; let ⟨Qp, h⟩ := h; let ⟨Xp, h⟩ := h; let ⟨Pr, h⟩ := h; let ⟨Er, h⟩ := h
  exact ⟨rt, d, Δr, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    fun r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcp =>
      ⟨hc'.1.2.1, h.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcp⟩,
    h.2.2.2.2.2.2.2.2.2.2⟩

/-- Bridge from `HModuleOk (hOfP m Δp) m` to `HModuleMutOk (hOfP m Δp) m` for any `m.objsWfSafe`
module (covering `.isShared`, `.oset`, `.uset`, `.sset`, `.setTag`, and `.del`). -/
public theorem hModuleOk_hOfP_to_hModuleMutOk {m : LcModule} {Δp : PEnv}
    (hsafe : m.objsWfSafe = true) (hok : HModuleOk (hOfP m Δp) m) :
    HModuleMutOk (hOfP m Δp) m := by
  intro d hd rt as σ Q X hinv hpm hspec
  simp only [LcModule.objsWfSafe, List.all_eq_true] at hsafe
  have hwfEntry : ∀ o ∈ σ.objs, o.Wf := by
    let ⟨_, h⟩ := hspec; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h
    let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h
    let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h
    exact h.2.2.2.1.1.1.2.1
  exact hwp_to_hwpMut_of_objsWf (hOfP_preservesObjsWf m Δp) d.body (hsafe d hd)
    (fun _ _ _ h => False.elim h) hwfEntry (hok d hd rt as σ Q X hinv hpm hspec)

/-- Bridge from `HModuleOkIdx (hOfPIdx m Δp) m` to `HModuleMutOkIdx (hOfPIdx m Δp) m` for any
`m.objsWfSafe` module. -/
public theorem hModuleOkIdx_hOfPIdx_to_hModuleMutOkIdx {m : LcModule} {Δp : Nat → PEnv}
    (hsafe : m.objsWfSafe = true) (hok : HModuleOkIdx (hOfPIdx m Δp) m) :
    HModuleMutOkIdx (hOfPIdx m Δp) m := by
  simp only [LcModule.objsWfSafe, List.all_eq_true] at hsafe
  refine ⟨hok.1, fun k d hd rt as σ Q X hinv hpm => ?_⟩
  have hΔk : HEnvPreservesObjsWf m.decls
      (match k with | 0 => HEnv.bot | k' + 1 => hOfPIdx m Δp k') := by
    cases k with
    | zero => intro _ _ _ _ _ _ _ hf; exact False.elim hf
    | succ k' => exact hOfPIdx_preservesObjsWf m Δp k'
  intro hspec
  have hwfEntry : ∀ o ∈ σ.objs, o.Wf := by
    let ⟨_, h⟩ := hspec; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h
    let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h
    let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h; let ⟨_, h⟩ := h
    exact h.2.2.2.1.1.1.2.1
  exact hwp_to_hwpMut_of_objsWf hΔk d.body (hsafe d hd)
    (fun _ _ _ h => False.elim h) hwfEntry (hok.2 k d hd rt as σ Q X hinv hpm hspec)

private theorem valRep_word_toTTy {ty : LcTy} {pv : PVal} {rw : Word} {objs : List LcnfObj}
    (h : ValRep ty pv rw objs) : rw.1 = ty.toTTy := by
  unfold ValRep at h
  by_cases hsc : ty.isScalar = true
  · simp only [hsc, ↓reduceIte] at h
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
    rcases h with ⟨bv, rfl, _⟩
    cases ty <;> simp [LcTy.isScalar, LcTy.toTTy, LcTy.width, Word.i64] at hsc ⊢

/-- `hOfP m Δp` automatically satisfies `HEnv.RetTyped m (hOfP m Δp)` whenever `m.decls` has
distinct declaration names. -/
public theorem hOfP_retTyped {m : LcModule} (hnd : symsNodup (m.decls.map (·.name)) = true)
    (Δp : PEnv) : HEnv.RetTyped m (hOfP m Δp) := by
  have hnodup := nodup_of_symsNodup hnd
  intro d hd as σ Q₁ Q₂ X₁ X₂ hQ hX h
  let ⟨rt, h⟩ := h; let ⟨d', h⟩ := h; let ⟨Δr, h⟩ := h; let ⟨pvs, h⟩ := h
  let ⟨extH, h⟩ := h; let ⟨ghostH, h⟩ := h; let ⟨rem₀, h⟩ := h; let ⟨wr₀, h⟩ := h
  let ⟨rcr₀, h⟩ := h; let ⟨Qp, h⟩ := h; let ⟨Xp, h⟩ := h; let ⟨Pr, h⟩ := h; let ⟨Er, h⟩ := h
  have hdEq : d' = d := eq_of_map_eq_nodup_mut (·.name) hnodup h.1 hd h.2.1
  subst hdEq
  exact ⟨rt, d', Δr, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
    h.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    fun r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcp =>
      hQ rw σ' (valRep_word_toTTy hvr)
        (h.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcp),
    fun c rem' wr' rcr' σ' hxp her => hX _ σ' (h.2.2.2.2.2.2.2.2.2.2 c rem' wr' rcr' σ' hxp her)⟩

/-- `hOfPIdx m Δp k` automatically satisfies `HEnv.RetTyped m (hOfPIdx m Δp k)` whenever `m.decls`
has distinct declaration names. -/
public theorem hOfPIdx_retTyped {m : LcModule} (hnd : symsNodup (m.decls.map (·.name)) = true)
    (Δp : Nat → PEnv) (k : Nat) : HEnv.RetTyped m (hOfPIdx m Δp k) := by
  have hnodup := nodup_of_symsNodup hnd
  intro d hd as σ Q₁ Q₂ X₁ X₂ hQ hX h
  let ⟨rt, h⟩ := h; let ⟨d', h⟩ := h; let ⟨Δr, h⟩ := h; let ⟨pvs, h⟩ := h
  let ⟨extH, h⟩ := h; let ⟨ghostH, h⟩ := h; let ⟨rem₀, h⟩ := h; let ⟨wr₀, h⟩ := h
  let ⟨rcr₀, h⟩ := h; let ⟨Qp, h⟩ := h; let ⟨Xp, h⟩ := h; let ⟨Pr, h⟩ := h; let ⟨Er, h⟩ := h
  have hdEq : d' = d := eq_of_map_eq_nodup_mut (·.name) hnodup h.1 hd h.2.1
  subst hdEq
  exact ⟨rt, d', Δr, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
    h.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    fun r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcp =>
      hQ rw σ' (valRep_word_toTTy hvr)
        (h.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcp),
    fun c rem' wr' rcr' σ' hxp her => hX _ σ' (h.2.2.2.2.2.2.2.2.2.2 c rem' wr' rcr' σ' hxp her)⟩

end LeanQbe.T.LeanLCNF.Perceus
