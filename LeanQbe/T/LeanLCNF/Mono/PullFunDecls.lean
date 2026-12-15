module

public import LeanQbe.T.LeanLCNF.Mono.Basic
public import LeanQbe.T.LeanLCNF.Mono.Sem
import LeanQbe.T.LeanLCNF.Sem.PLemmas

/-!
# Verified `PullFunDecls` Hoisting Pass (`LeanLCNF.Mono.PullFunDecls`)

Formalizes Lean 4's `PullFunDecls` pass (`src/Lean/Compiler/LCNF/PullFunDecls.lean`), hoisting
local `.fun_` closure declarations upward past non-capturing `let_`, `jp` (both continuation and
body), outer `fun_` bodies, and `cases` alternatives (bubbling past intervening dependent `.fun_`s).

Main theorems (`<= std3`):
* `pullFunDecls_mwp`: `MWp ar Δ F J ρ Q X c → MWp ar Δ F J ρ Q X (pullFunDecls c)`
* `pullFunDecls_mmoduleOk`: `MModuleOk Δ m → MModuleOk Δ (pullFunDeclsMod m)`
* `pullFunDecls_mmoduleOkIdx`: `MModuleOkIdx Δ m → MModuleOkIdx Δ (pullFunDeclsMod m)`
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false
set_option genSizeOf false
set_option genInjectivity false

public section

namespace LeanQbe.T.LeanLCNF.Mono

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Hoistable Local-Function Items & Prefix Extraction -/

/-- A detached local `.fun_` header `(id, params, retTy, body)`. -/
structure FunItem where
  id     : Nat
  params : List LcParam
  retTy  : LcTy
  body   : LcMonoCode

/-- Free variables of a local function item (excluding its own formal parameters). -/
@[expose] def FunItem.freeVars (fi : FunItem) : List Nat :=
  eraseNats fi.body.freeVars (paramIds fi.params)

/-- Re-attach one `FunItem` onto continuation `k`. -/
@[expose] def FunItem.attach (fi : FunItem) (k : LcMonoCode) : LcMonoCode :=
  .fun_ fi.id fi.params fi.retTy fi.body k

/-- Re-attach a list of `FunItem`s onto continuation `k`. -/
@[expose] def attachFunItems (items : List FunItem) (k : LcMonoCode) : LcMonoCode :=
  items.foldr FunItem.attach k

/-- Length of the leading `.fun_` prefix of `c` (fuel bound for `extractAllHoistable`). -/
@[expose] def funPrefixLen : LcMonoCode → Nat
  | .fun_ _ _ _ _ k => 1 + funPrefixLen k
  | _ => 0

/-- Boolean guard checking whether `fi` is valid and independent of `(forbidUsed, forbidIds)`. -/
@[expose] def canHoistItem (forbidUsed forbidIds : List Nat) (fi : FunItem) : Bool :=
  !fi.params.isEmpty && !forbidIds.contains fi.id &&
    !fi.freeVars.any (fun u => forbidUsed.contains u)

/-- Extract the first hoistable `.fun_` from `c`'s leading `.fun_` prefix, bubbling it past any
earlier blocked `.fun_`s when independent of them. -/
@[expose] def extractOneHoistable (forbidUsed forbidIds : List Nat) (c : LcMonoCode) :
    Option (FunItem × LcMonoCode) :=
  match c with
  | .fun_ f ps rTy body rest =>
    let fi : FunItem := { id := f, params := ps, retTy := rTy, body := body }
    if canHoistItem forbidUsed forbidIds fi then
      some (fi, rest)
    else if ps.isEmpty then
      none
    else
      match extractOneHoistable (f :: forbidUsed) (f :: (fi.freeVars ++ forbidIds)) rest with
      | some (fi2, rest') => some (fi2, fi.attach rest')
      | none => none
  | _ => none
termination_by structural c

/-- Extract up to `fuel` hoistable `.fun_` items from `c`'s leading `.fun_` prefix. -/
@[expose] def extractAllHoistable (fuel : Nat) (forbidUsed forbidIds : List Nat) (c : LcMonoCode) :
    List FunItem × LcMonoCode :=
  match fuel with
  | 0 => ([], c)
  | n + 1 =>
    match extractOneHoistable forbidUsed forbidIds c with
    | none => ([], c)
    | some (fi, rest) =>
      let (more, tail) := extractAllHoistable n forbidUsed forbidIds rest
      (fi :: more, tail)
termination_by structural fuel

/-! ## 2. Bottom-Up `pullFunDecls` Pass -/

/-- Pull hoistable `.fun_`s out of `let_ x ty v k'`. -/
@[expose] def pullOverLet (x : Nat) (ty : LcTy) (v : LcMonoVal) (k' : LcMonoCode) : LcMonoCode :=
  let (items, rest) := extractAllHoistable (funPrefixLen k') [x] (x :: v.freeVars) k'
  attachFunItems items (.let_ x ty v rest)

/-- Pull hoistable `.fun_`s out of `jp j ps rTy body' k'` (from both `k'` and `body'`). -/
@[expose] def pullOverJp (j : Nat) (ps : List LcParam) (rTy : LcTy)
    (body' k' : LcMonoCode) : LcMonoCode :=
  let pIds := paramIds ps
  let (kItems, kRest) :=
    extractAllHoistable (funPrefixLen k') [] (eraseNats body'.freeVars pIds) k'
  let (bItems, bRest) :=
    extractAllHoistable (funPrefixLen body') pIds (pIds ++ kRest.freeVars) body'
  attachFunItems kItems (attachFunItems bItems (.jp j ps rTy bRest kRest))

/-- Pull hoistable `.fun_`s out of `fun_ g gps rTy gBody' k'` (from `gBody'` above `g`). -/
@[expose] def pullOverFunBody (g : Nat) (gps : List LcParam) (rTy : LcTy)
    (gBody' k' : LcMonoCode) : LcMonoCode :=
  if gps.isEmpty then
    .fun_ g gps rTy gBody' k'
  else
    let pIds := paramIds gps
    let (bItems, bRest) :=
      extractAllHoistable (funPrefixLen gBody') pIds
        (g :: (pIds ++ eraseNats k'.freeVars [g])) gBody'
    attachFunItems bItems (.fun_ g gps rTy bRest k')

/-- Pull hoistable `.fun_`s out of `cases x rTy alts'` across every alternative. -/
@[expose] def pullAltsStep (x : Nat) (seenRev alts : List LcMonoAlt) :
    List FunItem × List LcMonoAlt :=
  match alts with
  | [] => ([], [])
  | a :: rest =>
    match a with
    | .alt layout ps b =>
      let pIds := paramIds ps
      let otherFvs := LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest
      let (items, bRest) :=
        extractAllHoistable (funPrefixLen b) pIds (x :: (pIds ++ otherFvs)) b
      let alt' := LcMonoAlt.alt layout ps bRest
      let (restItems, restAlts) := pullAltsStep x (alt' :: seenRev) rest
      (items ++ restItems, alt' :: restAlts)
    | .dflt b =>
      let otherFvs := LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest
      let (items, bRest) :=
        extractAllHoistable (funPrefixLen b) [] (x :: otherFvs) b
      let alt' := LcMonoAlt.dflt bRest
      let (restItems, restAlts) := pullAltsStep x (alt' :: seenRev) rest
      (items ++ restItems, alt' :: restAlts)
termination_by structural alts

/-- Pull hoistable `.fun_`s out of `cases x rTy alts'`. -/
@[expose] def pullOverCases (x : Nat) (rTy : LcTy) (alts' : List LcMonoAlt) : LcMonoCode :=
  let (items, altsRest) := pullAltsStep x [] alts'
  attachFunItems items (.cases x rTy altsRest)

mutual
/-- Bottom-up `PullFunDecls` pass on `LcMonoCode`. -/
@[expose] def pullFunDecls (c : LcMonoCode) : LcMonoCode :=
  match c with
  | .let_ x ty v k => pullOverLet x ty v (pullFunDecls k)
  | .fun_ f ps rTy body k => pullOverFunBody f ps rTy (pullFunDecls body) (pullFunDecls k)
  | .jp j ps rTy body k => pullOverJp j ps rTy (pullFunDecls body) (pullFunDecls k)
  | .jmp j as => .jmp j as
  | .cases x rTy alts => pullOverCases x rTy (pullFunDeclsAlts alts)
  | .ret a => .ret a
  | .unreach ty => .unreach ty
termination_by structural c

/-- Map `pullFunDecls` across `List LcMonoAlt`. -/
@[expose] def pullFunDeclsAlts (alts : List LcMonoAlt) : List LcMonoAlt :=
  match alts with
  | [] => []
  | a :: rest =>
    match a with
    | .alt layout ps b => .alt layout ps (pullFunDecls b) :: pullFunDeclsAlts rest
    | .dflt b => .dflt (pullFunDecls b) :: pullFunDeclsAlts rest
termination_by structural alts
end

/-- Apply `pullFunDecls` to a top-level `LcMonoDecl`. -/
@[expose] def pullFunDeclsDecl (d : LcMonoDecl) : LcMonoDecl :=
  { d with body := pullFunDecls d.body }

/-- Apply `pullFunDecls` across an entire `LcMonoModule`. -/
@[expose] def pullFunDeclsMod (m : LcMonoModule) : LcMonoModule :=
  { m with decls := m.decls.map pullFunDeclsDecl }

/-! ## 3. Guard Unpacking, Compact Environment Lemmas & Core 1-Step Hoisting -/

/-- Decoded proposition equivalent of `canHoistItem forbidUsed forbidIds fi = true`. -/
private structure HoistItemOk (forbidUsed forbidIds : List Nat) (fi : FunItem) : Prop where
  nonEmpty  : fi.params.isEmpty = false
  idFresh   : fi.id ∉ forbidIds
  usedFresh : ∀ u ∈ fi.freeVars, u ∉ forbidUsed

private theorem mfSet_self (F : MFEnv) (x : Nat) (v : Nat × PSpec) : (F.set x v) x = some v := by
  dsimp only [MFEnv.set]; exact ite_eq_left rfl

private theorem mfSet_ne (F : MFEnv) {x y : Nat} (v : Nat × PSpec) (h : y ≠ x) :
    (F.set x v) y = F y := by
  dsimp only [MFEnv.set]; exact ite_eq_right h

private theorem pvalSet_self (ρ : PValEnv) (x : Nat) (v : PVal) : (ρ.set x v) x = some v := by
  dsimp only [PValEnv.set]; exact ite_eq_left rfl

private theorem pvalSet_ne (ρ : PValEnv) {x y : Nat} (v : PVal) (h : y ≠ x) :
    (ρ.set x v) y = ρ y := by
  dsimp only [PValEnv.set]; exact ite_eq_right h

private theorem ne_of_mem {a b : Nat} {l : List Nat} (ha : a ∈ l) (hb : b ∉ l) : a ≠ b :=
  fun he => hb (he ▸ ha)

private theorem hoistItemOk_of_bool {forbidUsed forbidIds : List Nat} {fi : FunItem}
    (h : canHoistItem forbidUsed forbidIds fi = true) :
    HoistItemOk forbidUsed forbidIds fi := by
  dsimp only [canHoistItem] at h
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h0 := Bool.and_eq_true _ _ |>.mp h1.1
  have hne : fi.params.isEmpty = false := Bool.not_eq_true' _ |>.mp h0.1
  have hid : forbidIds.contains fi.id = false := Bool.not_eq_true' _ |>.mp h0.2
  have hused : fi.freeVars.any (fun u => forbidUsed.contains u) = false :=
    Bool.not_eq_true' _ |>.mp h1.2
  refine ⟨hne, fun hm => ?_, fun u hu hm => ?_⟩
  · rw [List.contains_iff_mem.mpr hm] at hid; exact nomatch hid
  · have hany := List.any_eq_true.mpr ⟨u, hu, List.contains_iff_mem.mpr hm⟩
    rw [hany] at hused; exact nomatch hused

private theorem funBody_env_agree {ar : PArity} {Δ : PEnv} {F₁ F₂ : MFEnv} {ρ₁ ρ₂ : PValEnv}
    {fi : FunItem} {as : List PVal} {P : PPost} {E : PXPost}
    (hlen : as.length = fi.params.length)
    (hF : ∀ u ∈ fi.freeVars, F₁ u = F₂ u)
    (hρ : ∀ u ∈ fi.freeVars, ρ₁ u = ρ₂ u)
    (h : MWp ar Δ (F₁.eraseList (paramIds fi.params)) PJEnv.empty
      (ρ₁.bindAll fi.params as) P E fi.body) :
    MWp ar Δ (F₂.eraseList (paramIds fi.params)) PJEnv.empty
      (ρ₂.bindAll fi.params as) P E fi.body := by
  refine MWp_env_agree (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) h
  · by_cases hm : u ∈ paramIds fi.params
    · rw [MFEnv.eraseList_eq_none_of_mem F₁ _ hm, MFEnv.eraseList_eq_none_of_mem F₂ _ hm]
    · rw [MFEnv.eraseList_eq_of_not_mem F₁ _ hm, MFEnv.eraseList_eq_of_not_mem F₂ _ hm]
      exact hF u (mem_eraseNats_of_not_mem hu hm)
  · by_cases hm : u ∈ paramIds fi.params
    · exact PValEnv.bindAll_mem_agree fi.params as ρ₁ ρ₂ hlen hm
    · rw [PValEnv.bindAll_eq_of_not_mem ρ₁ fi.params as hm,
          PValEnv.bindAll_eq_of_not_mem ρ₂ fi.params as hm]
      exact hρ u (mem_eraseNats_of_not_mem hu hm)

/-- Shared lemma: hoisting a `FunItem` out of a parameter-bound body (`jp` body, `fun_` body,
or `cases` ctor alternative) to the enclosing `(F, ρ)`. -/
private theorem hoistOneUnderBindAll_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {ps : List LcParam} {vs : List PVal}
    {fi : FunItem} {b : LcMonoCode}
    (hlen : vs.length = ps.length) (hne : fi.params.isEmpty = false)
    (hnotPs : fi.id ∉ paramIds ps) (husedPs : ∀ w ∈ fi.freeVars, w ∉ paramIds ps)
    (h : MWp ar Δ (F.eraseList (paramIds ps)) J (ρ.bindAll ps vs) Q X (fi.attach b)) :
    let Sf : PSpec := fun as P E =>
      as.length = fi.params.length ∧
      MWp ar Δ (F.eraseList (paramIds fi.params)) PJEnv.empty (ρ.bindAll fi.params as) P E fi.body
    MWp ar Δ ((F.set fi.id (fi.params.length, Sf)).eraseList (paramIds ps)) J
      ((valEnvErase ρ fi.id).bindAll ps vs) Q X b := by
  intro Sf
  dsimp only [FunItem.attach, MWp] at h
  rw [hne, ite_eq_right Bool.false_ne_true] at h
  have hρEq : valEnvErase (ρ.bindAll ps vs) fi.id = (valEnvErase ρ fi.id).bindAll ps vs := by
    funext z
    by_cases hm : z ∈ paramIds ps
    · rw [valEnvErase_ne _ (ne_of_mem hm hnotPs)]
      exact PValEnv.bindAll_mem_agree ps vs ρ (valEnvErase ρ fi.id) hlen hm
    · rw [PValEnv.bindAll_eq_of_not_mem (valEnvErase ρ fi.id) ps vs hm]
      by_cases hzf : z = fi.id
      · subst hzf; rw [valEnvErase_eq_none, valEnvErase_eq_none]
      · rw [valEnvErase_ne _ hzf, PValEnv.bindAll_eq_of_not_mem ρ ps vs hm, valEnvErase_ne _ hzf]
  rw [hρEq] at h
  refine MWp_conseq (PEnv.le_refl Δ) (fun z => ?_) (PJEnv.le_refl J)
    (fun _ hr => hr) (fun _ hc => hc) h
  by_cases hm : z ∈ paramIds ps
  · rw [mfSet_ne _ _ (ne_of_mem hm hnotPs),
        MFEnv.eraseList_eq_none_of_mem F _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]; trivial
  · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm]
    by_cases hzf : z = fi.id
    · subst hzf; rw [mfSet_self, mfSet_self]
      refine ⟨rfl, fun xs P E h => ⟨h.1, funBody_env_agree h.1
        (fun w hw => MFEnv.eraseList_eq_of_not_mem F _ (husedPs w hw))
        (fun w hw => PValEnv.bindAll_eq_of_not_mem ρ ps vs (husedPs w hw)) h.2⟩⟩
    · rw [mfSet_ne _ _ hzf, mfSet_ne _ _ hzf, MFEnv.eraseList_eq_of_not_mem F _ hm]
      exact MFOptLe.refl (F z)

/-- Shared lemma: framing a parameter-bound body under setting an unused `fi.id`. -/
private theorem bindAll_frame_not_free {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {ps : List LcParam} {vs : List PVal}
    {fid : Nat} {sv : Nat × PSpec} {b : LcMonoCode}
    (hlen : vs.length = ps.length) (hnot : fid ∉ eraseNats b.freeVars (paramIds ps))
    (h : MWp ar Δ (F.eraseList (paramIds ps)) J (ρ.bindAll ps vs) Q X b) :
    MWp ar Δ ((F.set fid sv).eraseList (paramIds ps)) J
      ((valEnvErase ρ fid).bindAll ps vs) Q X b := by
  refine MWp_env_agree (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) h
  · by_cases hm : u ∈ paramIds ps
    · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]
    · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm, MFEnv.eraseList_eq_of_not_mem _ _ hm,
          mfSet_ne _ _ (ne_of_mem (mem_eraseNats_of_not_mem hu hm) hnot)]
  · by_cases hm : u ∈ paramIds ps
    · exact PValEnv.bindAll_mem_agree ps vs ρ (valEnvErase ρ fid) hlen hm
    · rw [PValEnv.bindAll_eq_of_not_mem _ ps vs hm, PValEnv.bindAll_eq_of_not_mem _ ps vs hm,
          valEnvErase_ne _ (ne_of_mem (mem_eraseNats_of_not_mem hu hm) hnot)]

/-- Swap two independent adjacent local `.fun_` declarations. -/
private theorem swapFunFun_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {fi₁ fi₂ : FunItem} {k : LcMonoCode}
    (hne₁ : fi₁.params.isEmpty = false) (hne₂ : fi₂.params.isEmpty = false)
    (hid : fi₂.id ≠ fi₁.id) (h12 : fi₁.id ∉ fi₂.freeVars) (h21 : fi₂.id ∉ fi₁.freeVars)
    (h : MWp ar Δ F J ρ Q X (fi₁.attach (fi₂.attach k))) :
    MWp ar Δ F J ρ Q X (fi₂.attach (fi₁.attach k)) := by
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hne₁, ite_eq_right Bool.false_ne_true] at h
  rw [hne₂, ite_eq_right Bool.false_ne_true] at h
  rw [hne₂, ite_eq_right Bool.false_ne_true, hne₁, ite_eq_right Bool.false_ne_true]
  have hρEq : valEnvErase (valEnvErase ρ fi₁.id) fi₂.id =
      valEnvErase (valEnvErase ρ fi₂.id) fi₁.id := by
    funext u
    by_cases h2 : u = fi₂.id
    · subst h2; rw [valEnvErase_eq_none, valEnvErase_ne _ hid, valEnvErase_eq_none]
    · by_cases h1 : u = fi₁.id
      · subst h1; rw [valEnvErase_ne _ h2, valEnvErase_eq_none, valEnvErase_eq_none]
      · rw [valEnvErase_ne _ h2, valEnvErase_ne _ h1, valEnvErase_ne _ h1, valEnvErase_ne _ h2]
  rw [hρEq] at h
  refine MWp_conseq (PEnv.le_refl Δ) (fun u => ?_) (PJEnv.le_refl J)
    (fun _ hr => hr) (fun _ hc => hc) h
  by_cases hu2 : u = fi₂.id
  · subst hu2; rw [mfSet_self, mfSet_ne _ _ hid, mfSet_self]
    refine ⟨rfl, fun as P E h => ⟨h.1, funBody_env_agree h.1
      (fun z hz => mfSet_ne _ _ (ne_of_mem hz h12))
      (fun z hz => valEnvErase_ne _ (ne_of_mem hz h12)) h.2⟩⟩
  · by_cases hu1 : u = fi₁.id
    · subst hu1; rw [mfSet_ne _ _ hu2, mfSet_self, mfSet_self]
      refine ⟨rfl, fun as P E h => ⟨h.1, funBody_env_agree h.1
        (fun z hz => (mfSet_ne _ _ (ne_of_mem hz h21)).symm)
        (fun z hz => (valEnvErase_ne _ (ne_of_mem hz h21)).symm) h.2⟩⟩
    · rw [mfSet_ne _ _ hu2, mfSet_ne _ _ hu1, mfSet_ne _ _ hu1, mfSet_ne _ _ hu2]
      exact MFOptLe.refl (F u)

private theorem attach_congr_mwp {ar : PArity} {Δ : PEnv} {fi : FunItem} {k₁ k₂ : LcMonoCode}
    (himp : ∀ F J ρ Q X, MWp ar Δ F J ρ Q X k₁ → MWp ar Δ F J ρ Q X k₂) :
    ∀ F J ρ Q X, MWp ar Δ F J ρ Q X (fi.attach k₁) → MWp ar Δ F J ρ Q X (fi.attach k₂) := by
  intro F J ρ Q X h
  dsimp only [FunItem.attach, MWp] at h ⊢
  by_cases hemp : fi.params.isEmpty = true
  · rw [ite_eq_left hemp] at h; exact False.elim h
  · rw [ite_eq_right hemp] at h ⊢; exact himp _ _ _ _ _ h

private theorem attachList_congr_mwp {ar : PArity} {Δ : PEnv}
    (items : List FunItem) {k₁ k₂ : LcMonoCode}
    (himp : ∀ F J ρ Q X, MWp ar Δ F J ρ Q X k₁ → MWp ar Δ F J ρ Q X k₂) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (attachFunItems items k₁) →
      MWp ar Δ F J ρ Q X (attachFunItems items k₂) := by
  induction items with
  | nil => exact himp
  | cons _ _ ih => exact attach_congr_mwp ih

/-- Generic list-hoisting induction shared across `let_`, `jp`, `fun_`, and `cases`. -/
private theorem hoistList_mwp {ar : PArity} {Δ : PEnv} {P : FunItem → Prop}
    (wrap : LcMonoCode → LcMonoCode)
    (hstep : ∀ fi body, P fi →
      ∀ F J ρ Q X, MWp ar Δ F J ρ Q X (wrap (fi.attach body)) →
        MWp ar Δ F J ρ Q X (fi.attach (wrap body)))
    (items : List FunItem) (rest : LcMonoCode) :
    (∀ fi ∈ items, P fi) →
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (wrap (attachFunItems items rest)) →
      MWp ar Δ F J ρ Q X (attachFunItems items (wrap rest)) := by
  induction items with
  | nil => intro _ _ _ _ _ _ h; exact h
  | cons fi _ ih =>
    intro hok F J ρ Q X h
    exact attach_congr_mwp (ih fun it hm => hok it (List.mem_cons_of_mem fi hm))
      F J ρ Q X (hstep fi _ (hok fi (List.mem_cons_self ..)) F J ρ Q X h)

private theorem extractOneHoistable_spec (c : LcMonoCode) :
    ∀ (forbidUsed forbidIds : List Nat) (fi : FunItem) (rest : LcMonoCode),
      extractOneHoistable forbidUsed forbidIds c = some (fi, rest) →
      HoistItemOk forbidUsed forbidIds fi ∧
      ∀ ar Δ F J ρ Q X, MWp ar Δ F J ρ Q X c → MWp ar Δ F J ρ Q X (fi.attach rest) := by
  cases c with
  | fun_ f ps rTy body k =>
    intro forbidUsed forbidIds fi rest h
    dsimp only [extractOneHoistable] at h
    let cur : FunItem := { id := f, params := ps, retTy := rTy, body := body }
    by_cases hcan : canHoistItem forbidUsed forbidIds cur = true
    · rw [ite_eq_left hcan] at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact ⟨hoistItemOk_of_bool hcan, fun _ _ _ _ _ _ _ h0 => h0⟩
    · rw [ite_eq_right hcan] at h
      by_cases hemp : ps.isEmpty = true
      · rw [ite_eq_left hemp] at h; exact nomatch h
      · rw [ite_eq_right hemp] at h
        cases hex : extractOneHoistable (f :: forbidUsed) (f :: (cur.freeVars ++ forbidIds)) k with
        | none => rw [hex] at h; exact nomatch h
        | some pair =>
          rw [hex] at h; rcases pair with ⟨fi2, rest'⟩
          rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
          rcases extractOneHoistable_spec k (f :: forbidUsed) (f :: (cur.freeVars ++ forbidIds))
            fi2 rest' hex with ⟨hok2, hwp2⟩
          have hne_cur : cur.params.isEmpty = false := Bool.eq_false_iff.mpr hemp
          have hid_ne : fi2.id ≠ cur.id := fun he => hok2.idFresh (List.mem_cons.mpr (.inl he))
          have hnot_cur_fv : fi2.id ∉ cur.freeVars := fun hm =>
            hok2.idFresh (List.mem_cons.mpr (.inr (List.mem_append_left _ hm)))
          have hnot_fid : fi2.id ∉ forbidIds := fun hm =>
            hok2.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ hm)))
          have hcur_not_fi2 : cur.id ∉ fi2.freeVars := fun hm =>
            hok2.usedFresh cur.id hm (List.mem_cons_self ..)
          have hused_ok : ∀ u ∈ fi2.freeVars, u ∉ forbidUsed := fun u hu hm =>
            hok2.usedFresh u hu (List.mem_cons_of_mem f hm)
          refine ⟨⟨hok2.nonEmpty, hnot_fid, hused_ok⟩, fun ar Δ F J ρ Q X hc =>
            swapFunFun_mwp hne_cur hok2.nonEmpty hid_ne hcur_not_fi2 hnot_cur_fv
              (attach_congr_mwp (hwp2 ar Δ) F J ρ Q X hc)⟩
  | _ => intro _ _ _ _ h; exact nomatch h
termination_by structural c

private theorem extractAllHoistable_spec :
    ∀ (fuel : Nat) (forbidUsed forbidIds : List Nat) (c : LcMonoCode),
      (∀ fi ∈ (extractAllHoistable fuel forbidUsed forbidIds c).1,
        HoistItemOk forbidUsed forbidIds fi) ∧
      ∀ ar Δ F J ρ Q X, MWp ar Δ F J ρ Q X c →
        MWp ar Δ F J ρ Q X
          (attachFunItems (extractAllHoistable fuel forbidUsed forbidIds c).1
            (extractAllHoistable fuel forbidUsed forbidIds c).2)
  | 0, _, _, _ => ⟨(fun _ h => nomatch h), fun _ _ _ _ _ _ _ h => h⟩
  | n + 1, forbidUsed, forbidIds, c => by
    dsimp only [extractAllHoistable]
    cases hex : extractOneHoistable forbidUsed forbidIds c with
    | none => exact ⟨(fun _ h => nomatch h), fun _ _ _ _ _ _ _ h => h⟩
    | some pair =>
      rcases pair with ⟨fi, rest1⟩
      rcases extractOneHoistable_spec c forbidUsed forbidIds fi rest1 hex with ⟨hok1, hwp1⟩
      have ih := extractAllHoistable_spec n forbidUsed forbidIds rest1
      rcases hexAll : extractAllHoistable n forbidUsed forbidIds rest1 with ⟨more, tail⟩
      rw [hexAll] at ih; dsimp only at ih ⊢
      refine ⟨fun item hmem => ?_, fun ar Δ F J ρ Q X hc => ?_⟩
      · rw [hexAll] at hmem; dsimp only at hmem
        rcases List.mem_cons.mp hmem with rfl | hmore
        · exact hok1
        · exact ih.1 item hmore
      · rw [hexAll]; dsimp only [attachFunItems, List.foldr]
        exact attach_congr_mwp (ih.2 ar Δ) F J ρ Q X (hwp1 ar Δ F J ρ Q X hc)

/-! ## 4. Hoisting Across `let_`, `jp`, `fun_`, and `cases` -/

private theorem hoistOneOverLet_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {ty : LcTy}
    {v : LcMonoVal} {fi : FunItem} {k : LcMonoCode}
    (hok : HoistItemOk [x] (x :: v.freeVars) fi) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.let_ x ty v (fi.attach k)) →
      MWp ar Δ F J ρ Q X (fi.attach (.let_ x ty v k)) := by
  intro F J ρ Q X h
  have hfx : fi.id ≠ x := fun he => hok.idFresh (List.mem_cons.mpr (.inl he))
  have hfv : fi.id ∉ v.freeVars := fun hm => hok.idFresh (List.mem_cons.mpr (.inr hm))
  have hxfi : x ∉ fi.freeVars := fun hm => hok.usedFresh x hm (List.mem_singleton.mpr rfl)
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true]
  refine MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
    (fun u hu => by rw [mfSet_ne _ _ (ne_of_mem hu hfv)]; exact MFOptLe.refl (F u))
    (fun u hu => (valEnvErase_ne _ (ne_of_mem hu hfv)).symm)
    (fun r hk => ?_) (fun _ hc => hc) h
  rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true] at hk
  have hρEq : valEnvErase (ρ.set x r) fi.id = (valEnvErase ρ fi.id).set x r := by
    funext u
    by_cases h1 : u = fi.id
    · subst h1; rw [valEnvErase_eq_none, pvalSet_ne _ _ hfx, valEnvErase_eq_none]
    · by_cases h2 : u = x
      · subst h2; rw [valEnvErase_ne _ h1, pvalSet_self, pvalSet_self]
      · rw [valEnvErase_ne _ h1, pvalSet_ne _ _ h2, pvalSet_ne _ _ h2, valEnvErase_ne _ h1]
  rw [hρEq] at hk
  refine MWp_conseq (PEnv.le_refl Δ) (fun u => ?_) (PJEnv.le_refl J)
    (fun _ hr => hr) (fun _ hc => hc) hk
  by_cases hux : u = x
  · subst hux; rw [mfSet_ne _ _ hfx.symm, MFEnv.erase_eq_none, MFEnv.erase_eq_none]; trivial
  · by_cases huf : u = fi.id
    · subst huf; rw [mfSet_self, MFEnv.erase_ne _ hux, mfSet_self]
      refine ⟨rfl, fun as P E h => ⟨h.1, funBody_env_agree h.1
        (fun z hz => MFEnv.erase_ne _ (ne_of_mem hz hxfi))
        (fun z hz => pvalSet_ne _ _ (ne_of_mem hz hxfi)) h.2⟩⟩
    · rw [mfSet_ne _ _ huf, MFEnv.erase_ne _ hux, MFEnv.erase_ne _ hux, mfSet_ne _ _ huf]
      exact MFOptLe.refl (F u)

private theorem hoistOneOverJpCont_mwp {ar : PArity} {Δ : PEnv} {j : Nat} {ps : List LcParam}
    {rTy : LcTy} {body k : LcMonoCode} {fi : FunItem}
    (hok : HoistItemOk [] (eraseNats body.freeVars (paramIds ps)) fi) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.jp j ps rTy body (fi.attach k)) →
      MWp ar Δ F J ρ Q X (fi.attach (.jp j ps rTy body k)) := by
  intro F J ρ Q X h
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true]
  intro Jj hcl
  have hk := h Jj fun as hlen hbody => hcl as hlen (bindAll_frame_not_free hlen hok.idFresh hbody)
  rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true] at hk
  exact hk

private theorem hoistOneOverJpBody_mwp {ar : PArity} {Δ : PEnv} {j : Nat} {ps : List LcParam}
    {rTy : LcTy} {bRest kRest : LcMonoCode} {fi : FunItem}
    (hok : HoistItemOk (paramIds ps) (paramIds ps ++ kRest.freeVars) fi) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.jp j ps rTy (fi.attach bRest) kRest) →
      MWp ar Δ F J ρ Q X (fi.attach (.jp j ps rTy bRest kRest)) := by
  intro F J ρ Q X h
  have hnotPs : fi.id ∉ paramIds ps := fun hm => hok.idFresh (List.mem_append_left _ hm)
  have hnotK : fi.id ∉ kRest.freeVars := fun hm => hok.idFresh (List.mem_append_right _ hm)
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true]
  intro Jj hcl
  have hk := h Jj fun as hlen hbody => hcl as hlen
    (hoistOneUnderBindAll_mwp hlen hok.nonEmpty hnotPs hok.usedFresh hbody)
  exact MWp_env_agree
    (fun u hu => (mfSet_ne _ _ (ne_of_mem hu hnotK)).symm)
    (fun _ _ _ hj => hj)
    (fun u hu => (valEnvErase_ne _ (ne_of_mem hu hnotK)).symm) hk

private theorem hoistOneOverFunBody_mwp {ar : PArity} {Δ : PEnv} {g : Nat} {gps : List LcParam}
    {rTy : LcTy} {bRest k' : LcMonoCode} {fi : FunItem}
    (hgne : gps.isEmpty = false)
    (hok : HoistItemOk (paramIds gps) (g :: (paramIds gps ++ eraseNats k'.freeVars [g])) fi) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.fun_ g gps rTy (fi.attach bRest) k') →
      MWp ar Δ F J ρ Q X (fi.attach (.fun_ g gps rTy bRest k')) := by
  intro F J ρ Q X h
  have hnotPs : fi.id ∉ paramIds gps := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_left _ hm)))
  have hnotK : fi.id ∉ eraseNats k'.freeVars [g] := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ hm)))
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hgne, ite_eq_right Bool.false_ne_true] at h
  rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true, hgne, ite_eq_right Bool.false_ne_true]
  refine MWp_frame_conseq (PEnv.le_refl Δ) k' (fun _ _ => rfl)
    (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) (fun _ hr => hr) (fun _ hc => hc) h
  · by_cases hug : u = g
    · subst hug; rw [mfSet_self, mfSet_self]
      exact ⟨rfl, fun as P E h =>
        ⟨h.1, hoistOneUnderBindAll_mwp h.1 hok.nonEmpty hnotPs hok.usedFresh h.2⟩⟩
    · have hne_f : u ≠ fi.id :=
        ne_of_mem (mem_eraseNats_of_not_mem hu (fun hm => hug (List.mem_singleton.mp hm))) hnotK
      rw [mfSet_ne _ _ hug, mfSet_ne _ _ hug, mfSet_ne _ _ hne_f]; exact MFOptLe.refl (F u)
  · by_cases hug : u = g
    · subst hug; rw [valEnvErase_eq_none, valEnvErase_eq_none]
    · have hne_f : u ≠ fi.id :=
        ne_of_mem (mem_eraseNats_of_not_mem hu (fun hm => hug (List.mem_singleton.mp hm))) hnotK
      rw [valEnvErase_ne _ hug, valEnvErase_ne _ hug, valEnvErase_ne _ hne_f]

/-! ### Hoisting Out of `cases` Alternatives -/

private theorem alts_frame_not_free {ar : PArity} {Δ : PEnv} {fi : FunItem}
    (alts : List LcMonoAlt) {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (xv : PVal) (tag : Nat) {kD₁ kD₂ : Prop}
    (hnot : fi.id ∉ LcMonoAlt.freeVarsList alts) (hkD : kD₁ → kD₂) :
    let Sf : PSpec := fun as P E =>
      as.length = fi.params.length ∧
      MWp ar Δ (F.eraseList (paramIds fi.params)) PJEnv.empty (ρ.bindAll fi.params as) P E fi.body
    (MWpCtorAlts ar Δ F J ρ Q X xv tag alts kD₁ →
      MWpCtorAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
        Q X xv tag alts kD₂) ∧
    (MWpDfltAlts ar Δ F J ρ Q X alts →
      MWpDfltAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
        Q X alts) :=
  ⟨MWpCtorAlts_frame_conseq (PEnv.le_refl Δ) xv tag alts hkD
    (fun _ _ => rfl)
    (fun u hu => by rw [mfSet_ne _ _ (ne_of_mem hu hnot)]; exact MFOptLe.refl (F u))
    (fun _ _ _ hj => hj)
    (fun u hu => (valEnvErase_ne _ (ne_of_mem hu hnot)).symm)
    (fun _ hr => hr) (fun _ hc => hc),
   MWpDfltAlts_frame_conseq (PEnv.le_refl Δ) alts
    (fun _ _ => rfl)
    (fun u hu => by rw [mfSet_ne _ _ (ne_of_mem hu hnot)]; exact MFOptLe.refl (F u))
    (fun _ _ _ hj => hj)
    (fun u hu => (valEnvErase_ne _ (ne_of_mem hu hnot)).symm)
    (fun _ hr => hr) (fun _ hc => hc)⟩

private theorem hoistOneAltPre_dflt {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {fi : FunItem} {altOrig altNew : LcMonoAlt}
    {post : List LcMonoAlt}
    (h0 : let Sf : PSpec := fun as P E => as.length = fi.params.length ∧
            MWp ar Δ (F.eraseList (paramIds fi.params)) PJEnv.empty
              (ρ.bindAll fi.params as) P E fi.body
          MWpDfltAlts ar Δ F J ρ Q X (altOrig :: post) →
          MWpDfltAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
            Q X (altNew :: post))
    (pre : List LcMonoAlt) :
    fi.id ∉ LcMonoAlt.freeVarsList pre →
    let Sf : PSpec := fun as P E => as.length = fi.params.length ∧
      MWp ar Δ (F.eraseList (paramIds fi.params)) PJEnv.empty (ρ.bindAll fi.params as) P E fi.body
    MWpDfltAlts ar Δ F J ρ Q X (pre ++ altOrig :: post) →
    MWpDfltAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
      Q X (pre ++ altNew :: post) := by
  induction pre with
  | nil => intro _ _ h; exact h0 h
  | cons a rest ih =>
    intro hpre _ h
    cases a with
    | alt _ _ _ => exact ih (fun hm => hpre (List.mem_append_right _ hm)) h
    | dflt b =>
      have haNot : fi.id ∉ b.freeVars := fun hm => hpre (List.mem_append_left _ hm)
      exact MWp_env_agree
        (fun _ hu => (mfSet_ne _ _ (ne_of_mem hu haNot)).symm)
        (fun _ _ _ hj => hj)
        (fun _ hu => (valEnvErase_ne _ (ne_of_mem hu haNot)).symm) h

private theorem hoistOneAltPre_ctor {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {xv : PVal} {tag : Nat}
    {fi : FunItem} {altOrig altNew : LcMonoAlt} {post : List LcMonoAlt}
    (h0 : ∀ {kD₁ kD₂ : Prop}, (kD₁ → kD₂) →
          let Sf : PSpec := fun as P E => as.length = fi.params.length ∧
            MWp ar Δ (F.eraseList (paramIds fi.params)) PJEnv.empty
              (ρ.bindAll fi.params as) P E fi.body
          MWpCtorAlts ar Δ F J ρ Q X xv tag (altOrig :: post) kD₁ →
          MWpCtorAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
            Q X xv tag (altNew :: post) kD₂)
    (pre : List LcMonoAlt) :
    ∀ {kD₁ kD₂ : Prop}, fi.id ∉ LcMonoAlt.freeVarsList pre → (kD₁ → kD₂) →
      let Sf : PSpec := fun as P E => as.length = fi.params.length ∧
        MWp ar Δ (F.eraseList (paramIds fi.params)) PJEnv.empty (ρ.bindAll fi.params as) P E fi.body
      MWpCtorAlts ar Δ F J ρ Q X xv tag (pre ++ altOrig :: post) kD₁ →
      MWpCtorAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
        Q X xv tag (pre ++ altNew :: post) kD₂ := by
  induction pre with
  | nil => intro _ _ _ hkD _ h; exact h0 hkD h
  | cons a rest ih =>
    intro _ _ hpre hkD _ hc
    cases a with
    | dflt _ => exact ih (fun hm => hpre (List.mem_append_right _ hm)) hkD hc
    | alt layout ps b =>
      have haNot : fi.id ∉ eraseNats b.freeVars (paramIds ps) :=
        fun hm => hpre (List.mem_append_left _ hm)
      have hrNot : fi.id ∉ LcMonoAlt.freeVarsList rest :=
        fun hm => hpre (List.mem_append_right _ hm)
      dsimp only [List.cons_append, MWpCtorAlts] at hc ⊢
      by_cases hci : layout.ctor.cidx = tag
      · rw [ite_eq_left hci] at hc ⊢
        dsimp only [bindAltParams] at hc ⊢
        cases hfs : evalAltFields layout.ctor xv layout.fields with
        | none => rw [hfs] at hc; exact False.elim hc
        | some fvs =>
          rw [hfs] at hc; dsimp only at hc ⊢
          by_cases hlen : (fvs.length == ps.length) = true
          · rw [ite_eq_left hlen] at hc ⊢
            exact bindAll_frame_not_free (LawfulBEq.eq_of_beq hlen) haNot hc
          · rw [ite_eq_right hlen] at hc; exact False.elim hc
      · rw [ite_eq_right hci] at hc ⊢; exact ih hrNot hkD hc

private theorem hoistOneAltCtor_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {rTy : LcTy}
    {layout : LcCtorLayout} {ps : List LcParam} {pre post : List LcMonoAlt}
    {fi : FunItem} {bNew : LcMonoCode}
    (hok : HoistItemOk (paramIds ps)
      (x :: (paramIds ps ++ (LcMonoAlt.freeVarsList pre ++ LcMonoAlt.freeVarsList post))) fi) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ .alt layout ps (fi.attach bNew) :: post)) →
      MWp ar Δ F J ρ Q X (fi.attach (.cases x rTy (pre ++ .alt layout ps bNew :: post))) := by
  intro F J ρ Q X h
  have hfx : fi.id ≠ x := fun he => hok.idFresh (List.mem_cons.mpr (.inl he))
  have hnotPs : fi.id ∉ paramIds ps := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_left _ hm)))
  have hpre : fi.id ∉ LcMonoAlt.freeVarsList pre := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ (List.mem_append_left _ hm))))
  have hpost : fi.id ∉ LcMonoAlt.freeVarsList post := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ (List.mem_append_right _ hm))))
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true, valEnvErase_ne ρ hfx.symm]
  cases hrx : ρ x with
  | none => rw [hrx] at h; exact False.elim h
  | some xv =>
    rw [hrx] at h; dsimp only at h ⊢
    cases htag : xv.tag? with
    | none => rw [htag] at h; exact False.elim h
    | some tag =>
      rw [htag] at h; dsimp only at h ⊢
      refine hoistOneAltPre_ctor (fun hkD hc => ?_) pre hpre
        (hoistOneAltPre_dflt
          (alts_frame_not_free (kD₁ := False) (kD₂ := False) post xv tag hpost id).2
          pre hpre) h
      dsimp only [MWpCtorAlts] at hc ⊢
      by_cases hci : layout.ctor.cidx = tag
      · rw [ite_eq_left hci] at hc ⊢
        dsimp only [bindAltParams] at hc ⊢
        cases hfs : evalAltFields layout.ctor xv layout.fields with
        | none => rw [hfs] at hc; exact False.elim hc
        | some fvs =>
          rw [hfs] at hc; dsimp only at hc ⊢
          by_cases hlen : (fvs.length == ps.length) = true
          · rw [ite_eq_left hlen] at hc ⊢
            exact hoistOneUnderBindAll_mwp (LawfulBEq.eq_of_beq hlen)
              hok.nonEmpty hnotPs hok.usedFresh hc
          · rw [ite_eq_right hlen] at hc; exact False.elim hc
      · rw [ite_eq_right hci] at hc ⊢
        exact (alts_frame_not_free post xv tag hpost hkD).1 hc

private theorem hoistOneAltDflt_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {rTy : LcTy}
    {pre post : List LcMonoAlt} {fi : FunItem} {bNew : LcMonoCode}
    (hok : HoistItemOk [] (x :: (LcMonoAlt.freeVarsList pre ++ LcMonoAlt.freeVarsList post)) fi) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ .dflt (fi.attach bNew) :: post)) →
      MWp ar Δ F J ρ Q X (fi.attach (.cases x rTy (pre ++ .dflt bNew :: post))) := by
  intro F J ρ Q X h
  have hfx : fi.id ≠ x := fun he => hok.idFresh (List.mem_cons.mpr (.inl he))
  have hpre : fi.id ∉ LcMonoAlt.freeVarsList pre := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_left _ hm)))
  have hpost : fi.id ∉ LcMonoAlt.freeVarsList post := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ hm)))
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true, valEnvErase_ne ρ hfx.symm]
  cases hrx : ρ x with
  | none => rw [hrx] at h; exact False.elim h
  | some xv =>
    rw [hrx] at h; dsimp only at h ⊢
    cases htag : xv.tag? with
    | none => rw [htag] at h; exact False.elim h
    | some tag =>
      rw [htag] at h; dsimp only at h ⊢
      refine hoistOneAltPre_ctor (fun hkD hc => (alts_frame_not_free post xv tag hpost hkD).1 hc)
        pre hpre (hoistOneAltPre_dflt (fun hd => by
          dsimp only [MWpDfltAlts, FunItem.attach, MWp] at hd
          rw [hok.nonEmpty, ite_eq_right Bool.false_ne_true] at hd; exact hd) pre hpre) h

private theorem freeVarsList_append :
    ∀ (l₁ l₂ : List LcMonoAlt),
      LcMonoAlt.freeVarsList (l₁ ++ l₂) = LcMonoAlt.freeVarsList l₁ ++ LcMonoAlt.freeVarsList l₂
  | [], _ => rfl
  | _ :: tl, l₂ => by
    dsimp only [List.cons_append, LcMonoAlt.freeVarsList]
    rw [freeVarsList_append tl l₂, List.append_assoc]

private theorem freeVarsList_reverse_mem {u : Nat} :
    ∀ (xs : List LcMonoAlt),
      u ∈ LcMonoAlt.freeVarsList xs.reverse ↔ u ∈ LcMonoAlt.freeVarsList xs
  | [] => Iff.rfl
  | a :: as => by
    rw [List.reverse_cons, freeVarsList_append, List.mem_append]
    dsimp only [LcMonoAlt.freeVarsList]
    rw [List.append_nil, List.mem_append, freeVarsList_reverse_mem as, or_comm]

private theorem attachFunItems_append :
    ∀ (xs ys : List FunItem) (k : LcMonoCode),
      attachFunItems (xs ++ ys) k = attachFunItems xs (attachFunItems ys k)
  | [], _, _ => rfl
  | _ :: rest, ys, k => congrArg _ (attachFunItems_append rest ys k)

private theorem cases_replace_pre_dflt {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {a₁ a₂ : LcMonoAlt} {post : List LcMonoAlt}
    (h0 : MWpDfltAlts ar Δ F J ρ Q X (a₁ :: post) → MWpDfltAlts ar Δ F J ρ Q X (a₂ :: post))
    (pre : List LcMonoAlt) :
    MWpDfltAlts ar Δ F J ρ Q X (pre ++ a₁ :: post) →
    MWpDfltAlts ar Δ F J ρ Q X (pre ++ a₂ :: post) := by
  induction pre with
  | nil => exact h0
  | cons a _ ih => cases a with | dflt _ => exact id | alt _ _ _ => exact ih

private theorem cases_replace_pre_ctor {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {xv : PVal} {tag : Nat}
    {a₁ a₂ : LcMonoAlt} {post : List LcMonoAlt}
    (h0 : ∀ {kD₁ kD₂ : Prop}, (kD₁ → kD₂) →
      MWpCtorAlts ar Δ F J ρ Q X xv tag (a₁ :: post) kD₁ →
      MWpCtorAlts ar Δ F J ρ Q X xv tag (a₂ :: post) kD₂)
    (pre : List LcMonoAlt) :
    ∀ {kD₁ kD₂ : Prop}, (kD₁ → kD₂) →
      MWpCtorAlts ar Δ F J ρ Q X xv tag (pre ++ a₁ :: post) kD₁ →
      MWpCtorAlts ar Δ F J ρ Q X xv tag (pre ++ a₂ :: post) kD₂ := by
  induction pre with
  | nil => exact fun hkD h => h0 hkD h
  | cons a _ ih =>
    intro _ _ hkD hc
    cases a with
    | dflt _ => exact ih hkD hc
    | alt l0 _ _ =>
      dsimp only [List.cons_append, MWpCtorAlts] at hc ⊢
      by_cases hci : l0.ctor.cidx = tag
      · rw [ite_eq_left hci] at hc ⊢; exact hc
      · rw [ite_eq_right hci] at hc ⊢; exact ih hkD hc

private theorem mwpCtorAlts_kD_mono {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {xv : PVal} {tag : Nat}
    {post : List LcMonoAlt} {kD₁ kD₂ : Prop} (hkD : kD₁ → kD₂) :
    MWpCtorAlts ar Δ F J ρ Q X xv tag post kD₁ →
    MWpCtorAlts ar Δ F J ρ Q X xv tag post kD₂ :=
  MWpCtorAlts_frame_conseq (PEnv.le_refl Δ) xv tag post hkD
    (fun _ _ => rfl) (fun f _ => MFOptLe.refl (F f)) (fun _ _ _ hj => hj)
    (fun _ _ => rfl) (fun _ hr => hr) (fun _ hc => hc)

private theorem cases_replace_alt_ctor_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {x : Nat} {rTy : LcTy}
    {layout : LcCtorLayout} {ps : List LcParam} {b₁ b₂ : LcMonoCode}
    (pre post : List LcMonoAlt)
    (hb : ∀ ρ', MWp ar Δ (F.eraseList (paramIds ps)) J ρ' Q X b₁ →
      MWp ar Δ (F.eraseList (paramIds ps)) J ρ' Q X b₂)
    (h : MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ .alt layout ps b₁ :: post))) :
    MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ .alt layout ps b₂ :: post)) := by
  dsimp only [MWp] at h ⊢
  cases hrx : ρ x with
  | none => rw [hrx] at h; exact False.elim h
  | some xv =>
    rw [hrx] at h; dsimp only at h ⊢
    cases htag : xv.tag? with
    | none => rw [htag] at h; exact False.elim h
    | some tag =>
      rw [htag] at h; dsimp only at h ⊢
      refine cases_replace_pre_ctor (a₁ := .alt layout ps b₁) (a₂ := .alt layout ps b₂)
        (fun hkD hc => ?_) pre
        (cases_replace_pre_dflt (a₁ := .alt layout ps b₁) (a₂ := .alt layout ps b₂) id pre) h
      dsimp only [MWpCtorAlts] at hc ⊢
      by_cases hci : layout.ctor.cidx = tag
      · rw [ite_eq_left hci] at hc ⊢
        cases hbp : bindAltParams ρ xv layout.ctor layout.fields ps with
        | none => rw [hbp] at hc; exact False.elim hc
        | some ρ' => rw [hbp] at hc; exact hb ρ' hc
      · rw [ite_eq_right hci] at hc ⊢; exact mwpCtorAlts_kD_mono hkD hc

private theorem cases_replace_alt_dflt_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {x : Nat} {rTy : LcTy}
    {b₁ b₂ : LcMonoCode} (pre post : List LcMonoAlt)
    (hb : MWp ar Δ F J ρ Q X b₁ → MWp ar Δ F J ρ Q X b₂)
    (h : MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ .dflt b₁ :: post))) :
    MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ .dflt b₂ :: post)) := by
  dsimp only [MWp] at h ⊢
  cases hrx : ρ x with
  | none => rw [hrx] at h; exact False.elim h
  | some xv =>
    rw [hrx] at h; dsimp only at h ⊢
    cases htag : xv.tag? with
    | none => rw [htag] at h; exact False.elim h
    | some tag =>
      rw [htag] at h; dsimp only at h ⊢
      exact cases_replace_pre_ctor (a₁ := .dflt b₁) (a₂ := .dflt b₂)
        (fun hkD hc => mwpCtorAlts_kD_mono hkD hc)
        pre (cases_replace_pre_dflt (a₁ := .dflt b₁) (a₂ := .dflt b₂) hb pre) h

private theorem rev_cons_append (xs ys : List LcMonoAlt) (a : LcMonoAlt) :
    xs.reverse ++ a :: ys = (a :: xs).reverse ++ ys := by
  rw [List.reverse_cons, List.append_assoc]; rfl

private theorem pullAltsStep_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {rTy : LcTy}
    (todo : List LcMonoAlt) :
    ∀ (seenRev : List LcMonoAlt) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
      (Q : PPost) (X : PXPost),
      MWp ar Δ F J ρ Q X (.cases x rTy (seenRev.reverse ++ todo)) →
      MWp ar Δ F J ρ Q X
        (attachFunItems (pullAltsStep x seenRev todo).1
          (.cases x rTy (seenRev.reverse ++ (pullAltsStep x seenRev todo).2))) := by
  cases todo with
  | nil => intro _ _ _ _ _ _ h; exact h
  | cons a rest =>
    intro seenRev F J ρ Q X h
    cases a with
    | alt layout ps b =>
      dsimp only [pullAltsStep]
      have hex := extractAllHoistable_spec (funPrefixLen b) (paramIds ps)
        (x :: (paramIds ps ++ (LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest))) b
      rcases hEq : extractAllHoistable (funPrefixLen b) (paramIds ps)
        (x :: (paramIds ps ++ (LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest))) b
        with ⟨items1, bRest⟩
      rw [hEq] at hex; dsimp only at hex ⊢
      rcases hRest : pullAltsStep x (LcMonoAlt.alt layout ps bRest :: seenRev) rest
        with ⟨restItems, restAlts⟩
      dsimp only; rw [attachFunItems_append]
      have hstep1 := cases_replace_alt_ctor_mwp seenRev.reverse rest
        (fun ρ' hb => hex.2 ar Δ _ J ρ' Q X hb) h
      have hokRev : ∀ fi ∈ items1, HoistItemOk (paramIds ps)
          (x :: (paramIds ps ++
            (LcMonoAlt.freeVarsList seenRev.reverse ++ LcMonoAlt.freeVarsList rest))) fi := by
        intro fi hfi; have h0 := hex.1 fi hfi
        refine ⟨h0.nonEmpty, fun hm => h0.idFresh ?_, h0.usedFresh⟩
        rcases List.mem_cons.mp hm with rfl | h1
        · exact List.mem_cons_self ..
        · refine List.mem_cons_of_mem x ?_
          rcases List.mem_append.mp h1 with hps | h2
          · exact List.mem_append_left _ hps
          · refine List.mem_append_right _ ?_
            rcases List.mem_append.mp h2 with hsr | hr
            · exact List.mem_append_left _ ((freeVarsList_reverse_mem seenRev).mp hsr)
            · exact List.mem_append_right _ hr
      have hstep2 := hoistList_mwp
        (fun body => .cases x rTy (seenRev.reverse ++ .alt layout ps body :: rest))
        (fun _ _ hok => hoistOneAltCtor_mwp hok) items1 bRest hokRev F J ρ Q X hstep1
      refine attachList_congr_mwp items1 (fun F' J' ρ' Q' X' hc => ?_) F J ρ Q X hstep2
      rw [rev_cons_append] at hc
      have h3 := pullAltsStep_mwp rest (.alt layout ps bRest :: seenRev) F' J' ρ' Q' X' hc
      rw [hRest] at h3; dsimp only at h3; rw [← rev_cons_append] at h3; exact h3
    | dflt b =>
      dsimp only [pullAltsStep]
      have hex := extractAllHoistable_spec (funPrefixLen b) []
        (x :: (LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest)) b
      rcases hEq : extractAllHoistable (funPrefixLen b) []
        (x :: (LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest)) b
        with ⟨items1, bRest⟩
      rw [hEq] at hex; dsimp only at hex ⊢
      rcases hRest : pullAltsStep x (LcMonoAlt.dflt bRest :: seenRev) rest
        with ⟨restItems, restAlts⟩
      dsimp only; rw [attachFunItems_append]
      have hstep1 := cases_replace_alt_dflt_mwp seenRev.reverse rest (hex.2 ar Δ F J ρ Q X) h
      have hokRev : ∀ fi ∈ items1, HoistItemOk []
          (x :: (LcMonoAlt.freeVarsList seenRev.reverse ++ LcMonoAlt.freeVarsList rest)) fi := by
        intro fi hfi; have h0 := hex.1 fi hfi
        refine ⟨h0.nonEmpty, fun hm => h0.idFresh ?_, h0.usedFresh⟩
        rcases List.mem_cons.mp hm with rfl | h2
        · exact List.mem_cons_self ..
        · refine List.mem_cons_of_mem x ?_
          rcases List.mem_append.mp h2 with hsr | hr
          · exact List.mem_append_left _ ((freeVarsList_reverse_mem seenRev).mp hsr)
          · exact List.mem_append_right _ hr
      have hstep2 := hoistList_mwp
        (fun body => .cases x rTy (seenRev.reverse ++ .dflt body :: rest))
        (fun _ _ hok => hoistOneAltDflt_mwp hok) items1 bRest hokRev F J ρ Q X hstep1
      refine attachList_congr_mwp items1 (fun F' J' ρ' Q' X' hc => ?_) F J ρ Q X hstep2
      rw [rev_cons_append] at hc
      have h3 := pullAltsStep_mwp rest (.dflt bRest :: seenRev) F' J' ρ' Q' X' hc
      rw [hRest] at h3; dsimp only at h3; rw [← rev_cons_append] at h3; exact h3
termination_by structural todo

/-! ## 5. Main `pullFunDecls_mwp` & Module Theorems (`<= std3`) -/

private theorem let_cont_congr_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {x : Nat} {ty : LcTy} {v : LcMonoVal}
    {k₁ k₂ : LcMonoCode}
    (hk : ∀ r, MWp ar Δ (F.erase x) J (ρ.set x r) Q X k₁ →
      MWp ar Δ (F.erase x) J (ρ.set x r) Q X k₂)
    (h : MWp ar Δ F J ρ Q X (.let_ x ty v k₁)) :
    MWp ar Δ F J ρ Q X (.let_ x ty v k₂) :=
  MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
    (fun f _ => MFOptLe.refl (F f)) (fun _ _ => rfl) hk (fun _ hc => hc) h

private theorem fun_body_congr_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {f : Nat} {ps : List LcParam} {rTy : LcTy}
    {b₁ b₂ k : LcMonoCode} (hemp : ¬ ps.isEmpty = true)
    (hb : ∀ as P E, MWp ar Δ (F.eraseList (paramIds ps)) PJEnv.empty (ρ.bindAll ps as) P E b₁ →
      MWp ar Δ (F.eraseList (paramIds ps)) PJEnv.empty (ρ.bindAll ps as) P E b₂)
    (h : MWp ar Δ F J ρ Q X (.fun_ f ps rTy b₁ k)) :
    MWp ar Δ F J ρ Q X (.fun_ f ps rTy b₂ k) := by
  dsimp only [MWp] at h ⊢
  rw [ite_eq_right hemp] at h ⊢
  refine MWp_conseq (PEnv.le_refl Δ) (fun u => ?_) (PJEnv.le_refl J)
    (fun _ hr => hr) (fun _ hc => hc) h
  by_cases huf : u = f
  · subst huf; rw [mfSet_self, mfSet_self]
    exact ⟨rfl, fun as P E h => ⟨h.1, hb as P E h.2⟩⟩
  · rw [mfSet_ne _ _ huf, mfSet_ne _ _ huf]; exact MFOptLe.refl (F u)

mutual
/-- Weakest-precondition preservation for `pullFunDecls` (`<= std3`). -/
theorem pullFunDecls_mwp {ar : PArity} {Δ : PEnv}
    (c : LcMonoCode) {F : MFEnv} {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost}
    (h : MWp ar Δ F J ρ Q X c) : MWp ar Δ F J ρ Q X (pullFunDecls c) := by
  cases c with
  | let_ x ty v k =>
    dsimp only [pullFunDecls, pullOverLet]
    have hk := let_cont_congr_mwp (fun _ hr => pullFunDecls_mwp k hr) h
    have hex := extractAllHoistable_spec (funPrefixLen (pullFunDecls k))
      [x] (x :: v.freeVars) (pullFunDecls k)
    rcases hEq : extractAllHoistable (funPrefixLen (pullFunDecls k))
      [x] (x :: v.freeVars) (pullFunDecls k) with ⟨items, rest⟩
    rw [hEq] at hex; dsimp only at hex ⊢
    exact hoistList_mwp (.let_ x ty v) (fun _ _ hok => hoistOneOverLet_mwp hok)
      items rest hex.1 F J ρ Q X (let_cont_congr_mwp (fun _ hr => hex.2 ar Δ _ J _ Q X hr) hk)
  | fun_ f ps rTy body k =>
    dsimp only [pullFunDecls, pullOverFunBody]
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp]; dsimp only [MWp] at h; rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp]
      have hne : ps.isEmpty = false := Bool.eq_false_iff.mpr hemp
      have hk1 : MWp ar Δ F J ρ Q X (.fun_ f ps rTy body (pullFunDecls k)) := by
        dsimp only [MWp] at h ⊢; rw [ite_eq_right hemp] at h ⊢; exact pullFunDecls_mwp k h
      have h1 := fun_body_congr_mwp hemp (fun _ _ _ hb => pullFunDecls_mwp body hb) hk1
      have hex := extractAllHoistable_spec (funPrefixLen (pullFunDecls body)) (paramIds ps)
        (f :: (paramIds ps ++ eraseNats (pullFunDecls k).freeVars [f])) (pullFunDecls body)
      rcases hEq : extractAllHoistable (funPrefixLen (pullFunDecls body)) (paramIds ps)
        (f :: (paramIds ps ++ eraseNats (pullFunDecls k).freeVars [f])) (pullFunDecls body)
        with ⟨bItems, bRest⟩
      rw [hEq] at hex; dsimp only at hex ⊢
      exact hoistList_mwp (fun b => .fun_ f ps rTy b (pullFunDecls k))
        (fun _ _ hok => hoistOneOverFunBody_mwp hne hok) bItems bRest hex.1 F J ρ Q X
        (fun_body_congr_mwp hemp (fun _ _ _ hb => hex.2 ar Δ _ PJEnv.empty _ _ _ hb) h1)
  | jp j ps rTy body k =>
    dsimp only [pullFunDecls, pullOverJp]
    have h1 : MWp ar Δ F J ρ Q X (.jp j ps rTy (pullFunDecls body) (pullFunDecls k)) :=
      fun Jj hcl =>
        pullFunDecls_mwp k (h Jj fun as hlen hb => hcl as hlen (pullFunDecls_mwp body hb))
    have hexK := extractAllHoistable_spec (funPrefixLen (pullFunDecls k)) []
      (eraseNats (pullFunDecls body).freeVars (paramIds ps)) (pullFunDecls k)
    rcases hEqK : extractAllHoistable (funPrefixLen (pullFunDecls k)) []
      (eraseNats (pullFunDecls body).freeVars (paramIds ps)) (pullFunDecls k) with ⟨kItems, kRest⟩
    rw [hEqK] at hexK; dsimp only at hexK ⊢
    have h3 := hoistList_mwp (.jp j ps rTy (pullFunDecls body))
      (fun _ _ hok => hoistOneOverJpCont_mwp hok) kItems kRest hexK.1 F J ρ Q X
      (fun Jj hcl => hexK.2 ar Δ F (J.set j Jj) ρ Q X (h1 Jj hcl))
    have hexB := extractAllHoistable_spec (funPrefixLen (pullFunDecls body)) (paramIds ps)
      (paramIds ps ++ kRest.freeVars) (pullFunDecls body)
    rcases hEqB : extractAllHoistable (funPrefixLen (pullFunDecls body)) (paramIds ps)
      (paramIds ps ++ kRest.freeVars) (pullFunDecls body) with ⟨bItems, bRest⟩
    rw [hEqB] at hexB; dsimp only at hexB ⊢
    refine attachList_congr_mwp kItems (fun F' J' ρ' Q' X' hj => ?_) F J ρ Q X h3
    exact hoistList_mwp (fun b => .jp j ps rTy b kRest)
      (fun _ _ hok => hoistOneOverJpBody_mwp hok) bItems bRest hexB.1 F' J' ρ' Q' X'
      (fun Jj hcl => hj Jj fun as hlen hb => hcl as hlen (hexB.2 ar Δ _ _ _ Q' X' hb))
  | jmp _ _ => exact h
  | cases x rTy alts =>
    dsimp only [pullFunDecls, pullOverCases]
    have h1 : MWp ar Δ F J ρ Q X (.cases x rTy (pullFunDeclsAlts alts)) := by
      dsimp only [MWp] at h ⊢
      cases hrx : ρ x with
      | none => rw [hrx] at h; exact False.elim h
      | some xv =>
        rw [hrx] at h; dsimp only at h ⊢
        cases htag : xv.tag? with
        | none => rw [htag] at h; exact False.elim h
        | some tag =>
          rw [htag] at h; dsimp only at h ⊢
          exact pullFunDeclsCtorAlts_mwp xv tag alts (pullFunDeclsDfltAlts_mwp alts) h
    have hp := pullAltsStep_mwp (pullFunDeclsAlts alts) [] F J ρ Q X h1
    rcases hEq : pullAltsStep x [] (pullFunDeclsAlts alts) with ⟨items, altsRest⟩
    rw [hEq] at hp; exact hp
  | ret _ => exact h
  | unreach _ => exact h
termination_by structural c

/-- `MWpCtorAlts` preservation under `pullFunDeclsAlts`. -/
private theorem pullFunDeclsCtorAlts_mwp {ar : PArity} {Δ : PEnv} (xv : PVal) (tag : Nat)
    (alts : List LcMonoAlt) {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {kD₁ kD₂ : Prop}
    (hkD : kD₁ → kD₂) (h : MWpCtorAlts ar Δ F J ρ Q X xv tag alts kD₁) :
    MWpCtorAlts ar Δ F J ρ Q X xv tag (pullFunDeclsAlts alts) kD₂ := by
  cases alts with
  | nil => exact hkD h
  | cons a rest =>
    cases a with
    | alt layout ps b =>
      dsimp only [pullFunDeclsAlts, MWpCtorAlts] at h ⊢
      by_cases hci : layout.ctor.cidx = tag
      · rw [ite_eq_left hci] at h ⊢
        cases hbp : bindAltParams ρ xv layout.ctor layout.fields ps with
        | none => rw [hbp] at h; exact False.elim h
        | some ρ' => rw [hbp] at h; exact pullFunDecls_mwp b h
      · rw [ite_eq_right hci] at h ⊢; exact pullFunDeclsCtorAlts_mwp xv tag rest hkD h
    | dflt _ => exact pullFunDeclsCtorAlts_mwp xv tag rest hkD h
termination_by structural alts

/-- `MWpDfltAlts` preservation under `pullFunDeclsAlts`. -/
private theorem pullFunDeclsDfltAlts_mwp {ar : PArity} {Δ : PEnv}
    (alts : List LcMonoAlt) {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (h : MWpDfltAlts ar Δ F J ρ Q X alts) :
    MWpDfltAlts ar Δ F J ρ Q X (pullFunDeclsAlts alts) := by
  cases alts with
  | nil => exact False.elim h
  | cons a rest =>
    cases a with
    | dflt b => exact pullFunDecls_mwp b h
    | alt _ _ _ => exact pullFunDeclsDfltAlts_mwp rest h
termination_by structural alts
end

private theorem pullFunDeclsMod_arityOf (m : LcMonoModule) :
    (pullFunDeclsMod m).arityOf = m.arityOf := by
  funext f
  dsimp only [pullFunDeclsMod, LcMonoModule.arityOf]
  induction m.decls with
  | nil => rfl
  | cons d ds ih =>
    dsimp only [List.map, List.find?, pullFunDeclsDecl]
    cases d.name == f with
    | true => rfl
    | false => exact ih

/-- Whole-module `PullFunDecls` soundness (`<= std3`). -/
theorem pullFunDecls_mmoduleOk {Δ : PEnv} {m : LcMonoModule} (hok : MModuleOk Δ m) :
    MModuleOk Δ (pullFunDeclsMod m) := by
  intro d' hd' as Q X hlen hΔ
  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
  rw [pullFunDeclsMod_arityOf]
  exact pullFunDecls_mwp d.body (hok d hd as Q X hlen hΔ)

/-- Measure-indexed `PullFunDecls` soundness for recursive modules (`<= std3`). -/
theorem pullFunDecls_mmoduleOkIdx {Δ : Nat → PEnv} {m : LcMonoModule} (hok : MModuleOkIdx Δ m) :
    MModuleOkIdx Δ (pullFunDeclsMod m) := by
  refine ⟨hok.1, fun k d' hd' as Q X hlen hΔ => ?_⟩
  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
  rw [pullFunDeclsMod_arityOf]
  exact pullFunDecls_mwp d.body (hok.2 k d hd as Q X hlen hΔ)

end LeanQbe.T.LeanLCNF.Mono
