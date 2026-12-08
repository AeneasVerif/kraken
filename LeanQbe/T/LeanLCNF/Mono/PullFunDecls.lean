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
  deriving Repr, BEq, Inhabited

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
@[expose] def extractOneHoistable (forbidUsed forbidIds : List Nat) :
    LcMonoCode → Option (FunItem × LcMonoCode)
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

/-- Extract up to `fuel` hoistable `.fun_` items from `c`'s leading `.fun_` prefix. -/
@[expose] def extractAllHoistable :
    Nat → List Nat → List Nat → LcMonoCode → List FunItem × LcMonoCode
  | 0, _, _, c => ([], c)
  | n + 1, forbidUsed, forbidIds, c =>
    match extractOneHoistable forbidUsed forbidIds c with
    | none => ([], c)
    | some (fi, rest) =>
      let (more, tail) := extractAllHoistable n forbidUsed forbidIds rest
      (fi :: more, tail)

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
@[expose] def pullAltsStep (x : Nat) :
    List LcMonoAlt → List LcMonoAlt → List FunItem × List LcMonoAlt
  | _, [] => ([], [])
  | seenRev, .alt layout ps b :: rest =>
    let pIds := paramIds ps
    let otherFvs := LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest
    let (items, bRest) :=
      extractAllHoistable (funPrefixLen b) pIds (x :: (pIds ++ otherFvs)) b
    let alt' := LcMonoAlt.alt layout ps bRest
    let (restItems, restAlts) := pullAltsStep x (alt' :: seenRev) rest
    (items ++ restItems, alt' :: restAlts)
  | seenRev, .dflt b :: rest =>
    let otherFvs := LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest
    let (items, bRest) :=
      extractAllHoistable (funPrefixLen b) [] (x :: otherFvs) b
    let alt' := LcMonoAlt.dflt bRest
    let (restItems, restAlts) := pullAltsStep x (alt' :: seenRev) rest
    (items ++ restItems, alt' :: restAlts)

/-- Pull hoistable `.fun_`s out of `cases x rTy alts'`. -/
@[expose] def pullOverCases (x : Nat) (rTy : LcTy) (alts' : List LcMonoAlt) : LcMonoCode :=
  let (items, altsRest) := pullAltsStep x [] alts'
  attachFunItems items (.cases x rTy altsRest)

mutual
/-- Bottom-up `PullFunDecls` pass on `LcMonoCode`. -/
@[expose] def pullFunDecls : LcMonoCode → LcMonoCode
  | .let_ x ty v k => pullOverLet x ty v (pullFunDecls k)
  | .fun_ f ps rTy body k => pullOverFunBody f ps rTy (pullFunDecls body) (pullFunDecls k)
  | .jp j ps rTy body k => pullOverJp j ps rTy (pullFunDecls body) (pullFunDecls k)
  | .jmp j as => .jmp j as
  | .cases x rTy alts => pullOverCases x rTy (pullFunDeclsAlts alts)
  | .ret a => .ret a
  | .unreach ty => .unreach ty

/-- Map `pullFunDecls` across `List LcMonoAlt`. -/
@[expose] def pullFunDeclsAlts : List LcMonoAlt → List LcMonoAlt
  | [] => []
  | .alt layout ps b :: rest => .alt layout ps (pullFunDecls b) :: pullFunDeclsAlts rest
  | .dflt b :: rest => .dflt (pullFunDecls b) :: pullFunDeclsAlts rest
end

/-- Apply `pullFunDecls` to a top-level `LcMonoDecl`. -/
@[expose] def pullFunDeclsDecl (d : LcMonoDecl) : LcMonoDecl :=
  { d with body := pullFunDecls d.body }

/-- Apply `pullFunDecls` across an entire `LcMonoModule`. -/
@[expose] def pullFunDeclsMod (m : LcMonoModule) : LcMonoModule :=
  { m with decls := m.decls.map pullFunDeclsDecl }

/-! ## 3. Guard Unpacking & Core 1-Step Hoisting Lemmas (`<= std3`) -/

/-- Decoded proposition equivalent of `canHoistItem forbidUsed forbidIds fi = true`. -/
structure HoistItemOk (forbidUsed forbidIds : List Nat) (fi : FunItem) : Prop where
  nonEmpty  : fi.params.isEmpty = false
  idFresh   : fi.id ∉ forbidIds
  usedFresh : ∀ u ∈ fi.freeVars, u ∉ forbidUsed

private theorem hoistItemOk_of_bool {forbidUsed forbidIds : List Nat} {fi : FunItem}
    (h : canHoistItem forbidUsed forbidIds fi = true) :
    HoistItemOk forbidUsed forbidIds fi := by
  dsimp only [canHoistItem] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hne, hid⟩, hused⟩
  refine ⟨hne, ?_, ?_⟩
  · intro hm; rw [List.contains_iff_mem.mpr hm] at hid; contradiction
  · intro u hu hm
    have hany : fi.freeVars.any (fun z => forbidUsed.contains z) = true :=
      List.any_eq_true.mpr ⟨u, hu, List.contains_iff_mem.mpr hm⟩
    rw [hany] at hused
    contradiction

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

/-- Swap two independent adjacent local `.fun_` declarations. -/
theorem swapFunFun_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {fi₁ fi₂ : FunItem} {k : LcMonoCode}
    (hne₁ : fi₁.params.isEmpty = false)
    (hne₂ : fi₂.params.isEmpty = false)
    (hid : fi₂.id ≠ fi₁.id)
    (h12 : fi₁.id ∉ fi₂.freeVars)
    (h21 : fi₂.id ∉ fi₁.freeVars)
    (h : MWp ar Δ F J ρ Q X (fi₁.attach (fi₂.attach k))) :
    MWp ar Δ F J ρ Q X (fi₂.attach (fi₁.attach k)) := by
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hne₁, hne₂] at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hρEq : valEnvErase (valEnvErase ρ fi₁.id) fi₂.id =
      valEnvErase (valEnvErase ρ fi₂.id) fi₁.id := by
    funext u; dsimp only [valEnvErase]
    by_cases h1 : u = fi₂.id <;> by_cases h2 : u = fi₁.id <;> simp [h1, h2]
  rw [hρEq] at h
  refine MWp_conseq (PEnv.le_refl Δ) ?_ (PJEnv.le_refl J) (fun _ hr => hr) (fun _ hc => hc) h
  intro u
  dsimp only [MFEnv.set]
  by_cases hu2 : u = fi₂.id
  · subst hu2
    have hne' : ¬ (fi₂.id = fi₁.id) := hid
    simp only [↓reduceIte, hne', MFOptLe, true_and]
    intro as P E ⟨hlen, hb⟩
    refine ⟨hlen, funBody_env_agree hlen (fun z hz => ?_) (fun z hz => ?_) hb⟩
    · have hz1 : z ≠ fi₁.id := fun he => h12 (he ▸ hz)
      simp [MFEnv.set, hz1]
    · have hz1 : z ≠ fi₁.id := fun he => h12 (he ▸ hz)
      simp [valEnvErase, hz1]
  · by_cases hu1 : u = fi₁.id
    · subst hu1
      simp only [hu2, ↓reduceIte, MFOptLe, true_and]
      intro as P E ⟨hlen, hb⟩
      refine ⟨hlen, funBody_env_agree hlen (fun z hz => ?_) (fun z hz => ?_) hb⟩
      · have hz2 : z ≠ fi₂.id := fun he => h21 (he ▸ hz)
        simp [MFEnv.set, hz2]
      · have hz2 : z ≠ fi₂.id := fun he => h21 (he ▸ hz)
        simp [valEnvErase, hz2]
    · simp only [hu2, hu1, ↓reduceIte]
      exact MFOptLe.refl (F u)

/-- Congruence under attaching one valid `FunItem`. -/
private theorem attach_congr_mwp {ar : PArity} {Δ : PEnv} {fi : FunItem} {k₁ k₂ : LcMonoCode}
    (himp : ∀ F J ρ Q X, MWp ar Δ F J ρ Q X k₁ → MWp ar Δ F J ρ Q X k₂) :
    ∀ F J ρ Q X, MWp ar Δ F J ρ Q X (fi.attach k₁) → MWp ar Δ F J ρ Q X (fi.attach k₂) := by
  intro F J ρ Q X h
  dsimp only [FunItem.attach, MWp] at h ⊢
  by_cases hemp : fi.params.isEmpty = true
  · rw [ite_eq_left hemp] at h; exact False.elim h
  · rw [ite_eq_right hemp] at h ⊢
    exact himp _ _ _ _ _ h

/-- Soundness and postconditions of `extractOneHoistable`. -/
private theorem extractOneHoistable_spec :
    ∀ (c : LcMonoCode) (forbidUsed forbidIds : List Nat) (fi : FunItem) (rest : LcMonoCode),
      extractOneHoistable forbidUsed forbidIds c = some (fi, rest) →
      HoistItemOk forbidUsed forbidIds fi ∧
      ∀ ar Δ F J ρ Q X, MWp ar Δ F J ρ Q X c → MWp ar Δ F J ρ Q X (fi.attach rest)
  | .let_ .., _, _, _, _, h | .jp .., _, _, _, _, h | .jmp .., _, _, _, _, h
  | .cases .., _, _, _, _, h | .ret .., _, _, _, _, h | .unreach .., _, _, _, _, h => by
    simp [extractOneHoistable] at h
  | .fun_ f ps rTy body k, forbidUsed, forbidIds, fi, rest, h => by
    dsimp only [extractOneHoistable] at h
    let cur : FunItem := { id := f, params := ps, retTy := rTy, body := body }
    by_cases hcan : canHoistItem forbidUsed forbidIds cur = true
    · rw [ite_eq_left hcan] at h
      injection h with hp
      injection hp with hfi hrest
      subst hfi; subst hrest
      exact ⟨hoistItemOk_of_bool hcan, fun _ _ _ _ _ _ _ h0 => h0⟩
    · rw [ite_eq_right hcan] at h
      by_cases hemp : ps.isEmpty = true
      · rw [ite_eq_left hemp] at h; simp at h
      · rw [ite_eq_right hemp] at h
        cases hex : extractOneHoistable (f :: forbidUsed) (f :: (cur.freeVars ++ forbidIds)) k with
        | none => rw [hex] at h; simp at h
        | some pair =>
          rw [hex] at h
          rcases pair with ⟨fi2, rest'⟩
          injection h with hp
          injection hp with hfi hrest
          subst hfi; subst hrest
          rcases extractOneHoistable_spec k (f :: forbidUsed) (f :: (cur.freeVars ++ forbidIds))
            fi2 rest' hex with ⟨hok2, hwp2⟩
          have hne_cur : cur.params.isEmpty = false := Bool.eq_false_iff.mpr hemp
          have hid_ne : fi2.id ≠ cur.id := fun he => hok2.idFresh (List.mem_cons.mpr (.inl he))
          have hnot_cur_fv : fi2.id ∉ cur.freeVars := fun hm =>
            hok2.idFresh (List.mem_cons.mpr (.inr (List.mem_append_left _ hm)))
          have hnot_forbid_id : fi2.id ∉ forbidIds := fun hm =>
            hok2.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ hm)))
          have hcur_not_fi2 : cur.id ∉ fi2.freeVars := fun hm =>
            hok2.usedFresh cur.id hm (List.mem_cons_self ..)
          have hused_ok : ∀ u ∈ fi2.freeVars, u ∉ forbidUsed := fun u hu hm =>
            hok2.usedFresh u hu (List.mem_cons_of_mem f hm)
          refine ⟨⟨hok2.nonEmpty, hnot_forbid_id, hused_ok⟩, fun ar Δ F J ρ Q X hc => ?_⟩
          have hc1 : MWp ar Δ F J ρ Q X (cur.attach (fi2.attach rest')) :=
            attach_congr_mwp (hwp2 ar Δ) F J ρ Q X hc
          exact swapFunFun_mwp hne_cur hok2.nonEmpty hid_ne hcur_not_fi2 hnot_cur_fv hc1

/-- Soundness and postconditions of `extractAllHoistable`. -/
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
      dsimp only
      rcases extractOneHoistable_spec c forbidUsed forbidIds fi rest1 hex with ⟨hok1, hwp1⟩
      have ih := extractAllHoistable_spec n forbidUsed forbidIds rest1
      rcases hexAll : extractAllHoistable n forbidUsed forbidIds rest1 with ⟨more, tail⟩
      rw [hexAll] at ih
      dsimp only at ih ⊢
      refine ⟨fun item hmem => ?_, fun ar Δ F J ρ Q X hc => ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hmore
        · exact hok1
        · exact ih.1 item hmore
      · dsimp only [attachFunItems, List.foldr]
        exact attach_congr_mwp (ih.2 ar Δ) F J ρ Q X (hwp1 ar Δ F J ρ Q X hc)

/-! ## 4. Hoisting Across `let_`, `jp`, `fun_`, and `cases` -/

/-- Hoist one valid `FunItem` above `let_ x ty v k`. -/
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
  rw [hok.nonEmpty] at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  refine MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
    (fun u hu => ?_) (fun u hu => ?_) (fun r hk => ?_) (fun _ hc => hc) h
  · have hne : u ≠ fi.id := fun he => hfv (he ▸ hu)
    simp only [MFEnv.set, hne, ↓reduceIte]
    exact MFOptLe.refl (F u)
  · have hne : u ≠ fi.id := fun he => hfv (he ▸ hu)
    simp [valEnvErase, hne]
  · have hρEq : valEnvErase (ρ.set x r) fi.id = (valEnvErase ρ fi.id).set x r := by
      funext u; dsimp only [valEnvErase, PValEnv.set]
      by_cases h1 : u = fi.id
      · simp [h1, hfx]
      · by_cases h2 : u = x
        · simp [h2, hfx.symm]
        · simp [h1, h2]
    rw [hρEq] at hk
    refine MWp_conseq (PEnv.le_refl Δ) ?_ (PJEnv.le_refl J) (fun _ hr => hr) (fun _ hc => hc) hk
    intro u
    dsimp only [MFEnv.set, MFEnv.erase]
    by_cases hux : u = x
    · simp [hux, hfx.symm, MFOptLe]
    · by_cases huf : u = fi.id
      · subst huf
        simp only [hux, ↓reduceIte, MFOptLe, true_and]
        intro as P E ⟨hlen, hb⟩
        refine ⟨hlen, funBody_env_agree hlen (fun z hz => ?_) (fun z hz => ?_) hb⟩
        · have hzx : z ≠ x := fun he => hxfi (he ▸ hz)
          simp [MFEnv.erase, hzx]
        · have hzx : z ≠ x := fun he => hxfi (he ▸ hz)
          simp [PValEnv.set, hzx]
      · simp only [hux, huf, ↓reduceIte]
        exact MFOptLe.refl (F u)

private theorem hoistListOverLet_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {ty : LcTy}
    {v : LcMonoVal} :
    ∀ (items : List FunItem) (rest : LcMonoCode),
      (∀ fi ∈ items, HoistItemOk [x] (x :: v.freeVars) fi) →
      ∀ F J ρ Q X,
        MWp ar Δ F J ρ Q X (.let_ x ty v (attachFunItems items rest)) →
        MWp ar Δ F J ρ Q X (attachFunItems items (.let_ x ty v rest))
  | [], _, _, _, _, _, _, _, h => h
  | fi :: more, rest, hok, F, J, ρ, Q, X, h => by
    dsimp only [attachFunItems, List.foldr] at h ⊢
    have h1 := hoistOneOverLet_mwp (hok fi (List.mem_cons_self ..)) F J ρ Q X h
    exact attach_congr_mwp
      (hoistListOverLet_mwp more rest (fun item hm => hok item (List.mem_cons_of_mem fi hm)))
      F J ρ Q X h1

/-- Hoist one valid `FunItem` out of `jp`'s continuation `k` above `jp`. -/
private theorem hoistOneOverJpCont_mwp {ar : PArity} {Δ : PEnv} {j : Nat} {ps : List LcParam}
    {rTy : LcTy} {body k : LcMonoCode} {fi : FunItem}
    (hok : HoistItemOk [] (eraseNats body.freeVars (paramIds ps)) fi) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.jp j ps rTy body (fi.attach k)) →
      MWp ar Δ F J ρ Q X (fi.attach (.jp j ps rTy body k)) := by
  intro F J ρ Q X h
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hok.nonEmpty] at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  intro Jj hcl
  refine h Jj fun as hlen hbody => hcl as hlen ?_
  refine MWp_env_agree (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) hbody
  · by_cases hm : u ∈ paramIds ps
    · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]
    · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm, MFEnv.eraseList_eq_of_not_mem _ _ hm]
      have hne : u ≠ fi.id := fun he => hok.idFresh (he ▸ mem_eraseNats_of_not_mem hu hm)
      simp [MFEnv.set, hne]
  · by_cases hm : u ∈ paramIds ps
    · exact PValEnv.bindAll_mem_agree ps as ρ (valEnvErase ρ fi.id) hlen hm
    · rw [PValEnv.bindAll_eq_of_not_mem _ ps as hm, PValEnv.bindAll_eq_of_not_mem _ ps as hm]
      have hne : u ≠ fi.id := fun he => hok.idFresh (he ▸ mem_eraseNats_of_not_mem hu hm)
      simp [valEnvErase, hne]

private theorem hoistListOverJpCont_mwp {ar : PArity} {Δ : PEnv} {j : Nat} {ps : List LcParam}
    {rTy : LcTy} {body : LcMonoCode} :
    ∀ (items : List FunItem) (kRest : LcMonoCode),
      (∀ fi ∈ items, HoistItemOk [] (eraseNats body.freeVars (paramIds ps)) fi) →
      ∀ F J ρ Q X,
        MWp ar Δ F J ρ Q X (.jp j ps rTy body (attachFunItems items kRest)) →
        MWp ar Δ F J ρ Q X (attachFunItems items (.jp j ps rTy body kRest))
  | [], _, _, _, _, _, _, _, h => h
  | fi :: more, kRest, hok, F, J, ρ, Q, X, h => by
    dsimp only [attachFunItems, List.foldr] at h ⊢
    have h1 := hoistOneOverJpCont_mwp (hok fi (List.mem_cons_self ..)) F J ρ Q X h
    exact attach_congr_mwp
      (hoistListOverJpCont_mwp more kRest (fun item hm => hok item (List.mem_cons_of_mem fi hm)))
      F J ρ Q X h1

/-- Hoist one valid `FunItem` out of `jp`'s body above `jp`. -/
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
  rw [hok.nonEmpty] at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  intro Jj hcl
  have hk := h Jj fun as hlen hbody => hcl as hlen (by
    have hρEq : valEnvErase (ρ.bindAll ps as) fi.id = (valEnvErase ρ fi.id).bindAll ps as := by
      funext u
      by_cases hm : u ∈ paramIds ps
      · have hne : u ≠ fi.id := fun he => hnotPs (he ▸ hm)
        rw [valEnvErase_ne _ hne]
        exact PValEnv.bindAll_mem_agree ps as ρ (valEnvErase ρ fi.id) hlen hm
      · rw [PValEnv.bindAll_eq_of_not_mem (valEnvErase ρ fi.id) ps as hm]
        by_cases huf : u = fi.id
        · subst huf; simp [valEnvErase]
        · rw [valEnvErase_ne _ huf, PValEnv.bindAll_eq_of_not_mem ρ ps as hm,
              valEnvErase_ne _ huf]
    rw [hρEq] at hbody
    refine MWp_conseq (PEnv.le_refl Δ) ?_ (PJEnv.le_refl _) (fun _ hr => hr) (fun _ hc => hc) hbody
    intro u
    by_cases hm : u ∈ paramIds ps
    · have hne : u ≠ fi.id := fun he => hnotPs (he ▸ hm)
      dsimp only [MFEnv.set]
      simp only [hne, ↓reduceIte]
      rw [MFEnv.eraseList_eq_none_of_mem F _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]
      trivial
    · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm]
      dsimp only [MFEnv.set]
      by_cases huf : u = fi.id
      · subst huf
        simp only [↓reduceIte, MFOptLe, true_and]
        intro xs P E ⟨hxlen, hfb⟩
        refine ⟨hxlen, funBody_env_agree hxlen (fun z hz => ?_) (fun z hz => ?_) hfb⟩
        · exact MFEnv.eraseList_eq_of_not_mem F _ (hok.usedFresh z hz)
        · exact PValEnv.bindAll_eq_of_not_mem ρ ps as (hok.usedFresh z hz)
      · simp only [huf, ↓reduceIte]
        rw [MFEnv.eraseList_eq_of_not_mem F _ hm]
        exact MFOptLe.refl (F u))
  refine MWp_env_agree (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) hk
  · have hne : u ≠ fi.id := fun he => hnotK (he ▸ hu)
    simp [MFEnv.set, hne]
  · have hne : u ≠ fi.id := fun he => hnotK (he ▸ hu)
    simp [valEnvErase, hne]

private theorem hoistListOverJpBody_mwp {ar : PArity} {Δ : PEnv} {j : Nat} {ps : List LcParam}
    {rTy : LcTy} {kRest : LcMonoCode} :
    ∀ (items : List FunItem) (bRest : LcMonoCode),
      (∀ fi ∈ items, HoistItemOk (paramIds ps) (paramIds ps ++ kRest.freeVars) fi) →
      ∀ F J ρ Q X,
        MWp ar Δ F J ρ Q X (.jp j ps rTy (attachFunItems items bRest) kRest) →
        MWp ar Δ F J ρ Q X (attachFunItems items (.jp j ps rTy bRest kRest))
  | [], _, _, _, _, _, _, _, h => h
  | fi :: more, bRest, hok, F, J, ρ, Q, X, h => by
    dsimp only [attachFunItems, List.foldr] at h ⊢
    have h1 := hoistOneOverJpBody_mwp (hok fi (List.mem_cons_self ..)) F J ρ Q X h
    exact attach_congr_mwp
      (hoistListOverJpBody_mwp more bRest (fun item hm => hok item (List.mem_cons_of_mem fi hm)))
      F J ρ Q X h1

/-- Hoist one valid `FunItem` out of an outer `fun_ g` body above `fun_ g`. -/
private theorem hoistOneOverFunBody_mwp {ar : PArity} {Δ : PEnv} {g : Nat} {gps : List LcParam}
    {rTy : LcTy} {bRest k' : LcMonoCode} {fi : FunItem}
    (hgne : gps.isEmpty = false)
    (hok : HoistItemOk (paramIds gps) (g :: (paramIds gps ++ eraseNats k'.freeVars [g])) fi) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.fun_ g gps rTy (fi.attach bRest) k') →
      MWp ar Δ F J ρ Q X (fi.attach (.fun_ g gps rTy bRest k')) := by
  intro F J ρ Q X h
  have hfg : fi.id ≠ g := fun he => hok.idFresh (List.mem_cons.mpr (.inl he))
  have hnotPs : fi.id ∉ paramIds gps := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_left _ hm)))
  have hnotK : fi.id ∉ eraseNats k'.freeVars [g] := fun hm =>
    hok.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ hm)))
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hgne, hok.nonEmpty] at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  refine MWp_frame_conseq (PEnv.le_refl Δ) k' (fun _ _ => rfl)
    (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) (fun _ hr => hr) (fun _ hc => hc) h
  · by_cases hug : u = g
    · subst hug
      simp only [MFEnv.set, ↓reduceIte, MFOptLe, true_and]
      intro as P E ⟨hlen, hbody⟩
      refine ⟨hlen, ?_⟩
      have hρEq : valEnvErase (ρ.bindAll gps as) fi.id = (valEnvErase ρ fi.id).bindAll gps as := by
        funext z
        by_cases hm : z ∈ paramIds gps
        · have hne : z ≠ fi.id := fun he => hnotPs (he ▸ hm)
          rw [valEnvErase_ne _ hne]
          exact PValEnv.bindAll_mem_agree gps as ρ (valEnvErase ρ fi.id) hlen hm
        · rw [PValEnv.bindAll_eq_of_not_mem (valEnvErase ρ fi.id) gps as hm]
          by_cases hzf : z = fi.id
          · subst hzf; simp [valEnvErase]
          · rw [valEnvErase_ne _ hzf, PValEnv.bindAll_eq_of_not_mem ρ gps as hm,
                valEnvErase_ne _ hzf]
      rw [hρEq] at hbody
      refine MWp_conseq (PEnv.le_refl Δ) ?_ (PJEnv.le_refl _)
        (fun _ hr => hr) (fun _ hc => hc) hbody
      intro z
      by_cases hm : z ∈ paramIds gps
      · have hne : z ≠ fi.id := fun he => hnotPs (he ▸ hm)
        dsimp only [MFEnv.set]
        simp only [hne, ↓reduceIte]
        rw [MFEnv.eraseList_eq_none_of_mem F _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]
        trivial
      · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm]
        dsimp only [MFEnv.set]
        by_cases hzf : z = fi.id
        · subst hzf
          simp only [↓reduceIte, MFOptLe, true_and]
          intro xs P2 E2 ⟨hxlen, hfb⟩
          refine ⟨hxlen, funBody_env_agree hxlen (fun w hw => ?_) (fun w hw => ?_) hfb⟩
          · exact MFEnv.eraseList_eq_of_not_mem F _ (hok.usedFresh w hw)
          · exact PValEnv.bindAll_eq_of_not_mem ρ gps as (hok.usedFresh w hw)
        · simp only [hzf, ↓reduceIte]
          rw [MFEnv.eraseList_eq_of_not_mem F _ hm]
          exact MFOptLe.refl (F z)
    · have hne_f : u ≠ fi.id := fun he =>
        hnotK (he ▸ mem_eraseNats_of_not_mem hu (by simp [hug]))
      simp only [MFEnv.set, hug, hne_f, ↓reduceIte]
      exact MFOptLe.refl (F u)
  · by_cases hug : u = g
    · subst hug; simp [valEnvErase]
    · have hne_f : u ≠ fi.id := fun he =>
        hnotK (he ▸ mem_eraseNats_of_not_mem hu (by simp [hug]))
      simp [valEnvErase, hug, hne_f]

private theorem hoistListOverFunBody_mwp {ar : PArity} {Δ : PEnv} {g : Nat} {gps : List LcParam}
    {rTy : LcTy} {k' : LcMonoCode} (hgne : gps.isEmpty = false) :
    ∀ (items : List FunItem) (bRest : LcMonoCode),
      (∀ fi ∈ items,
        HoistItemOk (paramIds gps) (g :: (paramIds gps ++ eraseNats k'.freeVars [g])) fi) →
      ∀ F J ρ Q X,
        MWp ar Δ F J ρ Q X (.fun_ g gps rTy (attachFunItems items bRest) k') →
        MWp ar Δ F J ρ Q X (attachFunItems items (.fun_ g gps rTy bRest k'))
  | [], _, _, _, _, _, _, _, h => h
  | fi :: more, bRest, hok, F, J, ρ, Q, X, h => by
    dsimp only [attachFunItems, List.foldr] at h ⊢
    have h1 := hoistOneOverFunBody_mwp hgne (hok fi (List.mem_cons_self ..)) F J ρ Q X h
    exact attach_congr_mwp
      (hoistListOverFunBody_mwp hgne more bRest
        (fun item hm => hok item (List.mem_cons_of_mem fi hm)))
      F J ρ Q X h1

/-! ### Hoisting Out of `cases` Alternatives -/

private theorem alts_frame_not_free {ar : PArity} {Δ : PEnv} {fi : FunItem} :
    ∀ (alts : List LcMonoAlt) {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
      {Q : PPost} {X : PXPost} (xv : PVal) (tag : Nat) {kD₁ kD₂ : Prop},
      fi.id ∉ LcMonoAlt.freeVarsList alts →
      (kD₁ → kD₂) →
      let Sf : PSpec := fun as P E =>
        as.length = fi.params.length ∧
        MWp ar Δ (F.eraseList (paramIds fi.params)) PJEnv.empty (ρ.bindAll fi.params as) P E fi.body
      (MWpCtorAlts ar Δ F J ρ Q X xv tag alts kD₁ →
        MWpCtorAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
          Q X xv tag alts kD₂) ∧
      (MWpDfltAlts ar Δ F J ρ Q X alts →
        MWpDfltAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
          Q X alts) := by
  intro alts F J ρ Q X xv tag kD₁ kD₂ hnot hkD Sf
  refine ⟨?_, ?_⟩
  · refine MWpCtorAlts_frame_conseq (PEnv.le_refl Δ) xv tag alts hkD
      (fun _ _ => rfl) (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_)
      (fun _ hr => hr) (fun _ hc => hc)
    · have hne : u ≠ fi.id := fun he => hnot (he ▸ hu)
      simp only [MFEnv.set, hne, ↓reduceIte]; exact MFOptLe.refl (F u)
    · have hne : u ≠ fi.id := fun he => hnot (he ▸ hu)
      simp [valEnvErase, hne]
  · refine MWpDfltAlts_frame_conseq (PEnv.le_refl Δ) alts
      (fun _ _ => rfl) (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_)
      (fun _ hr => hr) (fun _ hc => hc)
    · have hne : u ≠ fi.id := fun he => hnot (he ▸ hu)
      simp only [MFEnv.set, hne, ↓reduceIte]; exact MFOptLe.refl (F u)
    · have hne : u ≠ fi.id := fun he => hnot (he ▸ hu)
      simp [valEnvErase, hne]

private theorem hoistOneAltAt_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {rTy : LcTy}
    {fi : FunItem} (pre post : List LcMonoAlt) (altOrig altNew : LcMonoAlt)
    (hne : fi.params.isEmpty = false)
    (hfx : fi.id ≠ x)
    (hpre : fi.id ∉ LcMonoAlt.freeVarsList pre)
    (hpost : fi.id ∉ LcMonoAlt.freeVarsList post)
    (halt : match altOrig, altNew with
      | .alt layout ps bOrig, .alt layout' ps' bNew =>
        layout' = layout ∧ ps' = ps ∧ bOrig = fi.attach bNew ∧
        fi.id ∉ paramIds ps ∧ ∀ u ∈ fi.freeVars, u ∉ paramIds ps
      | .dflt bOrig, .dflt bNew => bOrig = fi.attach bNew
      | _, _ => False) :
    ∀ F J ρ Q X,
      MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ altOrig :: post)) →
      MWp ar Δ F J ρ Q X (fi.attach (.cases x rTy (pre ++ altNew :: post))) := by
  intro F J ρ Q X h
  dsimp only [FunItem.attach, MWp] at h ⊢
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [valEnvErase_ne ρ hfx.symm]
  cases hrx : ρ x with
  | none => rw [hrx] at h; exact False.elim h
  | some xv =>
    rw [hrx] at h
    dsimp only at h ⊢
    cases htag : xv.tag? with
    | none => rw [htag] at h; exact False.elim h
    | some tag =>
      rw [htag] at h
      dsimp only at h ⊢
      let Sf : PSpec := fun as P E =>
        as.length = fi.params.length ∧
        MWp ar Δ (F.eraseList (paramIds fi.params)) PJEnv.empty (ρ.bindAll fi.params as) P E fi.body
      have hdflt : MWpDfltAlts ar Δ F J ρ Q X (pre ++ altOrig :: post) →
          MWpDfltAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
            Q X (pre ++ altNew :: post) := by
        clear h
        induction pre with
        | nil =>
          dsimp only [List.nil_append]
          cases altOrig <;> cases altNew <;> try exact False.elim halt
          · rcases halt with ⟨rfl, rfl, _, _, _⟩
            dsimp only [MWpDfltAlts]
            exact (alts_frame_not_free (kD₁ := False) (kD₂ := False) post xv tag hpost id).2
          · subst halt
            dsimp only [MWpDfltAlts, FunItem.attach, MWp]
            rw [hne]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact id
        | cons a rest ih =>
          dsimp only [LcMonoAlt.freeVarsList] at hpre
          have haNot : fi.id ∉ a.freeVars := fun hm => hpre (List.mem_append_left _ hm)
          have hrNot : fi.id ∉ LcMonoAlt.freeVarsList rest :=
            fun hm => hpre (List.mem_append_right _ hm)
          cases a with
          | alt _ _ _ =>
            dsimp only [List.cons_append, MWpDfltAlts]
            exact ih hrNot
          | dflt b =>
            dsimp only [List.cons_append, MWpDfltAlts, LcMonoAlt.freeVars] at haNot ⊢
            intro hb
            refine MWp_env_agree (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) hb
            · have hne' : u ≠ fi.id := fun he => haNot (he ▸ hu)
              simp [MFEnv.set, hne']
            · have hne' : u ≠ fi.id := fun he => haNot (he ▸ hu)
              simp [valEnvErase, hne']
      have hctor : ∀ (l : List LcMonoAlt) {kD₁ kD₂ : Prop},
          fi.id ∉ LcMonoAlt.freeVarsList l →
          (kD₁ → kD₂) →
          MWpCtorAlts ar Δ F J ρ Q X xv tag (l ++ altOrig :: post) kD₁ →
          MWpCtorAlts ar Δ (F.set fi.id (fi.params.length, Sf)) J (valEnvErase ρ fi.id)
            Q X xv tag (l ++ altNew :: post) kD₂ := by
        intro l
        induction l with
        | nil =>
          intro kD₁ kD₂ _ hkD hc
          dsimp only [List.nil_append] at hc ⊢
          cases altOrig with
          | alt l1 p1 bOrig =>
            cases altNew with
            | dflt _ => exact False.elim halt
            | alt l2 p2 bNew =>
              rcases halt with ⟨hl, hp, hbEq, hnotPs, husedPs⟩
              subst l2; subst p2; subst bOrig
              dsimp only [MWpCtorAlts] at hc ⊢
              by_cases hci : l1.ctor.cidx = tag
              · rw [ite_eq_left hci] at hc ⊢
                dsimp only [bindAltParams] at hc ⊢
                cases hfs : evalAltFields l1.ctor xv l1.fields with
                | none => rw [hfs] at hc; exact False.elim hc
                | some fvs =>
                  rw [hfs] at hc
                  dsimp only at hc ⊢
                  by_cases hlen : (fvs.length == p1.length) = true
                  · rw [ite_eq_left hlen] at hc ⊢
                    have hlenEq : fvs.length = p1.length := LawfulBEq.eq_of_beq hlen
                    dsimp only [FunItem.attach, MWp] at hc
                    rw [hne] at hc
                    simp only [Bool.false_eq_true, ↓reduceIte] at hc
                    have hρEq : valEnvErase (ρ.bindAll p1 fvs) fi.id =
                        (valEnvErase ρ fi.id).bindAll p1 fvs := by
                      funext z
                      by_cases hm : z ∈ paramIds p1
                      · have hne' : z ≠ fi.id := fun he => hnotPs (he ▸ hm)
                        rw [valEnvErase_ne _ hne']
                        exact PValEnv.bindAll_mem_agree p1 fvs ρ (valEnvErase ρ fi.id) hlenEq hm
                      · rw [PValEnv.bindAll_eq_of_not_mem (valEnvErase ρ fi.id) p1 fvs hm]
                        by_cases hzf : z = fi.id
                        · subst hzf; simp [valEnvErase]
                        · rw [valEnvErase_ne _ hzf, PValEnv.bindAll_eq_of_not_mem ρ p1 fvs hm,
                              valEnvErase_ne _ hzf]
                    rw [hρEq] at hc
                    refine MWp_conseq (PEnv.le_refl Δ) ?_ (PJEnv.le_refl J)
                      (fun _ hr => hr) (fun _ hc0 => hc0) hc
                    intro z
                    by_cases hm : z ∈ paramIds p1
                    · have hne' : z ≠ fi.id := fun he => hnotPs (he ▸ hm)
                      dsimp only [MFEnv.set]
                      simp only [hne', ↓reduceIte]
                      rw [MFEnv.eraseList_eq_none_of_mem F _ hm,
                          MFEnv.eraseList_eq_none_of_mem _ _ hm]
                      trivial
                    · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm]
                      dsimp only [MFEnv.set]
                      by_cases hzf : z = fi.id
                      · subst hzf
                        simp only [↓reduceIte, MFOptLe, true_and]
                        intro xs P E ⟨hxlen, hfb⟩
                        refine ⟨hxlen,
                          funBody_env_agree hxlen (fun w hw => ?_) (fun w hw => ?_) hfb⟩
                        · exact MFEnv.eraseList_eq_of_not_mem F _ (husedPs w hw)
                        · exact PValEnv.bindAll_eq_of_not_mem ρ p1 fvs (husedPs w hw)
                      · simp only [hzf, ↓reduceIte]
                        rw [MFEnv.eraseList_eq_of_not_mem F _ hm]
                        exact MFOptLe.refl (F z)
                  · rw [ite_eq_right hlen] at hc; exact False.elim hc
              · rw [ite_eq_right hci] at hc ⊢
                exact (alts_frame_not_free post xv tag hpost hkD).1 hc
          | dflt bOrig =>
            cases altNew with
            | alt _ _ _ => exact False.elim halt
            | dflt bNew =>
              subst halt
              dsimp only [MWpCtorAlts] at hc ⊢
              exact (alts_frame_not_free post xv tag hpost hkD).1 hc
        | cons a rest ih =>
          intro kD₁ kD₂ hlNot hkD hc
          dsimp only [LcMonoAlt.freeVarsList] at hlNot
          have haNot : fi.id ∉ a.freeVars := fun hm => hlNot (List.mem_append_left _ hm)
          have hrNot : fi.id ∉ LcMonoAlt.freeVarsList rest :=
            fun hm => hlNot (List.mem_append_right _ hm)
          cases a with
          | dflt _ =>
            dsimp only [List.cons_append, MWpCtorAlts] at hc ⊢
            exact ih hrNot hkD hc
          | alt layout ps b =>
            dsimp only [List.cons_append, MWpCtorAlts, LcMonoAlt.freeVars] at haNot hc ⊢
            by_cases hci : layout.ctor.cidx = tag
            · rw [ite_eq_left hci] at hc ⊢
              dsimp only [bindAltParams] at hc ⊢
              cases hfs : evalAltFields layout.ctor xv layout.fields with
              | none => rw [hfs] at hc; exact False.elim hc
              | some fvs =>
                rw [hfs] at hc
                dsimp only at hc ⊢
                by_cases hlen : (fvs.length == ps.length) = true
                · rw [ite_eq_left hlen] at hc ⊢
                  have hlenEq : fvs.length = ps.length := LawfulBEq.eq_of_beq hlen
                  refine MWp_env_agree (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) hc
                  · by_cases hm : u ∈ paramIds ps
                    · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm,
                          MFEnv.eraseList_eq_none_of_mem _ _ hm]
                    · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm,
                          MFEnv.eraseList_eq_of_not_mem _ _ hm]
                      have hne' : u ≠ fi.id := fun he =>
                        haNot (he ▸ mem_eraseNats_of_not_mem hu hm)
                      simp [MFEnv.set, hne']
                  · by_cases hm : u ∈ paramIds ps
                    · exact PValEnv.bindAll_mem_agree ps fvs ρ (valEnvErase ρ fi.id) hlenEq hm
                    · rw [PValEnv.bindAll_eq_of_not_mem _ ps fvs hm,
                          PValEnv.bindAll_eq_of_not_mem _ ps fvs hm]
                      have hne' : u ≠ fi.id := fun he =>
                        haNot (he ▸ mem_eraseNats_of_not_mem hu hm)
                      simp [valEnvErase, hne']
                · rw [ite_eq_right hlen] at hc; exact False.elim hc
            · rw [ite_eq_right hci] at hc ⊢
              exact ih hrNot hkD hc
      exact hctor pre hpre hdflt h

private theorem freeVarsList_reverse_mem {u : Nat} :
    ∀ (xs : List LcMonoAlt),
      u ∈ LcMonoAlt.freeVarsList xs.reverse ↔ u ∈ LcMonoAlt.freeVarsList xs
  | [] => Iff.rfl
  | a :: as => by
    have h_app : ∀ (l₁ l₂ : List LcMonoAlt),
        LcMonoAlt.freeVarsList (l₁ ++ l₂) =
          LcMonoAlt.freeVarsList l₁ ++ LcMonoAlt.freeVarsList l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil => rfl
      | cons hd tl ih =>
        dsimp only [List.cons_append, LcMonoAlt.freeVarsList]
        rw [ih, List.append_assoc]
    simp only [List.reverse_cons, h_app, LcMonoAlt.freeVarsList, List.append_nil,
      List.mem_append, freeVarsList_reverse_mem as, or_comm]

private theorem hoistListAltCtor_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {rTy : LcTy}
    {layout : LcCtorLayout} {ps : List LcParam} {pre post : List LcMonoAlt} :
    ∀ (items : List FunItem) (bRest : LcMonoCode),
      (∀ fi ∈ items,
        HoistItemOk (paramIds ps)
          (x :: (paramIds ps ++ (LcMonoAlt.freeVarsList pre ++ LcMonoAlt.freeVarsList post))) fi) →
      ∀ F J ρ Q X,
        MWp ar Δ F J ρ Q X
          (.cases x rTy (pre ++ LcMonoAlt.alt layout ps (attachFunItems items bRest) :: post)) →
        MWp ar Δ F J ρ Q X
          (attachFunItems items (.cases x rTy (pre ++ LcMonoAlt.alt layout ps bRest :: post)))
  | [], _, _, _, _, _, _, _, h => h
  | fi :: more, bRest, hok, F, J, ρ, Q, X, h => by
    dsimp only [attachFunItems, List.foldr] at h ⊢
    have hfi := hok fi (List.mem_cons_self ..)
    have hfx : fi.id ≠ x := fun he => hfi.idFresh (List.mem_cons.mpr (.inl he))
    have hnotPs : fi.id ∉ paramIds ps := fun hm =>
      hfi.idFresh (List.mem_cons.mpr (.inr (List.mem_append_left _ hm)))
    have hpre : fi.id ∉ LcMonoAlt.freeVarsList pre := fun hm =>
      hfi.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ (List.mem_append_left _ hm))))
    have hpost : fi.id ∉ LcMonoAlt.freeVarsList post := fun hm =>
      hfi.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ (List.mem_append_right _ hm))))
    have h1 := hoistOneAltAt_mwp pre post
      (.alt layout ps (fi.attach (attachFunItems more bRest)))
      (.alt layout ps (attachFunItems more bRest))
      hfi.nonEmpty hfx hpre hpost ⟨rfl, rfl, rfl, hnotPs, hfi.usedFresh⟩ F J ρ Q X h
    exact attach_congr_mwp
      (hoistListAltCtor_mwp more bRest (fun item hm => hok item (List.mem_cons_of_mem fi hm)))
      F J ρ Q X h1

private theorem hoistListAltDflt_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {rTy : LcTy}
    {pre post : List LcMonoAlt} :
    ∀ (items : List FunItem) (bRest : LcMonoCode),
      (∀ fi ∈ items,
        HoistItemOk []
          (x :: (LcMonoAlt.freeVarsList pre ++ LcMonoAlt.freeVarsList post)) fi) →
      ∀ F J ρ Q X,
        MWp ar Δ F J ρ Q X
          (.cases x rTy (pre ++ LcMonoAlt.dflt (attachFunItems items bRest) :: post)) →
        MWp ar Δ F J ρ Q X
          (attachFunItems items (.cases x rTy (pre ++ LcMonoAlt.dflt bRest :: post)))
  | [], _, _, _, _, _, _, _, h => h
  | fi :: more, bRest, hok, F, J, ρ, Q, X, h => by
    dsimp only [attachFunItems, List.foldr] at h ⊢
    have hfi := hok fi (List.mem_cons_self ..)
    have hfx : fi.id ≠ x := fun he => hfi.idFresh (List.mem_cons.mpr (.inl he))
    have hpre : fi.id ∉ LcMonoAlt.freeVarsList pre := fun hm =>
      hfi.idFresh (List.mem_cons.mpr (.inr (List.mem_append_left _ hm)))
    have hpost : fi.id ∉ LcMonoAlt.freeVarsList post := fun hm =>
      hfi.idFresh (List.mem_cons.mpr (.inr (List.mem_append_right _ hm)))
    have h1 := hoistOneAltAt_mwp pre post
      (.dflt (fi.attach (attachFunItems more bRest)))
      (.dflt (attachFunItems more bRest))
      hfi.nonEmpty hfx hpre hpost rfl F J ρ Q X h
    exact attach_congr_mwp
      (hoistListAltDflt_mwp more bRest (fun item hm => hok item (List.mem_cons_of_mem fi hm)))
      F J ρ Q X h1

private theorem attachFunItems_append (xs ys : List FunItem) (k : LcMonoCode) :
    attachFunItems (xs ++ ys) k = attachFunItems xs (attachFunItems ys k) := by
  induction xs with
  | nil => rfl
  | cons fi rest ih =>
    dsimp only [List.cons_append, attachFunItems, List.foldr] at ih ⊢
    rw [ih]

private theorem attachList_congr_mwp {ar : PArity} {Δ : PEnv} :
    ∀ (items : List FunItem) {k₁ k₂ : LcMonoCode},
      (∀ F J ρ Q X, MWp ar Δ F J ρ Q X k₁ → MWp ar Δ F J ρ Q X k₂) →
      ∀ F J ρ Q X,
        MWp ar Δ F J ρ Q X (attachFunItems items k₁) →
        MWp ar Δ F J ρ Q X (attachFunItems items k₂)
  | [], _, _, himp, F, J, ρ, Q, X, h => himp F J ρ Q X h
  | _ :: rest, _, _, himp, F, J, ρ, Q, X, h =>
    attach_congr_mwp (attachList_congr_mwp rest himp) F J ρ Q X h

private theorem cases_replace_alt_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {x : Nat} {rTy : LcTy} :
    ∀ (pre : List LcMonoAlt) {a₁ a₂ : LcMonoAlt} {post : List LcMonoAlt},
      (match a₁, a₂ with
       | .alt l1 p1 b1, .alt l2 p2 b2 =>
         l2 = l1 ∧ p2 = p1 ∧
         ∀ ρ', MWp ar Δ (F.eraseList (paramIds p1)) J ρ' Q X b1 →
           MWp ar Δ (F.eraseList (paramIds p1)) J ρ' Q X b2
       | .dflt b1, .dflt b2 =>
         MWp ar Δ F J ρ Q X b1 → MWp ar Δ F J ρ Q X b2
       | _, _ => False) →
      MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ a₁ :: post)) →
      MWp ar Δ F J ρ Q X (.cases x rTy (pre ++ a₂ :: post)) := by
  intro pre a₁ a₂ post ha h
  dsimp only [MWp] at h ⊢
  cases hrx : ρ x with
  | none => rw [hrx] at h; exact False.elim h
  | some xv =>
    rw [hrx] at h
    dsimp only at h ⊢
    cases htag : xv.tag? with
    | none => rw [htag] at h; exact False.elim h
    | some tag =>
      rw [htag] at h
      dsimp only at h ⊢
      have hdflt : MWpDfltAlts ar Δ F J ρ Q X (pre ++ a₁ :: post) →
          MWpDfltAlts ar Δ F J ρ Q X (pre ++ a₂ :: post) := by
        clear h
        induction pre with
        | nil =>
          cases a₁ <;> cases a₂ <;> try exact False.elim ha
          · exact id
          · exact ha
        | cons hd tl ih =>
          cases hd with
          | dflt _ => exact id
          | alt _ _ _ => exact ih
      have hctor : ∀ (l : List LcMonoAlt) {kD₁ kD₂ : Prop},
          (kD₁ → kD₂) →
          MWpCtorAlts ar Δ F J ρ Q X xv tag (l ++ a₁ :: post) kD₁ →
          MWpCtorAlts ar Δ F J ρ Q X xv tag (l ++ a₂ :: post) kD₂ := by
        intro l
        induction l with
        | nil =>
          intro kD₁ kD₂ hkD hc
          cases a₁ with
          | alt l1 p1 b1 =>
            cases a₂ with
            | dflt _ => exact False.elim ha
            | alt l2 p2 b2 =>
              rcases ha with ⟨hl, hp, hbody⟩
              subst l2; subst p2
              dsimp only [List.nil_append, MWpCtorAlts] at hc ⊢
              by_cases hci : l1.ctor.cidx = tag
              · rw [ite_eq_left hci] at hc ⊢
                cases hbp : bindAltParams ρ xv l1.ctor l1.fields p1 with
                | none => rw [hbp] at hc; exact False.elim hc
                | some ρ' => rw [hbp] at hc; exact hbody ρ' hc
              · rw [ite_eq_right hci] at hc ⊢
                exact MWpCtorAlts_frame_conseq (PEnv.le_refl Δ) xv tag post hkD
                  (fun _ _ => rfl) (fun f _ => MFOptLe.refl (F f)) (fun _ _ _ hj => hj)
                  (fun _ _ => rfl) (fun _ hr => hr) (fun _ hc0 => hc0) hc
          | dflt b1 =>
            cases a₂ with
            | alt _ _ _ => exact False.elim ha
            | dflt b2 =>
              dsimp only [List.nil_append, MWpCtorAlts] at hc ⊢
              exact MWpCtorAlts_frame_conseq (PEnv.le_refl Δ) xv tag post hkD
                (fun _ _ => rfl) (fun f _ => MFOptLe.refl (F f)) (fun _ _ _ hj => hj)
                (fun _ _ => rfl) (fun _ hr => hr) (fun _ hc0 => hc0) hc
        | cons hd tl ih =>
          intro kD₁ kD₂ hkD hc
          cases hd with
          | dflt _ =>
            dsimp only [List.cons_append, MWpCtorAlts] at hc ⊢
            exact ih hkD hc
          | alt l0 p0 b0 =>
            dsimp only [List.cons_append, MWpCtorAlts] at hc ⊢
            by_cases hci : l0.ctor.cidx = tag
            · rw [ite_eq_left hci] at hc ⊢; exact hc
            · rw [ite_eq_right hci] at hc ⊢; exact ih hkD hc
      exact hctor pre hdflt h

private theorem pullAltsStep_mwp {ar : PArity} {Δ : PEnv} {x : Nat} {rTy : LcTy} :
    ∀ (todo seenRev : List LcMonoAlt) (F : MFEnv) (J : PJEnv) (ρ : PValEnv)
      (Q : PPost) (X : PXPost),
      MWp ar Δ F J ρ Q X (.cases x rTy (seenRev.reverse ++ todo)) →
      MWp ar Δ F J ρ Q X
        (attachFunItems (pullAltsStep x seenRev todo).1
          (.cases x rTy (seenRev.reverse ++ (pullAltsStep x seenRev todo).2)))
  | [], _, _, _, _, _, _, h => h
  | .alt layout ps b :: rest, seenRev, F, J, ρ, Q, X, h => by
    dsimp only [pullAltsStep]
    have hex := extractAllHoistable_spec (funPrefixLen b) (paramIds ps)
      (x :: (paramIds ps ++ (LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest))) b
    rcases hEq : extractAllHoistable (funPrefixLen b) (paramIds ps)
      (x :: (paramIds ps ++ (LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest))) b
      with ⟨items1, bRest⟩
    rw [hEq] at hex
    dsimp only at hex ⊢
    rcases hRest : pullAltsStep x (LcMonoAlt.alt layout ps bRest :: seenRev) rest
      with ⟨restItems, restAlts⟩
    dsimp only
    rw [attachFunItems_append]
    have hstep1 : MWp ar Δ F J ρ Q X
        (.cases x rTy (seenRev.reverse ++
          LcMonoAlt.alt layout ps (attachFunItems items1 bRest) :: rest)) :=
      cases_replace_alt_mwp seenRev.reverse
        (a₁ := .alt layout ps b)
        (a₂ := .alt layout ps (attachFunItems items1 bRest))
        ⟨rfl, rfl, fun ρ' hb => hex.2 ar Δ _ J ρ' Q X hb⟩ h
    have hokRev : ∀ fi ∈ items1, HoistItemOk (paramIds ps)
        (x :: (paramIds ps ++
          (LcMonoAlt.freeVarsList seenRev.reverse ++ LcMonoAlt.freeVarsList rest))) fi := by
      intro fi hfi
      have h0 := hex.1 fi hfi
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
    have hstep2 := hoistListAltCtor_mwp items1 bRest hokRev F J ρ Q X hstep1
    refine attachList_congr_mwp items1 (fun F' J' ρ' Q' X' hc => ?_) F J ρ Q X hstep2
    have hrevEq : seenRev.reverse ++ LcMonoAlt.alt layout ps bRest :: rest =
        (LcMonoAlt.alt layout ps bRest :: seenRev).reverse ++ rest := by
      simp [List.reverse_cons]
    have hrevEq2 : (LcMonoAlt.alt layout ps bRest :: seenRev).reverse ++ restAlts =
        seenRev.reverse ++ LcMonoAlt.alt layout ps bRest :: restAlts := by
      simp [List.reverse_cons]
    rw [hrevEq] at hc
    have h3 := pullAltsStep_mwp rest (LcMonoAlt.alt layout ps bRest :: seenRev) F' J' ρ' Q' X' hc
    rw [hRest] at h3
    dsimp only at h3
    rw [hrevEq2] at h3
    exact h3
  | .dflt b :: rest, seenRev, F, J, ρ, Q, X, h => by
    dsimp only [pullAltsStep]
    have hex := extractAllHoistable_spec (funPrefixLen b) []
      (x :: (LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest)) b
    rcases hEq : extractAllHoistable (funPrefixLen b) []
      (x :: (LcMonoAlt.freeVarsList seenRev ++ LcMonoAlt.freeVarsList rest)) b
      with ⟨items1, bRest⟩
    rw [hEq] at hex
    dsimp only at hex ⊢
    rcases hRest : pullAltsStep x (LcMonoAlt.dflt bRest :: seenRev) rest
      with ⟨restItems, restAlts⟩
    dsimp only
    rw [attachFunItems_append]
    have hstep1 : MWp ar Δ F J ρ Q X
        (.cases x rTy (seenRev.reverse ++ LcMonoAlt.dflt (attachFunItems items1 bRest) :: rest)) :=
      cases_replace_alt_mwp seenRev.reverse
        (a₁ := .dflt b)
        (a₂ := .dflt (attachFunItems items1 bRest))
        (hex.2 ar Δ F J ρ Q X) h
    have hokRev : ∀ fi ∈ items1, HoistItemOk []
        (x :: (LcMonoAlt.freeVarsList seenRev.reverse ++ LcMonoAlt.freeVarsList rest)) fi := by
      intro fi hfi
      have h0 := hex.1 fi hfi
      refine ⟨h0.nonEmpty, fun hm => h0.idFresh ?_, h0.usedFresh⟩
      rcases List.mem_cons.mp hm with rfl | h2
      · exact List.mem_cons_self ..
      · refine List.mem_cons_of_mem x ?_
        rcases List.mem_append.mp h2 with hsr | hr
        · exact List.mem_append_left _ ((freeVarsList_reverse_mem seenRev).mp hsr)
        · exact List.mem_append_right _ hr
    have hstep2 := hoistListAltDflt_mwp items1 bRest hokRev F J ρ Q X hstep1
    refine attachList_congr_mwp items1 (fun F' J' ρ' Q' X' hc => ?_) F J ρ Q X hstep2
    have hrevEq : seenRev.reverse ++ LcMonoAlt.dflt bRest :: rest =
        (LcMonoAlt.dflt bRest :: seenRev).reverse ++ rest := by
      simp [List.reverse_cons]
    have hrevEq2 : (LcMonoAlt.dflt bRest :: seenRev).reverse ++ restAlts =
        seenRev.reverse ++ LcMonoAlt.dflt bRest :: restAlts := by
      simp [List.reverse_cons]
    rw [hrevEq] at hc
    have h3 := pullAltsStep_mwp rest (LcMonoAlt.dflt bRest :: seenRev) F' J' ρ' Q' X' hc
    rw [hRest] at h3
    dsimp only at h3
    rw [hrevEq2] at h3
    exact h3

/-! ## 5. Main `pullFunDecls_mwp` & Module Theorems (`<= std3`) -/

mutual
/-- Weakest-precondition preservation for `pullFunDecls` (`<= std3`). -/
theorem pullFunDecls_mwp {ar : PArity} {Δ : PEnv} :
    ∀ (c : LcMonoCode) {F : MFEnv} {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      MWp ar Δ F J ρ Q X c → MWp ar Δ F J ρ Q X (pullFunDecls c)
  | .let_ x ty v k, F, J, ρ, Q, X, h => by
    dsimp only [pullFunDecls, pullOverLet]
    have hk : MWp ar Δ F J ρ Q X (.let_ x ty v (pullFunDecls k)) := by
      dsimp only [MWp] at h ⊢
      exact MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
        (fun f _ => MFOptLe.refl (F f)) (fun _ _ => rfl)
        (fun r hr => pullFunDecls_mwp k hr) (fun _ hc => hc) h
    have hex := extractAllHoistable_spec (funPrefixLen (pullFunDecls k))
      [x] (x :: v.freeVars) (pullFunDecls k)
    rcases hEq : extractAllHoistable (funPrefixLen (pullFunDecls k))
      [x] (x :: v.freeVars) (pullFunDecls k) with ⟨items, rest⟩
    rw [hEq] at hex
    dsimp only at hex ⊢
    have hk2 : MWp ar Δ F J ρ Q X (.let_ x ty v (attachFunItems items rest)) := by
      dsimp only [MWp] at hk ⊢
      exact MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
        (fun f _ => MFOptLe.refl (F f)) (fun _ _ => rfl)
        (fun r hr => hex.2 ar Δ _ J _ Q X hr) (fun _ hc => hc) hk
    exact hoistListOverLet_mwp items rest hex.1 F J ρ Q X hk2
  | .fun_ f ps rTy body k, F, J, ρ, Q, X, h => by
    dsimp only [pullFunDecls, pullOverFunBody]
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp]
      dsimp only [MWp] at h
      rw [ite_eq_left hemp] at h
      exact False.elim h
    · rw [ite_eq_right hemp]
      have hne : ps.isEmpty = false := Bool.eq_false_iff.mpr hemp
      have h1 : MWp ar Δ F J ρ Q X (.fun_ f ps rTy (pullFunDecls body) (pullFunDecls k)) := by
        dsimp only [MWp] at h ⊢
        rw [ite_eq_right hemp] at h ⊢
        have hk' := pullFunDecls_mwp k h
        refine MWp_conseq (PEnv.le_refl Δ) ?_ (PJEnv.le_refl J)
          (fun _ hr => hr) (fun _ hc => hc) hk'
        intro u
        dsimp only [MFEnv.set]
        by_cases huf : u = f
        · subst huf
          simp only [↓reduceIte, MFOptLe, true_and]
          exact fun as P E ⟨hlen, hb⟩ => ⟨hlen, pullFunDecls_mwp body hb⟩
        · simp only [huf, ↓reduceIte]; exact MFOptLe.refl (F u)
      have hex := extractAllHoistable_spec (funPrefixLen (pullFunDecls body)) (paramIds ps)
        (f :: (paramIds ps ++ eraseNats (pullFunDecls k).freeVars [f])) (pullFunDecls body)
      rcases hEq : extractAllHoistable (funPrefixLen (pullFunDecls body)) (paramIds ps)
        (f :: (paramIds ps ++ eraseNats (pullFunDecls k).freeVars [f])) (pullFunDecls body)
        with ⟨bItems, bRest⟩
      rw [hEq] at hex
      dsimp only at hex ⊢
      have h2 : MWp ar Δ F J ρ Q X
          (.fun_ f ps rTy (attachFunItems bItems bRest) (pullFunDecls k)) := by
        dsimp only [MWp] at h1 ⊢
        rw [ite_eq_right hemp] at h1 ⊢
        refine MWp_conseq (PEnv.le_refl Δ) ?_ (PJEnv.le_refl J)
          (fun _ hr => hr) (fun _ hc => hc) h1
        intro u
        dsimp only [MFEnv.set]
        by_cases huf : u = f
        · subst huf
          simp only [↓reduceIte, MFOptLe, true_and]
          exact fun as P E ⟨hlen, hb⟩ => ⟨hlen, hex.2 ar Δ _ PJEnv.empty _ P E hb⟩
        · simp only [huf, ↓reduceIte]; exact MFOptLe.refl (F u)
      exact hoistListOverFunBody_mwp hne bItems bRest hex.1 F J ρ Q X h2
  | .jp j ps rTy body k, F, J, ρ, Q, X, h => by
    dsimp only [pullFunDecls, pullOverJp]
    have h1 : MWp ar Δ F J ρ Q X (.jp j ps rTy (pullFunDecls body) (pullFunDecls k)) := by
      dsimp only [MWp] at h ⊢
      intro Jj hcl
      exact pullFunDecls_mwp k (h Jj fun as hlen hb => hcl as hlen (pullFunDecls_mwp body hb))
    have hexK := extractAllHoistable_spec (funPrefixLen (pullFunDecls k)) []
      (eraseNats (pullFunDecls body).freeVars (paramIds ps)) (pullFunDecls k)
    rcases hEqK : extractAllHoistable (funPrefixLen (pullFunDecls k)) []
      (eraseNats (pullFunDecls body).freeVars (paramIds ps)) (pullFunDecls k)
      with ⟨kItems, kRest⟩
    rw [hEqK] at hexK
    dsimp only at hexK ⊢
    have h2 : MWp ar Δ F J ρ Q X
        (.jp j ps rTy (pullFunDecls body) (attachFunItems kItems kRest)) := by
      dsimp only [MWp] at h1 ⊢
      intro Jj hcl
      exact hexK.2 ar Δ F (J.set j Jj) ρ Q X (h1 Jj hcl)
    have h3 := hoistListOverJpCont_mwp kItems kRest hexK.1 F J ρ Q X h2
    have hexB := extractAllHoistable_spec (funPrefixLen (pullFunDecls body)) (paramIds ps)
      (paramIds ps ++ kRest.freeVars) (pullFunDecls body)
    rcases hEqB : extractAllHoistable (funPrefixLen (pullFunDecls body)) (paramIds ps)
      (paramIds ps ++ kRest.freeVars) (pullFunDecls body)
      with ⟨bItems, bRest⟩
    rw [hEqB] at hexB
    dsimp only at hexB ⊢
    refine attachList_congr_mwp kItems (fun F' J' ρ' Q' X' hj => ?_) F J ρ Q X h3
    have h4 : MWp ar Δ F' J' ρ' Q' X' (.jp j ps rTy (attachFunItems bItems bRest) kRest) := by
      dsimp only [MWp] at hj ⊢
      intro Jj hcl
      exact hj Jj fun as hlen hb => hcl as hlen (hexB.2 ar Δ _ _ _ Q' X' hb)
    exact hoistListOverJpBody_mwp bItems bRest hexB.1 F' J' ρ' Q' X' h4
  | .jmp _ _, _, _, _, _, _, h => h
  | .cases x rTy alts, F, J, ρ, Q, X, h => by
    dsimp only [pullFunDecls, pullOverCases]
    have h1 : MWp ar Δ F J ρ Q X (.cases x rTy (pullFunDeclsAlts alts)) := by
      dsimp only [MWp] at h ⊢
      cases hrx : ρ x with
      | none => rw [hrx] at h; exact False.elim h
      | some xv =>
        rw [hrx] at h
        dsimp only at h ⊢
        cases htag : xv.tag? with
        | none => rw [htag] at h; exact False.elim h
        | some tag =>
          rw [htag] at h
          dsimp only at h ⊢
          exact pullFunDeclsCtorAlts_mwp xv tag alts (pullFunDeclsDfltAlts_mwp alts) h
    have hp := pullAltsStep_mwp (pullFunDeclsAlts alts) [] F J ρ Q X h1
    rcases hEq : pullAltsStep x [] (pullFunDeclsAlts alts) with ⟨items, altsRest⟩
    rw [hEq] at hp
    exact hp
  | .ret _, _, _, _, _, _, h => h
  | .unreach _, _, _, _, _, _, h => h

/-- `MWpCtorAlts` preservation under `pullFunDeclsAlts`. -/
theorem pullFunDeclsCtorAlts_mwp {ar : PArity} {Δ : PEnv} (xv : PVal) (tag : Nat) :
    ∀ (alts : List LcMonoAlt) {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
      {Q : PPost} {X : PXPost} {kD₁ kD₂ : Prop},
      (kD₁ → kD₂) →
      MWpCtorAlts ar Δ F J ρ Q X xv tag alts kD₁ →
      MWpCtorAlts ar Δ F J ρ Q X xv tag (pullFunDeclsAlts alts) kD₂
  | [], _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, F, J, ρ, Q, X, _, _, hkD, h => by
    dsimp only [pullFunDeclsAlts, MWpCtorAlts] at h ⊢
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢
      cases hbp : bindAltParams ρ xv layout.ctor layout.fields ps with
      | none => rw [hbp] at h; exact False.elim h
      | some ρ' => rw [hbp] at h; exact pullFunDecls_mwp b h
    · rw [ite_eq_right hci] at h ⊢
      exact pullFunDeclsCtorAlts_mwp xv tag rest hkD h
  | .dflt _ :: rest, _, _, _, _, _, _, _, hkD, h => by
    dsimp only [pullFunDeclsAlts, MWpCtorAlts] at h ⊢
    exact pullFunDeclsCtorAlts_mwp xv tag rest hkD h

/-- `MWpDfltAlts` preservation under `pullFunDeclsAlts`. -/
theorem pullFunDeclsDfltAlts_mwp {ar : PArity} {Δ : PEnv} :
    ∀ (alts : List LcMonoAlt) {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
      {Q : PPost} {X : PXPost},
      MWpDfltAlts ar Δ F J ρ Q X alts →
      MWpDfltAlts ar Δ F J ρ Q X (pullFunDeclsAlts alts)
  | [], _, _, _, _, _, h => False.elim h
  | .dflt b :: _, _, _, _, _, _, h => pullFunDecls_mwp b h
  | .alt _ _ _ :: rest, _, _, _, _, _, h => pullFunDeclsDfltAlts_mwp rest h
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
