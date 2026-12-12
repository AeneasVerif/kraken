module

public import LeanQbe.T.MemLoadLemmas1
import LeanQbe.T.PassEnvKit

/-!
# `MemLoad` Correctness Part 4: Relational Well-Formedness (`memLoad_wf`)
-/

set_option autoImplicit false

namespace LeanQbe.T

open MemLoadImpl

/-! ## Relational well-formedness for `memLoadSweep` (`MValRel`, `RelCache`, `memLoad_wf`) -/

section
variable {V₁ V₂ : Ty → Type}

/-- Pointwise relation on `LowView`. -/
public inductive LowViewRel (G' : Ctx V₁ V₂) : {t : Ty} → LowView V₁ t → LowView V₂ t → Prop
  | bits {lw mw : Nat} {out₁ : Arg V₁ (.bits lw)} {out₂ : Arg V₂ (.bits lw)}
      {key : FKey (.bits lw)} :
      ArgRel G' (.bits lw) out₁ out₂ → LowViewRel G' (.bits lw mw out₁ key) (.bits lw mw out₂ key)
/-- Pointwise relation on optional `LowView`. -/
public def OptLowViewRel (G' : Ctx V₁ V₂) {t : Ty} :
    Option (LowView V₁ t) → Option (LowView V₂ t) → Prop
  | none, none => True | some lv₁, some lv₂ => LowViewRel G' lv₁ lv₂ | _, _ => False
theorem OptLowViewRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂) {t : Ty} :
    {l₁ : Option (LowView V₁ t)} → {l₂ : Option (LowView V₂ t)} →
    OptLowViewRel G₁ l₁ l₂ → OptLowViewRel G₂ l₁ l₂
  | none, none, _ => trivial
  | some (.bits _ _ _ _), some (.bits _ _ _ _), .bits harg => .bits (harg.weaken hsub)
  | none, some _, h | some _, none, h => h
/-- Two `MVal`s are related when outputs are `ArgRel`, keys match, and `low` views relate. -/
public def MValRel (G' : Ctx V₁ V₂) {t : Ty} (m₁ : MVal V₁ t) (m₂ : MVal V₂ t) : Prop :=
  ArgRel G' t m₁.out m₂.out ∧ m₁.key = m₂.key ∧ OptLowViewRel G' m₁.low m₂.low
/-- Context relation for `memLoad_wf`. -/
public def MRelG (G' : Ctx V₁ V₂) (G : Ctx (MVal V₁) (MVal V₂)) : Prop :=
  ∀ p ∈ G, MValRel G' p.2.1 p.2.2
theorem MRelG.cons {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} {t : Ty}
    {m₁ : MVal V₁ t} {m₂ : MVal V₂ t} (hm : MValRel G' m₁ m₂) (hG : MRelG G' G) :
    MRelG G' (⟨t, m₁, m₂⟩ :: G) :=
  fun _ hp => by cases hp with | head => exact hm | tail _ h => exact hG _ h
theorem MRelG.weaken {G₁ G₂ : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)}
    (hsub : ∀ p ∈ G₁, p ∈ G₂) (hG : MRelG G₁ G) : MRelG G₂ G := fun p hp =>
  let ⟨h1, h2, h3⟩ := hG p hp; ⟨h1.weaken hsub, h2, h3.weaken hsub⟩
theorem MRelG.freshOne {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} {t : Ty}
    (v₁ : V₁ t) (v₂ : V₂ t) (next : Nat) (hG : MRelG G' G) :
    MRelG (⟨t, v₁, v₂⟩ :: G') (⟨t, MVal.fresh v₁ next, MVal.fresh v₂ next⟩ :: G) :=
  MRelG.cons ⟨.var List.mem_cons_self, rfl, trivial⟩ (hG.weaken fun _ => List.mem_cons_of_mem _)
theorem MRelG.freshTup {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} :
    ∀ (ts : List Ty) (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (next : Nat), MRelG G' G →
      MRelG (Tup.zip xs₁ xs₂ ++ G') (Tup.zip (freshMVals ts xs₁ next) (freshMVals ts xs₂ next) ++ G)
  | [], (), (), _, hG => hG
  | _ :: ts, (_, xs₁), (_, xs₂), next, hG =>
    MRelG.cons ⟨.var List.mem_cons_self, rfl, trivial⟩
      ((MRelG.freshTup ts xs₁ xs₂ (next + 1) hG).weaken fun _ => List.mem_cons_of_mem _)
theorem ArgRel.mout {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {t : Ty} {a₁ : Arg (MVal V₁) t} {a₂ : Arg (MVal V₂) t} :
    ArgRel G t a₁ a₂ → ArgRel G' t a₁.mout a₂.mout
  | .var h => (hG _ h).1 | .imm c => .imm c
theorem ArgRel.mkey_eq {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {t : Ty} {a₁ : Arg (MVal V₁) t} {a₂ : Arg (MVal V₂) t} : ArgRel G t a₁ a₂ → a₁.mkey = a₂.mkey
  | .var h => (hG _ h).2.1 | .imm _ => rfl
theorem ArgRel.mlow_rel {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {t : Ty} {a₁ : Arg (MVal V₁) t} {a₂ : Arg (MVal V₂) t} :
    ArgRel G t a₁ a₂ → OptLowViewRel G' a₁.mlow a₂.mlow
  | .var h => (hG _ h).2.2 | .imm _ => trivial
theorem TRel.mout {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {ts : List Ty} {as₁ : Tup (Arg (MVal V₁)) ts} {as₂ : Tup (Arg (MVal V₂)) ts}
    (h : TRel (ArgRel G) as₁ as₂) : TRel (ArgRel G') (tupMOut as₁) (tupMOut as₂) :=
  TRel.tupMapArg_rel (fun _ => Arg.mout) (fun _ => Arg.mout) (fun ha => ha.mout hG) h
theorem TRel.mkey_eq {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G) :
    {ts : List Ty} → {as₁ : Tup (Arg (MVal V₁)) ts} → {as₂ : Tup (Arg (MVal V₂)) ts} →
    TRel (ArgRel G) as₁ as₂ → tupMKey as₁ = tupMKey as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => Prod.ext (h.mkey_eq hG) (TRel.mkey_eq hG hs)
private theorem extLowView_rel {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    (m n : Nat) {x₁ : Arg (MVal V₁) (.bits m)} {x₂ : Arg (MVal V₂) (.bits m)}
    (hx : ArgRel G (.bits m) x₁ x₂) : OptLowViewRel G' (extLowView m n x₁) (extLowView m n x₂) := by
  dsimp only [extLowView]
  by_cases hn : (m ≤ n && 0 < n && n == 8 * (Ty.bits n).bytes) = true
  · simp only [hn, ↓reduceIte]; have hl := ArgRel.mlow_rel hG hx
    cases hx₁ : x₁.mlow <;> cases hx₂ : x₂.mlow <;> simp only [hx₁, hx₂] at hl
    · by_cases hm : (0 < m && m == 8 * (Ty.bits m).bytes) = true
      · simp only [hm, ↓reduceIte]; rw [hx.mkey_eq hG]; exact .bits (hx.mout hG)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact trivial
    · exact False.elim hl
    · exact False.elim hl
    · cases hl with | bits harg => exact .bits harg
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact trivial
private theorem lowOfOp_rel {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {sig : List Ty} {t : Ty} (code : OpCode sig [t])
    {args₁ : Tup (Arg (MVal V₁)) sig} {args₂ : Tup (Arg (MVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) :
    OptLowViewRel G' (lowOfOp code args₁) (lowOfOp code args₂) := by
  cases code with
  | copy _ => cases hargs with | cons hx _ => exact ArgRel.mlow_rel hG hx
  | zext m n | sext m n => cases hargs with | cons hx _ => exact extLowView_rel hG m n hx
  | _ => exact trivial
theorem MRelG.letMVals {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G) :
    ∀ {sig ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (next : Nat)
      (code : OpCode sig ts) {args₁ : Tup (Arg (MVal V₁)) sig} {args₂ : Tup (Arg (MVal V₂)) sig},
      TRel (ArgRel G) args₁ args₂ →
      MRelG (Tup.zip xs₁ xs₂ ++ G')
        (Tup.zip (letMVals ts xs₁ next code args₁) (letMVals ts xs₂ next code args₂) ++ G)
  | _, [], (), (), _, _, _, _, _ => hG
  | _, [t], (x₁, ()), (x₂, ()), _next, code, _, _, hargs =>
    let hsub := fun _ => List.mem_cons_of_mem (⟨t, x₁, x₂⟩ : Σ t, V₁ t × V₂ t)
    MRelG.cons ⟨.var List.mem_cons_self, rfl, (lowOfOp_rel hG code hargs).weaken hsub⟩
      (hG.weaken hsub)
  | _, _ :: _ :: _, xs₁, xs₂, next, _, _, _, _ => MRelG.freshTup _ xs₁ xs₂ next hG

/-- Pointwise relation on `CacheEntry` pairs sharing `(ak, ty, valKey)`. -/
public inductive RelCacheEntry (G' : Ctx V₁ V₂) : CacheEntry V₁ → CacheEntry V₂ → Prop
  | mk {ak : MemAddrKey} {t : Ty} {v₁ : Arg V₁ t} {v₂ : Arg V₂ t} {k : FKey t}
      {l₁ : Option (LowView V₁ t)} {l₂ : Option (LowView V₂ t)} :
      ArgRel G' t v₁ v₂ → OptLowViewRel G' l₁ l₂ →
      RelCacheEntry G' ⟨ak, t, v₁, k, l₁⟩ ⟨ak, t, v₂, k, l₂⟩

/-- Pointwise relation on dominating memory caches. -/
public inductive RelCache (G' : Ctx V₁ V₂) : List (CacheEntry V₁) → List (CacheEntry V₂) → Prop
  | nil : RelCache G' [] []
  | cons {e₁ e₂ c₁ c₂} :
      RelCacheEntry G' e₁ e₂ → RelCache G' c₁ c₂ → RelCache G' (e₁ :: c₁) (e₂ :: c₂)
theorem RelCache.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂) :
    {c₁ : List (CacheEntry V₁)} → {c₂ : List (CacheEntry V₂)} →
    RelCache G₁ c₁ c₂ → RelCache G₂ c₁ c₂
  | _, _, .nil => .nil
  | _, _, .cons (.mk ha hl) hr =>
    .cons (.mk (ha.weaken hsub) (hl.weaken hsub)) (RelCache.weaken hsub hr)
theorem RelCache.append {G' : Ctx V₁ V₂} :
    {a₁ b₁ : List (CacheEntry V₁)} → {a₂ b₂ : List (CacheEntry V₂)} →
    RelCache G' a₁ a₂ → RelCache G' b₁ b₂ → RelCache G' (a₁ ++ b₁) (a₂ ++ b₂)
  | _, _, _, _, .nil, hb => hb | _, _, _, _, .cons he ha, hb => .cons he (RelCache.append ha hb)
theorem RelCache.filterWrite {G' : Ctx V₁ V₂} (ak : MemAddrKey) (bytes : Nat) :
    {c₁ : List (CacheEntry V₁)} → {c₂ : List (CacheEntry V₂)} → RelCache G' c₁ c₂ →
    RelCache G' (filterCacheWrite ak bytes c₁) (filterCacheWrite ak bytes c₂)
  | _, _, .nil => .nil
  | _, _, .cons (@RelCacheEntry.mk _ _ _ ak' t' v₁ v₂ k l₁ l₂ harg hlow) hr => by
    simp only [filterCacheWrite, List.filter, entryDisjointWrite]
    cases ak'.sameBase ak && spanDisjoint ak.off bytes ak'.off t'.bytes
    · exact RelCache.filterWrite ak bytes hr
    · exact .cons (.mk harg hlow) (RelCache.filterWrite ak bytes hr)
theorem RelCache.filterSummary {G' : Ctx V₁ V₂} (s : MemSummary) :
    {c₁ : List (CacheEntry V₁)} → {c₂ : List (CacheEntry V₂)} → RelCache G' c₁ c₂ →
    RelCache G' (filterCacheSummary s c₁) (filterCacheSummary s c₂)
  | _, _, .nil => .nil
  | _, _, .cons (@RelCacheEntry.mk _ _ _ ak' t' v₁ v₂ k l₁ l₂ harg hlow) hr => by
    simp only [filterCacheSummary, List.filter, summaryDisjointEntry, entryDisjointWrite]
    cases s with
    | unknown => exact RelCache.filterSummary .unknown hr
    | exact ws =>
      dsimp only
      cases ws.all fun w => ak'.sameBase w.ak && spanDisjoint w.ak.off w.bytes ak'.off t'.bytes
      · exact RelCache.filterSummary (.exact ws) hr
      · exact .cons (.mk harg hlow) (RelCache.filterSummary (.exact ws) hr)
theorem RelCache.seedImmCache {G' : Ctx V₁ V₂} (extra : List SymImmEntry)
    {c₁ : List (CacheEntry V₁)} {c₂ : List (CacheEntry V₂)} (hc : RelCache G' c₁ c₂) :
    RelCache G' (LeanQbe.T.seedImmCache extra c₁) (LeanQbe.T.seedImmCache extra c₂) := by
  rw [LeanQbe.T.seedImmCache, LeanQbe.T.seedImmCache]; refine RelCache.append ?_ hc
  induction extra with | nil => exact .nil | cons _ _ ih => exact .cons (.mk (.imm _) trivial) ih
theorem RelCache.applySeed {G' : Ctx V₁ V₂} {c₁ : List (CacheEntry V₁)} {c₂ : List (CacheEntry V₂)}
    (hc : RelCache G' c₁ c₂) (mst : MemSumTree) :
    RelCache G' (applySeed c₁ mst).1 (applySeed c₂ mst).1 ∧
      (applySeed c₁ mst).2 = (applySeed c₂ mst).2 := by
  cases mst with
  | blockSeed pre extra body => exact ⟨(hc.filterSummary pre).seedImmCache extra, rfl⟩
  | _ => exact ⟨hc, rfl⟩
inductive MLookupRel (G' : Ctx V₁ V₂) (t : Ty) : Option (MVal V₁ t) → Option (MVal V₂ t) → Prop
  | none : MLookupRel G' t none none
  | some {m₁ : MVal V₁ t} {m₂ : MVal V₂ t} : MValRel G' m₁ m₂ → MLookupRel G' t (some m₁) (some m₂)
private theorem relMatchImmSubword {G' : Ctx V₁ V₂} (ak : MemAddrKey) (t : Ty)
    {e₁ : CacheEntry V₁} {e₂ : CacheEntry V₂} (he : RelCacheEntry G' e₁ e₂) :
    MLookupRel G' t (matchImmSubword ak t e₁) (matchImmSubword ak t e₂) := by
  cases he with | @mk _ t' v₁ v₂ _ _ _ harg _ => cases t' with
  | bool | float _ | pair _ _ => cases v₁ <;> cases v₂ <;> cases t <;> exact .none
  | bits _ => cases t with
    | bool | float _ | pair _ _ => cases v₁ <;> cases v₂ <;> exact .none
    | bits _ => cases harg with | var _ => exact .none | imm _ =>
      dsimp only [matchImmSubword]
      split <;> first | exact .some ⟨.imm _, rfl, trivial⟩ | exact .none
private theorem relMatchLowView {G' : Ctx V₁ V₂} (t : Ty)
    {u : Ty} {l₁ : Option (LowView V₁ u)} {l₂ : Option (LowView V₂ u)}
    (hl : OptLowViewRel G' l₁ l₂) : MLookupRel G' t (matchLowView l₁ t) (matchLowView l₂ t) := by
  cases l₁ <;> cases l₂ <;> first | exact .none | exact False.elim hl | cases hl with
  | bits harg => cases t with | bool | float _ | pair _ _ => exact .none | bits _ =>
    dsimp only [matchLowView]
    split
    · next hlw => subst hlw; exact .some ⟨harg, rfl, trivial⟩
    · exact .none
theorem RelCache.lookup {G' : Ctx V₁ V₂} (ak : MemAddrKey) (t : Ty) :
    {c₁ : List (CacheEntry V₁)} → {c₂ : List (CacheEntry V₂)} → RelCache G' c₁ c₂ →
    MLookupRel G' t (lookupCache ak t c₁) (lookupCache ak t c₂)
  | _, _, .nil => .none
  | _, _, .cons (@RelCacheEntry.mk _ _ _ ak' t' v₁ v₂ k l₁ l₂ harg hlow) hr => by
    dsimp only [lookupCache, matchCacheEntry]
    have stepImm : MLookupRel G' t (matchImmSubword ak t ⟨ak', t', v₁, k, l₁⟩)
        (matchImmSubword ak t ⟨ak', t', v₂, k, l₂⟩) := relMatchImmSubword ak t (.mk harg hlow)
    by_cases hbo : ak'.beq ak = true
    · simp only [hbo, ↓reduceIte]; cases hty : tyDecEq t' t with
      | isTrue heq => subst heq; exact .some ⟨harg, rfl, hlow⟩
      | isFalse _ =>
        have hml := relMatchLowView t hlow
        generalize matchLowView l₁ t = r₁ at hml; generalize matchLowView l₂ t = r₂ at hml
        cases hml with
        | some hm => exact .some hm
        | none =>
          generalize matchImmSubword ak t ⟨ak', t', v₁, k, l₁⟩ = s₁ at stepImm
          generalize matchImmSubword ak t ⟨ak', t', v₂, k, l₂⟩ = s₂ at stepImm
          cases stepImm with | none => exact RelCache.lookup ak t hr | some hm => exact .some hm
    · simp only [hbo, Bool.false_eq_true, ↓reduceIte]
      generalize matchImmSubword ak t ⟨ak', t', v₁, k, l₁⟩ = s₁ at stepImm
      generalize matchImmSubword ak t ⟨ak', t', v₂, k, l₂⟩ = s₂ at stepImm
      cases stepImm with | none => exact RelCache.lookup ak t hr | some hm => exact .some hm

end

private def mstGet {sig : List (List Ty)} (bsMST : MemSumBlocks) {ts : List Ty}
    (i : Member ts sig) : MemSumTree :=
  match bsMST with
  | .nil => .leaf | .cons kh kt => match i with | .here => kh | .there i' => mstGet kt i'
private theorem memLoadSweepB_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V)) :
    {sig : List (List Ty)} → (bsMST : MemSumBlocks) → (bs : Blocks (MVal V) L rs sig) →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup V ts),
      (memLoadSweepB next baseOff cache bsMST bs).get i xs = memLoadSweep (next + ts.length)
        baseOff cache (mstGet bsMST i) (bs.get i (freshMVals ts xs next))
  | _ :: _, .nil, .cons _ _, _, .here, _ | _ :: _, .cons _ _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .nil, .cons _ bst, _, .there i', xs =>
    memLoadSweepB_get next baseOff cache .nil bst i' xs
  | _ :: _, .cons _ ktt, .cons _ bst, _, .there i', xs =>
    memLoadSweepB_get next baseOff cache ktt bst i' xs

/-- Well-formedness preservation for `memLoadSweep`, proved via `Wf.induct`. -/
public theorem memLoad_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (MVal V₁) (MVal V₂)} {D : Ctx L₁ L₂} {e₁ : Expr (MVal V₁) L₁ rs}
    {e₂ : Expr (MVal V₂) L₂ rs} (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂} (next : Nat) (baseOff : BaseOffMap) (c₁ : List (CacheEntry V₁))
      (c₂ : List (CacheEntry V₂)) (mst : MemSumTree), MRelG G' G → RelCache G' c₁ c₂ →
      Wf G' D (memLoadSweep next baseOff c₁ mst e₁) (memLoadSweep next baseOff c₂ mst e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro G' next baseOff c₁ c₂ mst hG hc; cases hop with | @mk _ _ code _ _ hargs =>
      dsimp only [memLoadSweep]; rw [TRel.mkey_eq hG hargs]
      refine .let_ (.mk code (TRel.mout hG hargs)) fun xs₁ xs₂ => ?_
      obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
      exact ih _ _ (next + ts.length) _ _ _ _ (hG.letMVals xs₁ xs₂ next code hargs)
        (hc'.weaken fun _ => List.mem_append_right _)
  | roAddr sym _ ih =>
    intro G' next baseOff c₁ c₂ mst hG hc; dsimp only [memLoadSweep]
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
    exact .roAddr sym fun v₁ v₂ => ih (MVal.fresh v₁ next) (MVal.fresh v₂ next) (next + 1)
      baseOff _ _ _ (hG.freshOne v₁ v₂ next) (hc'.weaken fun _ => List.mem_cons_of_mem _)
  | fnAddr sym _ ih =>
    intro G' next baseOff c₁ c₂ mst hG hc; dsimp only [memLoadSweep]
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
    exact .fnAddr sym fun v₁ v₂ => ih (MVal.fresh v₁ next) (MVal.fresh v₂ next) (next + 1)
      baseOff _ _ _ (hG.freshOne v₁ v₂ next) (hc'.weaken fun _ => List.mem_cons_of_mem _)
  | @load G D t a₁ a₂ k₁ k₂ ha _ ih =>
    intro G' next baseOff c₁ c₂ mst hG hc
    rw [memLoadSweep_load', memLoadSweep_load', ha.mkey_eq hG]; dsimp only
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
    have hlook := hc'.lookup (resolveKey baseOff a₂.mkey) t
    generalize lookupCache _ t (applySeed c₁ mst).1 = r₁ at hlook
    generalize lookupCache _ t (applySeed c₂ mst).1 = r₂ at hlook
    cases hlook with
    | none =>
      refine .load t (ha.mout hG) fun v₁ v₂ => ih (MVal.fresh v₁ next) (MVal.fresh v₂ next)
        (next + 1) baseOff _ _ _ (hG.freshOne v₁ v₂ next)
        (.cons (.mk (.var List.mem_cons_self) trivial) (hc'.weaken fun _ => List.mem_cons_of_mem _))
    | some hm => exact ih _ _ (next + 1) baseOff _ _ _ (hG.cons hm) hc'
  | store hv ha _ ih =>
    intro G' next baseOff c₁ c₂ mst hG hc; dsimp only [memLoadSweep]
    rw [ha.mkey_eq hG, hv.mkey_eq hG]; refine .store (hv.mout hG) (ha.mout hG) ?_
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']; split
    · exact ih next baseOff _ _ _ hG
        (.cons (.mk (hv.mout hG) (hv.mlow_rel hG)) (hc'.filterWrite _ _))
    · exact ih next baseOff _ _ _ hG (hc'.filterWrite _ _)
  | call f hargs _ ih =>
    intro G' next baseOff _ _ _ hG _; exact .call f (TRel.mout hG hargs) fun xs₁ xs₂ => ih
      (freshMVals _ xs₁ next) (freshMVals _ xs₂ next) (next + _) baseOff [] [] _
      (hG.freshTup _ xs₁ xs₂ next) .nil
  | callTable tbl hidx hargs _ ih =>
    intro G' next baseOff _ _ _ hG _
    exact .callTable tbl (hidx.mout hG) (TRel.mout hG hargs) fun xs₁ xs₂ => ih
      (freshMVals _ xs₁ next) (freshMVals _ xs₂ next) (next + _) baseOff [] [] _
      (hG.freshTup _ xs₁ xs₂ next) .nil
  | callInd hfn hargs _ ih =>
    intro G' next baseOff _ _ _ hG _
    exact .callInd (hfn.mout hG) (TRel.mout hG hargs) fun xs₁ xs₂ => ih
      (freshMVals _ xs₁ next) (freshMVals _ xs₂ next) (next + _) baseOff [] [] _
      (hG.freshTup _ xs₁ xs₂ next) .nil
  | stackalloc size align _ _ ihb ihk =>
    intro G' next baseOff _ _ _ hG _
    exact .stackalloc size align
      (fun p₁ p₂ d₁ d₂ => ihb (MVal.fresh p₁ next) (MVal.fresh p₂ next) d₁ d₂
        (next + 1) baseOff [] [] _ (hG.freshOne p₁ p₂ next) .nil)
      (fun xs₁ xs₂ => ihk (freshMVals _ xs₁ next) (freshMVals _ xs₂ next)
        (next + _) baseOff [] [] _ (hG.freshTup _ xs₁ xs₂ next) .nil)
  | jnz hcj _ _ iht ihe =>
    intro G' next baseOff c₁ c₂ mst hG hc; dsimp only [memLoadSweep]
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
    exact .jnz (hcj.mout hG) (iht next baseOff _ _ _ hG hc') (ihe next baseOff _ _ _ hG hc')
  | jump hj hargs => exact fun _ _ _ _ _ hG _ => .jump hj (TRel.mout hG hargs)
  | ret hvs => exact fun _ _ _ _ _ hG _ => .ret (TRel.mout hG hvs)
  | exit f hargs => exact fun _ _ _ _ _ hG _ => .exit f (TRel.mout hG hargs)
  | hlt => exact fun _ _ _ _ _ _ _ => .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro G' next baseOff c₁ c₂ mst hG hc; dsimp only [memLoadSweep]
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) (fun Js₁ Js₂ => ?_)
    · rw [memLoadSweepB_get, memLoadSweepB_get]
      exact ihb Js₁ Js₂ i (freshMVals _ xs₁ next) (freshMVals _ xs₂ next) (next + _) baseOff
        _ _ _ (hG.freshTup _ xs₁ xs₂ next) (hc'.weaken fun _ => List.mem_append_right _)
    · exact ihk Js₁ Js₂ next baseOff _ _ _ hG hc'

public theorem Func.memLoad_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.memLoad f).Wf := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have h0 : MRelG (Tup.zip xs₁ xs₂ ++ [])
      (Tup.zip (freshMVals as xs₁ 0) (freshMVals as xs₂ 0) ++ []) :=
    MRelG.freshTup as xs₁ xs₂ 0 (fun _ hp => nomatch hp)
  exact LeanQbe.T.memLoad_wf (hf _ _ L₁ L₂ (freshMVals as xs₁ 0) (freshMVals as xs₂ 0))
    as.length .empty [] [] _ (by simpa using h0) .nil

end LeanQbe.T
