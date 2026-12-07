module

public import LeanQbe.T.Wasm.BulkLowerCore
public import LeanQbe.T.LegalBase
public import LeanQbe.T.WfLemmas

/-!
# Relational Well-Formedness (`Wf`) Proofs for `BulkLowerCore` (`LeanQbe.T.Wasm.BulkLowerWf`)

Defines stack/label/continuation well-formedness relations (`SValRel`, `ListRel`, `StkRel`,
`LabRel`, `LabsRel`, `ContWf`), WF proof tactics (`wasm_mem`, `wasm_sub`, `wasm_arg`, `wasm_tr`,
`wasm_wf_step`, `wasm_wf!`), and `Wf` preservation theorems for all `BulkLowerCore` emitters.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

/-! ## Relational Stack & Well-Formedness (`Wf`) Preservation -/

section WfHelpers

theorem ArgRel.mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, p ∈ G')
    {t : Ty} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t} : ArgRel G t a₁ a₂ → ArgRel G' t a₁ a₂
  | .var hv => .var (hG _ hv)
  | .imm _ => .imm _

theorem TRel_ArgRel_mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, p ∈ G') :
    {ts : List Ty} → {xs₁ : Tup (Arg V₁) ts} → {xs₂ : Tup (Arg V₂) ts} →
    TRel (ArgRel G) xs₁ xs₂ → TRel (ArgRel G') xs₁ xs₂
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => .cons (ArgRel.mono hG h) (TRel_ArgRel_mono hG hs)

/-- Relational correspondence between lowered operand stack items (preserving local origin tags).
-/
@[expose] def SValRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) : SVal V₁ → SVal V₂ → Prop
  | .i32 a₁ o₁, .i32 a₂ o₂ => o₁ = o₂ ∧ ArgRel G T.i32 a₁ a₂
  | .i64 a₁, .i64 a₂ => ArgRel G T.i64 a₁ a₂
  | _, _ => False

theorem SValRel.mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, p ∈ G')
    {v₁ : SVal V₁} {v₂ : SVal V₂} : SValRel G v₁ v₂ → SValRel G' v₁ v₂ := by
  cases v₁ <;> cases v₂ <;> simp only [SValRel]
  · exact fun ⟨ho, ha⟩ => ⟨ho, ArgRel.mono hG ha⟩
  · exact id
  · exact id
  · exact ArgRel.mono hG

theorem SValRel.ofArg {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (t : WValTy) {a₁ : Arg V₁ t.toTy}
    {a₂ : Arg V₂ t.toTy} (h : ArgRel G t.toTy a₁ a₂) :
    SValRel G (SVal.ofArg t a₁) (SVal.ofArg t a₂) := by
  cases t <;> simp_all [SValRel]

theorem SValRel.bndTarget_eq {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {v₁ : SVal V₁} {v₂ : SVal V₂} (hv : SValRel G v₁ v₂) :
    v₁.bndTarget = v₂.bndTarget := by
  cases v₁ <;> cases v₂ <;> simp only [SValRel] at hv <;> try contradiction
  · rcases hv with ⟨rfl, ha⟩; cases ha <;> cases ‹Option Nat› <;> rfl
  · rfl

theorem SValRel.setOrigin {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (idx : Nat)
    {v₁ : SVal V₁} {v₂ : SVal V₂} (hv : SValRel G v₁ v₂) :
    SValRel G (setSValOrigin idx v₁) (setSValOrigin idx v₂) := by
  cases v₁ <;> cases v₂ <;> simp_all [SValRel]

theorem SValRel.i32Origin_eq {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {v₁ : SVal V₁} {v₂ : SVal V₂} (hv : SValRel G v₁ v₂) :
    v₁.i32Origin = v₂.i32Origin := by
  cases v₁ <;> cases v₂ <;> simp_all [SValRel, SVal.i32Origin]

/-- Pointwise relation over two lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    {xs : List α} → {ys : List β} → ListRel R xs ys → ListRel S xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab hrest => .cons (h _ _ hab) (hrest.imp h)

/-- Relational correspondence across WebAssembly operand stacks. -/
@[expose, reducible] def StkRel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) (s₁ : List (SVal V₁))
    (s₂ : List (SVal V₂)) : Prop := ListRel (SValRel G) s₁ s₂

theorem StkRel.mono {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, p ∈ G')
    {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) : StkRel G' s₁ s₂ :=
  hs.imp fun _ _ => SValRel.mono hG

theorem StkRel.map_bndTarget_eq {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) :
    s₁.map SVal.bndTarget = s₂.map SVal.bndTarget := by
  induction hs with
  | nil => rfl
  | cons hv _ ih => simp only [List.map_cons, hv.bndTarget_eq, ih]

theorem clearStkOrigin_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (idx : Nat) :
    {s₁ : List (SVal V₁)} → {s₂ : List (SVal V₂)} → StkRel G s₁ s₂ →
    StkRel G (clearStkOrigin idx s₁) (clearStkOrigin idx s₂)
  | [], [], .nil => .nil
  | v₁ :: _, v₂ :: _, .cons hv hr => by
    have ih := clearStkOrigin_rel idx hr
    cases v₁ <;> cases v₂ <;> simp only [SValRel] at hv
    · rcases hv with ⟨rfl, ha⟩
      cases ‹Option Nat› <;> simp only [clearStkOrigin]
      · exact .cons ⟨rfl, ha⟩ ih
      · split <;> exact .cons ⟨rfl, ha⟩ ih
    · exact .cons hv ih

theorem clearStkOriginMask_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (mask : List Bool) :
    {s₁ : List (SVal V₁)} → {s₂ : List (SVal V₂)} → StkRel G s₁ s₂ →
    StkRel G (clearStkOriginMask mask s₁) (clearStkOriginMask mask s₂)
  | [], [], .nil => .nil
  | v₁ :: _, v₂ :: _, .cons hv hr => by
    have ih := clearStkOriginMask_rel mask hr
    cases v₁ <;> cases v₂ <;> simp only [SValRel] at hv
    · rcases hv with ⟨rfl, ha⟩
      cases ‹Option Nat› <;> simp only [clearStkOriginMask]
      · exact .cons ⟨rfl, ha⟩ ih
      · split <;> exact .cons ⟨rfl, ha⟩ ih
    · exact .cons hv ih

/-- Relational correspondence across structured control labels. -/
@[expose] def LabRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (D : Ctx L₁ L₂)
    (locTys : List WValTy) (l₁ : WLabel V₁ L₁ locTys) (l₂ : WLabel V₂ L₂ locTys) : Prop :=
  ∃ (ha : l₁.argTys = l₂.argTys) (hm : l₁.modMask = l₂.modMask),
    ⟨labelSig (maskedLocTys l₁.modMask locTys) l₁.argTys,
      l₁.lbl, hm ▸ ha ▸ l₂.lbl⟩ ∈ D

theorem LabRel.mono {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {D D' : Ctx L₁ L₂}
    (hD : ∀ p ∈ D, p ∈ D') {locTys : List WValTy} {l₁ : WLabel V₁ L₁ locTys}
    {l₂ : WLabel V₂ L₂ locTys} : LabRel D locTys l₁ l₂ → LabRel D' locTys l₁ l₂
  | ⟨ha, hm, hmem⟩ => ⟨ha, hm, hD _ hmem⟩

/-- Relational correspondence across label stacks. -/
@[expose, reducible] def LabsRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (D : Ctx L₁ L₂)
    (locTys : List WValTy) (ls₁ : List (WLabel V₁ L₁ locTys)) (ls₂ : List (WLabel V₂ L₂ locTys)) :
    Prop := ListRel (LabRel D locTys) ls₁ ls₂

theorem LabsRel.mono {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {D D' : Ctx L₁ L₂}
    (hD : ∀ p ∈ D, p ∈ D') {locTys : List WValTy} {ls₁ : List (WLabel V₁ L₁ locTys)}
    {ls₂ : List (WLabel V₂ L₂ locTys)} (hls : LabsRel D locTys ls₁ ls₂) :
    LabsRel D' locTys ls₁ ls₂ := hls.imp fun _ _ => LabRel.mono hD

/-- Monotonicity-aware well-formedness invariant on lowering continuations. -/
@[expose] def ContWf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (locTys retTys : List WValTy)
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂) (k₁ : WCont V₁ L₁ locTys retTys)
    (k₂ : WCont V₂ L₂ locTys retTys) : Prop :=
  ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
    ∀ {f₁ : Arg V₁ T.i64} {f₂ : Arg V₂ T.i64}
      {locs₁ : Tup (Arg V₁) (locTys.map WValTy.toTy)}
      {locs₂ : Tup (Arg V₂) (locTys.map WValTy.toTy)}
      {stk₁ : List (SVal V₁)} {stk₂ : List (SVal V₂)} {cb : CheckedBnd},
      ArgRel G' T.i64 f₁ f₂ → TRel (ArgRel G') locs₁ locs₂ → StkRel G' stk₁ stk₂ →
      Wf G' D' (k₁ f₁ locs₁ stk₁ cb) (k₂ f₂ locs₂ stk₂ cb)

theorem ContWf.mono {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {locTys retTys : List WValTy}
    {G G' : Ctx V₁ V₂} {D D' : Ctx L₁ L₂} (hG : ∀ p ∈ G, p ∈ G') (hD : ∀ p ∈ D, p ∈ D')
    {k₁ : WCont V₁ L₁ locTys retTys} {k₂ : WCont V₂ L₂ locTys retTys}
    (hk : ContWf locTys retTys G D k₁ k₂) : ContWf locTys retTys G' D' k₁ k₂ :=
  fun hG' hD' => hk (fun p hp => hG' p (hG p hp)) (fun p hp => hD' p (hD p hp))

theorem zeroArgs_rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    ∀ ts, TRel (ArgRel G) (zeroArgs (V := V₁) ts) (zeroArgs (V := V₂) ts)
  | [] => .nil | t :: ts => .cons (by cases t <;> exact .imm _) (zeroArgs_rel G ts)

theorem appendZeroLocals_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (ps ls : List WValTy) {a₁ : Tup (Arg V₁) (ps.map WValTy.toTy)}
      {a₂ : Tup (Arg V₂) (ps.map WValTy.toTy)}, TRel (ArgRel G) a₁ a₂ →
      TRel (ArgRel G) (appendZeroLocals ps ls a₁) (appendZeroLocals ps ls a₂)
  | [], ls, (), (), _ => zeroArgs_rel G ls
  | _ :: ps, ls, (_, _), (_, _), .cons ha has => .cons ha (appendZeroLocals_rel ps ls has)

theorem varsTup_rel_nil {V₁ V₂ : Ty → Type} :
    ∀ {ts : List Ty} {xs₁ : Tup V₁ ts} {xs₂ : Tup V₂ ts},
      TRel (ArgRel (Tup.zip xs₁ xs₂)) (varsTup xs₁) (varsTup xs₂)
  | [], (), () => .nil
  | _ :: _, (_, _), (_, _) =>
    .cons (.var List.mem_cons_self)
      (TRel_ArgRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) varsTup_rel_nil)

theorem varsTup_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {ts : List Ty} {xs₁ : Tup V₁ ts} {xs₂ : Tup V₂ ts},
      TRel (ArgRel (Tup.zip xs₁ xs₂ ++ G)) (varsTup xs₁) (varsTup xs₂)
  | [], (), () => .nil
  | _ :: _, (_, _), (_, _) =>
    .cons (.var List.mem_cons_self)
      (TRel_ArgRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) varsTup_rel)

theorem tupAppend_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {as bs : List Ty} {a₁ : Tup (Arg V₁) as} {a₂ : Tup (Arg V₂) as} {b₁ : Tup (Arg V₁) bs}
      {b₂ : Tup (Arg V₂) bs}, TRel (ArgRel G) a₁ a₂ → TRel (ArgRel G) b₁ b₂ →
      TRel (ArgRel G) (tupAppend a₁ b₁) (tupAppend a₂ b₂)
  | [], _, (), (), _, _, _, hb => hb
  | _ :: _, _, (_, _), (_, _), _, _, .cons ha has, hb => .cons ha (tupAppend_rel has hb)

theorem tupSplit_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ {as bs : List Ty} {zs₁ : Tup (Arg V₁) (as ++ bs)} {zs₂ : Tup (Arg V₂) (as ++ bs)},
      TRel (ArgRel G) zs₁ zs₂ →
      TRel (ArgRel G) (tupSplit (as := as) (bs := bs) zs₁).1
                      (tupSplit (as := as) (bs := bs) zs₂).1 ∧
      TRel (ArgRel G) (tupSplit (as := as) (bs := bs) zs₁).2
                      (tupSplit (as := as) (bs := bs) zs₂).2
  | [], _, _, _, hz => ⟨.nil, hz⟩
  | _ :: _, _, (_, _), (_, _), .cons ha hzs =>
    let ⟨h1, h2⟩ := tupSplit_rel hzs; ⟨.cons ha h1, h2⟩

theorem tupMaskProject_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (mask : List Bool) (ts : List WValTy)
      {l₁ : Tup (Arg V₁) (ts.map WValTy.toTy)} {l₂ : Tup (Arg V₂) (ts.map WValTy.toTy)},
      TRel (ArgRel G) l₁ l₂ →
      TRel (ArgRel G) (tupMaskProject mask ts l₁) (tupMaskProject mask ts l₂)
  | [], _, _, _, _ => .nil
  | _ :: _, [], (), (), .nil => .nil
  | true :: ms, _ :: ts, (_, _), (_, _), .cons ha has =>
    .cons ha (tupMaskProject_rel ms ts has)
  | false :: ms, _ :: ts, (_, _), (_, _), .cons _ has =>
    tupMaskProject_rel ms ts has

theorem tupMaskMerge_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (mask : List Bool) (ts : List WValTy)
      {o₁ : Tup (Arg V₁) (ts.map WValTy.toTy)} {o₂ : Tup (Arg V₂) (ts.map WValTy.toTy)}
      {n₁ : Tup (Arg V₁) ((maskedLocTys mask ts).map WValTy.toTy)}
      {n₂ : Tup (Arg V₂) ((maskedLocTys mask ts).map WValTy.toTy)},
      TRel (ArgRel G) o₁ o₂ → TRel (ArgRel G) n₁ n₂ →
      TRel (ArgRel G) (tupMaskMerge mask ts o₁ n₁) (tupMaskMerge mask ts o₂ n₂)
  | [], _, _, _, (), (), ho, .nil => ho
  | _ :: _, [], (), (), (), (), .nil, .nil => .nil
  | true :: ms, _ :: ts, (_, _), (_, _), (_, _), (_, _), .cons _ ho, .cons hb hn =>
    .cons hb (tupMaskMerge_rel ms ts ho hn)
  | false :: ms, _ :: ts, (_, _), (_, _), _, _, .cons ha ho, hn =>
    .cons ha (tupMaskMerge_rel ms ts ho hn)

theorem popAny_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s₁ : List (SVal V₁)}
    {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) :
    (s₁ = [] ∧ s₂ = []) ∨
    (∃ v₁ v₂ t₁ t₂, s₁ = v₁ :: t₁ ∧ s₂ = v₂ :: t₂ ∧ SValRel G v₁ v₂ ∧ StkRel G t₁ t₂) := by
  cases hs with
  | nil => exact Or.inl ⟨rfl, rfl⟩ | cons hv hr => exact Or.inr ⟨_, _, _, _, rfl, rfl, hv, hr⟩

private theorem pop32_eq {V : Ty → Type} (s : List (SVal V)) :
    pop32 s = popExpectS .i32 s := by cases s with | nil => rfl | cons v _ => cases v <;> rfl

private theorem pop64_eq {V : Ty → Type} (s : List (SVal V)) :
    pop64 s = popExpectS .i64 s := by cases s with | nil => rfl | cons v _ => cases v <;> rfl

theorem popExpectS_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (t : WValTy) {s₁ : List (SVal V₁)}
    {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) :
    (popExpectS t s₁ = none ∧ popExpectS t s₂ = none) ∨
    (∃ a₁ a₂ r₁ r₂, popExpectS t s₁ = some (a₁, r₁) ∧ popExpectS t s₂ = some (a₂, r₂) ∧
      ArgRel G t.toTy a₁ a₂ ∧ StkRel G r₁ r₂) := by
  rcases popAny_rel hs with ⟨rfl, rfl⟩ | ⟨v₁, v₂, _, _, rfl, rfl, hv, hr⟩
  · cases t <;> exact Or.inl ⟨rfl, rfl⟩
  · cases t <;> cases v₁ <;> cases v₂ <;> simp only [SValRel] at hv <;> first
    | exact Or.inr ⟨_, _, _, _, rfl, rfl, hv.2, hr⟩
    | exact Or.inr ⟨_, _, _, _, rfl, rfl, hv, hr⟩
    | exact Or.inl ⟨rfl, rfl⟩

theorem pop32WithOrigin_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s₁ : List (SVal V₁)}
    {s₂ : List (SVal V₂)} (hs : StkRel G s₁ s₂) :
    (pop32WithOrigin s₁ = none ∧ pop32WithOrigin s₂ = none) ∨
    (∃ a₁ a₂ orig r₁ r₂, pop32WithOrigin s₁ = some (a₁, orig, r₁) ∧
      pop32WithOrigin s₂ = some (a₂, orig, r₂) ∧ ArgRel G T.i32 a₁ a₂ ∧ StkRel G r₁ r₂) := by
  rcases popAny_rel hs with ⟨rfl, rfl⟩ | ⟨v₁, v₂, _, _, rfl, rfl, hv, hr⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · cases v₁ with
    | i32 a₁ o₁ =>
      cases v₂ with
      | i32 a₂ o₂ => rcases hv with ⟨rfl, ha⟩; exact Or.inr ⟨_, _, _, _, _, rfl, rfl, ha, hr⟩
      | i64 _ => cases hv
    | i64 _ =>
      cases v₂ with
      | i32 _ _ => cases hv
      | i64 _ => exact Or.inl ⟨rfl, rfl⟩

theorem pop32_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)}
    (hs : StkRel G s₁ s₂) :
    (pop32 s₁ = none ∧ pop32 s₂ = none) ∨ (∃ a₁ a₂ r₁ r₂, pop32 s₁ = some (a₁, r₁) ∧
      pop32 s₂ = some (a₂, r₂) ∧ ArgRel G T.i32 a₁ a₂ ∧ StkRel G r₁ r₂) := by
  simpa only [pop32_eq] using popExpectS_rel .i32 hs

theorem pop64_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)}
    (hs : StkRel G s₁ s₂) :
    (pop64 s₁ = none ∧ pop64 s₂ = none) ∨ (∃ a₁ a₂ r₁ r₂, pop64 s₁ = some (a₁, r₁) ∧
      pop64 s₂ = some (a₂, r₂) ∧ ArgRel G T.i64 a₁ a₂ ∧ StkRel G r₁ r₂) := by
  simpa only [pop64_eq] using popExpectS_rel .i64 hs

theorem popArgsAux_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (ts : List WValTy) {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)}, StkRel G s₁ s₂ →
      (popArgsAux ts s₁ = none ∧ popArgsAux ts s₂ = none) ∨
      (∃ a₁ a₂ r₁ r₂, popArgsAux ts s₁ = some (a₁, r₁) ∧ popArgsAux ts s₂ = some (a₂, r₂) ∧
        TRel (ArgRel G) a₁ a₂ ∧ StkRel G r₁ r₂)
  | [], _, _, hs => Or.inr ⟨(), (), _, _, rfl, rfl, .nil, hs⟩
  | t :: ts, _, _, hs => by
    rcases popArgsAux_rel ts hs with ⟨hn1, hn2⟩ | ⟨t₁, t₂, u₁, u₂, hp1, hp2, ht, hu⟩
    · exact Or.inl ⟨by simp [popArgsAux, hn1], by simp [popArgsAux, hn2]⟩
    · rcases popExpectS_rel t hu with ⟨hn1, hn2⟩ | ⟨hd₁, hd₂, r₁, r₂, he1, he2, hhd, hr⟩
      · exact Or.inl ⟨by simp [popArgsAux, hp1, hn1], by simp [popArgsAux, hp2, hn2]⟩
      · exact Or.inr ⟨(hd₁, t₁), (hd₂, t₂), r₁, r₂,
          by simp [popArgsAux, hp1, he1], by simp [popArgsAux, hp2, he2], .cons hhd ht, hr⟩

theorem pushArgsAux_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (ts : List WValTy) {a₁ : Tup (Arg V₁) (ts.map WValTy.toTy)}
      {a₂ : Tup (Arg V₂) (ts.map WValTy.toTy)} {s₁ : List (SVal V₁)} {s₂ : List (SVal V₂)},
      TRel (ArgRel G) a₁ a₂ → StkRel G s₁ s₂ →
      StkRel G (pushArgsAux ts a₁ s₁) (pushArgsAux ts a₂ s₂)
  | [], (), (), _, _, .nil, hs => hs
  | t :: ts, (_, _), (_, _), _, _, .cons ha has, hs =>
    pushArgsAux_rel ts has (.cons (SValRel.ofArg t ha) hs)

theorem getLocalWithOrigin_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} (orig : Nat) :
    ∀ (ts : List WValTy) {l₁ : Tup (Arg V₁) (ts.map WValTy.toTy)}
      {l₂ : Tup (Arg V₂) (ts.map WValTy.toTy)} (idx : Nat), TRel (ArgRel G) l₁ l₂ →
      (getLocalWithOrigin orig ts l₁ idx = none ∧ getLocalWithOrigin orig ts l₂ idx = none) ∨
      (∃ v₁ v₂, getLocalWithOrigin orig ts l₁ idx = some v₁ ∧
        getLocalWithOrigin orig ts l₂ idx = some v₂ ∧ SValRel G v₁ v₂)
  | [], (), (), _, _ => Or.inl ⟨rfl, rfl⟩
  | .i32 :: _, (_, _), (_, _), 0, .cons ha _ => Or.inr ⟨_, _, rfl, rfl, ⟨rfl, ha⟩⟩
  | .i64 :: _, (_, _), (_, _), 0, .cons ha _ => Or.inr ⟨_, _, rfl, rfl, ha⟩
  | _ :: ts, (_, _), (_, _), idx + 1, .cons _ hls => getLocalWithOrigin_rel orig ts idx hls

theorem getLocal_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂}
    (ts : List WValTy) {l₁ : Tup (Arg V₁) (ts.map WValTy.toTy)}
    {l₂ : Tup (Arg V₂) (ts.map WValTy.toTy)} (idx : Nat) (h : TRel (ArgRel G) l₁ l₂) :
    (getLocal ts l₁ idx = none ∧ getLocal ts l₂ idx = none) ∨
    (∃ v₁ v₂, getLocal ts l₁ idx = some v₁ ∧ getLocal ts l₂ idx = some v₂ ∧ SValRel G v₁ v₂) :=
  getLocalWithOrigin_rel idx ts idx h

theorem setLocal_rel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    ∀ (ts : List WValTy) {l₁ : Tup (Arg V₁) (ts.map WValTy.toTy)}
      {l₂ : Tup (Arg V₂) (ts.map WValTy.toTy)} (idx : Nat) {v₁ : SVal V₁} {v₂ : SVal V₂},
      TRel (ArgRel G) l₁ l₂ → SValRel G v₁ v₂ →
      (setLocal ts l₁ idx v₁ = none ∧ setLocal ts l₂ idx v₂ = none) ∨
      (∃ l₁' l₂', setLocal ts l₁ idx v₁ = some l₁' ∧ setLocal ts l₂ idx v₂ = some l₂' ∧
        TRel (ArgRel G) l₁' l₂')
  | [], (), (), _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | t :: _, (_, _), (_, _), 0, v₁, v₂, .cons _ hls, hv => by
    cases t <;> cases v₁ <;> cases v₂ <;> simp only [setLocal, SValRel] at hv ⊢ <;> first
    | exact Or.inr ⟨_, _, rfl, rfl, .cons hv.2 hls⟩
    | exact Or.inr ⟨_, _, rfl, rfl, .cons hv hls⟩
    | exact Or.inl ⟨trivial, trivial⟩
  | _ :: ts, (_, _), (_, _), idx + 1, v₁, v₂, .cons ha hls, hv => by
    rcases setLocal_rel ts idx hls hv with ⟨hn1, hn2⟩ | ⟨l₁', l₂', hs1, hs2, hr⟩
    · exact Or.inl ⟨by simp [setLocal, hn1], by simp [setLocal, hn2]⟩
    · exact Or.inr ⟨_, _, by simp [setLocal, hs1], by simp [setLocal, hs2], .cons ha hr⟩

theorem LabsRel_getElem?_rel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {D : Ctx L₁ L₂}
    {locTys : List WValTy} {labs₁ : List (WLabel V₁ L₁ locTys)} {labs₂ : List (WLabel V₂ L₂ locTys)}
    (hlabs : LabsRel D locTys labs₁ labs₂) : ∀ (depth : Nat),
      (labs₁[depth]? = none ∧ labs₂[depth]? = none) ∨
      (∃ l₁ l₂, labs₁[depth]? = some l₁ ∧ labs₂[depth]? = some l₂ ∧ LabRel D locTys l₁ l₂) := by
  induction hlabs with
  | nil => intro _; left; simp
  | cons hd _ ih =>
    intro d; cases d with | zero => exact Or.inr ⟨_, _, rfl, rfl, hd⟩ | succ d => simpa using ih d

theorem wf_let1 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a u : Ty} (code : OpCode [a] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} (hx : ArgRel G a x₁ x₂)
    {k₁ : Tup V₁ [u] → Expr V₁ L₁ rs} {k₂ : Tup V₂ [u] → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' u (.var y₁) (.var y₂) →
      Wf G' D (k₁ (y₁, ())) (k₂ (y₂, ()))) :
    Wf G D (.let_ (.mk code (x₁, ())) k₁) (.let_ (.mk code (x₂, ())) k₂) :=
  .let_ (.mk code (.cons hx .nil)) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ =>
    hk (fun _ hp => .tail _ hp) r₁ r₂ (.var List.mem_cons_self)

theorem wf_let2 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b u : Ty} (code : OpCode [a, b] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} {y₁ : Arg V₁ b} {y₂ : Arg V₂ b}
    (hx : ArgRel G a x₁ x₂) (hy : ArgRel G b y₁ y₂)
    {k₁ : Tup V₁ [u] → Expr V₁ L₁ rs} {k₂ : Tup V₂ [u] → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ r₁ r₂, ArgRel G' u (.var r₁) (.var r₂) →
      Wf G' D (k₁ (r₁, ())) (k₂ (r₂, ()))) :
    Wf G D (.let_ (.mk code (x₁, y₁, ())) k₁) (.let_ (.mk code (x₂, y₂, ())) k₂) :=
  .let_ (.mk code (.cons hx (.cons hy .nil))) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ =>
    hk (fun _ hp => .tail _ hp) r₁ r₂ (.var List.mem_cons_self)

theorem wf_let3 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b c u : Ty} (code : OpCode [a, b, c] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} {y₁ : Arg V₁ b} {y₂ : Arg V₂ b}
    {z₁ : Arg V₁ c} {z₂ : Arg V₂ c} (hx : ArgRel G a x₁ x₂) (hy : ArgRel G b y₁ y₂)
    (hz : ArgRel G c z₁ z₂) {k₁ : Tup V₁ [u] → Expr V₁ L₁ rs} {k₂ : Tup V₂ [u] → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ r₁ r₂, ArgRel G' u (.var r₁) (.var r₂) →
      Wf G' D (k₁ (r₁, ())) (k₂ (r₂, ()))) :
    Wf G D (.let_ (.mk code (x₁, y₁, z₁, ())) k₁) (.let_ (.mk code (x₂, y₂, z₂, ())) k₂) :=
  .let_ (.mk code (.cons hx (.cons hy (.cons hz .nil)))) fun ⟨r₁, ()⟩ ⟨r₂, ()⟩ =>
    hk (fun _ hp => .tail _ hp) r₁ r₂ (.var List.mem_cons_self)

theorem wf_load {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (t : Ty) {a₁ : Arg V₁ T.i64} {a₂ : Arg V₂ T.i64}
    (ha : ArgRel G T.i64 a₁ a₂) {k₁ : V₁ t → Expr V₁ L₁ rs} {k₂ : V₂ t → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ v₁ v₂, ArgRel G' t (.var v₁) (.var v₂) →
      Wf G' D (k₁ v₁) (k₂ v₂)) : Wf G D (.load t a₁ k₁) (.load t a₂ k₂) :=
  .load t ha fun v₁ v₂ => hk (fun _ hp => .tail _ hp) v₁ v₂ (.var List.mem_cons_self)

theorem mkTrapExpr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) (code : BitVec 32) {f₁ : Arg V₁ T.i64}
    {f₂ : Arg V₂ T.i64} (hf : ArgRel G T.i64 f₁ f₂) :
    Wf G D (mkTrapExpr (L := L₁) retTys code f₁) (mkTrapExpr (L := L₂) retTys code f₂) :=
  .ret (.cons (.imm _) (.cons hf (zeroArgs_rel G retTys)))

macro "wasm_mem" : tactic => `(tactic| (
  (try dsimp only [Tup.zip, List.cons_append, List.nil_append] at *)
  (try simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false, false_or, true_or, or_true, or_assoc])
  (repeat' first
  | exact True.intro
  | exact rfl
  | assumption
  | exact Or.inl True.intro
  | exact Or.inl rfl
  | exact Or.inl (by assumption)
  | (apply Or.inl
     (first | exact True.intro | exact rfl | assumption | grind (gen := 48) (ematch := 32))
     done)
  | apply Or.inr
  | grind (gen := 48) (ematch := 32))
  done))

macro "wasm_sub" : tactic => `(tactic| (intro _ _hq; wasm_mem))

macro "wasm_arg" : tactic => `(tactic| (
  (try dsimp only); first
  | exact ArgRel.imm _
  | (refine ArgRel.var ?_
     · wasm_mem)
  | (refine ArgRel.mono ?_ (by assumption)
     · wasm_sub)))

theorem TRel.step {α : Type} {f g : α → Type} {R : (a : α) → f a → g a → Prop}
    {a : α} {as : List α} {xs : Tup f (a :: as)} {ys : Tup g (a :: as)}
    (hx : R a xs.1 ys.1) (hxs : TRel R xs.2 ys.2) : TRel R xs ys := .cons hx hxs

macro "wasm_tr" : tactic => `(tactic| (
  (try dsimp only); repeat (first
  | exact .nil
  | (refine TRel.step ?_ ?_
     · wasm_arg)
  | (refine TRel.argRel_weaken ?_ (by assumption)
     · wasm_sub))))

macro "wasm_wf_step" : tactic => `(tactic| (
  (try dsimp only); first
  | exact .hlt
  | (refine mkTrapExpr_wf _ _ ?_
     · wasm_arg)
  | (refine .ret ?_
     · wasm_tr)
  | (refine .jump ?_ ?_
     · wasm_mem
     · wasm_tr)
  | (refine .jnz ?_ ?_ ?_
     · wasm_arg)
  | (refine .store ?_ ?_ ?_
     · wasm_arg
     · wasm_arg)
  | (refine wf_load _ ?_ fun _ _ _ _ => ?_
     · wasm_arg)
  | (refine wf_let1 _ ?_ fun _ _ _ _ => ?_
     · wasm_arg)
  | (refine wf_let2 _ ?_ ?_ fun _ _ _ _ => ?_
     · wasm_arg
     · wasm_arg)
  | (refine wf_let3 _ ?_ ?_ ?_ fun _ _ _ _ => ?_
     · wasm_arg
     · wasm_arg
     · wasm_arg)))

macro "wasm_wf!" : tactic => `(tactic| repeat (any_goals wasm_wf_step))

theorem emitLoadMemLen_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ : Arg V₁ T.i64} {vc₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ ml₁ ml₂,
      ArgRel G' T.i64 ml₁ ml₂ → Wf G' D (k₁ ml₁) (k₂ ml₂)) :
    Wf G D (emitLoadMemLen vc₁ k₁) (emitLoadMemLen vc₂ k₂) := by
  dsimp only [emitLoadMemLen]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem emitLoadAuxBase_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ : Arg V₁ T.i64} {vc₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ ab₁ ab₂,
      ArgRel G' T.i64 ab₁ ab₂ → Wf G' D (k₁ ab₁) (k₂ ab₂)) :
    Wf G D (emitLoadAuxBase vc₁ k₁) (emitLoadAuxBase vc₂ k₂) := by
  dsimp only [emitLoadAuxBase]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem withAuxBase_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (ctx : WLowerCtx) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ : Arg V₁ T.i64} {vc₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ ab₁ ab₂,
      ArgRel G' T.i64 ab₁ ab₂ → Wf G' D (k₁ ab₁) (k₂ ab₂)) :
    Wf G D (withAuxBase ctx vc₁ k₁) (withAuxBase ctx vc₂ k₂) := by
  by_cases h0 : ctx.auxBytes == 0
  · simp only [withAuxBase, h0, ↓reduceIte]; exact hk (fun _ h => h) _ _ (.imm _)
  · simp only [withAuxBase, h0, Bool.false_eq_true, ↓reduceIte]; exact emitLoadAuxBase_wf hvc hk

theorem emitAuxBounds_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {ab₁ f₁ : Arg V₁ T.i64} {ab₂ f₂ : Arg V₂ T.i64}
    (hab : ArgRel G T.i64 ab₁ ab₂) (hf : ArgRel G T.i64 f₁ f₂) (auxBytes : Nat)
    {i₁ : Arg V₁ T.i32} {i₂ : Arg V₂ T.i32} (hi : ArgRel G T.i32 i₁ i₂)
    (arg : WMemArg) (bytes : Nat)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ p₁ p₂, ArgRel G' T.i64 p₁ p₂ → Wf G' D (k₁ p₁) (k₂ p₂)) :
    Wf G D (emitAuxBounds retTys ab₁ f₁ auxBytes i₁ arg bytes k₁)
           (emitAuxBounds retTys ab₂ f₂ auxBytes i₂ arg bytes k₂) := by
  dsimp only [emitAuxBounds]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem emitMemAddrUnchecked_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {mb₁ : Arg V₁ T.i64} {mb₂ : Arg V₂ T.i64}
    (hmb : ArgRel G T.i64 mb₁ mb₂) {i₁ : Arg V₁ T.i32} {i₂ : Arg V₂ T.i32}
    (hi : ArgRel G T.i32 i₁ i₂) (arg : WMemArg)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ rs} {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ p₁ p₂, ArgRel G' T.i64 p₁ p₂ → Wf G' D (k₁ p₁) (k₂ p₂)) :
    Wf G D (emitMemAddrUnchecked mb₁ i₁ arg k₁) (emitMemAddrUnchecked mb₂ i₂ arg k₂) := by
  dsimp only [emitMemAddrUnchecked]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem emitMemBounds_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {vc₁ mb₁ ml₁ f₁ : Arg V₁ T.i64}
    {vc₂ mb₂ ml₂ f₂ : Arg V₂ T.i64} (hvc : ArgRel G T.i64 vc₁ vc₂)
    (hmb : ArgRel G T.i64 mb₁ mb₂) (hml : ArgRel G T.i64 ml₁ ml₂) (hf : ArgRel G T.i64 f₁ f₂)
    {i₁ : Arg V₁ T.i32} {i₂ : Arg V₂ T.i32} (hi : ArgRel G T.i32 i₁ i₂)
    (arg : WMemArg) (checkEnd : Nat)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ p₁ p₂,
      ArgRel G' T.i64 p₁ p₂ → Wf G' D' (k₁ p₁) (k₂ p₂)) :
    Wf G D (emitMemBounds retTys vc₁ mb₁ ml₁ f₁ i₁ arg checkEnd k₁)
           (emitMemBounds retTys vc₂ mb₂ ml₂ f₂ i₂ arg checkEnd k₂) := by
  dsimp only [emitMemBounds]; wasm_wf!
  refine .group (sig := [[]])
    (fun _ _ => .cons (fun _ _ => by
      wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemSize_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {vc₁ : Arg V₁ T.i64} {vc₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂)
    {k₁ : Arg V₁ T.i32 → Expr V₁ L₁ rs} {k₂ : Arg V₂ T.i32 → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ p₁ p₂, ArgRel G' T.i32 p₁ p₂ → Wf G' D (k₁ p₁) (k₂ p₂)) :
    Wf G D (emitMemSize vc₁ k₁) (emitMemSize vc₂ k₂) := by
  dsimp only [emitMemSize]; wasm_wf!; apply hk <;> first | wasm_sub | wasm_arg

theorem emitMemZeroPage_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {p₁ : Arg V₁ T.i64} {p₂ : Arg V₂ T.i64}
    (hp : ArgRel G T.i64 p₁ p₂) {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs} (hk : Wf G D k₁ k₂) :
    Wf G D (emitMemZeroPage p₁ k₁) (emitMemZeroPage p₂ k₂) := by
  refine .group (sig := [[]]) (fun _ _ => .cons (fun _ _ => hk.weaken_D fun _ h => by wasm_mem)
    .nil) fun _ _ => .group (sig := [[T.i64, T.i64]])
      (fun _ _ => .cons (fun ⟨_, _, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ => by wasm_wf!) .nil) fun _ _ => by wasm_wf!

theorem emitMemGrowLoop_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64, T.i32]} {j₂ : L₂ [T.i64, T.i32]}
    (hj : ⟨[T.i64, T.i32], j₁, j₂⟩ ∈ D) {pl₁ nl₁ f₁ d₁ sp₁ : Arg V₁ T.i64}
    {pl₂ nl₂ f₂ d₂ sp₂ : Arg V₂ T.i64} {op₁ : Arg V₁ T.i32} {op₂ : Arg V₂ T.i32}
    (hpl : ArgRel G T.i64 pl₁ pl₂) (hnl : ArgRel G T.i64 nl₁ nl₂) (hop : ArgRel G T.i32 op₁ op₂)
    (hf : ArgRel G T.i64 f₁ f₂) (hd : ArgRel G T.i64 d₁ d₂) (hsp : ArgRel G T.i64 sp₁ sp₂) :
    Wf G D (emitMemGrowLoop retTys j₁ pl₁ nl₁ op₁ f₁ d₁ sp₁)
           (emitMemGrowLoop retTys j₂ pl₂ nl₂ op₂ f₂ d₂ sp₂) := by
  dsimp only [emitMemGrowLoop]; wasm_wf!
  refine .group (sig := [[T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, ⟨⟩⟩ ⟨_, _, _, ⟨⟩⟩ => by
      wasm_wf!; exact emitMemZeroPage_wf (by wasm_arg) (by wasm_wf!)) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemGrow_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) (memMaxBytes : BitVec 64) {vc₁ mb₁ f₁ : Arg V₁ T.i64}
    {vc₂ mb₂ f₂ : Arg V₂ T.i64} (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂)
    (hf : ArgRel G T.i64 f₁ f₂) {d₁ : Arg V₁ T.i32} {d₂ : Arg V₂ T.i32} (hd : ArgRel G T.i32 d₁ d₂)
    {k₁ : Arg V₁ T.i64 → Arg V₁ T.i32 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Arg V₂ T.i32 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ {f₁' f₂' r₁ r₂},
      ArgRel G' T.i64 f₁' f₂' → ArgRel G' T.i32 r₁ r₂ → Wf G' D' (k₁ f₁' r₁) (k₂ f₂' r₂)) :
    Wf G D (emitMemGrow retTys memMaxBytes vc₁ mb₁ f₁ d₁ k₁)
           (emitMemGrow retTys memMaxBytes vc₂ mb₂ f₂ d₂ k₂) :=
  .group (sig := [[T.i64, T.i32]])
    (fun _ _ => .cons (fun ⟨_, _, ⟨⟩⟩ ⟨_, _, ⟨⟩⟩ => by apply hk <;> first | wasm_sub | wasm_arg)
      .nil)
    fun _ _ => by
      dsimp only [emitMemGrow]
      repeat (any_goals (first
        | (refine emitMemGrowLoop_wf retTys ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | wasm_mem | wasm_arg)
        | wasm_wf_step))

theorem emitMemFillTail_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64]} {j₂ : L₂ [T.i64]}
    (hj : ⟨[T.i64], j₁, j₂⟩ ∈ D) {bv₁ : Arg V₁ T.i8} {bv₂ : Arg V₂ T.i8}
    {f₁ r₁ dp₁ : Arg V₁ T.i64} {f₂ r₂ dp₂ : Arg V₂ T.i64} (hbv : ArgRel G T.i8 bv₁ bv₂)
    (hf : ArgRel G T.i64 f₁ f₂) (hr : ArgRel G T.i64 r₁ r₂) (hdp : ArgRel G T.i64 dp₁ dp₂) :
    Wf G D (emitMemFillTail retTys j₁ bv₁ f₁ r₁ dp₁) (emitMemFillTail retTys j₂ bv₂ f₂ r₂ dp₂) :=
  .group (sig := [[T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, ⟨⟩⟩ ⟨_, _, _, ⟨⟩⟩ => by wasm_wf!) .nil) fun _ _ => by wasm_wf!

theorem emitMemFillLoop_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64]} {j₂ : L₂ [T.i64]}
    (hj : ⟨[T.i64], j₁, j₂⟩ ∈ D) {bv₁ : Arg V₁ T.i8} {bv₂ : Arg V₂ T.i8}
    {f₁ n₁ dp₁ : Arg V₁ T.i64} {f₂ n₂ dp₂ : Arg V₂ T.i64} (hbv : ArgRel G T.i8 bv₁ bv₂)
    (hf : ArgRel G T.i64 f₁ f₂) (hn : ArgRel G T.i64 n₁ n₂) (hdp : ArgRel G T.i64 dp₁ dp₂) :
    Wf G D (emitMemFillLoop retTys j₁ bv₁ f₁ n₁ dp₁) (emitMemFillLoop retTys j₂ bv₂ f₂ n₂ dp₂) := by
  dsimp only [emitMemFillLoop]; wasm_wf!
  refine .group (sig := [[T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, ⟨⟩⟩ ⟨_, _, _, ⟨⟩⟩ => by
      wasm_wf!
      exact emitMemFillTail_wf retTys (List.mem_cons_of_mem _ hj)
        (by wasm_arg) (by wasm_arg) (by wasm_arg) (by wasm_arg)) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemFill_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {vc₁ mb₁ f₁ : Arg V₁ T.i64} {vc₂ mb₂ f₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂) (hf : ArgRel G T.i64 f₁ f₂)
    {d₁ v₁ n₁ : Arg V₁ T.i32} {d₂ v₂ n₂ : Arg V₂ T.i32} (hd : ArgRel G T.i32 d₁ d₂)
    (hv : ArgRel G T.i32 v₁ v₂) (hn : ArgRel G T.i32 n₁ n₂)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ {f₁' f₂'},
      ArgRel G' T.i64 f₁' f₂' → Wf G' D' (k₁ f₁') (k₂ f₂')) :
    Wf G D (emitMemFill retTys vc₁ mb₁ f₁ d₁ v₁ n₁ k₁)
           (emitMemFill retTys vc₂ mb₂ f₂ d₂ v₂ n₂ k₂) :=
  emitLoadMemLen_wf hvc fun h1 _ _ _ => by
    have hmb' := ArgRel.mono h1 hmb; have hf' := ArgRel.mono h1 hf
    have hd' := ArgRel.mono h1 hd; have hv' := ArgRel.mono h1 hv; have hn' := ArgRel.mono h1 hn
    wasm_wf!
    refine .group (sig := [[T.i64]]) (fun _ _ => .cons (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by
      apply hk <;> first
        | (intro _ hq; exact (by wasm_sub : ∀ p ∈ _, p ∈ _) _ (h1 _ hq))
        | wasm_sub | wasm_arg) .nil)
      fun _ _ => by refine emitMemFillLoop_wf retTys ?_ ?_ ?_ ?_ ?_ <;> first | wasm_mem | wasm_arg

theorem emitMemCopyTail_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (fwd : Bool)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64]} {j₂ : L₂ [T.i64]}
    (hj : ⟨[T.i64], j₁, j₂⟩ ∈ D) {f₁ r₁ dp₁ sp₁ : Arg V₁ T.i64} {f₂ r₂ dp₂ sp₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂) (hr : ArgRel G T.i64 r₁ r₂) (hdp : ArgRel G T.i64 dp₁ dp₂)
    (hsp : ArgRel G T.i64 sp₁ sp₂) :
    Wf G D (emitMemCopyTail fwd retTys j₁ f₁ r₁ dp₁ sp₁)
           (emitMemCopyTail fwd retTys j₂ f₂ r₂ dp₂ sp₂) :=
  .group (sig := [[T.i64, T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ => by
      dsimp only; cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wasm_wf!) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemCopyLoop_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (fwd : Bool)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (retTys : List WValTy) {j₁ : L₁ [T.i64]} {j₂ : L₂ [T.i64]}
    (hj : ⟨[T.i64], j₁, j₂⟩ ∈ D) {f₁ n₁ dp₁ sp₁ : Arg V₁ T.i64} {f₂ n₂ dp₂ sp₂ : Arg V₂ T.i64}
    (hf : ArgRel G T.i64 f₁ f₂) (hn : ArgRel G T.i64 n₁ n₂) (hdp : ArgRel G T.i64 dp₁ dp₂)
    (hsp : ArgRel G T.i64 sp₁ sp₂) :
    Wf G D (emitMemCopyLoop fwd retTys j₁ f₁ n₁ dp₁ sp₁)
           (emitMemCopyLoop fwd retTys j₂ f₂ n₂ dp₂ sp₂) :=
  .group (sig := [[T.i64, T.i64, T.i64, T.i64]])
    (fun _ _ => .cons (fun ⟨_, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ => by
      dsimp only; wasm_wf!
      · exact emitMemCopyTail_wf fwd retTys (List.mem_cons_of_mem _ hj)
          (by wasm_arg) (by wasm_arg) (by wasm_arg) (by wasm_arg)
      · cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wasm_wf!) .nil)
    fun _ _ => by wasm_wf!

theorem emitMemCopy_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {G : Ctx V₁ V₂}
    {D : Ctx L₁ L₂} (retTys : List WValTy) {vc₁ mb₁ f₁ : Arg V₁ T.i64} {vc₂ mb₂ f₂ : Arg V₂ T.i64}
    (hvc : ArgRel G T.i64 vc₁ vc₂) (hmb : ArgRel G T.i64 mb₁ mb₂) (hf : ArgRel G T.i64 f₁ f₂)
    {d₁ s₁ n₁ : Arg V₁ T.i32} {d₂ s₂ n₂ : Arg V₂ T.i32} (hd : ArgRel G T.i32 d₁ d₂)
    (hs : ArgRel G T.i32 s₁ s₂) (hn : ArgRel G T.i32 n₁ n₂)
    {k₁ : Arg V₁ T.i64 → Expr V₁ L₁ (wasmRetSig retTys)}
    {k₂ : Arg V₂ T.i64 → Expr V₂ L₂ (wasmRetSig retTys)}
    (hk : ∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → ∀ {f₁' f₂'},
      ArgRel G' T.i64 f₁' f₂' → Wf G' D' (k₁ f₁') (k₂ f₂')) :
    Wf G D (emitMemCopy retTys vc₁ mb₁ f₁ d₁ s₁ n₁ k₁)
           (emitMemCopy retTys vc₂ mb₂ f₂ d₂ s₂ n₂ k₂) :=
  emitLoadMemLen_wf hvc fun h1 _ _ _ => by
    have hmb' := ArgRel.mono h1 hmb; have hf' := ArgRel.mono h1 hf
    have hd' := ArgRel.mono h1 hd; have hs' := ArgRel.mono h1 hs; have hn' := ArgRel.mono h1 hn
    wasm_wf!
    refine .group (sig := [[T.i64]]) (fun _ _ => .cons (fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ => by
      apply hk <;> first
        | (intro _ hq; exact (by wasm_sub : ∀ p ∈ _, p ∈ _) _ (h1 _ hq))
        | wasm_sub | wasm_arg) .nil)
      fun _ _ => by
        wasm_wf! <;> refine emitMemCopyLoop_wf _ retTys ?_ ?_ ?_ ?_ ?_ <;>
          first | wasm_mem | wasm_arg

end WfHelpers

end LeanQbe.T.Wasm
