module

public import LeanQbe.T.TailDup
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas

/-!
# `TailDup` Soundness Part 3: `constSpec` Helpers & Well-Formedness
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace TailDupImpl

open TailDup

/-! ## Constant-Argument Join Specialization Proofs (`constSpec`) -/

/-! ### `Member` tuple & `specTupImms?` helpers -/

private theorem specGetTupMem_insert {f : Ty → Type} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (v : f u) → (xs : Tup f (specEraseMem m)) →
    specGetTupMem m (specInsertTupMem m v xs) = v
  | _ :: _, .here, _, _ => rfl
  | _ :: _, .there m, v, xs => specGetTupMem_insert m v xs.2

private theorem specDropTupMem_insert {f : Ty → Type} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (v : f u) → (xs : Tup f (specEraseMem m)) →
    specDropTupMem m (specInsertTupMem m v xs) = xs
  | _ :: _, .here, _, _ => rfl
  | _ :: _, .there m, v, xs => Prod.ext rfl (specDropTupMem_insert m v xs.2)

theorem specInsertTupMem_get_drop {f : Ty → Type} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (xs : Tup f ts) →
    specInsertTupMem m (specGetTupMem m xs) (specDropTupMem m xs) = xs
  | _ :: _, .here, (_, _) => rfl
  | _ :: _, .there m, (_, xs) => Prod.ext rfl (specInsertTupMem_get_drop m xs)

theorem specGetTupMem_vals {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (args : Tup (Arg Val) ts) →
    (specGetTupMem m args).val = specGetTupMem m (vals args)
  | _ :: _, .here, (_, _) => rfl
  | _ :: _, .there m, (_, args) => specGetTupMem_vals m args

theorem specDropTupMem_vals {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (args : Tup (Arg Val) ts) →
    vals (specDropTupMem m args) = specDropTupMem m (vals args)
  | _ :: _, .here, (_, _) => rfl
  | _ :: _, .there m, (_, args) => Prod.ext rfl (specDropTupMem_vals m args)

theorem specGetTupMem_trel {f₁ f₂ : Ty → Type} {R : ∀ t, f₁ t → f₂ t → Prop} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → {a₁ : Tup f₁ ts} → {a₂ : Tup f₂ ts} →
    TRel R a₁ a₂ → R u (specGetTupMem m a₁) (specGetTupMem m a₂)
  | _ :: _, .here, (_, _), (_, _), .cons h _ => h
  | _ :: _, .there m, (_, _), (_, _), .cons _ hs => specGetTupMem_trel m hs

theorem specDropTupMem_trel {f₁ f₂ : Ty → Type} {R : ∀ t, f₁ t → f₂ t → Prop} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → {a₁ : Tup f₁ ts} → {a₂ : Tup f₂ ts} →
    TRel R a₁ a₂ → TRel R (specDropTupMem m a₁) (specDropTupMem m a₂)
  | _ :: _, .here, (_, _), (_, _), .cons _ hs => hs
  | _ :: _, .there m, (_, _), (_, _), .cons h hs => .cons h (specDropTupMem_trel m hs)

theorem specInsertTupMem_trel {f₁ f₂ : Ty → Type} {R : ∀ t, f₁ t → f₂ t → Prop} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → {v₁ : f₁ u} → {v₂ : f₂ u} →
    R u v₁ v₂ → {a₁ : Tup f₁ (specEraseMem m)} → {a₂ : Tup f₂ (specEraseMem m)} →
    TRel R a₁ a₂ → TRel R (specInsertTupMem m v₁ a₁) (specInsertTupMem m v₂ a₂)
  | _ :: _, .here, _, _, hv, _, _, ha => .cons hv ha
  | _ :: _, .there m, _, _, hv, _, _, ha =>
    by cases ha with | cons h hs => exact .cons h (specInsertTupMem_trel m hv hs)

theorem specTupImms?_vals :
    {ts : List Ty} → {a : Tup (Arg Val) ts} → {vts : Tup Val ts} →
    specTupImms? a = some vts → vals a = vts
  | [], (), (), _ => rfl
  | _ :: _, (x, xs), (v, vs), hi => by
    cases x with
    | var _ => cases hi
    | imm c =>
      dsimp only [specTupImms?, Option.map] at hi
      cases hxs : specTupImms? xs <;> rw [hxs] at hi <;> simp at hi
      rcases hi with ⟨rfl, rfl⟩
      exact Prod.ext rfl (specTupImms?_vals hxs)

theorem specImmsTup_vals :
    {ts : List Ty} → (cs : Tup Val ts) → vals (specImmsTup (V := Val) cs) = cs
  | [], () => rfl
  | _ :: _, (_, cs) => Prod.ext rfl (specImmsTup_vals cs)

theorem specImmsTup_rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    {ts : List Ty} → (cs : Tup Val ts) →
    TRel (ArgRel G) (specImmsTup cs) (specImmsTup cs)
  | [], () => .nil
  | _ :: _, (c, cs) => .cons (.imm c) (specImmsTup_rel G cs)

theorem specArgShapeEq_immsTup {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → (cs : Tup Val ts) →
    TRel (fun t (a₁ : Arg V₁ t) (a₂ : Arg V₂ t) => a₁.imm? = a₂.imm?)
      (specImmsTup cs) (specImmsTup cs)
  | [], () => .nil
  | _ :: _, (_, cs) => .cons rfl (specArgShapeEq_immsTup cs)

theorem specTupImms?_shape_eq {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → {a₁ : Tup (Arg V₁) ts} → {a₂ : Tup (Arg V₂) ts} →
    TRel (fun t (x₁ : Arg V₁ t) (x₂ : Arg V₂ t) => x₁.imm? = x₂.imm?) a₁ a₂ →
    specTupImms? a₁ = specTupImms? a₂
  | [], (), (), .nil => rfl
  | _ :: _, (x₁, xs₁), (x₂, xs₂), .cons h hs => by
    have hrec := specTupImms?_shape_eq hs
    cases x₁ <;> cases x₂ <;> simp only [Arg.imm?] at h <;> try cases h
    · rfl
    · dsimp only [specTupImms?]; rw [hrec]

private theorem evalSpecLet?_trel {V₁ V₂ : Ty → Type}
    {R : ∀ t, Arg V₁ t → Arg V₂ t → Prop}
    (hsh_r : ∀ t (x₁ : Arg V₁ t) (x₂ : Arg V₂ t), R t x₁ x₂ → x₁.imm? = x₂.imm?)
    (himm_r : ∀ {ts : List Ty} (cs : Tup Val ts), TRel R (specImmsTup cs) (specImmsTup cs))
    {sig dts : List Ty} (code : OpCode sig dts)
    {a₁ : Tup (Arg V₁) sig} {a₂ : Tup (Arg V₂) sig} (ha : TRel R a₁ a₂) :
    (evalSpecLet? code a₁ = none ∧ evalSpecLet? code a₂ = none) ∨
    ∃ o₁ o₂, evalSpecLet? code a₁ = some o₁ ∧ evalSpecLet? code a₂ = some o₂ ∧
      TRel R o₁ o₂ := by
  have hsh : TRel (fun t x₁ x₂ => x₁.imm? = x₂.imm?) a₁ a₂ := TRel.mono hsh_r ha
  cases code with
  | copy _ =>
    rcases a₁ with ⟨x₁, _⟩; rcases a₂ with ⟨x₂, _⟩; rcases ha with _ | ⟨hx, _⟩
    exact Or.inr ⟨(x₁, ()), (x₂, ()), rfl, rfl, .cons hx .nil⟩
  | select t =>
    rcases a₁ with ⟨c₁, x₁, y₁, _⟩; rcases a₂ with ⟨c₂, x₂, y₂, _⟩
    rcases ha with _ | ⟨hc, _ | ⟨hx, _ | ⟨hy, _⟩⟩⟩
    have hcsh := hsh_r .bool c₁ c₂ hc
    cases c₁ <;> cases c₂ <;> simp only [Arg.imm?] at hcsh <;> try cases hcsh
    · dsimp only [evalSpecLet?]
      split
      · rw [specTupImms?_shape_eq hsh]
        cases (specTupImms? (V := V₂) (Arg.var _, x₂, y₂, _)).bind (OpCode.eval? (.select t)) with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some cs => exact Or.inr ⟨specImmsTup cs, specImmsTup cs, rfl, rfl, himm_r cs⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rename_i b; cases b
      · exact Or.inr ⟨(y₁, ()), (y₂, ()), rfl, rfl, .cons hy .nil⟩
      · exact Or.inr ⟨(x₁, ()), (x₂, ()), rfl, rfl, .cons hx .nil⟩
  | _ =>
    all_goals
      dsimp only [evalSpecLet?]
      split
      · rw [specTupImms?_shape_eq hsh]
        cases (specTupImms? a₂).bind _ with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some cs => exact Or.inr ⟨specImmsTup cs, specImmsTup cs, rfl, rfl, himm_r cs⟩
      · exact Or.inl ⟨rfl, rfl⟩

private theorem evalSpecLet?_rel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {sig dts : List Ty}
    (code : OpCode sig dts) {a₁ : Tup (Arg V₁) sig} {a₂ : Tup (Arg V₂) sig}
    (ha : TRel (ArgRel G') a₁ a₂) :
    (evalSpecLet? code a₁ = none ∧ evalSpecLet? code a₂ = none) ∨
    ∃ o₁ o₂, evalSpecLet? code a₁ = some o₁ ∧ evalSpecLet? code a₂ = some o₂ ∧
      TRel (ArgRel G') o₁ o₂ :=
  evalSpecLet?_trel (fun _ _ _ h => by cases h <;> rfl) (specImmsTup_rel G') code ha

theorem evalSpecLet?_shape_eq {V₁ V₂ : Ty → Type} {sig dts : List Ty}
    (code : OpCode sig dts) {a₁ : Tup (Arg V₁) sig} {a₂ : Tup (Arg V₂) sig}
    (hsh : TRel (fun t (x₁ : Arg V₁ t) (x₂ : Arg V₂ t) => x₁.imm? = x₂.imm?) a₁ a₂) :
    (evalSpecLet? code a₁ = none ∧ evalSpecLet? code a₂ = none) ∨
    ∃ o₁ o₂, evalSpecLet? code a₁ = some o₁ ∧ evalSpecLet? code a₂ = some o₂ ∧
      TRel (fun t (x₁ : Arg V₁ t) (x₂ : Arg V₂ t) => x₁.imm? = x₂.imm?) o₁ o₂ :=
  evalSpecLet?_trel (fun _ _ _ h => h) specArgShapeEq_immsTup code hsh

theorem evalSpecLet?_wp {sig dts : List Ty} (code : OpCode sig dts)
    {args : Tup (Arg Val) sig} {out : Tup (Arg Val) dts}
    (heval : evalSpecLet? code args = some out)
    {post : Tup Val dts → Prop} (hw : code.wp (vals args) post) :
    post (vals out) := by
  cases code with
  | copy _ =>
    rcases args with ⟨a, _⟩; dsimp only [evalSpecLet?] at heval; cases heval; exact hw
  | select _ =>
    rcases args with ⟨c, a, b, _⟩
    cases c with
    | imm bv =>
      cases bv <;> (dsimp only [evalSpecLet?] at heval; cases heval; exact hw)
    | var _ =>
      dsimp only [evalSpecLet?] at heval
      split at heval
      · simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at heval
        rcases heval with ⟨cs, ⟨vts, hv, hev⟩, rfl⟩
        rw [specTupImms?_vals hv] at hw
        rw [specImmsTup_vals cs]
        exact OpCode.eval?_sound _ vts post hev hw
      · cases heval
  | prefetch _ | declassify _ => cases heval
  | _ =>
    all_goals
      dsimp only [evalSpecLet?] at heval
      split at heval
      · simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at heval
        rcases heval with ⟨cs, ⟨vts, hv, hev⟩, rfl⟩
        rw [specTupImms?_vals hv] at hw
        rw [specImmsTup_vals cs]
        exact OpCode.eval?_sound _ vts post hev hw
      · cases heval

/-! ### Relational well-formedness (`SpecLRel`, `rewriteSpecExpr_wf`) -/

@[expose] def ClonesRel {L₁ L₂ : List Ty → Type} (D' : Ctx L₁ L₂) {ty : Ty} {ts' : List Ty} :
    List (Val ty × L₁ ts') → List (Val ty × L₂ ts') → Prop
  | [], [] => True
  | p₁ :: ps₁, p₂ :: ps₂ => p₁.1 = p₂.1 ∧ ⟨ts', p₁.2, p₂.2⟩ ∈ D' ∧ ClonesRel D' ps₁ ps₂
  | _, _ => False

private theorem ClonesRel.weaken {L₁ L₂ : List Ty → Type} {D₁ D₂ : Ctx L₁ L₂}
    (hD : ∀ p ∈ D₁, p ∈ D₂) {ty : Ty} {ts' : List Ty} :
    {cl₁ : List (Val ty × L₁ ts')} → {cl₂ : List (Val ty × L₂ ts')} →
    ClonesRel D₁ cl₁ cl₂ → ClonesRel D₂ cl₁ cl₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2, htl⟩ => ⟨h1, hD _ h2, ClonesRel.weaken hD htl⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

inductive SpecLRel {L₁ L₂ : List Ty → Type} (D' : Ctx L₁ L₂) :
    {ts : List Ty} → SpecL L₁ ts → SpecL L₂ ts → Prop
  | keep {ts : List Ty} {l₁ : L₁ ts} {l₂ : L₂ ts} :
      ⟨ts, l₁, l₂⟩ ∈ D' → SpecLRel D' (.keep l₁) (.keep l₂)
  | spec {ts : List Ty} {ty : Ty} {m : Member ty ts}
      {orig₁? : Option (L₁ ts)} {orig₂? : Option (L₂ ts)}
      {cl₁ : List (Val ty × L₁ (specEraseMem m))} {cl₂ : List (Val ty × L₂ (specEraseMem m))} :
      ORel (fun l₁ l₂ => ⟨ts, l₁, l₂⟩ ∈ D') orig₁? orig₂? → ClonesRel D' cl₁ cl₂ →
      SpecLRel D' (.spec m orig₁? cl₁) (.spec m orig₂? cl₂)

private theorem SpecLRel.weaken {L₁ L₂ : List Ty → Type} {D₁ D₂ : Ctx L₁ L₂}
    (hD : ∀ p ∈ D₁, p ∈ D₂) {ts : List Ty} {l₁ : SpecL L₁ ts} {l₂ : SpecL L₂ ts} :
    SpecLRel D₁ l₁ l₂ → SpecLRel D₂ l₁ l₂
  | .keep h => .keep (hD _ h)
  | .spec ho hcl => .spec (by cases ‹Option _› <;> cases ‹Option _› <;> simp_all [ORel])
      (ClonesRel.weaken hD hcl)

abbrev SpecDRel {L₁ L₂ : List Ty → Type} (D' : Ctx L₁ L₂)
    (D : Ctx (SpecL L₁) (SpecL L₂)) : Prop :=
  ∀ p ∈ D, SpecLRel D' p.2.1 p.2.2

private theorem splitSpecLabelTup_mem {L₁ L₂ : List Ty → Type} {D' : Ctx L₁ L₂} :
    (s₁ s₂ : List (List Ty)) → {Js₁ : Tup L₁ (s₁ ++ s₂)} → {Js₂ : Tup L₂ (s₁ ++ s₂)} →
    (∀ p ∈ Tup.zip Js₁ Js₂, p ∈ D') →
    (∀ p ∈ Tup.zip (splitSpecLabelTup s₁ s₂ Js₁).1 (splitSpecLabelTup s₁ s₂ Js₂).1, p ∈ D') ∧
    (∀ p ∈ Tup.zip (splitSpecLabelTup s₁ s₂ Js₁).2 (splitSpecLabelTup s₁ s₂ Js₂).2, p ∈ D')
  | [], _, _, _, hJs => ⟨(fun _ hp => nomatch hp), hJs⟩
  | _ :: s₁, s₂, (_, _), (_, _), hJs =>
    have hrest := splitSpecLabelTup_mem s₁ s₂ (D' := D')
      (fun _ hp => hJs _ (List.mem_cons_of_mem _ hp))
    ⟨fun _ hp => by
        cases hp with | head => exact hJs _ List.mem_cons_self | tail _ hp' => exact hrest.1 _ hp',
      hrest.2⟩

private theorem splitOptSpecLabel_orel {L₁ L₂ : List Ty → Type} {D' : Ctx L₁ L₂}
    {ts : List Ty} (b : Bool) {rest : List (List Ty)}
    {Js₁ : Tup L₁ ((if b then [ts] else []) ++ rest)}
    {Js₂ : Tup L₂ ((if b then [ts] else []) ++ rest)}
    (hJs : ∀ p ∈ Tup.zip Js₁ Js₂, p ∈ D') :
    ORel (fun l₁ l₂ => ⟨ts, l₁, l₂⟩ ∈ D')
      (splitOptSpecLabel b Js₁).1 (splitOptSpecLabel b Js₂).1 ∧
    (∀ p ∈ Tup.zip (splitOptSpecLabel b Js₁).2 (splitOptSpecLabel b Js₂).2, p ∈ D') :=
  match b, Js₁, Js₂ with
  | false, _, _ => ⟨trivial, hJs⟩
  | true, (_, _), (_, _) =>
    ⟨hJs _ List.mem_cons_self, fun _ hp => hJs _ (List.mem_cons_of_mem _ hp)⟩

private theorem pairValsLabels_clonesRel {L₁ L₂ : List Ty → Type} {D' : Ctx L₁ L₂}
    {ty : Ty} {ts' : List Ty} :
    (vals : List (Val ty)) → {ls₁ : Tup L₁ (vals.map (fun _ => ts'))} →
    {ls₂ : Tup L₂ (vals.map (fun _ => ts'))} →
    (∀ p ∈ Tup.zip ls₁ ls₂, p ∈ D') →
    ClonesRel D' (pairValsLabels vals ls₁) (pairValsLabels vals ls₂)
  | [], (), (), _ => trivial
  | _ :: vs, (_, _), (_, _), hls =>
    ⟨rfl, hls _ List.mem_cons_self,
      pairValsLabels_clonesRel vs (fun _ hp => hls _ (List.mem_cons_of_mem _ hp))⟩

private theorem mkSpecMemberLabel_rel {L₁ L₂ : List Ty → Type} {D' : Ctx L₁ L₂}
    {ts : List Ty} (ty : Ty) (vals : List (Val ty)) (keepOrig : Bool)
    (sp : Option (Member ty ts))
    (js₁ : Tup L₁ (specMemberSig ts ty vals keepOrig sp))
    (js₂ : Tup L₂ (specMemberSig ts ty vals keepOrig sp))
    (hjs : ∀ p ∈ Tup.zip js₁ js₂, p ∈ D') :
    SpecLRel D' (mkSpecMemberLabel ts ty vals keepOrig sp js₁)
                (mkSpecMemberLabel ts ty vals keepOrig sp js₂) := by
  cases sp with
  | none => exact .keep (hjs _ List.mem_cons_self)
  | some _ =>
    have hopt := splitOptSpecLabel_orel keepOrig hjs
    exact .spec hopt.1 (pairValsLabels_clonesRel vals hopt.2)

private theorem buildSpecLabels_rel {L₁ L₂ : List Ty → Type} {D' : Ctx L₁ L₂} :
    (acts : List BlockSpecAct) → (sig : List (List Ty)) →
    (Js₁ : Tup L₁ (specGroupSig acts sig)) → (Js₂ : Tup L₂ (specGroupSig acts sig)) →
    (∀ p ∈ Tup.zip Js₁ Js₂, p ∈ D') →
    SpecDRel D' (Tup.zip (buildSpecLabels acts sig Js₁) (buildSpecLabels acts sig Js₂))
  | _, [], (), (), _, _, hp => nomatch hp
  | [], _ :: sig, (_, js₁), (_, js₂), hJs, p, hp => by
    cases hp with
    | head => exact .keep (hJs _ List.mem_cons_self)
    | tail _ hp' =>
      exact buildSpecLabels_rel [] sig js₁ js₂ (fun _ h => hJs _ (List.mem_cons_of_mem _ h)) p hp'
  | a :: acts, ts :: sig, Js₁, Js₂, hJs, p, hp => by
    have hsp := splitSpecLabelTup_mem (specActSig ts a) (specGroupSig acts sig) hJs
    cases hp with
    | head =>
      cases a with
      | keep => exact .keep (hsp.1 _ List.mem_cons_self)
      | spec paramIdx ty vals keepOrig =>
        exact mkSpecMemberLabel_rel ty vals keepOrig (specMember? paramIdx ty ts) _ _ hsp.1
    | tail _ hp' => exact buildSpecLabels_rel acts sig _ _ hsp.2 p hp'

private theorem SpecLRel.emit_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {rs ts : List Ty}
    {l₁ : SpecL L₁ ts} {l₂ : SpecL L₂ ts} (hl : SpecLRel D' l₁ l₂)
    {a₁ : Tup (Arg V₁) ts} {a₂ : Tup (Arg V₂) ts} (ha : TRel (ArgRel G') a₁ a₂) :
    Wf G' D' (l₁.emit (rs := rs) a₁) (l₂.emit (rs := rs) a₂) := by
  cases hl with
  | keep h => exact .jump h ha
  | @spec ty m orig₁? orig₂? cl₁ cl₂ ho hcl =>
    dsimp only [SpecL.emit]
    have hmem := specGetTupMem_trel m ha
    cases e₁ : specGetTupMem m a₁ <;> cases e₂ : specGetTupMem m a₂ <;>
      rw [e₁, e₂] at hmem
    · cases hmem with
      | var hm =>
        cases orig₁? <;> cases orig₂? <;> simp only [ORel] at ho <;> dsimp only
        · exact .hlt
        · exact .jump ho ha
    · cases hmem
    · cases hmem
    · cases hmem with
      | imm =>
        rename_i c
        have hfind :
            ORel (fun p₁ p₂ => p₁.1 = p₂.1 ∧ ⟨specEraseMem m, p₁.2, p₂.2⟩ ∈ D')
              (cl₁.find? (fun p => p.1 == c)) (cl₂.find? (fun p => p.1 == c)) := by
          clear ho ha e₁ e₂
          induction cl₁ generalizing cl₂ with
          | nil => cases cl₂ <;> first | exact trivial | exact False.elim hcl
          | cons x xs ih =>
            cases cl₂ with
            | nil => exact False.elim hcl
            | cons y ys =>
              rcases hcl with ⟨h1, h2, htl⟩
              dsimp only [List.find?]
              rw [← h1]
              cases x.1 == c with
              | true => exact ⟨h1, h2⟩
              | false => exact ih htl
        cases hf₁ : cl₁.find? (fun p => p.1 == c) <;>
          cases hf₂ : cl₂.find? (fun p => p.1 == c) <;>
          rw [hf₁, hf₂] at hfind <;> simp only [ORel] at hfind
        · cases orig₁? <;> cases orig₂? <;> simp only [ORel] at ho <;>
            dsimp only <;> rw [hf₁, hf₂] <;> dsimp only
          · exact .hlt
          · exact .jump ho ha
        · dsimp only; rw [hf₁, hf₂]; dsimp only
          exact .jump hfind.2 (specDropTupMem_trel m ha)

private theorem specBlocksAppend_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} : {s₁ s₂ : List (List Ty)} →
    {bs₁ : Blocks V₁ L₁ rs s₁} → {bs₁' : Blocks V₂ L₂ rs s₁} →
    {bs₂ : Blocks V₁ L₁ rs s₂} → {bs₂' : Blocks V₂ L₂ rs s₂} →
    WfB G D bs₁ bs₁' → WfB G D bs₂ bs₂' →
    WfB G D (specBlocksAppend bs₁ bs₂) (specBlocksAppend bs₁' bs₂')
  | [], _, .nil, .nil, _, _, .nil, hbs₂ => hbs₂
  | _ :: _, _, .cons _ _, .cons _ _, _, _, .cons hb₁ ht₁, hbs₂ =>
    .cons hb₁ (specBlocksAppend_wf ht₁ hbs₂)

private theorem mkSpecHltBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} : (sig : List (List Ty)) →
    WfB G D (mkSpecHltBlocks (V := V₁) (rs := rs) sig) (mkSpecHltBlocks (V := V₂) (rs := rs) sig)
  | [] => .nil
  | _ :: sig => .cons (fun _ _ => .hlt) (mkSpecHltBlocks_wf sig)

private theorem mapSpecBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs ts' : List Ty} {ty : Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {f₁ : Val ty → Tup V₁ ts' → Expr V₁ L₁ rs} {f₂ : Val ty → Tup V₂ ts' → Expr V₂ L₂ rs}
    (hf : ∀ v xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (f₁ v xs₁) (f₂ v xs₂)) :
    (vals : List (Val ty)) → WfB G D (mapSpecBlocks vals f₁) (mapSpecBlocks vals f₂)
  | [] => .nil
  | v :: vs => .cons (hf v) (mapSpecBlocks_wf hf vs)

private theorem mkSpecCurBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs ts : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (ty : Ty) (vals : List (Val ty)) (keepOrig : Bool)
    (b₁ : Tup (Arg V₁) ts → Expr V₁ L₁ rs) (b₂ : Tup (Arg V₂) ts → Expr V₂ L₂ rs)
    (hb : ∀ (G'' : Ctx V₁ V₂) a₁ a₂,
      (∀ p ∈ G', p ∈ G'') → TRel (ArgRel G'') a₁ a₂ → Wf G'' D' (b₁ a₁) (b₂ a₂)) :
    (sp : Option (Member ty ts)) →
    WfB G' D'
      (mkSpecCurBlocks keepOrig vals (fun xs => b₁ (toArgTup xs))
        (fun m v xs => b₁ (specInsertTupMem m (.imm v) (toArgTup xs))) sp)
      (mkSpecCurBlocks keepOrig vals (fun xs => b₂ (toArgTup xs))
        (fun m v xs => b₂ (specInsertTupMem m (.imm v) (toArgTup xs))) sp)
  | none => .cons (fun xs₁ xs₂ =>
      hb _ _ _ (fun _ => List.mem_append_right _) (TRel.toArgTup_mem xs₁ xs₂)) .nil
  | some m =>
    have hc := mapSpecBlocks_wf (fun v xs₁ xs₂ =>
      hb _ _ _ (fun _ => List.mem_append_right _)
        (specInsertTupMem_trel m (.imm v) (TRel.toArgTup_mem xs₁ xs₂))) vals
    match keepOrig with
    | false => hc
    | true => .cons (fun xs₁ xs₂ =>
        hb _ _ _ (fun _ => List.mem_append_right _) (TRel.toArgTup_mem xs₁ xs₂)) hc

private theorem rewriteSpecBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} :
    (acts : List BlockSpecAct) → (pbs : SpecPlanB) → {sig : List (List Ty)} →
    (bs₁ : Blocks (Arg V₁) (SpecL L₁) rs sig) → (bs₂ : Blocks (Arg V₂) (SpecL L₂) rs sig) →
    (∀ {ts} (i : Member ts sig) pb (G'' : Ctx V₁ V₂) a₁ a₂,
      (∀ p ∈ G', p ∈ G'') → TRel (ArgRel G'') a₁ a₂ →
      Wf G'' D' (rewriteSpecExpr pb (bs₁.get i a₁)) (rewriteSpecExpr pb (bs₂.get i a₂))) →
    WfB G' D' (rewriteSpecBlocks acts pbs bs₁) (rewriteSpecBlocks acts pbs bs₂)
  | _, _, [], .nil, .nil, _ | [], _, _ :: _, .cons _ _, .cons _ _, _
  | _ :: _, .nil, _ :: _, .cons _ _, .cons _ _, _ => by
    simp only [rewriteSpecBlocks]; exact mkSpecHltBlocks_wf _
  | a :: acts, .cons pb pbs, ts :: _, .cons b₁ tl₁, .cons b₂ tl₂, h => by
    have htl := rewriteSpecBlocks_wf acts pbs tl₁ tl₂ (fun i => h (.there i))
    unfold rewriteSpecBlocks; refine specBlocksAppend_wf ?_ htl
    cases a with
    | keep =>
      exact .cons (fun xs₁ xs₂ =>
        h .here pb _ _ _ (fun _ => List.mem_append_right _) (TRel.toArgTup_mem xs₁ xs₂)) .nil
    | spec p ty vals keepOrig =>
      exact mkSpecCurBlocks_wf ty vals keepOrig (fun a₁ => rewriteSpecExpr pb (b₁ a₁))
        (fun a₂ => rewriteSpecExpr pb (b₂ a₂)) (fun G'' a₁ a₂ hGsub ha =>
          h .here pb G'' a₁ a₂ hGsub ha) (specMember? p ty ts)

theorem rewriteSpecExpr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (Arg V₁) (Arg V₂)} {D : Ctx (SpecL L₁) (SpecL L₂)}
    {e₁ : Expr (Arg V₁) (SpecL L₁) rs} {e₂ : Expr (Arg V₂) (SpecL L₂) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (p : SpecPlan) {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂},
      (∀ p ∈ G, ArgRel G' p.1 p.2.1 p.2.2) → SpecDRel D' D →
      Wf G' D' (rewriteSpecExpr p e₁) (rewriteSpecExpr p e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro p G' D' hG hD
    cases p with
    | node1 pk =>
      cases hop with
      | mk code hargs =>
        have hfa := TRel.flattenArgs hG hargs
        have hel := evalSpecLet?_rel code hfa
        dsimp only [rewriteSpecExpr]
        rcases hel with ⟨he₁, he₂⟩ | ⟨o₁, o₂, he₁, he₂, ho⟩
        · rw [he₁, he₂]
          exact .let_ (.mk code hfa) fun xs₁ xs₂ =>
            ih (toArgTup xs₁) (toArgTup xs₂) pk
              (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
              (fun p hp => (hD p hp).weaken fun _ => id)
        · rw [he₁, he₂]
          exact ih o₁ o₂ pk (ctx_argRel_append_same (mem_zip_argRel ho) hG) hD
    | _ => exact .hlt
  | roAddr sym _ ih =>
    intro p G' D' hG hD
    cases p with
    | node1 pk =>
      exact .roAddr sym fun v₁ v₂ =>
        ih (.var v₁) (.var v₂) pk (ctx_argRel_cons_var hG v₁ v₂) hD
    | _ => exact .hlt
  | fnAddr sym _ ih =>
    intro p G' D' hG hD
    cases p with
    | node1 pk =>
      exact .fnAddr sym fun v₁ v₂ =>
        ih (.var v₁) (.var v₂) pk (ctx_argRel_cons_var hG v₁ v₂) hD
    | _ => exact .hlt
  | load t ha _ ih =>
    intro p G' D' hG hD
    cases p with
    | node1 pk =>
      exact .load t (ArgRel.flattenArg hG ha) fun v₁ v₂ =>
        ih (.var v₁) (.var v₂) pk (ctx_argRel_cons_var hG v₁ v₂) hD
    | _ => exact .hlt
  | store hv ha _ ih =>
    intro p G' D' hG hD
    cases p with
    | node1 pk =>
      exact .store (ArgRel.flattenArg hG hv) (ArgRel.flattenArg hG ha) (ih pk hG hD)
    | _ => exact .hlt
  | call f hargs _ ih =>
    intro p G' D' hG hD
    cases p with
    | node1 pk =>
      exact .call f (TRel.flattenArgs hG hargs) fun xs₁ xs₂ =>
        ih (toArgTup xs₁) (toArgTup xs₂) pk
          (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
          (fun p hp => (hD p hp).weaken fun _ => id)
    | _ => exact .hlt
  | callTable tbl hidx hargs _ ih =>
    intro p G' D' hG hD
    cases p with
    | node1 pk =>
      exact .callTable tbl (ArgRel.flattenArg hG hidx) (TRel.flattenArgs hG hargs) fun xs₁ xs₂ =>
        ih (toArgTup xs₁) (toArgTup xs₂) pk
          (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
          (fun p hp => (hD p hp).weaken fun _ => id)
    | _ => exact .hlt
  | callInd hfn hargs _ ih =>
    intro p G' D' hG hD
    cases p with
    | node1 pk =>
      exact .callInd (ArgRel.flattenArg hG hfn) (TRel.flattenArgs hG hargs) fun xs₁ xs₂ =>
        ih (toArgTup xs₁) (toArgTup xs₂) pk
          (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
          (fun p hp => (hD p hp).weaken fun _ => id)
    | _ => exact .hlt
  | stackalloc size align _ _ ihb ihk =>
    intro p G' D' hG hD
    cases p with
    | node2 pb pk =>
      refine .stackalloc size align (fun p₁ p₂ d₁ d₂ => ?_) (fun xs₁ xs₂ => ?_)
      · exact ihb (.var p₁) (.var p₂) (.keep d₁) (.keep d₂) pb
          (ctx_argRel_cons_var hG p₁ p₂)
          (fun q hq => by
            cases hq with | head => exact .keep List.mem_cons_self | tail _ h' => exact nomatch h')
      · exact ihk (toArgTup xs₁) (toArgTup xs₂) pk
          (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
          (fun p hp => (hD p hp).weaken fun _ => id)
    | _ => exact .hlt
  | jnz hc _ _ iht ihe =>
    intro p G' D' hG hD
    cases p with
    | node2 pt pe =>
      dsimp only [rewriteSpecExpr]
      cases hc with
      | var hm =>
        rename_i x₁ x₂
        have hfl := hG _ hm; clear hm
        cases ex₁ : x₁ <;> cases ex₂ : x₂ <;> rw [ex₁, ex₂] at hfl
        · cases hfl with | var hm' => exact .jnz (.var hm') (iht pt hG hD) (ihe pe hG hD)
        · cases hfl
        · cases hfl
        · cases hfl with
          | imm => rename_i b; cases b <;> first | exact ihe pe hG hD | exact iht pt hG hD
      | imm b => cases b <;> first | exact ihe pe hG hD | exact iht pt hG hD
    | _ => exact .hlt
  | jump hj hargs =>
    intro p G' D' hG hD
    cases p with | leaf => exact (hD _ hj).emit_wf (TRel.flattenArgs hG hargs) | _ => exact .hlt
  | ret hvs =>
    intro p G' _ hG _; cases p with | leaf => exact .ret (TRel.flattenArgs hG hvs) | _ => exact .hlt
  | exit f hargs =>
    intro p G' _ hG _
    cases p with | leaf => exact .exit f (TRel.flattenArgs hG hargs) | _ => exact .hlt
  | hlt => intro p _ _ _ _; cases p <;> exact .hlt
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro p G' D' hG hD
    cases p with
    | group acts pbs pk =>
      refine .group (sig := specGroupSig acts sig) (fun Js₁ Js₂ => ?_) (fun Js₁ Js₂ => ?_) <;>
        (let ls₁ := buildSpecLabels acts sig Js₁; let ls₂ := buildSpecLabels acts sig Js₂
         let D'_new := Tup.zip Js₁ Js₂ ++ D'
         have hD' : SpecDRel D'_new (Tup.zip ls₁ ls₂ ++ _) := fun p hp =>
           (List.mem_append.1 hp).elim
             (buildSpecLabels_rel acts sig Js₁ Js₂ (fun _ => List.mem_append_left _) p)
             (fun hp' => (hD p hp').weaken fun _ => List.mem_append_right _))
      · exact rewriteSpecBlocks_wf acts pbs (b₁ ls₁) (b₂ ls₂)
          fun i pb G'' a₁ a₂ hGsub ha =>
            ihb ls₁ ls₂ i a₁ a₂ pb (ctx_argRel_append_same (mem_zip_argRel ha) fun p hp =>
              (hG p hp).weaken hGsub) hD'
      · exact ihk ls₁ ls₂ pk hG hD'
    | _ => exact .hlt


end TailDupImpl

end LeanQbe.T
