module

public import LeanQbe.T.TailDupLemmas1
public import LeanQbe.T.TailDupLemmas2
public import LeanQbe.T.TailDupLemmas3
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas

/-!
# `TailDup` Soundness Part 4: `constSpec` WP/`callsOk` & Top-Level Combiners
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace TailDupImpl

open TailDup

/-! ### Validation simulation, `rewriteSpecExpr_wp`, and `rewriteSpecExpr_callsOk` -/

private def ArgShapeEq {V₁ V₂ : Ty → Type} {t : Ty} (a₁ : Arg V₁ t) (a₂ : Arg V₂ t) : Prop :=
  a₁.imm? = a₂.imm?

private theorem ArgShapeEq.flattenArg {V₁ V₂ : Ty → Type} {G : Ctx (Arg V₁) (Arg V₂)}
    (hG : ∀ p ∈ G, ArgShapeEq p.2.1 p.2.2) {t : Ty}
    {a₁ : Arg (Arg V₁) t} {a₂ : Arg (Arg V₂) t} (ha : ArgRel G t a₁ a₂) :
    ArgShapeEq (LeanQbe.T.flattenArg a₁) (LeanQbe.T.flattenArg a₂) := by
  cases ha with
  | var hm => exact hG _ hm
  | imm _ => rfl

private theorem trel_flattenArgs_shape {V₁ V₂ : Ty → Type} {G : Ctx (Arg V₁) (Arg V₂)}
    (hG : ∀ p ∈ G, ArgShapeEq p.2.1 p.2.2) {ts : List Ty}
    {a₁ : Tup (Arg (Arg V₁)) ts} {a₂ : Tup (Arg (Arg V₂)) ts} (ha : TRel (ArgRel G) a₁ a₂) :
    TRel (fun _ => ArgShapeEq) (flattenArgs a₁) (flattenArgs a₂) :=
  TRel.tupMapArg_rel (fun _ => flattenArg) (fun _ => flattenArg)
    (fun h => ArgShapeEq.flattenArg hG h) ha

private theorem toArgTup_shape_trel {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → (xs₁ : Tup V₁ ts) → (xs₂ : Tup V₂ ts) →
    TRel (fun _ => ArgShapeEq) (toArgTup xs₁) (toArgTup xs₂)
  | [], (), () => .nil
  | _ :: _, (_, xs₁), (_, xs₂) => .cons rfl (toArgTup_shape_trel xs₁ xs₂)

private theorem trel_mem_zip_argShape {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → {a₁ : Tup (Arg V₁) ts} → {a₂ : Tup (Arg V₂) ts} →
    TRel (fun _ => ArgShapeEq) a₁ a₂ → ∀ p ∈ Tup.zip a₁ a₂, ArgShapeEq p.2.1 p.2.2
  | [], (), (), .nil, _, hp => nomatch hp
  | _ :: _, (_, _), (_, _), .cons h hs, _, hp => by
    cases hp with | head => exact h | tail _ hp => exact trel_mem_zip_argShape hs _ hp

private theorem specInsertTupMem_vals {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (a : Arg Val u) →
    (xs : Tup (Arg Val) (specEraseMem m)) →
    vals (specInsertTupMem m a xs) = specInsertTupMem m a.val (vals xs)
  | _ :: _, .here, _, _ => rfl
  | _ :: _, .there m, a, xs => Prod.ext rfl (specInsertTupMem_vals m a xs.2)

private inductive SpecLShape {L₁ L₂ : List Ty → Type} :
    {ts : List Ty} → SpecL L₁ ts → SpecL L₂ ts → Prop
  | keep {ts : List Ty} (l₁ : L₁ ts) (l₂ : L₂ ts) : SpecLShape (.keep l₁) (.keep l₂)
  | spec {ts : List Ty} {ty : Ty} (m : Member ty ts)
      {o₁ : Option (L₁ ts)} {o₂ : Option (L₂ ts)}
      {cl₁ : List (Val ty × L₁ (specEraseMem m))}
      {cl₂ : List (Val ty × L₂ (specEraseMem m))} :
      o₁.isSome = o₂.isSome → cl₁.map Prod.fst = cl₂.map Prod.fst →
      SpecLShape (.spec m o₁ cl₁) (.spec m o₂ cl₂)

private theorem SpecLShape.canEmit_eq {W₁ W₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {ts : List Ty} {l₁ : SpecL L₁ ts} {l₂ : SpecL L₂ ts} (hl : SpecLShape l₁ l₂)
    {a₁ : Tup (Arg W₁) ts} {a₂ : Tup (Arg W₂) ts}
    (ha : TRel (fun _ => ArgShapeEq) a₁ a₂) : l₁.canEmit a₁ = l₂.canEmit a₂ := by
  cases hl with
  | keep => rfl
  | spec m ho hcl =>
    rename_i ty o₁ o₂ cl₁ cl₂
    have hmem := specGetTupMem_trel m ha
    dsimp only [SpecL.canEmit]
    cases e₁ : specGetTupMem m a₁ <;> cases e₂ : specGetTupMem m a₂ <;>
      rw [e₁, e₂] at hmem <;> simp only [ArgShapeEq, Arg.imm?] at hmem
    · exact ho
    · cases hmem
    · cases hmem
    · rename_i c₁ c₂
      cases hmem
      have hany : List.any cl₁ (fun p => p.1 == c₁) = List.any cl₂ (fun p => p.1 == c₁) := by
        clear e₁ e₂ ho ha
        induction cl₁ generalizing cl₂ with
        | nil => cases cl₂ <;> simp_all
        | cons x xs ih =>
          cases cl₂ with
          | nil => cases hcl
          | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at hcl
            simp only [List.any_cons, hcl.1, ih hcl.2]
      dsimp only
      rw [hany, ho]

private theorem pairValsLabels_fst {L : List Ty → Type} {ty : Ty} {ts' : List Ty} :
    (vals : List (Val ty)) → (ls : Tup L (vals.map (fun _ => ts'))) →
    (pairValsLabels vals ls).map Prod.fst = vals
  | [], () => rfl
  | v :: vs, (_, ls) => congrArg (v :: ·) (pairValsLabels_fst vs ls)

private theorem pairValsLabels_fst_mem {L : List Ty → Type} {ty : Ty} {ts' : List Ty} :
    (vals : List (Val ty)) → (ls : Tup L (vals.map (fun _ => ts'))) →
    {v : Val ty} → {lc : L ts'} → (v, lc) ∈ pairValsLabels vals ls → v ∈ vals
  | [], (), _, _, hp => nomatch hp
  | _ :: vs, (_, ls), _, _, hp => by
    cases hp with
    | head => exact List.mem_cons_self
    | tail _ hp' => exact List.mem_cons_of_mem _ (pairValsLabels_fst_mem vs ls hp')

private theorem splitOptSpecLabel_isSome {L₁ L₂ : List Ty → Type} {ts : List Ty} (b : Bool)
    {rest : List (List Ty)}
    (Js₁ : Tup L₁ ((if b then [ts] else []) ++ rest))
    (Js₂ : Tup L₂ ((if b then [ts] else []) ++ rest)) :
    (splitOptSpecLabel b Js₁).1.isSome = (splitOptSpecLabel b Js₂).1.isSome := by
  cases b <;> rfl

private theorem mkSpecMemberLabel_shape {L₁ L₂ : List Ty → Type}
    {ts : List Ty} (ty : Ty) (vals : List (Val ty)) (keepOrig : Bool)
    (sp : Option (Member ty ts))
    (js₁ : Tup L₁ (specMemberSig ts ty vals keepOrig sp))
    (js₂ : Tup L₂ (specMemberSig ts ty vals keepOrig sp)) :
    SpecLShape (mkSpecMemberLabel ts ty vals keepOrig sp js₁)
               (mkSpecMemberLabel ts ty vals keepOrig sp js₂) := by
  cases sp with
  | none => exact .keep _ _
  | some m =>
    dsimp only [mkSpecMemberLabel]
    exact .spec m (splitOptSpecLabel_isSome keepOrig _ _)
      ((pairValsLabels_fst vals _).trans (pairValsLabels_fst vals _).symm)

private theorem buildSpecLabels_shape {L₁ L₂ : List Ty → Type} :
    (acts : List BlockSpecAct) → (sig : List (List Ty)) →
    (Js₁ : Tup L₁ (specGroupSig acts sig)) → (Js₂ : Tup L₂ (specGroupSig acts sig)) →
    ∀ p ∈ Tup.zip (buildSpecLabels acts sig Js₁) (buildSpecLabels acts sig Js₂),
      SpecLShape p.2.1 p.2.2
  | _, [], (), (), _, hp => nomatch hp
  | [], _ :: sig, (_, js₁), (_, js₂), p, hp => by
    dsimp only [buildSpecLabels, Tup.zip] at hp
    cases hp with
    | head => exact .keep _ _
    | tail _ hp' => exact buildSpecLabels_shape [] sig js₁ js₂ p hp'
  | a :: acts, ts :: sig, Js₁, Js₂, p, hp => by
    dsimp only [buildSpecLabels, Tup.zip] at hp
    cases hp with
    | head =>
      cases a with
      | keep => exact .keep _ _
      | spec paramIdx ty vals keepOrig =>
        exact mkSpecMemberLabel_shape ty vals keepOrig (specMember? paramIdx ty ts) _ _
    | tail _ hp' => exact buildSpecLabels_shape acts sig _ _ p hp'

private def specTargetPred {ts : List Ty} (l : SpecL Cont ts) (xs : Tup Val ts) (m : Mem 64) :
    Prop :=
  match l with
  | .keep J => J xs m
  | .spec mem orig? clones =>
    (match orig? with | some Jo => Jo xs m | none => True) ∧
    (∀ v lc, (v, lc) ∈ clones → specGetTupMem mem xs = v → lc (specDropTupMem mem xs) m)

private def SpecTargetWpD (D : Ctx (SpecL Cont) Cont) : Prop :=
  ∀ p ∈ D, ∀ xs m, p.2.2 xs m → specTargetPred p.2.1 xs m

private theorem tup_zip_map_specTargetPred :
    {s : List (List Ty)} → (ls : Tup (SpecL Cont) s) →
    ∀ p ∈ Tup.zip ls (Tup.map (fun _ l xs m => specTargetPred l xs m) ls),
      ∀ xs m, p.2.2 xs m → specTargetPred p.2.1 xs m
  | [], (), _, hp => nomatch hp
  | _ :: _, (_, ls), _, hp => by
    cases hp with
    | head => exact fun _ _ h => h
    | tail _ hp' => exact tup_zip_map_specTargetPred ls _ hp'

private theorem clones_find?_some {ty : Ty} {ts' : List Ty} {c : Val ty} :
    (cl : List (Val ty × Cont ts')) → {p : Val ty × Cont ts'} →
    cl.find? (fun q => q.1 == c) = some p → p ∈ cl ∧ p.1 = c
  | [], _, h => by simp at h
  | x :: xs, p, h => by
    dsimp only [List.find?] at h
    cases hx : x.1 == c <;> rw [hx] at h
    · obtain ⟨hm, heq⟩ := clones_find?_some xs h
      exact ⟨List.mem_cons_of_mem _ hm, heq⟩
    · simp at h; subst h; exact ⟨List.mem_cons_self, beq_iff_eq.mp hx⟩

private theorem clones_find?_none {ty : Ty} {ts' : List Ty} {c : Val ty} :
    (cl : List (Val ty × Cont ts')) →
    cl.find? (fun q => q.1 == c) = none → List.any cl (fun q => q.1 == c) = false
  | [], _ => rfl
  | x :: xs, h => by
    dsimp only [List.find?] at h
    cases hx : x.1 == c <;> rw [hx] at h
    · dsimp only [List.any]; rw [hx, Bool.false_or]; exact clones_find?_none xs h
    · cases h

private theorem specL_emit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {ts : List Ty}
    {l : SpecL Cont ts} {args : Tup (Arg Val) ts} {xs : Tup Val ts} {m : Mem 64}
    (hpred : specTargetPred l xs m) (hvals : vals args = xs) (hcan : l.canEmit args = true) :
    wp Γ Q X (l.emit args) m := by
  cases l with
  | keep J =>
    dsimp only [SpecL.emit, wp]
    rw [hvals]
    exact hpred
  | spec mem orig? clones =>
    dsimp only [SpecL.emit, SpecL.canEmit] at hcan ⊢
    rcases hpred with ⟨hO, hC⟩
    cases he : specGetTupMem mem args with
    | var v =>
      rw [he] at hcan
      dsimp only at hcan
      cases ho : orig? with
      | none => rw [ho] at hcan; cases hcan
      | some Jo => rw [ho] at hO; dsimp only [wp]; rw [hvals]; exact hO
    | imm c =>
      rw [he] at hcan
      dsimp only at hcan
      cases hf : clones.find? (fun p => p.1 == c) with
      | some p =>
        obtain ⟨hmem, hvc⟩ := clones_find?_some clones hf
        have hget : specGetTupMem mem xs = p.1 := by
          rw [← hvals, ← specGetTupMem_vals mem args, he]; exact hvc.symm
        dsimp only; rw [hf]; dsimp only [wp]
        rw [specDropTupMem_vals mem args, hvals]
        exact hC p.1 p.2 hmem hget
      | none =>
        have hany := clones_find?_none clones hf
        rw [hany, Bool.false_or] at hcan
        cases ho : orig? with
        | none => rw [ho] at hcan; cases hcan
        | some Jo => rw [ho] at hO; dsimp only; rw [hf]; dsimp only [wp]; rw [hvals]; exact hO

private theorem specBlocksAppend_closed (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (s₁ s₂ : List (List Ty)) → (bs₁ : Blocks Val Cont rs s₁) → (bs₂ : Blocks Val Cont rs s₂) →
    (Js : Tup Cont (s₁ ++ s₂)) →
    Closed Γ Q X (specBlocksAppend bs₁ bs₂) Js →
    Closed Γ Q X bs₁ (splitSpecLabelTup s₁ s₂ Js).1 ∧
    Closed Γ Q X bs₂ (splitSpecLabelTup s₁ s₂ Js).2
  | [], _, .nil, _, _, hcl => ⟨trivial, hcl⟩
  | _ :: s₁, s₂, .cons _ bs₁, bs₂, (_, Js), hcl =>
    have hrest := specBlocksAppend_closed Γ Q X s₁ s₂ bs₁ bs₂ Js hcl.2
    ⟨⟨hcl.1, hrest.1⟩, hrest.2⟩

private theorem mapSpecBlocks_closed (Γ : Env) {rs ts' : List Ty} {ty : Ty} (Q : Post rs)
    (X : XPost) : (vals : List (Val ty)) → (f : Val ty → Tup Val ts' → Expr Val Cont rs) →
    (js : Tup Cont (vals.map (fun _ => ts'))) → Closed Γ Q X (mapSpecBlocks vals f) js →
    ∀ v lc, (v, lc) ∈ pairValsLabels vals js → ∀ xs m, wp Γ Q X (f v xs) m → lc xs m
  | [], _, (), _, _, _, hp, _, _, _ => nomatch hp
  | _ :: vs, f, (_, ls), hcl, v, lc, hp, xs, m, hw => by
    cases hp with
    | head => exact hcl.1 xs m hw
    | tail _ hp' => exact mapSpecBlocks_closed Γ Q X vs f ls hcl.2 v lc hp' xs m hw

private theorem specTargetPred_mkSpec (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (ty : Ty) (cvals : List (Val ty)) (keepOrig : Bool) (pb : SpecPlan)
    (bk : Tup (Arg UnitV) ts → Expr (Arg UnitV) SpecValidL rs)
    (b₁ : Tup (Arg Val) ts → Expr (Arg Val) (SpecL Cont) rs)
    (b₂ : Tup Val ts → Expr Val Cont rs)
    (ih : ∀ a₁ a₂ xs, TRel (fun _ => ArgShapeEq) a₁ a₂ → vals a₂ = xs →
      validateSpecPlan pb (bk a₁) = true →
      ∀ m, wp Γ Q X (b₂ xs) m → wp Γ Q X (rewriteSpecExpr pb (b₁ a₂)) m) :
    (sp : Option (Member ty ts)) → (Js : Tup Cont (specMemberSig ts ty cvals keepOrig sp)) →
    (sp = none → validateSpecPlan pb (bk (toArgTup (Tup.units ts))) = true) →
    (∀ mem, sp = some mem →
      (!keepOrig || validateSpecPlan pb (bk (toArgTup (Tup.units ts)))) = true ∧
      ∀ v ∈ cvals, validateSpecPlan pb
        (bk (specInsertTupMem mem (.imm v) (toArgTup (Tup.units (specEraseMem mem))))) = true) →
    Closed Γ Q X (mkSpecCurBlocks keepOrig cvals (fun xs => rewriteSpecExpr pb (b₁ (toArgTup xs)))
        (fun m v xs => rewriteSpecExpr pb (b₁ (specInsertTupMem m (.imm v) (toArgTup xs)))) sp)
      Js →
    ∀ xs m, wp Γ Q X (b₂ xs) m →
      specTargetPred (mkSpecMemberLabel ts ty cvals keepOrig sp Js) xs m
  | none, (J, ()), hnone, _, hcl, xs, m, hw =>
    hcl.1 xs m (ih _ _ xs (toArgTup_shape_trel _ _) (toArgTup_vals xs) (hnone rfl) m hw)
  | some mem, Js, _, hsome, hcl, xs, m, hw => by
    obtain ⟨hko, hvall⟩ := hsome mem rfl
    have hclones : ∀ hc xs' m',
        Closed Γ Q X (mapSpecBlocks cvals fun v xs =>
          rewriteSpecExpr pb (b₁ (specInsertTupMem mem (.imm v) (toArgTup xs)))) hc →
        ∀ v lc, (v, lc) ∈ pairValsLabels cvals hc →
        specGetTupMem mem xs' = v → wp Γ Q X (b₂ xs') m' →
        lc (specDropTupMem mem xs') m' := by
      intro hc xs' m' hcm v lc hmem hget hw'
      have hvals_ins :
          vals (specInsertTupMem mem (.imm v) (toArgTup (specDropTupMem mem xs'))) = xs' := by
        rw [specInsertTupMem_vals, toArgTup_vals]; dsimp only [Arg.val]
        rw [← hget, specInsertTupMem_get_drop]
      have hsh_ins := specInsertTupMem_trel
        (R := fun t (a₁ : Arg UnitV t) (a₂ : Arg Val t) => ArgShapeEq a₁ a₂) mem
        (v₁ := Arg.imm v) (v₂ := Arg.imm v) rfl
        (toArgTup_shape_trel (Tup.units _) (specDropTupMem mem xs'))
      exact mapSpecBlocks_closed Γ Q X cvals _ _ hcm v lc hmem (specDropTupMem mem xs') m'
        (ih _ _ xs' hsh_ins hvals_ins (hvall v (pairValsLabels_fst_mem cvals _ hmem)) m' hw')
    cases keepOrig with
    | false => exact ⟨trivial, fun v lc hmem hget => hclones Js xs m hcl v lc hmem hget hw⟩
    | true =>
      simp only [Bool.not_true, Bool.false_or] at hko
      exact ⟨hcl.1 xs m (ih _ _ xs (toArgTup_shape_trel _ _) (toArgTup_vals xs) hko m hw),
        fun v lc hmem hget => hclones Js.2 xs m hcl.2 v lc hmem hget hw⟩

private theorem specTargetWpD_build (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (acts : List BlockSpecAct) → (pbs : SpecPlanB) → {sig : List (List Ty)} →
    (bsk : Blocks (Arg UnitV) SpecValidL rs sig) →
    (bs₁ : Blocks (Arg Val) (SpecL Cont) rs sig) → (bs₂ : Blocks Val Cont rs sig) →
    (Js : Tup Cont (specGroupSig acts sig)) →
    validateSpecBlocks acts pbs bsk = true →
    Closed Γ Q X (rewriteSpecBlocks acts pbs bs₁) Js →
    (∀ {ts} (i : Member ts sig) pb (a₁ : Tup (Arg UnitV) ts) (a₂ : Tup (Arg Val) ts) xs,
      TRel (fun _ => ArgShapeEq) a₁ a₂ → vals a₂ = xs →
      validateSpecPlan pb (bsk.get i a₁) = true →
      ∀ m, wp Γ Q X (bs₂.get i xs) m → wp Γ Q X (rewriteSpecExpr pb (bs₁.get i a₂)) m) →
    Closed Γ Q X bs₂
      (Tup.map (fun _ l xs m => specTargetPred l xs m) (buildSpecLabels acts sig Js))
  | _, _, [], .nil, .nil, .nil, _, _, _, _ => trivial
  | [], .nil, _ :: _, .cons _ _, .cons _ _, .cons _ _, _, hval, _, _
  | [], .cons _ _, _ :: _, .cons _ _, .cons _ _, .cons _ _, _, hval, _, _
  | _ :: _, .nil, _ :: _, .cons _ _, .cons _ _, .cons _ _, _, hval, _, _ => by cases hval
  | a :: acts, .cons pb pbs, ts :: _, .cons bk bsk, .cons b₁ bs₁, .cons b₂ bs₂, Js, hval, hcl,
      ih => by
    change _ && validateSpecBlocks acts pbs bsk = true at hval
    simp only [Bool.and_eq_true] at hval; unfold rewriteSpecBlocks at hcl
    have hsp := specBlocksAppend_closed Γ Q X (specActSig ts a) (specGroupSig acts _) _ _ Js hcl
    refine ⟨?_,
      specTargetWpD_build Γ Q X acts pbs bsk bs₁ bs₂ _ hval.2 hsp.2 (fun i => ih (.there i))⟩
    cases a with
    | keep =>
      intro xs m hw
      exact hsp.1.1 xs m
        (ih .here pb _ _ xs (toArgTup_shape_trel _ _) (toArgTup_vals xs) hval.1 m hw)
    | spec p ty vals keepOrig =>
      have hv1 := hval.1; dsimp only at hv1
      exact specTargetPred_mkSpec Γ Q X ty vals keepOrig pb bk b₁ b₂
        (fun a₁ a₂ xs hsh hvs hvp m hw => ih .here pb a₁ a₂ xs hsh hvs hvp m hw)
        (specMember? p ty ts) _ (fun h => by rw [h] at hv1; exact hv1) (fun mem h => by
          rw [h] at hv1; simp only [Bool.and_eq_true, List.all_eq_true] at hv1; exact hv1)
        hsp.1

private theorem rewriteSpecExpr_wp {Γ : Env} {rs : List Ty}
    {G : Ctx (Arg Val) Val} {D : Ctx (SpecL Cont) Cont}
    {e₁ : Expr (Arg Val) (SpecL Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost} {Gk : Ctx (Arg UnitV) (Arg Val)} {Dk : Ctx SpecValidL (SpecL Cont)}
      {ek : Expr (Arg UnitV) SpecValidL rs} (_hwk : Wf Gk Dk ek e₁)
      (plan : SpecPlan) (_hval : validateSpecPlan plan ek = true),
      (∀ p ∈ G, p.2.1.val = p.2.2) →
      (∀ p ∈ Gk, ArgShapeEq p.2.1 p.2.2) →
      (∀ p ∈ Dk, SpecLShape p.2.1 p.2.2) →
      SpecTargetWpD D →
      ∀ m, wp Γ Q X e₂ m → wp Γ Q X (rewriteSpecExpr plan e₁) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m hw2
    rcases hwk.rhs_let with ⟨_, kk, rfl, hopk, hkk⟩
    cases plan with
    | node1 pk =>
      cases hop with
      | mk code hargs =>
        cases hopk with
        | mk code' hargsk =>
          have hsh := trel_flattenArgs_shape hGk hargsk
          have hel := evalSpecLet?_shape_eq code hsh
          dsimp only [validateSpecPlan] at hval
          dsimp only [rewriteSpecExpr]
          rcases hel with ⟨he₁, he₂⟩ | ⟨o₁, o₂, he₁, he₂, ho⟩
          · rw [he₁] at hval; rw [he₂]
            dsimp only [wp, Op.wp] at hw2 ⊢
            rw [flattenArgs_vals hG hargs]
            exact OpCode.wp_mono code _ (fun r =>
              ih (toArgTup r) r (hkk (toArgTup (Tup.units _)) (toArgTup r)) pk hval
                (ctx_val_append (toArgTup_zip_val r) hG)
                (fun p hp => (List.mem_append.1 hp).elim
                  (trel_mem_zip_argShape (toArgTup_shape_trel _ _) p) (hGk p))
                hDk hD m) hw2
          · rw [he₁] at hval; rw [he₂]
            dsimp only [wp, Op.wp] at hw2
            rw [← flattenArgs_vals hG hargs] at hw2
            have hpost := evalSpecLet?_wp code he₂ hw2
            exact ih o₂ (vals o₂) (hkk o₁ o₂) pk hval
              (ctx_val_append (tup_zip_vals_val o₂ (vals o₂) rfl) hG)
              (fun p hp => (List.mem_append.1 hp).elim
                (trel_mem_zip_argShape ho p)
                (hGk p))
              hDk hD m hpost
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | roAddr _ _ _ | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hw2
    exact False.elim hw2
  | load t ha _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m ⟨v, hv, hw2⟩
    rcases hwk.rhs_load with ⟨_, kk, rfl, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validateSpecPlan] at hval
      dsimp only [rewriteSpecExpr, wp]
      rw [flattenArg_val hG ha]
      exact ⟨v, hv, ih (.var v) v (hkk (.var ()) (.var v)) pk hval
        (ctx_val_cons_var hG v)
        (fun p hp => by cases hp with | head => rfl | tail _ hp' => exact hGk p hp')
        hDk hD m hw2⟩
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | store hv ha _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m ⟨hok, hw2⟩
    rcases hwk.rhs_store with ⟨_, _, kk, rfl, _, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validateSpecPlan] at hval
      dsimp only [rewriteSpecExpr, wp]
      rw [flattenArg_val hG hv, flattenArg_val hG ha]
      exact ⟨hok, ih hkk pk hval hG hGk hDk hD _ hw2⟩
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | call f hargs _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m ⟨P, E, hΓ, hP, hE⟩
    rcases hwk.rhs_call with ⟨_, kk, rfl, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validateSpecPlan] at hval
      dsimp only [rewriteSpecExpr, wp]
      rw [flattenArgs_vals hG hargs]
      exact ⟨P, E, hΓ, fun r m' hp =>
        ih (toArgTup r) r (hkk (toArgTup (Tup.units _)) (toArgTup r)) pk hval
          (ctx_val_append (toArgTup_zip_val r) hG)
          (fun p hp' => (List.mem_append.1 hp').elim
            (trel_mem_zip_argShape (toArgTup_shape_trel _ _) p) (hGk p))
          hDk hD m' (hP r m' hp), hE⟩
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | callTable tbl hidx hargs _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m ⟨f, hf, P, E, hΓ, hP, hE⟩
    rcases hwk.rhs_callTable with ⟨_, _, kk, rfl, _, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validateSpecPlan] at hval
      dsimp only [rewriteSpecExpr, wp]
      rw [flattenArg_val hG hidx, flattenArgs_vals hG hargs]
      exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
        ih (toArgTup r) r (hkk (toArgTup (Tup.units _)) (toArgTup r)) pk hval
          (ctx_val_append (toArgTup_zip_val r) hG)
          (fun p hp' => (List.mem_append.1 hp').elim
            (trel_mem_zip_argShape (toArgTup_shape_trel _ _) p) (hGk p))
          hDk hD m' (hP r m' hp), hE⟩
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hw2
    exact False.elim hw2
  | @stackalloc _ _ size align ts _ _ _ k₂ _ _ ihb ihk =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m ⟨hok, hw2⟩
    rcases hwk.rhs_stackalloc with ⟨bodyk, kk, rfl, hbodyk, hkk⟩
    cases plan with
    | node2 pb pk =>
      dsimp only [validateSpecPlan] at hval; simp only [Bool.and_eq_true] at hval
      dsimp only [rewriteSpecExpr, wp]
      refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
      have hdone₂ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₂ res) m') →
          done res m_out :=
        fun res m_out ⟨m', hm', hkr⟩ =>
          hdone res m_out ⟨m', hm',
            ihk (toArgTup res) res (hkk (toArgTup (Tup.units _)) (toArgTup res)) pk hval.2
              (ctx_val_append (toArgTup_zip_val res) hG)
              (fun q hq => (List.mem_append.1 hq).elim
                (trel_mem_zip_argShape (toArgTup_shape_trel _ _) q) (hGk q))
              hDk hD m' hkr⟩
      have hGk_p : ∀ q ∈ (⟨i64, (.var (), .var p)⟩ :: Gk : Ctx (Arg UnitV) (Arg Val)),
          ArgShapeEq q.2.1 q.2.2 := fun q hq => by
        cases hq with | head => rfl | tail _ hq' => exact hGk q hq'
      have hDk_done : ∀ q ∈ ([⟨ts, (.keep () : SpecValidL ts), (.keep done : SpecL Cont ts)⟩] :
          Ctx SpecValidL (SpecL Cont)), SpecLShape q.2.1 q.2.2 := fun q hq => by
        rcases List.mem_singleton.1 hq with rfl; exact .keep (L₁ := fun _ => Unit) () done
      have hD_done : SpecTargetWpD ([⟨ts, .keep done, done⟩] : Ctx (SpecL Cont) Cont) :=
        fun q hq _ _ h => by rcases List.mem_singleton.1 hq with rfl; exact h
      exact ihb (.var p) p (.keep done) done (hbodyk (.var ()) (.var p) (.keep ()) (.keep done))
        pb hval.1 (ctx_val_cons_var hG (t := i64) p) hGk_p hDk_done hD_done m_all
        (hw2 p bs hal hlen m_all hm done hdone₂)
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | jnz hc _ _ iht ihe =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m hw2
    rcases hwk.rhs_jnz with ⟨ck, tk, ek', rfl, hck, htk, hek⟩
    cases plan with
    | node2 pt pe =>
      have hsh := ArgShapeEq.flattenArg hGk hck
      have hcv := flattenArg_val hG hc
      dsimp only [validateSpecPlan] at hval
      dsimp only [rewriteSpecExpr]
      cases e₁' : flattenArg ck <;> cases e₂' : flattenArg _ <;>
        rw [e₁', e₂'] at hsh <;> rw [e₁'] at hval <;> rw [e₂'] at hcv
      · simp only [Bool.and_eq_true] at hval
        dsimp only [wp] at hw2 ⊢
        rw [hcv]
        exact ⟨fun h => iht htk pt hval.1 hG hGk hDk hD m (hw2.1 h),
               fun h => ihe hek pe hval.2 hG hGk hDk hD m (hw2.2 h)⟩
      · cases hsh
      · cases hsh
      · rename_i b₁ b₂
        simp only [ArgShapeEq, Arg.imm?, Option.some.injEq] at hsh
        cases hsh
        cases b₁ with
        | true => exact iht htk pt hval hG hGk hDk hD m (hw2.1 hcv.symm)
        | false => exact ihe hek pe hval hG hGk hDk hD m (hw2.2 hcv.symm)
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | jump hj hargs =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m hw2
    rcases hwk.rhs_jump with ⟨jk, ak, rfl, hjk, hak⟩
    cases plan with
    | leaf =>
      dsimp only [validateSpecPlan] at hval
      dsimp only [rewriteSpecExpr]
      have hsh := trel_flattenArgs_shape hGk hak
      have hlsh := hDk _ hjk
      rw [hlsh.canEmit_eq hsh] at hval
      exact specL_emit_wp (hD _ hj _ m (by rw [flattenArgs_vals hG hargs]; exact hw2)) rfl hval
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | ret hvs =>
    intro Q X Gk Dk ek hwk plan hval hG _ _ _ m hw2
    rcases hwk.rhs_ret with ⟨_, rfl, _⟩
    cases plan with
    | leaf => dsimp only [rewriteSpecExpr, wp] at hw2 ⊢; rwa [flattenArgs_vals hG hvs]
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | exit f hargs =>
    intro Q X Gk Dk ek hwk plan hval hG _ _ _ m hw2
    rcases hwk.rhs_exit with ⟨_, rfl, _⟩
    cases plan with
    | leaf => dsimp only [rewriteSpecExpr, wp] at hw2 ⊢; rwa [flattenArgs_vals hG hargs]
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | hlt =>
    intro Q X Gk Dk ek hwk plan hval _ _ _ _ m hw2
    rcases hwk.rhs_hlt with rfl
    cases plan with | leaf => exact hw2 | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | @group _ D_gr sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro Q X Gk Dk ek hwk plan hval hG hGk hDk hD m hw2
    rcases hwk.rhs_group with ⟨bk, kk, rfl, hbk, hkk⟩
    cases plan with
    | group acts pbs pk =>
      dsimp only [validateSpecPlan] at hval
      simp only [Bool.and_eq_true] at hval
      rcases hval with ⟨hvb, hvk⟩
      dsimp only [rewriteSpecExpr, wp]
      intro Js_out hcl_out
      let lsK := buildSpecLabels acts sig (Tup.units (specGroupSig acts sig))
      let lsV := buildSpecLabels acts sig Js_out
      let Js₂ : Tup Cont sig := Tup.map (fun _ l xs m => specTargetPred l xs m) lsV
      have hDk' : ∀ p ∈ Tup.zip lsK lsV ++ Dk, SpecLShape p.2.1 p.2.2 := fun p hp =>
        (List.mem_append.1 hp).elim (buildSpecLabels_shape acts sig _ _ p) (hDk p)
      have hD' : SpecTargetWpD (Tup.zip lsV Js₂ ++ D_gr) := fun p hp =>
        (List.mem_append.1 hp).elim (tup_zip_map_specTargetPred lsV p) (hD p)
      have hcl₂ : Closed Γ Q X (b₂ Js₂) Js₂ :=
        specTargetWpD_build Γ Q X acts pbs (bk lsK) (b₁ lsV) (b₂ Js₂) Js_out hvb hcl_out
          (fun i pb a₁ a₂ xs hsh hvs hvp m' hw =>
            ihb lsV Js₂ i a₂ xs ((hbk lsK lsV).get i a₁ a₂) pb hvp
              (ctx_val_append (tup_zip_vals_val a₂ xs hvs) hG)
              (fun p hp => (List.mem_append.1 hp).elim
                (trel_mem_zip_argShape hsh p) (hGk p))
              hDk' hD' m' hw)
      exact ihk lsV Js₂ (hkk lsK lsV) pk hvk hG hGk hDk' hD' m (hw2 Js₂ hcl₂)
    | _ => dsimp only [validateSpecPlan] at hval; cases hval

private theorem SpecL.emit_callsOk {allowed : List SigEntry} {exits : List Sym} {rs ts : List Ty}
    (l : SpecL (fun _ => Unit) ts) (args : Tup (Arg UnitV) ts) :
    (l.emit (rs := rs) args).callsOk allowed exits := by
  cases l with
  | keep _ => simp [SpecL.emit, Expr.callsOk]
  | spec m orig? clones =>
    dsimp only [SpecL.emit]
    cases specGetTupMem m args with
    | var _ => cases orig? <;> simp [Expr.callsOk]
    | imm c =>
      dsimp only; split <;> first | simp [Expr.callsOk] | (cases orig? <;> simp [Expr.callsOk])

private theorem specBlocksAppend_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : {s₁ s₂ : List (List Ty)} →
    {bs₁ : Blocks UnitV (fun _ => Unit) rs s₁} → {bs₂ : Blocks UnitV (fun _ => Unit) rs s₂} →
    bs₁.callsOk allowed exits → bs₂.callsOk allowed exits →
    (specBlocksAppend bs₁ bs₂).callsOk allowed exits
  | [], _, .nil, _, _, hbs₂ => hbs₂
  | _ :: _, _, .cons _ _, _, h₁, hbs₂ => ⟨h₁.1, specBlocksAppend_callsOk h₁.2 hbs₂⟩

private theorem mkSpecHltBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (sig : List (List Ty)) →
    (mkSpecHltBlocks (V := UnitV) (L := fun _ => Unit) (rs := rs) sig).callsOk allowed exits
  | [] => trivial
  | _ :: sig => ⟨trivial, mkSpecHltBlocks_callsOk sig⟩

private theorem mapSpecBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs ts' : List Ty} {ty : Ty} {f : Val ty → Tup UnitV ts' → Expr UnitV (fun _ => Unit) rs}
    (hf : ∀ v, (f v (Tup.units ts')).callsOk allowed exits) :
    (vals : List (Val ty)) → (mapSpecBlocks vals f).callsOk allowed exits
  | [] => trivial
  | v :: vs => ⟨hf v, mapSpecBlocks_callsOk hf vs⟩

private theorem mkSpecCurBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs ts : List Ty} (ty : Ty) (vals : List (Val ty)) (keepOrig : Bool)
    (b : Tup (Arg UnitV) ts → Expr UnitV (fun _ => Unit) rs)
    (hb : ∀ a, (b a).callsOk allowed exits) :
    (sp : Option (Member ty ts)) →
    (mkSpecCurBlocks keepOrig vals (fun xs => b (toArgTup xs))
      (fun m v xs => b (specInsertTupMem m (.imm v) (toArgTup xs))) sp).callsOk allowed exits
  | none => ⟨hb _, trivial⟩
  | some _ =>
    have hc := mapSpecBlocks_callsOk (fun _ => hb _) vals
    match keepOrig with | false => hc | true => ⟨hb _, hc⟩

private theorem rewriteSpecBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (acts : List BlockSpecAct) → (pbs : SpecPlanB) → {sig : List (List Ty)} →
    (bs : Blocks (Arg UnitV) (SpecL (fun _ => Unit)) rs sig) →
    (∀ {ts} (i : Member ts sig) pb (a : Tup (Arg UnitV) ts),
      (rewriteSpecExpr pb (bs.get i a)).callsOk allowed exits) →
    (rewriteSpecBlocks acts pbs bs).callsOk allowed exits
  | _, _, [], .nil, _ | [], _, _ :: _, .cons _ _, _
  | _ :: _, .nil, _ :: _, .cons _ _, _ => by
    simp only [rewriteSpecBlocks]; exact mkSpecHltBlocks_callsOk _
  | a :: acts, .cons pb pbs, ts :: _, .cons b bs, h => by
    have htl := rewriteSpecBlocks_callsOk acts pbs bs (fun i => h (.there i))
    unfold rewriteSpecBlocks; refine specBlocksAppend_callsOk ?_ htl
    cases a with
    | keep => exact ⟨h .here pb _, trivial⟩
    | spec p ty vals keepOrig =>
      exact mkSpecCurBlocks_callsOk ty vals keepOrig (fun a => rewriteSpecExpr pb (b a))
        (fun a => h .here pb a) (specMember? p ty ts)

private theorem rewriteSpecExpr_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (Arg UnitV) UnitV} {D : Ctx (SpecL (fun _ => Unit)) (fun _ => Unit)}
    {e₁ : Expr (Arg UnitV) (SpecL (fun _ => Unit)) rs}
    {e₂ : Expr UnitV (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (p : SpecPlan), e₂.callsOk allowed exits →
      (rewriteSpecExpr p e₁).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro p hc
    cases p with
    | node1 pk =>
      cases hop with
      | mk code _ =>
        dsimp only [rewriteSpecExpr]
        cases evalSpecLet? code _ with
        | none => exact ih _ (Tup.units _) pk hc
        | some out => exact ih out (Tup.units _) pk hc
    | _ => trivial
  | roAddr _ _ ih =>
    intro p hc
    cases p with | node1 pk => exact ih (.var ()) () pk hc | _ => trivial
  | fnAddr _ _ ih =>
    intro p hc
    cases p with | node1 pk => exact ih (.var ()) () pk hc | _ => trivial
  | load _ _ _ ih =>
    intro p hc
    cases p with | node1 pk => exact ih (.var ()) () pk hc | _ => trivial
  | store _ _ _ ih =>
    intro p hc
    cases p with | node1 pk => exact ih pk hc | _ => trivial
  | call _ _ _ ih =>
    intro p ⟨hf, hc⟩
    cases p with | node1 pk => exact ⟨hf, ih _ (Tup.units _) pk hc⟩ | _ => trivial
  | callTable _ _ _ _ ih =>
    intro p ⟨hf, hc⟩
    cases p with | node1 pk => exact ⟨hf, ih _ (Tup.units _) pk hc⟩ | _ => trivial
  | callInd _ _ _ ih =>
    intro p hc
    cases p with | node1 pk => exact ih _ (Tup.units _) pk hc | _ => trivial
  | stackalloc _ _ _ _ ihb ihk =>
    intro p ⟨hb, hk⟩
    cases p with
    | node2 pb pk => exact ⟨ihb (.var ()) () (.keep ()) () pb hb, ihk _ (Tup.units _) pk hk⟩
    | _ => trivial
  | jnz _ _ _ iht ihe =>
    intro p ⟨ht, he⟩
    cases p with
    | node2 pt pe =>
      dsimp only [rewriteSpecExpr]
      cases flattenArg _ with
      | var _ => exact ⟨iht pt ht, ihe pe he⟩
      | imm b => cases b with | false => exact ihe pe he | true => exact iht pt ht
    | _ => trivial
  | jump _ _ =>
    intro p _
    cases p with
    | leaf =>
      dsimp only [rewriteSpecExpr]
      exact SpecL.emit_callsOk _ _
    | _ => trivial
  | ret _ => intro p _; cases p <;> trivial
  | exit _ _ => intro p hc; cases p <;> first | trivial | exact hc
  | hlt => intro p _; cases p <;> trivial
  | @group _ _ sig b₁ _ _ _ _ _ ihb ihk =>
    intro p ⟨hcb, hck⟩
    cases p with
    | group acts pbs pk =>
      dsimp only [rewriteSpecExpr, Expr.callsOk]
      exact ⟨rewriteSpecBlocks_callsOk acts pbs _ (fun i pb a =>
          ihb _ (Tup.units sig) i a (Tup.units _) pb (Blocks.callsOk_get hcb i)),
        ihk _ (Tup.units sig) pk hck⟩
    | _ => trivial

end TailDupImpl

/-! ## Top-level soundness theorems (`Func.tailDup_*`, `tailDup_wp`, `Fn.tailDup_*`) -/

open TailDup TailDupImpl

/-- `Func.tailDupWithPlan` preserves relational well-formedness `Func.Wf`. -/
theorem Func.tailDupWithPlan_wf {as rs : List Ty} (plan : DupPlan) {f : Func as rs}
    (hf : f.Wf) : (Func.tailDupWithPlan plan f).Wf := by
  dsimp only [Func.tailDupWithPlan]
  split
  · intro V₁ V₂ L₁ L₂ xs₁ xs₂
    exact rewriteExpr_wf
      (hf (Arg V₁) (Arg V₂) (DupL V₁ L₁ rs) (DupL V₂ L₂ rs) (toArgTup xs₁) (toArgTup xs₂))
      plan (mem_zip_toArgTup xs₁ xs₂) (fun _ hp => nomatch hp)
  · exact hf

/-- `Func.tailDupWithPlan` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
theorem Func.tailDupWithPlan_spec {as rs : List Ty} (plan : DupPlan) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.tailDupWithPlan plan f) xs m Q X := by
  dsimp only [Func.tailDupWithPlan]
  split
  · rename_i hval
    have hwf := hf (Arg Val) Val (DupL Val Cont rs) Cont (toArgTup xs) xs
    have hwk := hf UnitV (Arg Val) BoolL (DupL Val Cont rs) (Tup.units as) (toArgTup xs)
    exact rewriteExpr_wp hwf hwk plan hval (toArgTup_zip_val xs)
      (fun _ hp => by cases hp) (fun _ hp => by cases hp) m h
  · exact h

/-- `Func.tailDupWithPlan` preserves `Expr.callsOk`. -/
theorem Func.tailDupWithPlan_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (plan : DupPlan) {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.tailDupWithPlan plan f) UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.tailDupWithPlan]
  split
  · exact rewriteExpr_callsOk
      (hf (Arg UnitV) UnitV (DupL UnitV (fun _ => Unit) rs) (fun _ => Unit)
        (toArgTup (Tup.units as)) (Tup.units as))
      plan (fun _ hp => nomatch hp) hc
  · exact hc

/-- `Func.tailDupOnce` produces a well-formed function. -/
theorem Func.tailDupOnce_wf {as rs : List Ty} {f : Func as rs} (cfg : TailDupConfig) :
    (Func.tailDupOnce f cfg).1.Wf := by
  dsimp only [Func.tailDupOnce]
  split
  · exact Func.tailDupWithPlan_wf _ (Func.wf_of_denote (reifyFunc f) rfl)
  · exact Func.wf_of_denote (reifyFunc f) rfl

/-- `Func.tailDupOnce` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
theorem Func.tailDupOnce_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : TailDupConfig) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.tailDupOnce f cfg).1 xs m Q X := by
  dsimp only [Func.tailDupOnce]
  split
  · exact Func.tailDupWithPlan_spec _ (Func.wf_of_denote (reifyFunc f) rfl) (Func.renorm_spec hf h)
  · exact Func.renorm_spec hf h

/-- `Func.tailDupOnce` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.tailDupOnce_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) (cfg : TailDupConfig)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.tailDupOnce f cfg).1 UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  have hr : ((denoteFunc (as := as) (reifyFunc f)) UnitV (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
    simpa [denoteFunc, reifyFunc] using
      denote_toTFlat_callsOk
        (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
        as.length 0 (pushTup (Tup.units as) []) [] hc
  dsimp only [Func.tailDupOnce]
  split
  · exact Func.tailDupWithPlan_callsOk _ (Func.wf_of_denote (reifyFunc f) rfl) hr
  · exact hr

/-- `Func.tailDupLoop` preserves `Func.Wf`. -/
theorem Func.tailDupLoop_wf {as rs : List Ty} (cfg : TailDupConfig) :
    (fuel : Nat) → {f : Func as rs} → f.Wf → (Func.tailDupLoop cfg fuel f).Wf
  | 0, _, hf => hf
  | fuel + 1, f, _ => by
    dsimp only [Func.tailDupLoop]
    split
    · exact Func.tailDupLoop_wf cfg fuel (Func.tailDupOnce_wf cfg)
    · exact Func.tailDupOnce_wf cfg

/-- `Func.tailDupLoop` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
theorem Func.tailDupLoop_spec {as rs : List Ty} (cfg : TailDupConfig) :
    (fuel : Nat) → {f : Func as rs} → f.Wf →
    {Γ : Env} → {xs : Tup Val as} → {m : Mem 64} → {Q : Post rs} → {X : XPost} →
    Func.spec Γ f xs m Q X → Func.spec Γ (Func.tailDupLoop cfg fuel f) xs m Q X
  | 0, _, _, _, _, _, _, _, h => h
  | fuel + 1, f, hf, _, _, _, _, _, h => by
    dsimp only [Func.tailDupLoop]
    split
    · exact Func.tailDupLoop_spec cfg fuel (Func.tailDupOnce_wf cfg)
        (Func.tailDupOnce_spec hf cfg h)
    · exact Func.tailDupOnce_spec hf cfg h

/-- `Func.tailDupLoop` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.tailDupLoop_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (cfg : TailDupConfig) :
    (fuel : Nat) → {f : Func as rs} → f.Wf →
    (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits →
    ((Func.tailDupLoop cfg fuel f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits
  | 0, _, _, hc => hc
  | fuel + 1, f, hf, hc => by
    dsimp only [Func.tailDupLoop]
    split
    · exact Func.tailDupLoop_callsOk cfg fuel (Func.tailDupOnce_wf cfg)
        (Func.tailDupOnce_callsOk hf cfg hc)
    · exact Func.tailDupOnce_callsOk hf cfg hc

/-- `Func.constSpecWithPlan` preserves `Func.Wf`. -/
theorem Func.constSpecWithPlan_wf {as rs : List Ty} (plan : SpecPlan) {f : Func as rs}
    (hf : f.Wf) : (Func.constSpecWithPlan plan f).Wf := by
  dsimp only [Func.constSpecWithPlan]; split
  · intro V₁ V₂ L₁ L₂ xs₁ xs₂
    exact rewriteSpecExpr_wf
      (hf (Arg V₁) (Arg V₂) (SpecL L₁) (SpecL L₂) (toArgTup xs₁) (toArgTup xs₂))
      plan (mem_zip_toArgTup xs₁ xs₂) (fun _ hp => nomatch hp)
  · exact hf

/-- `Func.constSpecWithPlan` refines `Func.spec`. -/
theorem Func.constSpecWithPlan_spec {as rs : List Ty} (plan : SpecPlan) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.constSpecWithPlan plan f) xs m Q X := by
  dsimp only [Func.constSpecWithPlan]; split
  · rename_i hval
    exact rewriteSpecExpr_wp (hf (Arg Val) Val (SpecL Cont) Cont (toArgTup xs) xs)
      (hf (Arg UnitV) (Arg Val) SpecValidL (SpecL Cont) (toArgTup (Tup.units as)) (toArgTup xs))
      plan hval (toArgTup_zip_val xs)
        (trel_mem_zip_argShape (toArgTup_shape_trel (Tup.units as) xs))
      (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) m h
  · exact h

/-- `Func.constSpecWithPlan` preserves `Expr.callsOk`. -/
theorem Func.constSpecWithPlan_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (plan : SpecPlan) {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.constSpecWithPlan plan f) UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.constSpecWithPlan]; split
  · exact rewriteSpecExpr_callsOk
      (hf (Arg UnitV) UnitV (SpecL (fun _ => Unit)) (fun _ => Unit)
        (toArgTup (Tup.units as)) (Tup.units as)) plan hc
  · exact hc

/-- `Func.constSpecOnce` produces a well-formed function. -/
theorem Func.constSpecOnce_wf {as rs : List Ty} {f : Func as rs} : (Func.constSpecOnce f).1.Wf := by
  dsimp only [Func.constSpecOnce]; split
  · exact Func.constSpecWithPlan_wf _ (Func.wf_of_denote (reifyFunc f) rfl)
  · exact Func.wf_of_denote (reifyFunc f) rfl

/-- `Func.constSpecOnce` refines `Func.spec` for any well-formed `f`. -/
theorem Func.constSpecOnce_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.constSpecOnce f).1 xs m Q X := by
  dsimp only [Func.constSpecOnce]; split
  · exact Func.constSpecWithPlan_spec _
      (Func.wf_of_denote (reifyFunc f) rfl) (Func.renorm_spec hf h)
  · exact Func.renorm_spec hf h

/-- `Func.constSpecOnce` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.constSpecOnce_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.constSpecOnce f).1 UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  have hr : ((denoteFunc (as := as) (reifyFunc f)) UnitV (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
    simpa [denoteFunc, reifyFunc] using
      denote_toTFlat_callsOk
        (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
        as.length 0 (pushTup (Tup.units as) []) [] hc
  dsimp only [Func.constSpecOnce]; split
  · exact Func.constSpecWithPlan_callsOk _ (Func.wf_of_denote (reifyFunc f) rfl) hr
  · exact hr

/-- `Func.constSpecLoop` preserves `Func.Wf`. -/
theorem Func.constSpecLoop_wf {as rs : List Ty} :
    (fuel : Nat) → {f : Func as rs} → f.Wf → (Func.constSpecLoop fuel f).1.Wf
  | 0, _, hf => hf
  | fuel + 1, _, _ => by
    dsimp only [Func.constSpecLoop]; split
    · exact Func.constSpecLoop_wf fuel Func.constSpecOnce_wf
    · exact Func.constSpecOnce_wf

/-- `Func.constSpecLoop` refines `Func.spec` for any well-formed `f`. -/
theorem Func.constSpecLoop_spec {as rs : List Ty} : (fuel : Nat) → {f : Func as rs} → f.Wf →
    {Γ : Env} → {xs : Tup Val as} → {m : Mem 64} → {Q : Post rs} → {X : XPost} →
    Func.spec Γ f xs m Q X → Func.spec Γ (Func.constSpecLoop fuel f).1 xs m Q X
  | 0, _, _, _, _, _, _, _, h => h
  | fuel + 1, _, hf, _, _, _, _, _, h => by
    dsimp only [Func.constSpecLoop]; split
    · exact Func.constSpecLoop_spec fuel Func.constSpecOnce_wf (Func.constSpecOnce_spec hf h)
    · exact Func.constSpecOnce_spec hf h

/-- `Func.constSpecLoop` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.constSpecLoop_callsOk {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} :
    (fuel : Nat) → {f : Func as rs} → f.Wf →
    (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits →
    ((Func.constSpecLoop fuel f).1 UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits
  | 0, _, _, hc => hc
  | fuel + 1, _, hf, hc => by
    dsimp only [Func.constSpecLoop]; split
    · exact Func.constSpecLoop_callsOk fuel Func.constSpecOnce_wf (Func.constSpecOnce_callsOk hf hc)
    · exact Func.constSpecOnce_callsOk hf hc

/-- `Func.tailDup` preserves `Func.Wf`. -/
theorem Func.tailDup_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : TailDupConfig := {}) : (Func.tailDup f cfg).Wf := by
  unfold Func.tailDup
  have hf1 := Func.tailDupLoop_wf cfg cfg.maxIters hf
  cases cfg.constSpec
  · exact hf1
  · simp only [↓reduceIte]; split
    · exact Func.tailDupOnce_wf cfg
    · exact Func.constSpecLoop_wf cfg.constSpecIters hf1

/-- `Func.tailDup` refines `Func.spec` for any well-formed `f`. -/
theorem Func.tailDup_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : TailDupConfig := {}) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.tailDup f cfg) xs m Q X := by
  unfold Func.tailDup
  have hf1 := Func.tailDupLoop_wf cfg cfg.maxIters hf
  have h1 := Func.tailDupLoop_spec cfg cfg.maxIters hf h
  cases cfg.constSpec
  · exact h1
  · simp only [↓reduceIte]
    have hf2 := Func.constSpecLoop_wf cfg.constSpecIters hf1
    have h2 := Func.constSpecLoop_spec cfg.constSpecIters hf1 h1
    split
    · exact Func.tailDupOnce_spec hf2 cfg h2
    · exact h2

/-- Semantic `Func.wp` preservation alias for `Func.tailDup`. -/
theorem tailDup_wp {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : TailDupConfig := {}) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.wp Γ f xs m Q X) :
    Func.wp Γ (Func.tailDup f cfg) xs m Q X :=
  Func.tailDup_spec hf cfg h

/-- `Func.tailDup` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.tailDup_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) (cfg : TailDupConfig := {})
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.tailDup f cfg) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  unfold Func.tailDup
  have hf1 := Func.tailDupLoop_wf cfg cfg.maxIters hf
  have hc1 := Func.tailDupLoop_callsOk cfg cfg.maxIters hf hc
  cases cfg.constSpec
  · exact hc1
  · simp only [↓reduceIte]
    have hf2 := Func.constSpecLoop_wf cfg.constSpecIters hf1
    have hc2 := Func.constSpecLoop_callsOk cfg.constSpecIters hf1 hc1
    split
    · exact Func.tailDupOnce_callsOk hf2 cfg hc2
    · exact hc2

/-- `Fn.tailDup` preserves `Fn.Wf`. -/
theorem Fn.tailDup_wf {fn : Fn} (hf : fn.Wf) (cfg : TailDupConfig := {}) :
    (fn.tailDup cfg).Wf :=
  Func.tailDup_wf hf cfg

/-- `Fn.tailDup` refines `Func.spec`. -/
theorem Fn.tailDup_spec {fn : Fn} (hf : fn.Wf) (cfg : TailDupConfig := {})
    {Γ : Env} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) :
    Func.spec Γ (fn.tailDup cfg).body xs m Q X :=
  Func.tailDup_spec hf cfg h

/-- `Fn.tailDup` preserves `Fn.callsOk`. -/
theorem Fn.tailDup_callsOk {allowed : List SigEntry} {exits : List Sym}
    {fn : Fn} (hf : fn.Wf) (cfg : TailDupConfig := {})
    (hc : fn.callsOk allowed exits) :
    (fn.tailDup cfg).callsOk allowed exits :=
  Func.tailDup_callsOk hf cfg hc

end LeanQbe.T
