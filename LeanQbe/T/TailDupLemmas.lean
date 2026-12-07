module

public import LeanQbe.T.TailDup
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.Module
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas
public import LeanQbe.T.FlatLemmas

/-!
# Soundness Proofs for `LeanQbe.T.TailDup`

Proves relational well-formedness (`*_wf`), weakest-precondition semantics preservation (`*_spec`
and `tailDup_wp`), and call/exit well-scopedness (`*_callsOk`) for:

* `Func.tailDupWithPlan`: verified linear PHOAS validator (`validatePlan`) + single-pass
  duplication rewriter (`rewriteExpr`).
* `Func.tailDupOnce` / `Func.tailDupLoop` / `Func.tailDup` / `Fn.tailDup`: bounded-iteration
  small join/tail block duplication on closed `Func` and `Fn`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace TailDupImpl

open TailDup

/-! ## Relational well-formedness (`DupLRel`, `DupDRel`, `rewriteExpr_wf`) -/

/-- Relational invariant pairing two `DupL` labels across target contexts `(G', D')`. -/
inductive DupLRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂) :
    {ts : List Ty} → DupL V₁ L₁ rs ts → DupL V₂ L₂ rs ts → Prop
  | keep {ts : List Ty} {l₁ : L₁ ts} {l₂ : L₂ ts} :
      ⟨ts, l₁, l₂⟩ ∈ D' → DupLRel G' D' (.keep l₁) (.keep l₂)
  | dead {ts : List Ty} :
      DupLRel G' D' (ts := ts) .dead .dead
  | dup {ts : List Ty}
      {b₁ : Tup (Arg V₁) ts → Expr V₁ L₁ rs}
      {b₂ : Tup (Arg V₂) ts → Expr V₂ L₂ rs} :
      (∀ {G'' D''}, (∀ p ∈ G', p ∈ G'') → (∀ p ∈ D', p ∈ D'') →
        ∀ (a₁ : Tup (Arg V₁) ts) (a₂ : Tup (Arg V₂) ts),
          TRel (ArgRel G'') a₁ a₂ → Wf G'' D'' (b₁ a₁) (b₂ a₂)) →
      DupLRel G' D' (.dup b₁) (.dup b₂)

theorem DupLRel.weaken {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G₁ G₂ : Ctx V₁ V₂} {D₁ D₂ : Ctx L₁ L₂}
    (hG : ∀ p ∈ G₁, p ∈ G₂) (hD : ∀ p ∈ D₁, p ∈ D₂)
    {ts : List Ty} {l₁ : DupL V₁ L₁ rs ts} {l₂ : DupL V₂ L₂ rs ts} :
    DupLRel G₁ D₁ l₁ l₂ → DupLRel G₂ D₂ l₁ l₂
  | .keep h => .keep (hD _ h)
  | .dead => .dead
  | .dup hb =>
    .dup fun hG' hD' => hb (fun _ hp => hG' _ (hG _ hp)) (fun _ hp => hD' _ (hD _ hp))

def DupDRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂)
    (D : Ctx (DupL V₁ L₁ rs) (DupL V₂ L₂ rs)) : Prop :=
  ∀ p ∈ D, DupLRel G' D' p.2.1 p.2.2

theorem DupDRel.weaken {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G₁ G₂ : Ctx V₁ V₂} {D₁ D₂ : Ctx L₁ L₂}
    {D : Ctx (DupL V₁ L₁ rs) (DupL V₂ L₂ rs)}
    (hG : ∀ p ∈ G₁, p ∈ G₂) (hD : ∀ p ∈ D₁, p ∈ D₂)
    (h : DupDRel G₁ D₁ D) : DupDRel G₂ D₂ D :=
  fun p hp => (h p hp).weaken hG hD

theorem DupDRel.append {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {H D : Ctx (DupL V₁ L₁ rs) (DupL V₂ L₂ rs)}
    (hH : DupDRel G' D' H) (hD : DupDRel G' D' D) : DupDRel G' D' (H ++ D) := fun p hp =>
  (List.mem_append.1 hp).elim (hH p) (hD p)

theorem deadTup_rel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} :
    (sig : List (List Ty)) →
    DupDRel G' D' (Tup.zip (deadTup (V := V₁) (L := L₁) (rs := rs) sig)
      (deadTup (V := V₂) (L := L₂) (rs := rs) sig))
  | [], _, hp => nomatch hp
  | _ :: sig, _, .head _ => .dead
  | _ :: sig, p, .tail _ hp => deadTup_rel sig p hp

theorem expandKeepLabels_rel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} :
    (acts : List DupAct) → (sig : List (List Ty)) →
    (Js₁ : Tup L₁ (filterActsSig acts sig)) → (Js₂ : Tup L₂ (filterActsSig acts sig)) →
    DupDRel G' (Tup.zip Js₁ Js₂ ++ D')
      (Tup.zip (expandKeepLabels (V := V₁) (rs := rs) acts sig Js₁)
        (expandKeepLabels (V := V₂) (rs := rs) acts sig Js₂))
  | _, [], (), (), _, hp => nomatch hp
  | [], _ :: sig, (), (), p, hp => by
    dsimp only [expandKeepLabels, Tup.zip] at hp
    cases hp with
    | head => exact .dead
    | tail _ hp => exact deadTup_rel sig p hp
  | .keep :: acts, _ :: sig, (j₁, js₁), (j₂, js₂), p, hp => by
    dsimp only [expandKeepLabels, Tup.zip] at hp ⊢
    cases hp with
    | head => exact .keep List.mem_cons_self
    | tail _ hp =>
      exact (expandKeepLabels_rel acts sig js₁ js₂ p hp).weaken (fun _ h => h)
        (fun _ h => List.mem_cons_of_mem _ h)
  | .dup :: acts, _ :: sig, js₁, js₂, p, hp => by
    dsimp only [expandKeepLabels, Tup.zip] at hp
    cases hp with
    | head => exact .dead
    | tail _ hp => exact expandKeepLabels_rel acts sig js₁ js₂ p hp
  | .drop :: acts, _ :: sig, js₁, js₂, p, hp => by
    dsimp only [expandKeepLabels, Tup.zip] at hp
    cases hp with
    | head => exact .dead
    | tail _ hp => exact expandKeepLabels_rel acts sig js₁ js₂ p hp

theorem buildDupLabels_rel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    {bs₁ : Blocks (Arg V₁) (DupL V₁ L₁ rs) rs sig} →
    {bs₂ : Blocks (Arg V₂) (DupL V₂ L₂ rs) rs sig} →
    {ls₁ : Tup (DupL V₁ L₁ rs) sig} → {ls₂ : Tup (DupL V₂ L₂ rs) sig} →
    DupDRel G' D' (Tup.zip ls₁ ls₂) →
    (∀ {ts} (i : Member ts sig) (pb : DupPlan) {G'' D''}
      (a₁ : Tup (Arg V₁) ts) (a₂ : Tup (Arg V₂) ts),
      (∀ p ∈ G', p ∈ G'') → (∀ p ∈ D', p ∈ D'') → TRel (ArgRel G'') a₁ a₂ →
      Wf G'' D'' (rewriteExpr pb (bs₁.get i a₁)) (rewriteExpr pb (bs₂.get i a₂))) →
    DupDRel G' D'
      (Tup.zip (buildDupLabels acts pbs bs₁ ls₁) (buildDupLabels acts pbs bs₂ ls₂))
  | _, _, [], .nil, .nil, (), (), _, _, _, hp => nomatch hp
  | [], _, _ :: sig, .cons _ _, .cons _ _, (_, _), (_, _), _, _, p, hp => by
    dsimp only [buildDupLabels, Tup.zip] at hp
    cases hp with
    | head => exact .dead
    | tail _ hp => exact deadTup_rel sig p hp
  | a :: _, .nil, _ :: sig, .cons _ _, .cons _ _, (_, _), (_, _), _, _, p, hp => by
    cases a <;> (
      dsimp only [buildDupLabels, Tup.zip] at hp
      cases hp with
      | head => exact .dead
      | tail _ hp => exact deadTup_rel sig p hp)
  | .dup :: acts, .cons pb pbs, _ :: _, .cons _ _, .cons _ _, (_, ls₁), (_, ls₂),
      hls, hb, p, hp => by
    dsimp only [buildDupLabels, Tup.zip] at hp
    cases hp with
    | head => exact .dup fun hG hD a₁ a₂ ha => hb .here pb a₁ a₂ hG hD ha
    | tail _ hp =>
      exact buildDupLabels_rel acts pbs (fun _ hq => hls _ (List.mem_cons_of_mem _ hq))
        (fun i => hb (.there i)) p hp
  | .keep :: acts, .cons _ pbs, _ :: _, .cons _ _, .cons _ _, (_, ls₁), (_, ls₂),
      hls, hb, p, hp => by
    dsimp only [buildDupLabels, Tup.zip] at hp
    cases hp with
    | head => exact hls _ List.mem_cons_self
    | tail _ hp =>
      exact buildDupLabels_rel acts pbs (fun _ hq => hls _ (List.mem_cons_of_mem _ hq))
        (fun i => hb (.there i)) p hp
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ _, .cons _ _, (_, ls₁), (_, ls₂),
      hls, hb, p, hp => by
    dsimp only [buildDupLabels, Tup.zip] at hp
    cases hp with
    | head => exact .dead
    | tail _ hp =>
      exact buildDupLabels_rel acts pbs (fun _ hq => hls _ (List.mem_cons_of_mem _ hq))
        (fun i => hb (.there i)) p hp

theorem rewriteKeptBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    {bs₁ : Blocks (Arg V₁) (DupL V₁ L₁ rs) rs sig} →
    {bs₂ : Blocks (Arg V₂) (DupL V₂ L₂ rs) rs sig} →
    (∀ {ts} (i : Member ts sig) (pb : DupPlan) (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts),
      Wf (Tup.zip xs₁ xs₂ ++ G') D'
        (rewriteExpr pb (bs₁.get i (toArgTup xs₁)))
        (rewriteExpr pb (bs₂.get i (toArgTup xs₂)))) →
    WfB G' D' (rewriteKeptBlocks acts pbs bs₁) (rewriteKeptBlocks acts pbs bs₂)
  | [], _, [], .nil, .nil, _ => .nil
  | _ :: _, _, [], .nil, .nil, _ => .nil
  | [], _, _ :: _, .cons _ _, .cons _ _, _ => .nil
  | .keep :: acts, .cons pb pbs, _ :: _, .cons _ _, .cons _ _, hb =>
    .cons (fun xs₁ xs₂ => hb .here pb xs₁ xs₂)
      (rewriteKeptBlocks_wf acts pbs fun i => hb (.there i))
  | .dup :: acts, .cons _ pbs, _ :: _, .cons _ _, .cons _ _, hb =>
    rewriteKeptBlocks_wf acts pbs fun i => hb (.there i)
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ _, .cons _ _, hb =>
    rewriteKeptBlocks_wf acts pbs fun i => hb (.there i)
  | .keep :: acts, .nil, _ :: _, .cons _ _, .cons _ _, hb =>
    .cons (fun _ _ => .hlt) (rewriteKeptBlocks_wf acts .nil fun i => hb (.there i))
  | .dup :: acts, .nil, _ :: _, .cons _ _, .cons _ _, hb =>
    rewriteKeptBlocks_wf acts .nil fun i => hb (.there i)
  | .drop :: acts, .nil, _ :: _, .cons _ _, .cons _ _, hb =>
    rewriteKeptBlocks_wf acts .nil fun i => hb (.there i)

/-- `rewriteExpr` preserves `Wf` for every `DupPlan`. -/
theorem rewriteExpr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (Arg V₁) (Arg V₂)} {D : Ctx (DupL V₁ L₁ rs) (DupL V₂ L₂ rs)}
    {e₁ : Expr (Arg V₁) (DupL V₁ L₁ rs) rs} {e₂ : Expr (Arg V₂) (DupL V₂ L₂ rs) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (plan : DupPlan),
      (∀ p ∈ G, ArgRel G' p.1 p.2.1 p.2.2) → DupDRel G' D' D →
      Wf G' D' (rewriteExpr plan e₁) (rewriteExpr plan e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro G' D' plan hG hD
    cases plan with
    | node1 pk =>
      exact .let_ (hop.flattenOp hG) fun xs₁ xs₂ =>
        ih (toArgTup xs₁) (toArgTup xs₂) pk
          (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
          (hD.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))
    | _ => exact .hlt
  | load t ha _ ih =>
    intro G' D' plan hG hD
    cases plan with
    | node1 pk =>
      exact .load t (ha.flattenArg hG) fun v₁ v₂ =>
        ih (.var v₁) (.var v₂) pk
          (ctx_argRel_cons_var hG v₁ v₂)
          (hD.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h))
    | _ => exact .hlt
  | store hv ha _ ih =>
    intro G' D' plan hG hD
    cases plan with
    | node1 pk => exact .store (hv.flattenArg hG) (ha.flattenArg hG) (ih pk hG hD)
    | _ => exact .hlt
  | call f hargs _ ih =>
    intro G' D' plan hG hD
    cases plan with
    | node1 pk =>
      exact .call f (TRel.flattenArgs hG hargs) fun xs₁ xs₂ =>
        ih (toArgTup xs₁) (toArgTup xs₂) pk
          (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
          (hD.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))
    | _ => exact .hlt
  | jnz hc _ _ iht ihe =>
    intro G' D' plan hG hD
    cases plan with
    | node2 pt pe => exact .jnz (hc.flattenArg hG) (iht pt hG hD) (ihe pe hG hD)
    | _ => exact .hlt
  | jump hj hargs =>
    intro G' D' plan hG hD
    cases plan with
    | leaf =>
      have hdj := hD _ hj
      dsimp only at hdj
      cases hdj with
      | keep hj' => exact .jump hj' (TRel.flattenArgs hG hargs)
      | dead => exact .hlt
      | dup hb => exact hb (fun _ h => h) (fun _ h => h) _ _ (TRel.flattenArgs hG hargs)
    | _ => exact .hlt
  | ret hvs =>
    intro G' D' plan hG _
    cases plan with
    | leaf => exact .ret (TRel.flattenArgs hG hvs)
    | _ => exact .hlt
  | exit f hargs =>
    intro G' D' plan hG _
    cases plan with
    | leaf => exact .exit f (TRel.flattenArgs hG hargs)
    | _ => exact .hlt
  | hlt =>
    intro _ _ plan _ _
    cases plan <;> exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro G' D' plan hG hD
    cases plan with
    | group acts pbs pk =>
      dsimp only [rewriteExpr]
      by_cases hkeep : acts.any (· == .keep) = true
      · simp only [hkeep, ↓reduceIte]
        refine .group (fun Js₁ Js₂ => ?_) (fun Js₁ Js₂ => ?_)
        · let lsNo₁ := expandKeepLabels (V := V₁) (rs := rs) acts sig Js₁
          let lsNo₂ := expandKeepLabels (V := V₂) (rs := rs) acts sig Js₂
          have hNo : DupDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsNo₁ lsNo₂) :=
            expandKeepLabels_rel acts sig Js₁ Js₂
          have hDup : DupDRel G' (Tup.zip Js₁ Js₂ ++ D')
              (Tup.zip (buildDupLabels acts pbs (b₁ lsNo₁) lsNo₁)
                (buildDupLabels acts pbs (b₂ lsNo₂) lsNo₂)) :=
            buildDupLabels_rel acts pbs hNo fun {_} i pb {G'' D''} a₁ a₂ hsubG hsubD ha =>
              ihb lsNo₁ lsNo₂ i a₁ a₂ pb
                (ctx_argRel_append_same (mem_zip_argRel ha) fun p hp => (hG p hp).weaken hsubG)
                ((hNo.weaken hsubG hsubD).append
                  (hD.weaken hsubG (fun _ h => hsubD _ (List.mem_append_right _ h))))
          have hD_dup := hDup.append
            (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h))
          exact rewriteKeptBlocks_wf acts pbs fun i pb xs₁ xs₂ =>
            ihb _ _ i (toArgTup xs₁) (toArgTup xs₂) pb
              (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
              (hD_dup.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))
        · let lsNo₁ := expandKeepLabels (V := V₁) (rs := rs) acts sig Js₁
          let lsNo₂ := expandKeepLabels (V := V₂) (rs := rs) acts sig Js₂
          have hNo : DupDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsNo₁ lsNo₂) :=
            expandKeepLabels_rel acts sig Js₁ Js₂
          have hDup : DupDRel G' (Tup.zip Js₁ Js₂ ++ D')
              (Tup.zip (buildDupLabels acts pbs (b₁ lsNo₁) lsNo₁)
                (buildDupLabels acts pbs (b₂ lsNo₂) lsNo₂)) :=
            buildDupLabels_rel acts pbs hNo fun {_} i pb {G'' D''} a₁ a₂ hsubG hsubD ha =>
              ihb lsNo₁ lsNo₂ i a₁ a₂ pb
                (ctx_argRel_append_same (mem_zip_argRel ha) fun p hp => (hG p hp).weaken hsubG)
                ((hNo.weaken hsubG hsubD).append
                  (hD.weaken hsubG (fun _ h => hsubD _ (List.mem_append_right _ h))))
          exact ihk _ _ pk hG
            (hDup.append (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h)))
      · have hno : acts.any (· == .keep) = false := Bool.eq_false_iff.mpr hkeep
        simp only [hno, Bool.false_eq_true, ↓reduceIte]
        have hNo : DupDRel G' D'
            (Tup.zip (deadTup (V := V₁) (L := L₁) (rs := rs) sig)
              (deadTup (V := V₂) (L := L₂) (rs := rs) sig)) := deadTup_rel sig
        have hDup : DupDRel G' D'
            (Tup.zip (buildDupLabels acts pbs (b₁ (deadTup sig)) (deadTup sig))
              (buildDupLabels acts pbs (b₂ (deadTup sig)) (deadTup sig))) :=
          buildDupLabels_rel acts pbs hNo fun {_} i pb {G'' D''} a₁ a₂ hsubG hsubD ha =>
            ihb (deadTup sig) (deadTup sig) i a₁ a₂ pb
              (ctx_argRel_append_same (mem_zip_argRel ha) fun p hp => (hG p hp).weaken hsubG)
              ((hNo.weaken hsubG hsubD).append (hD.weaken hsubG hsubD))
        exact ihk _ _ pk hG (hDup.append hD)
    | _ => exact .hlt

/-! ## Weakest-precondition refinement (`ValidDk`, `DupWpD`, `rewriteExpr_wp`) -/

/-- Whether a `DupL` label is live (not `.dead`). -/
def isLiveDupL {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty} :
    DupL V L rs ts → Bool
  | .keep _ => true
  | .dup _ => true
  | .dead => false

/-- Every `true` label in `Dk` corresponds to a live (non-`.dead`) `DupL` label. -/
def ValidDk {rs : List Ty} (Dk : Ctx BoolL (DupL Val Cont rs)) : Prop :=
  ∀ p ∈ Dk, p.2.1 = true → isLiveDupL p.2.2 = true

theorem ValidDk.append {rs : List Ty} {H Dk : Ctx BoolL (DupL Val Cont rs)}
    (hH : ValidDk H) (hD : ValidDk Dk) : ValidDk (H ++ Dk) := fun p hp =>
  (List.mem_append.1 hp).elim (hH p) (hD p)

/-- Weakest-precondition invariant relating `DupL Val Cont rs` labels to source `Cont`s. -/
def DupWpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (D : Ctx (DupL Val Cont rs) Cont) : Prop :=
  ∀ p ∈ D, match p.2.1 with
    | .keep J => J = p.2.2
    | .dead => True
    | .dup b => ∀ (args : Tup (Arg Val) p.1) (m : Mem 64),
        p.2.2 (vals args) m → wp Γ Q X (b args) m

theorem DupWpD.append {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {H D : Ctx (DupL Val Cont rs) Cont}
    (hH : DupWpD Γ Q X H) (hD : DupWpD Γ Q X D) : DupWpD Γ Q X (H ++ D) := fun p hp =>
  (List.mem_append.1 hp).elim (hH p) (hD p)

private def tupTrue : (sig : List (List Ty)) → Tup Cont sig
  | [] => ()
  | _ :: sig => (fun _ _ => True, tupTrue sig)

private theorem validDk_allFalse_dead {rs : List Ty} :
    (sig : List (List Ty)) →
    ValidDk (Tup.zip (allFalse sig) (deadTup (V := Val) (L := Cont) (rs := rs) sig))
  | [], _, hp, _ => nomatch hp
  | _ :: _, _, .head _, h => by cases h
  | _ :: sig, p, .tail _ hp, h => validDk_allFalse_dead sig p hp h

private theorem dupWpD_dead (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (sig : List (List Ty)) → (Js : Tup Cont sig) →
    DupWpD Γ Q X (Tup.zip (deadTup (V := Val) (L := Cont) (rs := rs) sig) Js)
  | [], (), _, hp => nomatch hp
  | _ :: _, (_, _), _, .head _ => trivial
  | _ :: sig, (_, Js), p, .tail _ hp => dupWpD_dead Γ Q X sig Js p hp

private theorem filterActsSig_eq_nil_of_noKeep :
    (acts : List DupAct) → (sig : List (List Ty)) →
    acts.any (· == .keep) = false → filterActsSig acts sig = []
  | _, [], _ => rfl
  | [], _ :: _, _ => rfl
  | .keep :: _, _ :: _, h => by simp [List.any] at h
  | .dup :: acts, _ :: sig, h => by
    have h' : acts.any (· == .keep) = false := by simpa [List.any] using h
    exact filterActsSig_eq_nil_of_noKeep acts sig h'
  | .drop :: acts, _ :: sig, h => by
    have h' : acts.any (· == .keep) = false := by simpa [List.any] using h
    exact filterActsSig_eq_nil_of_noKeep acts sig h'

private theorem expandKeepLabels_eq_deadTup_of_noKeep {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} :
    (acts : List DupAct) → (sig : List (List Ty)) →
    acts.any (· == .keep) = false →
    (Js : Tup L (filterActsSig acts sig)) →
    expandKeepLabels (V := V) (rs := rs) acts sig Js = deadTup sig
  | _, [], _, () => rfl
  | [], _ :: _, _, () => rfl
  | .keep :: _, _ :: _, h, _ => by simp [List.any] at h
  | .dup :: acts, _ :: sig, h, js => by
    have h' : acts.any (· == .keep) = false := by simpa [List.any] using h
    exact congrArg (_, ·) (expandKeepLabels_eq_deadTup_of_noKeep acts sig h' js)
  | .drop :: acts, _ :: sig, h, js => by
    have h' : acts.any (· == .keep) = false := by simpa [List.any] using h
    exact congrArg (_, ·) (expandKeepLabels_eq_deadTup_of_noKeep acts sig h' js)

private theorem closed_rewriteKeptBlocks_of_noKeep (Γ : Env) {rs : List Ty} (Q : Post rs)
    (X : XPost) :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    (bs : Blocks (Arg Val) (DupL Val Cont rs) rs sig) →
    (hno : acts.any (· == .keep) = false) →
    (Js : Tup Cont (filterActsSig acts sig)) →
    Closed Γ Q X (rewriteKeptBlocks acts pbs bs) Js
  | _, _, [], .nil, _, _ => trivial
  | [], _, _ :: _, .cons _ _, _, _ => trivial
  | .keep :: _, _, _ :: _, .cons _ _, hno, _ => by simp [List.any] at hno
  | .dup :: acts, .cons _ pbs, _ :: _, .cons _ bs, hno, Js => by
    have h' : acts.any (· == .keep) = false := by simpa [List.any] using hno
    exact closed_rewriteKeptBlocks_of_noKeep Γ Q X acts pbs bs h' Js
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ bs, hno, Js => by
    have h' : acts.any (· == .keep) = false := by simpa [List.any] using hno
    exact closed_rewriteKeptBlocks_of_noKeep Γ Q X acts pbs bs h' Js
  | .dup :: acts, .nil, _ :: _, .cons _ bs, hno, Js => by
    have h' : acts.any (· == .keep) = false := by simpa [List.any] using hno
    exact closed_rewriteKeptBlocks_of_noKeep Γ Q X acts .nil bs h' Js
  | .drop :: acts, .nil, _ :: _, .cons _ bs, hno, Js => by
    have h' : acts.any (· == .keep) = false := by simpa [List.any] using hno
    exact closed_rewriteKeptBlocks_of_noKeep Γ Q X acts .nil bs h' Js

/-- Source continuation tuple used for `Closed` in the `.group` case of `rewriteExpr_wp`. -/
private def dupSrcConts (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    Blocks (Arg Val) (DupL Val Cont rs) rs sig →
    Tup Cont (filterActsSig acts sig) → Tup Cont sig
  | _, _, [], .nil, () => ()
  | [], _, _ :: sig, .cons _ _, () => (fun _ _ => True, tupTrue sig)
  | .keep :: acts, .nil, _ :: _, .cons _ bs, (J, Js) =>
    (J, dupSrcConts Γ Q X acts .nil bs Js)
  | .dup :: acts, .nil, _ :: _, .cons _ bs, Js =>
    (fun _ _ => True, dupSrcConts Γ Q X acts .nil bs Js)
  | .drop :: acts, .nil, _ :: _, .cons _ bs, Js =>
    (fun _ _ => True, dupSrcConts Γ Q X acts .nil bs Js)
  | .keep :: acts, .cons _ pbs, _ :: _, .cons _ bs, (J, Js) =>
    (J, dupSrcConts Γ Q X acts pbs bs Js)
  | .dup :: acts, .cons pb pbs, ts :: _, .cons b bs, Js =>
    (fun xs m => ∀ (args : Tup (Arg Val) ts), vals args = xs →
      wp Γ Q X (rewriteExpr pb (b args)) m,
     dupSrcConts Γ Q X acts pbs bs Js)
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ bs, Js =>
    (fun _ _ => True, dupSrcConts Γ Q X acts pbs bs Js)

private theorem validDk_noDup {rs : List Ty} :
    (acts : List DupAct) → (sig : List (List Ty)) → (Js : Tup Cont (filterActsSig acts sig)) →
    ValidDk (Tup.zip (noDupBoolTup acts sig) (expandKeepLabels (V := Val) (rs := rs) acts sig Js))
  | _, [], (), _, hp, _ => nomatch hp
  | [], _ :: sig, (), p, hp, h => by
    dsimp only [noDupBoolTup, expandKeepLabels, Tup.zip] at hp
    cases hp with
    | head => cases h
    | tail _ hp => exact validDk_allFalse_dead sig p hp h
  | .keep :: acts, _ :: sig, (J, Js), p, hp, h => by
    dsimp only [noDupBoolTup, expandKeepLabels, Tup.zip] at hp
    cases hp with
    | head => rfl
    | tail _ hp => exact validDk_noDup acts sig Js p hp h
  | .dup :: acts, _ :: sig, Js, p, hp, h => by
    dsimp only [noDupBoolTup, expandKeepLabels, Tup.zip] at hp
    cases hp with
    | head => cases h
    | tail _ hp => exact validDk_noDup acts sig Js p hp h
  | .drop :: acts, _ :: sig, Js, p, hp, h => by
    dsimp only [noDupBoolTup, expandKeepLabels, Tup.zip] at hp
    cases hp with
    | head => cases h
    | tail _ hp => exact validDk_noDup acts sig Js p hp h

private theorem dupWpD_noDup (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    (bs : Blocks (Arg Val) (DupL Val Cont rs) rs sig) →
    (Js : Tup Cont (filterActsSig acts sig)) →
    DupWpD Γ Q X
      (Tup.zip (expandKeepLabels (V := Val) (rs := rs) acts sig Js)
        (dupSrcConts Γ Q X acts pbs bs Js))
  | _, _, [], .nil, (), _, hp => nomatch hp
  | [], _, _ :: sig, .cons _ _, (), p, hp => by
    dsimp only [expandKeepLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact dupWpD_dead Γ Q X sig (tupTrue sig) p hp
  | .keep :: acts, .nil, _ :: _, .cons _ bs, (_, Js), p, hp => by
    dsimp only [expandKeepLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => rfl
    | tail _ hp => exact dupWpD_noDup Γ Q X acts .nil bs Js p hp
  | .dup :: acts, .nil, _ :: _, .cons _ bs, Js, p, hp => by
    dsimp only [expandKeepLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact dupWpD_noDup Γ Q X acts .nil bs Js p hp
  | .drop :: acts, .nil, _ :: _, .cons _ bs, Js, p, hp => by
    dsimp only [expandKeepLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact dupWpD_noDup Γ Q X acts .nil bs Js p hp
  | .keep :: acts, .cons _ pbs, _ :: _, .cons _ bs, (_, Js), p, hp => by
    dsimp only [expandKeepLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => rfl
    | tail _ hp => exact dupWpD_noDup Γ Q X acts pbs bs Js p hp
  | .dup :: acts, .cons _ pbs, _ :: _, .cons _ bs, Js, p, hp => by
    dsimp only [expandKeepLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact dupWpD_noDup Γ Q X acts pbs bs Js p hp
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ bs, Js, p, hp => by
    dsimp only [expandKeepLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact dupWpD_noDup Γ Q X acts pbs bs Js p hp

private theorem validDk_dup {rs : List Ty} :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    (bsk : Blocks UnitV BoolL rs sig) →
    (bs₁ : Blocks (Arg Val) (DupL Val Cont rs) rs sig) →
    (ls : Tup (DupL Val Cont rs) sig) →
    validateDupBlocks acts pbs bsk = true →
    ValidDk (Tup.zip (noDupBoolTup acts sig) ls) →
    ValidDk (Tup.zip (dupBoolTup acts sig) (buildDupLabels acts pbs bs₁ ls))
  | [], .nil, [], .nil, .nil, (), _, _, _, hp, _ => nomatch hp
  | .keep :: acts, .cons _ pbs, _ :: _, .cons _ bsk, .cons _ bs₁, (_, ls), hval, hls, p, hp, h => by
    change validateDupBlocks acts pbs bsk = true at hval
    dsimp only [dupBoolTup, buildDupLabels, Tup.zip] at hp
    cases hp with
    | head => exact hls _ List.mem_cons_self h
    | tail _ hp =>
      exact validDk_dup acts pbs bsk bs₁ ls hval
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) p hp h
  | .dup :: acts, .cons pb pbs, _ :: _, .cons _ bsk, .cons _ bs₁, (_, ls), hval, hls, p, hp, h => by
    change (validatePlan pb _ && validateDupBlocks acts pbs bsk) = true at hval
    simp only [Bool.and_eq_true] at hval
    dsimp only [dupBoolTup, buildDupLabels, Tup.zip] at hp
    cases hp with
    | head => rfl
    | tail _ hp =>
      exact validDk_dup acts pbs bsk bs₁ ls hval.2
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) p hp h
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ bsk, .cons _ bs₁, (_, ls), hval, hls, p, hp, h => by
    change validateDupBlocks acts pbs bsk = true at hval
    dsimp only [dupBoolTup, buildDupLabels, Tup.zip] at hp
    cases hp with
    | head => cases h
    | tail _ hp =>
      exact validDk_dup acts pbs bsk bs₁ ls hval
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) p hp h
  | [], .cons _ _, [], .nil, .nil, (), hval, _, _, _, _ => by cases hval
  | _ :: _, pbs, [], .nil, .nil, (), hval, _, _, _, _ => by cases pbs <;> cases hval
  | [], pbs, _ :: _, .cons _ _, .cons _ _, _, hval, _, _, _, _ => by cases pbs <;> cases hval
  | a :: _, .nil, _ :: _, .cons _ _, .cons _ _, _, hval, _, _, _, _ => by cases a <;> cases hval

private theorem dupWpD_dup (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    (bsk : Blocks UnitV BoolL rs sig) →
    (bs₁ : Blocks (Arg Val) (DupL Val Cont rs) rs sig) →
    (ls : Tup (DupL Val Cont rs) sig) →
    (Js : Tup Cont (filterActsSig acts sig)) →
    validateDupBlocks acts pbs bsk = true →
    DupWpD Γ Q X (Tup.zip ls (dupSrcConts Γ Q X acts pbs bs₁ Js)) →
    DupWpD Γ Q X
      (Tup.zip (buildDupLabels acts pbs bs₁ ls) (dupSrcConts Γ Q X acts pbs bs₁ Js))
  | [], .nil, [], .nil, .nil, (), (), _, _, _, hp => nomatch hp
  | .keep :: acts, .cons _ pbs, _ :: _, .cons _ bsk, .cons _ bs₁, (_, ls), (_, Js),
      hval, hls, p, hp => by
    change validateDupBlocks acts pbs bsk = true at hval
    dsimp only [buildDupLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => exact hls _ List.mem_cons_self
    | tail _ hp =>
      exact dupWpD_dup Γ Q X acts pbs bsk bs₁ ls Js hval
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) p hp
  | .dup :: acts, .cons pb pbs, _ :: _, .cons _ bsk, .cons _ bs₁, (_, ls), Js,
      hval, hls, p, hp => by
    change (validatePlan pb _ && validateDupBlocks acts pbs bsk) = true at hval
    simp only [Bool.and_eq_true] at hval
    dsimp only [buildDupLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => exact fun args m h => h args rfl
    | tail _ hp =>
      exact dupWpD_dup Γ Q X acts pbs bsk bs₁ ls Js hval.2
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) p hp
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ bsk, .cons _ bs₁, (_, ls), Js,
      hval, hls, p, hp => by
    change validateDupBlocks acts pbs bsk = true at hval
    dsimp only [buildDupLabels, dupSrcConts, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp =>
      exact dupWpD_dup Γ Q X acts pbs bsk bs₁ ls Js hval
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) p hp
  | [], .cons _ _, [], .nil, .nil, (), (), hval, _, _, _ => by cases hval
  | _ :: _, pbs, [], .nil, .nil, (), _, hval, _, _, _ => by cases pbs <;> cases hval
  | [], pbs, _ :: _, .cons _ _, .cons _ _, _, (), hval, _, _, _ => by cases pbs <;> cases hval
  | a :: _, .nil, _ :: _, .cons _ _, .cons _ _, _, _, hval, _, _, _ => by cases a <;> cases hval

private theorem dupSrcConts_closed (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    (bskNo bskYes : Blocks UnitV BoolL rs sig) →
    (bsNo bsYes : Blocks (Arg Val) (DupL Val Cont rs) rs sig) →
    (bs₂ : Blocks Val Cont rs sig) →
    (Js : Tup Cont (filterActsSig acts sig)) →
    validateDupBlocks acts pbs bskNo = true →
    validateKeptBlocks acts pbs bskYes = true →
    Closed Γ Q X (rewriteKeptBlocks acts pbs bsYes) Js →
    (∀ {ts} (i : Member ts sig) (pb : DupPlan) (args : Tup (Arg Val) ts) (xs : Tup Val ts),
      validatePlan pb (bskNo.get i (Tup.units ts)) = true → vals args = xs →
      ∀ m, wp Γ Q X (bs₂.get i xs) m → wp Γ Q X (rewriteExpr pb (bsNo.get i args)) m) →
    (∀ {ts} (i : Member ts sig) (pb : DupPlan) (xs : Tup Val ts),
      validatePlan pb (bskYes.get i (Tup.units ts)) = true →
      ∀ m, wp Γ Q X (bs₂.get i xs) m →
        wp Γ Q X (rewriteExpr pb (bsYes.get i (toArgTup xs))) m) →
    Closed Γ Q X bs₂ (dupSrcConts Γ Q X acts pbs bsNo Js)
  | [], .nil, [], .nil, .nil, .nil, .nil, .nil, (), _, _, _, _, _ => trivial
  | .keep :: acts, .cons pb pbs, _ :: _, .cons _ bskNo, .cons _ bskYes,
      .cons _ bsNo, .cons _ bsYes, .cons _ bs₂, (J, Js), hvNo, hvYes, hcl, hDup, hKeep => by
    change validateDupBlocks acts pbs bskNo = true at hvNo
    change (validatePlan pb _ && validateKeptBlocks acts pbs bskYes) = true at hvYes
    simp only [Bool.and_eq_true] at hvYes
    simp only [rewriteKeptBlocks] at hcl
    simp only [Closed]
    exact ⟨fun xs m hw => hcl.1 xs m (hKeep .here pb xs hvYes.1 m hw),
      dupSrcConts_closed Γ Q X acts pbs bskNo bskYes bsNo bsYes bs₂ Js hvNo hvYes.2 hcl.2
        (fun i => hDup (.there i)) (fun i => hKeep (.there i))⟩
  | .dup :: acts, .cons pb pbs, _ :: _, .cons _ bskNo, .cons _ bskYes,
      .cons _ bsNo, .cons _ bsYes, .cons _ bs₂, Js, hvNo, hvYes, hcl, hDup, hKeep => by
    change (validatePlan pb _ && validateDupBlocks acts pbs bskNo) = true at hvNo
    change validateKeptBlocks acts pbs bskYes = true at hvYes
    simp only [Bool.and_eq_true] at hvNo
    simp only [rewriteKeptBlocks] at hcl
    simp only [Closed]
    exact ⟨fun xs m hw args hargs => hDup .here pb args xs hvNo.1 hargs m hw,
      dupSrcConts_closed Γ Q X acts pbs bskNo bskYes bsNo bsYes bs₂ Js hvNo.2 hvYes hcl
        (fun i => hDup (.there i)) (fun i => hKeep (.there i))⟩
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ bskNo, .cons _ bskYes,
      .cons _ bsNo, .cons _ bsYes, .cons _ bs₂, Js, hvNo, hvYes, hcl, hDup, hKeep => by
    change validateDupBlocks acts pbs bskNo = true at hvNo
    change validateKeptBlocks acts pbs bskYes = true at hvYes
    simp only [rewriteKeptBlocks] at hcl
    simp only [Closed]
    exact ⟨fun _ _ _ => trivial,
      dupSrcConts_closed Γ Q X acts pbs bskNo bskYes bsNo bsYes bs₂ Js hvNo hvYes hcl
        (fun i => hDup (.there i)) (fun i => hKeep (.there i))⟩
  | [], .cons _ _, [], .nil, .nil, .nil, .nil, .nil, (), hvNo, _, _, _, _ => by cases hvNo
  | _ :: _, pbs, [], .nil, .nil, .nil, .nil, .nil, (), hvNo, _, _, _, _ => by
    cases pbs <;> cases hvNo
  | [], pbs, _ :: _, .cons _ _, .cons _ _, .cons _ _, .cons _ _, .cons _ _, (),
      hvNo, _, _, _, _ => by cases pbs <;> cases hvNo
  | a :: _, .nil, _ :: _, .cons _ _, .cons _ _, .cons _ _, .cons _ _, .cons _ _, _,
      hvNo, _, _, _, _ => by cases a <;> cases hvNo

/-- `rewriteExpr` refines `wp` whenever `validatePlan` accepts the plan. -/
theorem rewriteExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (Arg Val) Val} {D : Ctx (DupL Val Cont rs) Cont}
    {e₁ : Expr (Arg Val) (DupL Val Cont rs) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Gk : Ctx UnitV (Arg Val)} {Dk : Ctx BoolL (DupL Val Cont rs)}
      {ek : Expr UnitV BoolL rs} (_hwk : Wf Gk Dk ek e₁)
      (plan : DupPlan) (_hval : validatePlan plan ek = true),
      (∀ p ∈ G, p.2.1.val = p.2.2) →
      ValidDk Dk → DupWpD Γ Q X D →
      ∀ m, wp Γ Q X e₂ m → wp Γ Q X (rewriteExpr plan e₁) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Gk Dk ek hwk plan hval hG hDk hD m hw2
    rcases hwk.rhs_let with ⟨_, kk, rfl, _, hkk⟩
    cases plan with
    | node1 pk =>
      cases hop with
      | mk code hargs =>
        dsimp only [validatePlan] at hval
        dsimp only [rewriteExpr, flattenOp, wp, Op.wp] at hw2 ⊢
        rw [flattenArgs_vals hG hargs]
        exact OpCode.wp_mono code _ (fun r =>
          ih (toArgTup r) r (hkk (Tup.units _) (toArgTup r)) pk hval
            (ctx_val_append (toArgTup_zip_val r) hG) hDk hD m) hw2
    | _ => dsimp only [validatePlan] at hval; cases hval
  | load t ha _ ih =>
    intro Gk Dk ek hwk plan hval hG hDk hD m ⟨v, hv, hw2⟩
    rcases hwk.rhs_load with ⟨_, kk, rfl, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validatePlan] at hval
      dsimp only [rewriteExpr, wp]
      rw [flattenArg_val hG ha]
      exact ⟨v, hv, ih (.var v) v (hkk () (.var v)) pk hval
        (ctx_val_cons_var hG v) hDk hD m hw2⟩
    | _ => dsimp only [validatePlan] at hval; cases hval
  | store hv ha _ ih =>
    intro Gk Dk ek hwk plan hval hG hDk hD m ⟨hok, hw2⟩
    rcases hwk.rhs_store with ⟨_, _, kk, rfl, _, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validatePlan] at hval
      dsimp only [rewriteExpr, wp]
      rw [flattenArg_val hG hv, flattenArg_val hG ha]
      exact ⟨hok, ih hkk pk hval hG hDk hD _ hw2⟩
    | _ => dsimp only [validatePlan] at hval; cases hval
  | call f hargs _ ih =>
    intro Gk Dk ek hwk plan hval hG hDk hD m ⟨P, E, hΓ, hP, hE⟩
    rcases hwk.rhs_call with ⟨_, kk, rfl, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validatePlan] at hval
      dsimp only [rewriteExpr, wp]
      rw [flattenArgs_vals hG hargs]
      exact ⟨P, E, hΓ, fun r m' hp =>
        ih (toArgTup r) r (hkk (Tup.units _) (toArgTup r)) pk hval
          (ctx_val_append (toArgTup_zip_val r) hG) hDk hD m' (hP r m' hp), hE⟩
    | _ => dsimp only [validatePlan] at hval; cases hval
  | jnz hc _ _ iht ihe =>
    intro Gk Dk ek hwk plan hval hG hDk hD m hw2
    rcases hwk.rhs_jnz with ⟨_, tk, ek', rfl, _, htk, hek⟩
    cases plan with
    | node2 pt pe =>
      dsimp only [validatePlan] at hval; simp only [Bool.and_eq_true] at hval
      dsimp only [rewriteExpr, wp] at hw2 ⊢
      rw [flattenArg_val hG hc]
      exact ⟨fun h => iht htk pt hval.1 hG hDk hD m (hw2.1 h),
             fun h => ihe hek pe hval.2 hG hDk hD m (hw2.2 h)⟩
    | _ => dsimp only [validatePlan] at hval; cases hval
  | @jump _ _ _ j₁ _ _ _ hj hargs =>
    intro Gk Dk ek hwk plan hval hG hDk hD m hw2
    rcases hwk.rhs_jump with ⟨ok, _, rfl, hjk, _⟩
    cases plan with
    | leaf =>
      dsimp only [validatePlan] at hval
      have hlive : isLiveDupL j₁ = true := hDk _ hjk hval
      have hd := hD _ hj
      cases j₁ with
      | keep J =>
        dsimp only [rewriteExpr, wp] at hw2 ⊢
        dsimp only at hd
        rw [flattenArgs_vals hG hargs, hd]
        exact hw2
      | dead => dsimp only [isLiveDupL] at hlive; cases hlive
      | dup body =>
        dsimp only [rewriteExpr, wp] at hw2 ⊢
        exact hd _ m (by rw [flattenArgs_vals hG hargs]; exact hw2)
    | _ => dsimp only [validatePlan] at hval; cases hval
  | ret hvs =>
    intro Gk Dk ek hwk plan hval hG _ _ m hw2
    rcases hwk.rhs_ret with ⟨_, rfl, _⟩
    cases plan with
    | leaf =>
      dsimp only [rewriteExpr, wp] at hw2 ⊢
      rwa [flattenArgs_vals hG hvs]
    | _ => dsimp only [validatePlan] at hval; cases hval
  | exit f hargs =>
    intro Gk Dk ek hwk plan hval hG _ _ m hw2
    rcases hwk.rhs_exit with ⟨_, rfl, _⟩
    cases plan with
    | leaf =>
      dsimp only [rewriteExpr, wp] at hw2 ⊢
      rwa [flattenArgs_vals hG hargs]
    | _ => dsimp only [validatePlan] at hval; cases hval
  | hlt =>
    intro Gk Dk ek hwk plan hval _ _ _ _ hw2
    rcases hwk.rhs_hlt with rfl
    cases plan with
    | leaf => exact hw2
    | _ => dsimp only [validatePlan] at hval; cases hval
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro Gk Dk ek hwk plan hval hG hDk hD m hw2
    rcases hwk.rhs_group with ⟨bk, kk, rfl, hbk, hkk⟩
    cases plan with
    | group acts pbs pk =>
      dsimp only [validatePlan] at hval
      simp only [Bool.and_eq_true] at hval
      rcases hval with ⟨⟨hvNo, hvYes⟩, hvk⟩
      dsimp only [rewriteExpr]
      have runStep : ∀ (Js_out : Tup Cont (filterActsSig acts sig)),
          Closed Γ Q X (rewriteKeptBlocks acts pbs
            (b₁ (buildDupLabels acts pbs (b₁ (expandKeepLabels acts sig Js_out))
              (expandKeepLabels acts sig Js_out)))) Js_out →
          wp Γ Q X (rewriteExpr pk
            (k₁ (buildDupLabels acts pbs (b₁ (expandKeepLabels acts sig Js_out))
              (expandKeepLabels acts sig Js_out)))) m := by
        intro Js_out hcl_out
        let lsNo := expandKeepLabels (V := Val) (rs := rs) acts sig Js_out
        let lsDup := buildDupLabels acts pbs (b₁ lsNo) lsNo
        let Js₂ := dupSrcConts Γ Q X acts pbs (b₁ lsNo) Js_out
        have hDkNo : ValidDk (Tup.zip (noDupBoolTup acts sig) lsNo ++ Dk) :=
          (validDk_noDup acts sig Js_out).append hDk
        have hDNo : DupWpD Γ Q X (Tup.zip lsNo Js₂ ++ D) :=
          (dupWpD_noDup Γ Q X acts pbs (b₁ lsNo) Js_out).append hD
        have hDkYes : ValidDk (Tup.zip (dupBoolTup acts sig) lsDup ++ Dk) :=
          (validDk_dup acts pbs (bk (noDupBoolTup acts sig)) (b₁ lsNo) lsNo hvNo
            (validDk_noDup acts sig Js_out)).append hDk
        have hDYes : DupWpD Γ Q X (Tup.zip lsDup Js₂ ++ D) :=
          (dupWpD_dup Γ Q X acts pbs (bk (noDupBoolTup acts sig)) (b₁ lsNo) lsNo Js_out hvNo
            (dupWpD_noDup Γ Q X acts pbs (b₁ lsNo) Js_out)).append hD
        have hcl₂ : Closed Γ Q X (b₂ Js₂) Js₂ :=
          dupSrcConts_closed Γ Q X acts pbs
            (bk (noDupBoolTup acts sig)) (bk (dupBoolTup acts sig))
            (b₁ lsNo) (b₁ lsDup) (b₂ Js₂) Js_out hvNo hvYes hcl_out
            (fun i pb args xs hvb hargs m' hw =>
              ihb lsNo Js₂ i args xs
                ((hbk (noDupBoolTup acts sig) lsNo).get i (Tup.units _) args) pb hvb
                (ctx_val_append (tup_zip_vals_val args xs hargs) hG) hDkNo hDNo m' hw)
            (fun i pb xs hvb m' hw =>
              ihb lsDup Js₂ i (toArgTup xs) xs
                ((hbk (dupBoolTup acts sig) lsDup).get i (Tup.units _) (toArgTup xs)) pb hvb
                (ctx_val_append (toArgTup_zip_val xs) hG) hDkYes hDYes m' hw)
        exact ihk lsDup Js₂ (hkk (dupBoolTup acts sig) lsDup) pk hvk hG hDkYes hDYes m
          (hw2 Js₂ hcl₂)
      by_cases hkeep : acts.any (· == .keep) = true
      · simp only [hkeep, ↓reduceIte, wp]
        exact runStep
      · have hno : acts.any (· == .keep) = false := Bool.eq_false_iff.mpr hkeep
        simp only [hno, Bool.false_eq_true, ↓reduceIte]
        let Js_out : Tup Cont (filterActsSig acts sig) :=
          (filterActsSig_eq_nil_of_noKeep acts sig hno) ▸ ()
        have hexp : expandKeepLabels (V := Val) (rs := rs) acts sig Js_out = deadTup sig :=
          expandKeepLabels_eq_deadTup_of_noKeep acts sig hno Js_out
        have hstep := runStep Js_out
          (closed_rewriteKeptBlocks_of_noKeep Γ Q X acts pbs _ hno Js_out)
        simpa [hexp] using hstep
    | _ => dsimp only [validatePlan] at hval; cases hval

/-! ## Call/exit well-scopedness (`rewriteExpr_callsOk`, `denote_toTFlat_callsOk`) -/

private def DupCallsOkD (allowed : List SigEntry) (exits : List Sym) {rs : List Ty}
    (D : Ctx (DupL UnitV (fun _ => Unit) rs) (fun _ => Unit)) : Prop :=
  ∀ p ∈ D, match p.2.1 with
    | .keep _ => True
    | .dead => True
    | .dup body => ∀ args, (body args).callsOk allowed exits

private theorem DupCallsOkD.append {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {H D : Ctx (DupL UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    (hH : DupCallsOkD allowed exits H) (hD : DupCallsOkD allowed exits D) :
    DupCallsOkD allowed exits (H ++ D) := fun p hp =>
  (List.mem_append.1 hp).elim (hH p) (hD p)

private theorem deadTup_callsOkD {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    (sig : List (List Ty)) →
    DupCallsOkD allowed exits
      (Tup.zip (deadTup (V := UnitV) (L := fun _ => Unit) (rs := rs) sig) (Tup.units sig))
  | [], _, hp => nomatch hp
  | _ :: sig, _, .head _ => trivial
  | _ :: sig, p, .tail _ hp => deadTup_callsOkD sig p hp

private theorem expandKeepLabels_callsOkD {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    (acts : List DupAct) → (sig : List (List Ty)) →
    (Js : Tup (fun _ => Unit) (filterActsSig acts sig)) →
    DupCallsOkD allowed exits
      (Tup.zip (expandKeepLabels (V := UnitV) (rs := rs) acts sig Js) (Tup.units sig))
  | _, [], (), _, hp => nomatch hp
  | [], _ :: sig, (), p, hp => by
    dsimp only [expandKeepLabels, Tup.units, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact deadTup_callsOkD sig p hp
  | .keep :: acts, _ :: sig, (_, js), p, hp => by
    dsimp only [expandKeepLabels, Tup.units, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact expandKeepLabels_callsOkD acts sig js p hp
  | .dup :: acts, _ :: sig, js, p, hp => by
    dsimp only [expandKeepLabels, Tup.units, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact expandKeepLabels_callsOkD acts sig js p hp
  | .drop :: acts, _ :: sig, js, p, hp => by
    dsimp only [expandKeepLabels, Tup.units, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact expandKeepLabels_callsOkD acts sig js p hp

private theorem buildDupLabels_callsOkD {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    (bs : Blocks (Arg UnitV) (DupL UnitV (fun _ => Unit) rs) rs sig) →
    (ls : Tup (DupL UnitV (fun _ => Unit) rs) sig) →
    DupCallsOkD allowed exits (Tup.zip ls (Tup.units sig)) →
    (∀ {ts} (i : Member ts sig) pb (a : Tup (Arg UnitV) ts),
      (rewriteExpr pb (bs.get i a)).callsOk allowed exits) →
    DupCallsOkD allowed exits (Tup.zip (buildDupLabels acts pbs bs ls) (Tup.units sig))
  | _, _, [], .nil, (), _, _, _, hp => nomatch hp
  | [], _, _ :: sig, .cons _ _, (_, _), _, _, p, hp => by
    dsimp only [buildDupLabels, Tup.units, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp => exact deadTup_callsOkD sig p hp
  | a :: _, .nil, _ :: sig, .cons _ _, (_, _), _, _, p, hp => by
    cases a <;> (
      dsimp only [buildDupLabels, Tup.units, Tup.zip] at hp
      cases hp with
      | head => trivial
      | tail _ hp => exact deadTup_callsOkD sig p hp)
  | .dup :: acts, .cons pb pbs, _ :: _, .cons _ bs, (_, ls), hls, hb, p, hp => by
    dsimp only [buildDupLabels, Tup.units, Tup.zip] at hp
    cases hp with
    | head => exact fun args => hb .here pb args
    | tail _ hp =>
      exact buildDupLabels_callsOkD acts pbs bs ls
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) (fun i => hb (.there i)) p hp
  | .keep :: acts, .cons _ pbs, _ :: _, .cons _ bs, (_, ls), hls, hb, p, hp => by
    dsimp only [buildDupLabels, Tup.units, Tup.zip] at hp
    cases hp with
    | head => exact hls _ List.mem_cons_self
    | tail _ hp =>
      exact buildDupLabels_callsOkD acts pbs bs ls
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) (fun i => hb (.there i)) p hp
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ bs, (_, ls), hls, hb, p, hp => by
    dsimp only [buildDupLabels, Tup.units, Tup.zip] at hp
    cases hp with
    | head => trivial
    | tail _ hp =>
      exact buildDupLabels_callsOkD acts pbs bs ls
        (fun _ hq => hls _ (List.mem_cons_of_mem _ hq)) (fun i => hb (.there i)) p hp

private theorem rewriteKeptBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    (acts : List DupAct) → (pbs : DupPlanB) → {sig : List (List Ty)} →
    (bs : Blocks (Arg UnitV) (DupL UnitV (fun _ => Unit) rs) rs sig) →
    (∀ {ts} (i : Member ts sig) pb (a : Tup (Arg UnitV) ts),
      (rewriteExpr pb (bs.get i a)).callsOk allowed exits) →
    (rewriteKeptBlocks acts pbs bs).callsOk allowed exits
  | [], _, [], .nil, _ => trivial
  | _ :: _, _, [], .nil, _ => trivial
  | [], _, _ :: _, .cons _ _, _ => trivial
  | .keep :: acts, .cons pb pbs, _ :: _, .cons _ bs, hb =>
    ⟨hb .here pb _, rewriteKeptBlocks_callsOk acts pbs bs fun i => hb (.there i)⟩
  | .dup :: acts, .cons _ pbs, _ :: _, .cons _ bs, hb =>
    rewriteKeptBlocks_callsOk acts pbs bs fun i => hb (.there i)
  | .drop :: acts, .cons _ pbs, _ :: _, .cons _ bs, hb =>
    rewriteKeptBlocks_callsOk acts pbs bs fun i => hb (.there i)
  | .keep :: acts, .nil, _ :: _, .cons _ bs, hb =>
    ⟨trivial, rewriteKeptBlocks_callsOk acts .nil bs fun i => hb (.there i)⟩
  | .dup :: acts, .nil, _ :: _, .cons _ bs, hb =>
    rewriteKeptBlocks_callsOk acts .nil bs fun i => hb (.there i)
  | .drop :: acts, .nil, _ :: _, .cons _ bs, hb =>
    rewriteKeptBlocks_callsOk acts .nil bs fun i => hb (.there i)

private theorem rewriteExpr_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (Arg UnitV) UnitV} {D : Ctx (DupL UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    {e₁ : Expr (Arg UnitV) (DupL UnitV (fun _ => Unit) rs) rs}
    {e₂ : Expr UnitV (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (p : DupPlan), DupCallsOkD allowed exits D → e₂.callsOk allowed exits →
      (rewriteExpr p e₁).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | let_ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk => exact ih (toArgTup (Tup.units _)) (Tup.units _) pk hD hc
    | _ => trivial
  | load _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk => exact ih (.var ()) () pk hD hc
    | _ => trivial
  | store _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk => exact ih pk hD hc
    | _ => trivial
  | call _ _ _ ih =>
    intro p hD ⟨hf, hc⟩
    cases p with
    | node1 pk => exact ⟨hf, ih (toArgTup (Tup.units _)) (Tup.units _) pk hD hc⟩
    | _ => trivial
  | jnz _ _ _ iht ihe =>
    intro p hD ⟨ht, he⟩
    cases p with
    | node2 pt pe => exact ⟨iht pt hD ht, ihe pe hD he⟩
    | _ => trivial
  | @jump _ _ _ j₁ _ _ _ hj _ =>
    intro p hD _
    cases p with
    | leaf =>
      have hd := hD _ hj
      cases j₁ with
      | keep _ => trivial
      | dead => trivial
      | dup body => exact hd _
    | _ => trivial
  | ret _ => intro p _ _; cases p <;> trivial
  | exit _ _ => intro p _ hc; cases p <;> first | trivial | exact hc
  | hlt => intro p _ _; cases p <;> trivial
  | @group _ D sig b₁ b₂ _ _ _ _ ihb ihk =>
    intro p hD ⟨hcb, hck⟩
    cases p with
    | group acts pbs pk =>
      dsimp only [rewriteExpr]
      by_cases hkeep : acts.any (· == .keep) = true
      · simp only [hkeep, ↓reduceIte, Expr.callsOk]
        let lsNo := expandKeepLabels (V := UnitV) (rs := rs) acts sig (Tup.units _)
        have hD_no : DupCallsOkD allowed exits (Tup.zip lsNo (Tup.units sig) ++ D) :=
          (expandKeepLabels_callsOkD acts sig (Tup.units _)).append hD
        have hDup : DupCallsOkD allowed exits
            (Tup.zip (buildDupLabels acts pbs (b₁ lsNo) lsNo) (Tup.units sig)) :=
          buildDupLabels_callsOkD acts pbs (b₁ lsNo) lsNo
            (expandKeepLabels_callsOkD acts sig (Tup.units _)) fun i pb a =>
              ihb lsNo (Tup.units sig) i a (Tup.units _) pb hD_no (Blocks.callsOk_get hcb i)
        have hD_dup := hDup.append hD
        let lsDup := buildDupLabels acts pbs (b₁ lsNo) lsNo
        exact ⟨rewriteKeptBlocks_callsOk acts pbs (b₁ lsDup) fun i pb a =>
            ihb lsDup (Tup.units sig) i a (Tup.units _) pb hD_dup (Blocks.callsOk_get hcb i),
          ihk lsDup (Tup.units sig) pk hD_dup hck⟩
      · have hno : acts.any (· == .keep) = false := Bool.eq_false_iff.mpr hkeep
        simp only [hno, Bool.false_eq_true, ↓reduceIte]
        let lsNo := deadTup (V := UnitV) (L := fun _ => Unit) (rs := rs) sig
        have hD_no : DupCallsOkD allowed exits (Tup.zip lsNo (Tup.units sig) ++ D) :=
          (deadTup_callsOkD sig).append hD
        have hDup : DupCallsOkD allowed exits
            (Tup.zip (buildDupLabels acts pbs (b₁ lsNo) lsNo) (Tup.units sig)) :=
          buildDupLabels_callsOkD acts pbs (b₁ lsNo) lsNo (deadTup_callsOkD sig) fun i pb a =>
            ihb lsNo (Tup.units sig) i a (Tup.units _) pb hD_no (Blocks.callsOk_get hcb i)
        exact ihk _ (Tup.units sig) pk (hDup.append hD) hck
    | _ => trivial

private theorem denoteB_toTBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    {sig : List (List Ty)} → {bs₁ : Blocks K KL rs sig} →
    {bs₂ : Blocks UnitV (fun _ => Unit) rs sig} →
    (nv nl : Nat) → (vs : List ((_t : Ty) × Unit)) → (ls : List ((_ts : List Ty) × Unit)) →
    (∀ {ts} (i : Member ts sig), (bs₂.get i (Tup.units ts)).callsOk allowed exits →
      (denote UnitV (fun _ => Unit)
        (toTFlat (bs₁.get i (Tup.levels ts nv)) (nv + ts.length) nl)
        (pushTup (Tup.units ts) vs) ls).callsOk allowed exits) →
    bs₂.callsOk allowed exits →
    (denoteB UnitV (fun _ => Unit) (toTBlocks bs₁ nv nl) vs ls).callsOk allowed exits
  | [], .nil, .nil, _, _, _, _, _, _ => trivial
  | _ :: _, .cons _ _, .cons _ _, nv, nl, vs, ls, h, hc =>
    ⟨h .here hc.1, denoteB_toTBlocks_callsOk nv nl vs ls (fun i => h (.there i)) hc.2⟩

private theorem denote_toTFlat_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx K UnitV} {D : Ctx KL (fun _ => Unit)}
    {e₁ : Expr K KL rs} {e₂ : Expr UnitV (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (nv nl : Nat) (vs : List ((_t : Ty) × Unit)) (ls : List ((_ts : List Ty) × Unit)),
      e₂.callsOk allowed exits →
      (denote UnitV (fun _ => Unit) (toTFlat e₁ nv nl) vs ls).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArgs vs (idxArgs nv op₁.args) with
    | none => trivial
    | some _ => exact ih (Tup.levels ts nv) (Tup.units ts) (nv + ts.length) nl _ ls hc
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
    | some _ => exact ⟨hf, ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hc⟩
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
    intro nv nl vs _ _
    dsimp only [toTFlat, denote]; cases denoteArgs vs _ <;> trivial
  | exit _ _ =>
    intro nv nl vs _ _
    dsimp only [toTFlat, denote]; cases denoteArgs vs _ <;> trivial
  | hlt => intro _ _ _ _ _; trivial
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl vs ls ⟨hb, hk⟩
    dsimp only [toTFlat, denote, Expr.callsOk]
    exact ⟨denoteB_toTBlocks_callsOk nv (nl + sig.length) vs _
        (fun i hci => ihb (Tup.levels sig nl) (Tup.units sig) i (Tup.levels _ nv) (Tup.units _)
          (nv + _) (nl + sig.length) _ _ hci) hb,
      ihk (Tup.levels sig nl) (Tup.units sig) nv (nl + sig.length) vs _ hk⟩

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

private theorem specInsertTupMem_get_drop {f : Ty → Type} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (xs : Tup f ts) →
    specInsertTupMem m (specGetTupMem m xs) (specDropTupMem m xs) = xs
  | _ :: _, .here, (_, _) => rfl
  | _ :: _, .there m, (_, xs) => Prod.ext rfl (specInsertTupMem_get_drop m xs)

private theorem specGetTupMem_vals {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (args : Tup (Arg Val) ts) →
    (specGetTupMem m args).val = specGetTupMem m (vals args)
  | _ :: _, .here, (_, _) => rfl
  | _ :: _, .there m, (_, args) => specGetTupMem_vals m args

private theorem specDropTupMem_vals {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → (args : Tup (Arg Val) ts) →
    vals (specDropTupMem m args) = specDropTupMem m (vals args)
  | _ :: _, .here, (_, _) => rfl
  | _ :: _, .there m, (_, args) => Prod.ext rfl (specDropTupMem_vals m args)

private theorem specGetTupMem_trel {f₁ f₂ : Ty → Type} {R : ∀ t, f₁ t → f₂ t → Prop} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → {a₁ : Tup f₁ ts} → {a₂ : Tup f₂ ts} →
    TRel R a₁ a₂ → R u (specGetTupMem m a₁) (specGetTupMem m a₂)
  | _ :: _, .here, (_, _), (_, _), .cons h _ => h
  | _ :: _, .there m, (_, _), (_, _), .cons _ hs => specGetTupMem_trel m hs

private theorem specDropTupMem_trel {f₁ f₂ : Ty → Type} {R : ∀ t, f₁ t → f₂ t → Prop} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → {a₁ : Tup f₁ ts} → {a₂ : Tup f₂ ts} →
    TRel R a₁ a₂ → TRel R (specDropTupMem m a₁) (specDropTupMem m a₂)
  | _ :: _, .here, (_, _), (_, _), .cons _ hs => hs
  | _ :: _, .there m, (_, _), (_, _), .cons h hs => .cons h (specDropTupMem_trel m hs)

private theorem specInsertTupMem_trel {f₁ f₂ : Ty → Type} {R : ∀ t, f₁ t → f₂ t → Prop} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → {v₁ : f₁ u} → {v₂ : f₂ u} →
    R u v₁ v₂ → {a₁ : Tup f₁ (specEraseMem m)} → {a₂ : Tup f₂ (specEraseMem m)} →
    TRel R a₁ a₂ → TRel R (specInsertTupMem m v₁ a₁) (specInsertTupMem m v₂ a₂)
  | _ :: _, .here, _, _, hv, _, _, ha => .cons hv ha
  | _ :: _, .there m, _, _, hv, _, _, ha =>
    by cases ha with | cons h hs => exact .cons h (specInsertTupMem_trel m hv hs)

private theorem specTupImms?_vals :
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

private theorem specImmsTup_vals :
    {ts : List Ty} → (cs : Tup Val ts) → vals (specImmsTup (V := Val) cs) = cs
  | [], () => rfl
  | _ :: _, (_, cs) => Prod.ext rfl (specImmsTup_vals cs)

private theorem specImmsTup_rel {V₁ V₂ : Ty → Type} (G : Ctx V₁ V₂) :
    {ts : List Ty} → (cs : Tup Val ts) →
    TRel (ArgRel G) (specImmsTup cs) (specImmsTup cs)
  | [], () => .nil
  | _ :: _, (c, cs) => .cons (.imm c) (specImmsTup_rel G cs)

private theorem specArgShapeEq_immsTup {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → (cs : Tup Val ts) →
    TRel (fun t (a₁ : Arg V₁ t) (a₂ : Arg V₂ t) => a₁.imm? = a₂.imm?)
      (specImmsTup cs) (specImmsTup cs)
  | [], () => .nil
  | _ :: _, (_, cs) => .cons rfl (specArgShapeEq_immsTup cs)

private theorem specTupImms?_shape_eq {V₁ V₂ : Ty → Type} :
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

private theorem evalSpecLet?_shape_eq {V₁ V₂ : Ty → Type} {sig dts : List Ty}
    (code : OpCode sig dts) {a₁ : Tup (Arg V₁) sig} {a₂ : Tup (Arg V₂) sig}
    (hsh : TRel (fun t (x₁ : Arg V₁ t) (x₂ : Arg V₂ t) => x₁.imm? = x₂.imm?) a₁ a₂) :
    (evalSpecLet? code a₁ = none ∧ evalSpecLet? code a₂ = none) ∨
    ∃ o₁ o₂, evalSpecLet? code a₁ = some o₁ ∧ evalSpecLet? code a₂ = some o₂ ∧
      TRel (fun t (x₁ : Arg V₁ t) (x₂ : Arg V₂ t) => x₁.imm? = x₂.imm?) o₁ o₂ :=
  evalSpecLet?_trel (fun _ _ _ h => h) specArgShapeEq_immsTup code hsh

private theorem evalSpecLet?_wp {sig dts : List Ty} (code : OpCode sig dts)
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
  | prefetch _ => cases heval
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

private def ClonesRel {L₁ L₂ : List Ty → Type} (D' : Ctx L₁ L₂) {ty : Ty} {ts' : List Ty} :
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

private inductive SpecLRel {L₁ L₂ : List Ty → Type} (D' : Ctx L₁ L₂) :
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

private abbrev SpecDRel {L₁ L₂ : List Ty → Type} (D' : Ctx L₁ L₂)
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

private theorem rewriteSpecExpr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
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

private theorem rewriteSpecExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (Arg Val) Val} {D : Ctx (SpecL Cont) Cont}
    {e₁ : Expr (Arg Val) (SpecL Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Gk : Ctx (Arg UnitV) (Arg Val)} {Dk : Ctx SpecValidL (SpecL Cont)}
      {ek : Expr (Arg UnitV) SpecValidL rs} (_hwk : Wf Gk Dk ek e₁)
      (plan : SpecPlan) (_hval : validateSpecPlan plan ek = true),
      (∀ p ∈ G, p.2.1.val = p.2.2) →
      (∀ p ∈ Gk, ArgShapeEq p.2.1 p.2.2) →
      (∀ p ∈ Dk, SpecLShape p.2.1 p.2.2) →
      SpecTargetWpD D →
      ∀ m, wp Γ Q X e₂ m → wp Γ Q X (rewriteSpecExpr plan e₁) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Gk Dk ek hwk plan hval hG hGk hDk hD m hw2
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
  | load t ha _ ih =>
    intro Gk Dk ek hwk plan hval hG hGk hDk hD m ⟨v, hv, hw2⟩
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
    intro Gk Dk ek hwk plan hval hG hGk hDk hD m ⟨hok, hw2⟩
    rcases hwk.rhs_store with ⟨_, _, kk, rfl, _, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validateSpecPlan] at hval
      dsimp only [rewriteSpecExpr, wp]
      rw [flattenArg_val hG hv, flattenArg_val hG ha]
      exact ⟨hok, ih hkk pk hval hG hGk hDk hD _ hw2⟩
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | call f hargs _ ih =>
    intro Gk Dk ek hwk plan hval hG hGk hDk hD m ⟨P, E, hΓ, hP, hE⟩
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
  | jnz hc _ _ iht ihe =>
    intro Gk Dk ek hwk plan hval hG hGk hDk hD m hw2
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
    intro Gk Dk ek hwk plan hval hG hGk hDk hD m hw2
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
    intro Gk Dk ek hwk plan hval hG _ _ _ m hw2
    rcases hwk.rhs_ret with ⟨_, rfl, _⟩
    cases plan with
    | leaf => dsimp only [rewriteSpecExpr, wp] at hw2 ⊢; rwa [flattenArgs_vals hG hvs]
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | exit f hargs =>
    intro Gk Dk ek hwk plan hval hG _ _ _ m hw2
    rcases hwk.rhs_exit with ⟨_, rfl, _⟩
    cases plan with
    | leaf => dsimp only [rewriteSpecExpr, wp] at hw2 ⊢; rwa [flattenArgs_vals hG hargs]
    | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | hlt =>
    intro Gk Dk ek hwk plan hval _ _ _ _ m hw2
    rcases hwk.rhs_hlt with rfl
    cases plan with | leaf => exact hw2 | _ => dsimp only [validateSpecPlan] at hval; cases hval
  | @group _ D_gr sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro Gk Dk ek hwk plan hval hG hGk hDk hD m hw2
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
  | load _ _ _ ih =>
    intro p hc
    cases p with | node1 pk => exact ih (.var ()) () pk hc | _ => trivial
  | store _ _ _ ih =>
    intro p hc
    cases p with | node1 pk => exact ih pk hc | _ => trivial
  | call _ _ _ ih =>
    intro p ⟨hf, hc⟩
    cases p with | node1 pk => exact ⟨hf, ih _ (Tup.units _) pk hc⟩ | _ => trivial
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
