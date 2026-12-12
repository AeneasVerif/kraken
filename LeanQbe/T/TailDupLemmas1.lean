module

public import LeanQbe.T.TailDup
public import LeanQbe.T.Wf
public import LeanQbe.T.Module
public import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.WfLemmas

/-!
# `TailDup` Soundness Part 1: Relational Well-Formedness & `callsOk`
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

@[expose] def DupDRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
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
  | roAddr sym _ ih =>
    intro G' D' plan hG hD
    cases plan with
    | node1 pk =>
      exact .roAddr sym fun v₁ v₂ =>
        ih (.var v₁) (.var v₂) pk
          (ctx_argRel_cons_var hG v₁ v₂)
          (hD.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h))
    | _ => exact .hlt
  | fnAddr sym _ ih =>
    intro G' D' plan hG hD
    cases plan with
    | node1 pk =>
      exact .fnAddr sym fun v₁ v₂ =>
        ih (.var v₁) (.var v₂) pk
          (ctx_argRel_cons_var hG v₁ v₂)
          (hD.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h))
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
  | callTable tbl hidx hargs _ ih =>
    intro G' D' plan hG hD
    cases plan with
    | node1 pk =>
      exact .callTable tbl (hidx.flattenArg hG) (TRel.flattenArgs hG hargs) fun xs₁ xs₂ =>
        ih (toArgTup xs₁) (toArgTup xs₂) pk
          (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
          (hD.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))
    | _ => exact .hlt
  | callInd hfn hargs _ ih =>
    intro G' D' plan hG hD
    cases plan with
    | node1 pk =>
      exact .callInd (hfn.flattenArg hG) (TRel.flattenArgs hG hargs) fun xs₁ xs₂ =>
        ih (toArgTup xs₁) (toArgTup xs₂) pk
          (ctx_argRel_append (mem_zip_toArgTup xs₁ xs₂) hG)
          (hD.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))
    | _ => exact .hlt
  | stackalloc size align _ _ ihb ihk =>
    intro G' D' plan hG hD
    cases plan with
    | node2 pb pk =>
      refine .stackalloc size align (fun p₁ p₂ d₁ d₂ => ?_) (fun xs₁ xs₂ => ?_)
      · exact ihb (.var p₁) (.var p₂) (.keep d₁) (.keep d₂) pb
          (ctx_argRel_cons_var hG p₁ p₂)
          (fun q hq => by
            cases hq with | head => exact .keep List.mem_cons_self | tail _ h' => exact nomatch h')
      · exact ihk (toArgTup xs₁) (toArgTup xs₂) pk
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


/-! ## Call/exit well-scopedness (`rewriteExpr_callsOk`, `denote_toTFlat_callsOk`) -/

@[expose] def DupCallsOkD (allowed : List SigEntry) (exits : List Sym) {rs : List Ty}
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

theorem rewriteExpr_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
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
  | roAddr _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk => exact ih (.var ()) () pk hD hc
    | _ => trivial
  | fnAddr _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk => exact ih (.var ()) () pk hD hc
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
  | callTable _ _ _ _ ih =>
    intro p hD ⟨hf, hc⟩
    cases p with
    | node1 pk => exact ⟨hf, ih (toArgTup (Tup.units _)) (Tup.units _) pk hD hc⟩
    | _ => trivial
  | callInd _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk => exact ih (toArgTup (Tup.units _)) (Tup.units _) pk hD hc
    | _ => trivial
  | @stackalloc _ _ _ _ ts _ _ _ _ _ _ ihb ihk =>
    intro p hD ⟨hb, hk⟩
    cases p with
    | node2 pb pk =>
      have hDb : DupCallsOkD allowed exits
          ([⟨ts, (.keep () : DupL UnitV (fun _ => Unit) rs ts), ()⟩] :
            Ctx (DupL UnitV (fun _ => Unit) rs) (fun _ => Unit)) := fun q hq => by
        cases hq with | head => trivial | tail _ h' => exact nomatch h'
      exact ⟨ihb (.var ()) () (.keep ()) () pb hDb hb,
        ihk (toArgTup (Tup.units _)) (Tup.units _) pk hD hk⟩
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

theorem denote_toTFlat_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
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
    | some _ => exact ⟨hf, ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hc⟩
  | callTable _ _ _ _ ih =>
    intro nv nl vs ls ⟨hf, hc⟩
    dsimp only [toTFlat, denote]
    cases denoteArg vs _ <;> cases denoteArgs vs _ <;>
      first | trivial | exact ⟨hf, ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hc⟩
  | callInd _ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArg vs _ <;> cases denoteArgs vs _ <;>
      first | trivial | exact ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hc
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


end TailDupImpl

end LeanQbe.T
