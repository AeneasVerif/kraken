module

public import LeanQbe.T.TailDup
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas

/-!
# `TailDup` Soundness Part 2: Weakest-Precondition Refinement (`rewriteExpr_wp`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

namespace TailDupImpl

open TailDup

/-! ## Weakest-precondition refinement (`ValidDk`, `DupWpD`, `rewriteExpr_wp`) -/

/-- Whether a `DupL` label is live (not `.dead`). -/
@[expose] def isLiveDupL {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty} :
    DupL V L rs ts → Bool
  | .keep _ => true
  | .dup _ => true
  | .dead => false

/-- Every `true` label in `Dk` corresponds to a live (non-`.dead`) `DupL` label. -/
@[expose] def ValidDk {rs : List Ty} (Dk : Ctx BoolL (DupL Val Cont rs)) : Prop :=
  ∀ p ∈ Dk, p.2.1 = true → isLiveDupL p.2.2 = true

theorem ValidDk.append {rs : List Ty} {H Dk : Ctx BoolL (DupL Val Cont rs)}
    (hH : ValidDk H) (hD : ValidDk Dk) : ValidDk (H ++ Dk) := fun p hp =>
  (List.mem_append.1 hp).elim (hH p) (hD p)

/-- Weakest-precondition invariant relating `DupL Val Cont rs` labels to source `Cont`s. -/
@[expose] def DupWpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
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
private theorem rewriteExpr_wp_aux {Γ : Env} {rs : List Ty}
    {G : Ctx (Arg Val) Val} {D : Ctx (DupL Val Cont rs) Cont}
    {e₁ : Expr (Arg Val) (DupL Val Cont rs) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost} {Gk : Ctx UnitV (Arg Val)} {Dk : Ctx BoolL (DupL Val Cont rs)}
      {ek : Expr UnitV BoolL rs} (_hwk : Wf Gk Dk ek e₁)
      (plan : DupPlan) (_hval : validatePlan plan ek = true),
      (∀ p ∈ G, p.2.1.val = p.2.2) →
      ValidDk Dk → DupWpD Γ Q X D →
      ∀ m, wp Γ Q X e₂ m → wp Γ Q X (rewriteExpr plan e₁) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m hw2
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
  | roAddr _ _ _ | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hw2
    exact False.elim hw2
  | load t ha _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m ⟨v, hv, hw2⟩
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
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m ⟨hok, hw2⟩
    rcases hwk.rhs_store with ⟨_, _, kk, rfl, _, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validatePlan] at hval
      dsimp only [rewriteExpr, wp]
      rw [flattenArg_val hG hv, flattenArg_val hG ha]
      exact ⟨hok, ih hkk pk hval hG hDk hD _ hw2⟩
    | _ => dsimp only [validatePlan] at hval; cases hval
  | call f hargs _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m ⟨P, E, hΓ, hP, hE⟩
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
  | callTable tbl hidx hargs _ ih =>
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m ⟨f, hf, P, E, hΓ, hP, hE⟩
    rcases hwk.rhs_callTable with ⟨_, _, kk, rfl, _, _, hkk⟩
    cases plan with
    | node1 pk =>
      dsimp only [validatePlan] at hval
      dsimp only [rewriteExpr, wp]
      rw [flattenArg_val hG hidx, flattenArgs_vals hG hargs]
      exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
        ih (toArgTup r) r (hkk (Tup.units _) (toArgTup r)) pk hval
          (ctx_val_append (toArgTup_zip_val r) hG) hDk hD m' (hP r m' hp), hE⟩
    | _ => dsimp only [validatePlan] at hval; cases hval
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hw2
    exact False.elim hw2
  | @stackalloc _ _ size align ts _ _ _ k₂ _ _ ihb ihk =>
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m ⟨hok, hw2⟩
    rcases hwk.rhs_stackalloc with ⟨bodyk, kk, rfl, hbodyk, hkk⟩
    cases plan with
    | node2 pb pk =>
      dsimp only [validatePlan] at hval; simp only [Bool.and_eq_true] at hval
      dsimp only [rewriteExpr, wp]
      refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
      have hdone₂ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₂ res) m') →
          done res m_out :=
        fun res m_out ⟨m', hm', hkr⟩ =>
          hdone res m_out ⟨m', hm',
            ihk (toArgTup res) res (hkk (Tup.units _) (toArgTup res)) pk hval.2
              (ctx_val_append (toArgTup_zip_val res) hG) hDk hD m' hkr⟩
      have hDk_done : ValidDk ([⟨ts, true, (.keep done : DupL Val Cont rs ts)⟩] :
          Ctx BoolL (DupL Val Cont rs)) := fun q hq _ => by
        rcases List.mem_singleton.1 hq with rfl; rfl
      have hD_done : DupWpD Γ
          (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
          (fun f cs xs => Std.ExtHashMap.sep (X f cs xs) (region p size))
          ([⟨ts, .keep done, done⟩] : Ctx (DupL Val Cont rs) Cont) := fun q hq => by
        rcases List.mem_singleton.1 hq with rfl; rfl
      exact ihb (.var p) p (.keep done) done (hbodyk () (.var p) true (.keep done)) pb hval.1
        (ctx_val_cons_var hG (t := i64) p) hDk_done hD_done m_all
        (hw2 p bs hal hlen m_all hm done hdone₂)
    | _ => dsimp only [validatePlan] at hval; cases hval
  | jnz hc _ _ iht ihe =>
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m hw2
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
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m hw2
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
    intro Q X Gk Dk ek hwk plan hval hG _ _ m hw2
    rcases hwk.rhs_ret with ⟨_, rfl, _⟩
    cases plan with
    | leaf =>
      dsimp only [rewriteExpr, wp] at hw2 ⊢
      rwa [flattenArgs_vals hG hvs]
    | _ => dsimp only [validatePlan] at hval; cases hval
  | exit f hargs =>
    intro Q X Gk Dk ek hwk plan hval hG _ _ m hw2
    rcases hwk.rhs_exit with ⟨_, rfl, _⟩
    cases plan with
    | leaf =>
      dsimp only [rewriteExpr, wp] at hw2 ⊢
      rwa [flattenArgs_vals hG hargs]
    | _ => dsimp only [validatePlan] at hval; cases hval
  | hlt =>
    intro Q X Gk Dk ek hwk plan hval _ _ _ _ hw2
    rcases hwk.rhs_hlt with rfl
    cases plan with
    | leaf => exact hw2
    | _ => dsimp only [validatePlan] at hval; cases hval
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro Q X Gk Dk ek hwk plan hval hG hDk hD m hw2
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
      ∀ m, wp Γ Q X e₂ m → wp Γ Q X (rewriteExpr plan e₁) m :=
  rewriteExpr_wp_aux hwf

end TailDupImpl

end LeanQbe.T
