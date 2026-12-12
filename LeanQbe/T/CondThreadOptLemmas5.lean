module

public import LeanQbe.T.CondThreadOptLemmas4
import LeanQbe.T.PassEnvKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas

/-!
# Soundness Proofs for `CondThreadOpt` — Part 5 (`CrossPathCond` `wp` & `Func.pathCondOpt_spec`)

Proves `CrossJumpWp`, `CrossWpD`, `rewriteCrossTail*_wp`, `rewriteCrossInlineHead_wp`,
`rewriteCrossPlan_wp`, and top-level `Func.crossWithPlan_spec`, `Func.crossOptOnce_spec`, and
`Func.pathCondOpt_spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open CondThreadOpt

namespace CondThreadOptImpl

/-! ### Part 3e.2: `CrossWpD`, `*_wp`, and `*_spec` -/

/-- Weakest-precondition label invariant for `(CrossLabel Val Cont rs ts, Cont ts)`. -/
private def CrossJumpWp (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (ρ : PEnv) (next : Nat) (l : CrossLabel Val Cont rs ts) (J : Cont ts) : Prop :=
  l.target.baseD ≤ next ∧
  (∀ (xs : Tup Val ts),
    FactsOk (PEnv.updTup ρ l.target.baseD xs) (l.target.baseD + ts.length) l.target.reqFacts →
    ∀ (m : Mem 64), J xs m →
    match l.target.out with | some jl => jl xs m | none => False) ∧
  (∀ (F₀ : List BoolFact) (next₀ : Nat) (ρ₀ : PEnv) (a₀ : Tup (PVal (CTOptV Val)) ts)
      (e_out : Expr Val Cont rs) (xs : Tup Val ts) (m : Mem 64),
    l.inline? F₀ next₀ a₀ = some e_out →
    l.target.baseD ≤ next₀ → (∀ k, k < l.target.baseD → ρ₀ k = ρ k) →
    FactsOk ρ₀ next₀ F₀ → PGoodOptCtx ρ₀ next₀ (Tup.zip a₀ xs) → J xs m →
    wp Γ Q X e_out m)

private def CrossWpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ : PEnv) (next : Nat) (D : Ctx (CrossLabel Val Cont rs) Cont) : Prop :=
  ∀ p ∈ D, CrossJumpWp Γ Q X ρ next p.2.1 p.2.2

private theorem CrossWpD.mono {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ρ ρ' : PEnv} {next next' : Nat} (hle : next ≤ next')
    (hagree : ∀ k, k < next → ρ' k = ρ k) {D : Ctx (CrossLabel Val Cont rs) Cont}
    (hD : CrossWpD Γ Q X ρ next D) : CrossWpD Γ Q X ρ' next' D := by
  intro p hp
  obtain ⟨hbase, htgt, hinl⟩ := hD p hp
  refine ⟨Nat.le_trans hbase hle, fun xs hF m hJ =>
      htgt xs (hF.mono (Nat.le_refl _)
        (PEnv.updTup_agree_lt (fun k hk => (hagree k (Nat.lt_of_lt_of_le hk hbase)).symm) xs)) m hJ,
    fun F₀ n₀ ρ₀ a₀ e_out xs m he hle₀ hag₀ => hinl F₀ n₀ ρ₀ a₀ e_out xs m he hle₀ ?_⟩
  intro k hk; exact (hag₀ k hk).trans (hagree k (Nat.lt_of_lt_of_le hk hbase))

private theorem CrossWpD.append {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ρ : PEnv} {next : Nat} {H D : Ctx (CrossLabel Val Cont rs) Cont}
    (hH : CrossWpD Γ Q X ρ next H) (hD : CrossWpD Γ Q X ρ next D) :
    CrossWpD Γ Q X ρ next (H ++ D) :=
  CtxPred.append (P := fun _ => CrossJumpWp Γ Q X ρ next) hH hD

private theorem plainCrossLabelsSome_wpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ : PEnv) (next : Nat) {sig : List (List Ty)} (Js : Tup Cont sig) :
    CrossWpD Γ Q X ρ next (Tup.zip (plainCrossLabelsSome (V := Val) (rs := rs) next Js) Js) := by
  induction sig with
  | nil => cases Js; intro _ hp; nomatch hp
  | cons _ _ ih =>
    rcases Js with ⟨_, Js⟩
    exact CtxPred.cons (P := fun _ => CrossJumpWp Γ Q X ρ next)
      ⟨Nat.le_refl _, fun _ _ _ hJ => hJ, fun _ _ _ _ _ _ _ he => by cases he⟩
      (ih Js)

private theorem pInfo_unoptArg {t : Ty} (a : Arg (PVal (CTOptV Val)) t) :
    pInfo (unoptArg a) = pInfo a := by
  cases a <;> rfl

private theorem rewriteCrossTail_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (PVal (CTOptV Val)) Val} {D : Ctx (CrossLabel Val Cont rs) Cont}
    {e₂ : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs} {e₃ : Expr Val Cont rs}
    (hwf : Wf G D e₂ e₃) :
    ∀ {G_s : Ctx (PVal (CTOptV Val)) (PVal (CTOptV Val))}
      {D_s : Ctx (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)}
      {e_s : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs},
    Wf G_s D_s e_s e₂ → (∀ p ∈ G_s, PValShapeEq p.2.1 p.2.2) → CrossLabelShape D_s →
    ∀ next ρ F, PGoodOptCtx ρ next G → FactsOk ρ next F → CrossWpD Γ Q X ρ next D →
    validateCrossTail next F e_s = true → ∀ m, wp Γ Q X e₃ m →
    wp Γ Q X (rewriteCrossTail next F e₂) m := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₂ op₃ k₂ k₃ hop _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m hw
    rcases hwf_s.rhs_let with ⟨_, _, rfl, hop_s, hk_s⟩
    cases hop with
    | @mk sig _ code args₂ args₃ hargs =>
      cases hop_s with
      | mk _ hargs_s =>
        have hrels := pcStep_rel (pRelG_of_shape hGs) F next code hargs_s
        have hstep := pcStep_opt_wp hG hF hargs hw
        rw [validateCrossTail_let] at hval; dsimp only [pcStep] at hval
        rw [rewriteCrossTail_let]; dsimp only [pcStep]
        generalize pcStepAux code _ F next = st_s at hrels hval
        generalize pcStepAux code args₂ F next = st_2 at hrels hstep ⊢
        cases hrels with
        | elim hrs =>
          rcases hstep with ⟨ys, hk3, hG'⟩
          exact ih _ ys (hk_s _ _) (PValShapeEq.append_tup hGs (pRelG_shape_trel hrs)) hDs
            next ρ F hG' hF hD hval m hk3
        | emit _ hws =>
          rcases hstep with ⟨rop', hrop', hopw⟩
          dsimp only; rw [hrop']
          exact Op.wp_mono (fun ys ⟨hk3, hG'⟩ =>
            ih _ ys (hk_s _ _)
              (PValShapeEq.append_tup hGs (pRelG_shape_trel (hws (noneOptTup ts) (toOptTup ys))))
              hDs (next + ts.length) (PEnv.updTup ρ next ys) F hG' (hF.updTup ys)
              (hD.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ ys hk))
              hval m hk3) hopw
  | roAddr _ _ _ | fnAddr _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | load t ha _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m ⟨v, hv, hk⟩
    rcases hwf_s.rhs_load with ⟨_, _, rfl, _, hk_s⟩
    obtain ⟨ra, hra, hvala, _⟩ := argRel_pGoodOpt hG ha
    rw [validateCrossTail_load] at hval; rw [rewriteCrossTail_load, hra]
    dsimp only [wp]; rw [hvala]
    exact ⟨v, hv, ih (PVal.fresh t (some v) next) v (hk_s _ _)
      (PValShapeEq.cons_of hGs (pValShapeEq_freshOne t _ _ next)) hDs
      (next + 1) (PEnv.upd ρ next v) F (hG.freshOne v) (hF.updTup (ts := [t]) (v, ()))
      (hD.mono (Nat.le_add_right _ 1) (fun _ hk => PEnv.upd_ne ρ v (by omega))) hval m hk⟩
  | store hv ha _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m ⟨hok, hk⟩
    rcases hwf_s.rhs_store with ⟨_, _, _, rfl, _, _, hk_s⟩
    obtain ⟨rv, hrv, hvalv, _⟩ := argRel_pGoodOpt hG hv
    obtain ⟨ra, hra, hvala, _⟩ := argRel_pGoodOpt hG ha
    rw [validateCrossTail_store] at hval; rw [rewriteCrossTail_store, hrv, hra]
    dsimp only [wp]; rw [hvalv, hvala]
    exact ⟨hok, ih hk_s hGs hDs next ρ F hG hF hD hval _ hk⟩
  | call f hargs _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m ⟨P, E, hΓ, hP, hE⟩
    rcases hwf_s.rhs_call with ⟨_, _, rfl, _, hk_s⟩
    obtain ⟨ra, hra, hvals⟩ := trel_pOut_opt_vals hG hargs
    rw [validateCrossTail_call] at hval; rw [rewriteCrossTail_call, hra]
    dsimp only [wp]; rw [hvals]
    exact ⟨P, E, hΓ, fun r m' hp =>
      ih (freshOptPVals _ r next) r (hk_s _ _)
        (PValShapeEq.append_tup hGs (freshPVals_shape (noneOptTup _) (toOptTup r) next)) hDs
        (next + _) (PEnv.updTup ρ next r) F (hG.freshOptPVals r) (hF.updTup r)
        (hD.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ r hk)) hval m' (hP r m' hp),
      hE⟩
  | callTable tbl hidx hargs _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m ⟨f, hf, P, E, hΓ, hP, hE⟩
    rcases hwf_s.rhs_callTable with ⟨_, _, _, rfl, _, _, hk_s⟩
    obtain ⟨ri, hri, hvali, _⟩ := argRel_pGoodOpt hG hidx
    obtain ⟨ra, hra, hvals⟩ := trel_pOut_opt_vals hG hargs
    rw [validateCrossTail_callTable] at hval; rw [rewriteCrossTail_callTable, hri, hra]
    dsimp only [wp]; rw [hvali, hvals]
    exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
      ih (freshOptPVals _ r next) r (hk_s _ _)
        (PValShapeEq.append_tup hGs (freshPVals_shape (noneOptTup _) (toOptTup r) next)) hDs
        (next + _) (PEnv.updTup ρ next r) F (hG.freshOptPVals r) (hF.updTup r)
        (hD.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ r hk)) hval m' (hP r m' hp),
      hE⟩
  | callInd _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | stackalloc _ _ _ _ _ _ =>
    intro _ _ _ hwf_s _ _ _ _ _ _ _ _ hval
    rcases hwf_s.rhs_stackalloc with ⟨_, _, rfl, _, _⟩; cases hval
  | jnz hc _ _ iht ihe =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m hw
    rcases hwf_s.rhs_jnz with ⟨_, _, _, rfl, hc_s, ht_s, he_s⟩
    rw [validateCrossTail_jnz, pRelArg_resolveBool?_eq (pRelG_of_shape hGs) F hc_s] at hval
    rw [rewriteCrossTail_jnz]
    cases hres : resolveBool? F _
    · obtain ⟨rc, hrc, hvalc, hgc⟩ := argRel_pGoodOpt hG hc
      rw [hres] at hval; dsimp only at hval ⊢
      rw [Bool.and_eq_true, (argRel_pRel (pRelG_of_shape hGs) hc_s).2] at hval
      rw [hrc]; dsimp only [wp]; rw [hvalc]
      exact ⟨fun ht => iht ht_s hGs hDs next ρ (pushFacts (pInfo _).tf F) hG
          (FactsOk.take 48 ((pInfo_unoptArg _ ▸ hgc.2.2.1.1 ht).append hF)) hD hval.1 m (hw.1 ht),
        fun hf => ihe he_s hGs hDs next ρ (pushFacts (pInfo _).ff F) hG
          (FactsOk.take 48 ((pInfo_unoptArg _ ▸ hgc.2.2.1.2 hf).append hF)) hD hval.2 m (hw.2 hf)⟩
    · rename_i bv
      rw [hres] at hval; dsimp only at hval ⊢
      have hbv := resolveBool?_opt_sound hF hG hc hres
      cases bv with
      | false => exact ihe he_s hGs hDs next ρ F hG hF hD hval m (hw.2 hbv)
      | true => exact iht ht_s hGs hDs next ρ F hG hF hD hval m (hw.1 hbv)
  | @jump _ _ _ l₂ l₃ args₂ args₃ hj hargs =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m hw
    rcases hwf_s.rhs_jump with ⟨ls, args_s, rfl, hj_s, hargs_s⟩
    obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hargs
    rw [validateCrossTail_jump, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨hb_eq, hr_eq⟩ := hDs _ hj_s
    obtain ⟨_, htgt, _⟩ := hD _ hj
    have himp : factsImpliedAtJump l₂.target.baseD F (resolveBoolArgs F args₂)
        l₂.target.reqFacts = true := by
      rw [← hb_eq, ← hr_eq, ← factsImpliedAtJump_shape_eq _ F
        (trel_toPVals_resolveBoolArgs_shape hGs F hargs_s)]
      exact hval.2
    have hjl := htgt (vals r) (hvals ▸ factsImpliedAtJump_opt_sound hF hG hargs himp) m
      (hvals ▸ (hw : l₃ (vals args₃) m))
    dsimp only [rewriteCrossTail]; rw [hr]
    cases hout : l₂.target.out <;> rw [hout] at hjl
    · cases hjl
    · exact hjl
  | ret hvs =>
    intro _ _ _ _ _ _ _ ρ F hG hF _ _ m hw
    obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hvs
    dsimp only [rewriteCrossTail]; rw [hr]; dsimp only [wp]; rwa [hvals]
  | exit f hargs =>
    intro _ _ _ _ _ _ _ ρ F hG hF _ _ m hw
    obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hargs
    dsimp only [rewriteCrossTail]; rw [hr]; dsimp only [wp]; rwa [hvals]
  | hlt => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact hw
  | group _ _ _ _ =>
    intro _ _ _ hwf_s _ _ _ _ _ _ _ _ hval
    rcases hwf_s.rhs_group with ⟨_, _, rfl, _, _⟩; cases hval

private theorem rewriteCrossTailB_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (PVal (CTOptV Val)) Val} {D : Ctx (CrossLabel Val Cont rs) Cont}
    {G_s : Ctx (PVal (CTOptV Val)) (PVal (CTOptV Val))}
    {D_s : Ctx (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)}
    {sig : List (List Ty)}
    {bs₂ : Blocks (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs sig}
    {bs₃ : Blocks Val Cont rs sig}
    {bs_s : Blocks (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs sig}
    (hwfB : WfB G D bs₂ bs₃) (hwfB_s : WfB G_s D_s bs_s bs₂)
    (hGs : ∀ p ∈ G_s, PValShapeEq p.2.1 p.2.2) (hDs : CrossLabelShape D_s)
    (next : Nat) (ρ : PEnv) (F : List BoolFact)
    (hG : PGoodOptCtx ρ next G) (hF : FactsOk ρ next F) (hD : CrossWpD Γ Q X ρ next D)
    (hval : validateCrossTailB next F bs_s = true)
    {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64)
    (hw : wp Γ Q X (bs₃.get i xs) m) :
    wp Γ Q X ((rewriteCrossTailB next F bs₂).get i xs) m := by
  induction i with
  | here =>
    cases bs₂; cases bs₃; cases bs_s
    obtain ⟨hb, _⟩ := hwfB.cons_inv
    obtain ⟨hb_s, _⟩ := hwfB_s.cons_inv
    dsimp only [validateCrossTailB] at hval; rw [Bool.and_eq_true] at hval
    exact rewriteCrossTail_wp (hb (freshOptPVals _ xs next) xs)
      (hb_s (freshPVals _ (noneOptTup _) next) (freshOptPVals _ xs next))
      (PValShapeEq.append_tup hGs (freshPVals_shape (noneOptTup _) (toOptTup xs) next)) hDs
      (next + _) (PEnv.updTup ρ next xs) F (hG.freshOptPVals xs) (hF.updTup xs)
      (hD.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ xs hk)) hval.1 m hw
  | there _ ih =>
    cases bs₂; cases bs₃; cases bs_s
    dsimp only [validateCrossTailB] at hval; rw [Bool.and_eq_true] at hval
    exact ih hwfB.cons_inv.2 hwfB_s.cons_inv.2 hval.2 hw

private theorem rewriteCrossInlineHead_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (fuel : Nat) :
    ∀ {G : Ctx (PVal (CTOptV Val)) Val} {D : Ctx (CrossLabel Val Cont rs) Cont}
      {e₂ : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs} {e₃ : Expr Val Cont rs},
    Wf G D e₂ e₃ →
    ∀ {G_s : Ctx (PVal (CTOptV Val)) (PVal (CTOptV Val))}
      {D_s : Ctx (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)}
      {e_s : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs},
    Wf G_s D_s e_s e₂ →
    (∀ p ∈ G_s, PValShapeEq p.2.1 p.2.2) → CrossLabelShape D_s →
    ∀ next ρ F, PGoodOptCtx ρ next G → FactsOk ρ next F →
    CrossWpD Γ Q X ρ next D → validateCrossInlineHead fuel next F e_s = true →
    ∀ m, wp Γ Q X e₃ m → wp Γ Q X (rewriteCrossInlineHead fuel next F e₂) m := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hval; cases hval
  | succ fuel ih_fuel =>
    intro G D e₂ e₃ hwf G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m hw
    cases hwf with
    | @let_ _ _ ts op₂ _ _ _ hop hk =>
      rcases hwf_s.rhs_let with ⟨_, _, rfl, hop_s, hk_s⟩
      cases hop with
      | @mk sig _ code args₂ _ hargs =>
        cases hop_s with
        | mk _ hargs_s =>
          have hrel := pcStep_rel (pRelG_of_shape hGs) F next code hargs_s
          have hstep := pcStep_opt_wp hG hF hargs hw
          dsimp only [validateCrossInlineHead, pcStep] at hval
          dsimp only [rewriteCrossInlineHead, pcStep]
          generalize pcStepAux code _ F next = st_s at hrel hval
          generalize pcStepAux code args₂ F next = st_2 at hrel hstep ⊢
          cases hrel with
          | elim hr =>
            rcases hstep with ⟨ys, hk3, hG'⟩
            exact ih_fuel (hk _ ys) (hk_s _ _)
              (PValShapeEq.append_tup hGs (pRelG_shape_trel hr)) hDs next ρ F hG' hF hD hval m hk3
          | emit _ hw_s =>
            rcases hstep with ⟨rop', hrop', hopw⟩
            dsimp only; rw [hrop']
            exact Op.wp_mono (fun ys ⟨hk3, hG'⟩ =>
              ih_fuel (hk _ ys) (hk_s _ _)
                (PValShapeEq.append_tup hGs (pRelG_shape_trel (hw_s _ _))) hDs
                (next + ts.length) (PEnv.updTup ρ next ys) F hG' (hF.updTup ys)
                (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ ys hk'))
                hval m hk3) hopw
    | @group _ _ innerSig _ b₃ _ _ hb hk =>
      rcases hwf_s.rhs_group with ⟨_, _, rfl, hbs, hks⟩
      dsimp only [validateCrossInlineHead] at hval; rw [Bool.and_eq_true] at hval
      intro Js_in hcl_in
      let lsNo := plainCrossLabelsNone (V := Val) (L := Cont) (rs := rs) next innerSig
      let lsSome := plainCrossLabelsSome (V := Val) (rs := rs) next Js_in
      have hDs' : CrossLabelShape (Tup.zip lsNo lsSome ++ D_s) :=
        (CrossLabelShape.plainNoneSome next Js_in).append hDs
      have hD' := (plainCrossLabelsSome_wpD Γ Q X ρ next Js_in).append hD
      have hcl_src : Closed Γ Q X (b₃ Js_in) Js_in := by
        rw [closed_iff] at hcl_in ⊢
        intro ts i xs m' hw'
        exact hcl_in i xs m' (rewriteCrossTailB_wp (hb lsSome Js_in) (hbs lsNo lsSome) hGs hDs'
          next ρ F hG hF hD' hval.1 i xs m' hw')
      exact ih_fuel (hk lsSome Js_in) (hks lsNo lsSome) hGs hDs' next ρ F hG hF hD' hval.2 m
        (hw Js_in hcl_src)
    | jnz hc ht he =>
      rcases hwf_s.rhs_jnz with ⟨_, _, _, rfl, hc_s, ht_s, he_s⟩
      dsimp only [validateCrossInlineHead] at hval
      rw [pRelArg_resolveBool?_eq (pRelG_of_shape hGs) F hc_s] at hval
      dsimp only [rewriteCrossInlineHead]
      cases hres : resolveBool? F _
      · rw [hres] at hval; cases hval
      · rename_i bv
        rw [hres] at hval
        have hbv := resolveBool?_opt_sound hF hG hc hres
        cases bv with
        | false => exact rewriteCrossTail_wp he he_s hGs hDs next ρ F hG hF hD hval m (hw.2 hbv)
        | true => exact rewriteCrossTail_wp ht ht_s hGs hDs next ρ F hG hF hD hval m (hw.1 hbv)
    | roAddr _ _ => rcases hwf_s.rhs_roAddr with ⟨_, rfl, _⟩; cases hval
    | fnAddr _ _ => rcases hwf_s.rhs_fnAddr with ⟨_, rfl, _⟩; cases hval
    | load _ _ _ => rcases hwf_s.rhs_load with ⟨_, _, rfl, _, _⟩; cases hval
    | store _ _ _ => rcases hwf_s.rhs_store with ⟨_, _, _, rfl, _, _, _⟩; cases hval
    | call _ _ _ => rcases hwf_s.rhs_call with ⟨_, _, rfl, _, _⟩; cases hval
    | callTable _ _ _ _ => rcases hwf_s.rhs_callTable with ⟨_, _, _, rfl, _, _, _⟩; cases hval
    | callInd _ _ _ => rcases hwf_s.rhs_callInd with ⟨_, _, _, rfl, _, _, _⟩; cases hval
    | stackalloc _ _ _ _ => rcases hwf_s.rhs_stackalloc with ⟨_, _, rfl, _, _⟩; cases hval
    | jump _ _ => rcases hwf_s.rhs_jump with ⟨_, _, rfl, _, _⟩; cases hval
    | ret _ => rcases hwf_s.rhs_ret with ⟨_, rfl, _⟩; cases hval
    | exit _ _ => rcases hwf_s.rhs_exit with ⟨_, rfl, _⟩; cases hval
    | hlt => rcases hwf_s.rhs_hlt with rfl; cases hval

/-- Source continuation tuple used for `Closed` in the `.group` case of `rewriteCrossPlan_wp`. -/
private def crossSrcCont (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (ρ₀ : PEnv) (_next₀ : Nat) (l : CrossLabel Val Cont rs ts) : Cont ts :=
  fun xs m =>
    (FactsOk (PEnv.updTup ρ₀ l.target.baseD xs) (l.target.baseD + ts.length) l.target.reqFacts →
      match l.target.out with | some jl => jl xs m | none => False) ∧
    (∀ (F_jmp : List BoolFact) (next_jmp : Nat) (ρ_jmp : PEnv)
        (a₀ : Tup (PVal (CTOptV Val)) ts) (e_out : Expr Val Cont rs),
      l.inline? F_jmp next_jmp a₀ = some e_out →
      l.target.baseD ≤ next_jmp → (∀ k, k < l.target.baseD → ρ_jmp k = ρ₀ k) →
      FactsOk ρ_jmp next_jmp F_jmp → PGoodOptCtx ρ_jmp next_jmp (Tup.zip a₀ xs) →
      wp Γ Q X e_out m)

private def crossSrcConts (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ₀ : PEnv) (_next₀ : Nat) :
    {sig : List (List Ty)} → Tup (CrossLabel Val Cont rs) sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (l, ls) => (crossSrcCont Γ Q X ρ₀ _next₀ l, crossSrcConts Γ Q X ρ₀ _next₀ ls)

private theorem crossSrcConts_get (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ₀ : PEnv) (_next₀ : Nat) :
    {sig : List (List Ty)} → (ls : Tup (CrossLabel Val Cont rs) sig) →
    {ts : List Ty} → (i : Member ts sig) →
    (crossSrcConts Γ Q X ρ₀ _next₀ ls).get i = crossSrcCont Γ Q X ρ₀ _next₀ (ls.get i)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, ls), _, .there i => crossSrcConts_get Γ Q X ρ₀ _next₀ ls i

private def CrossTargetsEq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Tup (CrossLabel V L rs) sig → Tup (CrossLabel V L rs) sig → Prop
  | [], (), () => True
  | _ :: _, (l₁, ls₁), (l₂, ls₂) => l₁.target = l₂.target ∧ CrossTargetsEq ls₁ ls₂

private theorem attachCrossInlines_targetsEq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (blkInl : List Bool) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig)
    (ls : Tup (CrossLabel V L rs) sig) :
    CrossTargetsEq ls (attachCrossInlines blkInl bs ls) := by
  induction sig generalizing blkInl with
  | nil => cases bs; cases ls; trivial
  | cons _ _ ih =>
    cases bs; rcases ls with ⟨_, ls⟩
    cases blkInl with
    | nil => exact ⟨rfl, ih [] _ ls⟩
    | cons inl inls => exact ⟨by cases inl <;> rfl, ih inls _ ls⟩

private theorem crossSrcConts_wpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ₀ : PEnv) (next₀ : Nat) {sig : List (List Ty)} (ls : Tup (CrossLabel Val Cont rs) sig)
    (hbase : ∀ q ∈ Tup.zip ls (crossSrcConts Γ Q X ρ₀ next₀ ls), q.2.1.target.baseD ≤ next₀) :
    CrossWpD Γ Q X ρ₀ next₀ (Tup.zip ls (crossSrcConts Γ Q X ρ₀ next₀ ls)) := by
  induction sig with
  | nil => cases ls; intro _ hp; nomatch hp
  | cons _ _ ih =>
    rcases ls with ⟨l, ls⟩
    exact CtxPred.cons (P := fun _ => CrossJumpWp Γ Q X ρ₀ next₀)
      ⟨hbase _ List.mem_cons_self, fun _ hF _ hJ => hJ.1 hF,
       fun F_jmp next_jmp ρ_jmp a₀ e_out _ _ he hle hag hF hG hJ =>
         hJ.2 F_jmp next_jmp ρ_jmp a₀ e_out he hle hag hF hG⟩
      (ih ls fun _ hm => hbase _ (.tail _ hm))

private theorem crossSrcConts_noInl_wpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ₀ : PEnv) (next₀ : Nat) {sig : List (List Ty)}
    (lsNo lsBody : Tup (CrossLabel Val Cont rs) sig)
    (hno : ∀ {ts} (i : Member ts sig) F next a, (lsNo.get i).inline? F next a = none)
    (hteq : CrossTargetsEq lsNo lsBody)
    (hbase : ∀ q ∈ Tup.zip lsNo (crossSrcConts Γ Q X ρ₀ next₀ lsBody), q.2.1.target.baseD ≤ next₀) :
    CrossWpD Γ Q X ρ₀ next₀ (Tup.zip lsNo (crossSrcConts Γ Q X ρ₀ next₀ lsBody)) := by
  induction sig with
  | nil => cases lsNo; cases lsBody; intro _ hp; nomatch hp
  | cons _ _ ih =>
    rcases lsNo with ⟨l₁, ls₁⟩; rcases lsBody with ⟨l₂, ls₂⟩
    rcases hteq with ⟨ht, hts⟩
    exact CtxPred.cons (P := fun _ => CrossJumpWp Γ Q X ρ₀ next₀)
      ⟨hbase _ List.mem_cons_self,
       fun _ hF _ hJ => by rw [ht]; exact hJ.1 (ht ▸ hF),
       fun F_jmp next_jmp _ a₀ _ _ _ he => by
         rw [show l₁.inline? F_jmp next_jmp a₀ = none from hno .here F_jmp next_jmp a₀] at he
         cases he⟩
      (ih ls₁ ls₂ (fun i => hno (.there i)) hts fun _ hm => hbase _ (.tail _ hm))

private theorem buildCrossTargets_noInl_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) {sig : List (List Ty)} (Js : Tup L sig)
    {ts : List Ty} (i : Member ts sig) (F : List BoolFact) (n : Nat)
    (a : Tup (PVal (CTOptV V)) ts) :
    ((buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js).get i).inline? F n a = none := by
  induction i generalizing bfs with
  | here => rcases Js with ⟨_, _⟩; rfl
  | there _ ih => rcases Js with ⟨_, Js⟩; exact ih bfs.tail Js

private theorem buildCrossTargets_base_le {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) {sig : List (List Ty)} (Js : Tup L sig)
    (Js2 : Tup Cont sig) :
    ∀ q ∈ Tup.zip (buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js) Js2,
      q.2.1.target.baseD ≤ next := by
  induction sig generalizing bfs with
  | nil => cases Js; cases Js2; intro _ hq; nomatch hq
  | cons _ _ ih =>
    rcases Js with ⟨_, Js⟩; rcases Js2 with ⟨_, Js2⟩
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
    · exact Nat.le_refl _
    · exact ih bfs.tail Js Js2 q hq'

private theorem attachCrossInlines_base_le {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} (blkInl : List Bool) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig)
    (ls : Tup (CrossLabel V L rs) sig) (Js : Tup Cont sig)
    (hbase : ∀ q ∈ Tup.zip ls Js, q.2.1.target.baseD ≤ next) :
    ∀ q ∈ Tup.zip (attachCrossInlines blkInl bs ls) Js, q.2.1.target.baseD ≤ next := by
  induction sig generalizing blkInl with
  | nil => cases bs; cases ls; cases Js; intro _ hq; nomatch hq
  | cons _ _ ih =>
    cases bs; rcases ls with ⟨_, ls⟩; rcases Js with ⟨_, Js⟩
    have hl0 := hbase _ List.mem_cons_self
    have hrest : ∀ q ∈ Tup.zip ls Js, q.2.1.target.baseD ≤ next :=
      fun _ hm => hbase _ (.tail _ hm)
    cases blkInl with
    | nil =>
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · exact hl0
      · exact ih [] _ ls Js hrest q hq'
    | cons inl inls =>
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · cases inl <;> exact hl0
      · exact ih inls _ ls Js hrest q hq'

private theorem attachCrossInlines_get_inline_some {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (blkInl : List Bool) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig)
    (ls : Tup (CrossLabel V L rs) sig)
    {ts : List Ty} (i : Member ts sig) (F₀ : List BoolFact) (next₀ : Nat)
    (a₀ : Tup (PVal (CTOptV V)) ts) (e_out : Expr V L rs)
    (hno : (ls.get i).inline? F₀ next₀ a₀ = none)
    (hs : ((attachCrossInlines blkInl bs ls).get i).inline? F₀ next₀ a₀ = some e_out) :
    validateCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (bs.get i a₀) = true ∧
    e_out = rewriteCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (bs.get i a₀) := by
  induction i generalizing blkInl with
  | here =>
    cases bs with | cons b _ =>
    rcases ls with ⟨l, _⟩
    change l.inline? F₀ next₀ a₀ = none at hno
    cases blkInl with
    | nil => change l.inline? F₀ next₀ a₀ = some e_out at hs; rw [hno] at hs; cases hs
    | cons inl _ =>
      cases inl
      · change l.inline? F₀ next₀ a₀ = some e_out at hs; rw [hno] at hs; cases hs
      · change (tryMakeCrossInline true b l).inline? F₀ next₀ a₀ = some e_out at hs
        dsimp only [tryMakeCrossInline] at hs
        rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at hs; dsimp only at hs
        cases hval : validateCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (b a₀) with
        | false => rw [hval, ite_eq_right Bool.false_ne_true] at hs; cases hs
        | true => rw [hval, ite_eq_left rfl] at hs; cases hs; exact ⟨hval, rfl⟩
  | there _ ih =>
    cases bs; rcases ls with ⟨_, ls⟩
    cases blkInl with
    | nil => exact ih [] _ ls hno hs
    | cons _ inls => exact ih inls _ ls hno hs

private theorem buildCrossTargets_self_sim {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) {sig : List (List Ty)} (Js : Tup L sig) :
    CrossLabelSim (Tup.zip (buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js)
      (buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js)) := by
  induction sig generalizing bfs with
  | nil => cases Js; exact And.intro (fun _ hq => by cases hq) (fun _ hq => by cases hq)
  | cons _ _ ih =>
    rcases Js with ⟨_, Js⟩
    have hrec := ih bfs.tail Js
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨rfl, rfl⟩; exact hrec.1 q hq'
    · rcases List.mem_cons.mp hq with rfl | hq'; exact fun _ _ _ _ _ => rfl; exact hrec.2 q hq'

private theorem crossSrcConts_closed_targets {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (next : Nat) (ρ_grp : PEnv)
    (bfs : List (List BoolFact)) (pbs : CrossPlanB) {sig : List (List Ty)} :
    ∀ (bs : Blocks (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs sig)
      (b₂ : Blocks (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs sig)
      (b₃ : Blocks Val Cont rs sig)
      (Js_out : Tup Cont sig)
      (lsNo lsBody : Tup (CrossLabel Val Cont rs) sig),
    CrossTargetsEq lsNo lsBody →
    lsNo = buildCrossTargets next bfs Js_out →
    validateCrossPlanB next bfs pbs bs = true →
    Closed Γ Q X (rewriteCrossPlanB next bfs pbs b₂) Js_out →
    (∀ {ts} (i : Member ts sig) pb fs (xs : Tup Val ts),
      FactsOk (PEnv.updTup ρ_grp next xs) (next + ts.length) fs →
      validateCrossPlan (next + ts.length) fs pb
        (bs.get i (freshPVals ts (noneOptTup ts) next)) = true →
      ∀ m, wp Γ Q X (b₃.get i xs) m →
      wp Γ Q X
        (rewriteCrossPlan (next + ts.length) fs pb (b₂.get i (freshOptPVals ts xs next))) m) →
    ∀ {ts} (i : Member ts sig) xs m,
      FactsOk (PEnv.updTup ρ_grp (lsBody.get i).target.baseD xs)
        ((lsBody.get i).target.baseD + ts.length) (lsBody.get i).target.reqFacts →
      wp Γ Q X (b₃.get i xs) m →
      match (lsBody.get i).target.out with | some jl => jl xs m | none => False := by
  induction sig generalizing bfs pbs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ i; nomatch i
  | cons ts _ ih =>
    intro (.cons _ bs') (.cons _ b₂') (.cons _ b₃') (J_out, Js_out) (lno, lsNo) (lb, lsBody)
      ⟨hteq, hteqs⟩ hbt hval hcl hblk _ i xs m hF hw3
    cases pbs with
    | nil => cases hval
    | cons pb pbs =>
      rcases Prod.mk.inj hbt with ⟨rfl, hls⟩
      rw [validateCrossPlanB_cons, Bool.and_eq_true] at hval
      cases i with
      | here =>
        change FactsOk (PEnv.updTup ρ_grp lb.target.baseD xs)
          (lb.target.baseD + ts.length) lb.target.reqFacts at hF
        change match lb.target.out with | some jl => jl xs m | none => False
        rw [← hteq] at hF ⊢
        exact hcl.1 xs m (hblk .here pb (bfs.headD []) xs hF hval.1 m hw3)
      | there i' =>
        exact ih bfs.tail pbs bs' b₂' b₃' Js_out lsNo lsBody hteqs hls hval.2 hcl.2
          (fun j => hblk (.there j)) i' xs m hF hw3

private theorem pValShapeEq_trel_refl {V : Ty → Type} {ts : List Ty}
    (a : Tup (PVal V) ts) : TRel (fun _ => PValShapeEq) a a := by
  induction ts with
  | nil => cases a; exact .nil
  | cons _ _ ih => rcases a with ⟨x, xs⟩; exact .cons (pValShapeEq_refl x) (ih xs)

private theorem buildCrossTargets_base_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) {sig : List (List Ty)} (Js : Tup L sig)
    {ts : List Ty} (i : Member ts sig) :
    ((buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js).get i).target.baseD = next := by
  induction i generalizing bfs with
  | here => rcases Js with ⟨_, _⟩; rfl
  | there _ ih => rcases Js with ⟨_, Js⟩; exact ih bfs.tail Js

private theorem attachCrossInlines_base_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (blkInl : List Bool) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig)
    (ls : Tup (CrossLabel V L rs) sig)
    (h : ∀ {ts} (i : Member ts sig), (ls.get i).target.baseD = next)
    {ts : List Ty} (i : Member ts sig) :
    ((attachCrossInlines blkInl bs ls).get i).target.baseD = next := by
  induction i generalizing blkInl with
  | here =>
    cases bs; rcases ls with ⟨_, _⟩
    cases blkInl with
    | nil => exact h .here
    | cons inl _ => cases inl <;> exact h .here
  | there _ ih =>
    cases bs; rcases ls with ⟨_, ls⟩
    cases blkInl with
    | nil => exact ih [] _ ls (fun j => h (.there j))
    | cons _ inls => exact ih inls _ ls (fun j => h (.there j))

private theorem rewriteCrossPlan_wp_aux {Γ : Env} {rs : List Ty}
    {G : Ctx (PVal (CTOptV Val)) Val} {D : Ctx (CrossLabel Val Cont rs) Cont}
    {e₂ : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs} {e₃ : Expr Val Cont rs}
    (hwf : Wf G D e₂ e₃) :
    ∀ {Q : Post rs} {X : XPost}
      {G_s : Ctx (PVal (CTOptV Val)) (PVal (CTOptV Val))}
      {D_s : Ctx (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)}
      {e_s : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs}
      (_hwf_s : Wf G_s D_s e_s e₂),
    (∀ p ∈ G_s, PValShapeEq p.2.1 p.2.2) → CrossLabelSim D_s →
    ∀ next ρ F plan, PGoodOptCtx ρ next G → FactsOk ρ next F →
    CrossWpD Γ Q X ρ next D → validateCrossPlan next F plan e_s = true →
    ∀ m, wp Γ Q X e₃ m → wp Γ Q X (rewriteCrossPlan next F plan e₂) m := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₂ _ _ _ hop _ ih =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m hw
    rcases hwf_s.rhs_let with ⟨_, _, rfl, hop_s, hk_s⟩
    cases hop with
    | @mk sig _ code args₂ _ hargs =>
      cases hop_s with
      | mk _ hargs_s =>
        cases plan with
        | node1 pk =>
          have hrels := pcStep_rel (pRelG_of_shape hGs) F next code hargs_s
          have hstep := pcStep_opt_wp hG hF hargs hw
          rw [validateCrossPlan_let] at hval; dsimp only [pcStep] at hval
          rw [rewriteCrossPlan_let]; dsimp only [pcStep]
          generalize pcStepAux code _ F next = st_s at hrels hval
          generalize pcStepAux code args₂ F next = st_2 at hrels hstep ⊢
          cases hrels with
          | elim hrs =>
            rcases hstep with ⟨ys, hk3, hG'⟩
            exact ih _ ys (hk_s _ _) (PValShapeEq.append_tup hGs (pRelG_shape_trel hrs)) hDs
              next ρ F pk hG' hF hD hval m hk3
          | emit _ hws' =>
            rcases hstep with ⟨rop', hrop', hopw⟩
            dsimp only; rw [hrop']
            exact Op.wp_mono (fun ys ⟨hk3, hG'⟩ =>
              ih _ ys (hk_s _ _)
                (PValShapeEq.append_tup hGs
                  (pRelG_shape_trel (hws' (noneOptTup ts) (toOptTup ys))))
                hDs (next + ts.length) (PEnv.updTup ρ next ys) F pk hG' (hF.updTup ys)
                (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ ys hk'))
                hval m hk3) hopw
        | _ => cases hval
  | roAddr _ _ _ | fnAddr _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | load t ha _ ih =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m ⟨v, hv, hk⟩
    rcases hwf_s.rhs_load with ⟨_, _, rfl, _, hk_s⟩
    cases plan with
    | node1 pk =>
      obtain ⟨ra, hra, hvala, _⟩ := argRel_pGoodOpt hG ha
      rw [validateCrossPlan_load] at hval; rw [rewriteCrossPlan_load, hra]
      dsimp only [wp]; rw [hvala]
      exact ⟨v, hv, ih (PVal.fresh t (some v) next) v
        (hk_s (PVal.fresh t none next) (PVal.fresh t (some v) next))
        (PValShapeEq.cons_of hGs (pValShapeEq_freshOne t _ _ next)) hDs
        (next + 1) (PEnv.upd ρ next v) F pk (hG.freshOne v) (hF.updTup (ts := [t]) (v, ()))
        (hD.mono (Nat.le_add_right _ 1) (fun _ hk' => PEnv.upd_ne ρ v (by omega))) hval m hk⟩
    | _ => cases hval
  | store hv ha _ ih =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m ⟨hok, hk⟩
    rcases hwf_s.rhs_store with ⟨_, _, _, rfl, _, _, hk_s⟩
    cases plan with
    | node1 pk =>
      obtain ⟨rv, hrv, hvalv, _⟩ := argRel_pGoodOpt hG hv
      obtain ⟨ra, hra, hvala, _⟩ := argRel_pGoodOpt hG ha
      rw [validateCrossPlan_store] at hval; rw [rewriteCrossPlan_store, hrv, hra]
      dsimp only [wp]; rw [hvalv, hvala]
      exact ⟨hok, ih hk_s hGs hDs next ρ F pk hG hF hD hval _ hk⟩
    | _ => cases hval
  | call f hargs _ ih =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m ⟨P, E, hΓ, hP, hE⟩
    rcases hwf_s.rhs_call with ⟨_, _, rfl, _, hk_s⟩
    cases plan with
    | node1 pk =>
      obtain ⟨ra, hra, hvals⟩ := trel_pOut_opt_vals hG hargs
      rw [validateCrossPlan_call] at hval; rw [rewriteCrossPlan_call, hra]
      dsimp only [wp]; rw [hvals]
      exact ⟨P, E, hΓ, fun r m' hp =>
        ih (freshOptPVals _ r next) r (hk_s _ _)
          (PValShapeEq.append_tup hGs (freshPVals_shape (noneOptTup _) (toOptTup r) next)) hDs
          (next + _) (PEnv.updTup ρ next r) F pk (hG.freshOptPVals r) (hF.updTup r)
          (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ r hk'))
          hval m' (hP r m' hp), hE⟩
    | _ => cases hval
  | callTable tbl hidx hargs _ ih =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m ⟨f, hf, P, E, hΓ, hP, hE⟩
    rcases hwf_s.rhs_callTable with ⟨_, _, _, rfl, _, _, hk_s⟩
    cases plan with
    | node1 pk =>
      obtain ⟨ri, hri, hvali, _⟩ := argRel_pGoodOpt hG hidx
      obtain ⟨ra, hra, hvals⟩ := trel_pOut_opt_vals hG hargs
      rw [validateCrossPlan_callTable] at hval; rw [rewriteCrossPlan_callTable, hri, hra]
      dsimp only [wp]; rw [hvali, hvals]
      exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
        ih (freshOptPVals _ r next) r (hk_s _ _)
          (PValShapeEq.append_tup hGs (freshPVals_shape (noneOptTup _) (toOptTup r) next)) hDs
          (next + _) (PEnv.updTup ρ next r) F pk (hG.freshOptPVals r) (hF.updTup r)
          (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ r hk'))
          hval m' (hP r m' hp), hE⟩
    | _ => cases hval
  | callInd _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | @stackalloc _ _ size align ts _ _ _ k₃ _ _ ihb ihk =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m ⟨hok, hw⟩
    rcases hwf_s.rhs_stackalloc with ⟨_, _, rfl, hbody_s, hk_s⟩
    cases plan with
    | node2 pb pk =>
      rw [validateCrossPlan_stackalloc, Bool.and_eq_true] at hval
      rw [rewriteCrossPlan_stackalloc]; dsimp only [wp]
      refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
      have hdone₂ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₃ res) m') →
          done res m_out :=
        fun res m_out ⟨m', hm', hkr⟩ =>
          hdone res m_out ⟨m', hm',
            ihk (freshOptPVals ts res next) res (hk_s _ _)
              (PValShapeEq.append_tup hGs
                (freshPVals_shape (noneOptTup ts) (toOptTup res) next)) hDs
              (next + ts.length) (PEnv.updTup ρ next res) F pk (hG.freshOptPVals res)
              (hF.updTup res)
              (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ res hk'))
              hval.2 m' hkr⟩
      have hDs_done : CrossLabelSim
          ([⟨ts, (⟨⟨none, next, []⟩, fun _ _ _ => none⟩ : CrossLabel Val Cont rs ts),
            (⟨⟨some done, next, []⟩, fun _ _ _ => none⟩ : CrossLabel Val Cont rs ts)⟩] :
            Ctx (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)) :=
        ⟨fun q hq => by rcases List.mem_singleton.1 hq with rfl; exact ⟨rfl, rfl⟩,
          fun q hq _ _ _ _ _ => by rcases List.mem_singleton.1 hq with rfl; rfl⟩
      have hD_done : CrossWpD Γ
          (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
          (fun f cs xs => Std.ExtHashMap.sep (X f cs xs) (region p size))
          (PEnv.upd ρ next (t := i64) p) (next + 1)
          ([⟨ts, ⟨⟨some done, next, []⟩, fun _ _ _ => none⟩, done⟩] :
            Ctx (CrossLabel Val Cont rs) Cont) := fun q hq => by
        rcases List.mem_singleton.1 hq with rfl
        exact ⟨Nat.le_succ next, fun _ _ _ h => h, fun _ _ _ _ _ _ _ he => by cases he⟩
      exact ihb (PVal.fresh i64 (some p) next) p
        ⟨⟨some done, next, []⟩, fun _ _ _ => none⟩ done
        (hbody_s (PVal.fresh i64 none next) (PVal.fresh i64 (some p) next)
          ⟨⟨none, next, []⟩, fun _ _ _ => none⟩ ⟨⟨some done, next, []⟩, fun _ _ _ => none⟩)
        (PValShapeEq.cons_of hGs (pValShapeEq_freshOne i64 _ _ next)) hDs_done
        (next + 1) (PEnv.upd ρ next (t := i64) p) F pb
        (hG.freshOne (t := i64) p) (hF.updTup (ts := [i64]) (p, ()))
        hD_done hval.1 m_all (hw p bs hal hlen m_all hm done hdone₂)
    | _ => cases hval
  | jnz hc _ _ iht ihe =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m hw
    rcases hwf_s.rhs_jnz with ⟨_, _, _, rfl, hc_s, ht_s, he_s⟩
    cases plan with
    | node2 pt pe =>
      rw [validateCrossPlan_jnz, pRelArg_resolveBool?_eq (pRelG_of_shape hGs) F hc_s] at hval
      rw [rewriteCrossPlan_jnz]
      cases hres : resolveBool? F _
      · obtain ⟨rc, hrc, hvalc, hgc⟩ := argRel_pGoodOpt hG hc
        rw [hres] at hval; dsimp only at hval ⊢
        rw [Bool.and_eq_true, (argRel_pRel (pRelG_of_shape hGs) hc_s).2] at hval
        rw [hrc]; dsimp only [wp]; rw [hvalc]
        exact ⟨fun ht => iht ht_s hGs hDs next ρ (pushFacts (pInfo _).tf F)
            pt hG (FactsOk.take 48 ((pInfo_unoptArg _ ▸ hgc.2.2.1.1 ht).append hF))
            hD hval.1 m (hw.1 ht),
          fun hf => ihe he_s hGs hDs next ρ (pushFacts (pInfo _).ff F)
            pe hG (FactsOk.take 48 ((pInfo_unoptArg _ ▸ hgc.2.2.1.2 hf).append hF))
            hD hval.2 m (hw.2 hf)⟩
      · rename_i bv
        rw [hres] at hval; dsimp only at hval ⊢
        have hbv := resolveBool?_opt_sound hF hG hc hres
        cases bv with
        | false => exact ihe he_s hGs hDs next ρ F pe hG hF hD hval m (hw.2 hbv)
        | true => exact iht ht_s hGs hDs next ρ F pt hG hF hD hval m (hw.1 hbv)
    | _ => cases hval
  | @jump _ _ _ l₂ l₃ args₂ args₃ hj hargs =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m hw
    rcases hwf_s.rhs_jump with ⟨ls, args_s, rfl, hj_s, hargs_s⟩
    cases plan with
    | jump tryInl =>
      obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hargs
      have hsh := trel_toPVals_resolveBoolArgs_shape hGs F hargs_s
      have hsub_base : ∀ (hb : ls.target.baseD ≤ next ∧
            factsImpliedAtJump ls.target.baseD F (resolveBoolArgs F args_s)
              ls.target.reqFacts = true),
          match l₂.target.out with | some jl => jl (vals r) m | none => False := by
        intro hb
        obtain ⟨hb_eq, hr_eq⟩ := hDs.1 _ hj_s
        obtain ⟨_, htgt, _⟩ := hD _ hj
        have himp : factsImpliedAtJump l₂.target.baseD F (resolveBoolArgs F args₂)
            l₂.target.reqFacts = true := by
          rw [← hb_eq, ← hr_eq, ← factsImpliedAtJump_shape_eq _ F hsh]; exact hb.2
        exact htgt (vals r) (hvals ▸ factsImpliedAtJump_opt_sound hF hG hargs himp) m
          (hvals ▸ (hw : l₃ (vals args₃) m))
      rw [validateCrossPlan_jump] at hval; rw [rewriteCrossPlan_jump]
      cases tryInl
      · dsimp only at hval ⊢; rw [Bool.and_eq_true, decide_eq_true_eq] at hval
        have hjl := hsub_base hval; rw [hr]
        cases hout : l₂.target.out <;> rw [hout] at hjl; cases hjl; exact hjl
      · dsimp only at hval ⊢
        have his := hDs.2 _ hj_s F next _ _ hsh
        cases hs_inl : ls.inline? F next _ <;>
          cases h2_inl : l₂.inline? F next _ <;>
          rw [hs_inl] at hval his <;> rw [h2_inl] at his
        · dsimp only at hval ⊢; rw [Bool.and_eq_true, decide_eq_true_eq] at hval
          have hjl := hsub_base hval; rw [hr]
          cases hout : l₂.target.out <;> rw [hout] at hjl; cases hjl; exact hjl
        · cases his
        · cases his
        · exact (hD _ hj).2.2 F next ρ _ _ (vals r) m h2_inl (hD _ hj).1 (fun _ _ => rfl) hF
            (hvals ▸ hG.toPVals_resolveBoolArgs hF hargs) (hvals ▸ (hw : l₃ (vals args₃) m))
    | _ => cases hval
  | ret hvs =>
    intro _ _ _ _ _ hwf_s _ _ next _ F plan hG hF _ hval m hw
    rcases hwf_s.rhs_ret with ⟨_, rfl, _⟩
    cases plan with
    | leaf =>
      obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hvs
      rw [rewriteCrossPlan_ret, hr]; dsimp only [wp]; rwa [hvals]
    | _ => cases hval
  | exit f hargs =>
    intro _ _ _ _ _ hwf_s _ _ next _ F plan hG hF _ hval m hw
    rcases hwf_s.rhs_exit with ⟨_, rfl, _⟩
    cases plan with
    | leaf =>
      obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hargs
      rw [rewriteCrossPlan_exit, hr]; dsimp only [wp]; rwa [hvals]
    | _ => cases hval
  | hlt =>
    intro _ _ _ _ _ hwf_s _ _ _ _ _ plan _ _ _ hval _ hw
    rcases hwf_s.rhs_hlt with rfl
    cases plan with | leaf => exact hw | _ => cases hval
  | @group G D sig b₂ b₃ k₂ k₃ hb _ ihb ihk =>
    intro Q X G_s D_s e_s hwf_s hGs hDs next ρ F plan hG hF hD hval m hw
    rcases hwf_s.rhs_group with ⟨bs, ks, rfl, hbs, hks⟩
    cases plan with
    | group blkFacts blkInl pbs pk =>
      rw [validateCrossPlan_group] at hval; dsimp only at hval
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hval
      rcases hval with ⟨⟨⟨_, _⟩, _⟩, ⟨hvalb, hvalk⟩⟩
      rw [rewriteCrossPlan_group]; intro Js_out hcl_out
      let lsNos := buildCrossValidTargets (V := Val) (L := Cont) (rs := rs) next blkFacts sig
      let lsNo₂ := buildCrossTargets (V := Val) (rs := rs) next blkFacts Js_out
      have hNoSim : CrossLabelSim (Tup.zip lsNos lsNo₂) :=
        buildCrossValidTargets_targets_sim next blkFacts Js_out
      let lsBody_s := attachCrossInlines blkInl (bs lsNos) lsNos
      let lsBody₂ := attachCrossInlines blkInl (b₂ lsNo₂) lsNo₂
      have hBodySim : CrossLabelSim (Tup.zip lsBody_s lsBody₂) :=
        attachCrossInlines_sim hGs (hNoSim.1.append hDs.1) blkInl
          (hbs lsNos lsNo₂) lsNos lsNo₂ hNoSim
      let Js_src := crossSrcConts Γ Q X ρ next lsBody₂
      have hBaseNo : ∀ q ∈ Tup.zip lsNo₂ Js_src, q.2.1.target.baseD ≤ next :=
        buildCrossTargets_base_le next blkFacts Js_out Js_src
      have hD_body : CrossWpD Γ Q X ρ next (Tup.zip lsBody₂ Js_src ++ D) :=
        (crossSrcConts_wpD Γ Q X ρ next lsBody₂
          (attachCrossInlines_base_le blkInl (b₂ lsNo₂) lsNo₂ Js_src hBaseNo)).append hD
      have hD_no : CrossWpD Γ Q X ρ next (Tup.zip lsNo₂ Js_src ++ D) :=
        (crossSrcConts_noInl_wpD Γ Q X ρ next lsNo₂ lsBody₂
          (buildCrossTargets_noInl_get next blkFacts Js_out)
          (attachCrossInlines_targetsEq blkInl (b₂ lsNo₂) lsNo₂) hBaseNo).append hD
      have hcl_src : Closed Γ Q X (b₃ Js_src) Js_src := by
        rw [closed_iff]
        intro ts i xs m' hw_src
        rw [crossSrcConts_get]
        have hBaseEq := attachCrossInlines_base_eq next blkInl (b₂ lsNo₂) lsNo₂
          (buildCrossTargets_base_eq next blkFacts Js_out) i
        refine ⟨?_, fun F_jmp next_jmp ρ_jmp a₀ e_out he_out hle hag hF_jmp hGa₀ => ?_⟩
        · exact fun hF' =>
            crossSrcConts_closed_targets next ρ blkFacts pbs (bs lsBody_s) (b₂ lsBody₂)
              (b₃ Js_src) Js_out lsNo₂ lsBody₂
              (attachCrossInlines_targetsEq blkInl (b₂ lsNo₂) lsNo₂) rfl hvalb hcl_out
              (fun i' pb fs xs' hF'' hvb'' m'' hw'' =>
                ihb lsBody₂ Js_src i' (freshOptPVals _ xs' next) xs'
                  ((hbs lsBody_s lsBody₂).get i' _ _)
                  (PValShapeEq.append_tup hGs
                    (freshPVals_shape (noneOptTup _) (toOptTup xs') next))
                  (hBodySim.append hDs) (next + _) (PEnv.updTup ρ next xs') fs pb
                  (hG.freshOptPVals xs') hF''
                  (hD_body.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ xs' hk))
                  hvb'' m'' hw'')
              i xs m' hF' hw_src
        · obtain ⟨hval_inl, rfl⟩ := attachCrossInlines_get_inline_some blkInl (b₂ lsNo₂) lsNo₂
            i F_jmp next_jmp a₀ e_out
            (buildCrossTargets_noInl_get next blkFacts Js_out i F_jmp next_jmp a₀) he_out
          have hNoShape : CrossLabelShape (Tup.zip lsNo₂ lsNo₂) :=
            (buildCrossTargets_self_sim next blkFacts Js_out).1
          have hGs_a0 := PValShapeEq.append_tup hGs (pValShapeEq_trel_refl a₀)
          have hval_inl_s : validateCrossInlineHead 16 next_jmp
              (F_jmp.filter (boolFactScoped next_jmp)) ((bs lsNo₂).get i a₀) = true := by
            rw [validateCrossInlineHead_eq 16 ((hbs lsNo₂ lsNo₂).get i a₀ a₀)
              hGs_a0 (hNoShape.append hDs.1) next_jmp (F_jmp.filter (boolFactScoped next_jmp))]
            exact hval_inl
          exact rewriteCrossInlineHead_wp 16 ((hb lsNo₂ Js_src).get i a₀ xs)
            ((hbs lsNo₂ lsNo₂).get i a₀ a₀) hGs_a0
            (hNoShape.append hDs.1) next_jmp ρ_jmp (F_jmp.filter (boolFactScoped next_jmp))
            (hGa₀.append_left (hG.mono (hBaseEq ▸ hle) (hBaseEq ▸ hag)))
            (hF_jmp.filter _) (hD_no.mono (hBaseEq ▸ hle) (hBaseEq ▸ hag))
            hval_inl_s m' hw_src
      exact ihk lsBody₂ Js_src (hks lsBody_s lsBody₂) hGs (hBodySim.append hDs)
        next ρ F pk hG hF hD_body hvalk m (hw Js_src hcl_src)
    | _ => cases hval

end CondThreadOptImpl

open CondThreadOpt CondThreadOptImpl

/-- `Func.crossWithPlan` refines `Func.wp` / `Func.spec` when `f` is well-formed. -/
public theorem Func.crossWithPlan_spec {as rs : List Ty} (plan : CrossPlan) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.crossWithPlan plan f) xs m Q X := by
  dsimp only [Func.crossWithPlan]
  cases hval : validateCrossPlan as.length [] plan
      (f (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs)
        (freshOptPVals as (Tup.units as) 0)) with
  | true =>
    rw [ite_eq_left rfl]
    have hwf := hf (PVal (CTOptV Val)) Val (CrossLabel Val Cont rs) Cont
      (freshOptPVals as xs 0) xs
    have hwk := hf (PVal (CTOptV UnitV)) (PVal (CTOptV Val))
      (CrossLabel UnitV (fun _ => Unit) rs) (CrossLabel Val Cont rs)
      (freshOptPVals as (Tup.units as) 0) (freshOptPVals as xs 0)
    have hwfs := hf (PVal (CTOptV Val)) (PVal (CTOptV Val))
      (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)
      (freshOptPVals as xs 0) (freshOptPVals as xs 0)
    have hval_s : validateCrossPlan as.length [] plan
        (f (PVal (CTOptV Val)) (CrossLabel Val Cont rs) (freshOptPVals as xs 0)) = true := by
      rw [← validateCrossPlan_eq hwk (freshOptPVals_shape (Tup.units as) xs 0)
        (And.intro (fun _ hp => by cases hp) (fun _ hp => by cases hp)) as.length [] plan]
      exact hval
    have hG0 := PGoodOptCtx.freshOptPVals (ρ := fun _ => none) (b := 0) (G := [])
      (And.intro (fun _ hp => by cases hp) (fun _ hp => by cases hp)) xs
    rw [Nat.zero_add, List.append_nil] at hG0
    exact rewriteCrossPlan_wp_aux hwf hwfs
      (freshOptPVals_shape xs xs 0)
      (And.intro (fun _ hp => by cases hp) (fun _ hp => by cases hp))
      as.length (PEnv.updTup (fun _ => none) 0 xs) [] plan hG0 FactsOk.nil
      (fun _ hp => nomatch hp) hval_s m h
  | false =>
    rw [ite_eq_right Bool.false_ne_true]; exact h

/-- `Func.crossOptOnce` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
public theorem Func.crossOptOnce_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.crossOptOnce f) xs m Q X :=
  Func.crossWithPlan_spec _ (Func.wf_of_denote (reifyFunc f) rfl) (Func.renorm_spec hf h)

/-- `Func.pathCondOpt` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
public theorem Func.pathCondOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.pathCondOpt f) xs m Q X := by
  delta Func.pathCondOpt; dsimp only
  cases tflatHasGroup (reifyFunc f) with
  | true =>
    rw [ite_eq_left rfl]
    exact Func.crossOptOnce_spec (Func.crossOptOnce_wf (denoteFunc (reifyFunc f)))
      (Func.crossOptOnce_spec (Func.wf_of_denote (reifyFunc f) rfl) (Func.renorm_spec hf h))
  | false =>
    rw [ite_eq_right Bool.false_ne_true]; exact Func.pathCondOptCore_spec hf h

/-- `Func.pathCondOptWith` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
public theorem Func.pathCondOptWith_spec (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.pathCondOptWith plans? f) xs m Q X := by
  delta Func.pathCondOptWith
  cases plans? with
  | none => exact Func.pathCondOpt_spec hf h
  | some ps =>
    dsimp only
    cases tflatHasGroup (reifyFunc f) with
    | true =>
      rw [ite_eq_left rfl]
      have hwf0 : (denoteFunc (as := as) (reifyFunc f)).Wf := Func.wf_of_denote (reifyFunc f) rfl
      have hwf1 := Func.crossWithPlan_wf ps.1 hwf0
      have hs1 := Func.crossWithPlan_spec ps.1 hwf0 (Func.renorm_spec hf h)
      exact Func.crossWithPlan_spec ps.2 (Func.wf_of_denote _ rfl) (Func.renorm_spec hwf1 hs1)
    | false =>
      rw [ite_eq_right Bool.false_ne_true]; exact Func.pathCondOptCore_spec hf h

end LeanQbe.T
