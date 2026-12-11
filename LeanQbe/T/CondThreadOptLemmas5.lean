module

public import LeanQbe.T.CondThreadOptLemmas4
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
    CrossWpD Γ Q X ρ next (H ++ D) := fun p hp =>
  (List.mem_append.1 hp).elim (hH p) (hD p)

private theorem plainCrossLabelsSome_wpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ : PEnv) (next : Nat) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    CrossWpD Γ Q X ρ next (Tup.zip (plainCrossLabelsSome (V := Val) (rs := rs) next Js) Js)
  | [], (), _, hp => nomatch hp
  | _ :: _, (_, Js), p, hp => by
    cases hp with
    | head =>
      refine ⟨Nat.le_refl _, fun _ _ _ hJ => hJ,
        fun _ _ _ _ _ _ _ he => by cases he⟩
    | tail _ hp' => exact plainCrossLabelsSome_wpD Γ Q X ρ next Js p hp'

private theorem pInfo_unoptArg {t : Ty} (a : Arg (PVal (CTOptV Val)) t) :
    pInfo (unoptArg a) = pInfo a := by
  cases a <;> rfl

private theorem validateCrossTail_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => validateCrossTail next F (k res))
        (fun _ wrap => validateCrossTail (next + ts.length) F (k (wrap (noneOptTup ts)))) := by
  cases h : pcStep op F next <;>
    (delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]; rw [h])

private theorem validateCrossTail_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (t : Ty) (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.load t a k) =
      validateCrossTail (next + 1) F (k (PVal.fresh t none next)) := by
  delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]

private theorem validateCrossTail_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.store v a k) = validateCrossTail next F k := by
  delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]

private theorem validateCrossTail_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.call f (hint := hint) args k) =
      validateCrossTail (next + bs.length) F (k (freshPVals bs (noneOptTup bs) next)) := by
  delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]

private theorem validateCrossTail_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.callTable tbl idx args k) =
      validateCrossTail (next + bs.length) F (k (freshPVals bs (noneOptTup bs) next)) := by
  delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]

private theorem validateCrossTail_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (validateCrossTail next (pushFacts (pInfo c).tf F) t &&
          validateCrossTail next (pushFacts (pInfo c).ff F) e)
        (fun bv => Bool.casesOn bv (validateCrossTail next F e) (validateCrossTail next F t)) := by
  cases h : resolveBool? F c with
  | none => delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]; rw [h]
  | some bv =>
    cases bv <;> (delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]; rw [h])

private theorem validateCrossTail_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (j : CrossLabel V L rs ts)
    (args : Tup (Arg (PVal (CTOptV V))) ts) :
    validateCrossTail next F (.jump j args) =
      (j.target.baseD ≤ next &&
        factsImpliedAtJump j.target.baseD F (resolveBoolArgs F args) j.target.reqFacts) := rfl

private theorem rewriteCrossTail_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => rewriteCrossTail next F (k res))
        (fun op' wrap =>
          Option.casesOn (toRealOp? op') .hlt fun rop' =>
            .let_ rop' fun xs =>
              rewriteCrossTail (next + ts.length) F (k (wrap (toOptTup xs)))) := by
  cases h : pcStep op F next with
  | elim res => delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]
  | emit op' wrap =>
    cases hro : toRealOp? op' <;>
      (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]; dsimp only;
       rw [hro])

private theorem rewriteCrossTail_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (t : Ty) (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.load t a k) =
      Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
        .load t ra fun v => rewriteCrossTail (next + 1) F (k (PVal.fresh t (some v) next)) := by
  cases hr : toRealArg? (pOut a) <;>
    (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hr])

private theorem rewriteCrossTail_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.store v a k) =
      Option.casesOn (toRealArg? (pOut v)) .hlt fun rv =>
        Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
          .store rv ra (rewriteCrossTail next F k) := by
  cases hrv : toRealArg? (pOut v) <;> cases hra : toRealArg? (pOut a) <;>
    (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hrv, hra])

private theorem rewriteCrossTail_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.call f (hint := hint) args k) =
      Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
        .call f (hint := hint) rargs fun xs =>
          rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next)) := by
  cases hr : toRealArgs? (tupPOut args) <;>
    (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hr])

private theorem rewriteCrossTail_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.callTable tbl idx args k) =
      Option.casesOn (toRealArg? (pOut idx)) .hlt fun ridx =>
        Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
          .callTable tbl ridx rargs fun xs =>
            rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next)) := by
  cases hi : toRealArg? (pOut idx) <;> cases hr : toRealArgs? (tupPOut args) <;>
    (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hi, hr])

private theorem rewriteCrossTail_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (Option.casesOn (toRealArg? (pOut c)) .hlt fun rc =>
          .jnz rc (rewriteCrossTail next (pushFacts (pInfo c).tf F) t)
            (rewriteCrossTail next (pushFacts (pInfo c).ff F) e))
        (fun bv => Bool.casesOn bv (rewriteCrossTail next F e) (rewriteCrossTail next F t)) := by
  cases h1 : resolveBool? F c with
  | none =>
    cases h2 : toRealArg? (pOut c) <;>
      (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h1, h2])
  | some bv =>
    cases bv <;>
      (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h1])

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
    cases hwf_s with
    | let_ hop_s hk_s =>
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
                (PValShapeEq.append_tup hGs
                  (pRelG_shape_trel (hws (noneOptTup ts) (toOptTup ys))))
                hDs (next + ts.length) (PEnv.updTup ρ next ys) F hG' (hF.updTup ys)
                (hD.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ ys hk))
                hval m hk3) hopw
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    exact False.elim hw
  | load t ha _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m ⟨v, hv, hk⟩
    cases hwf_s with
    | load _ _ hk_s =>
      obtain ⟨ra, hra, hvala, _⟩ := argRel_pGoodOpt hG ha
      rw [validateCrossTail_load] at hval
      rw [rewriteCrossTail_load, hra]
      dsimp only [wp]; rw [hvala]
      exact ⟨v, hv, ih (PVal.fresh t (some v) next) v (hk_s _ _)
        (PValShapeEq.cons_of hGs (pValShapeEq_freshOne t _ _ next)) hDs
        (next + 1) (PEnv.upd ρ next v) F (hG.freshOne v) (hF.updTup (ts := [t]) (v, ()))
        (hD.mono (Nat.le_add_right _ 1) (fun _ hk => PEnv.upd_ne ρ v (by omega))) hval m hk⟩
  | store hv ha _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m ⟨hok, hk⟩
    cases hwf_s with
    | store _ _ hk_s =>
      obtain ⟨rv, hrv, hvalv, _⟩ := argRel_pGoodOpt hG hv
      obtain ⟨ra, hra, hvala, _⟩ := argRel_pGoodOpt hG ha
      rw [validateCrossTail_store] at hval
      rw [rewriteCrossTail_store, hrv, hra]
      dsimp only [wp]; rw [hvalv, hvala]
      exact ⟨hok, ih hk_s hGs hDs next ρ F hG hF hD hval _ hk⟩
  | call f hargs _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m ⟨P, E, hΓ, hP, hE⟩
    cases hwf_s with
    | call _ _ hk_s =>
      obtain ⟨ra, hra, hvals⟩ := trel_pOut_opt_vals hG hargs
      rw [validateCrossTail_call] at hval
      rw [rewriteCrossTail_call, hra]
      dsimp only [wp]; rw [hvals]
      exact ⟨P, E, hΓ, fun r m' hp =>
        ih (freshOptPVals _ r next) r (hk_s _ _)
          (PValShapeEq.append_tup hGs (freshPVals_shape (noneOptTup _) (toOptTup r) next)) hDs
          (next + _) (PEnv.updTup ρ next r) F (hG.freshOptPVals r) (hF.updTup r)
          (hD.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ r hk)) hval m' (hP r m' hp),
        hE⟩
  | callTable tbl hidx hargs _ ih =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m ⟨f, hf, P, E, hΓ, hP, hE⟩
    cases hwf_s with
    | callTable _ _ _ hk_s =>
      obtain ⟨ri, hri, hvali, _⟩ := argRel_pGoodOpt hG hidx
      obtain ⟨ra, hra, hvals⟩ := trel_pOut_opt_vals hG hargs
      rw [validateCrossTail_callTable] at hval
      rw [rewriteCrossTail_callTable, hri, hra]
      dsimp only [wp]; rw [hvali, hvals]
      exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
        ih (freshOptPVals _ r next) r (hk_s _ _)
          (PValShapeEq.append_tup hGs (freshPVals_shape (noneOptTup _) (toOptTup r) next)) hDs
          (next + _) (PEnv.updTup ρ next r) F (hG.freshOptPVals r) (hF.updTup r)
          (hD.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ r hk)) hval m' (hP r m' hp),
        hE⟩
  | stackalloc _ _ _ _ _ _ =>
    intro G_s D_s e_s hwf_s _ _ _ _ _ _ _ _ hval
    cases hwf_s; cases hval
  | jnz hc _ _ iht ihe =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m hw
    cases hwf_s with
    | jnz hc_s ht_s he_s =>
      rw [validateCrossTail_jnz] at hval
      rw [pRelArg_resolveBool?_eq (pRelG_of_shape hGs) F hc_s] at hval
      rw [rewriteCrossTail_jnz]
      cases hres : resolveBool? F _
      · obtain ⟨rc, hrc, hvalc, hgc⟩ := argRel_pGoodOpt hG hc
        rw [hres] at hval; dsimp only at hval ⊢
        rw [Bool.and_eq_true] at hval
        rw [(argRel_pRel (pRelG_of_shape hGs) hc_s).2] at hval
        rw [hrc]; dsimp only [wp]; rw [hvalc]
        exact ⟨fun ht => iht ht_s hGs hDs next ρ (pushFacts (pInfo _).tf F) hG
            (FactsOk.take 48 ((pInfo_unoptArg _ ▸ hgc.2.2.1.1 ht).append hF))
            hD hval.1 m (hw.1 ht),
          fun hf => ihe he_s hGs hDs next ρ (pushFacts (pInfo _).ff F) hG
            (FactsOk.take 48 ((pInfo_unoptArg _ ▸ hgc.2.2.1.2 hf).append hF))
            hD hval.2 m (hw.2 hf)⟩
      · rename_i bv
        rw [hres] at hval; dsimp only at hval ⊢
        have hbv := resolveBool?_opt_sound hF hG hc hres
        cases bv with
        | false => exact ihe he_s hGs hDs next ρ F hG hF hD hval m (hw.2 hbv)
        | true => exact iht ht_s hGs hDs next ρ F hG hF hD hval m (hw.1 hbv)
  | @jump _ _ _ l₂ _ args₂ _ hj hargs =>
    intro G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m hw
    cases hwf_s with
    | @jump _ _ _ ls _ args_s _ hj_s hargs_s =>
      obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hargs
      rw [validateCrossTail_jump] at hval
      rw [Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hb_eq, hr_eq⟩ := hDs _ hj_s
      obtain ⟨_, htgt, _⟩ := hD _ hj
      have hsh := trel_toPVals_resolveBoolArgs_shape hGs F hargs_s
      have himp : factsImpliedAtJump l₂.target.baseD F (resolveBoolArgs F args₂)
          l₂.target.reqFacts = true := by
        rw [← hb_eq, ← hr_eq, ← factsImpliedAtJump_shape_eq _ F hsh]
        exact hval.2
      have hF_tgt := factsImpliedAtJump_opt_sound hF hG hargs himp
      dsimp only [wp] at hw
      have hjl := htgt (vals r) (hvals ▸ hF_tgt) m (hvals ▸ hw)
      dsimp only [rewriteCrossTail]
      rw [hr]
      cases hout : l₂.target.out <;> rw [hout] at hjl
      · cases hjl
      · exact hjl
  | ret hvs =>
    intro _ _ _ _ _ _ _ ρ F hG hF _ _ m hw
    obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hvs
    dsimp only [rewriteCrossTail]; rw [hr]; dsimp only [wp]; rw [hvals]; exact hw
  | exit f hargs =>
    intro _ _ _ _ _ _ _ ρ F hG hF _ _ m hw
    obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hargs
    dsimp only [rewriteCrossTail]; rw [hr]; dsimp only [wp]; rw [hvals]; exact hw
  | hlt => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact hw
  | group _ _ _ _ =>
    intro _ _ _ hwf_s _ _ _ _ _ _ _ _ hval
    cases hwf_s with
    | group _ _ => cases hval

private theorem rewriteCrossTailB_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (PVal (CTOptV Val)) Val} {D : Ctx (CrossLabel Val Cont rs) Cont}
    {G_s : Ctx (PVal (CTOptV Val)) (PVal (CTOptV Val))}
    {D_s : Ctx (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)} :
    {sig : List (List Ty)} →
    {bs₂ : Blocks (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs sig} →
    {bs₃ : Blocks Val Cont rs sig} →
    {bs_s : Blocks (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs sig} →
    WfB G D bs₂ bs₃ → WfB G_s D_s bs_s bs₂ →
    (∀ p ∈ G_s, PValShapeEq p.2.1 p.2.2) → CrossLabelShape D_s →
    (next : Nat) → (ρ : PEnv) → (F : List BoolFact) →
    PGoodOptCtx ρ next G → FactsOk ρ next F → CrossWpD Γ Q X ρ next D →
    validateCrossTailB next F bs_s = true →
    ∀ {ts} (i : Member ts sig) (xs : Tup Val ts) m,
    wp Γ Q X (bs₃.get i xs) m → wp Γ Q X ((rewriteCrossTailB next F bs₂).get i xs) m
  | [], .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _ => fun {_} i => nomatch i
  | _ :: _, .cons _ _, .cons _ _, .cons _ _, .cons hb hbs, .cons hb_s hbs_s,
      hGs, hDs, next, ρ, F, hG, hF, hD, hval => by
    intro i xs m hw
    dsimp only [validateCrossTailB] at hval
    rw [Bool.and_eq_true] at hval
    cases i with
    | here =>
      exact rewriteCrossTail_wp (hb (freshOptPVals _ xs next) xs)
        (hb_s (freshPVals _ (noneOptTup _) next) (freshOptPVals _ xs next))
        (PValShapeEq.append_tup hGs (freshPVals_shape (noneOptTup _) (toOptTup xs) next)) hDs
        (next + _) (PEnv.updTup ρ next xs) F (hG.freshOptPVals xs) (hF.updTup xs)
        (hD.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ xs hk)) hval.1 m hw
    | there i' =>
      exact rewriteCrossTailB_wp hbs hbs_s hGs hDs next ρ F hG hF hD hval.2 i' xs m hw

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
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hval
    cases hval
  | succ fuel ih_fuel =>
    intro G D e₂ e₃ hwf G_s D_s e_s hwf_s hGs hDs next ρ F hG hF hD hval m hw
    cases hwf with
    | @let_ _ _ ts op₂ _ k₂ k₃ hop hk =>
      cases hwf_s with
      | let_ hop_s hk_s =>
        cases hop with
        | @mk sig _ code args₂ args₃ hargs =>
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
                (PValShapeEq.append_tup hGs (pRelG_shape_trel hr)) hDs next ρ F hG' hF hD hval m
                hk3
            | emit _ hw_s =>
              rcases hstep with ⟨rop', hrop', hopw⟩
              dsimp only; rw [hrop']
              exact Op.wp_mono (fun ys ⟨hk3, hG'⟩ =>
                ih_fuel (hk _ ys) (hk_s _ _)
                  (PValShapeEq.append_tup hGs (pRelG_shape_trel (hw_s _ _))) hDs
                  (next + ts.length) (PEnv.updTup ρ next ys) F hG' (hF.updTup ys)
                  (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ ys hk'))
                  hval m hk3) hopw
    | @group _ _ innerSig b₂ b₃ k₂ k₃ hb hk =>
      cases hwf_s with
      | group hbs hks =>
        dsimp only [validateCrossInlineHead] at hval
        rw [Bool.and_eq_true] at hval
        dsimp only [rewriteCrossInlineHead, wp]
        intro Js_in hcl_in
        let lsNo := plainCrossLabelsNone (V := Val) (L := Cont) (rs := rs) next innerSig
        let lsSome := plainCrossLabelsSome (V := Val) (rs := rs) next Js_in
        have hDs' : CrossLabelShape (Tup.zip lsNo lsSome ++ D_s) :=
          (CrossLabelShape.plainNoneSome next Js_in).append hDs
        have hcl_src : Closed Γ Q X (b₃ Js_in) Js_in := by
          rw [closed_iff] at hcl_in ⊢
          intro ts i xs m' hw'
          exact hcl_in i xs m' (rewriteCrossTailB_wp (hb lsSome Js_in) (hbs lsNo lsSome) hGs hDs'
            next ρ F hG hF ((plainCrossLabelsSome_wpD Γ Q X ρ next Js_in).append hD)
            hval.1 i xs m' hw')
        exact ih_fuel (hk lsSome Js_in) (hks lsNo lsSome) hGs hDs'
          next ρ F hG hF ((plainCrossLabelsSome_wpD Γ Q X ρ next Js_in).append hD) hval.2 m
          (hw Js_in hcl_src)
    | jnz hc ht he =>
      cases hwf_s with
      | jnz hc_s ht_s he_s =>
        dsimp only [validateCrossInlineHead] at hval
        rw [pRelArg_resolveBool?_eq (pRelG_of_shape hGs) F hc_s] at hval
        dsimp only [rewriteCrossInlineHead]
        cases hres : resolveBool? F _
        · rw [hres] at hval; dsimp only at hval; cases hval
        · rename_i bv
          rw [hres] at hval
          have hbv := resolveBool?_opt_sound hF hG hc hres
          cases bv with
          | false =>
            dsimp only at hval
            exact rewriteCrossTail_wp he he_s hGs hDs next ρ F hG hF hD hval m (hw.2 hbv)
          | true =>
            dsimp only at hval
            exact rewriteCrossTail_wp ht ht_s hGs hDs next ρ F hG hF hD hval m (hw.1 hbv)
    | roAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _ | stackalloc _ _ _ _
    | jump _ _ | ret _ | exit _ _ | hlt =>
      cases hwf_s <;> cases hval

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

private theorem attachCrossInlines_targetsEq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) →
    (ls : Tup (CrossLabel V L rs) sig) →
    CrossTargetsEq ls (attachCrossInlines blkInl bs ls)
  | _, [], .nil, () => trivial
  | [], _ :: _, .cons _ bs, (_, ls) => ⟨rfl, attachCrossInlines_targetsEq [] bs ls⟩
  | inl :: inls, _ :: _, .cons b bs, (l, ls) => by
    refine ⟨?_, attachCrossInlines_targetsEq inls bs ls⟩
    cases inl <;> rfl

private theorem crossSrcConts_wpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ₀ : PEnv) (next₀ : Nat) :
    {sig : List (List Ty)} → (ls : Tup (CrossLabel Val Cont rs) sig) →
    (∀ q ∈ Tup.zip ls (crossSrcConts Γ Q X ρ₀ next₀ ls), q.2.1.target.baseD ≤ next₀) →
    CrossWpD Γ Q X ρ₀ next₀ (Tup.zip ls (crossSrcConts Γ Q X ρ₀ next₀ ls))
  | [], (), _, _, hp => nomatch hp
  | _ :: _, (l, ls), hbase, p, hp => by
    cases hp with
    | head =>
      refine ⟨hbase _ List.mem_cons_self, fun xs hF m hJ => hJ.1 hF,
        fun F_jmp next_jmp ρ_jmp a₀ e_out xs m he hle hag hF hG hJ =>
          hJ.2 F_jmp next_jmp ρ_jmp a₀ e_out he hle hag hF hG⟩
    | tail _ hp' =>
      exact crossSrcConts_wpD Γ Q X ρ₀ next₀ ls (fun _ hm => hbase _ (.tail _ hm)) p hp'

private theorem crossSrcConts_noInl_wpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ρ₀ : PEnv) (next₀ : Nat) :
    {sig : List (List Ty)} → (lsNo lsBody : Tup (CrossLabel Val Cont rs) sig) →
    (∀ {ts} (i : Member ts sig) F next a, (lsNo.get i).inline? F next a = none) →
    CrossTargetsEq lsNo lsBody →
    (∀ q ∈ Tup.zip lsNo (crossSrcConts Γ Q X ρ₀ next₀ lsBody), q.2.1.target.baseD ≤ next₀) →
    CrossWpD Γ Q X ρ₀ next₀ (Tup.zip lsNo (crossSrcConts Γ Q X ρ₀ next₀ lsBody))
  | [], (), (), _, _, _, _, hp => nomatch hp
  | _ :: _, (l₁, ls₁), (l₂, ls₂), hno, ⟨ht, hts⟩, hbase, p, hp => by
    cases hp with
    | head =>
      refine ⟨hbase _ List.mem_cons_self, fun xs hF m hJ =>
          by rw [ht]; exact hJ.1 (ht ▸ hF),
        fun F_jmp next_jmp ρ_jmp a₀ e_out _ _ he => by
          have hnone : l₁.inline? F_jmp next_jmp a₀ = none := hno .here F_jmp next_jmp a₀
          rw [hnone] at he; cases he⟩
    | tail _ hp' =>
      exact crossSrcConts_noInl_wpD Γ Q X ρ₀ next₀ ls₁ ls₂ (fun i => hno (.there i)) hts
        (fun _ hm => hbase _ (.tail _ hm)) p hp'

private theorem buildCrossTargets_noInl_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) : (bfs : List (List BoolFact)) → {sig : List (List Ty)} → (Js : Tup L sig) →
    ∀ {ts} (i : Member ts sig) F n a,
      ((buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js).get i).inline? F n a = none
  | _, [], (), _, i, _, _, _ => nomatch i
  | _bfs, _ :: _, (_, _Js), _, .here, _, _, _ => rfl
  | bfs, _ :: _, (_, Js), _, .there i, F, n, a =>
    buildCrossTargets_noInl_get next bfs.tail Js i F n a

private theorem buildCrossTargets_base_le {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) : (bfs : List (List BoolFact)) → {sig : List (List Ty)} → (Js : Tup L sig) →
    (Js2 : Tup Cont sig) →
    ∀ q ∈ Tup.zip (buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js) Js2,
      q.2.1.target.baseD ≤ next
  | _, [], (), (), _, hq => nomatch hq
  | bfs, _ :: _, (_, Js), (_, Js2), _, hq => by
    cases hq with
    | head => exact Nat.le_refl _
    | tail _ hq' => exact buildCrossTargets_base_le next bfs.tail Js Js2 _ hq'

private theorem attachCrossInlines_base_le {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} : (blkInl : List Bool) → {sig : List (List Ty)} →
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) →
    (ls : Tup (CrossLabel V L rs) sig) → (Js : Tup Cont sig) →
    (∀ q ∈ Tup.zip ls Js, q.2.1.target.baseD ≤ next) →
    ∀ q ∈ Tup.zip (attachCrossInlines blkInl bs ls) Js, q.2.1.target.baseD ≤ next
  | _, [], .nil, (), (), _, _, hq => nomatch hq
  | [], _ :: _, .cons _ bs, (_, ls), (_, Js), hbase, q, hq => by
    cases hq with
    | head => exact hbase _ List.mem_cons_self
    | tail _ hq' =>
      exact attachCrossInlines_base_le [] bs ls Js (fun _ hm => hbase _ (.tail _ hm)) q hq'
  | inl :: inls, _ :: _, .cons _ bs, (l, ls), (_, Js), hbase, q, hq => by
    cases hq with
    | head =>
      have hl := hbase _ List.mem_cons_self
      cases inl <;> exact hl
    | tail _ hq' =>
      exact attachCrossInlines_base_le inls bs ls Js (fun _ hm => hbase _ (.tail _ hm)) q hq'

private theorem attachCrossInlines_get_inline_some {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) →
    (ls : Tup (CrossLabel V L rs) sig) →
    ∀ {ts} (i : Member ts sig) F₀ next₀ (a₀ : Tup (PVal (CTOptV V)) ts) e_out,
      (ls.get i).inline? F₀ next₀ a₀ = none →
      ((attachCrossInlines blkInl bs ls).get i).inline? F₀ next₀ a₀ = some e_out →
      validateCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (bs.get i a₀) = true ∧
      e_out = rewriteCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (bs.get i a₀)
  | _, [], .nil, (), _, i, _, _, _, _, _, _ => nomatch i
  | [], _ :: _, .cons _ _, (l, _), _, .here, F₀, next₀, a₀, e_out, hno, hs => by
    change l.inline? F₀ next₀ a₀ = none at hno
    change l.inline? F₀ next₀ a₀ = some e_out at hs
    rw [hno] at hs; cases hs
  | [], _ :: _, .cons _ bs, (_, ls), _, .there i, F₀, next₀, a₀, e_out, hno, hs =>
    attachCrossInlines_get_inline_some [] bs ls i F₀ next₀ a₀ e_out hno hs
  | inl :: _, _ :: _, .cons b _, (l, _), _, .here, F₀, next₀, a₀, e_out, hno, hs => by
    cases inl
    · change (tryMakeCrossInline false b l).inline? F₀ next₀ a₀ = none at hno
      change (tryMakeCrossInline false b l).inline? F₀ next₀ a₀ = some e_out at hs
      dsimp only [tryMakeCrossInline] at hno hs
      rw [Bool.not_false, ite_eq_left rfl] at hno hs
      rw [hno] at hs; cases hs
    · change (tryMakeCrossInline true b l).inline? F₀ next₀ a₀ = some e_out at hs
      dsimp only [tryMakeCrossInline] at hs
      rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at hs
      dsimp only at hs
      cases hval : validateCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (b a₀) with
      | false => rw [hval, ite_eq_right Bool.false_ne_true] at hs; cases hs
      | true => rw [hval, ite_eq_left rfl] at hs; cases hs; exact ⟨hval, rfl⟩
  | _ :: inls, _ :: _, .cons _ bs, (_, ls), _, .there i, F₀, next₀, a₀, e_out, hno, hs =>
    attachCrossInlines_get_inline_some inls bs ls i F₀ next₀ a₀ e_out hno hs

private theorem buildCrossTargets_self_sim {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) :
    {sig : List (List Ty)} → (Js : Tup L sig) →
    CrossLabelSim (Tup.zip (buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js)
      (buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js))
  | [], () => by constructor <;> intro _ hq <;> exact nomatch hq
  | _ :: _, (_, Js) => by
    have ih := buildCrossTargets_self_sim (V := V) (L := L) (rs := rs) next bfs.tail Js
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · cases hq with | head => exact ⟨rfl, rfl⟩ | tail _ hq' => exact ih.1 _ hq'
    · cases hq with | head => intro _ _ _ _ _; rfl | tail _ hq' => exact ih.2 _ hq'

private theorem validateCrossPlanB_cons {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {sig : List (List Ty)} (next : Nat) (bfs : List (List BoolFact))
    (pb : CrossPlan) (pbs : CrossPlanB)
    (b : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) :
    validateCrossPlanB next bfs (.cons pb pbs) (.cons b bs) =
      (validateCrossPlan (next + ts.length) (bfs.headD []) pb
          (b (freshPVals ts (noneOptTup ts) next)) &&
        validateCrossPlanB next bfs.tail pbs bs) := rfl

private theorem crossSrcConts_closed_targets {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (next : Nat) (ρ_grp : PEnv) :
    (bfs : List (List BoolFact)) → (pbs : CrossPlanB) → {sig : List (List Ty)} →
    (bk : Blocks (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs sig) →
    (b₂ : Blocks (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs sig) →
    (b₃ : Blocks Val Cont rs sig) →
    (Js_out : Tup Cont sig) →
    (lsNo lsBody : Tup (CrossLabel Val Cont rs) sig) →
    CrossTargetsEq lsNo lsBody →
    lsNo = buildCrossTargets next bfs Js_out →
    validateCrossPlanB next bfs pbs bk = true →
    Closed Γ Q X (rewriteCrossPlanB next bfs pbs b₂) Js_out →
    (∀ {ts} (i : Member ts sig) pb fs (xs : Tup Val ts),
      FactsOk (PEnv.updTup ρ_grp next xs) (next + ts.length) fs →
      validateCrossPlan (next + ts.length) fs pb
        (bk.get i (freshPVals ts (noneOptTup ts) next)) = true →
      ∀ m, wp Γ Q X (b₃.get i xs) m →
      wp Γ Q X
        (rewriteCrossPlan (next + ts.length) fs pb (b₂.get i (freshOptPVals ts xs next))) m) →
    ∀ {ts} (i : Member ts sig) xs m,
      FactsOk (PEnv.updTup ρ_grp (lsBody.get i).target.baseD xs)
        ((lsBody.get i).target.baseD + ts.length) (lsBody.get i).target.reqFacts →
      wp Γ Q X (b₃.get i xs) m →
      match (lsBody.get i).target.out with | some jl => jl xs m | none => False
  | _, _, [], .nil, .nil, .nil, (), (), (), _, _, _, _, _, _, i => nomatch i
  | _, .nil, _ :: _, .cons _ _, .cons _ _, .cons _ _, _, _, _, _, _, hval, _, _, _, _ =>
    False.elim (Bool.false_ne_true hval)
  | bfs, .cons pb pbs, ts :: _, .cons _ bk', .cons _ b₂', .cons _ b₃', (J_out, Js_out),
      (lno, lsNo), (lb, lsBody), ⟨hteq, hteqs⟩, hbt, hval, hcl, hblk, _, i => by
    dsimp only [buildCrossTargets] at hbt
    rcases Prod.mk.inj hbt with ⟨rfl, hls⟩
    rw [validateCrossPlanB_cons] at hval
    rw [Bool.and_eq_true] at hval
    cases i with
    | here =>
      intro xs m hF hw3
      change FactsOk (PEnv.updTup ρ_grp lb.target.baseD xs)
        (lb.target.baseD + ts.length) lb.target.reqFacts at hF
      change match lb.target.out with | some jl => jl xs m | none => False
      rw [← hteq] at hF ⊢
      have hw2 := hblk .here pb (bfs.headD []) xs hF hval.1 m hw3
      exact hcl.1 xs m hw2
    | there i' =>
      exact crossSrcConts_closed_targets next ρ_grp bfs.tail pbs bk' b₂' b₃' Js_out lsNo lsBody
        hteqs hls hval.2 hcl.2 (fun j => hblk (.there j)) i'

private theorem pValShapeEq_trel_refl {V : Ty → Type} :
    {ts : List Ty} → (a : Tup (PVal V) ts) → TRel (fun _ => PValShapeEq) a a
  | [], () => .nil
  | _ :: _, (x, xs) => .cons (pValShapeEq_refl x) (pValShapeEq_trel_refl xs)

private theorem buildCrossTargets_base_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) : (bfs : List (List BoolFact)) → {sig : List (List Ty)} → (Js : Tup L sig) →
    ∀ {ts} (i : Member ts sig),
      ((buildCrossTargets (V := V) (L := L) (rs := rs) next bfs Js).get i).target.baseD = next
  | _, [], (), _, i => nomatch i
  | _bfs, _ :: _, (_, _Js), _, .here => rfl
  | bfs, _ :: _, (_, Js), _, .there i => buildCrossTargets_base_eq next bfs.tail Js i

private theorem attachCrossInlines_base_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) : (blkInl : List Bool) → {sig : List (List Ty)} →
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) →
    (ls : Tup (CrossLabel V L rs) sig) →
    (∀ {ts} (i : Member ts sig), (ls.get i).target.baseD = next) →
    ∀ {ts} (i : Member ts sig), ((attachCrossInlines blkInl bs ls).get i).target.baseD = next
  | _, [], .nil, (), _, _, i => nomatch i
  | [], _ :: _, .cons _ bs, (_, ls), h, _, .here => h .here
  | [], _ :: _, .cons _ bs, (_, ls), h, _, .there i =>
    attachCrossInlines_base_eq next [] bs ls (fun j => h (.there j)) i
  | inl :: _, _ :: _, .cons _ _, (_, _), h, _, .here => by
    cases inl <;> exact h .here
  | _ :: inls, _ :: _, .cons _ bs, (_, ls), h, _, .there i =>
    attachCrossInlines_base_eq next inls bs ls (fun j => h (.there j)) i

private theorem validateCrossPlan_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => validateCrossPlan next F pk (k res))
        (fun _ wrap => validateCrossPlan (next + ts.length) F pk (k (wrap (noneOptTup ts)))) := by
  cases h : pcStep op F next <;>
    (delta validateCrossPlan; dsimp only [CrossPlan.brecOn, validateCrossPlan._f]; rw [h])

private theorem validateCrossPlan_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (t : Ty)
    (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.load t a k) =
      validateCrossPlan (next + 1) F pk (k (PVal.fresh t none next)) := rfl

private theorem validateCrossPlan_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.store v a k) = validateCrossPlan next F pk k := rfl

private theorem validateCrossPlan_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.call f (hint := hint) args k) =
      validateCrossPlan (next + bs.length) F pk (k (freshPVals bs (noneOptTup bs) next)) := rfl

private theorem validateCrossPlan_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.callTable tbl idx args k) =
      validateCrossPlan (next + bs.length) F pk (k (freshPVals bs (noneOptTup bs) next)) := rfl

private theorem validateCrossPlan_stackalloc {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pb pk : CrossPlan) (size align : Nat) {ts : List Ty}
    (body : PVal (CTOptV V) i64 → CrossLabel V L rs ts →
      Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node2 pb pk) (.stackalloc size align body k) =
      (validateCrossPlan (next + 1) F pb
          (body (PVal.fresh i64 none next) ⟨⟨none, next, []⟩, fun _ _ _ => none⟩) &&
        validateCrossPlan (next + ts.length) F pk (k (freshPVals ts (noneOptTup ts) next))) :=
  rfl

private theorem validateCrossPlan_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pt pe : CrossPlan) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node2 pt pe) (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (validateCrossPlan next (pushFacts (pInfo c).tf F) pt t &&
          validateCrossPlan next (pushFacts (pInfo c).ff F) pe e)
        (fun bv => Bool.casesOn bv
          (validateCrossPlan next F pe e) (validateCrossPlan next F pt t)) := by
  cases h : resolveBool? F c with
  | none =>
    delta validateCrossPlan; dsimp only [CrossPlan.brecOn, validateCrossPlan._f]; rw [h]
  | some bv =>
    cases bv <;>
      (delta validateCrossPlan; dsimp only [CrossPlan.brecOn, validateCrossPlan._f]; rw [h])

private theorem validateCrossPlan_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (tryInl : Bool) (j : CrossLabel V L rs ts)
    (args : Tup (Arg (PVal (CTOptV V))) ts) :
    validateCrossPlan next F (.jump tryInl) (.jump j args) =
      let rargs := resolveBoolArgs F args
      Bool.casesOn tryInl
        (j.target.baseD ≤ next && factsImpliedAtJump j.target.baseD F rargs j.target.reqFacts)
        (Option.casesOn (j.inline? F next (toPVals rargs))
          (j.target.baseD ≤ next && factsImpliedAtJump j.target.baseD F rargs j.target.reqFacts)
          (fun _ => true)) := by
  cases tryInl with
  | false => rfl
  | true =>
    cases h : j.inline? F next (toPVals (resolveBoolArgs F args)) <;>
      (delta validateCrossPlan; dsimp only [CrossPlan.brecOn, validateCrossPlan._f];
        rw [h, ite_eq_left rfl])

private theorem validateCrossPlan_group {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} (next : Nat) (F : List BoolFact)
    (blkFacts : List (List BoolFact)) (blkInl : List Bool) (pbs : CrossPlanB) (pk : CrossPlan)
    (b : Tup (CrossLabel V L rs) sig → Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig)
    (k : Tup (CrossLabel V L rs) sig → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.group blkFacts blkInl pbs pk) (.group b k) =
      ((blkFacts.length == sig.length) &&
        (blkInl.length == sig.length) &&
        blkFactsScoped next sig blkFacts &&
        (let lsNo := buildCrossValidTargets next blkFacts sig
         let lsBody := attachCrossInlines blkInl (b lsNo) lsNo
         validateCrossPlanB next blkFacts pbs (b lsBody) &&
         validateCrossPlan next F pk (k lsBody))) := rfl

private theorem rewriteCrossPlan_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => rewriteCrossPlan next F pk (k res))
        (fun op' wrap =>
          Option.casesOn (toRealOp? op') .hlt fun rop' =>
            .let_ rop' fun xs =>
              rewriteCrossPlan (next + ts.length) F pk (k (wrap (toOptTup xs)))) := by
  cases h1 : pcStep op F next with
  | elim _ =>
    delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1]
  | emit op' _ =>
    cases h2 : toRealOp? op' <;>
      (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f];
        rw [h1]; dsimp only; rw [h2])

private theorem rewriteCrossPlan_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (t : Ty)
    (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.load t a k) =
      Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
        .load t ra fun v => rewriteCrossPlan (next + 1) F pk (k (PVal.fresh t (some v) next)) := by
  cases h : toRealArg? (pOut a) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h])

private theorem rewriteCrossPlan_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.store v a k) =
      Option.casesOn (toRealArg? (pOut v)) .hlt fun rv =>
        Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
          .store rv ra (rewriteCrossPlan next F pk k) := by
  cases h1 : toRealArg? (pOut v) <;> cases h2 : toRealArg? (pOut a) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1, h2])

private theorem rewriteCrossPlan_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.call f (hint := hint) args k) =
      Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
        .call f (hint := hint) rargs fun xs =>
          rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next)) := by
  cases h : toRealArgs? (tupPOut args) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h])

private theorem rewriteCrossPlan_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.callTable tbl idx args k) =
      Option.casesOn (toRealArg? (pOut idx)) .hlt fun ridx =>
        Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
          .callTable tbl ridx rargs fun xs =>
            rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next)) := by
  cases h1 : toRealArg? (pOut idx) <;> cases h2 : toRealArgs? (tupPOut args) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1, h2])

private theorem rewriteCrossPlan_stackalloc {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pb pk : CrossPlan) (size align : Nat) {ts : List Ty}
    (body : PVal (CTOptV V) i64 → CrossLabel V L rs ts →
      Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node2 pb pk) (.stackalloc size align body k) =
      .stackalloc size align
        (fun p ret =>
          rewriteCrossPlan (next + 1) F pb
            (body (PVal.fresh i64 (some p) next) ⟨⟨some ret, next, []⟩, fun _ _ _ => none⟩))
        (fun xs => rewriteCrossPlan (next + ts.length) F pk (k (freshOptPVals ts xs next))) := rfl

private theorem rewriteCrossPlan_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pt pe : CrossPlan) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node2 pt pe) (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (Option.casesOn (toRealArg? (pOut c)) .hlt fun rc =>
          .jnz rc
            (rewriteCrossPlan next (pushFacts (pInfo c).tf F) pt t)
            (rewriteCrossPlan next (pushFacts (pInfo c).ff F) pe e))
        (fun bv => Bool.casesOn bv
          (rewriteCrossPlan next F pe e) (rewriteCrossPlan next F pt t)) := by
  cases h1 : resolveBool? F c with
  | none =>
    cases h2 : toRealArg? (pOut c) <;>
      (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1, h2])
  | some bv =>
    cases bv <;>
      (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1])

private theorem rewriteCrossPlan_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (tryInl : Bool) (j : CrossLabel V L rs ts)
    (args : Tup (Arg (PVal (CTOptV V))) ts) :
    rewriteCrossPlan next F (.jump tryInl) (.jump j args) =
      let rargs := resolveBoolArgs F args
      let fb : Expr V L rs :=
        Option.casesOn j.target.out .hlt fun jl =>
          Option.casesOn (tupPOutReal? rargs) .hlt fun ra => .jump jl ra
      Bool.casesOn tryInl fb
        (Option.casesOn (j.inline? F next (toPVals rargs)) fb fun e => e) := by
  cases tryInl with
  | false =>
    cases h1 : j.target.out <;> cases h2 : tupPOutReal? (resolveBoolArgs F args) <;>
      (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f];
        rw [h1, h2, ite_eq_right Bool.false_ne_true])
  | true =>
    cases h0 : j.inline? F next (toPVals (resolveBoolArgs F args)) with
    | some _ =>
      delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]
      rw [h0, ite_eq_left rfl]
    | none =>
      cases h1 : j.target.out <;> cases h2 : tupPOutReal? (resolveBoolArgs F args) <;>
        (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f];
          rw [h0, h1, h2, ite_eq_left rfl])

private theorem rewriteCrossPlan_ret {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (vs : Tup (Arg (PVal (CTOptV V))) rs) :
    rewriteCrossPlan (L := L) next F .leaf (.ret vs) =
      Option.casesOn (tupPOutReal? (resolveBoolArgs F vs)) .hlt fun rvs => .ret rvs := by
  cases h : tupPOutReal? (resolveBoolArgs F vs) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h])

private theorem rewriteCrossPlan_exit {V : Ty → Type} {L : List Ty → Type} {rs as : List Ty}
    (next : Nat) (F : List BoolFact) (f : Sym) (args : Tup (Arg (PVal (CTOptV V))) as) :
    rewriteCrossPlan (L := L) (rs := rs) next F .leaf (.exit f args) =
      Option.casesOn (tupPOutReal? (resolveBoolArgs F args)) .hlt fun rargs => .exit f rargs := by
  cases h : tupPOutReal? (resolveBoolArgs F args) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h])

private theorem rewriteCrossPlan_group {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} {sig : List (List Ty)}
    (next : Nat) (F : List BoolFact) (blkFacts : List (List BoolFact))
    (blkInl : List Bool) (pbs : CrossPlanB) (pk : CrossPlan)
    (b : Tup (CrossLabel V L rs) sig → Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig)
    (k : Tup (CrossLabel V L rs) sig → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.group blkFacts blkInl pbs pk) (.group b k) =
      .group (fun Js =>
        let lsNo := buildCrossTargets next blkFacts Js
        let lsBody := attachCrossInlines blkInl (b lsNo) lsNo
        rewriteCrossPlanB next blkFacts pbs (b lsBody))
      (fun Js =>
        let lsNo := buildCrossTargets next blkFacts Js
        let lsBody := attachCrossInlines blkInl (b lsNo) lsNo
        rewriteCrossPlan next F pk (k lsBody)) := rfl

private theorem rewriteCrossPlan_wp_aux {Γ : Env} {rs : List Ty}
    {G : Ctx (PVal (CTOptV Val)) Val} {D : Ctx (CrossLabel Val Cont rs) Cont}
    {e₂ : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs} {e₃ : Expr Val Cont rs}
    (hwf : Wf G D e₂ e₃) :
    ∀ {Q : Post rs} {X : XPost}
      {Gk : Ctx (PVal (CTOptV UnitV)) (PVal (CTOptV Val))}
      {Dk : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (CrossLabel Val Cont rs)}
      {ek : Expr (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs}
      (_hwk : Wf Gk Dk ek e₂)
      {G_s : Ctx (PVal (CTOptV Val)) (PVal (CTOptV Val))}
      {D_s : Ctx (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)}
      {e_s : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs}
      (_hwf_s : Wf G_s D_s e_s e₂),
    (∀ p ∈ Gk, PValShapeEq p.2.1 p.2.2) → CrossLabelSim Dk →
    (∀ p ∈ G_s, PValShapeEq p.2.1 p.2.2) → CrossLabelSim D_s →
    ∀ next ρ F plan, PGoodOptCtx ρ next G → FactsOk ρ next F →
    CrossWpD Γ Q X ρ next D → validateCrossPlan next F plan ek = true →
    ∀ m, wp Γ Q X e₃ m → wp Γ Q X (rewriteCrossPlan next F plan e₂) m := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₂ _ k₂ k₃ hop _ ih =>
    intro Q X Gk Dk ek hwk G_s D_s e_s hwf_s hGk hDk hGs hDs next ρ F plan hG hF hD hval m hw
    cases hwk with
    | let_ hop_k hk_k =>
      cases hwf_s with
      | let_ hop_s hk_s =>
        cases hop with
        | @mk sig _ code args₂ _ hargs =>
          cases hop_k with
          | mk _ hargs_k =>
            cases hop_s with
            | mk _ hargs_s =>
              cases plan with
              | node1 pk =>
                have hrelk := pcStep_rel (pRelG_of_shape hGk) F next code hargs_k
                have hrels := pcStep_rel (pRelG_of_shape hGs) F next code hargs_s
                have hstep := pcStep_opt_wp hG hF hargs hw
                rw [validateCrossPlan_let] at hval; dsimp only [pcStep] at hval
                rw [rewriteCrossPlan_let]; dsimp only [pcStep]
                generalize pcStepAux code _ F next = st_k at hrelk hval
                generalize pcStepAux code args₂ F next = st_2 at hrelk hrels hstep ⊢
                generalize pcStepAux code _ F next = st_s at hrels
                cases hrelk with
                | elim hrk =>
                  cases hrels with
                  | elim hrs =>
                    rcases hstep with ⟨ys, hk3, hG'⟩
                    exact ih _ ys (hk_k _ _) (hk_s _ _)
                      (PValShapeEq.append_tup hGk (pRelG_shape_trel hrk)) hDk
                      (PValShapeEq.append_tup hGs (pRelG_shape_trel hrs)) hDs
                      next ρ F pk hG' hF hD hval m hk3
                | emit _ hwk' =>
                  cases hrels with
                  | emit _ hws' =>
                    rcases hstep with ⟨rop', hrop', hopw⟩
                    dsimp only; rw [hrop']
                    exact Op.wp_mono (fun ys ⟨hk3, hG'⟩ =>
                      ih _ ys (hk_k _ _) (hk_s _ _)
                        (PValShapeEq.append_tup hGk
                          (pRelG_shape_trel (hwk' (noneOptTup ts) (toOptTup ys))))
                        hDk
                        (PValShapeEq.append_tup hGs
                          (pRelG_shape_trel (hws' (toOptTup ys) (toOptTup ys))))
                        hDs (next + ts.length) (PEnv.updTup ρ next ys) F pk hG' (hF.updTup ys)
                        (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ ys hk'))
                        hval m hk3) hopw
              | _ => cases hval
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    exact False.elim hw
  | load t ha _ ih =>
    intro Q X Gk Dk ek hwk G_s D_s e_s hwf_s hGk hDk hGs hDs next ρ F plan hG hF hD hval m
      ⟨v, hv, hk⟩
    cases hwk with
    | load _ _ hk_k =>
      cases hwf_s with
      | load _ _ hk_s =>
        cases plan with
        | node1 pk =>
          obtain ⟨ra, hra, hvala, _⟩ := argRel_pGoodOpt hG ha
          rw [validateCrossPlan_load] at hval
          rw [rewriteCrossPlan_load, hra]
          dsimp only [wp]; rw [hvala]
          exact ⟨v, hv, ih (PVal.fresh t (some v) next) v
            (hk_k (PVal.fresh t none next) (PVal.fresh t (some v) next))
            (hk_s (PVal.fresh t (some v) next) (PVal.fresh t (some v) next))
            (PValShapeEq.cons_of hGk (pValShapeEq_freshOne t _ _ next)) hDk
            (PValShapeEq.cons_of hGs
              (pValShapeEq_freshOne (V₁ := CTOptV Val) (V₂ := CTOptV Val)
                t (some v) (some v) next)) hDs
            (next + 1) (PEnv.upd ρ next v) F pk (hG.freshOne v) (hF.updTup (ts := [t]) (v, ()))
            (hD.mono (Nat.le_add_right _ 1) (fun _ hk' => PEnv.upd_ne ρ v (by omega)))
            hval m hk⟩
        | _ => cases hval
  | store hv ha _ ih =>
    intro Q X Gk Dk ek hwk G_s D_s e_s hwf_s hGk hDk hGs hDs next ρ F plan hG hF hD hval m
      ⟨hok, hk⟩
    cases hwk with
    | store _ _ hk_k =>
      cases hwf_s with
      | store _ _ hk_s =>
        cases plan with
        | node1 pk =>
          obtain ⟨rv, hrv, hvalv, _⟩ := argRel_pGoodOpt hG hv
          obtain ⟨ra, hra, hvala, _⟩ := argRel_pGoodOpt hG ha
          rw [validateCrossPlan_store] at hval
          rw [rewriteCrossPlan_store, hrv, hra]
          dsimp only [wp]; rw [hvalv, hvala]
          exact ⟨hok, ih hk_k hk_s hGk hDk hGs hDs next ρ F pk hG hF hD hval _ hk⟩
        | _ => cases hval
  | call f hargs _ ih =>
    intro Q X Gk Dk ek hwk G_s D_s e_s hwf_s hGk hDk hGs hDs next ρ F plan hG hF hD hval m
      ⟨P, E, hΓ, hP, hE⟩
    cases hwk with
    | call _ _ hk_k =>
      cases hwf_s with
      | call _ _ hk_s =>
        cases plan with
        | node1 pk =>
          obtain ⟨ra, hra, hvals⟩ := trel_pOut_opt_vals hG hargs
          rw [validateCrossPlan_call] at hval
          rw [rewriteCrossPlan_call, hra]
          dsimp only [wp]; rw [hvals]
          exact ⟨P, E, hΓ, fun r m' hp =>
            ih (freshOptPVals _ r next) r (hk_k _ _) (hk_s _ _)
              (PValShapeEq.append_tup hGk (freshPVals_shape (noneOptTup _) (toOptTup r) next)) hDk
              (PValShapeEq.append_tup hGs (freshPVals_shape (toOptTup r) (toOptTup r) next)) hDs
              (next + _) (PEnv.updTup ρ next r) F pk (hG.freshOptPVals r) (hF.updTup r)
              (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ r hk'))
              hval m' (hP r m' hp), hE⟩
        | _ => cases hval
  | callTable tbl hidx hargs _ ih =>
    intro Q X Gk Dk ek hwk G_s D_s e_s hwf_s hGk hDk hGs hDs next ρ F plan hG hF hD hval m
      ⟨f, hf, P, E, hΓ, hP, hE⟩
    cases hwk with
    | callTable _ _ _ hk_k =>
      cases hwf_s with
      | callTable _ _ _ hk_s =>
        cases plan with
        | node1 pk =>
          obtain ⟨ri, hri, hvali, _⟩ := argRel_pGoodOpt hG hidx
          obtain ⟨ra, hra, hvals⟩ := trel_pOut_opt_vals hG hargs
          rw [validateCrossPlan_callTable] at hval
          rw [rewriteCrossPlan_callTable, hri, hra]
          dsimp only [wp]; rw [hvali, hvals]
          exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
            ih (freshOptPVals _ r next) r (hk_k _ _) (hk_s _ _)
              (PValShapeEq.append_tup hGk (freshPVals_shape (noneOptTup _) (toOptTup r) next)) hDk
              (PValShapeEq.append_tup hGs (freshPVals_shape (toOptTup r) (toOptTup r) next)) hDs
              (next + _) (PEnv.updTup ρ next r) F pk (hG.freshOptPVals r) (hF.updTup r)
              (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ r hk'))
              hval m' (hP r m' hp), hE⟩
        | _ => cases hval
  | @stackalloc _ _ size align ts _ _ _ k₃ _ _ ihb ihk =>
    intro Q X Gk Dk ek hwk G_s D_s e_s hwf_s hGk hDk hGs hDs next ρ F plan hG hF hD hval m
      ⟨hok, hw⟩
    cases hwk with
    | stackalloc _ _ hbody_k hk_k =>
      cases hwf_s with
      | stackalloc _ _ hbody_s hk_s =>
        cases plan with
        | node2 pb pk =>
          rw [validateCrossPlan_stackalloc] at hval; rw [Bool.and_eq_true] at hval
          rw [rewriteCrossPlan_stackalloc]; dsimp only [wp]
          refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
          have hdone₂ : ∀ res m_out,
              (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₃ res) m') →
              done res m_out :=
            fun res m_out ⟨m', hm', hkr⟩ =>
              hdone res m_out ⟨m', hm',
                ihk (freshOptPVals ts res next) res (hk_k _ _) (hk_s _ _)
                  (PValShapeEq.append_tup hGk
                    (freshPVals_shape (noneOptTup ts) (toOptTup res) next)) hDk
                  (PValShapeEq.append_tup hGs
                    (freshPVals_shape (toOptTup res) (toOptTup res) next)) hDs
                  (next + ts.length) (PEnv.updTup ρ next res) F pk (hG.freshOptPVals res)
                  (hF.updTup res)
                  (hD.mono (Nat.le_add_right _ _) (fun _ hk' => PEnv.updTup_lt ρ res hk'))
                  hval.2 m' hkr⟩
          have hDk_done : CrossLabelSim
              ([⟨ts, (⟨⟨none, next, []⟩, fun _ _ _ => none⟩ :
                  CrossLabel UnitV (fun _ => Unit) rs ts),
                (⟨⟨some done, next, []⟩, fun _ _ _ => none⟩ : CrossLabel Val Cont rs ts)⟩] :
                Ctx (CrossLabel UnitV (fun _ => Unit) rs) (CrossLabel Val Cont rs)) :=
            ⟨fun q hq => by rcases List.mem_singleton.1 hq with rfl; exact ⟨rfl, rfl⟩,
              fun q hq _ _ _ _ _ => by rcases List.mem_singleton.1 hq with rfl; rfl⟩
          have hDs_done : CrossLabelSim
              ([⟨ts, (⟨⟨some done, next, []⟩, fun _ _ _ => none⟩ : CrossLabel Val Cont rs ts),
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
            (hbody_k (PVal.fresh i64 none next) (PVal.fresh i64 (some p) next)
              ⟨⟨none, next, []⟩, fun _ _ _ => none⟩ ⟨⟨some done, next, []⟩, fun _ _ _ => none⟩)
            (hbody_s (PVal.fresh i64 (some p) next) (PVal.fresh i64 (some p) next)
              ⟨⟨some done, next, []⟩, fun _ _ _ => none⟩ ⟨⟨some done, next, []⟩, fun _ _ _ => none⟩)
            (PValShapeEq.cons_of hGk (pValShapeEq_freshOne i64 _ _ next)) hDk_done
            (PValShapeEq.cons_of hGs
              (pValShapeEq_freshOne (V₁ := CTOptV Val) (V₂ := CTOptV Val)
                i64 (some p) (some p) next)) hDs_done
            (next + 1) (PEnv.upd ρ next (t := i64) p) F pb
            (hG.freshOne (t := i64) p)
            (hF.updTup (ts := [i64]) (p, ()))
            hD_done hval.1 m_all (hw p bs hal hlen m_all hm done hdone₂)
        | _ => cases hval
  | jnz hc _ _ iht ihe =>
    intro Q X Gk Dk ek hwk G_s D_s e_s hwf_s hGk hDk hGs hDs next ρ F plan hG hF hD hval m hw
    cases hwk with
    | jnz hc_k ht_k he_k =>
      cases hwf_s with
      | jnz hc_s ht_s he_s =>
        cases plan with
        | node2 pt pe =>
          rw [validateCrossPlan_jnz] at hval
          rw [pRelArg_resolveBool?_eq (pRelG_of_shape hGk) F hc_k] at hval
          rw [rewriteCrossPlan_jnz]
          cases hres : resolveBool? F _
          · obtain ⟨rc, hrc, hvalc, hgc⟩ := argRel_pGoodOpt hG hc
            rw [hres] at hval; dsimp only at hval ⊢
            rw [Bool.and_eq_true] at hval
            rw [(argRel_pRel (pRelG_of_shape hGk) hc_k).2] at hval
            rw [hrc]; dsimp only [wp]; rw [hvalc]
            exact ⟨fun ht => iht ht_k ht_s hGk hDk hGs hDs next ρ (pushFacts (pInfo _).tf F)
                pt hG (FactsOk.take 48 ((pInfo_unoptArg _ ▸ hgc.2.2.1.1 ht).append hF))
                hD hval.1 m (hw.1 ht),
              fun hf => ihe he_k he_s hGk hDk hGs hDs next ρ (pushFacts (pInfo _).ff F)
                pe hG (FactsOk.take 48 ((pInfo_unoptArg _ ▸ hgc.2.2.1.2 hf).append hF))
                hD hval.2 m (hw.2 hf)⟩
          · rename_i bv
            rw [hres] at hval; dsimp only at hval ⊢
            have hbv := resolveBool?_opt_sound hF hG hc hres
            cases bv with
            | false => exact ihe he_k he_s hGk hDk hGs hDs next ρ F pe hG hF hD hval m (hw.2 hbv)
            | true => exact iht ht_k ht_s hGk hDk hGs hDs next ρ F pt hG hF hD hval m (hw.1 hbv)
        | _ => cases hval
  | @jump _ _ _ l₂ _ args₂ _ hj hargs =>
    intro Q X Gk Dk ek hwk _ _ _ _ hGk hDk _ _ next ρ F plan hG hF hD hval m hw
    cases hwk with
    | @jump _ _ _ lk _ args_k _ hj_k hargs_k =>
      cases plan with
      | jump tryInl =>
        obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hargs
        have hsh := trel_toPVals_resolveBoolArgs_shape hGk F hargs_k
        have hsub_base : ∀ (hb : lk.target.baseD ≤ next ∧
              factsImpliedAtJump lk.target.baseD F (resolveBoolArgs F args_k)
                lk.target.reqFacts = true),
            match l₂.target.out with | some jl => jl (vals r) m | none => False := by
          intro hb
          obtain ⟨hb_eq, hr_eq⟩ := hDk.1 _ hj_k
          obtain ⟨_, htgt, _⟩ := hD _ hj
          have himp : factsImpliedAtJump l₂.target.baseD F (resolveBoolArgs F args₂)
              l₂.target.reqFacts = true := by
            rw [← hb_eq, ← hr_eq, ← factsImpliedAtJump_shape_eq _ F hsh]
            exact hb.2
          have hF_tgt := factsImpliedAtJump_opt_sound hF hG hargs himp
          dsimp only [wp] at hw
          exact htgt (vals r) (hvals ▸ hF_tgt) m (hvals ▸ hw)
        rw [validateCrossPlan_jump] at hval
        rw [rewriteCrossPlan_jump]
        cases tryInl
        · dsimp only at hval ⊢
          rw [Bool.and_eq_true, decide_eq_true_eq] at hval
          have hjl := hsub_base hval
          rw [hr]; cases hout : l₂.target.out <;> rw [hout] at hjl
          · cases hjl
          · exact hjl
        · dsimp only at hval ⊢
          have his := hDk.2 _ hj_k F next _ _ hsh
          cases hk_inl : lk.inline? F next _ <;>
            cases h2_inl : l₂.inline? F next _ <;>
            rw [hk_inl] at hval his <;> rw [h2_inl] at his
          · dsimp only at hval ⊢
            rw [Bool.and_eq_true, decide_eq_true_eq] at hval
            have hjl := hsub_base hval
            rw [hr]; cases hout : l₂.target.out <;> rw [hout] at hjl
            · cases hjl
            · exact hjl
          · dsimp only [Option.isSome] at his; cases his
          · dsimp only [Option.isSome] at his; cases his
          · dsimp only at hval ⊢
            dsimp only [wp] at hw
            exact (hD _ hj).2.2 F next ρ _ _ (vals r) m h2_inl (hD _ hj).1 (fun _ _ => rfl) hF
              (hvals ▸ hG.toPVals_resolveBoolArgs hF hargs) (hvals ▸ hw)
      | _ => cases hval
  | ret hvs =>
    intro Q X Gk Dk ek hwk _ _ _ _ _ _ _ _ next ρ F plan hG hF _ hval m hw
    cases hwk with
    | ret _ =>
      cases plan with
      | leaf =>
        obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hvs
        rw [rewriteCrossPlan_ret, hr]; dsimp only [wp]; rw [hvals]; exact hw
      | _ => cases hval
  | exit f hargs =>
    intro Q X Gk Dk ek hwk _ _ _ _ _ _ _ _ next ρ F plan hG hF _ hval m hw
    cases hwk with
    | exit _ _ =>
      cases plan with
      | leaf =>
        obtain ⟨r, hr, hvals⟩ := trel_resolveBoolArgs_opt_vals hF hG hargs
        rw [rewriteCrossPlan_exit, hr]; dsimp only [wp]; rw [hvals]; exact hw
      | _ => cases hval
  | hlt =>
    intro _ _ _ _ _ hwk _ _ _ _ _ _ _ _ _ _ _ plan _ _ _ hval m hw
    cases hwk with | hlt => cases plan with | leaf => exact hw | _ => cases hval
  | @group G D sig b₂ b₃ k₂ k₃ hb _ ihb ihk =>
    intro Q X Gk Dk ek hwk G_s D_s e_s hwf_s hGk hDk hGs hDs next ρ F plan hG hF hD hval m hw
    cases hwk with
    | @group _ _ _ bk _ kk _ hbk hkk =>
      cases hwf_s with
      | @group _ _ _ bs _ ks _ hbs hks =>
        cases plan with
        | group blkFacts blkInl pbs pk =>
          rw [validateCrossPlan_group] at hval
          dsimp only at hval
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hval
          rcases hval with ⟨⟨⟨_, _⟩, hsc⟩, ⟨hvalb, hvalk⟩⟩
          rw [rewriteCrossPlan_group]; dsimp only [wp]
          intro Js_out hcl_out
          let lsNok := buildCrossValidTargets (V := UnitV) (L := fun _ => Unit) (rs := rs)
            next blkFacts sig
          let lsNo₂ := buildCrossTargets (V := Val) (rs := rs) next blkFacts Js_out
          have hNoSim : CrossLabelSim (Tup.zip lsNok lsNo₂) :=
            buildCrossValidTargets_targets_sim next blkFacts Js_out
          have hNoSelf : CrossLabelSim (Tup.zip lsNo₂ lsNo₂) :=
            buildCrossTargets_self_sim next blkFacts Js_out
          let lsBodyk := attachCrossInlines blkInl (bk lsNok) lsNok
          let lsBody₂ := attachCrossInlines blkInl (b₂ lsNo₂) lsNo₂
          let lsBody_s := attachCrossInlines blkInl (bs lsNo₂) lsNo₂
          have hBodySim : CrossLabelSim (Tup.zip lsBodyk lsBody₂) :=
            attachCrossInlines_sim hGk (hNoSim.1.append hDk.1) blkInl
              (hbk lsNok lsNo₂) lsNok lsNo₂ hNoSim
          have hBodySelf : CrossLabelSim (Tup.zip lsBody_s lsBody₂) :=
            attachCrossInlines_sim hGs (hNoSelf.1.append hDs.1) blkInl
              (hbs lsNo₂ lsNo₂) lsNo₂ lsNo₂ hNoSelf
          let Js_src := crossSrcConts Γ Q X ρ next lsBody₂
          have hBaseNo : ∀ q ∈ Tup.zip lsNo₂ Js_src, q.2.1.target.baseD ≤ next :=
            buildCrossTargets_base_le next blkFacts Js_out Js_src
          have hBaseBody : ∀ q ∈ Tup.zip lsBody₂ Js_src, q.2.1.target.baseD ≤ next :=
            attachCrossInlines_base_le blkInl (b₂ lsNo₂) lsNo₂ Js_src hBaseNo
          have hD_body : CrossWpD Γ Q X ρ next (Tup.zip lsBody₂ Js_src ++ D) :=
            (crossSrcConts_wpD Γ Q X ρ next lsBody₂ hBaseBody).append hD
          have hD_no : CrossWpD Γ Q X ρ next (Tup.zip lsNo₂ Js_src ++ D) :=
            (crossSrcConts_noInl_wpD Γ Q X ρ next lsNo₂ lsBody₂
              (buildCrossTargets_noInl_get next blkFacts Js_out)
              (attachCrossInlines_targetsEq blkInl (b₂ lsNo₂) lsNo₂) hBaseNo).append hD
          have hcl_src : Closed Γ Q X (b₃ Js_src) Js_src := by
            rw [closed_iff]
            intro ts i xs m' hw_src
            rw [crossSrcConts_get]
            dsimp only [crossSrcCont]
            have hBaseEq := attachCrossInlines_base_eq next blkInl (b₂ lsNo₂) lsNo₂
              (buildCrossTargets_base_eq next blkFacts Js_out) i
            refine ⟨?_, fun F_jmp next_jmp ρ_jmp a₀ e_out he_out hle hag hF_jmp hGa₀ => ?_⟩
            · exact fun hF' =>
                crossSrcConts_closed_targets next ρ blkFacts pbs (bk lsBodyk) (b₂ lsBody₂)
                  (b₃ Js_src) Js_out lsNo₂ lsBody₂
                  (attachCrossInlines_targetsEq blkInl (b₂ lsNo₂) lsNo₂) rfl hvalb hcl_out
                  (fun i' pb fs xs' hF'' hvb'' m'' hw'' =>
                    ihb lsBody₂ Js_src i' (freshOptPVals _ xs' next) xs'
                      ((hbk lsBodyk lsBody₂).get i' _ _) ((hbs lsBody_s lsBody₂).get i' _ _)
                      (PValShapeEq.append_tup hGk
                        (freshPVals_shape (noneOptTup _) (toOptTup xs') next))
                      (hBodySim.append hDk)
                      (PValShapeEq.append_tup hGs
                        (freshPVals_shape (toOptTup xs') (toOptTup xs') next))
                      (hBodySelf.append hDs) (next + _) (PEnv.updTup ρ next xs') fs pb
                      (hG.freshOptPVals xs') hF''
                      (hD_body.mono (Nat.le_add_right _ _) (fun _ hk => PEnv.updTup_lt ρ xs' hk))
                      hvb'' m'' hw'')
                  i xs m' hF' hw_src
            · obtain ⟨hval_inl, rfl⟩ := attachCrossInlines_get_inline_some blkInl (b₂ lsNo₂) lsNo₂
                i F_jmp next_jmp a₀ e_out
                (buildCrossTargets_noInl_get next blkFacts Js_out i F_jmp next_jmp a₀) he_out
              have hNoShape : CrossLabelShape (Tup.zip lsNo₂ lsNo₂) := by
                intro q hq
                exact hNoSelf.1 q hq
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
          exact ihk lsBody₂ Js_src (hkk lsBodyk lsBody₂) (hks lsBody_s lsBody₂)
            hGk (hBodySim.append hDk) hGs (hBodySelf.append hDs)
            next ρ F pk hG hF hD_body hvalk m (hw Js_src hcl_src)
        | _ => cases hval

private theorem rewriteCrossPlan_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (PVal (CTOptV Val)) Val} {D : Ctx (CrossLabel Val Cont rs) Cont}
    {e₂ : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs} {e₃ : Expr Val Cont rs}
    (hwf : Wf G D e₂ e₃) :
    ∀ {Gk : Ctx (PVal (CTOptV UnitV)) (PVal (CTOptV Val))}
      {Dk : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (CrossLabel Val Cont rs)}
      {ek : Expr (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs}
      (_hwk : Wf Gk Dk ek e₂)
      {G_s : Ctx (PVal (CTOptV Val)) (PVal (CTOptV Val))}
      {D_s : Ctx (CrossLabel Val Cont rs) (CrossLabel Val Cont rs)}
      {e_s : Expr (PVal (CTOptV Val)) (CrossLabel Val Cont rs) rs}
      (_hwf_s : Wf G_s D_s e_s e₂),
    (∀ p ∈ Gk, PValShapeEq p.2.1 p.2.2) → CrossLabelSim Dk →
    (∀ p ∈ G_s, PValShapeEq p.2.1 p.2.2) → CrossLabelSim D_s →
    ∀ next ρ F plan, PGoodOptCtx ρ next G → FactsOk ρ next F →
    CrossWpD Γ Q X ρ next D → validateCrossPlan next F plan ek = true →
    ∀ m, wp Γ Q X e₃ m → wp Γ Q X (rewriteCrossPlan next F plan e₂) m :=
  rewriteCrossPlan_wp_aux hwf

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
    have hG0 : PGoodOptCtx (PEnv.updTup (fun _ => none) 0 xs) (0 + as.length)
        (Tup.zip (freshOptPVals as xs 0) xs ++ []) :=
      PGoodOptCtx.freshOptPVals (G := [])
        (And.intro (fun _ hp => by cases hp) (fun _ hp => nomatch hp)) xs
    rw [Nat.zero_add, List.append_nil] at hG0
    exact rewriteCrossPlan_wp hwf hwk hwfs
      (freshOptPVals_shape (Tup.units as) xs 0)
      (by constructor <;> intro _ hp <;> exact nomatch hp)
      (freshOptPVals_shape xs xs 0)
      (by constructor <;> intro _ hp <;> exact nomatch hp)
      as.length (PEnv.updTup (fun _ => none) 0 xs) [] plan hG0 FactsOk.nil
      (fun _ hp => nomatch hp) hval m h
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
  delta Func.pathCondOpt
  dsimp only
  cases tflatHasGroup (reifyFunc f) with
  | true =>
    rw [ite_eq_left rfl]
    exact Func.crossOptOnce_spec (Func.crossOptOnce_wf (denoteFunc (reifyFunc f)))
      (Func.crossOptOnce_spec (Func.wf_of_denote (reifyFunc f) rfl) (Func.renorm_spec hf h))
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact Func.pathCondOptCore_spec hf h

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
      have hs0 := Func.renorm_spec hf h
      have hwf1 := Func.crossWithPlan_wf ps.1 hwf0
      have hs1 := Func.crossWithPlan_spec ps.1 hwf0 hs0
      have hwf2 : (denoteFunc (as := as)
          (reifyFunc (Func.crossWithPlan ps.1 (denoteFunc (as := as) (reifyFunc f))))).Wf :=
        Func.wf_of_denote _ rfl
      have hs2 := Func.renorm_spec hwf1 hs1
      exact Func.crossWithPlan_spec ps.2 hwf2 hs2
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      exact Func.pathCondOptCore_spec hf h

end LeanQbe.T
