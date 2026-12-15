module

public import LeanQbe.T.LeanLCNF.Sem.PLemmas

/-!
# Tier-P Adequacy (`PWp ⇔ PEval` on `.isShared`-free Code) (`PAdequacy`)

Bridges `PWp` and the executable fuel-indexed oracle `PEval`:
1. `PEvalInf`: fuel-unbounded `PEval`-induced `PEnv`.
2. `PWp_terminates_PEval`: any `PWp (PEvalInf ...)` judgment terminates in `PEval` with a
   satisfying outcome (holds for ALL `LcCode`s including `.isShared`).
3. `PEval_complete_PWp`, `PModuleOk_PEvalInf`, and `PWp_iff_PEval`: full bidirectional
   adequacy `PWp ⇔ PEval` on `.isShared`-free code (`noIsSharedCode`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF

/-! ## 1. `PEvalInf` & `PWp` → `∃ fuel, PEval` Termination -/

/-- Fuel-unbounded `PEval`-induced `PEnv`: holds when `PEval` terminates at some fuel and
satisfies `(Q, X)`. -/
@[expose] public def PEvalInf (m : LcModule) (shared : Bool) : PEnv :=
  fun fn args Q X => ∃ fuel out, PEval fuel m fn args shared = some out ∧ OutcomeOk Q X out

private theorem drop_length_lt {α : Type} {xs : List α} {rem : Nat}
    (hrem : rem ≠ 0) (hlt : ¬ xs.length < rem) (hne : xs.length ≠ rem) :
    (xs.drop rem).length < xs.length := by
  rw [List.length_drop]
  have hpos : 0 < rem := Nat.pos_of_ne_zero hrem
  have hlt2 : rem < xs.length := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
  exact Nat.sub_lt (Nat.lt_trans hpos hlt2) hpos

private theorem PApply_non_clo {Δ : PEnv} {fn : PVal} {args : List PVal} {K : PPost} {X : PXPost}
    (h : ∀ f a fx, fn ≠ .clo f a fx) : PApply Δ fn args K X = X panicBadClosure := by
  rw [PApply]; exact h

private theorem PEvalApply_non_clo {c : String → List PVal → Option POutcome}
    {fn : PVal} {args : List PVal} (h : ∀ f a fx, fn ≠ .clo f a fx) :
    PEvalApply c fn args = some (.panic panicBadClosure) := by
  rw [PEvalApply]; exact h

private theorem PEvalApply_of_PApply {m : LcModule} {shared : Bool} {K : PPost} {X : PXPost}
    (fn : PVal) (args : List PVal) (h : PApply (PEvalInf m shared) fn args K X) :
    ∃ f out, PEvalApply (PEvalCallAt m shared f) fn args = some out ∧ OutcomeOk K X out := by
  suffices hgo : ∀ (n : Nat) (fn : PVal) (args : List PVal), args.length = n →
      PApply (PEvalInf m shared) fn args K X →
      ∃ f out, PEvalApply (PEvalCallAt m shared f) fn args = some out ∧ OutcomeOk K X out from
    hgo args.length fn args rfl h
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fn args hlen h
    by_cases hclo : ∃ g arity fixed, fn = .clo g arity fixed
    · rcases hclo with ⟨g, arity, fixed, rfl⟩
      rw [PApply] at h; dsimp only at h
      by_cases hemp : args.isEmpty = true
      · rw [ite_eq_left hemp] at h
        exact ⟨0, .ret (.clo g arity fixed),
          by rw [PEvalApply]; dsimp only; rw [ite_eq_left hemp], h⟩
      · rw [ite_eq_right hemp] at h
        by_cases hrem : arity - fixed.length = 0
        · rw [dite_eq_left hrem] at h
          refine ⟨0, .panic panicBadClosure, ?_, h⟩
          rw [PEvalApply]; dsimp only; rw [ite_eq_right hemp, dite_eq_left hrem]
        · rw [dite_eq_right hrem] at h
          by_cases hlt : args.length < arity - fixed.length
          · rw [dite_eq_left hlt] at h
            refine ⟨0, .ret (.clo g arity (fixed ++ args)), ?_, h⟩
            rw [PEvalApply]; dsimp only
            rw [ite_eq_right hemp, dite_eq_right hrem, dite_eq_left hlt]
          · rw [dite_eq_right hlt] at h
            by_cases heq : args.length = arity - fixed.length
            · rw [dite_eq_left heq] at h
              rcases h with ⟨P, E, ⟨f, out, hev, hok⟩, hP, hE⟩
              refine ⟨f, out, ?_, OutcomeOk_mono hP hE hok⟩
              rw [PEvalApply]; dsimp only
              rw [ite_eq_right hemp, dite_eq_right hrem, dite_eq_right hlt, dite_eq_left heq]
              exact hev
            · rw [dite_eq_right heq] at h
              rcases h with ⟨P, E, ⟨f1, out1, hev1, hok1⟩, hP, hE⟩
              cases out1 with
              | panic c =>
                refine ⟨f1, .panic c, ?_, hE c hok1⟩
                rw [PEvalApply]; dsimp only
                rw [ite_eq_right hemp, dite_eq_right hrem, dite_eq_right hlt, dite_eq_right heq,
                  PEvalCallAt_eq_PEval, hev1]
              | ret r =>
                obtain ⟨f2, out2, hev2, hok2⟩ := ih (args.drop (arity - fixed.length)).length
                  (hlen ▸ drop_length_lt hrem hlt heq) r _ rfl (hP r hok1)
                refine ⟨Nat.max f1 f2, out2, ?_, hok2⟩
                rw [PEvalApply]; dsimp only
                rw [ite_eq_right hemp, dite_eq_right hrem, dite_eq_right hlt, dite_eq_right heq]
                have h1' : PEvalCallAt m shared (Nat.max f1 f2) g
                    (fixed ++ args.take (arity - fixed.length)) = some (.ret r) :=
                  PEval_fuel_mono (Nat.le_max_left f1 f2) hev1
                rw [h1']
                exact PEvalApply_mono (fun fn' args' out' hc =>
                  PEvalCallAt_mono (Nat.le_max_right f1 f2) fn' args' hc)
                  r (args.drop (arity - fixed.length)) hev2
    · have hnc : ∀ g a fx, fn ≠ .clo g a fx := fun g a fx he => hclo ⟨g, a, fx, he⟩
      rw [PApply_non_clo hnc] at h
      exact ⟨0, .panic panicBadClosure, PEvalApply_non_clo hnc, h⟩

/-- Join-point termination invariant for `PWp (PEvalInf ...)` → `∃ fuel, PEval ...`. -/
public def JPEvalTerm (m : LcModule) (shared : Bool) (Q : PPost) (X : PXPost)
    (J : PJEnv) (jps : List PJEntry) : Prop :=
  ∀ j vs, J j vs →
    ∃ ps body ρ0 outer,
      jps.dropWhile (fun e => e.1 != j) = (j, ps, body, ρ0) :: outer ∧
      vs.length = ps.length ∧
      ∃ f out,
        PEvalCode f m shared ((j, ps, body, ρ0) :: outer) (ρ0.bindAll ps vs) body = some out ∧
        OutcomeOk Q X out

private theorem PVal_terminates_PEvalVal {m : LcModule} {shared : Bool}
    {ρ : PValEnv} {ty : LcTy} {v : LcVal} {K : PPost} {X : PXPost}
    (hwp : PVal.wp (modArityOf m) (PEvalInf m shared) ρ ty v K X) :
    ∃ f out, PEvalVal m shared (PEvalCallAt m shared f) ρ ty v = some out ∧
      OutcomeOk K X out := by
  cases v with
  | lit l => cases l <;> exact ⟨0, .ret _, rfl, hwp⟩
  | erased => exact ⟨0, .ret .erased, rfl, hwp⟩
  | ap f as =>
    dsimp only [PVal.wp] at hwp
    cases hf : ρ f with
    | none => rw [hf] at hwp; exact False.elim hwp
    | some fn =>
      cases has : ρ.evalArgs as with
      | none => rw [hf, has] at hwp; exact False.elim hwp
      | some vs =>
        rw [hf, has] at hwp
        obtain ⟨f1, o1, hap, hok1⟩ := PEvalApply_of_PApply fn vs hwp
        exact ⟨f1, o1, by dsimp only [PEvalVal]; rw [hf, has]; exact hap, hok1⟩
  | ctor ci as =>
    dsimp only [PVal.wp] at hwp
    cases has : ρ.evalArgs as with
    | none => rw [has] at hwp; exact False.elim hwp
    | some vs =>
      rw [has] at hwp; dsimp only at hwp
      cases hmk : PVal.mkCtor ty ci vs with
      | none => rw [hmk] at hwp; exact False.elim hwp
      | some r =>
        rw [hmk] at hwp
        exact ⟨0, .ret r, by
          dsimp only [PEvalVal]; rw [has]; dsimp only [Option.bind]; rw [hmk]; rfl, hwp⟩
  | oproj i y =>
    dsimp only [PVal.wp] at hwp
    cases hp : (ρ y).bind (·.getObj? i) with
    | none => rw [hp] at hwp; exact False.elim hwp
    | some r => rw [hp] at hwp; exact ⟨0, .ret r, by dsimp only [PEvalVal]; rw [hp]; rfl, hwp⟩
  | uproj i y =>
    dsimp only [PVal.wp] at hwp
    cases hp : (ρ y).bind (·.getUsize? i) with
    | none => rw [hp] at hwp; exact False.elim hwp
    | some r => rw [hp] at hwp; exact ⟨0, .ret r, by dsimp only [PEvalVal]; rw [hp]; rfl, hwp⟩
  | sproj n off y =>
    dsimp only [PVal.wp] at hwp
    cases hp : (ρ y).bind (·.getScalar? n off ty) with
    | none => rw [hp] at hwp; exact False.elim hwp
    | some r => rw [hp] at hwp; exact ⟨0, .ret r, by dsimp only [PEvalVal]; rw [hp]; rfl, hwp⟩
  | fap f as =>
    dsimp only [PVal.wp] at hwp
    cases has : ρ.evalArgs as with
    | none => rw [has] at hwp; exact False.elim hwp
    | some vs =>
      rw [has] at hwp; dsimp only at hwp
      by_cases hoob : (f == "outOfBounds._redArg") = true
      · rw [ite_eq_left hoob] at hwp
        rcases vs with _ | ⟨dv, _ | _⟩
        · exact False.elim hwp
        · refine ⟨0, .ret dv, ?_, hwp⟩
          dsimp only [PEvalVal]; rw [has]; dsimp only [Option.bind]; rw [ite_eq_left hoob]
        · exact False.elim hwp
      · rw [ite_eq_right hoob] at hwp
        by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp] at hwp
          cases hpr : primP f vs with
          | none => rw [hpr] at hwp; exact False.elim hwp
          | some r =>
            rw [hpr] at hwp
            refine ⟨0, .ret r, ?_, hwp⟩
            dsimp only [PEvalVal]; rw [has]; dsimp only [Option.bind]
            rw [ite_eq_right hoob, ite_eq_left hp, hpr]; rfl
        · rw [ite_eq_right hp] at hwp
          rcases hwp with ⟨P, E, ⟨f1, o1, hev1, hok1⟩, hP, hE⟩
          refine ⟨f1, o1, ?_, OutcomeOk_mono hP hE hok1⟩
          dsimp only [PEvalVal]; rw [has]; dsimp only [Option.bind]
          rw [ite_eq_right hoob, ite_eq_right hp]; exact hev1
  | pap f as =>
    dsimp only [PVal.wp] at hwp
    cases ha : modArityOf m f with
    | none => rw [ha] at hwp; exact False.elim hwp
    | some a =>
      cases has : ρ.evalArgs as with
      | none => rw [ha, has] at hwp; exact False.elim hwp
      | some vs =>
        rw [ha, has] at hwp; dsimp only at hwp
        by_cases hlt : vs.length < a
        · rw [ite_eq_left hlt] at hwp
          refine ⟨0, .ret (.clo f a vs), ?_, hwp⟩
          dsimp only [PEvalVal]; rw [ha, has]; dsimp only; rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt] at hwp; exact False.elim hwp
  | reset _ y =>
    dsimp only [PVal.wp] at hwp
    cases hy : ρ y with
    | none => rw [hy] at hwp; exact False.elim hwp
    | some _ =>
      rw [hy] at hwp
      exact ⟨0, .ret .erased, by dsimp only [PEvalVal]; rw [hy]; rfl, hwp⟩
  | reuse y ci _ as =>
    dsimp only [PVal.wp] at hwp
    cases hy : ρ y with
    | none => rw [hy] at hwp; exact False.elim hwp
    | some _ =>
      cases has : ρ.evalArgs as with
      | none => rw [hy, has] at hwp; exact False.elim hwp
      | some vs =>
        rw [hy, has] at hwp; dsimp only at hwp
        cases hmk : PVal.mkCtor ty ci vs with
        | none => rw [hmk] at hwp; exact False.elim hwp
        | some r =>
          rw [hmk] at hwp
          exact ⟨0, .ret r, by dsimp only [PEvalVal]; rw [hy, has]; dsimp only; rw [hmk]; rfl, hwp⟩
  | box t y =>
    dsimp only [PVal.wp] at hwp
    cases hb : (ρ y).bind (PVal.box t) with
    | none => rw [hb] at hwp; exact False.elim hwp
    | some r => rw [hb] at hwp; exact ⟨0, .ret r, by dsimp only [PEvalVal]; rw [hb]; rfl, hwp⟩
  | unbox y =>
    dsimp only [PVal.wp] at hwp
    cases hu : (ρ y).bind (PVal.unbox ty) with
    | none => rw [hu] at hwp; exact False.elim hwp
    | some r => rw [hu] at hwp; exact ⟨0, .ret r, by dsimp only [PEvalVal]; rw [hu]; rfl, hwp⟩
  | isShared y =>
    dsimp only [PVal.wp] at hwp
    cases hy : ρ y with
    | none => rw [hy] at hwp; cases hwp.1
    | some _ =>
      exact ⟨0, .ret (PVal.bool shared), by dsimp only [PEvalVal]; rw [hy]; rfl, hwp.2 shared⟩

mutual
private theorem PWp_terminates_go (m : LcModule) (shared : Bool) :
    ∀ (c : LcCode) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      JPEvalTerm m shared Q X J jps →
      PWp (modArityOf m) (PEvalInf m shared) J ρ Q X c →
      ∃ f out, PEvalCode (f + 1) m shared jps ρ c = some out ∧ OutcomeOk Q X out
  | .let_ x ty v kcode, jps, J, ρ, Q, X, hJ, hwp => by
    obtain ⟨f1, o1, hv1, hok1⟩ := PVal_terminates_PEvalVal hwp
    cases o1 with
    | panic c =>
      exact ⟨f1, .panic c, by rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [hv1], hok1⟩
    | ret r =>
      obtain ⟨f2, out2, hev2, hok2⟩ :=
        PWp_terminates_go m shared kcode jps J (ρ.set x r) Q X hJ hok1
      refine ⟨Nat.max f1 f2, out2, ?_, hok2⟩
      rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]
      rw [PEvalVal_mono (fun fn args out' hc =>
        PEvalCallAt_mono (Nat.le_max_left f1 f2) fn args hc) hv1]
      exact PEvalCode_fuel_mono (Nat.succ_le_succ (Nat.le_max_right f1 f2)) hev2
  | .jp j ps body kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    let Jj : List PVal → Prop := fun vs =>
      vs.length = ps.length ∧
      ∃ f out,
        PEvalCode f m shared ((j, ps, body, ρ) :: jps) (ρ.bindAll ps vs) body = some out ∧
        OutcomeOk Q X out
    have hJ' : JPEvalTerm m shared Q X (J.set j Jj) ((j, ps, body, ρ) :: jps) := by
      intro j' vs hmem
      by_cases heq : j' = j
      · subst heq
        dsimp only [PJEnv.set] at hmem; rw [ite_eq_left rfl] at hmem
        refine ⟨ps, body, ρ, jps, ?_, hmem.1, hmem.2⟩
        rw [List.dropWhile_cons, bne_self_eq_false, ite_eq_right Bool.false_ne_true]
      · dsimp only [PJEnv.set] at hmem; rw [ite_eq_right heq] at hmem
        obtain ⟨ps', body', ρ0', outer, hdw, hlen, hf⟩ := hJ j' vs hmem
        have hne : (j, ps, body, ρ).1 ≠ j' := fun h => heq h.symm
        rw [← dropWhile_ne_cons (·.1) (j, ps, body, ρ) hne jps] at hdw
        exact ⟨ps', body', ρ0', outer, hdw, hlen, hf⟩
    have hcl : ∀ as, as.length = ps.length →
        PWp (modArityOf m) (PEvalInf m shared) (J.set j Jj) (ρ.bindAll ps as) Q X body →
        Jj as := by
      intro as has hbody
      obtain ⟨f, out, hev, hok⟩ :=
        PWp_terminates_go m shared body ((j, ps, body, ρ) :: jps) (J.set j Jj)
          (ρ.bindAll ps as) Q X hJ' hbody
      exact ⟨has, f + 1, out, hev, hok⟩
    exact PWp_terminates_go m shared kcode ((j, ps, body, ρ) :: jps) (J.set j Jj) ρ Q X hJ'
      (hwp Jj hcl)
  | .jmp j as, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    cases has : ρ.evalArgs as with
    | none => rw [has] at hwp; exact False.elim hwp
    | some vs =>
      rw [has] at hwp
      obtain ⟨ps, body, ρ0, outer, hdw, hlen, f, out, hev, hok⟩ := hJ j vs hwp
      refine ⟨f, out, ?_, hok⟩
      rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]
      rw [hdw, has]; dsimp only; rw [ite_eq_left (beq_iff_eq.mpr hlen)]; exact hev
  | .cases x alts, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    cases ht : (ρ x).bind PVal.tag? with
    | none => rw [ht] at hwp; exact False.elim hwp
    | some tag =>
      rw [ht] at hwp
      obtain ⟨f, out, hev, hok⟩ := PWpCtorAlts_terminates_go m shared tag alts jps J ρ Q X
        (fun f' => PEvalDfltAlts m shared (PEvalCallAt m shared f') (PEvalCode f' m shared)
          jps ρ alts)
        hJ (fun hd => PWpDfltAlts_terminates_go m shared alts jps J ρ Q X hJ hd) hwp
      exact ⟨f, out, by rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [ht]; exact hev, hok⟩
  | .ret a, _, _, ρ, _, _, _, hwp => by
    dsimp only [PWp] at hwp
    cases ha : ρ.evalArg a with
    | none => rw [ha] at hwp; exact False.elim hwp
    | some v =>
      rw [ha] at hwp
      exact ⟨0, .ret v, by rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [ha]; rfl, hwp⟩
  | .unreach, _, _, _, _, _, _, hwp => ⟨0, .panic panicUnreachable, rfl, hwp⟩
  | .oset x i y kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    cases hx : ρ x with
    | none => rw [hx] at hwp; exact False.elim hwp
    | some xv =>
      cases hy : ρ.evalArg y with
      | none => rw [hx, hy] at hwp; exact False.elim hwp
      | some yv =>
        rw [hx, hy] at hwp; dsimp only at hwp
        cases hs : xv.setObj i yv with
        | none => rw [hs] at hwp; exact False.elim hwp
        | some xv' =>
          rw [hs] at hwp
          obtain ⟨f, out, hev, hok⟩ :=
            PWp_terminates_go m shared kcode jps J (ρ.set x xv') Q X hJ hwp
          exact ⟨f, out, by
            rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]
            rw [hx, hy]; dsimp only; rw [hs]; exact hev,
            hok⟩
  | .uset x i y kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    cases hx : ρ x with
    | none => rw [hx] at hwp; exact False.elim hwp
    | some xv =>
      cases hy : ρ y with
      | none => rw [hx, hy] at hwp; exact False.elim hwp
      | some yv =>
        rw [hx, hy] at hwp; dsimp only at hwp
        cases hs : xv.setUsize i yv with
        | none => rw [hs] at hwp; exact False.elim hwp
        | some xv' =>
          rw [hs] at hwp
          obtain ⟨f, out, hev, hok⟩ :=
            PWp_terminates_go m shared kcode jps J (ρ.set x xv') Q X hJ hwp
          exact ⟨f, out, by
            rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]
            rw [hx, hy]; dsimp only; rw [hs]; exact hev,
            hok⟩
  | .sset x n off y ty kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    cases hx : ρ x with
    | none => rw [hx] at hwp; exact False.elim hwp
    | some xv =>
      cases hy : ρ y with
      | none => rw [hx, hy] at hwp; exact False.elim hwp
      | some yv =>
        rw [hx, hy] at hwp; dsimp only at hwp
        cases hs : xv.setScalar n off ty yv with
        | none => rw [hs] at hwp; exact False.elim hwp
        | some xv' =>
          rw [hs] at hwp
          obtain ⟨f, out, hev, hok⟩ :=
            PWp_terminates_go m shared kcode jps J (ρ.set x xv') Q X hJ hwp
          exact ⟨f, out, by
            rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]
            rw [hx, hy]; dsimp only; rw [hs]; exact hev,
            hok⟩
  | .setTag x cidx kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => rw [hs] at hwp; exact False.elim hwp
    | some xv' =>
      rw [hs] at hwp
      obtain ⟨f, out, hev, hok⟩ := PWp_terminates_go m shared kcode jps J (ρ.set x xv') Q X hJ hwp
      exact ⟨f, out, by rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [hs]; exact hev, hok⟩
  | .inc _ _ _ kcode, jps, J, ρ, Q, X, hJ, hwp
  | .dec _ _ _ kcode, jps, J, ρ, Q, X, hJ, hwp
  | .del _ kcode, jps, J, ρ, Q, X, hJ, hwp =>
    PWp_terminates_go m shared kcode jps J ρ Q X hJ hwp

private theorem PWpCtorAlts_terminates_go (m : LcModule) (shared : Bool) (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv)
      (Q : PPost) (X : PXPost) {kDW : Prop} (dfltAt : Nat → Option POutcome),
      JPEvalTerm m shared Q X J jps →
      (kDW → ∃ f out, (∀ f', f ≤ f' → dfltAt f' = some out) ∧ OutcomeOk Q X out) →
      PWpCtorAlts (modArityOf m) (PEvalInf m shared) J ρ Q X tag alts kDW →
      ∃ f out,
        PEvalCtorAlts m shared (PEvalCallAt m shared f) (PEvalCode f m shared)
          jps ρ tag alts (dfltAt f) = some out ∧ OutcomeOk Q X out
  | [], _, _, _, _, _, _, _, _, hd, hwp => by
    obtain ⟨f, out, hdf, hok⟩ := hd hwp
    exact ⟨f, out, hdf f (Nat.le_refl f), hok⟩
  | (.ctor ci _, b) :: rest, jps, J, ρ, Q, X, _, dfltAt, hJ, hd, hwp => by
    dsimp only [PWpCtorAlts] at hwp
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp
      obtain ⟨f, out, hev, hok⟩ := PWp_terminates_go m shared b jps J ρ Q X hJ hwp
      exact ⟨f, out, by
        dsimp only [PEvalCtorAlts]; rw [ite_eq_left (beq_iff_eq.mpr hci)]; exact hev,
        hok⟩
    · rw [ite_eq_right hci] at hwp
      obtain ⟨f, out, hev, hok⟩ :=
        PWpCtorAlts_terminates_go m shared tag rest jps J ρ Q X dfltAt hJ hd hwp
      exact ⟨f, out, by
        dsimp only [PEvalCtorAlts]; rw [ite_eq_right (mt beq_iff_eq.mp hci)]; exact hev, hok⟩
  | (.dflt, _) :: rest, jps, J, ρ, Q, X, _, dfltAt, hJ, hd, hwp =>
    PWpCtorAlts_terminates_go m shared tag rest jps J ρ Q X dfltAt hJ hd hwp

private theorem PWpDfltAlts_terminates_go (m : LcModule) (shared : Bool) :
    ∀ (alts : List (LcPat × LcCode)) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv)
      (Q : PPost) (X : PXPost),
      JPEvalTerm m shared Q X J jps →
      PWpDfltAlts (modArityOf m) (PEvalInf m shared) J ρ Q X alts →
      ∃ f out, (∀ f', f ≤ f' →
        PEvalDfltAlts m shared (PEvalCallAt m shared f') (PEvalCode f' m shared)
          jps ρ alts = some out) ∧ OutcomeOk Q X out
  | [], _, _, _, _, _, _, hwp => False.elim hwp
  | (.dflt, b) :: _, jps, J, ρ, Q, X, hJ, hwp => by
    obtain ⟨f, out, hev, hok⟩ := PWp_terminates_go m shared b jps J ρ Q X hJ hwp
    exact ⟨f, out, fun f' hle =>
      PEvalStep_mono (fun fn args out' hc => PEvalCallAt_mono hle fn args hc)
        (fun jps' ρ' b' out' hj => PEvalCode_fuel_mono hle hj) b jps ρ hev, hok⟩
  | (.ctor _ _, _) :: rest, jps, J, ρ, Q, X, hJ, hwp =>
    PWpDfltAlts_terminates_go m shared rest jps J ρ Q X hJ hwp
end

/-- Termination + soundness of `PWp` under `PEvalInf`: any body satisfying `PWp` under
`PEvalInf` terminates in `PEval` with a satisfying outcome (valid for ALL `LcCode`s). -/
public theorem PWp_terminates_PEval {m : LcModule} {d : LcDecl} (hd : d ∈ m.decls)
    {args : List PVal} (hlen : args.length = d.params.length)
    {Q : PPost} {X : PXPost} {shared : Bool}
    (hfind : m.decls.find? (·.name == d.name) = some d)
    (hwp : PWp (modArityOf m) (PEvalInf m shared) PJEnv.empty
      (PValEnv.empty.bindAll d.params args) Q X d.body) :
    ∃ fuel out, PEval fuel m d.name args shared = some out ∧ OutcomeOk Q X out := by
  have _ := hd
  obtain ⟨f, out, hev, hok⟩ := PWp_terminates_go m shared d.body [] PJEnv.empty
    (PValEnv.empty.bindAll d.params args) Q X (fun _ _ hf => False.elim hf) hwp
  refine ⟨f + 1, out, ?_, hok⟩
  dsimp only [PEval]; rw [hfind]; dsimp only; rw [ite_eq_left (beq_iff_eq.mpr hlen)]; exact hev

/-! ## 2. Completeness of `PEval` wrt `PWp` (`noIsShared` Fragment) and `PWp ⇔ PEval` -/

/-- Whether an `LcVal` avoids demonic `.isShared`. -/
@[expose] public def noIsSharedVal : LcVal → Bool
  | .isShared _ => false
  | _ => true

mutual
/-- Whether an `LcCode` tree avoids demonic `.isShared`. -/
@[expose] public def noIsSharedCode : LcCode → Bool
  | .let_ _ _ v k => noIsSharedVal v && noIsSharedCode k
  | .jp _ _ body k => noIsSharedCode body && noIsSharedCode k
  | .cases _ alts => noIsSharedAlts alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => noIsSharedCode k
  | .jmp _ _ | .ret _ | .unreach => true

/-- `noIsSharedCode` over `cases` alternatives. -/
@[expose] public def noIsSharedAlts : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => noIsSharedCode b && noIsSharedAlts rest
end

/-- Whether all declarations in `m` avoid demonic `.isShared`. -/
@[expose] public def noIsSharedMod (m : LcModule) : Bool :=
  m.decls.all (fun d => noIsSharedCode d.body)

/-- Join-point completeness invariant up to fuel `k`. -/
@[expose] public def JPEvalCompl (m : LcModule) (shared : Bool) (Q : PPost) (X : PXPost)
    (J : PJEnv) (jps : List PJEntry) (k : Nat) : Prop :=
  ∀ j vs ps body ρ0 outer,
    jps.dropWhile (fun e => e.1 != j) = (j, ps, body, ρ0) :: outer →
    vs.length = ps.length →
    (∃ f ≤ k, ∃ out,
      PEvalCode f m shared ((j, ps, body, ρ0) :: outer) (ρ0.bindAll ps vs) body = some out ∧
      OutcomeOk Q X out) →
    J j vs

private theorem PApply_of_PEvalApply {m : LcModule} {shared : Bool} {f : Nat}
    {K : PPost} {X : PXPost} (fn : PVal) (args : List PVal) {out : POutcome}
    (hev : PEvalApply (PEvalCallAt m shared f) fn args = some out) (hok : OutcomeOk K X out) :
    PApply (PEvalInf m shared) fn args K X := by
  suffices hgo : ∀ (n : Nat) (fn : PVal) (args : List PVal) {out : POutcome}, args.length = n →
      PEvalApply (PEvalCallAt m shared f) fn args = some out → OutcomeOk K X out →
      PApply (PEvalInf m shared) fn args K X from
    hgo args.length fn args rfl hev hok
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fn args out hlen hev hok
    by_cases hclo : ∃ g arity fixed, fn = .clo g arity fixed
    · rcases hclo with ⟨g, arity, fixed, rfl⟩
      rw [PEvalApply] at hev; rw [PApply]; dsimp only at hev ⊢
      by_cases hemp : args.isEmpty = true
      · rw [ite_eq_left hemp] at hev ⊢; cases hev; exact hok
      · rw [ite_eq_right hemp] at hev ⊢
        by_cases hrem : arity - fixed.length = 0
        · rw [dite_eq_left hrem] at hev ⊢; cases hev; exact hok
        · rw [dite_eq_right hrem] at hev ⊢
          by_cases hlt : args.length < arity - fixed.length
          · rw [dite_eq_left hlt] at hev ⊢; cases hev; exact hok
          · rw [dite_eq_right hlt] at hev ⊢
            by_cases heq : args.length = arity - fixed.length
            · rw [dite_eq_left heq] at hev ⊢
              cases out with
              | ret r =>
                exact ⟨fun y => y = r, fun _ => False, ⟨f, .ret r, hev, rfl⟩,
                  fun _ hy => hy ▸ hok, fun _ hf => False.elim hf⟩
              | panic c =>
                exact ⟨fun _ => False, fun z => z = c, ⟨f, .panic c, hev, rfl⟩,
                  fun _ hf => False.elim hf, fun _ hz => hz ▸ hok⟩
            · rw [dite_eq_right heq] at hev ⊢
              cases hres : PEvalCallAt m shared f g (fixed ++ args.take (arity - fixed.length)) with
              | none => rw [hres] at hev; cases hev
              | some o1 =>
                rw [hres] at hev
                cases o1 with
                | panic c =>
                  cases hev
                  exact ⟨fun _ => False, fun z => z = c, ⟨f, .panic c, hres, rfl⟩,
                    fun _ hf => False.elim hf, fun _ hz => hz ▸ hok⟩
                | ret r =>
                  exact ⟨fun y => y = r, fun _ => False, ⟨f, .ret r, hres, rfl⟩,
                    fun _ hy => hy ▸ ih (args.drop (arity - fixed.length)).length
                      (hlen ▸ drop_length_lt hrem hlt heq) r _ rfl hev hok,
                    fun _ hf => False.elim hf⟩
    · have hnc : ∀ g a fx, fn ≠ .clo g a fx := fun g a fx he => hclo ⟨g, a, fx, he⟩
      rw [PEvalApply_non_clo hnc] at hev; rw [PApply_non_clo hnc]
      cases hev; exact hok

private theorem PEvalVal_complete_PVal {m : LcModule} {shared : Bool} {k : Nat}
    {ρ : PValEnv} {ty : LcTy} {v : LcVal} {K : PPost} {X : PXPost}
    (hnv : noIsSharedVal v = true) {out : POutcome}
    (hev : PEvalVal m shared (PEvalCallAt m shared k) ρ ty v = some out)
    (hok : OutcomeOk K X out) :
    PVal.wp (modArityOf m) (PEvalInf m shared) ρ ty v K X := by
  cases v with
  | lit l => cases l <;> (cases hev; exact hok)
  | erased => cases hev; exact hok
  | ap f as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases ρ f with
    | none => intro hev; cases hev
    | some fn =>
      cases ρ.evalArgs as with
      | none => intro hev; cases hev
      | some vs => exact fun hev => PApply_of_PEvalApply fn vs hev hok
  | ctor ci as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases ρ.evalArgs as with
    | none => intro hev; cases hev
    | some vs =>
      dsimp only [Option.bind]
      cases PVal.mkCtor ty ci vs with
      | none => intro hev; cases hev
      | some _ => intro hev; cases hev; exact hok
  | oproj i y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases (ρ y).bind (·.getObj? i) with
    | none => intro hev; cases hev
    | some _ => intro hev; cases hev; exact hok
  | uproj i y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases (ρ y).bind (·.getUsize? i) with
    | none => intro hev; cases hev
    | some _ => intro hev; cases hev; exact hok
  | sproj n off y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases (ρ y).bind (·.getScalar? n off ty) with
    | none => intro hev; cases hev
    | some _ => intro hev; cases hev; exact hok
  | fap f as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases ρ.evalArgs as with
    | none => intro hev; cases hev
    | some vs =>
      dsimp only [Option.bind]; intro hev
      by_cases hoob : (f == "outOfBounds._redArg") = true
      · rw [ite_eq_left hoob] at hev ⊢
        rcases vs with _ | ⟨dv, _ | _⟩
        · cases hev
        · cases hev; exact hok
        · cases hev
      · rw [ite_eq_right hoob] at hev ⊢
        by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp] at hev ⊢; revert hev
          cases primP f vs with
          | none => intro hev; cases hev
          | some _ => intro hev; cases hev; exact hok
        · rw [ite_eq_right hp] at hev ⊢
          cases out with
          | ret r =>
            exact ⟨fun y => y = r, fun _ => False, ⟨k, .ret r, hev, rfl⟩,
              fun _ hy => hy ▸ hok, fun _ hf => False.elim hf⟩
          | panic c =>
            exact ⟨fun _ => False, fun z => z = c, ⟨k, .panic c, hev, rfl⟩,
              fun _ hf => False.elim hf, fun _ hz => hz ▸ hok⟩
  | pap f as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases modArityOf m f with
    | none => intro hev; cases hev
    | some a =>
      cases ρ.evalArgs as with
      | none => intro hev; cases hev
      | some vs =>
        dsimp only; intro hev
        by_cases hlt : vs.length < a
        · rw [ite_eq_left hlt] at hev ⊢; cases hev; exact hok
        · rw [ite_eq_right hlt] at hev; cases hev
  | reset _ y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases ρ y with | none => intro hev; cases hev | some _ => intro hev; cases hev; exact hok
  | reuse y ci _ as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases ρ y with
    | none => intro hev; cases hev
    | some _ =>
      cases ρ.evalArgs as with
      | none => intro hev; cases hev
      | some vs =>
        dsimp only
        cases PVal.mkCtor ty ci vs with
        | none => intro hev; cases hev
        | some _ => intro hev; cases hev; exact hok
  | box t y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases (ρ y).bind (PVal.box t) with
    | none => intro hev; cases hev
    | some _ => intro hev; cases hev; exact hok
  | unbox y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]; revert hev
    cases (ρ y).bind (PVal.unbox ty) with
    | none => intro hev; cases hev
    | some _ => intro hev; cases hev; exact hok
  | isShared _ => cases hnv

mutual
private theorem PEval_complete_go {m : LcModule} {shared : Bool} {k : Nat}
    (ihJmp : ∀ f < k, ∀ jps J ρ c Q X,
      noIsSharedCode c = true → JPEvalCompl m shared Q X J jps f →
      ∀ out, PEvalCode (f + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalInf m shared) J ρ Q X c) :
    ∀ (c : LcCode) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      noIsSharedCode c = true → JPEvalCompl m shared Q X J jps k →
      ∀ out, PEvalCode (k + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalInf m shared) J ρ Q X c
  | .let_ x ty v kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [Bool.and_eq_true] at hno
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev
    cases hv : PEvalVal m shared (PEvalCallAt m shared k) ρ ty v with
    | none => rw [hv] at hev; cases hev
    | some o1 =>
      rw [hv] at hev
      refine PEvalVal_complete_PVal hno.1 hv ?_
      cases o1 with
      | ret r => exact PEval_complete_go ihJmp kcode jps J (ρ.set x r) Q X hno.2 hJ out hev hok
      | panic _ => cases hev; exact hok
  | .jp j ps body kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [Bool.and_eq_true] at hno
    rcases hno with ⟨hnb, hnk⟩
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    intro Jj hcl
    have hJall : ∀ f ≤ k, JPEvalCompl m shared Q X (J.set j Jj) ((j, ps, body, ρ) :: jps) f := by
      intro f
      induction f using Nat.strongRecOn with
      | _ f ihf =>
        intro hf j' vs ps' body' ρ0' outer hdw hlen ⟨g, hg, out', hev', hok'⟩
        by_cases heq : j' = j
        · subst heq
          rw [List.dropWhile_cons, bne_self_eq_false, ite_eq_right Bool.false_ne_true] at hdw
          injection hdw with hhd htl; subst htl
          obtain ⟨_, rfl, rfl, rfl⟩ := Prod.mk.inj hhd
          dsimp only [PJEnv.set]; rw [ite_eq_left rfl]
          cases g with
          | zero => cases hev'
          | succ g' =>
            have hgf : g' < f := Nat.lt_of_succ_le hg
            have hgk : g' < k := Nat.lt_of_lt_of_le hgf hf
            exact hcl vs hlen (ihJmp g' hgk ((j', ps, body, ρ) :: jps) (J.set j' Jj)
              (ρ.bindAll ps vs) body Q X hnb (ihf g' hgf (Nat.le_of_lt hgk)) out' hev' hok')
        · have hne : (j, ps, body, ρ).1 ≠ j' := fun h => heq h.symm
          rw [dropWhile_ne_cons (·.1) (j, ps, body, ρ) hne jps] at hdw
          dsimp only [PJEnv.set]; rw [ite_eq_right heq]
          exact hJ j' vs ps' body' ρ0' outer hdw hlen ⟨g, Nat.le_trans hg hf, out', hev', hok'⟩
    exact PEval_complete_go ihJmp kcode ((j, ps, body, ρ) :: jps) (J.set j Jj) ρ Q X hnk
      (hJall k (Nat.le_refl k)) out hev hok
  | .jmp j as, jps, J, ρ, Q, X, _, hJ, out, hev, hok => by
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases hdw : jps.dropWhile (fun e => e.1 != j) with
    | nil => rw [hdw] at hev; cases hev
    | cons hd outer =>
      rcases hd with ⟨j1, ps, body, ρ0⟩; rw [hdw] at hev; revert hev
      cases ρ.evalArgs as with
      | none => intro hev; cases hev
      | some vs =>
        dsimp only; intro hev
        have hj1 : j1 = j := dropWhile_head_fst (·.1) j jps hdw
        subst hj1
        by_cases hlen : (vs.length == ps.length) = true
        · rw [ite_eq_left hlen] at hev
          exact hJ j1 vs ps body ρ0 outer hdw (beq_iff_eq.mp hlen) ⟨k, Nat.le_refl k, out, hev, hok⟩
        · rw [ite_eq_right hlen] at hev; cases hev
  | .cases x alts, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]; revert hev
    cases (ρ x).bind PVal.tag? with
    | none => intro hev; cases hev
    | some tag =>
      intro hev
      exact PEvalCtorAlts_complete_go ihJmp tag alts jps J ρ Q X hno hJ
        (fun hevd hokd => PEvalDfltAlts_complete_go ihJmp alts jps J ρ Q X hno hJ hevd hokd)
        out hev hok
  | .ret a, _, _, ρ, _, _, _, _, _, hev, hok => by
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]; revert hev
    cases ρ.evalArg a with
    | none => intro hev; cases hev
    | some _ => intro hev; cases hev; exact hok
  | .unreach, _, _, _, _, _, _, _, _, hev, hok => by
    rw [PEvalCode_succ_eq] at hev; cases hev; exact hok
  | .oset x i y kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]; revert hev
    cases ρ x with
    | none => intro hev; cases hev
    | some xv =>
      cases ρ.evalArg y with
      | none => intro hev; cases hev
      | some yv =>
        dsimp only
        cases xv.setObj i yv with
        | none => intro hev; cases hev
        | some xv' =>
          intro hev
          exact PEval_complete_go ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .uset x i y kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]; revert hev
    cases ρ x with
    | none => intro hev; cases hev
    | some xv =>
      cases ρ y with
      | none => intro hev; cases hev
      | some yv =>
        dsimp only
        cases xv.setUsize i yv with
        | none => intro hev; cases hev
        | some xv' =>
          intro hev
          exact PEval_complete_go ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .sset x n off y ty kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]; revert hev
    cases ρ x with
    | none => intro hev; cases hev
    | some xv =>
      cases ρ y with
      | none => intro hev; cases hev
      | some yv =>
        dsimp only
        cases xv.setScalar n off ty yv with
        | none => intro hev; cases hev
        | some xv' =>
          intro hev
          exact PEval_complete_go ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .setTag x cidx kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]; revert hev
    cases (ρ x).bind (·.setTag cidx) with
    | none => intro hev; cases hev
    | some xv' =>
      intro hev
      exact PEval_complete_go ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .inc _ _ _ kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok
  | .dec _ _ _ kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok
  | .del _ kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok =>
    PEval_complete_go ihJmp kcode jps J ρ Q X hno hJ out hev hok

private theorem PEvalCtorAlts_complete_go {m : LcModule} {shared : Bool} {k : Nat}
    (ihJmp : ∀ f < k, ∀ jps J ρ c Q X,
      noIsSharedCode c = true → JPEvalCompl m shared Q X J jps f →
      ∀ out, PEvalCode (f + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalInf m shared) J ρ Q X c)
    (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv)
      (Q : PPost) (X : PXPost) {kDW : Prop} {kDE : Option POutcome},
      noIsSharedAlts alts = true → JPEvalCompl m shared Q X J jps k →
      (∀ {out}, kDE = some out → OutcomeOk Q X out → kDW) →
      ∀ out, PEvalCtorAlts m shared (PEvalCallAt m shared k) (PEvalCode k m shared)
        jps ρ tag alts kDE = some out → OutcomeOk Q X out →
      PWpCtorAlts (modArityOf m) (PEvalInf m shared) J ρ Q X tag alts kDW
  | [], _, _, _, _, _, _, _, _, _, hd, _, hev, hok => hd hev hok
  | (.ctor ci _, b) :: rest, jps, J, ρ, Q, X, _, _, hno, hJ, hd, out, hev, hok => by
    dsimp only [noIsSharedAlts] at hno; rw [Bool.and_eq_true] at hno
    dsimp only [PEvalCtorAlts] at hev; dsimp only [PWpCtorAlts]
    by_cases hci : ci = tag
    · rw [ite_eq_left (beq_iff_eq.mpr hci)] at hev; rw [ite_eq_left hci]
      exact PEval_complete_go ihJmp b jps J ρ Q X hno.1 hJ out hev hok
    · rw [ite_eq_right (mt beq_iff_eq.mp hci)] at hev; rw [ite_eq_right hci]
      exact PEvalCtorAlts_complete_go ihJmp tag rest jps J ρ Q X hno.2 hJ hd out hev hok
  | (.dflt, _) :: rest, jps, J, ρ, Q, X, _, _, hno, hJ, hd, out, hev, hok => by
    dsimp only [noIsSharedAlts] at hno; rw [Bool.and_eq_true] at hno
    exact PEvalCtorAlts_complete_go ihJmp tag rest jps J ρ Q X hno.2 hJ hd out hev hok

private theorem PEvalDfltAlts_complete_go {m : LcModule} {shared : Bool} {k : Nat}
    (ihJmp : ∀ f < k, ∀ jps J ρ c Q X,
      noIsSharedCode c = true → JPEvalCompl m shared Q X J jps f →
      ∀ out, PEvalCode (f + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalInf m shared) J ρ Q X c) :
    ∀ (alts : List (LcPat × LcCode)) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv)
      (Q : PPost) (X : PXPost),
      noIsSharedAlts alts = true → JPEvalCompl m shared Q X J jps k →
      ∀ {out}, PEvalDfltAlts m shared (PEvalCallAt m shared k) (PEvalCode k m shared)
        jps ρ alts = some out → OutcomeOk Q X out →
      PWpDfltAlts (modArityOf m) (PEvalInf m shared) J ρ Q X alts
  | [], _, _, _, _, _, _, _, _, hev, _ => by cases hev
  | (.dflt, b) :: _, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedAlts] at hno; rw [Bool.and_eq_true] at hno
    exact PEval_complete_go ihJmp b jps J ρ Q X hno.1 hJ out hev hok
  | (.ctor _ _, _) :: rest, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedAlts] at hno; rw [Bool.and_eq_true] at hno
    exact PEvalDfltAlts_complete_go ihJmp rest jps J ρ Q X hno.2 hJ hev hok
end

private theorem PEvalCode_complete_PWp {m : LcModule} {shared : Bool} :
    ∀ k jps J ρ c Q X,
      noIsSharedCode c = true →
      JPEvalCompl m shared Q X J jps k →
      ∀ out, PEvalCode (k + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalInf m shared) J ρ Q X c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro jps J ρ c Q X hno hJ out hev hok
    exact PEval_complete_go
      (fun f hf jps' J' ρ' c' Q' X' hno' hJ' out' hev' hok' =>
        ih f hf jps' J' ρ' c' Q' X' hno' hJ' out' hev' hok')
      c jps J ρ Q X hno hJ out hev hok

/-- Completeness of `PEval` wrt `PWp` on `.isShared`-free code: if `PEval` succeeds with a
satisfying outcome, then `PWp` holds under `PEvalInf`. -/
public theorem PEval_complete_PWp {m : LcModule} {d : LcDecl} (hno : noIsSharedCode d.body = true)
    {fuel : Nat} {args : List PVal} {Q : PPost} {X : PXPost}
    {shared : Bool} {out : POutcome}
    (hfind : m.decls.find? (·.name == d.name) = some d)
    (hlen : args.length = d.params.length)
    (hev : PEval fuel m d.name args shared = some out) (hok : OutcomeOk Q X out) :
    PWp (modArityOf m) (PEvalInf m shared) PJEnv.empty
      (PValEnv.empty.bindAll d.params args) Q X d.body := by
  dsimp only [PEval] at hev
  rw [hfind] at hev; dsimp only at hev
  rw [ite_eq_left (beq_iff_eq.mpr hlen)] at hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    exact PEvalCode_complete_PWp f [] PJEnv.empty (PValEnv.empty.bindAll d.params args)
      d.body Q X hno (fun _ _ _ _ _ _ hdw _ _ => by cases hdw) out hev hok

/-- Every `.isShared`-free module satisfies `PModuleOk (PEvalInf m shared) m` whenever `m.decls`
has distinct names (i.e. `m.decls.find? (·.name == d.name) = some d` for all `d ∈ m.decls`). -/
public theorem PModuleOk_PEvalInf {m : LcModule} (hno : noIsSharedMod m = true)
    (hnodup : ∀ d ∈ m.decls, m.decls.find? (·.name == d.name) = some d) (shared : Bool) :
    PModuleOk (PEvalInf m shared) m := by
  intro d hd as Q X hlen ⟨fuel, out, hev, hok⟩
  exact PEval_complete_PWp ((List.all_eq_true.mp hno) d hd) (hnodup d hd) hlen hev hok

/-- Full adequacy (`PWp ⇔ PEval`) on the `.isShared`-free fragment. -/
public theorem PWp_iff_PEval {m : LcModule} {d : LcDecl} (hd : d ∈ m.decls)
    (hno : noIsSharedCode d.body = true)
    (hfind : m.decls.find? (·.name == d.name) = some d)
    {args : List PVal} (hlen : args.length = d.params.length)
    {Q : PPost} {X : PXPost} {shared : Bool} :
    PWp (modArityOf m) (PEvalInf m shared) PJEnv.empty
      (PValEnv.empty.bindAll d.params args) Q X d.body ↔
    ∃ fuel out, PEval fuel m d.name args shared = some out ∧ OutcomeOk Q X out :=
  ⟨PWp_terminates_PEval hd hlen hfind, fun ⟨_, _, hev, hok⟩ =>
    PEval_complete_PWp hno hfind hlen hev hok⟩

end LeanQbe.T.LeanLCNF.Sem
