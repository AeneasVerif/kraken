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

private theorem PEvalApply_of_PApply {m : LcModule} {shared : Bool} {K : PPost} {X : PXPost}
    (fn : PVal) (args : List PVal) (h : PApply (PEvalInf m shared) fn args K X) :
    ∃ f out, PEvalApply (PEvalCallAt m shared f) fn args = some out ∧ OutcomeOk K X out := by
  cases fn with
  | clo g arity fixed =>
    unfold PApply at h
    by_cases hemp : args.isEmpty = true
    · rw [ite_eq_left hemp] at h
      exact ⟨0, .ret (.clo g arity fixed), by unfold PEvalApply; rw [ite_eq_left hemp], h⟩
    · rw [ite_eq_right hemp] at h
      by_cases hrem : arity - fixed.length = 0
      · rw [dite_eq_left hrem] at h
        refine ⟨0, .panic panicBadClosure, ?_, h⟩
        unfold PEvalApply; rw [ite_eq_right hemp, dite_eq_left hrem]
      · rw [dite_eq_right hrem] at h
        by_cases hlt : args.length < arity - fixed.length
        · rw [dite_eq_left hlt] at h
          refine ⟨0, .ret (.clo g arity (fixed ++ args)), ?_, h⟩
          unfold PEvalApply; rw [ite_eq_right hemp, dite_eq_right hrem, dite_eq_left hlt]
        · rw [dite_eq_right hlt] at h
          by_cases heq : args.length = arity - fixed.length
          · rw [dite_eq_left heq] at h
            rcases h with ⟨P, E, ⟨f, out, hev, hok⟩, hP, hE⟩
            refine ⟨f, out, ?_, OutcomeOk_mono hP hE hok⟩
            unfold PEvalApply
            rw [ite_eq_right hemp, dite_eq_right hrem, dite_eq_right hlt, dite_eq_left heq]
            exact hev
          · rw [dite_eq_right heq] at h
            rcases h with ⟨P, E, ⟨f1, out1, hev1, hok1⟩, hP, hE⟩
            cases out1 with
            | panic c =>
              refine ⟨f1, .panic c, ?_, hE c hok1⟩
              unfold PEvalApply
              rw [ite_eq_right hemp, dite_eq_right hrem, dite_eq_right hlt, dite_eq_right heq,
                PEvalCallAt_eq_PEval, hev1]
            | ret r =>
              obtain ⟨f2, out2, hev2, hok2⟩ :=
                PEvalApply_of_PApply r (args.drop (arity - fixed.length)) (hP r hok1)
              refine ⟨Nat.max f1 f2, out2, ?_, hok2⟩
              unfold PEvalApply
              rw [ite_eq_right hemp, dite_eq_right hrem, dite_eq_right hlt, dite_eq_right heq]
              have h1' : PEvalCallAt m shared (Nat.max f1 f2) g
                  (fixed ++ args.take (arity - fixed.length)) = some (.ret r) := by
                rw [PEvalCallAt_eq_PEval]; exact PEval_fuel_mono (Nat.le_max_left f1 f2) hev1
              rw [h1']
              exact PEvalApply_mono (fun fn' args' out' hc =>
                PEvalCallAt_mono (Nat.le_max_right f1 f2) fn' args' hc)
                r (args.drop (arity - fixed.length)) hev2
  | erased | bits _ _ | nat _ | int _ | ctor _ _ _ | str _ | arr _ | barr _ =>
    unfold PApply at h
    exact ⟨0, .panic panicBadClosure, by unfold PEvalApply; rfl, h⟩
termination_by args.length
decreasing_by simp only [List.length_drop]; omega

/-- Join-point termination invariant for `PWp (PEvalInf ...)` → `∃ fuel, PEval ...`. -/
@[expose] public def JPEvalTerm (m : LcModule) (shared : Bool) (Q : PPost) (X : PXPost)
    (J : PJEnv) (jps : List PJEntry) : Prop :=
  ∀ j vs, J j vs →
    ∃ ps body ρ0 outer,
      jps.dropWhile (fun e => e.1 != j) = (j, ps, body, ρ0) :: outer ∧
      vs.length = ps.length ∧
      ∃ f out,
        PEvalCode f m shared ((j, ps, body, ρ0) :: outer) (ρ0.bindAll ps vs) body = some out ∧
        OutcomeOk Q X out

local macro "opt_split " r:ident " ← " h:ident " : " e:term " at " hyp:ident " => "
    body:tacticSeq : tactic =>
  `(tactic| (cases $h:ident : $e with
    | none => rw [$h:ident] at $hyp:ident; cases $hyp:ident
    | some $r:ident => rw [$h:ident] at $hyp:ident; dsimp only at $hyp:ident; ($body:tacticSeq)))

local macro "opt_split2 " r1:ident ", " r2:ident " ← " h1:ident ", " h2:ident " : "
    e1:term ", " e2:term " at " hyp:ident " => " body:tacticSeq : tactic =>
  `(tactic| (cases $h1:ident : $e1 with
    | none => rw [$h1:ident] at $hyp:ident; cases $hyp:ident
    | some $r1:ident => cases $h2:ident : $e2 with
      | none => rw [$h1:ident, $h2:ident] at $hyp:ident; cases $hyp:ident
      | some $r2:ident =>
        rw [$h1:ident, $h2:ident] at $hyp:ident; dsimp only at $hyp:ident; ($body:tacticSeq)))

private theorem PWp_let_terminates_go (m : LcModule) (shared : Bool)
    (x : Nat) (ty : LcTy) (v : LcVal) (kcode : LcCode) (jps : List PJEntry) (J : PJEnv)
    (ρ : PValEnv) (Q : PPost) (X : PXPost)
    (ihk : ∀ ρ', PWp (modArityOf m) (PEvalInf m shared) J ρ' Q X kcode →
      ∃ f out, PEvalCode (f + 1) m shared jps ρ' kcode = some out ∧ OutcomeOk Q X out)
    (hwp : PVal.wp (modArityOf m) (PEvalInf m shared) ρ ty v
      (fun r => PWp (modArityOf m) (PEvalInf m shared) J (ρ.set x r) Q X kcode) X) :
    ∃ f out, PEvalCode (f + 1) m shared jps ρ (.let_ x ty v kcode) = some out ∧
      OutcomeOk Q X out := by
  cases v with
  | lit l => cases l <;> exact ihk (ρ.set x _) hwp
  | erased => exact ihk (ρ.set x .erased) hwp
  | ap f as =>
    dsimp only [PVal.wp] at hwp
    cases hf : ρ f with
    | none => rw [hf] at hwp; cases hwp
    | some fn =>
      rw [hf] at hwp
      cases has : ρ.evalArgs as with
      | none => rw [has] at hwp; cases hwp
      | some vs =>
        rw [has] at hwp; dsimp only at hwp
        obtain ⟨f1, o1, hap, hok1⟩ := PEvalApply_of_PApply fn vs hwp
        cases o1 with
        | panic c =>
          refine ⟨f1, .panic c, ?_, hok1⟩
          rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]; rw [hf, has]; dsimp only
          rw [hap]
        | ret r =>
          obtain ⟨f2, out2, hev2, hok2⟩ := ihk (ρ.set x r) hok1
          refine ⟨Nat.max f1 f2, out2, ?_, hok2⟩
          rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]; rw [hf, has]; dsimp only
          have hap' := PEvalApply_mono (fun fn' args' out' hc =>
            PEvalCallAt_mono (Nat.le_max_left f1 f2) fn' args' hc) fn vs hap
          rw [hap']; exact PEvalCode_fuel_mono (Nat.succ_le_succ (Nat.le_max_right f1 f2)) hev2
  | ctor ci as =>
    dsimp only [PVal.wp] at hwp
    cases has : ρ.evalArgs as with
    | none => rw [has] at hwp; cases hwp
    | some vs =>
      rw [has] at hwp; dsimp only at hwp
      cases hmk : PVal.mkCtor ty ci vs with
      | none => rw [hmk] at hwp; cases hwp
      | some r =>
        rw [hmk] at hwp; dsimp only at hwp
        obtain ⟨f, out, hev, hok⟩ := ihk (ρ.set x r) hwp
        refine ⟨f, out, ?_, hok⟩
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [has]; simp only [Option.bind_some, hmk, Option.map_some]; exact hev
  | oproj i y =>
    dsimp only [PVal.wp] at hwp
    opt_split r ← hp : (ρ y).bind (·.getObj? i) at hwp =>
      obtain ⟨f, out, hev, hok⟩ := ihk (ρ.set x r) hwp
      exact ⟨f, out, (by
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [hp]; simp only [Option.map_some]; exact hev), hok⟩
  | uproj i y =>
    dsimp only [PVal.wp] at hwp
    opt_split r ← hp : (ρ y).bind (·.getUsize? i) at hwp =>
      obtain ⟨f, out, hev, hok⟩ := ihk (ρ.set x r) hwp
      exact ⟨f, out, (by
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [hp]; simp only [Option.map_some]; exact hev), hok⟩
  | sproj n off y =>
    dsimp only [PVal.wp] at hwp
    opt_split r ← hp : (ρ y).bind (·.getScalar? n off ty) at hwp =>
      obtain ⟨f, out, hev, hok⟩ := ihk (ρ.set x r) hwp
      exact ⟨f, out, (by
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [hp]; simp only [Option.map_some]; exact hev), hok⟩
  | fap f as =>
    dsimp only [PVal.wp] at hwp
    cases has : ρ.evalArgs as with
    | none => rw [has] at hwp; cases hwp
    | some vs =>
      rw [has] at hwp; dsimp only at hwp
      by_cases hoob : (f == "outOfBounds._redArg") = true
      · rw [ite_eq_left hoob] at hwp
        rcases vs with _ | ⟨dv, _ | _⟩
        · cases hwp
        · obtain ⟨f1, out, hev, hok⟩ := ihk (ρ.set x dv) hwp
          refine ⟨f1, out, ?_, hok⟩
          rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
          rw [has]; simp only [Option.bind_some, ite_eq_left hoob]
          rw [← PEvalCode_succ_eq]; exact hev
        · cases hwp
      · rw [ite_eq_right hoob] at hwp
        by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp] at hwp
          cases hpr : primP f vs with
          | none => rw [hpr] at hwp; cases hwp
          | some r =>
            rw [hpr] at hwp; dsimp only at hwp
            obtain ⟨f1, out, hev, hok⟩ := ihk (ρ.set x r) hwp
            refine ⟨f1, out, ?_, hok⟩
            rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
            rw [has]; simp only [Option.bind_some, ite_eq_right hoob, ite_eq_left hp, hpr,
              Option.map_some]; exact hev
        · rw [ite_eq_right hp] at hwp
          rcases hwp with ⟨P, E, ⟨f1, o1, hev1, hok1⟩, hP, hE⟩
          cases o1 with
          | panic c =>
            refine ⟨f1, .panic c, ?_, hE c hok1⟩
            rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
            simp only [has, Option.bind_some, ite_eq_right hoob, ite_eq_right hp]
            rw [PEvalCallAt_eq_PEval, hev1]
          | ret r =>
            obtain ⟨f2, out2, hev2, hok2⟩ := ihk (ρ.set x r) (hP r hok1)
            refine ⟨Nat.max f1 f2, out2, ?_, hok2⟩
            rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
            simp only [has, Option.bind_some, ite_eq_right hoob, ite_eq_right hp]
            have h1' : PEvalCallAt m shared (Nat.max f1 f2) f vs = some (.ret r) := by
              rw [PEvalCallAt_eq_PEval]; exact PEval_fuel_mono (Nat.le_max_left f1 f2) hev1
            rw [h1']; exact PEvalCode_fuel_mono (Nat.succ_le_succ (Nat.le_max_right f1 f2)) hev2
  | pap f as =>
    dsimp only [PVal.wp] at hwp
    cases ha : modArityOf m f with
    | none => rw [ha] at hwp; cases hwp
    | some a =>
      rw [ha] at hwp
      cases has : ρ.evalArgs as with
      | none => rw [has] at hwp; cases hwp
      | some vs =>
        rw [has] at hwp; dsimp only at hwp
        by_cases hlt : vs.length < a
        · rw [ite_eq_left hlt] at hwp
          obtain ⟨f1, out, hev, hok⟩ := ihk (ρ.set x (.clo f a vs)) hwp
          refine ⟨f1, out, ?_, hok⟩
          rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
          rw [ha, has]; dsimp only; rw [ite_eq_left hlt]; exact hev
        · rw [ite_eq_right hlt] at hwp; cases hwp
  | reset _ y =>
    dsimp only [PVal.wp] at hwp
    opt_split _v ← hy : ρ y at hwp =>
      obtain ⟨f1, out, hev, hok⟩ := ihk (ρ.set x .erased) hwp
      exact ⟨f1, out, (by
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [hy]; simp only [Option.map_some]; exact hev), hok⟩
  | reuse y ci _ as =>
    dsimp only [PVal.wp] at hwp
    opt_split2 _v, vs ← hy, has : ρ y, ρ.evalArgs as at hwp =>
      opt_split r ← hmk : PVal.mkCtor ty ci vs at hwp =>
        obtain ⟨f1, out, hev, hok⟩ := ihk (ρ.set x r) hwp
        refine ⟨f1, out, ?_, hok⟩
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [hy, has]; dsimp only; rw [hmk]; simp only [Option.map_some]; exact hev
  | box t y =>
    dsimp only [PVal.wp] at hwp
    opt_split r ← hb : (ρ y).bind (PVal.box t) at hwp =>
      obtain ⟨f1, out, hev, hok⟩ := ihk (ρ.set x r) hwp
      exact ⟨f1, out, (by
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [hb]; simp only [Option.map_some]; exact hev), hok⟩
  | unbox y =>
    dsimp only [PVal.wp] at hwp
    opt_split r ← hu : (ρ y).bind (PVal.unbox ty) at hwp =>
      obtain ⟨f1, out, hev, hok⟩ := ihk (ρ.set x r) hwp
      exact ⟨f1, out, (by
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [hu]; simp only [Option.map_some]; exact hev), hok⟩
  | isShared y =>
    dsimp only [PVal.wp] at hwp
    cases hy : ρ y with
    | none => rw [hy] at hwp; cases hwp.1
    | some _ =>
      rw [hy] at hwp
      obtain ⟨f1, out, hev, hok⟩ := ihk (ρ.set x (PVal.bool shared)) (hwp.2 shared)
      exact ⟨f1, out, by
        rw [PEvalCode_succ_eq]; dsimp only [PEvalStep, PEvalVal]
        rw [hy]; simp only [Option.map_some]; exact hev, hok⟩

mutual
private theorem PWp_terminates_go (m : LcModule) (shared : Bool) :
    ∀ (c : LcCode) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      JPEvalTerm m shared Q X J jps →
      PWp (modArityOf m) (PEvalInf m shared) J ρ Q X c →
      ∃ f out, PEvalCode (f + 1) m shared jps ρ c = some out ∧ OutcomeOk Q X out
  | .let_ x ty v kcode, jps, J, ρ, Q, X, hJ, hwp =>
    PWp_let_terminates_go m shared x ty v kcode jps J ρ Q X
      (fun ρ' h => PWp_terminates_go m shared kcode jps J ρ' Q X hJ h) hwp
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
        simp only [PJEnv.set, ↓reduceIte] at hmem
        refine ⟨ps, body, ρ, jps, ?_, hmem.1, hmem.2⟩
        simp
      · simp only [PJEnv.set] at hmem
        rw [ite_eq_right heq] at hmem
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
    obtain ⟨f, out, hev, hok⟩ := PWp_terminates_go m shared kcode ((j, ps, body, ρ) :: jps)
      (J.set j Jj) ρ Q X hJ' (hwp Jj hcl)
    exact ⟨f, out, hev, hok⟩
  | .jmp j as, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    opt_split vs ← has : ρ.evalArgs as at hwp =>
      obtain ⟨ps, body, ρ0, outer, hdw, hlen, f, out, hev, hok⟩ := hJ j vs hwp
      refine ⟨f, out, ?_, hok⟩
      rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]
      rw [hdw, has]; simp only [hlen, beq_self_eq_true, ↓reduceIte]; exact hev
  | .cases x alts, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    opt_split tag ← ht : (ρ x).bind PVal.tag? at hwp =>
      obtain ⟨f, out, hev, hok⟩ := PWpCtorAlts_terminates_go m shared tag alts jps J ρ Q X
        (fun f' => PEvalDfltAlts m shared (PEvalCallAt m shared f') (PEvalCode f' m shared)
          jps ρ alts)
        hJ (fun hd => PWpDfltAlts_terminates_go m shared alts jps J ρ Q X hJ hd) hwp
      exact ⟨f, out, by rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [ht]; exact hev, hok⟩
  | .ret a, jps, J, ρ, Q, X, _, hwp => by
    dsimp only [PWp] at hwp
    opt_split v ← ha : ρ.evalArg a at hwp =>
      exact ⟨0, .ret v, by rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [ha]; rfl, hwp⟩
  | .unreach, _, _, _, _, _, _, hwp => ⟨0, .panic panicUnreachable, rfl, hwp⟩
  | .oset x i y kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    opt_split2 xv, yv ← hx, hy : ρ x, ρ.evalArg y at hwp =>
      opt_split xv' ← hs : xv.setObj i yv at hwp =>
        obtain ⟨f, out, hev, hok⟩ :=
          PWp_terminates_go m shared kcode jps J (ρ.set x xv') Q X hJ hwp
        exact ⟨f, out, by
          rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [hx, hy]; simp only [hs]; exact hev,
          hok⟩
  | .uset x i y kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    opt_split2 xv, yv ← hx, hy : ρ x, ρ y at hwp =>
      opt_split xv' ← hs : xv.setUsize i yv at hwp =>
        obtain ⟨f, out, hev, hok⟩ :=
          PWp_terminates_go m shared kcode jps J (ρ.set x xv') Q X hJ hwp
        exact ⟨f, out, by
          rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [hx, hy]; simp only [hs]; exact hev,
          hok⟩
  | .sset x n off y ty kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    opt_split2 xv, yv ← hx, hy : ρ x, ρ y at hwp =>
      opt_split xv' ← hs : xv.setScalar n off ty yv at hwp =>
        obtain ⟨f, out, hev, hok⟩ :=
          PWp_terminates_go m shared kcode jps J (ρ.set x xv') Q X hJ hwp
        exact ⟨f, out, by
          rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [hx, hy]; simp only [hs]; exact hev,
          hok⟩
  | .setTag x cidx kcode, jps, J, ρ, Q, X, hJ, hwp => by
    dsimp only [PWp] at hwp
    opt_split xv' ← hs : (ρ x).bind (·.setTag cidx) at hwp =>
      obtain ⟨f, out, hev, hok⟩ :=
        PWp_terminates_go m shared kcode jps J (ρ.set x xv') Q X hJ hwp
      exact ⟨f, out, by rw [PEvalCode_succ_eq]; dsimp only [PEvalStep]; rw [hs]; exact hev, hok⟩
  | .inc _ _ _ kcode, jps, J, ρ, Q, X, hJ, hwp =>
    PWp_terminates_go m shared kcode jps J ρ Q X hJ hwp
  | .dec _ _ _ kcode, jps, J, ρ, Q, X, hJ, hwp =>
    PWp_terminates_go m shared kcode jps J ρ Q X hJ hwp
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
      refine ⟨f, out, ?_, hok⟩
      dsimp only [PEvalCtorAlts]
      rw [ite_eq_left (beq_iff_eq.mpr hci)]
      exact hev
    · rw [ite_eq_right hci] at hwp
      obtain ⟨f, out, hev, hok⟩ :=
        PWpCtorAlts_terminates_go m shared tag rest jps J ρ Q X dfltAt hJ hd hwp
      refine ⟨f, out, ?_, hok⟩
      dsimp only [PEvalCtorAlts]
      rw [ite_eq_right (mt beq_iff_eq.mp hci)]
      exact hev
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
    refine ⟨f, out, fun f' hle => ?_, hok⟩
    exact PEvalStep_mono (fun fn args out' hc => PEvalCallAt_mono hle fn args hc)
      (fun jps' ρ' b' out' hj => PEvalCode_fuel_mono hle hj) b jps ρ hev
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
  dsimp only [PEval]
  rw [hfind]; dsimp only
  rw [ite_eq_left (beq_iff_eq.mpr hlen)]
  exact hev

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
  cases fn with
  | clo g arity fixed =>
    unfold PEvalApply at hev
    unfold PApply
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
              refine ⟨fun y => y = r, fun _ => False,
                ⟨f, .ret r, ?_, rfl⟩, fun y hy => by subst hy; exact hok, fun _ hf => False.elim hf⟩
              rw [← PEvalCallAt_eq_PEval]; exact hev
            | panic c =>
              refine ⟨fun _ => False, fun z => z = c, ⟨f, .panic c, ?_, rfl⟩,
                fun _ hf => False.elim hf, fun z hz => by subst hz; exact hok⟩
              rw [← PEvalCallAt_eq_PEval]; exact hev
          · rw [dite_eq_right heq] at hev ⊢
            cases hres : PEvalCallAt m shared f g (fixed ++ args.take (arity - fixed.length)) with
            | none => rw [hres] at hev; cases hev
            | some o1 =>
              rw [hres] at hev
              rw [PEvalCallAt_eq_PEval] at hres
              cases o1 with
              | panic c =>
                cases hev
                exact ⟨fun _ => False, fun z => z = c, ⟨f, .panic c, hres, rfl⟩,
                  fun _ hf => False.elim hf, fun _ hz => by subst hz; exact hok⟩
              | ret r =>
                exact ⟨fun y => y = r, fun _ => False, ⟨f, .ret r, hres, rfl⟩,
                  fun y hy => by rw [hy]; exact PApply_of_PEvalApply r _ hev hok,
                  fun _ hf => False.elim hf⟩
  | erased | bits _ _ | nat _ | int _ | ctor _ _ _ | str _ | arr _ | barr _ =>
    unfold PEvalApply at hev; unfold PApply; cases hev; exact hok
termination_by args.length
decreasing_by
  simp only [List.length_drop]
  omega

private theorem peval_ret_opt {opt : Option PVal} {k : PVal → Option POutcome} {out : POutcome}
    (h : (match opt.map POutcome.ret with
      | some (POutcome.ret r) => k r | other => other) = some out) :
    ∃ r, opt = some r ∧ k r = some out := by
  cases opt with | none => cases h | some r => exact ⟨r, rfl, h⟩

private theorem PEval_let_complete_go (m : LcModule) (shared : Bool) (k : Nat)
    (x : Nat) (ty : LcTy) (v : LcVal) (kcode : LcCode) (jps : List PJEntry) (J : PJEnv)
    (ρ : PValEnv) (Q : PPost) (X : PXPost)
    (hnv : noIsSharedVal v = true)
    (ihk : ∀ ρ' out', PEvalCode (k + 1) m shared jps ρ' kcode = some out' →
      OutcomeOk Q X out' → PWp (modArityOf m) (PEvalInf m shared) J ρ' Q X kcode)
    (out : POutcome) (hev : PEvalCode (k + 1) m shared jps ρ (.let_ x ty v kcode) = some out)
    (hok : OutcomeOk Q X out) :
    PVal.wp (modArityOf m) (PEvalInf m shared) ρ ty v
      (fun r => PWp (modArityOf m) (PEvalInf m shared) J (ρ.set x r) Q X kcode) X := by
  rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev
  cases v with
  | lit l => cases l <;> exact ihk (ρ.set x _) out hev hok
  | erased => exact ihk (ρ.set x .erased) out hev hok
  | ap f as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    cases hf : ρ f with
    | none => rw [hf] at hev; cases hev
    | some fn =>
      rw [hf] at hev
      cases has : ρ.evalArgs as with
      | none => rw [has] at hev; cases hev
      | some vs =>
        rw [has] at hev; dsimp only at hev ⊢
        cases hap : PEvalApply (PEvalCallAt m shared k) fn vs with
        | none => rw [hap] at hev; cases hev
        | some o1 =>
          rw [hap] at hev; refine PApply_of_PEvalApply fn vs hap ?_
          cases o1 with
          | ret r => exact ihk (ρ.set x r) out hev hok
          | panic _ => cases hev; exact hok
  | ctor ci as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    cases has : ρ.evalArgs as with
    | none => rw [has] at hev; simp only [Option.bind_none] at hev; cases hev
    | some vs =>
      rw [has] at hev; simp only [Option.bind_some] at hev; dsimp only at hev ⊢
      cases hmk : PVal.mkCtor ty ci vs with
      | none => rw [hmk] at hev; simp only [Option.map_none] at hev; cases hev
      | some r =>
        rw [hmk] at hev; simp only [Option.map_some] at hev; exact ihk (ρ.set x r) out hev hok
  | oproj i y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    obtain ⟨r, hp, hr⟩ := peval_ret_opt (opt := (ρ y).bind (·.getObj? i)) hev
    rw [hp]; exact ihk (ρ.set x r) out hr hok
  | uproj i y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    obtain ⟨r, hp, hr⟩ := peval_ret_opt (opt := (ρ y).bind (·.getUsize? i)) hev
    rw [hp]; exact ihk (ρ.set x r) out hr hok
  | sproj n off y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    obtain ⟨r, hp, hr⟩ := peval_ret_opt (opt := (ρ y).bind (·.getScalar? n off ty)) hev
    rw [hp]; exact ihk (ρ.set x r) out hr hok
  | fap f as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    cases has : ρ.evalArgs as with
    | none => rw [has] at hev; simp only [Option.bind_none] at hev; cases hev
    | some vs =>
      rw [has] at hev; simp only [Option.bind_some] at hev; dsimp only at hev ⊢
      by_cases hoob : (f == "outOfBounds._redArg") = true
      · rw [ite_eq_left hoob] at hev ⊢
        rcases vs with _ | ⟨dv, _ | _⟩
        · cases hev
        · exact ihk (ρ.set x dv) out hev hok
        · cases hev
      · rw [ite_eq_right hoob] at hev ⊢
        by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp] at hev ⊢
          cases hpr : primP f vs with
          | none => rw [hpr] at hev; simp only [Option.map_none] at hev; cases hev
          | some r =>
            rw [hpr] at hev; simp only [Option.map_some] at hev; exact ihk (ρ.set x r) out hev hok
        · rw [ite_eq_right hp] at hev ⊢
          cases hres : PEvalCallAt m shared k f vs with
          | none => rw [hres] at hev; cases hev
          | some o1 =>
            rw [hres] at hev; rw [PEvalCallAt_eq_PEval] at hres
            cases o1 with
            | ret r =>
              exact ⟨fun y => y = r, fun _ => False, ⟨k, .ret r, hres, rfl⟩,
                fun y hy => hy ▸ ihk (ρ.set x r) out hev hok, fun _ hf => False.elim hf⟩
            | panic c =>
              cases hev
              exact ⟨fun _ => False, fun z => z = c, ⟨k, .panic c, hres, rfl⟩,
                fun _ hf => False.elim hf, fun _ hz => by subst hz; exact hok⟩
  | pap f as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    cases ha : modArityOf m f with
    | none => rw [ha] at hev; cases hev
    | some a =>
      rw [ha] at hev
      cases has : ρ.evalArgs as with
      | none => rw [has] at hev; cases hev
      | some vs =>
        rw [has] at hev; dsimp only at hev ⊢
        by_cases hlt : vs.length < a
        · rw [ite_eq_left hlt] at hev ⊢; exact ihk (ρ.set x (.clo f a vs)) out hev hok
        · rw [ite_eq_right hlt] at hev; cases hev
  | reset _ y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    cases hy : ρ y with
    | none => rw [hy] at hev; simp only [Option.map_none] at hev; cases hev
    | some _ =>
      rw [hy] at hev; simp only [Option.map_some] at hev; exact ihk (ρ.set x .erased) out hev hok
  | reuse y ci _ as =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    cases hy : ρ y with
    | none => rw [hy] at hev; cases hev
    | some _ =>
      rw [hy] at hev
      cases has : ρ.evalArgs as with
      | none => rw [has] at hev; cases hev
      | some vs =>
        rw [has] at hev; dsimp only at hev ⊢
        cases hmk : PVal.mkCtor ty ci vs with
        | none => rw [hmk] at hev; simp only [Option.map_none] at hev; cases hev
        | some r =>
          rw [hmk] at hev; simp only [Option.map_some] at hev; dsimp only at hev ⊢
          exact ihk (ρ.set x r) out hev hok
  | box t y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    obtain ⟨r, hb, hr⟩ := peval_ret_opt (opt := (ρ y).bind (PVal.box t)) hev
    rw [hb]; exact ihk (ρ.set x r) out hr hok
  | unbox y =>
    dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
    obtain ⟨r, hu, hr⟩ := peval_ret_opt (opt := (ρ y).bind (PVal.unbox ty)) hev
    rw [hu]; exact ihk (ρ.set x r) out hr hok
  | isShared _ => dsimp only [noIsSharedVal] at hnv; cases hnv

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
    exact PEval_let_complete_go m shared k x ty v kcode jps J ρ Q X hno.1
      (fun ρ' out' hev' hok' => PEval_complete_go ihJmp kcode jps J ρ' Q X hno.2 hJ out' hev' hok')
      out hev hok
  | .jp j ps body kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [Bool.and_eq_true] at hno
    rcases hno with ⟨hnb, hnk⟩
    rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev
    dsimp only [PWp]
    intro Jj hcl
    have hJall : ∀ f ≤ k, JPEvalCompl m shared Q X (J.set j Jj) ((j, ps, body, ρ) :: jps) f := by
      intro f
      induction f using Nat.strongRecOn with
      | _ f ihf =>
        intro hf j' vs ps' body' ρ0' outer hdw hlen ⟨g, hg, out', hev', hok'⟩
        by_cases heq : j' = j
        · rw [heq] at hdw hev'
          simp only [List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.cons.injEq, Prod.mk.injEq] at hdw
          rcases hdw with ⟨⟨_, hps, hbody, hρ⟩, houter⟩
          subst hps hbody hρ houter
          simp only [PJEnv.set, heq, ↓reduceIte]
          cases g with
          | zero => dsimp only [PEvalCode] at hev'; cases hev'
          | succ g' =>
            have hgf : g' < f := by omega
            have hgk : g' < k := by omega
            exact hcl vs hlen (ihJmp g' hgk ((j, ps, body, ρ) :: jps) (J.set j Jj)
              (ρ.bindAll ps vs) body Q X hnb (ihf g' hgf (by omega)) out' hev' hok')
        · have hne : (j, ps, body, ρ).1 ≠ j' := fun h => heq h.symm
          rw [dropWhile_ne_cons (·.1) (j, ps, body, ρ) hne jps] at hdw
          simp only [PJEnv.set]
          rw [ite_eq_right heq]
          exact hJ j' vs ps' body' ρ0' outer hdw hlen ⟨g, by omega, out', hev', hok'⟩
    exact PEval_complete_go ihJmp kcode ((j, ps, body, ρ) :: jps) (J.set j Jj) ρ Q X hnk
      (hJall k (Nat.le_refl k)) out hev hok
  | .jmp j as, jps, J, ρ, Q, X, _, hJ, out, hev, hok => by
    rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev
    dsimp only [PWp]
    cases hdw : jps.dropWhile (fun e => e.1 != j) with
    | nil => rw [hdw] at hev; cases hev
    | cons hd outer =>
      rcases hd with ⟨j1, ps, body, ρ0⟩
      rw [hdw] at hev
      cases has : ρ.evalArgs as with
      | none => rw [has] at hev; cases hev
      | some vs =>
        rw [has] at hev; dsimp only at hev ⊢
        have hj1 : j1 = j := dropWhile_head_fst (·.1) j jps hdw
        subst hj1
        by_cases hlen : (vs.length == ps.length) = true
        · rw [ite_eq_left hlen] at hev
          exact hJ j1 vs ps body ρ0 outer hdw (beq_iff_eq.mp hlen)
            ⟨k, Nat.le_refl k, out, hev, hok⟩
        · rw [ite_eq_right hlen] at hev; cases hev
  | .cases x alts, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]
    opt_split tag ← ht : (ρ x).bind PVal.tag? at hev =>
      exact PEvalCtorAlts_complete_go ihJmp tag alts jps J ρ Q X hno hJ
        (fun hevd hokd => PEvalDfltAlts_complete_go ihJmp alts jps J ρ Q X hno hJ hevd hokd)
        out hev hok
  | .ret a, _, _, ρ, _, _, _, _, out, hev, hok => by
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases ha : ρ.evalArg a with
    | none => rw [ha] at hev; cases hev
    | some v => rw [ha] at hev; simp only [Option.map_some] at hev ⊢; cases hev; exact hok
  | .unreach, _, _, _, _, _, _, _, out, hev, hok => by
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; cases hev; exact hok
  | .oset x i y kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]
    opt_split2 xv, yv ← hx, hy : ρ x, ρ.evalArg y at hev =>
      opt_split xv' ← hs : xv.setObj i yv at hev =>
        dsimp only; rw [hs]; dsimp only
        exact PEval_complete_go ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .uset x i y kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]
    opt_split2 xv, yv ← hx, hy : ρ x, ρ y at hev =>
      opt_split xv' ← hs : xv.setUsize i yv at hev =>
        dsimp only; rw [hs]; dsimp only
        exact PEval_complete_go ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .sset x n off y ty kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]
    opt_split2 xv, yv ← hx, hy : ρ x, ρ y at hev =>
      opt_split xv' ← hs : xv.setScalar n off ty yv at hev =>
        dsimp only; rw [hs]; dsimp only
        exact PEval_complete_go ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .setTag x cidx kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno; rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev; dsimp only [PWp]
    opt_split xv' ← hs : (ρ x).bind (·.setTag cidx) at hev =>
      exact PEval_complete_go ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .inc _ _ _ kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok =>
    PEval_complete_go ihJmp kcode jps J ρ Q X hno hJ out hev hok
  | .dec _ _ _ kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok =>
    PEval_complete_go ihJmp kcode jps J ρ Q X hno hJ out hev hok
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
    dsimp only [PEvalCtorAlts] at hev
    dsimp only [PWpCtorAlts]
    by_cases hci : ci = tag
    · rw [ite_eq_left (beq_iff_eq.mpr hci)] at hev
      rw [ite_eq_left hci]
      exact PEval_complete_go ihJmp b jps J ρ Q X hno.1 hJ out hev hok
    · rw [ite_eq_right (mt beq_iff_eq.mp hci)] at hev
      rw [ite_eq_right hci]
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
  | [], _, _, _, _, _, _, _, _, hev, _ => by dsimp only [PEvalDfltAlts] at hev; cases hev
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
  | zero => dsimp only [PEvalCode] at hev; cases hev
  | succ f =>
    refine PEvalCode_complete_PWp f [] PJEnv.empty (PValEnv.empty.bindAll d.params args)
      d.body Q X hno ?_ out hev hok
    intro j vs ps body ρ0 outer hdw _ _
    simp at hdw

/-- Every `.isShared`-free module satisfies `PModuleOk (PEvalInf m shared) m` whenever `m.decls`
has distinct names (i.e. `m.decls.find? (·.name == d.name) = some d` for all `d ∈ m.decls`). -/
public theorem PModuleOk_PEvalInf {m : LcModule} (hno : noIsSharedMod m = true)
    (hnodup : ∀ d ∈ m.decls, m.decls.find? (·.name == d.name) = some d) (shared : Bool) :
    PModuleOk (PEvalInf m shared) m := by
  intro d hd as Q X hlen ⟨fuel, out, hev, hok⟩
  have hdb : noIsSharedCode d.body = true := (List.all_eq_true.mp hno) d hd
  exact PEval_complete_PWp hdb (hnodup d hd) hlen hev hok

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
