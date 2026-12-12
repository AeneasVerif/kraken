module

public import LeanQbe.T.CondThreadOpt
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.Module
import LeanQbe.T.CondThreadOptLemmas1
import LeanQbe.T.PassEnvKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.OptFlatBranchShortcircuitLemmas

/-!
# Soundness Proofs for `CondThreadOpt` — Part 2 (`condThreadPass` WP, `callsOk`, & Entrypoints)

Proves `OptValCtx`, `peelThreadHead_wp`, `rewriteCTInline_wp`, `rewriteCTAux_wp`, `*_callsOk`,
and top-level `Func.condThreadWithPlan_*` and `Func.condThreadPass_*`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open CondThreadOpt

namespace CondThreadOptImpl

/-! ### WP refinement (`peelThreadHead_wp`, `rewriteCTInline_wp`, `rewriteCTAux_wp`) -/

/-- Value-recovery invariant linking `Arg (CTOptV Val)` bindings to concrete `Val` values,
forbidding `.var none`. -/
private def OptValCtx (G : Ctx (Arg (CTOptV Val)) Val) : Prop :=
  ∀ q ∈ G, ∃ ra : Arg Val q.1, toRealArg? q.2.1 = some ra ∧ ra.val = q.2.2

private theorem OptValCtx.flattenArg {G : Ctx (Arg (CTOptV Val)) Val} (hG : OptValCtx G)
    {t : Ty} {a : Arg (Arg (CTOptV Val)) t} {v : Arg Val t} (ha : ArgRel G t a v) :
    ∃ ra : Arg Val t, toRealArg? (LeanQbe.T.flattenArg a) = some ra ∧ ra.val = v.val := by
  cases ha with
  | imm c => exact ⟨.imm c, rfl, rfl⟩
  | var hm => exact hG _ hm

private theorem trel_toRealArgs?_flattenArgs_wp {G : Ctx (Arg (CTOptV Val)) Val}
    (hG : OptValCtx G) {ts : List Ty}
    {as : Tup (Arg (Arg (CTOptV Val))) ts} {vs : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) as vs) :
    ∃ ras : Tup (Arg Val) ts, toRealArgs? (flattenArgs as) = some ras ∧ vals ras = vals vs := by
  induction h with
  | nil => exact ⟨(), rfl, rfl⟩
  | cons ha _ ih =>
    obtain ⟨ra, hra, hval⟩ := hG.flattenArg ha
    obtain ⟨ras, hras, hvals⟩ := ih
    refine ⟨(ra, ras), ?_, Prod.ext hval hvals⟩
    dsimp only [flattenArgs, tupMapArg, toRealArgs?]; rw [hra, hras]; rfl

private theorem OptValCtx.of_toRealArgs? {G : Ctx (Arg (CTOptV Val)) Val} (hG : OptValCtx G)
    {ts : List Ty} : ∀ {as : Tup (Arg (CTOptV Val)) ts} {ras : Tup (Arg Val) ts},
    toRealArgs? as = some ras → OptValCtx (Tup.zip as (vals ras) ++ G) := by
  induction ts with
  | nil => intro () () _; exact hG
  | cons _ _ ih =>
    intro (a, as) (ra, ras) h
    dsimp only [toRealArgs?, Bind.bind, Option.bind] at h
    cases ha : toRealArg? a with
    | none => rw [ha] at h; cases h
    | some _ =>
      rw [ha] at h; dsimp only at h
      cases has : toRealArgs? as with
      | none => rw [has] at h; cases h
      | some _ =>
        rw [has] at h; cases h
        exact CtxPred.cons (P := fun t x y => ∃ ra : Arg Val t, toRealArg? x = some ra ∧ ra.val = y)
          ⟨_, ha, rfl⟩ (ih has)

private theorem OptValCtx.of_toOptArgTup {G : Ctx (Arg (CTOptV Val)) Val} (hG : OptValCtx G)
    {ts : List Ty} (xs : Tup Val ts) : OptValCtx (Tup.zip (toOptArgTup xs) xs ++ G) := by
  induction ts with
  | nil => cases xs; exact hG
  | cons _ _ ih =>
    rcases xs with ⟨x, xs⟩
    exact CtxPred.cons (P := fun t a y => ∃ ra : Arg Val t, toRealArg? a = some ra ∧ ra.val = y)
      ⟨.var x, rfl, rfl⟩ (ih xs)

private theorem OptValCtx.cons_var {G : Ctx (Arg (CTOptV Val)) Val} (hG : OptValCtx G)
    {t : Ty} (v : Val t) : OptValCtx (⟨t, .var (some v), v⟩ :: G) :=
  CtxPred.cons (P := fun t a y => ∃ ra : Arg Val t, toRealArg? a = some ra ∧ ra.val = y)
    ⟨.var v, rfl, rfl⟩ hG

private theorem OptValCtx.toRealArgs?_zip {G : Ctx (Arg (CTOptV Val)) Val} (_hG : OptValCtx G)
    {ts : List Ty} : ∀ {a : Tup (Arg (CTOptV Val)) ts} {xs : Tup Val ts},
    (∀ q ∈ Tup.zip a xs, ∃ ra : Arg Val q.1, toRealArg? q.2.1 = some ra ∧ ra.val = q.2.2) →
    ∃ ra : Tup (Arg Val) ts, toRealArgs? a = some ra ∧ vals ra = xs := by
  induction ts with
  | nil => intro () () _; exact ⟨(), rfl, rfl⟩
  | cons _ _ ih =>
    intro (a, as) (x, xs) ha
    obtain ⟨ra₁, hra₁, hv₁⟩ := ha _ List.mem_cons_self
    obtain ⟨ras, hras, hvs⟩ := ih (fun _ hp => ha _ (List.mem_cons_of_mem _ hp))
    refine ⟨(ra₁, ras), ?_, Prod.ext hv₁ hvs⟩
    dsimp only [toRealArgs?]; rw [hra₁, hras]; rfl

private theorem toRealArgs?_immsTup {V : Ty → Type} {ts : List Ty} (cs : Tup Val ts) :
    toRealArgs? (V := V) (immsTup cs) = some (immsTup cs) := by
  induction ts with
  | nil => cases cs; rfl
  | cons _ _ ih =>
    rcases cs with ⟨c, cs⟩
    dsimp only [immsTup, toRealArgs?, toRealArg?]; rw [ih cs]; rfl

private theorem toRealArgs?_cons_inv {V : Ty → Type} {t : Ty} {ts : List Ty}
    {x : Arg (CTOptV V) t} {xs : Tup (Arg (CTOptV V)) ts}
    {rx : Arg V t} {rxs : Tup (Arg V) ts}
    (h : toRealArgs? (ts := t :: ts) (x, xs) = some (rx, rxs)) :
    toRealArg? x = some rx ∧ toRealArgs? xs = some rxs := by
  dsimp only [toRealArgs?, Bind.bind, Option.bind] at h
  cases hx : toRealArg? x with
  | none => rw [hx] at h; cases h
  | some _ =>
    rw [hx] at h; dsimp only at h
    cases hxs : toRealArgs? xs with
    | none => rw [hxs] at h; cases h
    | some _ => rw [hxs] at h; cases h; exact ⟨rfl, rfl⟩

private theorem toRealArgs?_getTupMem {V : Ty → Type} {u : Ty} {ts : List Ty}
    (m : Member u ts) {a : Tup (Arg (CTOptV V)) ts} {ra : Tup (Arg V) ts}
    (h : toRealArgs? a = some ra) : toRealArg? (getTupMem m a) = some (getTupMem m ra) := by
  induction m with
  | here =>
    rcases a with ⟨x, xs⟩; rcases ra with ⟨rx, rxs⟩
    exact (toRealArgs?_cons_inv h).1
  | there _ ih =>
    rcases a with ⟨x, xs⟩; rcases ra with ⟨rx, rxs⟩
    exact ih (toRealArgs?_cons_inv h).2

private theorem toRealArgs?_dropTupMem {V : Ty → Type} {u : Ty} {ts : List Ty}
    (m : Member u ts) {a : Tup (Arg (CTOptV V)) ts} {ra : Tup (Arg V) ts}
    (h : toRealArgs? a = some ra) : toRealArgs? (dropTupMem m a) = some (dropTupMem m ra) := by
  induction m with
  | here =>
    rcases a with ⟨x, xs⟩; rcases ra with ⟨rx, rxs⟩
    exact (toRealArgs?_cons_inv h).2
  | there m ih =>
    rcases a with ⟨x, xs⟩; rcases ra with ⟨rx, rxs⟩
    obtain ⟨hx, hxs⟩ := toRealArgs?_cons_inv h
    change toRealArgs? (ts := _ :: eraseMem m) (x, dropTupMem m xs) = some (rx, dropTupMem m rxs)
    dsimp only [toRealArgs?, Bind.bind, Option.bind]
    rw [hx, ih hxs]; rfl

private theorem OptValCtx.tup_insertTupMem {u : Ty} {ts : List Ty}
    (m : Member u ts) (b : Val u) (xs : Tup Val (eraseMem m)) :
    ∀ q ∈ Tup.zip (insertTupMem m (.imm b) (toOptArgTup xs)) (insertTupMem m b xs),
      ∃ ra : Arg Val q.1, toRealArg? q.2.1 = some ra ∧ ra.val = q.2.2 := by
  induction m with
  | here =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨.imm b, rfl, rfl⟩
    · exact OptValCtx.of_toOptArgTup (fun _ h => by cases h) xs _ (List.mem_append_left [] hq')
  | there m ih =>
    rcases xs with ⟨x, xs⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨.var x, rfl, rfl⟩
    · exact ih xs q hq'

private theorem tupImms?_real_eq {ts : List Ty} :
    ∀ {a : Tup (Arg (CTOptV Val)) ts} {ra : Tup (Arg Val) ts} {vts : Tup Val ts},
    toRealArgs? a = some ra → tupImms? a = some vts → vals ra = vts := by
  induction ts with
  | nil => intro () () () _ _; rfl
  | cons _ _ ih =>
    intro (x, xs) (rx, rxs) (v, vs) hr hi
    obtain ⟨hx, hxs⟩ := toRealArgs?_cons_inv hr
    dsimp only [tupImms?, Bind.bind, Option.bind] at hi
    cases x with
    | var _ => cases hi
    | imm c =>
      dsimp only [Arg.imm?] at hi
      cases hixs : tupImms? xs with
      | none => rw [hixs] at hi; cases hi
      | some _ =>
        rw [hixs] at hi; cases hi; cases hx
        exact Prod.ext rfl (ih hxs hixs)

private theorem evalThreadLet?_opt_wp {sig dts : List Ty} (code : OpCode sig dts)
    {args₁ : Tup (Arg (CTOptV Val)) sig} {ra₁ : Tup (Arg Val) sig} {vs₂ : Tup Val sig}
    (hreal : toRealArgs? args₁ = some ra₁) (hvs : vals ra₁ = vs₂)
    {out : Tup (Arg (CTOptV Val)) dts} (heval : evalThreadLet? code args₁ = some out)
    {post : Tup Val dts → Prop} (hw : code.wp vs₂ post) :
    ∃ rout : Tup (Arg Val) dts, toRealArgs? out = some rout ∧ post (vals rout) := by
  rw [← hvs] at hw
  cases evalThreadLet?_cases code with
  | copy _ =>
    rcases args₁ with ⟨a, _⟩; rcases ra₁ with ⟨r, _⟩
    cases heval
    exact ⟨(r, ()), hreal, hw⟩
  | other code heq =>
    rw [heq] at heval
    by_cases hs : isThreadSafeOp code = true
    · rw [ite_eq_left hs] at heval
      cases hv : tupImms? args₁ with
      | none => rw [hv] at heval; cases heval
      | some vts =>
        rw [hv] at heval; dsimp only [Option.bind] at heval
        cases hev : OpCode.eval? code vts with
        | none => rw [hev] at heval; cases heval
        | some cs =>
          rw [hev] at heval; cases heval
          rw [tupImms?_real_eq hreal hv] at hw
          exact ⟨immsTup cs, toRealArgs?_immsTup cs,
            by rw [immsTup_vals]; exact OpCode.eval?_sound code vts post hev hw⟩
    · rw [ite_eq_right hs] at heval; cases heval

/-- Target-side `Closed` predicate for `ctSrcCont`. -/
private def ctSrcTargetPred {ts : List Ty} (tgt : CTTarget Val Cont ts) (xs : Tup Val ts)
    (m : Mem 64) : Prop :=
  match tgt with
  | .keep j => j xs m
  | .dead => True
  | .split mem lT? lF? lD? =>
    (match lD? with | some jD => jD xs m | none => True) ∧
    (getTupMem mem xs = true →
      match lT? with | some jT => jT (dropTupMem mem xs) m | none => True) ∧
    (getTupMem mem xs = false → match lF? with | some jF => jF (dropTupMem mem xs) m | none => True)

/-- Weakest-precondition label invariant for `(l : CTLabel Val Cont rs ts, J : Cont ts)`. -/
private def CTTargetWp (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) {ts : List Ty}
    (tgt : CTTarget Val Cont ts) (J : Cont ts) : Prop :=
  ∀ (a : Tup (Arg (CTOptV Val)) ts) (ra : Tup (Arg Val) ts) (m : Mem 64),
    toRealArgs? a = some ra → tgt.canEmit a = true → J (vals ra) m →
    wp Γ Q X (tgt.emit (rs := rs) a) m

private def CTJumpWp (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (l : CTLabel Val Cont rs ts) (J : Cont ts) : Prop :=
  CTTargetWp Γ Q X l.target J ∧
    ∀ (a : Tup (Arg (CTOptV Val)) ts) (ra : Tup (Arg Val) ts) e_out m,
      l.inline? a = some e_out → toRealArgs? a = some ra → J (vals ra) m → wp Γ Q X e_out m

private def CTWpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (D : Ctx (CTLabel Val Cont rs) Cont) : Prop :=
  ∀ p ∈ D, CTJumpWp Γ Q X p.2.1 p.2.2

private theorem CTWpD.append {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {H D : Ctx (CTLabel Val Cont rs) Cont}
    (hH : CTWpD Γ Q X H) (hD : CTWpD Γ Q X D) : CTWpD Γ Q X (H ++ D) :=
  CtxPred.append (P := fun _ => CTJumpWp Γ Q X) hH hD

private theorem ctSrcTargetPred_to_wp {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {tgt : CTTarget Val Cont ts} {J : Cont ts}
    (h : ∀ xs m, J xs m → ctSrcTargetPred tgt xs m) :
    CTTargetWp Γ Q X tgt J := by
  intro a ra m hreal hcan hJ
  have hp := h (vals ra) m hJ
  cases tgt with
  | keep j => dsimp only [CTTarget.emit]; rw [hreal]; exact hp
  | dead => cases hcan
  | split mem lT? lF? lD? =>
    rcases hp with ⟨hpD, hpT, hpF⟩
    have hget := toRealArgs?_getTupMem mem hreal
    have hdrop := toRealArgs?_dropTupMem mem hreal
    dsimp only [CTTarget.canEmit] at hcan; dsimp only [CTTarget.emit]
    cases e₁ : getTupMem mem a <;> rw [e₁] at hcan hget
    · rename_i ov
      cases ov with
      | none => cases hget
      | some v =>
        have hv : getTupMem mem ra = .var v := Option.some.inj hget.symm
        have hvv : v = getTupMem mem (vals ra) := by
          have := getTupMem_vals mem ra; rw [hv] at this; exact this
        cases lD? with
        | some jD => dsimp only; rw [hreal]; exact hpD
        | none =>
          dsimp only [Option.isSome] at hcan
          rw [Bool.false_or, Bool.and_eq_true] at hcan
          cases eT : lT? with
          | none => rw [eT] at hcan; cases hcan.1
          | some jT =>
            cases eF : lF? with
            | none => rw [eF] at hcan; cases hcan.2
            | some jF =>
              dsimp only; rw [hdrop]; dsimp only [wp]
              refine ⟨fun ht => ?_, fun hf => ?_⟩
              · rw [dropTupMem_vals]
                have hpt := hpT (hvv ▸ ht); rw [eT] at hpt; exact hpt
              · rw [dropTupMem_vals]
                have hpf := hpF (hvv ▸ hf); rw [eF] at hpf; exact hpf
    · rename_i b
      have hb : getTupMem mem ra = .imm b := Option.some.inj hget.symm
      have hbv : b = getTupMem mem (vals ra) := by
        have := getTupMem_vals mem ra; rw [hb] at this; exact this
      cases b
      · rw [hdrop]
        cases eF : lF? with
        | none => rw [eF] at hcan; cases hcan
        | some jF =>
          dsimp only [wp]; rw [dropTupMem_vals]
          have hpf := hpF hbv.symm; rw [eF] at hpf; exact hpf
      · rw [hdrop]
        cases eT : lT? with
        | none => rw [eT] at hcan; cases hcan
        | some jT =>
          dsimp only [wp]; rw [dropTupMem_vals]
          have hpt := hpT hbv.symm; rw [eT] at hpt; exact hpt

/-- Source continuation tuple used for `Closed` in the `.group` case of `rewriteCTAux_wp`. -/
private def ctSrcCont (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (l : CTLabel Val Cont rs ts) : Cont ts :=
  fun xs m =>
    ctSrcTargetPred l.target xs m ∧
    ∀ (a : Tup (Arg (CTOptV Val)) ts) (ra : Tup (Arg Val) ts) e_out,
      l.inline? a = some e_out → toRealArgs? a = some ra → vals ra = xs → wp Γ Q X e_out m

private def ctSrcConts (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → Tup (CTLabel Val Cont rs) sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (l, ls) => (ctSrcCont Γ Q X l, ctSrcConts Γ Q X ls)

private theorem ctSrcConts_get (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (ls : Tup (CTLabel Val Cont rs) sig) →
    {ts : List Ty} → (i : Member ts sig) →
    (ctSrcConts Γ Q X ls).get i = ctSrcCont Γ Q X (ls.get i)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, ls), _, .there i => ctSrcConts_get Γ Q X ls i

private theorem ctSrcConts_wpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    {sig : List (List Ty)} (ls : Tup (CTLabel Val Cont rs) sig) :
    CTWpD Γ Q X (Tup.zip ls (ctSrcConts Γ Q X ls)) := by
  induction sig with
  | nil => cases ls; intro _ hp; nomatch hp
  | cons _ _ ih =>
    rcases ls with ⟨l, ls⟩
    exact CtxPred.cons (P := fun _ => CTJumpWp Γ Q X)
      ⟨ctSrcTargetPred_to_wp (fun _ _ h => h.1), fun a ra e_out _ he hreal hJ =>
        hJ.2 a ra e_out he hreal rfl⟩
      (ih ls)

/-- Target equality between two label tuples (ignoring `.inline?`). -/
private def TargetsEq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Tup (CTLabel V L rs) sig → Tup (CTLabel V L rs) sig → Prop
  | [], (), () => True
  | _ :: _, (l₁, ls₁), (l₂, ls₂) => l₁.target = l₂.target ∧ TargetsEq ls₁ ls₂

private theorem attachInlines_targetsEq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs : Blocks (Arg (CTOptV V)) (CTLabel V L rs) rs sig)
    (ls : Tup (CTLabel V L rs) sig) :
    TargetsEq ls (attachInlines acts pbs bs ls) := by
  induction sig generalizing acts pbs with
  | nil => cases bs; cases ls; trivial
  | cons _ _ ih =>
    cases bs; rcases ls with ⟨l, ls⟩
    cases acts with
    | nil => cases pbs <;> exact ⟨rfl, ih [] .nil _ ls⟩
    | cons a acts =>
      cases pbs with
      | nil => exact ⟨rfl, ih [] .nil _ ls⟩
      | cons pb pbs =>
        refine ⟨?_, ih acts pbs _ ls⟩
        cases a with
        | keep _ allow => cases allow <;> rfl
        | splitBool _ _ _ _ inlT inlF =>
          dsimp only [tryMakeInlineLabel]; cases (inlT || inlF) <;> rfl

private theorem ctSrcConts_noInl_wpD (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    {sig : List (List Ty)} (lsNo lsBody : Tup (CTLabel Val Cont rs) sig)
    (hno : ∀ {ts} (i : Member ts sig) a, (lsNo.get i).inline? a = none)
    (hteq : TargetsEq lsNo lsBody) :
    CTWpD Γ Q X (Tup.zip lsNo (ctSrcConts Γ Q X lsBody)) := by
  induction sig with
  | nil => cases lsNo; cases lsBody; intro _ hp; nomatch hp
  | cons _ _ ih =>
    rcases lsNo with ⟨l₁, ls₁⟩; rcases lsBody with ⟨l₂, ls₂⟩
    rcases hteq with ⟨ht, hts⟩
    exact CtxPred.cons (P := fun _ => CTJumpWp Γ Q X)
      ⟨ctSrcTargetPred_to_wp (fun _ _ h => ht ▸ h.1),
       fun a _ _ _ he => by rw [show l₁.inline? a = none from hno .here a] at he; cases he⟩
      (ih ls₁ ls₂ (fun i => hno (.there i)) hts)

private theorem buildTargets_noInl_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List BlockAct) {sig : List (List Ty)} (Js : Tup L (threadSig acts sig))
    {ts : List Ty} (i : Member ts sig) (a : Tup (Arg (CTOptV V)) ts) :
    ((buildTargets (V := V) (rs := rs) acts sig Js).get i).inline? a = none := by
  induction i generalizing acts with
  | here => cases acts <;> rfl
  | there _ ih =>
    cases acts with
    | nil => exact ih [] Js.2
    | cons _ acts => exact ih acts _

private theorem peelThreadHead_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (fuel : Nat) : ∀ (res : Bool) (p : CTPlan)
    {G : Ctx (Arg (CTOptV Val)) Val} {D : Ctx (CTLabel Val Cont rs) Cont}
    {e₂ : Expr (Arg (CTOptV Val)) (CTLabel Val Cont rs) rs} {e₃ : Expr Val Cont rs},
    Wf G D e₂ e₃ → OptValCtx G → ∀ {m}, wp Γ Q X e₃ m →
    let r := peelThreadHead fuel res p e₂
    ∃ G' e₃', Wf G' D r.2.2 e₃' ∧ OptValCtx G' ∧ wp Γ Q X e₃' m := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ hwf hG _ hw; exact ⟨_, _, hwf, hG, hw⟩
  | succ fuel ih =>
    intro res p _ _ _ _ hwf hG _ hw
    cases p with
    | node1 pk =>
      have hwf0 := hwf; cases hwf
      case let_ hop hk =>
        clear hwf0; rcases hop with ⟨code, hargs⟩
        obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
        dsimp only [peelThreadHead]
        cases he : evalThreadLet? code (flattenArgs _) with
        | none => exact ⟨_, _, .let_ (.mk code hargs) hk, hG, hw⟩
        | some out =>
          obtain ⟨rout, hrout, hkw⟩ := evalThreadLet?_opt_wp code hra hvals he hw
          exact ih res pk (hk out (vals rout)) (OptValCtx.of_toRealArgs? hG hrout) hkw
      all_goals exact ⟨_, _, hwf0, hG, hw⟩
    | node2 pt pe =>
      have hwf0 := hwf; cases hwf
      case jnz hc ht he =>
        clear hwf0
        obtain ⟨ra, hra, hval⟩ := hG.flattenArg hc
        dsimp only [peelThreadHead]
        cases ef : flattenArg _ with
        | imm b =>
          rw [ef] at hra; cases hra
          cases b with
          | false => exact ih true pe he hG (hw.2 hval.symm)
          | true => exact ih true pt ht hG (hw.1 hval.symm)
        | var _ => exact ⟨_, _, .jnz hc ht he, hG, hw⟩
      all_goals exact ⟨_, _, hwf0, hG, hw⟩
    | _ => exact ⟨_, _, hwf, hG, hw⟩

private theorem rewriteCTInline_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (Arg (CTOptV Val)) Val} {D : Ctx (CTLabel Val Cont rs) Cont}
    {e₂ : Expr (Arg (CTOptV Val)) (CTLabel Val Cont rs) rs} {e₃ : Expr Val Cont rs}
    (hwf : Wf G D e₂ e₃) :
    ∀ {V_s : Ty → Type} {L_s : List Ty → Type}
      {G_s : Ctx (Arg (CTOptV V_s)) (Arg (CTOptV Val))}
      {D_s : Ctx (CTLabel V_s L_s rs) (CTLabel Val Cont rs)}
      {e_chk : Expr (Arg (CTOptV V_s)) (CTLabel V_s L_s rs) rs}
      (_hwf_s : Wf G_s D_s e_chk e₂)
      {budget : Nat} {p : CTPlan} {n : Nat},
      validateInline budget p e_chk = some n →
      (∀ q ∈ G_s, ArgShapeEq q.2.1 q.2.2) → CTDSim D_s →
      OptValCtx G → CTWpD Γ Q X D →
      ∀ m, wp Γ Q X e₃ m → wp Γ Q X (rewriteCTInline p e₂) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro V_s L_s G_s D_s e_chk hwf_s budget p n hval hGs hDs hG hD m hw3
    rcases hwf_s.rhs_let with ⟨op_chk, k_chk, rfl, hop_s, hk_s⟩
    cases hop with
    | mk code hargs =>
      cases hop_s with
      | mk _ hargs_s =>
        cases budget with
        | zero => cases p <;> cases hval
        | succ b =>
          cases p with
          | node1 pk =>
            have hel := evalThreadLet?_shape code (trel_flattenArgs_shape hGs hargs_s)
            dsimp only [validateInline] at hval; dsimp only [rewriteCTInline]
            rcases hel with ⟨he₁, he₂⟩ | ⟨o₁, o₂, he₁, he₂, ho⟩
            · rw [he₁] at hval; rw [he₂]
              obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
              rw [hra]
              cases hsub : validateInline b pk (k_chk (noneArgTup _)) with
              | none => rw [hsub] at hval; cases hval
              | some _ =>
                dsimp only [wp, Op.wp] at hw3 ⊢; rw [← hvals] at hw3
                exact OpCode.wp_mono code _ (fun r hr =>
                  ih (toOptArgTup r) r (hk_s (noneArgTup _) (toOptArgTup r)) hsub
                    (CtxPred.append (P := fun _ => ArgShapeEq) (none_toOptArgTup_shape_zip r) hGs)
                    hDs (OptValCtx.of_toOptArgTup hG r) hD m hr) hw3
            · rw [he₁] at hval; rw [he₂]
              obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
              obtain ⟨rout, hrout, hkw⟩ := evalThreadLet?_opt_wp code hra hvals he₂ hw3
              exact ih o₂ (vals rout) (hk_s o₁ o₂) hval
                (CtxPred.append (P := fun _ => ArgShapeEq) (ArgShapeEq.mem_zip ho) hGs)
                hDs (OptValCtx.of_toRealArgs? hG hrout) hD m hkw
          | _ => cases hval
  | roAddr _ _ _ | fnAddr _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | load t ha _ ih =>
    intro V_s L_s G_s D_s e_chk hwf_s budget p n hval hGs hDs hG hD m ⟨v, hv, hw3⟩
    rcases hwf_s.rhs_load with ⟨_, k_chk, rfl, _, hk_s⟩
    cases budget with
    | zero => cases p <;> cases hval
    | succ b =>
      cases p with
      | node1 pk =>
        obtain ⟨ra, hra, hval'⟩ := hG.flattenArg ha
        dsimp only [validateInline] at hval
        cases hsub : validateInline b pk (k_chk (.var none)) with
        | none => rw [hsub] at hval; cases hval
        | some _ =>
          dsimp only [rewriteCTInline, wp]; rw [hra]; dsimp only [wp]; rw [hval']
          exact ⟨v, hv, ih (.var (some v)) v (hk_s (.var none) (.var (some v))) hsub
            (CtxPred.cons (P := fun _ => ArgShapeEq) rfl hGs) hDs (hG.cons_var v) hD m hw3⟩
      | _ => cases hval
  | store hv ha _ ih =>
    intro V_s L_s G_s D_s e_chk hwf_s budget p n hval hGs hDs hG hD m ⟨hok, hw3⟩
    rcases hwf_s.rhs_store with ⟨_, _, k_chk, rfl, _, _, hk_s⟩
    cases budget with
    | zero => cases p <;> cases hval
    | succ b =>
      cases p with
      | node1 pk =>
        obtain ⟨rv, hrv, hvalv⟩ := hG.flattenArg hv
        obtain ⟨ra, hra, hvala⟩ := hG.flattenArg ha
        dsimp only [validateInline] at hval
        cases hsub : validateInline b pk k_chk with
        | none => rw [hsub] at hval; cases hval
        | some _ =>
          dsimp only [rewriteCTInline, wp]; rw [hrv, hra]; dsimp only [wp]; rw [hvalv, hvala]
          exact ⟨hok, ih hk_s hsub hGs hDs hG hD _ hw3⟩
      | _ => cases hval
  | call f hargs _ ih =>
    intro V_s L_s G_s D_s e_chk hwf_s budget p n hval hGs hDs hG hD m ⟨P, E, hΓ, hP, hE⟩
    rcases hwf_s.rhs_call with ⟨_, k_chk, rfl, _, hk_s⟩
    cases budget with
    | zero => cases p <;> cases hval
    | succ b =>
      cases p with
      | node1 pk =>
        obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
        dsimp only [validateInline] at hval
        cases hsub : validateInline b pk (k_chk (noneArgTup _)) with
        | none => rw [hsub] at hval; cases hval
        | some _ =>
          dsimp only [rewriteCTInline, wp]; rw [hra]; dsimp only [wp]; rw [hvals]
          exact ⟨P, E, hΓ, fun r m' hr =>
            ih (toOptArgTup r) r (hk_s (noneArgTup _) (toOptArgTup r)) hsub
              (CtxPred.append (P := fun _ => ArgShapeEq) (none_toOptArgTup_shape_zip r) hGs)
              hDs (OptValCtx.of_toOptArgTup hG r) hD m' (hP r m' hr), hE⟩
      | _ => cases hval
  | callTable tbl hidx hargs _ ih =>
    intro V_s L_s G_s D_s e_chk hwf_s budget p n hval hGs hDs hG hD m ⟨f, hf, P, E, hΓ, hP, hE⟩
    rcases hwf_s.rhs_callTable with ⟨_, _, k_chk, rfl, _, _, hk_s⟩
    cases budget with
    | zero => cases p <;> cases hval
    | succ b =>
      cases p with
      | node1 pk =>
        obtain ⟨ri, hri, hvali⟩ := hG.flattenArg hidx
        obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
        dsimp only [validateInline] at hval
        cases hsub : validateInline b pk (k_chk (noneArgTup _)) with
        | none => rw [hsub] at hval; cases hval
        | some _ =>
          dsimp only [rewriteCTInline, wp]; rw [hri, hra]; dsimp only [wp]; rw [hvali, hvals]
          exact ⟨f, hf, P, E, hΓ, fun r m' hr =>
            ih (toOptArgTup r) r (hk_s (noneArgTup _) (toOptArgTup r)) hsub
              (CtxPred.append (P := fun _ => ArgShapeEq) (none_toOptArgTup_shape_zip r) hGs)
              hDs (OptValCtx.of_toOptArgTup hG r) hD m' (hP r m' hr), hE⟩
      | _ => cases hval
  | callInd _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | stackalloc _ _ _ _ _ _ =>
    intro _ _ _ _ _ hwf_s budget p _ hval
    rcases hwf_s.rhs_stackalloc with ⟨_, _, rfl, _, _⟩
    cases budget <;> cases p <;> cases hval
  | jnz hc _ _ iht ihe =>
    intro V_s L_s G_s D_s e_chk hwf_s budget p n hval hGs hDs hG hD m hw3
    rcases hwf_s.rhs_jnz with ⟨c_chk, t_chk, e_chk', rfl, hc_s, ht_s, he_s⟩
    cases budget with
    | zero => cases p <;> cases hval
    | succ b =>
      cases p with
      | node2 pt pe =>
        have hsh := ArgShapeEq.flattenArg hGs hc_s
        obtain ⟨rc, hrc, hvalc⟩ := hG.flattenArg hc
        dsimp only [validateInline] at hval; dsimp only [rewriteCTInline]
        cases e₁ : flattenArg c_chk <;> cases e₂ : flattenArg _ <;>
          rw [e₁, e₂] at hsh <;> rw [e₁] at hval <;> rw [e₂] at hrc
        · rename_i ov
          cases ov with
          | none => cases hrc
          | some v =>
            have hvc := (congrArg Arg.val (Option.some.inj hrc)).trans hvalc
            dsimp only [Bind.bind, Option.bind] at hval
            cases ht : validateInline b pt t_chk with
            | none => rw [ht] at hval; cases hval
            | some st =>
              rw [ht] at hval; dsimp only at hval
              cases he : validateInline (b - st) pe e_chk' with
              | none => rw [he] at hval; cases hval
              | some _ =>
                exact ⟨fun hvt => iht ht_s ht hGs hDs hG hD m (hw3.1 (hvc ▸ hvt)),
                       fun hvf => ihe he_s he hGs hDs hG hD m (hw3.2 (hvc ▸ hvf))⟩
        · cases hsh
        · cases hsh
        · rename_i b₁ b₂; cases hsh; cases hrc
          first
          | (cases b₁
             · exact ihe he_s hval hGs hDs hG hD m (hw3.2 hvalc.symm)
             · exact iht ht_s hval hGs hDs hG hD m (hw3.1 hvalc.symm))
          | (cases b₂
             · exact ihe he_s hval hGs hDs hG hD m (hw3.2 hvalc.symm)
             · exact iht ht_s hval hGs hDs hG hD m (hw3.1 hvalc.symm))
      | _ => cases hval
  | jump hj hargs =>
    intro V_s L_s G_s D_s e_chk hwf_s budget p n hval hGs hDs hG hD m hw3
    rcases hwf_s.rhs_jump with ⟨j_chk, args_chk, rfl, hj_s, hargs_s⟩
    cases budget with
    | zero => cases p <;> cases hval
    | succ _ =>
      cases p with
      | jump _ =>
        obtain ⟨hts, hsinl⟩ := hDs _ hj_s
        have hfa := trel_flattenArgs_shape hGs hargs_s
        obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
        dsimp only [validateInline] at hval
        rw [hts.canEmit_eq hfa, hsinl _ _ hfa] at hval
        dsimp only [rewriteCTInline]
        cases hcan : (CTLabel.target _).canEmit (flattenArgs _) with
        | true =>
          rw [ite_eq_left rfl]
          exact (hD _ hj).1 _ ra m hra hcan (by dsimp only [wp] at hw3; rwa [hvals])
        | false =>
          rw [ite_eq_right Bool.false_ne_true]; rw [hcan, Bool.false_or] at hval
          cases hsome : (CTLabel.inline? _ (flattenArgs _)).isSome with
          | true =>
            rcases Option.isSome_iff_exists.1 hsome with ⟨e_out, heout⟩
            rw [heout]
            exact (hD _ hj).2 _ ra e_out m heout hra (by dsimp only [wp] at hw3; rwa [hvals])
          | false => rw [hsome, ite_eq_right Bool.false_ne_true] at hval; cases hval
      | _ => cases hval
  | ret hvs =>
    intro _ _ _ _ _ hwf_s budget p _ hval _ _ hG _ m hw3
    rcases hwf_s.rhs_ret with ⟨_, rfl, _⟩
    cases budget with
    | zero => cases p <;> cases hval
    | succ _ =>
      cases p with
      | leaf =>
        obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hvs
        dsimp only [rewriteCTInline, wp]; rw [hra]; dsimp only [wp]; rwa [hvals]
      | _ => cases hval
  | exit f hargs =>
    intro _ _ _ _ _ hwf_s budget p _ hval _ _ hG _ m hw3
    rcases hwf_s.rhs_exit with ⟨_, rfl, _⟩
    cases budget with
    | zero => cases p <;> cases hval
    | succ _ =>
      cases p with
      | leaf =>
        obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
        dsimp only [rewriteCTInline, wp]; rw [hra]; dsimp only [wp]; rwa [hvals]
      | _ => cases hval
  | hlt =>
    intro _ _ _ _ _ hwf_s budget p _ hval _ _ _ _ _ hw3
    rcases hwf_s.rhs_hlt with rfl
    cases budget with
    | zero => cases p <;> cases hval
    | succ _ => cases p with | leaf => exact hw3 | _ => cases hval
  | group _ _ _ _ =>
    intro _ _ _ _ _ hwf_s budget p _ hval
    rcases hwf_s.rhs_group with ⟨_, _, rfl, _, _⟩
    cases budget <;> cases p <;> cases hval

private theorem attachInlines_get_inline_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs : Blocks (Arg (CTOptV V)) (CTLabel V L rs) rs sig)
    (ls : Tup (CTLabel V L rs) sig) {ts : List Ty} (i : Member ts sig)
    (arg : Tup (Arg (CTOptV V)) ts) (e_out : Expr V L rs)
    (hno : (ls.get i).inline? arg = none)
    (he : ((attachInlines acts pbs bs ls).get i).inline? arg = some e_out) :
    ∃ pb budget,
      let r := peelThreadHead 4 false pb ((bs.get i) arg)
      (validateInline budget r.2.1 r.2.2).isSome = true ∧
      e_out = rewriteCTInline r.2.1 r.2.2 := by
  induction i generalizing acts pbs with
  | here =>
    cases bs with | cons b bs =>
    rcases ls with ⟨l, ls⟩
    change l.inline? arg = none at hno
    cases acts with
    | nil => cases pbs <;> (change l.inline? arg = some e_out at he; rw [hno] at he; cases he)
    | cons a acts =>
      cases pbs with
      | nil => change l.inline? arg = some e_out at he; rw [hno] at he; cases he
      | cons pb pbs =>
        change (tryMakeInlineLabel a pb b l).inline? arg = some e_out at he
        cases a with
        | keep _ allow =>
          cases allow with
          | false => dsimp only [tryMakeInlineLabel] at he; rw [hno] at he; cases he
          | true =>
            dsimp only [tryMakeInlineLabel] at he
            by_cases hvs : (validateInline (if (peelThreadHead 4 false pb (b arg)).1 then 8 else 3)
                (peelThreadHead 4 false pb (b arg)).2.1
                (peelThreadHead 4 false pb (b arg)).2.2).isSome = true
            · rw [ite_eq_left hvs] at he; cases he; exact ⟨pb, _, hvs, rfl⟩
            · rw [ite_eq_right hvs] at he; cases he
        | splitBool _ _ _ _ inlT inlF =>
          dsimp only [tryMakeInlineLabel] at he
          by_cases hinl : (inlT || inlF) = true
          · rw [ite_eq_left hinl] at he; dsimp only at he
            by_cases hc : ((peelThreadHead 4 false pb (b arg)).1 &&
                (validateInline 8 (peelThreadHead 4 false pb (b arg)).2.1
                  (peelThreadHead 4 false pb (b arg)).2.2).isSome) = true
            · rw [ite_eq_left hc] at he; rw [Bool.and_eq_true] at hc; cases he
              exact ⟨pb, 8, hc.2, rfl⟩
            · rw [ite_eq_right hc] at he; cases he
          · rw [ite_eq_right hinl] at he; rw [hno] at he; cases he
  | there i ih =>
    cases bs; rcases ls with ⟨_, ls⟩
    cases acts with
    | nil => cases pbs <;> exact ih [] .nil _ ls hno he
    | cons _ acts =>
      cases pbs with
      | nil => exact ih [] .nil _ ls hno he
      | cons _ pbs => exact ih acts pbs _ ls hno he

private theorem closed_blocksAppend_splitLabelTup (Γ : Env) {rs : List Ty} (Q : Post rs)
    (X : XPost) (s₁ s₂ : List (List Ty)) :
    ∀ (bs₁ : Blocks Val Cont rs s₁) (bs₂ : Blocks Val Cont rs s₂)
      (Js : Tup Cont (s₁ ++ s₂)),
    Closed Γ Q X (blocksAppend bs₁ bs₂) Js →
    Closed Γ Q X bs₁ (splitLabelTup s₁ s₂ Js).1 ∧ Closed Γ Q X bs₂ (splitLabelTup s₁ s₂ Js).2 := by
  induction s₁ with
  | nil => intro .nil _ _ hcl; exact ⟨trivial, hcl⟩
  | cons _ s₁ ih =>
    intro (.cons _ bs₁) bs₂ (j, Js) ⟨hb, htl⟩
    have hrest := ih bs₁ bs₂ Js htl
    exact ⟨⟨hb, hrest.1⟩, hrest.2⟩

private theorem condConsBlock_closed (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (b : Bool) (blk : Unit → Tup Val ts → Expr Val Cont rs) {rest : List (List Ty)}
    (tl : Blocks Val Cont rs rest) (js : Tup Cont ((if b then [ts] else []) ++ rest))
    (hcl : Closed Γ Q X (condConsBlock b blk tl) js) :
    (∀ j' (_h : (splitOptLabel b js).1 = some j') xs m, wp Γ Q X (blk () xs) m → j' xs m) ∧
      Closed Γ Q X tl (splitOptLabel b js).2 := by
  cases b
  · exact And.intro (fun _ h => by cases h) hcl
  · exact ⟨fun _ h xs m hw => by cases h; exact hcl.1 xs m hw, hcl.2⟩

private def eraseOptArg {V : Ty → Type} {t : Ty} : Arg (CTOptV V) t → Arg (CTOptV UnitV) t
  | .imm c => .imm c
  | .var (some _) => .var (some ())
  | .var none => .var none

private def eraseOptArgs {V : Ty → Type} {ts : List Ty} :
    Tup (Arg (CTOptV V)) ts → Tup (Arg (CTOptV UnitV)) ts :=
  tupMapArg fun _ => eraseOptArg

private theorem eraseOptArgs_shape {V : Ty → Type} {ts : List Ty}
    (a : Tup (Arg (CTOptV V)) ts) : TRel (fun _ => ArgShapeEq) (eraseOptArgs a) a := by
  induction ts with
  | nil => cases a; exact .nil
  | cons _ _ ih =>
    rcases a with ⟨x, xs⟩
    exact .cons (by cases x with | imm _ => rfl | var o => cases o <;> rfl) (ih xs)

private theorem splitOptLabel_true_of_some {L : List Ty → Type} {ts : List Ty} {b : Bool}
    {rest : List (List Ty)} {js : Tup L ((if b then [ts] else []) ++ rest)} {j : L ts}
    (h : (splitOptLabel b js).1 = some j) : b = true := by
  cases b with | false => cases h | true => rfl

private theorem splitBool_head_target (Γ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (keepT keepF keepDisp : Bool) (sp : Option (Member .bool ts))
    (headJs : Tup Cont (splitMemberSig ts keepT keepF keepDisp sp))
    (rwId : Tup Val ts → Expr Val Cont rs)
    (rwSplit : (mem : Member .bool ts) → Bool → Tup Val (eraseMem mem) → Expr Val Cont rs)
    (hact : ∀ mem, sp = some mem → (!keepDisp || (keepT && keepF)) = true)
    (hcl : Closed Γ Q X (mkSplitCurBlocks keepT keepF keepDisp
      (CTLabel.noInline (mkSplitTarget ts keepT keepF keepDisp sp headJs)) rwId rwSplit sp) headJs)
    (xs : Tup Val ts) (m : Mem 64)
    (hId : sp = none → wp Γ Q X (rwId xs) m)
    (hSp : ∀ (mem : Member .bool ts), sp = some mem →
      (keepT = true → getTupMem mem xs = true → wp Γ Q X (rwSplit mem true (dropTupMem mem xs)) m) ∧
      (keepF = true → getTupMem mem xs = false →
        wp Γ Q X (rwSplit mem false (dropTupMem mem xs)) m)) :
    ctSrcTargetPred (mkSplitTarget (V := Val) ts keepT keepF keepDisp sp headJs) xs m := by
  cases sp with
  | none => exact hcl.1 xs m (hId rfl)
  | some mem =>
    revert headJs hact hcl hSp
    cases keepDisp with
    | false =>
      intro headJs _ hcl hSp
      dsimp only [mkSplitTarget, mkSplitCurBlocks, mkSplitBlocks, ctSrcTargetPred] at hcl ⊢
      have hD_cl := condConsBlock_closed Γ Q X false _ _ _ hcl
      have hT_cl := condConsBlock_closed Γ Q X keepT _ _ _ hD_cl.2
      have hF_cl := condConsBlock_closed Γ Q X keepF _ _ _ hT_cl.2
      change (match (splitOptLabel false headJs).1 with | some jD => jD xs m | none => True) ∧
        (getTupMem mem xs = true →
          match (splitOptLabel keepT headJs).1 with
          | some jT => jT (dropTupMem mem xs) m | none => True) ∧
        (getTupMem mem xs = false →
          match (splitOptLabel keepF (splitOptLabel keepT headJs).2).1 with
          | some jF => jF (dropTupMem mem xs) m | none => True)
      refine ⟨trivial, fun hget => ?_, fun hget => ?_⟩
      · cases hkj : (splitOptLabel keepT headJs).1 with
        | none => trivial
        | some jT =>
          exact hT_cl.1 jT hkj (dropTupMem mem xs) m
            ((hSp mem rfl).1 (splitOptLabel_true_of_some hkj) hget)
      · cases hkj : (splitOptLabel keepF (splitOptLabel keepT headJs).2).1 with
        | none => trivial
        | some jF =>
          exact hF_cl.1 jF hkj (dropTupMem mem xs) m
            ((hSp mem rfl).2 (splitOptLabel_true_of_some hkj) hget)
    | true =>
      intro headJs hact hcl hSp
      have hact' := hact mem rfl
      rw [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hact'
      rcases hact' with ⟨rfl, rfl⟩
      dsimp only [mkSplitTarget, mkSplitCurBlocks, mkSplitBlocks, condConsBlock,
        ctSrcTargetPred, splitOptLabel] at hcl ⊢
      rcases headJs with ⟨jD, jT, jF, _⟩
      rcases hcl with ⟨hD, hT, hF, _⟩
      have hT_ok : getTupMem mem xs = true → jT (dropTupMem mem xs) m :=
        fun hget => hT _ _ ((hSp mem rfl).1 rfl hget)
      have hF_ok : getTupMem mem xs = false → jF (dropTupMem mem xs) m :=
        fun hget => hF _ _ ((hSp mem rfl).2 rfl hget)
      refine ⟨hD _ _ ⟨fun ht => ?_, fun hf => ?_⟩, hT_ok, hF_ok⟩
      · dsimp only [wp]; rw [dropTupMem_toArgTup, toArgTup_vals]; exact hT_ok ht
      · dsimp only [wp]; rw [dropTupMem_toArgTup, toArgTup_vals]; exact hF_ok hf

private theorem validateAct_splitBool_goal {ts : List Ty} {p : Nat}
    {keepT keepF keepDisp inlT inlF : Bool}
    (h : validateAct ts (.splitBool p keepT keepF keepDisp inlT inlF) = true) :
    ∀ m, splitMember? p ts = some m → (!keepDisp || (keepT && keepF)) = true := by
  intro m hm; dsimp only [validateAct] at h; rwa [hm] at h

private theorem ctSrcConts_closed_targets (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)} :
    ∀ (bk : Blocks (Arg (CTOptV UnitV)) (ValidL rs) rs sig)
      (b₂ : Blocks (Arg (CTOptV Val)) (CTLabel Val Cont rs) rs sig)
      (b₃ : Blocks Val Cont rs sig)
      (Js_out : Tup Cont (threadSig acts sig))
      (lsNo lsBody : Tup (CTLabel Val Cont rs) sig),
    TargetsEq lsNo lsBody →
    lsNo = buildTargets acts sig Js_out →
    validateCTBlocks acts pbs bk = true →
    Closed Γ Q X (rewriteCTBlocks acts pbs b₂ lsNo) Js_out →
    (∀ {ts} (i : Member ts sig) pb (ak : Tup (Arg (CTOptV UnitV)) ts)
        (a₂ : Tup (Arg (CTOptV Val)) ts) (xs : Tup Val ts),
      TRel (fun _ => ArgShapeEq) ak a₂ →
      (∀ q ∈ Tup.zip a₂ xs, ∃ ra : Arg Val q.1, toRealArg? q.2.1 = some ra ∧ ra.val = q.2.2) →
      validateCTPlan pb (bk.get i ak) = true →
      ∀ m, wp Γ Q X (b₃.get i xs) m → wp Γ Q X (rewriteCTAux pb (b₂.get i a₂)) m) →
    ∀ {ts} (i : Member ts sig) xs m,
      wp Γ Q X (b₃.get i xs) m → ctSrcTargetPred (lsBody.get i).target xs m := by
  induction sig generalizing acts pbs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ i; nomatch i
  | cons ts _ ih =>
    intro (.cons bkh bkt) (.cons b₂h b₂t) (.cons _ b₃t) Js_out (lno, lsNo) (lb, lsBody)
      ⟨hteq, hteqs⟩ hbt hval hcl hblk _ i xs m hw3
    cases acts with
    | nil => cases pbs <;> cases hval
    | cons a acts =>
      cases pbs with
      | nil => cases hval
      | cons pb pbs =>
        change (validateAct ts a && _ && validateCTBlocks acts pbs bkt) = true at hval
        rw [Bool.and_eq_true, Bool.and_eq_true] at hval
        rcases hval with ⟨⟨hact, hbody⟩, hvaltl⟩
        rcases Prod.mk.inj hbt with ⟨rfl, hls⟩
        have hsp := closed_blocksAppend_splitLabelTup Γ Q X _ _ _ _ _ hcl
        cases i with
        | here =>
          change ctSrcTargetPred lb.target xs m
          rw [← hteq]
          cases a with
          | keep kb _ =>
            cases kb with
            | false => trivial
            | true =>
              exact hsp.1.1 xs m (hblk .here pb _ _ xs
                (TRel.mono (fun _ _ _ h => h.shape) (toOptArgTup_trel (Tup.units ts) xs))
                (fun q hq => OptValCtx.of_toOptArgTup (G := []) (fun _ h => by cases h) xs q
                  (List.mem_append_left [] hq))
                hbody m hw3)
          | splitBool p keepT keepF keepDisp _ _ =>
            refine splitBool_head_target Γ Q X keepT keepF keepDisp (splitMember? p ts)
              (splitLabelTup _ _ Js_out).1
              (fun xs' => rewriteCTAux pb (b₂h (toOptArgTup xs')))
              (fun mem bVal xs' =>
                rewriteCTAux pb (b₂h (insertTupMem mem (.imm bVal) (toOptArgTup xs'))))
              (validateAct_splitBool_goal hact) hsp.1 xs m ?_ ?_
            · intro hmem
              dsimp only at hbody; rw [hmem] at hbody
              exact hblk .here pb _ _ xs
                (TRel.mono (fun _ _ _ h => h.shape) (toOptArgTup_trel (Tup.units ts) xs))
                (fun q hq => OptValCtx.of_toOptArgTup (G := []) (fun _ h => by cases h) xs q
                  (List.mem_append_left [] hq))
                hbody m hw3
            · intro mem hmem
              dsimp only at hbody; rw [hmem] at hbody; dsimp only at hbody
              rw [Bool.and_eq_true] at hbody
              have hArm : ∀ (bVal : Bool) (keepB : Bool),
                  ((!keepB || validateCTPlan pb (bkh (insertTupMem mem (.imm bVal)
                    (toOptArgTup (Tup.units (eraseMem mem)))))) = true) →
                  keepB = true → getTupMem mem xs = bVal →
                  wp Γ Q X (rewriteCTAux pb
                    (b₂h (insertTupMem mem (.imm bVal) (toOptArgTup (dropTupMem mem xs))))) m := by
                intro bVal keepB hbOk hkeep hget
                rw [hkeep, Bool.not_true, Bool.false_or] at hbOk
                have heqxs : insertTupMem mem bVal (dropTupMem mem xs) = xs := by
                  rw [← hget, insertTupMem_get_drop]
                exact hblk .here pb _ _ xs
                  (trel_insertTupMem mem rfl
                    (TRel.mono (fun _ _ _ h => h.shape) (toOptArgTup_trel _ _)))
                  (by have h0 := OptValCtx.tup_insertTupMem mem bVal (dropTupMem mem xs)
                      rwa [heqxs] at h0)
                  hbOk m hw3
              exact ⟨hArm true keepT hbody.1, hArm false keepF hbody.2⟩
        | there i =>
          exact ih acts pbs bkt b₂t b₃t (splitLabelTup _ _ Js_out).2 _ lsBody hteqs hls hvaltl
            hsp.2 (fun j => hblk (.there j)) i xs m hw3

private theorem rewriteCTAux_wp_aux {Γ : Env} {rs : List Ty}
    {G : Ctx (Arg (CTOptV Val)) Val} {D : Ctx (CTLabel Val Cont rs) Cont}
    {e₂ : Expr (Arg (CTOptV Val)) (CTLabel Val Cont rs) rs} {e₃ : Expr Val Cont rs}
    (hwf : Wf G D e₂ e₃) :
    ∀ {Q : Post rs} {X : XPost}
      {Gk : Ctx (Arg (CTOptV UnitV)) (Arg (CTOptV Val))}
      {Dk : Ctx (ValidL rs) (CTLabel Val Cont rs)}
      {ek : Expr (Arg (CTOptV UnitV)) (ValidL rs) rs} (_hwk : Wf Gk Dk ek e₂)
      (plan : CTPlan) (_hval : validateCTPlan plan ek = true),
      (∀ q ∈ Gk, ArgShapeEq q.2.1 q.2.2) → CTDSim Dk →
      OptValCtx G → CTWpD Γ Q X D →
      ∀ m, wp Γ Q X e₃ m → wp Γ Q X (rewriteCTAux plan e₂) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m hw3
    rcases hwk.rhs_let with ⟨op_k, k_k, rfl, hop_k, hk_k⟩
    cases hop with
    | mk code hargs =>
      cases hop_k with
      | mk _ hargs_k =>
        cases plan with
        | node1 pk =>
          have helk := evalThreadLet?_shape code (trel_flattenArgs_shape hGk hargs_k)
          dsimp only [validateCTPlan] at hval; dsimp only [rewriteCTAux]
          rcases helk with ⟨hek, he₂⟩ | ⟨ok, o₂, hek, he₂, hok⟩
          · rw [hek] at hval; rw [he₂]
            obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
            rw [hra]; dsimp only [wp, Op.wp] at hw3 ⊢; rw [← hvals] at hw3
            exact OpCode.wp_mono code _ (fun r hr =>
              ih (toOptArgTup r) r (hk_k (toOptArgTup (Tup.units _)) (toOptArgTup r)) pk hval
                (CtxPred.append (P := fun _ => ArgShapeEq) (toOptArgTup_shape_zip _ _) hGk)
                hDk (OptValCtx.of_toOptArgTup hG r) hD m hr) hw3
          · rw [hek] at hval; rw [he₂]
            obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
            obtain ⟨rout, hrout, hkw⟩ := evalThreadLet?_opt_wp code hra hvals he₂ hw3
            exact ih o₂ (vals rout) (hk_k ok o₂) pk hval
              (CtxPred.append (P := fun _ => ArgShapeEq) (ArgShapeEq.mem_zip hok) hGk)
              hDk (OptValCtx.of_toRealArgs? hG hrout) hD m hkw
        | _ => cases hval
  | roAddr _ _ _ | fnAddr _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | load t ha _ ih =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m ⟨v, hv, hw3⟩
    rcases hwk.rhs_load with ⟨_, k_k, rfl, _, hk_k⟩
    cases plan with
    | node1 pk =>
      obtain ⟨ra, hra, hval'⟩ := hG.flattenArg ha
      dsimp only [validateCTPlan] at hval; dsimp only [rewriteCTAux]
      rw [hra]; dsimp only [wp]; rw [hval']
      exact ⟨v, hv, ih (.var (some v)) v (hk_k (.var (some ())) (.var (some v))) pk hval
        (CtxPred.cons (P := fun _ => ArgShapeEq) rfl hGk) hDk (hG.cons_var v) hD m hw3⟩
    | _ => cases hval
  | store hv ha _ ih =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m ⟨hok, hw3⟩
    rcases hwk.rhs_store with ⟨_, _, k_k, rfl, _, _, hk_k⟩
    cases plan with
    | node1 pk =>
      obtain ⟨rv, hrv, hvalv⟩ := hG.flattenArg hv
      obtain ⟨ra, hra, hvala⟩ := hG.flattenArg ha
      dsimp only [validateCTPlan] at hval; dsimp only [rewriteCTAux]
      rw [hrv, hra]; dsimp only [wp]; rw [hvalv, hvala]
      exact ⟨hok, ih hk_k pk hval hGk hDk hG hD _ hw3⟩
    | _ => cases hval
  | call f hargs _ ih =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m ⟨P, E, hΓ, hP, hE⟩
    rcases hwk.rhs_call with ⟨_, k_k, rfl, _, hk_k⟩
    cases plan with
    | node1 pk =>
      obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
      dsimp only [validateCTPlan] at hval; dsimp only [rewriteCTAux]
      rw [hra]; dsimp only [wp]; rw [hvals]
      exact ⟨P, E, hΓ, fun r m' hr =>
        ih (toOptArgTup r) r (hk_k (toOptArgTup (Tup.units _)) (toOptArgTup r)) pk hval
          (CtxPred.append (P := fun _ => ArgShapeEq) (toOptArgTup_shape_zip _ _) hGk) hDk
          (OptValCtx.of_toOptArgTup hG r) hD m' (hP r m' hr), hE⟩
    | _ => cases hval
  | callTable tbl hidx hargs _ ih =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m ⟨f, hf, P, E, hΓ, hP, hE⟩
    rcases hwk.rhs_callTable with ⟨_, _, k_k, rfl, _, _, hk_k⟩
    cases plan with
    | node1 pk =>
      obtain ⟨ri, hri, hvali⟩ := hG.flattenArg hidx
      obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
      dsimp only [validateCTPlan] at hval; dsimp only [rewriteCTAux]
      rw [hri, hra]; dsimp only [wp]; rw [hvali, hvals]
      exact ⟨f, hf, P, E, hΓ, fun r m' hr =>
        ih (toOptArgTup r) r (hk_k (toOptArgTup (Tup.units _)) (toOptArgTup r)) pk hval
          (CtxPred.append (P := fun _ => ArgShapeEq) (toOptArgTup_shape_zip _ _) hGk) hDk
          (OptValCtx.of_toOptArgTup hG r) hD m' (hP r m' hr), hE⟩
    | _ => cases hval
  | callInd _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | @stackalloc _ _ size align ts _ _ _ k₃ _ _ ihb ihk =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m ⟨hok, hw3⟩
    rcases hwk.rhs_stackalloc with ⟨body_k, k_k, rfl, hbody_k, hk_k⟩
    cases plan with
    | node2 pb pk =>
      dsimp only [validateCTPlan] at hval; rw [Bool.and_eq_true] at hval
      refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
      have hdone₂ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₃ res) m') →
          done res m_out :=
        fun res m_out ⟨m', hm', hkr⟩ =>
          hdone res m_out ⟨m', hm',
            ihk (toOptArgTup res) res (hk_k (toOptArgTup (Tup.units _)) (toOptArgTup res)) pk
              hval.2 (CtxPred.append (P := fun _ => ArgShapeEq) (toOptArgTup_shape_zip _ _) hGk)
              hDk (OptValCtx.of_toOptArgTup hG res) hD m' hkr⟩
      have hDk_done : CTDSim ([⟨ts, (CTLabel.noInline (.keep ()) : ValidL rs ts),
          (CTLabel.noInline (.keep done) : CTLabel Val Cont rs ts)⟩] :
          Ctx (ValidL rs) (CTLabel Val Cont rs)) := fun q hq => by
        rcases List.mem_singleton.1 hq with rfl
        exact ⟨CTTargetShape.keep (L₁ := fun _ => Unit) () done, fun _ _ _ => rfl⟩
      have hD_done : CTWpD Γ
          (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
          (fun f cs xs => Std.ExtHashMap.sep (X f cs xs) (region p size))
          ([⟨ts, CTLabel.noInline (.keep done), done⟩] : Ctx (CTLabel Val Cont rs) Cont) :=
        fun q hq => by
          rcases List.mem_singleton.1 hq with rfl
          exact ⟨fun a ra m' hra _ h => by
            dsimp only [CTLabel.noInline, CTTarget.emit, wp]; rw [hra]; exact h,
            fun _ _ _ _ he => by cases he⟩
      exact ihb (.var (some p)) p (CTLabel.noInline (.keep done)) done
        (hbody_k (.var (some ())) (.var (some p)) (CTLabel.noInline (.keep ()))
          (CTLabel.noInline (.keep done)))
        pb hval.1 (CtxPred.cons (P := fun _ => ArgShapeEq) rfl hGk) hDk_done
        (hG.cons_var (t := i64) p) hD_done m_all (hw3 p bs hal hlen m_all hm done hdone₂)
    | _ => cases hval
  | jnz hc _ _ iht ihe =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m hw3
    rcases hwk.rhs_jnz with ⟨c_k, t_k, e_k, rfl, hc_k, ht_k, he_k⟩
    cases plan with
    | node2 pt pe =>
      have hsh := ArgShapeEq.flattenArg hGk hc_k
      obtain ⟨rc, hrc, hvalc⟩ := hG.flattenArg hc
      dsimp only [validateCTPlan] at hval; dsimp only [rewriteCTAux]
      cases e₁ : flattenArg c_k <;> cases e₂ : flattenArg _ <;>
        rw [e₁, e₂] at hsh <;> rw [e₁] at hval <;> rw [e₂] at hrc
      · rename_i ov
        cases ov with
        | none => cases hrc
        | some v =>
          have hvc := (congrArg Arg.val (Option.some.inj hrc)).trans hvalc
          rw [Bool.and_eq_true] at hval
          exact ⟨fun hvt => iht ht_k pt hval.1 hGk hDk hG hD m (hw3.1 (hvc ▸ hvt)),
                 fun hvf => ihe he_k pe hval.2 hGk hDk hG hD m (hw3.2 (hvc ▸ hvf))⟩
      · cases hsh
      · cases hsh
      · rename_i b₁ b₂; cases hsh; cases hrc
        cases b₁
        · exact ihe he_k pe hval hGk hDk hG hD m (hw3.2 hvalc.symm)
        · exact iht ht_k pt hval hGk hDk hG hD m (hw3.1 hvalc.symm)
    | _ => cases hval
  | jump hj hargs =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m hw3
    rcases hwk.rhs_jump with ⟨j_k, args_k, rfl, hj_k, hargs_k⟩
    cases plan with
    | jump tryInl =>
      obtain ⟨hts, hsinl⟩ := hDk _ hj_k
      have hfa := trel_flattenArgs_shape hGk hargs_k
      obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
      have hcan := hts.canEmit_eq hfa
      have his := hsinl _ _ hfa
      dsimp only [validateCTPlan] at hval; dsimp only [rewriteCTAux, CTLabel.emitJump]
      cases tryInl
      · rw [ite_eq_right Bool.false_ne_true] at hval ⊢; rw [hcan] at hval
        exact (hD _ hj).1 _ ra m hra hval (by dsimp only [wp] at hw3; rwa [hvals])
      · rw [ite_eq_left rfl] at hval ⊢
        cases he_k : j_k.inline? (flattenArgs args_k) <;>
          cases he_2 : CTLabel.inline? _ (flattenArgs _) <;>
          rw [he_k] at hval his <;> rw [he_2] at his
        · rw [hcan] at hval
          exact (hD _ hj).1 _ ra m hra hval (by dsimp only [wp] at hw3; rwa [hvals])
        · cases his
        · cases his
        · exact (hD _ hj).2 _ ra _ m he_2 hra (by dsimp only [wp] at hw3; rwa [hvals])
    | _ => cases hval
  | ret hvs =>
    intro Q X Gk Dk ek hwk plan hval _ _ hG _ m hw3
    rcases hwk.rhs_ret with ⟨_, rfl, _⟩
    cases plan with
    | leaf =>
      obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hvs
      dsimp only [rewriteCTAux]; rw [hra]; dsimp only [wp]; rwa [hvals]
    | _ => cases hval
  | exit f hargs =>
    intro Q X Gk Dk ek hwk plan hval _ _ hG _ m hw3
    rcases hwk.rhs_exit with ⟨_, rfl, _⟩
    cases plan with
    | leaf =>
      obtain ⟨ra, hra, hvals⟩ := trel_toRealArgs?_flattenArgs_wp hG hargs
      dsimp only [rewriteCTAux]; rw [hra]; dsimp only [wp]; rwa [hvals]
    | _ => cases hval
  | hlt =>
    intro _ _ _ _ _ hwk plan hval _ _ _ _ _ hw3
    rcases hwk.rhs_hlt with rfl
    cases plan with | leaf => exact hw3 | _ => cases hval
  | @group G D sig b₂ b₃ k₂ k₃ hb _ ihb ihk =>
    intro Q X Gk Dk ek hwk plan hval hGk hDk hG hD m hw3
    rcases hwk.rhs_group with ⟨bk, kk, rfl, hbk, hkk⟩
    cases plan with
    | group acts pbs pk =>
      dsimp only [validateCTPlan] at hval; rw [Bool.and_eq_true] at hval
      rcases hval with ⟨hvalb, hvalk⟩
      intro Js_out hcl_out
      let lsNok := validTargets (rs := rs) acts sig
      let lsNo₂ := buildTargets (V := Val) (rs := rs) acts sig Js_out
      have hNoSim : CTDSim (Tup.zip lsNok lsNo₂) := validTargets_buildTargets_sim acts sig Js_out
      let lsBodyk := attachInlines acts pbs (bk lsNok) lsNok
      let lsBody₂ := attachInlines acts pbs (b₂ lsNo₂) lsNo₂
      have hBodySim : CTDSim (Tup.zip lsBodyk lsBody₂) :=
        attachInlines_sim hGk (hNoSim.append hDk) acts pbs (bk lsNok) (b₂ lsNo₂)
          (hbk lsNok lsNo₂) lsNok lsNo₂ hNoSim
      let Js_src := ctSrcConts Γ Q X lsBody₂
      have hD_body : CTWpD Γ Q X (Tup.zip lsBody₂ Js_src ++ D) :=
        (ctSrcConts_wpD Γ Q X lsBody₂).append hD
      have hD_no : CTWpD Γ Q X (Tup.zip lsNo₂ Js_src ++ D) :=
        (ctSrcConts_noInl_wpD Γ Q X lsNo₂ lsBody₂ (buildTargets_noInl_get acts Js_out)
          (attachInlines_targetsEq acts pbs (b₂ lsNo₂) lsNo₂)).append hD
      have hcl_src : Closed Γ Q X (b₃ Js_src) Js_src := by
        rw [closed_iff]
        intro ts i xs m' hw_src
        rw [ctSrcConts_get]
        refine ⟨?_, fun a ra e_out heout hreal hvals => ?_⟩
        · exact ctSrcConts_closed_targets Γ Q X acts pbs (bk lsBodyk) (b₂ lsBody₂) (b₃ Js_src)
            Js_out lsNo₂ lsBody₂ (attachInlines_targetsEq acts pbs (b₂ lsNo₂) lsNo₂) rfl hvalb
            hcl_out (fun i' pb ak a₂ xs' hsh hopt hvb m'' hw'' => by
              obtain ⟨r_xs, hrx, hvsx⟩ := hG.toRealArgs?_zip hopt
              exact ihb lsBody₂ Js_src i' a₂ xs' ((hbk lsBodyk lsBody₂).get i' ak a₂) pb hvb
                (CtxPred.append (P := fun _ => ArgShapeEq) (ArgShapeEq.mem_zip hsh) hGk)
                (hBodySim.append hDk)
                (by have h := OptValCtx.of_toRealArgs? hG hrx; rwa [hvsx] at h)
                hD_body m'' hw'')
            i xs m' hw_src
        · obtain ⟨pb, budget, hvi, rfl⟩ := attachInlines_get_inline_some acts pbs (b₂ lsNo₂) lsNo₂
            i a e_out (buildTargets_noInl_get acts Js_out i a) heout
          obtain ⟨_, hp'_k, G_k', hG_k', hpeel_wf_k⟩ :=
            peelThreadHead_sim 4 false pb ((hbk lsNok lsNo₂).get i (eraseOptArgs a) a)
              (CtxPred.append (P := fun _ => ArgShapeEq) (ArgShapeEq.mem_zip (eraseOptArgs_shape a))
                hGk)
          obtain ⟨G_peel, _, hwf_peel, hG_peel, hw_peel⟩ :=
            peelThreadHead_wp 4 false pb ((hb lsNo₂ Js_src).get i a (vals ra))
              (OptValCtx.of_toRealArgs? hG hreal) (by rwa [hvals])
          have hvi_k : validateInline budget
              (peelThreadHead 4 false pb ((bk lsNok).get i (eraseOptArgs a))).2.1
              (peelThreadHead 4 false pb ((bk lsNok).get i (eraseOptArgs a))).2.2 =
              validateInline budget (peelThreadHead 4 false pb ((b₂ lsNo₂).get i a)).2.1
              (peelThreadHead 4 false pb ((b₂ lsNo₂).get i a)).2.2 := by
            rw [hp'_k]; exact validateInline_sim budget _ hpeel_wf_k hG_k' (hNoSim.append hDk)
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hvi
          rw [← hp'_k]
          exact rewriteCTInline_wp hwf_peel hpeel_wf_k (hvi_k.trans hn)
            hG_k' (hNoSim.append hDk) hG_peel hD_no m' hw_peel
      exact ihk lsBody₂ Js_src (hkk lsBodyk lsBody₂) pk hvalk
        hGk (hBodySim.append hDk) hG hD_body m (hw3 Js_src hcl_src)
    | _ => cases hval

/-! ### Call-set well-scopedness (`*_callsOk`) -/

private def CTCallsOkD (allowed : List SigEntry) (exits : List Sym) {rs : List Ty}
    (D : Ctx (CTLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)) : Prop :=
  ∀ p ∈ D, ∀ a e, p.2.1.inline? a = some e → e.callsOk allowed exits

private theorem CTCallsOkD.append {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {H D : Ctx (CTLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    (hH : CTCallsOkD allowed exits H) (hD : CTCallsOkD allowed exits D) :
    CTCallsOkD allowed exits (H ++ D) := fun p hp =>
  (List.mem_append.1 hp).elim (hH p) (hD p)

private theorem ctTarget_emit_callsOk {allowed : List SigEntry} {exits : List Sym} {rs ts : List Ty}
    (t : CTTarget UnitV (fun _ => Unit) ts) (a : Tup (Arg (CTOptV UnitV)) ts) :
    (t.emit (rs := rs) a).callsOk allowed exits := by
  cases t with
  | keep _ => dsimp only [CTTarget.emit]; cases toRealArgs? a <;> trivial
  | dead => trivial
  | split m lT? lF? lD? =>
    dsimp only [CTTarget.emit]
    cases getTupMem m a with
    | imm b =>
      cases b
      · cases lF? <;> try cases toRealArgs? (dropTupMem m a) <;> trivial
      · cases lT? <;> try cases toRealArgs? (dropTupMem m a) <;> trivial
    | var ov =>
      cases ov with
      | none => trivial
      | some _ =>
        cases lD? with
        | some _ => dsimp only; cases toRealArgs? a <;> trivial
        | none =>
          dsimp only
          cases lT? <;> cases lF? <;> cases toRealArgs? (dropTupMem m a) <;>
            first | trivial | exact ⟨trivial, trivial⟩

private theorem peelThreadHead_keep_wf {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (fuel : Nat) : ∀ (res : Bool) (p : CTPlan)
    {G : Ctx (Arg (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CTLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    {e₁ : Expr (Arg (CTOptV UnitV)) (CTLabel UnitV (fun _ => Unit) rs) rs}
    {e₂ : Expr UnitV (fun _ => Unit) rs},
    Wf G D e₁ e₂ → e₂.callsOk allowed exits →
    let r := peelThreadHead fuel res p e₁
    ∃ G' e₂', Wf G' D r.2.2 e₂' ∧ e₂'.callsOk allowed exits := by
  induction fuel with
  | zero => intro _ _ G _ _ e₂ hwf hc; exact ⟨G, e₂, hwf, hc⟩
  | succ fuel ih =>
    intro res p G D _ _ hwf hc
    cases p with
    | node1 pk =>
      have hwf0 := hwf; cases hwf
      case let_ hop hk =>
        clear hwf0; rcases hop with ⟨code, hargs⟩
        dsimp only [peelThreadHead]
        cases evalThreadLet? code (flattenArgs _) with
        | none => exact ⟨G, _, .let_ (.mk code hargs) hk, hc⟩
        | some out => exact ih res pk (hk out (Tup.units _)) hc
      all_goals exact ⟨G, _, hwf0, hc⟩
    | node2 pt pe =>
      have hwf0 := hwf; cases hwf
      case jnz hc_arg ht he =>
        clear hwf0; dsimp only [peelThreadHead]
        cases flattenArg _ with
        | imm b =>
          cases b with | false => exact ih true pe he hc.2 | true => exact ih true pt ht hc.1
        | var _ => exact ⟨G, _, .jnz hc_arg ht he, hc⟩
      all_goals exact ⟨G, _, hwf0, hc⟩
    | _ => exact ⟨G, _, hwf, hc⟩

private theorem rewriteCTInline_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (Arg (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CTLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    {e₁ : Expr (Arg (CTOptV UnitV)) (CTLabel UnitV (fun _ => Unit) rs) rs}
    {e₂ : Expr UnitV (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (p : CTPlan), CTCallsOkD allowed exits D → e₂.callsOk allowed exits →
      (rewriteCTInline p e₁).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro p hD hc
    cases p with
    | node1 pk =>
      cases hop with
      | mk code _ =>
        dsimp only [rewriteCTInline]
        cases evalThreadLet? code _ with
        | some out => exact ih out (Tup.units _) pk hD hc
        | none =>
          cases toRealArgs? _ with
          | none => trivial
          | some _ => exact ih (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hc
    | _ => trivial
  | roAddr _ _ ih | fnAddr _ _ ih =>
    intro p hD hc; cases p with | node1 pk => exact ih (.var (some ())) () pk hD hc | _ => trivial
  | load _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTInline]
      cases toRealArg? _ with | none => trivial | some _ => exact ih (.var (some ())) () pk hD hc
    | _ => trivial
  | store _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTInline]
      cases toRealArg? _ <;> cases toRealArg? _ <;> first | trivial | exact ih pk hD hc
    | _ => trivial
  | call _ _ _ ih =>
    intro p hD ⟨hf, hc⟩
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTInline]
      cases toRealArgs? _ with
      | none => trivial
      | some _ => exact ⟨hf, ih (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hc⟩
    | _ => trivial
  | callTable _ _ _ _ ih =>
    intro p hD ⟨hf, hc⟩
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTInline]
      cases toRealArg? _ <;> cases toRealArgs? _ <;>
        first | trivial | exact ⟨hf, ih (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hc⟩
    | _ => trivial
  | callInd _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTInline]
      cases toRealArg? _ <;> cases toRealArgs? _ <;>
        first | trivial | exact ih (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hc
    | _ => trivial
  | stackalloc _ _ _ _ _ _ | hlt | group _ _ _ _ => intro p _ _; cases p <;> trivial
  | jnz _ _ _ iht ihe =>
    intro p hD ⟨hct, hce⟩
    cases p with
    | node2 pt pe =>
      dsimp only [rewriteCTInline]
      cases flattenArg _ with
      | imm b => cases b with | false => exact ihe pe hD hce | true => exact iht pt hD hct
      | var ov => cases ov with | none => trivial | some _ => exact ⟨iht pt hD hct, ihe pe hD hce⟩
    | _ => trivial
  | jump hj _ =>
    intro p hD _
    cases p with
    | jump _ =>
      dsimp only [rewriteCTInline]
      cases (CTLabel.target _).canEmit (flattenArgs _) with
      | true => rw [ite_eq_left rfl]; exact ctTarget_emit_callsOk _ _
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases he : CTLabel.inline? _ (flattenArgs _) with
        | none => trivial
        | some e_out => exact hD _ hj _ e_out he
    | _ => trivial
  | ret _ =>
    intro p _ _
    cases p with
    | leaf => dsimp only [rewriteCTInline]; cases toRealArgs? _ <;> trivial
    | _ => trivial
  | exit _ _ =>
    intro p _ hc
    cases p with
    | leaf =>
      dsimp only [rewriteCTInline]
      cases toRealArgs? _ with | none => trivial | some _ => exact hc
    | _ => trivial

private theorem attachInlines_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (Arg (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CTLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    (hD : CTCallsOkD allowed exits D)
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs₁ : Blocks (Arg (CTOptV UnitV)) (CTLabel UnitV (fun _ => Unit) rs) rs sig)
    (bs₂ : Blocks UnitV (fun _ => Unit) rs sig)
    (hwfB : WfB G D bs₁ bs₂) (hc : bs₂.callsOk allowed exits)
    (ls : Tup (CTLabel UnitV (fun _ => Unit) rs) sig)
    (hls : CTCallsOkD allowed exits (Tup.zip ls (Tup.units sig))) :
    CTCallsOkD allowed exits (Tup.zip (attachInlines acts pbs bs₁ ls) (Tup.units sig)) := by
  induction sig generalizing acts pbs with
  | nil => cases bs₁; cases bs₂; cases ls; intro _ hp; nomatch hp
  | cons _ _ ih =>
    cases bs₁ with | cons b tl₁ =>
    cases bs₂ with | cons _ tl₂ =>
    obtain ⟨hb, hbs⟩ := hwfB.cons_inv
    rcases hc with ⟨hcb, hcs⟩
    rcases ls with ⟨l, ls⟩
    have hl0 := hls _ List.mem_cons_self
    have hls' : CTCallsOkD allowed exits (Tup.zip ls (Tup.units _)) :=
      fun _ hq => hls _ (List.mem_cons_of_mem _ hq)
    cases acts with
    | nil =>
      cases pbs <;> exact fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hl0
        · exact ih [] .nil tl₁ tl₂ hbs hcs ls hls' p hp'
    | cons a acts =>
      cases pbs with
      | nil =>
        exact fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hl0
          · exact ih [] .nil tl₁ tl₂ hbs hcs ls hls' p hp'
      | cons pb pbs =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · intro arg e_out he
          change (tryMakeInlineLabel a pb b l).inline? arg = some e_out at he
          cases a with
          | keep _ allow =>
            cases allow with
            | false => exact hl0 arg e_out he
            | true =>
              dsimp only [tryMakeInlineLabel] at he
              by_cases hvs :
                  (validateInline (if (peelThreadHead 4 false pb (b arg)).1 then 8 else 3)
                    (peelThreadHead 4 false pb (b arg)).2.1
                    (peelThreadHead 4 false pb (b arg)).2.2).isSome = true
              · rw [ite_eq_left hvs] at he; cases he
                obtain ⟨_, _, hwf_p, hc_p⟩ :=
                  peelThreadHead_keep_wf 4 false pb (hb arg (Tup.units _)) hcb
                exact rewriteCTInline_callsOk hwf_p _ hD hc_p
              · rw [ite_eq_right hvs] at he; cases he
          | splitBool _ _ _ _ inlT inlF =>
            dsimp only [tryMakeInlineLabel] at he
            by_cases hinl : (inlT || inlF) = true
            · rw [ite_eq_left hinl] at he; dsimp only at he
              by_cases hcc : ((peelThreadHead 4 false pb (b arg)).1 &&
                  (validateInline 8 (peelThreadHead 4 false pb (b arg)).2.1
                    (peelThreadHead 4 false pb (b arg)).2.2).isSome) = true
              · rw [ite_eq_left hcc] at he; cases he
                obtain ⟨_, _, hwf_p, hc_p⟩ :=
                  peelThreadHead_keep_wf 4 false pb (hb arg (Tup.units _)) hcb
                exact rewriteCTInline_callsOk hwf_p _ hD hc_p
              · rw [ite_eq_right hcc] at he; cases he
            · rw [ite_eq_right hinl] at he; exact hl0 arg e_out he
        · exact ih acts pbs tl₁ tl₂ hbs hcs ls hls' p hp'

private theorem buildTargets_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (acts : List BlockAct) (sig : List (List Ty))
    (Js : Tup (fun _ => Unit) (threadSig acts sig)) :
    CTCallsOkD allowed exits
      (Tup.zip (buildTargets (V := UnitV) (rs := rs) acts sig Js) (Tup.units sig)) := by
  induction sig generalizing acts with
  | nil => intro _ hp; nomatch hp
  | cons _ sig ih =>
    cases acts with
    | nil =>
      rcases Js with ⟨_, js⟩
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · intro _ _ he; cases he
      · exact ih [] js p hp'
    | cons a acts =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · intro _ _ he; cases he
      · exact ih acts (splitLabelTup _ _ Js).2 p hp'

private theorem blocksAppend_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {s₁ s₂ : List (List Ty)} {bs₁ : Blocks (fun _ => Unit) (fun _ => Unit) rs s₁}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs s₂}
    (h₁ : bs₁.callsOk allowed exits) (h₂ : bs₂.callsOk allowed exits) :
    (blocksAppend bs₁ bs₂).callsOk allowed exits := by
  induction s₁ with
  | nil => cases bs₁; exact h₂
  | cons _ _ ih => cases bs₁; exact ⟨h₁.1, ih h₁.2⟩

private theorem condConsBlock_callsOk {allowed : List SigEntry} {exits : List Sym} {rs ts : List Ty}
    (b : Bool) (blk : Unit → Tup (fun _ => Unit) ts → Expr (fun _ => Unit) (fun _ => Unit) rs)
    {rest : List (List Ty)} (tl : Blocks (fun _ => Unit) (fun _ => Unit) rs rest)
    (hblk : b = true → (blk () (Tup.units ts)).callsOk allowed exits)
    (htl : tl.callsOk allowed exits) :
    (condConsBlock b blk tl).callsOk allowed exits := by
  cases b with | false => exact htl | true => exact ⟨hblk rfl, htl⟩

private theorem mkHltBlocks_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (sig : List (List Ty)) :
    (mkHltBlocks (V := fun _ => Unit) (L := fun _ => Unit) (rs := rs) sig).callsOk
      allowed exits := by
  induction sig with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

private theorem mkSplitBlocks_callsOk {allowed : List SigEntry} {exits : List Sym} {rs ts : List Ty}
    (m : Member .bool ts) (keepDisp keepT keepF : Bool) (lbl : CTLabel UnitV (fun _ => Unit) rs ts)
    {rwT rwF : Tup UnitV (eraseMem m) → Expr UnitV (fun _ => Unit) rs}
    (hT : (rwT (Tup.units _)).callsOk allowed exits)
    (hF : (rwF (Tup.units _)).callsOk allowed exits) :
    (mkSplitBlocks m keepDisp keepT keepF lbl rwT rwF).callsOk allowed exits := by
  refine condConsBlock_callsOk keepDisp _ _ (fun _ => ?_)
    (condConsBlock_callsOk keepT _ _ (fun _ => hT)
      (condConsBlock_callsOk keepF _ _ (fun _ => hF) trivial))
  cases lbl.target with
  | keep _ | dead => trivial
  | split _ lT? lF? _ => cases lT? <;> cases lF? <;> first | trivial | exact ⟨trivial, trivial⟩

private theorem rewriteCTBlocks_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs₁ : Blocks (Arg (CTOptV UnitV)) (CTLabel UnitV (fun _ => Unit) rs) rs sig)
    (ls : Tup (CTLabel UnitV (fun _ => Unit) rs) sig)
    (h : ∀ {ts} (i : Member ts sig) pb (a₁ : Tup (Arg (CTOptV UnitV)) ts),
      (rewriteCTAux pb (bs₁.get i a₁)).callsOk allowed exits) :
    (rewriteCTBlocks acts pbs bs₁ ls).callsOk allowed exits := by
  induction sig generalizing acts pbs with
  | nil => cases bs₁; cases pbs <;> exact mkHltBlocks_callsOk _
  | cons ts _ ih =>
    cases bs₁; rcases ls with ⟨_, tls⟩
    cases acts with
    | nil => cases pbs <;> exact mkHltBlocks_callsOk _
    | cons a acts =>
      cases pbs with
      | nil => exact mkHltBlocks_callsOk _
      | cons pb pbs =>
        refine blocksAppend_callsOk ?_ (ih acts pbs _ tls fun i => h (.there i))
        cases a with
        | keep kb _ => cases kb with | false => trivial | true => exact ⟨h .here pb _, trivial⟩
        | splitBool p keepT keepF keepDisp _ _ =>
          dsimp only [actSig]
          generalize splitMember? p ts = sp
          cases sp with
          | none => exact ⟨h .here pb _, trivial⟩
          | some m =>
            exact mkSplitBlocks_callsOk m keepDisp keepT keepF _ (h .here pb _) (h .here pb _)

private theorem rewriteCTAux_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (Arg (CTOptV UnitV)) UnitV}
    {D : Ctx (CTLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    {e₁ : Expr (Arg (CTOptV UnitV)) (CTLabel UnitV (fun _ => Unit) rs) rs}
    {e₂ : Expr UnitV (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (p : CTPlan), CTCallsOkD allowed exits D → e₂.callsOk allowed exits →
      (rewriteCTAux p e₁).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro p hD hc
    cases p with
    | node1 pk =>
      cases hop with
      | mk code _ =>
        dsimp only [rewriteCTAux]
        cases evalThreadLet? code _ with
        | some out => exact ih out (Tup.units _) pk hD hc
        | none =>
          cases toRealArgs? _ with
          | none => trivial
          | some _ => exact ih (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hc
    | _ => trivial
  | roAddr _ _ ih | fnAddr _ _ ih =>
    intro p hD hc; cases p with | node1 pk => exact ih (.var (some ())) () pk hD hc | _ => trivial
  | load _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTAux]
      cases toRealArg? _ with | none => trivial | some _ => exact ih (.var (some ())) () pk hD hc
    | _ => trivial
  | store _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTAux]
      cases toRealArg? _ <;> cases toRealArg? _ <;> first | trivial | exact ih pk hD hc
    | _ => trivial
  | call _ _ _ ih =>
    intro p hD ⟨hf, hc⟩
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTAux]
      cases toRealArgs? _ with
      | none => trivial
      | some _ => exact ⟨hf, ih (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hc⟩
    | _ => trivial
  | callTable _ _ _ _ ih =>
    intro p hD ⟨hf, hc⟩
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTAux]
      cases toRealArg? _ <;> cases toRealArgs? _ <;>
        first | trivial | exact ⟨hf, ih (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hc⟩
    | _ => trivial
  | callInd _ _ _ ih =>
    intro p hD hc
    cases p with
    | node1 pk =>
      dsimp only [rewriteCTAux]
      cases toRealArg? _ <;> cases toRealArgs? _ <;>
        first | trivial | exact ih (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hc
    | _ => trivial
  | @stackalloc _ _ _ _ ts _ _ _ _ _ _ ihb ihk =>
    intro p hD ⟨hb, hk⟩
    cases p with
    | node2 pb pk =>
      have hDb : CTCallsOkD allowed exits
          ([⟨ts, (CTLabel.noInline (.keep ()) : CTLabel UnitV (fun _ => Unit) rs ts), ()⟩] :
            Ctx (CTLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)) := fun q hq _ _ he => by
        rcases List.mem_singleton.1 hq with rfl; cases he
      exact ⟨ihb (.var (some ())) () (CTLabel.noInline (.keep ())) () pb hDb hb,
        ihk (toOptArgTup (Tup.units _)) (Tup.units _) pk hD hk⟩
    | _ => trivial
  | jnz _ _ _ iht ihe =>
    intro p hD ⟨hct, hce⟩
    cases p with
    | node2 pt pe =>
      dsimp only [rewriteCTAux]
      cases flattenArg _ with
      | imm b => cases b with | false => exact ihe pe hD hce | true => exact iht pt hD hct
      | var ov => cases ov with | none => trivial | some _ => exact ⟨iht pt hD hct, ihe pe hD hce⟩
    | _ => trivial
  | jump hj _ =>
    intro p hD _
    cases p with
    | jump tryInl =>
      dsimp only [rewriteCTAux, CTLabel.emitJump]
      cases tryInl
      · exact ctTarget_emit_callsOk _ _
      · cases he : CTLabel.inline? _ (flattenArgs _) with
        | none => exact ctTarget_emit_callsOk _ _
        | some e_out => exact hD _ hj _ e_out he
    | _ => trivial
  | ret _ =>
    intro p _ _
    cases p with
    | leaf => dsimp only [rewriteCTAux]; cases toRealArgs? _ <;> trivial
    | _ => trivial
  | exit _ _ =>
    intro p _ hc
    cases p with
    | leaf =>
      dsimp only [rewriteCTAux]
      cases toRealArgs? _ with | none => trivial | some _ => exact hc
    | _ => trivial
  | hlt => intro p _ _; cases p <;> trivial
  | @group _ D sig b₁ b₂ k₁ k₂ hb _ ihb ihk =>
    intro p hD ⟨hcb, hck⟩
    cases p with
    | group acts pbs pk =>
      let lsNo := buildTargets (V := UnitV) (rs := rs) acts sig (Tup.units _)
      have hNo : CTCallsOkD allowed exits (Tup.zip lsNo (Tup.units sig)) :=
        buildTargets_callsOk acts sig (Tup.units _)
      let lsBody := attachInlines acts pbs (b₁ lsNo) lsNo
      have hD_body : CTCallsOkD allowed exits (Tup.zip lsBody (Tup.units sig) ++ D) :=
        (attachInlines_callsOk (hNo.append hD) acts pbs (b₁ lsNo) (b₂ (Tup.units sig))
          (hb lsNo (Tup.units sig)) hcb lsNo hNo).append hD
      exact ⟨rewriteCTBlocks_callsOk acts pbs (b₁ lsBody) lsNo (fun i pb a₁ =>
          ihb lsBody (Tup.units sig) i a₁ (Tup.units _) pb hD_body (Blocks.callsOk_get hcb i)),
        ihk lsBody (Tup.units sig) pk hD_body hck⟩
    | _ => trivial

end CondThreadOptImpl

/-! ## Top-level soundness theorems (`condThreadWithPlan` and `condThreadPass` entrypoints) -/

open CondThreadOpt CondThreadOptImpl

/-- `Func.condThreadWithPlan` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.condThreadWithPlan_wf {as rs : List Ty} (plan : CTPlan) {f : Func as rs}
    (hf : f.Wf) :
    (Func.condThreadWithPlan plan f).Wf := by
  dsimp only [Func.condThreadWithPlan]
  cases validateCTPlan plan (f (Arg (CTOptV UnitV)) (ValidL rs) (toOptArgTup (Tup.units as))) with
  | true =>
    rw [ite_eq_left rfl]
    intro V₁ V₂ L₁ L₂ xs₁ xs₂
    exact rewriteCTAux_wf
      (hf (Arg (CTOptV V₁)) (Arg (CTOptV V₂)) (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)
        (toOptArgTup xs₁) (toOptArgTup xs₂))
      plan (mem_zip_toOptArgTup xs₁ xs₂) (fun _ hp => nomatch hp)
  | false =>
    rw [ite_eq_right Bool.false_ne_true]; exact hf

/-- `Func.condThreadWithPlan` refines `Func.wp` / `Func.spec` when `f` is well-formed. -/
public theorem Func.condThreadWithPlan_spec {as rs : List Ty} (plan : CTPlan) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.condThreadWithPlan plan f) xs m Q X := by
  dsimp only [Func.condThreadWithPlan]
  cases hval : validateCTPlan plan (f (Arg (CTOptV UnitV)) (ValidL rs)
      (toOptArgTup (Tup.units as))) with
  | true =>
    rw [ite_eq_left rfl]
    have hopt : OptValCtx (Tup.zip (toOptArgTup xs) xs) := by
      have h0 := OptValCtx.of_toOptArgTup (G := []) (fun _ hp => nomatch hp) xs
      rwa [List.append_nil] at h0
    exact rewriteCTAux_wp_aux
      (hf (Arg (CTOptV Val)) Val (CTLabel Val Cont rs) Cont (toOptArgTup xs) xs)
      (hf (Arg (CTOptV UnitV)) (Arg (CTOptV Val)) (ValidL rs) (CTLabel Val Cont rs)
        (toOptArgTup (Tup.units as)) (toOptArgTup xs))
      plan hval (toOptArgTup_shape_zip _ _) (fun _ hp => nomatch hp) hopt (fun _ hp => nomatch hp)
      m h
  | false =>
    rw [ite_eq_right Bool.false_ne_true]; exact h

/-- `Func.condThreadWithPlan` preserves `Expr.callsOk`. -/
public theorem Func.condThreadWithPlan_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (plan : CTPlan) {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.condThreadWithPlan plan f) UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.condThreadWithPlan]
  cases validateCTPlan plan (f (Arg (CTOptV UnitV)) (ValidL rs) (toOptArgTup (Tup.units as))) with
  | true =>
    rw [ite_eq_left rfl]
    exact rewriteCTAux_callsOk
      (hf (Arg (CTOptV UnitV)) UnitV (CTLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)
        (toOptArgTup (Tup.units as)) (Tup.units as))
      plan (fun _ hp => nomatch hp) hc
  | false =>
    rw [ite_eq_right Bool.false_ne_true]; exact hc

/-- `Func.condThreadPassOnce` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.condThreadPassOnce_wf {as rs : List Ty} (splitOnly : Bool) {f : Func as rs}
    (_hf : f.Wf) : (Func.condThreadPassOnce splitOnly f).1.Wf := by
  dsimp only [Func.condThreadPassOnce]
  cases CTPlan.hasChanges _ with
  | true => rw [ite_eq_left rfl]; exact Func.boolShortcircuit_wf _
  | false => rw [ite_eq_right Bool.false_ne_true]; exact Func.wf_of_denote _ rfl

/-- `Func.condThreadPassOnce` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
public theorem Func.condThreadPassOnce_spec {as rs : List Ty} (splitOnly : Bool) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.condThreadPassOnce splitOnly f).1 xs m Q X := by
  dsimp only [Func.condThreadPassOnce]
  cases CTPlan.hasChanges _ with
  | true =>
    rw [ite_eq_left rfl]
    exact Func.boolShortcircuit_spec
      (Func.condThreadWithPlan_wf _ (Func.wf_of_denote (reifyFunc f) rfl))
      (Func.condThreadWithPlan_spec _ (Func.wf_of_denote (reifyFunc f) rfl)
        (Func.renorm_spec hf h))
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact OptFlatBranch.boolShortcircuitFlat_spec (reifyFunc f) xs m Q X (Func.renorm_spec hf h)

/-- `Func.condThreadPassOnce` preserves `Expr.callsOk` for any well-formed `f`. -/
public theorem Func.condThreadPassOnce_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (splitOnly : Bool) {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.condThreadPassOnce splitOnly f).1 UnitV (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  dsimp only [Func.condThreadPassOnce]
  cases CTPlan.hasChanges _ with
  | true =>
    rw [ite_eq_left rfl]
    exact Func.boolShortcircuit_callsOk
      (Func.condThreadWithPlan_wf _ (Func.wf_of_denote (reifyFunc f) rfl))
      (Func.condThreadWithPlan_callsOk _ (Func.wf_of_denote (reifyFunc f) rfl)
        (denote_toTFlat_callsOk (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
          as.length 0 (pushTup (Tup.units as) []) [] hc))
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact Func.boolShortcircuit_callsOk hf hc

/-- `Func.condThreadPass` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.condThreadPass_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.condThreadPass f).Wf := by
  delta Func.condThreadPass; dsimp only
  have hf1 : (Func.condThreadPassOnce false f).1.Wf := Func.condThreadPassOnce_wf false hf
  cases (Func.condThreadPassOnce false f).2 with
  | true => rw [ite_eq_left rfl]; exact Func.condThreadPassOnce_wf true hf1
  | false => rw [ite_eq_right Bool.false_ne_true]; exact hf1

/-- `Func.condThreadPass` refines `Func.wp` / `Func.spec` for any well-formed `f`. -/
public theorem Func.condThreadPass_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.condThreadPass f) xs m Q X := by
  delta Func.condThreadPass; dsimp only
  have hf1 : (Func.condThreadPassOnce false f).1.Wf := Func.condThreadPassOnce_wf false hf
  have hs1 := Func.condThreadPassOnce_spec false hf h
  cases (Func.condThreadPassOnce false f).2 with
  | true => rw [ite_eq_left rfl]; exact Func.condThreadPassOnce_spec true hf1 hs1
  | false => rw [ite_eq_right Bool.false_ne_true]; exact hs1

/-- `Func.condThreadPass` preserves `Expr.callsOk` for any well-formed `f`. -/
public theorem Func.condThreadPass_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.condThreadPass f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  delta Func.condThreadPass; dsimp only
  have hf1 : (Func.condThreadPassOnce false f).1.Wf := Func.condThreadPassOnce_wf false hf
  have hc1 := Func.condThreadPassOnce_callsOk false hf hc
  cases (Func.condThreadPassOnce false f).2 with
  | true => rw [ite_eq_left rfl]; exact Func.condThreadPassOnce_callsOk true hf1 hc1
  | false => rw [ite_eq_right Bool.false_ne_true]; exact hc1

end LeanQbe.T
