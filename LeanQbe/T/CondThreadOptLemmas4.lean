module

public import LeanQbe.T.CondThreadOptLemmas3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas

/-!
# Soundness Proofs for `CondThreadOpt` — Part 4 (`CrossPathCond` `callsOk` & `PGoodOptCtx` Bridge)

Proves call/exit well-scopedness (`*_callsOk` for `CrossPathCond` and two-sweep `Func.pathCondOpt`)
and the `PGoodOptCtx` value-recovery bridge culminating in `pcStep_opt_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open CondThreadOpt

namespace CondThreadOptImpl

/-! ### Part 3d: Call-set well-scopedness (`*_callsOk`) -/

private def CrossCallsOkD (allowed : List SigEntry) (exits : List Sym) {rs : List Ty}
    (D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)) : Prop :=
  ∀ p ∈ D, ∀ F next a e, p.2.1.inline? F next a = some e → e.callsOk allowed exits

private theorem CrossCallsOkD.append {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {H D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    (hH : CrossCallsOkD allowed exits H) (hD : CrossCallsOkD allowed exits D) :
    CrossCallsOkD allowed exits (H ++ D) := fun p hp =>
  (List.mem_append.1 hp).elim (hH p) (hD p)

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

private theorem rewriteCrossTail_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    {e₁ : Expr (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs}
    {e₂ : Expr UnitV (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ next F, e₂.callsOk allowed exits → (rewriteCrossTail next F e₁).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | @let_ _ _ ts op₁ _ k₁ _ _ _ ih =>
    intro next F hc
    rw [rewriteCrossTail_let]; dsimp only [pcStep]
    cases pcStepAux op₁.code op₁.args F next with
    | elim res => exact ih res (Tup.units ts) next F hc
    | emit op' wrap =>
      dsimp only
      cases toRealOp? op' with
      | none => trivial
      | some _ => exact ih _ (Tup.units ts) (next + ts.length) F hc
  | roAddr _ _ ih =>
    intro next F hc
    exact ih _ () (next + 1) F hc
  | load _ _ _ ih =>
    intro next F hc
    rw [rewriteCrossTail_load]
    cases toRealArg? _ with
    | none => trivial
    | some _ => exact ih _ () (next + 1) F hc
  | store _ _ _ ih =>
    intro next F hc
    rw [rewriteCrossTail_store]
    cases toRealArg? _ <;> cases toRealArg? _ <;> first | trivial | exact ih next F hc
  | call _ _ _ ih =>
    intro next F ⟨hf, hc⟩
    rw [rewriteCrossTail_call]
    cases toRealArgs? _ with
    | none => trivial
    | some _ => exact ⟨hf, ih _ (Tup.units _) (next + _) F hc⟩
  | callTable _ _ _ _ ih =>
    intro next F ⟨hf, hc⟩
    rw [rewriteCrossTail_callTable]
    cases toRealArg? _ <;> cases toRealArgs? _ <;>
      first | trivial | exact ⟨hf, ih _ (Tup.units _) (next + _) F hc⟩
  | jnz _ _ _ iht ihe =>
    intro next F ⟨ht, he⟩
    rw [rewriteCrossTail_jnz]
    cases resolveBool? F _ with
    | some bv => cases bv with | false => exact ihe next F he | true => exact iht next F ht
    | none =>
      cases toRealArg? _ with
      | none => trivial
      | some _ => exact ⟨iht next _ ht, ihe next _ he⟩
  | @jump _ _ _ l₁ _ _ _ _ _ =>
    intro _ F _
    dsimp only [rewriteCrossTail]
    cases l₁.target.out <;> cases tupPOutReal? _ <;> trivial
  | ret _ =>
    intro _ F _; dsimp only [rewriteCrossTail]; cases tupPOutReal? _ <;> trivial
  | exit _ _ =>
    intro _ F hc; dsimp only [rewriteCrossTail]; cases tupPOutReal? _ <;> first | trivial | exact hc
  | hlt | group _ _ _ _ | stackalloc _ _ _ _ _ _ => intro _ _ _; trivial

private theorem rewriteCrossTailB_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty}
    {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    (next : Nat) (F : List BoolFact) :
    {sig : List (List Ty)} →
    {bs₁ : Blocks (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs sig} →
    {bs₂ : Blocks UnitV (fun _ => Unit) rs sig} →
    WfB G D bs₁ bs₂ → bs₂.callsOk allowed exits →
    (rewriteCrossTailB next F bs₁).callsOk allowed exits
  | [], .nil, .nil, .nil, _ => trivial
  | _ :: _, .cons _ _, .cons _ _, .cons hb hbs, hc => by
    dsimp only [Blocks.callsOk] at hc ⊢
    exact ⟨rewriteCrossTail_callsOk (hb _ _) (next + _) F hc.1,
      rewriteCrossTailB_callsOk next F hbs hc.2⟩

private theorem rewriteCrossInlineHead_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    (fuel : Nat) →
    {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)} →
    {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)} →
    {e₁ : Expr (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs} →
    {e₂ : Expr UnitV (fun _ => Unit) rs} →
    Wf G D e₁ e₂ → ∀ next F, e₂.callsOk allowed exits →
    (rewriteCrossInlineHead fuel next F e₁).callsOk allowed exits
  | 0 => fun _ _ _ _ => trivial
  | fuel + 1 => fun hwf next F hc => by
    cases hwf with
    | @let_ _ _ ts op₁ _ k₁ _ _ hk =>
      dsimp only [rewriteCrossInlineHead, pcStep]
      cases pcStepAux op₁.code op₁.args F next with
      | elim res => exact rewriteCrossInlineHead_callsOk fuel (hk res (Tup.units ts)) next F hc
      | emit op' wrap =>
        dsimp only
        cases toRealOp? op' with
        | none => trivial
        | some _ =>
          exact rewriteCrossInlineHead_callsOk fuel (hk _ (Tup.units ts))
            (next + ts.length) F hc
    | @group _ _ innerSig b₁ _ k₁ _ hb hk =>
      dsimp only [Expr.callsOk] at hc ⊢
      exact ⟨rewriteCrossTailB_callsOk next F (hb _ (Tup.units innerSig)) hc.1,
        rewriteCrossInlineHead_callsOk fuel (hk _ (Tup.units innerSig)) next F hc.2⟩
    | jnz _ ht he =>
      dsimp only [Expr.callsOk] at hc
      dsimp only [rewriteCrossInlineHead]
      cases resolveBool? F _ with
      | some bv =>
        cases bv with
        | true => exact rewriteCrossTail_callsOk ht next F hc.1
        | false => exact rewriteCrossTail_callsOk he next F hc.2
      | none => trivial
    | roAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _ | stackalloc _ _ _ _
    | jump _ _ | ret _ | exit _ _ | hlt => trivial

private theorem attachCrossInlines_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)} :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    (bs₁ : Blocks (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs sig) →
    (bs₂ : Blocks UnitV (fun _ => Unit) rs sig) →
    WfB G D bs₁ bs₂ → bs₂.callsOk allowed exits →
    (ls : Tup (CrossLabel UnitV (fun _ => Unit) rs) sig) →
    CrossCallsOkD allowed exits (Tup.zip ls (Tup.units sig)) →
    CrossCallsOkD allowed exits (Tup.zip (attachCrossInlines blkInl bs₁ ls) (Tup.units sig))
  | _, [], .nil, .nil, _, _, (), _, _, hp => nomatch hp
  | [], _ :: _, .cons _ bs₁, .cons _ _, .cons _ hbs, hc, (l, ls), hls, p, hp => by
    dsimp only [Blocks.callsOk] at hc
    cases hp with
    | head => exact hls _ List.mem_cons_self
    | tail _ hp' =>
      exact attachCrossInlines_callsOk [] bs₁ _ hbs hc.2 ls
        (fun _ hm => hls _ (.tail _ hm)) _ hp'
  | inl :: inls, _ :: _, .cons b₁ bs₁, .cons _ _, .cons hb hbs, hc, (l, ls), hls, p, hp => by
    dsimp only [Blocks.callsOk] at hc
    cases hp with
    | head =>
      intro F next a e_out he
      cases inl with
      | false => exact hls _ List.mem_cons_self F next a e_out he
      | true =>
        change (tryMakeCrossInline true b₁ l).inline? F next a = some e_out at he
        dsimp only [tryMakeCrossInline] at he
        rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at he
        dsimp only at he
        cases hval : validateCrossInlineHead 16 next (F.filter (boolFactScoped next)) (b₁ a) with
        | false => rw [hval] at he; rw [ite_eq_right Bool.false_ne_true] at he; cases he
        | true =>
          rw [hval] at he; rw [ite_eq_left rfl] at he; cases he
          exact rewriteCrossInlineHead_callsOk 16 (hb a (Tup.units _)) next _ hc.1
    | tail _ hp' =>
      exact attachCrossInlines_callsOk inls bs₁ _ hbs hc.2 ls
        (fun _ hm => hls _ (.tail _ hm)) _ hp'

private theorem mkCrossHltBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (sig : List (List Ty)) →
    (mkCrossHltBlocks (V := UnitV) (L := fun _ => Unit) (rs := rs) sig).callsOk allowed exits
  | [] => trivial
  | _ :: sig => ⟨trivial, mkCrossHltBlocks_callsOk sig⟩

private theorem rewriteCrossPlanB_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (next : Nat) (bfs : List (List BoolFact)) :
    (pbs : CrossPlanB) → {sig : List (List Ty)} →
    (bs : Blocks (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs sig) →
    (∀ {ts} (i : Member ts sig) pb fs,
      (rewriteCrossPlan (next + ts.length) fs pb
        (bs.get i (freshOptPVals ts (Tup.units ts) next))).callsOk allowed exits) →
    (rewriteCrossPlanB next bfs pbs bs).callsOk allowed exits
  | .nil, [], .nil, _ => trivial
  | .cons _ _, [], .nil, _ => trivial
  | .nil, _ :: _, .cons _ _, _ => mkCrossHltBlocks_callsOk _
  | .cons pb pbs, _ :: _, .cons _ bs, h =>
    ⟨h .here pb (bfs.headD []),
      rewriteCrossPlanB_callsOk next bfs.tail pbs bs (fun i => h (.there i))⟩

private theorem buildCrossTargets_callsOkD {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (next : Nat) (bfs : List (List BoolFact)) : (sig : List (List Ty)) →
    CrossCallsOkD allowed exits
      (Tup.zip (buildCrossTargets (V := UnitV) (rs := rs) next bfs (Tup.units sig)) (Tup.units sig))
  | [], _, hp => nomatch hp
  | _ :: sig', p, hp => by
    cases hp with
    | head => intro _ _ _ _ he; cases he
    | tail _ hp' => exact buildCrossTargets_callsOkD next bfs.tail sig' p hp'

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

private theorem rewriteCrossPlan_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty}
    {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    {e₁ : Expr (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs}
    {e₂ : Expr UnitV (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ next F (p : CrossPlan), CrossCallsOkD allowed exits D → e₂.callsOk allowed exits →
      (rewriteCrossPlan next F p e₁).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | @let_ _ _ ts op₁ _ k₁ _ _ _ ih =>
    intro next F p hD hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_let]; dsimp only [pcStep]
      cases pcStepAux op₁.code op₁.args F next with
      | elim res => exact ih res (Tup.units ts) next F pk hD hc
      | emit op' wrap =>
        dsimp only
        cases toRealOp? op' with
        | none => trivial
        | some _ => exact ih _ (Tup.units ts) (next + ts.length) F pk hD hc
    | _ => trivial
  | roAddr _ _ ih =>
    intro next F p hD hc
    cases p with
    | node1 pk => exact ih _ () (next + 1) F pk hD hc
    | _ => trivial
  | load _ _ _ ih =>
    intro next F p hD hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_load]
      cases toRealArg? _ with
      | none => trivial
      | some _ => exact ih _ () (next + 1) F pk hD hc
    | _ => trivial
  | store _ _ _ ih =>
    intro next F p hD hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_store]
      cases toRealArg? _ <;> cases toRealArg? _ <;> first | trivial | exact ih next F pk hD hc
    | _ => trivial
  | call _ _ _ ih =>
    intro next F p hD hc
    dsimp only [Expr.callsOk] at hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_call]
      cases toRealArgs? _ with
      | none => trivial
      | some _ => exact ⟨hc.1, ih _ (Tup.units _) (next + _) F pk hD hc.2⟩
    | _ => trivial
  | callTable _ _ _ _ ih =>
    intro next F p hD hc
    dsimp only [Expr.callsOk] at hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_callTable]
      cases toRealArg? _ <;> cases toRealArgs? _ <;>
        first | trivial | exact ⟨hc.1, ih _ (Tup.units _) (next + _) F pk hD hc.2⟩
    | _ => trivial
  | @stackalloc _ _ _ _ ts _ _ _ _ _ _ ihb ihk =>
    intro next F p hD ⟨hb, hk⟩
    cases p with
    | node2 pb pk =>
      rw [rewriteCrossPlan_stackalloc]; dsimp only [Expr.callsOk]
      have hDb : CrossCallsOkD allowed exits
          ([⟨ts, (⟨⟨some (), next, []⟩, fun _ _ _ => none⟩ :
              CrossLabel UnitV (fun _ => Unit) rs ts), ()⟩] :
            Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)) :=
        fun q hq _ _ _ _ he => by rcases List.mem_singleton.1 hq with rfl; cases he
      exact ⟨ihb _ () _ () (next + 1) F pb hDb hb,
        ihk _ (Tup.units ts) (next + ts.length) F pk hD hk⟩
    | _ => trivial
  | jnz _ _ _ iht ihe =>
    intro next F p hD hc
    dsimp only [Expr.callsOk] at hc
    cases p with
    | node2 pt pe =>
      rw [rewriteCrossPlan_jnz]
      cases resolveBool? F _ with
      | some bv =>
        cases bv with
        | false => exact ihe next F pe hD hc.2
        | true => exact iht next F pt hD hc.1
      | none =>
        cases toRealArg? _ with
        | none => trivial
        | some _ => exact ⟨iht next _ pt hD hc.1, ihe next _ pe hD hc.2⟩
    | _ => trivial
  | @jump _ _ _ l₁ _ args₁ _ hj _ =>
    intro next F p hD _
    cases p with
    | jump tryInl =>
      rw [rewriteCrossPlan_jump]
      cases tryInl
      · dsimp only; cases l₁.target.out <;> cases tupPOutReal? _ <;> trivial
      · dsimp only
        cases he : l₁.inline? F next _ with
        | none => dsimp only; cases l₁.target.out <;> cases tupPOutReal? _ <;> trivial
        | some e_out => dsimp only; exact hD _ hj F next _ e_out he
    | _ => trivial
  | ret _ =>
    intro _ F p _ _
    cases p with
    | leaf => rw [rewriteCrossPlan_ret]; cases tupPOutReal? _ <;> trivial
    | _ => trivial
  | exit _ _ =>
    intro _ F p _ hc
    cases p with
    | leaf =>
      rw [rewriteCrossPlan_exit]; cases tupPOutReal? _ <;> first | trivial | exact hc
    | _ => trivial
  | hlt => intro _ _ p _ _; cases p <;> trivial
  | @group _ D sig b₁ b₂ k₁ k₂ hb _ ihb ihk =>
    intro next F p hD hc
    dsimp only [Expr.callsOk] at hc
    cases p with
    | group blkFacts blkInl pbs pk =>
      rw [rewriteCrossPlan_group]; dsimp only [Expr.callsOk]
      let lsNo := buildCrossTargets (V := UnitV) (rs := rs) next blkFacts (Tup.units sig)
      have hNo : CrossCallsOkD allowed exits (Tup.zip lsNo (Tup.units sig)) :=
        buildCrossTargets_callsOkD next blkFacts sig
      let lsBody := attachCrossInlines blkInl (b₁ lsNo) lsNo
      have hBody : CrossCallsOkD allowed exits (Tup.zip lsBody (Tup.units sig)) :=
        attachCrossInlines_callsOk blkInl (b₁ lsNo) (b₂ (Tup.units sig))
          (hb lsNo (Tup.units sig)) hc.1 lsNo hNo
      have hD_body : CrossCallsOkD allowed exits (Tup.zip lsBody (Tup.units sig) ++ D) :=
        hBody.append hD
      refine ⟨rewriteCrossPlanB_callsOk next blkFacts pbs (b₁ lsBody) (fun i pb fs =>
          ihb lsBody (Tup.units sig) i _ (Tup.units _) (next + _) fs pb hD_body
            (Blocks.callsOk_get hc.1 i)),
        ihk lsBody (Tup.units sig) next F pk hD_body hc.2⟩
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
  | _ :: _, .cons _ _, .cons _ _, nv, nl, vs, ls, h, hc => by
    dsimp only [Blocks.callsOk] at hc ⊢
    exact ⟨h .here hc.1, denoteB_toTBlocks_callsOk nv nl vs ls (fun i => h (.there i)) hc.2⟩

public theorem denote_toTFlat_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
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
  | @stackalloc _ _ _ _ ts _ _ _ _ _ _ ihb ihk =>
    intro nv nl vs ls ⟨hb, hk⟩
    dsimp only [toTFlat, denote, Expr.callsOk]
    exact ⟨ihb nv () 0 () (nv + 1) 1 _ _ hb,
      ihk (Tup.levels ts nv) (Tup.units ts) (nv + ts.length) nl _ ls hk⟩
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
    intro nv nl vs _ _; dsimp only [toTFlat, denote]; cases denoteArgs vs _ <;> trivial
  | exit _ _ =>
    intro nv nl vs _ _; dsimp only [toTFlat, denote]; cases denoteArgs vs _ <;> trivial
  | hlt => intro _ _ _ _ _; trivial
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl vs ls ⟨hb, hk⟩
    dsimp only [toTFlat, denote, Expr.callsOk]
    exact ⟨denoteB_toTBlocks_callsOk nv (nl + sig.length) vs _
        (fun i hci => ihb (Tup.levels sig nl) (Tup.units sig) i (Tup.levels _ nv) (Tup.units _)
          (nv + _) (nl + sig.length) _ _ hci) hb,
      ihk (Tup.levels sig nl) (Tup.units sig) nv (nl + sig.length) vs _ hk⟩

end CondThreadOptImpl

open CondThreadOpt CondThreadOptImpl

/-- `Func.crossWithPlan` preserves `Expr.callsOk`. -/
public theorem Func.crossWithPlan_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (plan : CrossPlan) {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.crossWithPlan plan f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  dsimp only [Func.crossWithPlan]
  cases validateCrossPlan as.length [] plan
      (f (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs)
        (freshOptPVals as (Tup.units as) 0)) with
  | true =>
    rw [ite_eq_left rfl]
    exact rewriteCrossPlan_callsOk
      (hf (PVal (CTOptV UnitV)) UnitV (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)
        (freshOptPVals as (Tup.units as) 0) (Tup.units as))
      as.length [] plan (fun _ hp => nomatch hp) hc
  | false =>
    rw [ite_eq_right Bool.false_ne_true]; exact hc

/-- `Func.crossOptOnce` preserves `Expr.callsOk` for any well-formed `f`. -/
public theorem Func.crossOptOnce_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.crossOptOnce f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  have hc' : ((denoteFunc (reifyFunc f)) UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits :=
    denote_toTFlat_callsOk (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
      as.length 0 (pushTup (Tup.units as) []) [] hc
  exact Func.crossWithPlan_callsOk _ (Func.wf_of_denote (reifyFunc f) rfl) hc'

/-- `Func.pathCondOpt` preserves `Expr.callsOk` for any well-formed `f`. -/
public theorem Func.pathCondOpt_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.pathCondOpt f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  delta Func.pathCondOpt
  cases hgrp : tflatHasGroup (reifyFunc f) with
  | true =>
    rw [ite_eq_left rfl]
    have hc' : ((denoteFunc (reifyFunc f)) UnitV (fun _ => Unit) (Tup.units as)).callsOk
        allowed exits :=
      denote_toTFlat_callsOk (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
        as.length 0 (pushTup (Tup.units as) []) [] hc
    exact Func.crossOptOnce_callsOk (Func.crossOptOnce_wf (denoteFunc (reifyFunc f)))
      (Func.crossOptOnce_callsOk (Func.wf_of_denote (reifyFunc f) rfl) hc')
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact Func.pathCondOptCore_callsOk hf hc

/-- `Func.pathCondOptWith` preserves `Expr.callsOk` for any well-formed `f`. -/
public theorem Func.pathCondOptWith_callsOk {allowed : List SigEntry} {exits : List Sym}
    (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.pathCondOptWith plans? f) UnitV (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  delta Func.pathCondOptWith
  cases plans? with
  | none => exact Func.pathCondOpt_callsOk hf hc
  | some ps =>
    dsimp only
    cases hgrp : tflatHasGroup (reifyFunc f) with
    | true =>
      rw [ite_eq_left rfl]
      have hc0 : ((denoteFunc (reifyFunc f)) UnitV (fun _ => Unit) (Tup.units as)).callsOk
          allowed exits :=
        denote_toTFlat_callsOk (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
          as.length 0 (pushTup (Tup.units as) []) [] hc
      have hwf0 : (denoteFunc (as := as) (reifyFunc f)).Wf := Func.wf_of_denote (reifyFunc f) rfl
      have hc1 := Func.crossWithPlan_callsOk ps.1 hwf0 hc0
      have hwf1 : (Func.crossWithPlan ps.1 (denoteFunc (as := as) (reifyFunc f))).Wf :=
        Func.crossWithPlan_wf ps.1 hwf0
      have hc2 : ((denoteFunc (as := as) (reifyFunc (Func.crossWithPlan ps.1
          (denoteFunc (as := as) (reifyFunc f))))) UnitV (fun _ => Unit) (Tup.units as)).callsOk
          allowed exits :=
        denote_toTFlat_callsOk (hwf1 K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
          as.length 0 (pushTup (Tup.units as) []) [] hc1
      exact Func.crossWithPlan_callsOk ps.2 (Func.wf_of_denote _ rfl) hc2
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      exact Func.pathCondOptCore_callsOk hf hc

namespace CondThreadOptImpl

/-! ### Part 3e.1: `PGoodOptCtx` bridge and `pcStep_opt_wp` -/

attribute [local instance] Val.inhabited

/-- Unwrap an optional `CTOptV Val` binding back to `Val` (using `default` only on dead `none`). -/
@[expose] public def unoptPVal {t : Ty} (a : PVal (CTOptV Val) t) : PVal Val t :=
  ⟨match a.out with | .imm c => .imm c | .var o => .var (o.getD default), a.info⟩

/-- Unwrap an `Arg (PVal (CTOptV Val)) t` back to `Arg (PVal Val) t`. -/
@[expose] public def unoptArg {t : Ty} : Arg (PVal (CTOptV Val)) t → Arg (PVal Val) t
  | .imm c => .imm c
  | .var p => .var (unoptPVal p)

/-- Unwrap a tuple of `Arg (PVal (CTOptV Val))` arguments. -/
private def unoptArgs :
    {ts : List Ty} → Tup (Arg (PVal (CTOptV Val))) ts → Tup (Arg (PVal Val)) ts
  | [], () => ()
  | _ :: _, (a, as) => (unoptArg a, unoptArgs as)

@[expose] public def unoptCtx (G : Ctx (PVal (CTOptV Val)) Val) : Ctx (PVal Val) Val :=
  G.map fun p => ⟨p.1, unoptPVal p.2.1, p.2.2⟩

private def unoptRelCtx (G : Ctx (PVal (CTOptV Val)) Val) :
    Ctx (PVal (CTOptV Val)) (PVal Val) :=
  G.map fun p => ⟨p.1, p.2.1, unoptPVal p.2.1⟩

private def extractRealVars : Ctx (PVal (CTOptV Val)) Val → Ctx (CTOptV Val) Val
  | [] => []
  | ⟨t, p, _⟩ :: G =>
    (match p.out with | .var (some v) => [⟨t, some v, v⟩] | _ => []) ++ extractRealVars G

private theorem extractRealVars_sound : (G : Ctx (PVal (CTOptV Val)) Val) →
    ∀ q ∈ extractRealVars G, q.2.1 = some q.2.2
  | [], _, hq => nomatch hq
  | ⟨t, p, _⟩ :: G, q, hq => by
    dsimp only [extractRealVars] at hq
    rcases List.mem_append.1 hq with h1 | h2
    · cases hp : p.out with
      | imm _ => rw [hp] at h1; cases h1
      | var ov =>
        cases ov with
        | none => rw [hp] at h1; cases h1
        | some v => rw [hp] at h1; rw [List.mem_singleton] at h1; subst h1; rfl
    · exact extractRealVars_sound G q h2

/-- Combined `PGood` invariant for `PVal (CTOptV Val)` forbidding `.var none`. -/
@[expose] public def PGoodOptCtx (ρ : PEnv) (next : Nat) (G : Ctx (PVal (CTOptV Val)) Val) :
    Prop :=
  PGoodCtx ρ next (unoptCtx G) ∧ ∀ p ∈ G, ∃ r : Arg Val p.1, toRealArg? p.2.1.out = some r

public theorem PGoodOptCtx.mono {ρ ρ' : PEnv} {b b' : Nat} (hb : b ≤ b')
    (hρ : ∀ k, k < b → ρ' k = ρ k) {G : Ctx (PVal (CTOptV Val)) Val}
    (h : PGoodOptCtx ρ b G) : PGoodOptCtx ρ' b' G :=
  ⟨h.1.mono hb hρ, h.2⟩

public theorem PGoodOptCtx.updTup {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val}
    (h : PGoodOptCtx ρ b G) {ts : List Ty} (xs : Tup Val ts) :
    PGoodOptCtx (PEnv.updTup ρ b xs) (b + ts.length) G :=
  ⟨h.1.updTup xs, h.2⟩

public theorem PGoodOptCtx.append_left {ρ : PEnv} {b : Nat} {H G : Ctx (PVal (CTOptV Val)) Val}
    (hH : PGoodOptCtx ρ b H) (hG : PGoodOptCtx ρ b G) : PGoodOptCtx ρ b (H ++ G) :=
  ⟨fun q hq => by
      dsimp only [unoptCtx] at hq; rw [List.map_append] at hq
      exact (List.mem_append.1 hq).elim (hH.1 _) (hG.1 _),
   fun q hq => (List.mem_append.1 hq).elim (hH.2 _) (hG.2 _)⟩

private theorem unoptPVal_fresh_opt {t : Ty} (v : Val t) (next : Nat) :
    unoptPVal (PVal.fresh (V := CTOptV Val) t (some v) next) = PVal.fresh t v next := by
  cases t <;> rfl

private theorem unoptCtx_freshOptPVals (G : Ctx (PVal (CTOptV Val)) Val) :
    {ts : List Ty} → (xs : Tup Val ts) → (next : Nat) →
    unoptCtx (Tup.zip (freshOptPVals ts xs next) xs ++ G) =
      Tup.zip (freshPVals ts xs next) xs ++ unoptCtx G
  | [], (), _ => rfl
  | t :: ts, (x, xs), next => by
    dsimp only [freshOptPVals, toOptTup, freshPVals, tupFreshWith, Tup.zip, unoptCtx]
    rw [List.cons_append, List.map_cons, unoptPVal_fresh_opt]
    exact congrArg (⟨t, PVal.fresh t x next, x⟩ :: ·) (unoptCtx_freshOptPVals G xs (next + 1))

private theorem freshOptPVals_toRealArg {b : Nat} :
    {ts : List Ty} → (xs : Tup Val ts) →
    ∀ q ∈ Tup.zip (freshOptPVals ts xs b) xs, ∃ r : Arg Val q.1, toRealArg? q.2.1.out = some r
  | [], (), _, hp => nomatch hp
  | t :: _, (x, xs), _, hp => by
    cases hp with
    | head => exact ⟨.var x, by cases t <;> rfl⟩
    | tail _ hm => exact freshOptPVals_toRealArg xs _ hm

public theorem PGoodOptCtx.freshOptPVals {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ b G) {ts : List Ty} (xs : Tup Val ts) :
    PGoodOptCtx (PEnv.updTup ρ b xs) (b + ts.length)
      (Tup.zip (freshOptPVals ts xs b) xs ++ G) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [unoptCtx_freshOptPVals]; exact hG.1.freshPVals xs
  · rcases List.mem_append.1 hq with h1 | h2
    · exact freshOptPVals_toRealArg xs q h1
    · exact hG.2 q h2

public theorem PGoodOptCtx.freshOne {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ b G) {t : Ty} (v : Val t) :
    PGoodOptCtx (PEnv.upd ρ b v) (b + 1) (⟨t, PVal.fresh t (some v) b, v⟩ :: G) := by
  refine ⟨?_, fun q hq => ?_⟩
  · dsimp only [unoptCtx]; rw [List.map_cons, unoptPVal_fresh_opt]
    exact hG.1.freshOne v
  · cases hq with
    | head => exact ⟨.var v, by cases t <;> rfl⟩
    | tail _ hm => exact hG.2 q hm

private theorem PGoodOptCtx.pRelG_extract {ρ : PEnv} {next : Nat}
    {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ next G) : PRelG (extractRealVars G) (unoptRelCtx G) := by
  have hr := hG.2
  clear hG
  induction G with
  | nil => intro _ hp; cases hp
  | cons hd G ih =>
    rcases hd with ⟨t, p, v⟩
    intro q hq
    cases hq with
    | head =>
      obtain ⟨r, hr0⟩ := hr _ List.mem_cons_self
      refine ⟨?_, rfl⟩
      cases hp : p.out with
      | imm c => dsimp only [unoptPVal]; rw [hp]; exact .imm c
      | var ov =>
        cases ov with
        | none => rw [hp] at hr0; cases hr0
        | some x =>
          dsimp only [unoptPVal]; rw [hp]
          refine .var ?_
          dsimp only [extractRealVars]; rw [hp]
          exact List.mem_append_left _ List.mem_cons_self
    | tail _ hq' =>
      have hp' := ih (fun p hp => hr p (.tail _ hp)) q hq'
      exact hp'.weaken fun _ hm => List.mem_append_right _ hm

private theorem trel_argRel_unopt_rel {G : Ctx (PVal (CTOptV Val)) Val} :
    {ts : List Ty} → {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} → {a₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) a₁ a₂ →
    TRel (ArgRel (unoptRelCtx G)) a₁ (unoptArgs a₁) ∧ TRel (ArgRel (unoptCtx G)) (unoptArgs a₁) a₂
  | [], (), (), .nil => ⟨.nil, .nil⟩
  | _ :: _, (_, _), (_, _), .cons ha has => by
    have ih := trel_argRel_unopt_rel has
    cases ha with
    | var hm =>
      exact ⟨.cons (.var (List.mem_map.2 ⟨_, hm, rfl⟩)) ih.1,
        .cons (.var (List.mem_map.2 ⟨_, hm, rfl⟩)) ih.2⟩
    | imm c => exact ⟨.cons (.imm c) ih.1, .cons (.imm c) ih.2⟩

public theorem argRel_pGoodOpt {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ b G) {t : Ty} {a₁ : Arg (PVal (CTOptV Val)) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) :
    ∃ ra : Arg Val t, toRealArg? (pOut a₁) = some ra ∧ ra.val = a₂.val ∧
      PGoodArg ρ b (unoptArg a₁) a₂.val := by
  have hga : ArgRel (unoptCtx G) t (unoptArg a₁) a₂ := by
    cases ha with
    | var hm => exact .var (List.mem_map.2 ⟨_, hm, rfl⟩)
    | imm c => exact .imm c
  have hpg := argRel_pGood hG.1 hga
  cases ha with
  | imm c => exact ⟨.imm c, rfl, rfl, hpg⟩
  | @var p _ hm =>
    obtain ⟨r, hr⟩ := hG.2 _ hm
    refine ⟨r, hr, ?_, hpg⟩
    cases hpo : p.out with
    | imm c =>
      rw [hpo] at hr; cases hr
      have h1 := hpg.1; dsimp only [unoptArg, pOut, unoptPVal] at h1; rw [hpo] at h1; exact h1
    | var ov =>
      cases ov with
      | none => rw [hpo] at hr; cases hr
      | some x =>
        rw [hpo] at hr; cases hr
        have h1 := hpg.1; dsimp only [unoptArg, pOut, unoptPVal] at h1; rw [hpo] at h1; exact h1

public theorem trel_pOut_opt_vals {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ b G) :
    {ts : List Ty} → {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} → {a₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) a₁ a₂ →
    ∃ r : Tup (Arg Val) ts, toRealArgs? (tupPOut a₁) = some r ∧ vals r = vals a₂
  | [], (), (), .nil => ⟨(), rfl, rfl⟩
  | _ :: _, (_, _), (_, _), .cons hx hxs => by
    obtain ⟨rx, hrx, hvx, _⟩ := argRel_pGoodOpt hG hx
    obtain ⟨rxs, hrxs, hvxs⟩ := trel_pOut_opt_vals hG hxs
    refine ⟨(rx, rxs), ?_, Prod.ext hvx hvxs⟩
    dsimp only [tupPOut, tupMapArg, toRealArgs?]
    rw [hrx, hrxs]; rfl

public theorem resolveBool?_opt_sound {ρ : PEnv} {b : Nat} {F : List BoolFact}
    (hF : FactsOk ρ b F) {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ b G)
    {a₁ : Arg (PVal (CTOptV Val)) .bool} {a₂ : Arg Val .bool} (ha : ArgRel G .bool a₁ a₂)
    {res : Bool} (hres : resolveBool? F a₁ = some res) : a₂.val = res := by
  have ha_u : ArgRel (unoptRelCtx G) .bool a₁ (unoptArg a₁) := by
    cases ha with
    | var hm => exact .var (List.mem_map.2 ⟨_, hm, rfl⟩)
    | imm c => exact .imm c
  obtain ⟨_, _, _, hga⟩ := argRel_pGoodOpt hG ha
  rw [pRelArg_resolveBool?_eq hG.pRelG_extract F ha_u] at hres
  exact resolveBool?_sound hF hga hres

public theorem trel_resolveBoolArgs_opt_vals {ρ : PEnv} {b : Nat} {F : List BoolFact}
    (hF : FactsOk ρ b F) {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ b G)
    {ts : List Ty} {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} {a₂ : Tup (Arg Val) ts}
    (ha : TRel (ArgRel G) a₁ a₂) :
    ∃ r : Tup (Arg Val) ts, tupPOutReal? (resolveBoolArgs F a₁) = some r ∧ vals r = vals a₂ := by
  have ⟨hua₁, hua₂⟩ := trel_argRel_unopt_rel ha
  have hrel := trel_resolveBoolArgs_rel hG.pRelG_extract F hua₁
  have hreal_ok : ∀ {ts'} {x₁ : Tup (Arg (CTOptV Val)) ts'} {x₂ : Tup (Arg Val) ts'},
      TRel (ArgRel (extractRealVars G)) x₁ x₂ →
      ∃ r : Tup (Arg Val) ts', toRealArgs? x₁ = some r ∧ vals r = vals x₂ := by
    intro ts' x₁ x₂ hx
    induction hx with
    | nil => exact ⟨(), rfl, rfl⟩
    | cons h _ ih =>
      obtain ⟨rs, hrs, hvs⟩ := ih
      cases h with
      | imm c => exact ⟨(.imm c, rs), by dsimp only [toRealArgs?, toRealArg?]; rw [hrs]; rfl,
          Prod.ext rfl hvs⟩
      | var hm =>
        have heq := extractRealVars_sound G _ hm
        dsimp only at heq
        refine ⟨(.var _, rs), ?_, Prod.ext rfl hvs⟩
        dsimp only [toRealArgs?, toRealArg?]; rw [heq, hrs]; rfl
  obtain ⟨r, hr, hvals⟩ := hreal_ok hrel
  rw [← tupPOutReal?_eq_toRealArgs?_tupPOut] at hr
  exact ⟨r, hr, hvals.trans (trel_resolveBoolArgs_vals hF hG.1 hua₂)⟩

private theorem unoptPVal_toPVal {t : Ty} (a : Arg (PVal (CTOptV Val)) t) :
    unoptPVal (toPVal a) = toPVal (unoptArg a) := by
  cases a with | imm _ => rfl | var _ => rfl

public theorem PGoodOptCtx.toPVals_resolveBoolArgs {ρ : PEnv} {b : Nat} {F : List BoolFact}
    (hF : FactsOk ρ b F) {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ b G) :
    {ts : List Ty} → {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} → {a₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) a₁ a₂ →
    PGoodOptCtx ρ b (Tup.zip (toPVals (resolveBoolArgs F a₁)) (vals a₂))
  | [], (), (), .nil => And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)
  | t :: _, (x₁, _), (x₂, _), .cons hx hxs => by
    have ih := PGoodOptCtx.toPVals_resolveBoolArgs hF hG hxs
    cases t with
    | bool =>
      dsimp only [resolveBoolArgs, toPVals, vals]
      cases hres : resolveBool? F x₁ with
      | some bv =>
        dsimp only [resolveBoolArg]
        rw [hres]
        have hbv := resolveBool?_opt_sound hF hG hx hres
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · cases hq with
          | head => exact ⟨hbv.symm, PInfoOk.empty _⟩
          | tail _ hm => exact ih.1 _ hm
        · cases hq with
          | head => exact ⟨.imm bv, rfl⟩
          | tail _ hm => exact ih.2 _ hm
      | none =>
        dsimp only [resolveBoolArg]
        rw [hres]
        obtain ⟨rx, hrx, _, hpg⟩ := argRel_pGoodOpt hG hx
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · cases hq with
          | head => dsimp only; rw [unoptPVal_toPVal]; exact hpg.toPVal
          | tail _ hm => exact ih.1 _ hm
        · cases hq with
          | head => cases x₁ <;> exact ⟨rx, hrx⟩
          | tail _ hm => exact ih.2 _ hm
    | bits _ | float _ | pair _ _ =>
      dsimp only [resolveBoolArgs, toPVals, vals]
      obtain ⟨rx, hrx, _, hpg⟩ := argRel_pGoodOpt hG hx
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · cases hq with
        | head => dsimp only; rw [unoptPVal_toPVal]; exact hpg.toPVal
        | tail _ hm => exact ih.1 _ hm
      · cases hq with
        | head => cases x₁ <;> exact ⟨rx, hrx⟩
        | tail _ hm => exact ih.2 _ hm

private theorem pRelVal_extract_toReal {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val} :
    {ts : List Ty} → {r₁ : Tup (PVal (CTOptV Val)) ts} → {r₂ : Tup (PVal Val) ts} →
    TRel (fun _ => PRelVal (extractRealVars G)) r₁ r₂ →
    {ys : Tup Val ts} → (∀ q ∈ Tup.zip r₂ ys, PGood ρ b q.2.1 q.2.2) →
    PGoodCtx ρ b (unoptCtx (Tup.zip r₁ ys)) ∧
    ∀ q ∈ Tup.zip r₁ ys, ∃ r : Arg Val q.1, toRealArg? q.2.1.out = some r
  | [], (), (), .nil, (), _ => And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)
  | _ :: _, (p₁, _), (p₂, _), .cons hp hps, (y, ys), hy => by
    have ih := pRelVal_extract_toReal hps (fun _ hm => hy _ (.tail _ hm))
    have hpy := hy _ List.mem_cons_self
    obtain ⟨ho, hi⟩ := hp
    rcases argRel_cases ho with ⟨_, _, h1, h2, hm⟩ | ⟨c, h1, h2⟩
    · have heq := extractRealVars_sound G _ hm
      dsimp only at heq
      have hunopt : unoptPVal p₁ = p₂ := by
        cases p₁; cases p₂; dsimp only [unoptPVal] at h1 h2 hi ⊢
        rw [h1, heq, h2, hi]; rfl
      have hreal : ∃ r : Arg Val _, toRealArg? p₁.out = some r :=
        ⟨.var _, by rw [h1, heq]; rfl⟩
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · cases hq with
        | head => dsimp only; rw [hunopt]; exact hpy
        | tail _ hq' => exact ih.1 _ hq'
      · cases hq with
        | head => exact hreal
        | tail _ hq' => exact ih.2 _ hq'
    · have hunopt : unoptPVal p₁ = p₂ := by
        cases p₁; cases p₂; dsimp only [unoptPVal] at h1 h2 hi ⊢
        rw [h1, h2, hi]
      have hreal : ∃ r : Arg Val _, toRealArg? p₁.out = some r := ⟨.imm c, by rw [h1]; rfl⟩
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · cases hq with
        | head => dsimp only; rw [hunopt]; exact hpy
        | tail _ hq' => exact ih.1 _ hq'
      · cases hq with
        | head => exact hreal
        | tail _ hq' => exact ih.2 _ hq'

private theorem toRealOp?_of_extract {G : Ctx (PVal (CTOptV Val)) Val} {ts : List Ty}
    {op₁ : Op (CTOptV Val) ts} {op₂ : Op Val ts} (hop : OpRel (extractRealVars G) op₁ op₂) :
    toRealOp? op₁ = some op₂ := by
  cases hop with
  | mk code hargs =>
    have aux : {sig : List Ty} → {a₁ : Tup (Arg (CTOptV Val)) sig} → {a₂ : Tup (Arg Val) sig} →
        TRel (ArgRel (extractRealVars G)) a₁ a₂ → toRealArgs? a₁ = some a₂ := by
      intro sig a₁ a₂ ha
      induction ha with
      | nil => rfl
      | cons h _ ih =>
        cases h with
        | imm c => dsimp only [toRealArgs?, toRealArg?]; rw [ih]; rfl
        | var hm =>
          have heq := extractRealVars_sound G _ hm
          dsimp only at heq
          dsimp only [toRealArgs?, toRealArg?]
          rw [heq, ih]; rfl
    dsimp only [toRealOp?]
    rw [aux hargs]; rfl

private theorem toOptTup_zip_eq : {ts : List Ty} → (ys : Tup Val ts) →
    ∀ q ∈ Tup.zip (toOptTup ys) ys, q.2.1 = some q.2.2
  | [], (), _, h => nomatch h
  | _ :: _, (_, ys), _, h => by
    cases h with
    | head => rfl
    | tail _ hm => exact toOptTup_zip_eq ys _ hm

public theorem pcStep_opt_wp {ρ : PEnv} {next : Nat} {F : List BoolFact}
    {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ next G) (hF : FactsOk ρ next F)
    {sig ts : List Ty} {code : OpCode sig ts}
    {a₁ : Tup (Arg (PVal (CTOptV Val))) sig} {a₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) a₁ a₂)
    {post : Tup Val ts → Prop} (hw : Op.wp ⟨code, a₂⟩ post) :
    match pcStepAux code a₁ F next with
    | .elim res => ∃ ys, post ys ∧ PGoodOptCtx ρ next (Tup.zip res ys ++ G)
    | .emit op' wrap => ∃ rop', toRealOp? op' = some rop' ∧
        Op.wp rop' fun ys => post ys ∧
          PGoodOptCtx (PEnv.updTup ρ next ys) (next + ts.length)
            (Tup.zip (wrap (toOptTup ys)) ys ++ G) := by
  have ⟨hua₁, hua₂⟩ := trel_argRel_unopt_rel hargs
  have hrel := pcStep_rel hG.pRelG_extract F next code hua₁
  have hwp := pcStep_wp hG.1 hF hua₂ hw
  generalize pcStepAux code a₁ F next = st₁ at hrel ⊢
  generalize pcStepAux code (unoptArgs a₁) F next = st₂ at hrel hwp
  cases hrel with
  | elim hr =>
    rcases hwp with ⟨ys, hpost, hG₂⟩
    have hsplit : ∀ q ∈ Tup.zip _ ys, PGood ρ next q.2.1 q.2.2 := fun q hq =>
      hG₂ q (List.mem_append_left _ hq)
    obtain ⟨hctx, hreal⟩ := pRelVal_extract_toReal hr hsplit
    refine ⟨ys, hpost, ⟨fun q hq => ?_, fun q hq => ?_⟩⟩
    · dsimp only [unoptCtx] at hq
      rw [List.map_append] at hq
      exact (List.mem_append.1 hq).elim (hctx _) (hG.1 _)
    · exact (List.mem_append.1 hq).elim (hreal _) (hG.2 _)
  | emit hop' hw' =>
    refine ⟨_, toRealOp?_of_extract hop', Op.wp_mono (fun ys ⟨hpost, hG₂⟩ => ?_) hwp⟩
    have hw_ys := hw' (toOptTup ys) ys
    have hex : ∀ q ∈ Tup.zip (toOptTup ys) ys ++ extractRealVars G, q.2.1 = some q.2.2 := by
      intro q hq
      rcases List.mem_append.1 hq with h1 | h2
      · exact toOptTup_zip_eq ys q h1
      · exact extractRealVars_sound G _ h2
    have hsplit :
        ∀ q ∈ Tup.zip _ ys, PGood (PEnv.updTup ρ next ys) (next + ts.length) q.2.1 q.2.2 :=
      fun q hq => hG₂ q (List.mem_append_left _ hq)
    have hr_unopt : ∀ {ts'} {r₁ : Tup (PVal (CTOptV Val)) ts'} {r₂ : Tup (PVal Val) ts'},
        TRel (fun _ => PRelVal (Tup.zip (toOptTup ys) ys ++ extractRealVars G)) r₁ r₂ →
        ∀ {zs : Tup Val ts'}, (∀ q ∈ Tup.zip r₂ zs,
          PGood (PEnv.updTup ρ next ys) (next + ts.length) q.2.1 q.2.2) →
        PGoodCtx (PEnv.updTup ρ next ys) (next + ts.length) (unoptCtx (Tup.zip r₁ zs)) ∧
        ∀ q ∈ Tup.zip r₁ zs, ∃ r : Arg Val q.1, toRealArg? q.2.1.out = some r := by
      intro ts' r₁ r₂ hr zs hz
      induction hr with
      | nil => exact And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)
      | @cons t _ p₁ p₂ _ _ hp _ ih =>
        rcases zs with ⟨z, zs⟩
        have ih' := ih (fun _ hm => hz _ (.tail _ hm))
        have hpe := hz _ List.mem_cons_self
        obtain ⟨ho, hi⟩ := hp
        rcases argRel_cases ho with ⟨_, _, h1, h2, hm⟩ | ⟨c, h1, h2⟩
        · have he := hex _ hm; dsimp only at he
          have hun : unoptPVal p₁ = p₂ := by
            cases p₁; cases p₂; dsimp only [unoptPVal] at h1 h2 hi ⊢
            rw [h1, he, h2, hi]; rfl
          have hr_a : ∃ r : Arg Val t, toRealArg? p₁.out = some r := ⟨.var _, by rw [h1, he]; rfl⟩
          exact ⟨fun q hq => by
              cases hq with
              | head => dsimp only; rw [hun]; exact hpe
              | tail _ hm => exact ih'.1 _ hm,
            fun q hq => by
              cases hq with | head => exact hr_a | tail _ hm => exact ih'.2 _ hm⟩
        · have hun : unoptPVal p₁ = p₂ := by
            cases p₁; cases p₂; dsimp only [unoptPVal] at h1 h2 hi ⊢
            rw [h1, h2, hi]
          have hr_a : ∃ r : Arg Val t, toRealArg? p₁.out = some r := ⟨.imm c, by rw [h1]; rfl⟩
          exact ⟨fun q hq => by
              cases hq with
              | head => dsimp only; rw [hun]; exact hpe
              | tail _ hm => exact ih'.1 _ hm,
            fun q hq => by
              cases hq with | head => exact hr_a | tail _ hm => exact ih'.2 _ hm⟩
    obtain ⟨hctx, hreal⟩ := hr_unopt hw_ys hsplit
    refine ⟨hpost, ⟨fun q hq => ?_, fun q hq => ?_⟩⟩
    · dsimp only [unoptCtx] at hq; rw [List.map_append] at hq
      exact (List.mem_append.1 hq).elim (hctx _) ((hG.1.updTup ys) _)
    · exact (List.mem_append.1 hq).elim (hreal _) (hG.2 _)

private theorem pValShapeEq_unoptArg {t : Ty} (a : Arg (PVal (CTOptV Val)) t) :
    PValShapeEq (toPVal a) (toPVal (unoptArg a)) := by
  cases a with
  | imm c => exact ⟨rfl, rfl⟩
  | var p =>
    refine ⟨rfl, ?_⟩
    dsimp only [toPVal, unoptArg, unoptPVal]
    cases p.out <;> first | exact trivial | exact rfl

private theorem trel_toPVals_unoptArgs_shape :
    {ts : List Ty} → (a : Tup (Arg (PVal (CTOptV Val))) ts) →
    TRel (fun _ => PValShapeEq) (toPVals a) (toPVals (unoptArgs a))
  | [], () => .nil
  | _ :: _, (x, xs) => .cons (pValShapeEq_unoptArg x) (trel_toPVals_unoptArgs_shape xs)

private theorem pGoodArgs_unopt_resolveBoolArgs {ρ : PEnv} {b : Nat} {F : List BoolFact}
    (hF : FactsOk ρ b F) {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ b G) :
    {ts : List Ty} → {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} → {a₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) a₁ a₂ →
    PGoodArgs ρ b (unoptArgs (resolveBoolArgs F a₁)) (vals a₂)
  | [], (), (), .nil => trivial
  | t :: _, (x₁, _), (x₂, _), .cons hx hxs => by
    have ih := pGoodArgs_unopt_resolveBoolArgs hF hG hxs
    cases t with
    | bool =>
      dsimp only [resolveBoolArgs, unoptArgs, vals]
      refine ⟨?_, ih⟩
      dsimp only [resolveBoolArg]
      cases hres : resolveBool? F x₁ with
      | some bv =>
        exact ⟨(resolveBool?_opt_sound hF hG hx hres).symm, PInfoOk.empty _⟩
      | none =>
        obtain ⟨_, _, _, hpg⟩ := argRel_pGoodOpt hG hx
        exact hpg
    | bits _ | float _ | pair _ _ =>
      obtain ⟨_, _, _, hpg⟩ := argRel_pGoodOpt hG hx
      exact ⟨hpg, ih⟩

/-- Soundness of `factsImpliedAtJump` on `PVal (CTOptV Val)` under `PGoodOptCtx`. -/
public theorem factsImpliedAtJump_opt_sound {ρ : PEnv} {baseD next : Nat}
    {F : List BoolFact} (hF : FactsOk ρ next F)
    {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ next G)
    {ts : List Ty} {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} {a₂ : Tup (Arg Val) ts}
    (hargs : TRel (ArgRel G) a₁ a₂) {reqFacts : List BoolFact}
    (himp : factsImpliedAtJump baseD F (resolveBoolArgs F a₁) reqFacts = true) :
    FactsOk (PEnv.updTup ρ baseD (vals a₂)) (baseD + ts.length) reqFacts := by
  have himp' : factsImpliedAtJump baseD F (unoptArgs (resolveBoolArgs F a₁)) reqFacts = true := by
    rw [← factsImpliedAtJump_shape_eq baseD F (trel_toPVals_unoptArgs_shape (resolveBoolArgs F a₁))]
    exact himp
  exact factsImpliedAtJump_sound hF (pGoodArgs_unopt_resolveBoolArgs hF hG hargs) himp'

end CondThreadOptImpl

end LeanQbe.T
