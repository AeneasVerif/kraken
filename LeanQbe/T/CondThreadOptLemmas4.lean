module

public import LeanQbe.T.CondThreadOptLemmas3
import LeanQbe.T.PassEnvKit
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

private theorem rewriteCrossTail_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    {e₁ : Expr (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs}
    {e₂ : Expr UnitV (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ next F, e₂.callsOk allowed exits → (rewriteCrossTail next F e₁).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | @let_ _ _ ts op₁ _ _ _ _ _ ih =>
    intro next F hc
    rw [rewriteCrossTail_let]; dsimp only [pcStep]
    cases pcStepAux op₁.code op₁.args F next with
    | elim res => exact ih res (Tup.units ts) next F hc
    | emit op' _ =>
      dsimp only
      cases toRealOp? op' with
      | none => trivial
      | some _ => exact ih _ (Tup.units ts) (next + ts.length) F hc
  | roAddr _ _ ih | fnAddr _ _ ih => intro next F hc; exact ih _ () (next + 1) F hc
  | load _ _ _ ih =>
    intro next F hc; rw [rewriteCrossTail_load]
    cases toRealArg? _ with | none => trivial | some _ => exact ih _ () (next + 1) F hc
  | store _ _ _ ih =>
    intro next F hc; rw [rewriteCrossTail_store]
    cases toRealArg? _ <;> cases toRealArg? _ <;> first | trivial | exact ih next F hc
  | call _ _ _ ih =>
    intro next F ⟨hf, hc⟩; rw [rewriteCrossTail_call]
    cases toRealArgs? _ with
    | none => trivial
    | some _ => exact ⟨hf, ih _ (Tup.units _) (next + _) F hc⟩
  | callTable _ _ _ _ ih =>
    intro next F ⟨hf, hc⟩; rw [rewriteCrossTail_callTable]
    cases toRealArg? _ <;> cases toRealArgs? _ <;>
      first | trivial | exact ⟨hf, ih _ (Tup.units _) (next + _) F hc⟩
  | callInd _ _ _ ih =>
    intro next F hc; rw [rewriteCrossTail_callInd]
    cases toRealArg? _ <;> cases toRealArgs? _ <;>
      first | trivial | exact ih _ (Tup.units _) (next + _) F hc
  | jnz _ _ _ iht ihe =>
    intro next F ⟨ht, he⟩; rw [rewriteCrossTail_jnz]
    cases resolveBool? F _ with
    | some bv => cases bv with | false => exact ihe next F he | true => exact iht next F ht
    | none =>
      cases toRealArg? _ with | none => trivial | some _ => exact ⟨iht next _ ht, ihe next _ he⟩
  | @jump _ _ _ l₁ _ _ _ _ _ =>
    intro _ _ _; dsimp only [rewriteCrossTail]
    cases l₁.target.out <;> cases tupPOutReal? _ <;> trivial
  | ret _ => intro _ _ _; dsimp only [rewriteCrossTail]; cases tupPOutReal? _ <;> trivial
  | exit _ _ =>
    intro _ _ hc; dsimp only [rewriteCrossTail]
    cases tupPOutReal? _ <;> first | trivial | exact hc
  | hlt | group _ _ _ _ | stackalloc _ _ _ _ _ _ => intro _ _ _; trivial

private theorem rewriteCrossTailB_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty}
    {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    (next : Nat) (F : List BoolFact) {sig : List (List Ty)}
    {bs₁ : Blocks (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs sig}
    {bs₂ : Blocks UnitV (fun _ => Unit) rs sig}
    (hwfB : WfB G D bs₁ bs₂) (hc : bs₂.callsOk allowed exits) :
    (rewriteCrossTailB next F bs₁).callsOk allowed exits := by
  induction sig with
  | nil => cases bs₁; trivial
  | cons _ _ ih =>
    cases bs₁; cases bs₂; obtain ⟨hb, hbs⟩ := hwfB.cons_inv
    exact ⟨rewriteCrossTail_callsOk (hb _ _) (next + _) F hc.1, ih hbs hc.2⟩

private theorem rewriteCrossInlineHead_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (fuel : Nat) :
    ∀ {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)}
      {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
      {e₁ : Expr (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs}
      {e₂ : Expr UnitV (fun _ => Unit) rs},
    Wf G D e₁ e₂ → ∀ next F, e₂.callsOk allowed exits →
    (rewriteCrossInlineHead fuel next F e₁).callsOk allowed exits := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _; trivial
  | succ fuel ih =>
    intro _ _ _ _ hwf next F hc
    cases hwf with
    | @let_ _ _ ts op₁ _ _ _ _ hk =>
      dsimp only [rewriteCrossInlineHead, pcStep]
      cases pcStepAux op₁.code op₁.args F next with
      | elim res => exact ih (hk res (Tup.units ts)) next F hc
      | emit op' _ =>
        dsimp only
        cases toRealOp? op' with
        | none => trivial
        | some _ => exact ih (hk _ (Tup.units ts)) (next + ts.length) F hc
    | @group _ _ innerSig _ _ _ _ hb hk =>
      exact ⟨rewriteCrossTailB_callsOk next F (hb _ (Tup.units innerSig)) hc.1,
        ih (hk _ (Tup.units innerSig)) next F hc.2⟩
    | jnz _ ht he =>
      dsimp only [rewriteCrossInlineHead]
      cases resolveBool? F _ with
      | some bv =>
        cases bv with
        | true => exact rewriteCrossTail_callsOk ht next F hc.1
        | false => exact rewriteCrossTail_callsOk he next F hc.2
      | none => trivial
    | _ => trivial

private theorem attachCrossInlines_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {G : Ctx (PVal (CTOptV UnitV)) (fun _ => Unit)}
    {D : Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)}
    (blkInl : List Bool) {sig : List (List Ty)}
    (bs₁ : Blocks (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs sig)
    (bs₂ : Blocks UnitV (fun _ => Unit) rs sig)
    (hwfB : WfB G D bs₁ bs₂) (hc : bs₂.callsOk allowed exits)
    (ls : Tup (CrossLabel UnitV (fun _ => Unit) rs) sig)
    (hls : CrossCallsOkD allowed exits (Tup.zip ls (Tup.units sig))) :
    CrossCallsOkD allowed exits (Tup.zip (attachCrossInlines blkInl bs₁ ls) (Tup.units sig)) := by
  induction sig generalizing blkInl with
  | nil => cases bs₁; cases bs₂; cases ls; intro _ hp; nomatch hp
  | cons _ _ ih =>
    cases bs₁ with | cons b₁ bs₁ =>
    cases bs₂ with | cons _ bs₂ =>
    obtain ⟨hb, hbs⟩ := hwfB.cons_inv
    rcases ls with ⟨l, ls⟩
    have hl0 := hls _ List.mem_cons_self
    have hls' : CrossCallsOkD allowed exits (Tup.zip ls (Tup.units _)) :=
      fun _ hm => hls _ (.tail _ hm)
    cases blkInl with
    | nil =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact hl0
      · exact ih [] bs₁ bs₂ hbs hc.2 ls hls' p hp'
    | cons inl inls =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · intro F next a e_out he
        cases inl with
        | false => exact hl0 F next a e_out he
        | true =>
          change (tryMakeCrossInline true b₁ l).inline? F next a = some e_out at he
          dsimp only [tryMakeCrossInline] at he
          rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at he; dsimp only at he
          cases hval : validateCrossInlineHead 16 next (F.filter (boolFactScoped next)) (b₁ a) with
          | false => rw [hval, ite_eq_right Bool.false_ne_true] at he; cases he
          | true =>
            rw [hval, ite_eq_left rfl] at he; cases he
            exact rewriteCrossInlineHead_callsOk 16 (hb a (Tup.units _)) next _ hc.1
      · exact ih inls bs₁ bs₂ hbs hc.2 ls hls' p hp'

private theorem mkCrossHltBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (sig : List (List Ty)) :
    (mkCrossHltBlocks (V := UnitV) (L := fun _ => Unit) (rs := rs) sig).callsOk allowed exits := by
  induction sig with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

private theorem rewriteCrossPlanB_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (next : Nat) (bfs : List (List BoolFact))
    (pbs : CrossPlanB) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) rs sig)
    (h : ∀ {ts} (i : Member ts sig) pb fs,
      (rewriteCrossPlan (next + ts.length) fs pb
        (bs.get i (freshOptPVals ts (Tup.units ts) next))).callsOk allowed exits) :
    (rewriteCrossPlanB next bfs pbs bs).callsOk allowed exits := by
  induction sig generalizing bfs pbs with
  | nil => cases bs; cases pbs <;> trivial
  | cons _ _ ih =>
    cases bs
    cases pbs with
    | nil => exact mkCrossHltBlocks_callsOk _
    | cons pb pbs =>
      exact ⟨h .here pb (bfs.headD []), ih bfs.tail pbs _ fun i => h (.there i)⟩

private theorem buildCrossTargets_callsOkD {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (next : Nat) (bfs : List (List BoolFact)) (sig : List (List Ty)) :
    CrossCallsOkD allowed exits
      (Tup.zip (buildCrossTargets (V := UnitV) (rs := rs) next bfs (Tup.units sig))
        (Tup.units sig)) := by
  induction sig generalizing bfs with
  | nil => intro _ hp; nomatch hp
  | cons _ sig' ih =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · intro _ _ _ _ he; cases he
    · exact ih bfs.tail p hp'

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
  | @let_ _ _ ts op₁ _ _ _ _ _ ih =>
    intro next F p hD hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_let]; dsimp only [pcStep]
      cases pcStepAux op₁.code op₁.args F next with
      | elim res => exact ih res (Tup.units ts) next F pk hD hc
      | emit op' _ =>
        dsimp only
        cases toRealOp? op' with
        | none => trivial
        | some _ => exact ih _ (Tup.units ts) (next + ts.length) F pk hD hc
    | _ => trivial
  | roAddr _ _ ih | fnAddr _ _ ih =>
    intro next F p hD hc
    cases p with | node1 pk => exact ih _ () (next + 1) F pk hD hc | _ => trivial
  | load _ _ _ ih =>
    intro next F p hD hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_load]
      cases toRealArg? _ with | none => trivial | some _ => exact ih _ () (next + 1) F pk hD hc
    | _ => trivial
  | store _ _ _ ih =>
    intro next F p hD hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_store]
      cases toRealArg? _ <;> cases toRealArg? _ <;> first | trivial | exact ih next F pk hD hc
    | _ => trivial
  | call _ _ _ ih =>
    intro next F p hD ⟨hf, hc⟩
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_call]
      cases toRealArgs? _ with
      | none => trivial
      | some _ => exact ⟨hf, ih _ (Tup.units _) (next + _) F pk hD hc⟩
    | _ => trivial
  | callTable _ _ _ _ ih =>
    intro next F p hD ⟨hf, hc⟩
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_callTable]
      cases toRealArg? _ <;> cases toRealArgs? _ <;>
        first | trivial | exact ⟨hf, ih _ (Tup.units _) (next + _) F pk hD hc⟩
    | _ => trivial
  | callInd _ _ _ ih =>
    intro next F p hD hc
    cases p with
    | node1 pk =>
      rw [rewriteCrossPlan_callInd]
      cases toRealArg? _ <;> cases toRealArgs? _ <;>
        first | trivial | exact ih _ (Tup.units _) (next + _) F pk hD hc
    | _ => trivial
  | @stackalloc _ _ _ _ ts _ _ _ _ _ _ ihb ihk =>
    intro next F p hD ⟨hb, hk⟩
    cases p with
    | node2 pb pk =>
      rw [rewriteCrossPlan_stackalloc]
      have hDb : CrossCallsOkD allowed exits
          ([⟨ts, (⟨⟨some (), next, []⟩, fun _ _ _ => none⟩ :
              CrossLabel UnitV (fun _ => Unit) rs ts), ()⟩] :
            Ctx (CrossLabel UnitV (fun _ => Unit) rs) (fun _ => Unit)) :=
        fun q hq _ _ _ _ he => by rcases List.mem_singleton.1 hq with rfl; cases he
      exact ⟨ihb _ () _ () (next + 1) F pb hDb hb,
        ihk _ (Tup.units ts) (next + ts.length) F pk hD hk⟩
    | _ => trivial
  | jnz _ _ _ iht ihe =>
    intro next F p hD ⟨hct, hce⟩
    cases p with
    | node2 pt pe =>
      rw [rewriteCrossPlan_jnz]
      cases resolveBool? F _ with
      | some bv =>
        cases bv with | false => exact ihe next F pe hD hce | true => exact iht next F pt hD hct
      | none =>
        cases toRealArg? _ with
        | none => trivial
        | some _ => exact ⟨iht next _ pt hD hct, ihe next _ pe hD hce⟩
    | _ => trivial
  | @jump _ _ _ l₁ _ _ _ hj _ =>
    intro next F p hD _
    cases p with
    | jump tryInl =>
      rw [rewriteCrossPlan_jump]
      cases tryInl
      · dsimp only; cases l₁.target.out <;> cases tupPOutReal? _ <;> trivial
      · dsimp only
        cases he : l₁.inline? F next _ with
        | none => dsimp only; cases l₁.target.out <;> cases tupPOutReal? _ <;> trivial
        | some e_out => exact hD _ hj F next _ e_out he
    | _ => trivial
  | ret _ =>
    intro _ F p _ _
    cases p with
    | leaf => rw [rewriteCrossPlan_ret]; cases tupPOutReal? _ <;> trivial
    | _ => trivial
  | exit _ _ =>
    intro _ F p _ hc
    cases p with
    | leaf => rw [rewriteCrossPlan_exit]; cases tupPOutReal? _ <;> first | trivial | exact hc
    | _ => trivial
  | hlt => intro _ _ p _ _; cases p <;> trivial
  | @group _ D sig b₁ b₂ _ _ hb _ ihb ihk =>
    intro next F p hD ⟨hcb, hck⟩
    cases p with
    | group blkFacts blkInl pbs pk =>
      rw [rewriteCrossPlan_group]
      let lsNo := buildCrossTargets (V := UnitV) (rs := rs) next blkFacts (Tup.units sig)
      have hNo : CrossCallsOkD allowed exits (Tup.zip lsNo (Tup.units sig)) :=
        buildCrossTargets_callsOkD next blkFacts sig
      let lsBody := attachCrossInlines blkInl (b₁ lsNo) lsNo
      have hD_body : CrossCallsOkD allowed exits (Tup.zip lsBody (Tup.units sig) ++ D) :=
        (attachCrossInlines_callsOk blkInl (b₁ lsNo) (b₂ (Tup.units sig))
          (hb lsNo (Tup.units sig)) hcb lsNo hNo).append hD
      exact ⟨rewriteCrossPlanB_callsOk next blkFacts pbs (b₁ lsBody) (fun i pb fs =>
          ihb lsBody (Tup.units sig) i _ (Tup.units _) (next + _) fs pb hD_body
            (Blocks.callsOk_get hcb i)),
        ihk lsBody (Tup.units sig) next F pk hD_body hck⟩
    | _ => trivial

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
    ((Func.crossOptOnce f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits :=
  Func.crossWithPlan_callsOk _ (Func.wf_of_denote (reifyFunc f) rfl)
    (denote_toTFlat_callsOk (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
      as.length 0 (pushTup (Tup.units as) []) [] hc)

/-- `Func.pathCondOpt` preserves `Expr.callsOk` for any well-formed `f`. -/
public theorem Func.pathCondOpt_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.pathCondOpt f) UnitV (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  delta Func.pathCondOpt
  cases tflatHasGroup (reifyFunc f) with
  | true =>
    rw [ite_eq_left rfl]
    exact Func.crossOptOnce_callsOk (Func.crossOptOnce_wf (denoteFunc (reifyFunc f)))
      (Func.crossOptOnce_callsOk (Func.wf_of_denote (reifyFunc f) rfl)
        (denote_toTFlat_callsOk (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
          as.length 0 (pushTup (Tup.units as) []) [] hc))
  | false =>
    rw [ite_eq_right Bool.false_ne_true]; exact Func.pathCondOptCore_callsOk hf hc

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
    cases tflatHasGroup (reifyFunc f) with
    | true =>
      rw [ite_eq_left rfl]
      have hwf0 : (denoteFunc (as := as) (reifyFunc f)).Wf := Func.wf_of_denote (reifyFunc f) rfl
      have hc1 := Func.crossWithPlan_callsOk ps.1 hwf0
        (denote_toTFlat_callsOk (hf K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
          as.length 0 (pushTup (Tup.units as) []) [] hc)
      have hwf1 := Func.crossWithPlan_wf ps.1 hwf0
      exact Func.crossWithPlan_callsOk ps.2 (Func.wf_of_denote _ rfl)
        (denote_toTFlat_callsOk (hwf1 K UnitV KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
          as.length 0 (pushTup (Tup.units as) []) [] hc1)
    | false =>
      rw [ite_eq_right Bool.false_ne_true]; exact Func.pathCondOptCore_callsOk hf hc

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

private theorem extractRealVars_sound (G : Ctx (PVal (CTOptV Val)) Val) :
    ∀ q ∈ extractRealVars G, q.2.1 = some q.2.2 := by
  induction G with
  | nil => intro _ hq; nomatch hq
  | cons hd G ih =>
    rcases hd with ⟨t, p, _⟩
    intro q hq
    rcases List.mem_append.1 hq with h1 | h2
    · cases hp : p.out with
      | imm _ => rw [hp] at h1; cases h1
      | var ov =>
        cases ov with
        | none => rw [hp] at h1; cases h1
        | some v => rw [hp] at h1; rw [List.mem_singleton] at h1; subst h1; rfl
    · exact ih q h2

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

private theorem unoptCtx_freshOptPVals (G : Ctx (PVal (CTOptV Val)) Val) {ts : List Ty}
    (xs : Tup Val ts) (next : Nat) :
    unoptCtx (Tup.zip (freshOptPVals ts xs next) xs ++ G) =
      Tup.zip (freshPVals ts xs next) xs ++ unoptCtx G := by
  induction ts generalizing next with
  | nil => cases xs; rfl
  | cons t _ ih =>
    rcases xs with ⟨x, xs⟩
    dsimp only [freshOptPVals, toOptTup, freshPVals, tupFreshWith, Tup.zip, unoptCtx]
    rw [List.cons_append, List.map_cons, unoptPVal_fresh_opt]
    exact congrArg (⟨t, PVal.fresh t x next, x⟩ :: ·) (ih xs (next + 1))

private theorem freshOptPVals_toRealArg {b : Nat} {ts : List Ty} (xs : Tup Val ts) :
    ∀ q ∈ Tup.zip (freshOptPVals ts xs b) xs, ∃ r : Arg Val q.1, toRealArg? q.2.1.out = some r := by
  induction ts generalizing b with
  | nil => intro _ hp; nomatch hp
  | cons t _ ih =>
    rcases xs with ⟨x, xs⟩
    intro q hp; rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨.var x, by cases t <;> rfl⟩
    · exact ih xs q hm

public theorem PGoodOptCtx.freshOptPVals {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ b G) {ts : List Ty} (xs : Tup Val ts) :
    PGoodOptCtx (PEnv.updTup ρ b xs) (b + ts.length)
      (Tup.zip (freshOptPVals ts xs b) xs ++ G) :=
  ⟨by rw [unoptCtx_freshOptPVals]; exact hG.1.freshPVals xs,
   fun q hq => (List.mem_append.1 hq).elim (freshOptPVals_toRealArg xs q) (hG.2 q)⟩

public theorem PGoodOptCtx.freshOne {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ b G) {t : Ty} (v : Val t) :
    PGoodOptCtx (PEnv.upd ρ b v) (b + 1) (⟨t, PVal.fresh t (some v) b, v⟩ :: G) :=
  ⟨by dsimp only [unoptCtx]; rw [List.map_cons, unoptPVal_fresh_opt]; exact hG.1.freshOne v,
   fun q hq => by
     rcases List.mem_cons.mp hq with rfl | hm
     · exact ⟨.var v, by cases t <;> rfl⟩
     · exact hG.2 q hm⟩

private theorem PGoodOptCtx.pRelG_extract {ρ : PEnv} {next : Nat}
    {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ next G) : PRelG (extractRealVars G) (unoptRelCtx G) := by
  have hr := hG.2; clear hG
  induction G with
  | nil => intro _ hp; cases hp
  | cons hd G ih =>
    rcases hd with ⟨t, p, v⟩
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
    · obtain ⟨r, hr0⟩ := hr _ List.mem_cons_self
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
    · exact (ih (fun p hp => hr p (.tail _ hp)) q hq').weaken fun _ hm => List.mem_append_right _ hm

private theorem trel_argRel_unopt_rel {G : Ctx (PVal (CTOptV Val)) Val} {ts : List Ty}
    {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} {a₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) a₁ a₂) :
    TRel (ArgRel (unoptRelCtx G)) a₁ (unoptArgs a₁) ∧
      TRel (ArgRel (unoptCtx G)) (unoptArgs a₁) a₂ := by
  induction h with
  | nil => exact ⟨.nil, .nil⟩
  | cons ha _ ih =>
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
    | imm _ =>
      rw [hpo] at hr; cases hr
      have h1 := hpg.1; dsimp only [unoptArg, pOut, unoptPVal] at h1; rw [hpo] at h1; exact h1
    | var ov =>
      cases ov with
      | none => rw [hpo] at hr; cases hr
      | some _ =>
        rw [hpo] at hr; cases hr
        have h1 := hpg.1; dsimp only [unoptArg, pOut, unoptPVal] at h1; rw [hpo] at h1; exact h1

public theorem trel_pOut_opt_vals {ρ : PEnv} {b : Nat} {G : Ctx (PVal (CTOptV Val)) Val}
    (hG : PGoodOptCtx ρ b G) {ts : List Ty}
    {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} {a₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) a₁ a₂) :
    ∃ r : Tup (Arg Val) ts, toRealArgs? (tupPOut a₁) = some r ∧ vals r = vals a₂ := by
  induction h with
  | nil => exact ⟨(), rfl, rfl⟩
  | cons hx _ ih =>
    obtain ⟨rx, hrx, hvx, _⟩ := argRel_pGoodOpt hG hx
    obtain ⟨rxs, hrxs, hvxs⟩ := ih
    refine ⟨(rx, rxs), ?_, Prod.ext hvx hvxs⟩
    dsimp only [tupPOut, tupMapArg, toRealArgs?]; rw [hrx, hrxs]; rfl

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
    intro _ _ _ hx
    induction hx with
    | nil => exact ⟨(), rfl, rfl⟩
    | cons h _ ih =>
      obtain ⟨rs, hrs, hvs⟩ := ih
      cases h with
      | imm c =>
        exact ⟨(.imm c, rs), by dsimp only [toRealArgs?, toRealArg?]; rw [hrs]; rfl,
          Prod.ext rfl hvs⟩
      | var hm =>
        have heq := extractRealVars_sound G _ hm; dsimp only at heq
        exact ⟨(.var _, rs), by dsimp only [toRealArgs?, toRealArg?]; rw [heq, hrs]; rfl,
          Prod.ext rfl hvs⟩
  obtain ⟨r, hr, hvals⟩ := hreal_ok hrel
  rw [← tupPOutReal?_eq_toRealArgs?_tupPOut] at hr
  exact ⟨r, hr, hvals.trans (trel_resolveBoolArgs_vals hF hG.1 hua₂)⟩

private theorem unoptPVal_toPVal {t : Ty} (a : Arg (PVal (CTOptV Val)) t) :
    unoptPVal (toPVal a) = toPVal (unoptArg a) := by
  cases a <;> rfl

public theorem PGoodOptCtx.toPVals_resolveBoolArgs {ρ : PEnv} {b : Nat} {F : List BoolFact}
    (hF : FactsOk ρ b F) {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ b G)
    {ts : List Ty} {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} {a₂ : Tup (Arg Val) ts}
    (has : TRel (ArgRel G) a₁ a₂) :
    PGoodOptCtx ρ b (Tup.zip (toPVals (resolveBoolArgs F a₁)) (vals a₂)) := by
  induction has with
  | nil => exact And.intro (fun _ h => by cases h) (fun _ h => by cases h)
  | @cons t _ x₁ x₂ xs₁ xs₂ hx _ ih =>
    have hKeep : ∀ (rx : Arg Val t), toRealArg? (pOut x₁) = some rx →
        PGoodArg ρ b (unoptArg x₁) x₂.val →
        PGoodOptCtx ρ b
          (⟨t, toPVal x₁, x₂.val⟩ :: Tup.zip (toPVals (resolveBoolArgs F xs₁)) (vals xs₂)) := by
      intro rx hrx hpg
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hm
        · dsimp only; rw [unoptPVal_toPVal]; exact hpg.toPVal
        · exact ih.1 _ hm
      · rcases List.mem_cons.mp hq with rfl | hm
        · cases x₁ <;> exact ⟨rx, hrx⟩
        · exact ih.2 _ hm
    cases t with
    | bool =>
      dsimp only [resolveBoolArgs, toPVals, vals]
      cases hres : resolveBool? F x₁ with
      | some bv =>
        dsimp only [resolveBoolArg]; rw [hres]
        have hbv := resolveBool?_opt_sound hF hG hx hres
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hm
          · exact ⟨hbv.symm, PInfoOk.empty _⟩
          · exact ih.1 _ hm
        · rcases List.mem_cons.mp hq with rfl | hm; exact ⟨.imm bv, rfl⟩; exact ih.2 _ hm
      | none =>
        dsimp only [resolveBoolArg]; rw [hres]
        obtain ⟨rx, hrx, _, hpg⟩ := argRel_pGoodOpt hG hx
        exact hKeep rx hrx hpg
    | _ =>
      obtain ⟨rx, hrx, _, hpg⟩ := argRel_pGoodOpt hG hx
      exact hKeep rx hrx hpg

private theorem pRelVal_extract_toReal {ρ : PEnv} {b : Nat} {E : Ctx (CTOptV Val) Val}
    (hE : ∀ q ∈ E, q.2.1 = some q.2.2) {ts : List Ty}
    {r₁ : Tup (PVal (CTOptV Val)) ts} {r₂ : Tup (PVal Val) ts}
    (hr : TRel (fun _ => PRelVal E) r₁ r₂) :
    ∀ {ys : Tup Val ts}, (∀ q ∈ Tup.zip r₂ ys, PGood ρ b q.2.1 q.2.2) →
    PGoodCtx ρ b (unoptCtx (Tup.zip r₁ ys)) ∧
    ∀ q ∈ Tup.zip r₁ ys, ∃ r : Arg Val q.1, toRealArg? q.2.1.out = some r := by
  induction hr with
  | nil => intro () _; exact And.intro (fun _ h => by cases h) (fun _ h => by cases h)
  | @cons t _ p₁ p₂ _ _ hp _ ih =>
    intro (y, ys) hy
    have ih' := ih (fun _ hm => hy _ (.tail _ hm))
    have hpy := hy _ List.mem_cons_self
    obtain ⟨ho, hi⟩ := hp
    have hHead : unoptPVal p₁ = p₂ ∧ ∃ r : Arg Val t, toRealArg? p₁.out = some r := by
      rcases argRel_cases ho with ⟨_, _, h1, h2, hm⟩ | ⟨c, h1, h2⟩
      · have heq := hE _ hm; dsimp only at heq
        exact ⟨by
            cases p₁; cases p₂; dsimp only [unoptPVal] at h1 h2 hi ⊢; rw [h1, heq, h2, hi]; rfl,
          .var _, by rw [h1, heq]; rfl⟩
      · exact ⟨by cases p₁; cases p₂; dsimp only [unoptPVal] at h1 h2 hi ⊢; rw [h1, h2, hi],
          .imm c, by rw [h1]; rfl⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'
      · dsimp only at *; rw [hHead.1]; exact hpy
      · exact ih'.1 _ hq'
    · rcases List.mem_cons.mp hq with rfl | hq'; exact hHead.2; exact ih'.2 _ hq'

private theorem toRealOp?_of_extract {G : Ctx (PVal (CTOptV Val)) Val} {ts : List Ty}
    {op₁ : Op (CTOptV Val) ts} {op₂ : Op Val ts} (hop : OpRel (extractRealVars G) op₁ op₂) :
    toRealOp? op₁ = some op₂ := by
  cases hop with
  | mk code hargs =>
    have aux : {sig : List Ty} → {a₁ : Tup (Arg (CTOptV Val)) sig} → {a₂ : Tup (Arg Val) sig} →
        TRel (ArgRel (extractRealVars G)) a₁ a₂ → toRealArgs? a₁ = some a₂ := by
      intro _ _ _ ha
      induction ha with
      | nil => rfl
      | cons h _ ih =>
        cases h with
        | imm _ => dsimp only [toRealArgs?, toRealArg?]; rw [ih]; rfl
        | var hm =>
          have heq := extractRealVars_sound G _ hm; dsimp only at heq
          dsimp only [toRealArgs?, toRealArg?]; rw [heq, ih]; rfl
    dsimp only [toRealOp?]; rw [aux hargs]; rfl

private theorem toOptTup_zip_eq {ts : List Ty} (ys : Tup Val ts) :
    ∀ q ∈ Tup.zip (toOptTup ys) ys, q.2.1 = some q.2.2 := by
  induction ts with
  | nil => intro _ h; nomatch h
  | cons _ _ ih =>
    rcases ys with ⟨_, ys⟩
    intro q h; rcases List.mem_cons.mp h with rfl | hm; rfl; exact ih ys q hm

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
    obtain ⟨hctx, hreal⟩ := pRelVal_extract_toReal (extractRealVars_sound G) hr
      (fun q hq => hG₂ q (List.mem_append_left _ hq))
    refine ⟨ys, hpost, ⟨fun q hq => ?_, fun q hq => (List.mem_append.1 hq).elim (hreal _) (hG.2 _)⟩⟩
    dsimp only [unoptCtx] at hq; rw [List.map_append] at hq
    exact (List.mem_append.1 hq).elim (hctx _) (hG.1 _)
  | emit hop' hw' =>
    refine ⟨_, toRealOp?_of_extract hop', Op.wp_mono (fun ys ⟨hpost, hG₂⟩ => ?_) hwp⟩
    obtain ⟨hctx, hreal⟩ := pRelVal_extract_toReal
      (fun q hq => (List.mem_append.1 hq).elim (toOptTup_zip_eq ys q) (extractRealVars_sound G q))
      (hw' (toOptTup ys) ys)
      (fun q hq => hG₂ q (List.mem_append_left _ hq))
    refine ⟨hpost, ⟨fun q hq => ?_, fun q hq => (List.mem_append.1 hq).elim (hreal _) (hG.2 _)⟩⟩
    dsimp only [unoptCtx] at hq; rw [List.map_append] at hq
    exact (List.mem_append.1 hq).elim (hctx _) ((hG.1.updTup ys) _)

private theorem pValShapeEq_unoptArg {t : Ty} (a : Arg (PVal (CTOptV Val)) t) :
    PValShapeEq (toPVal a) (toPVal (unoptArg a)) := by
  cases a with
  | imm _ => exact ⟨rfl, rfl⟩
  | var p => refine ⟨rfl, ?_⟩; dsimp only [toPVal, unoptArg, unoptPVal]; cases p.out <;> trivial

private theorem trel_toPVals_unoptArgs_shape {ts : List Ty}
    (a : Tup (Arg (PVal (CTOptV Val))) ts) :
    TRel (fun _ => PValShapeEq) (toPVals a) (toPVals (unoptArgs a)) := by
  induction ts with
  | nil => cases a; exact .nil
  | cons _ _ ih => rcases a with ⟨x, xs⟩; exact .cons (pValShapeEq_unoptArg x) (ih xs)

private theorem pGoodArgs_unopt_resolveBoolArgs {ρ : PEnv} {b : Nat} {F : List BoolFact}
    (hF : FactsOk ρ b F) {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ b G)
    {ts : List Ty} {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} {a₂ : Tup (Arg Val) ts}
    (has : TRel (ArgRel G) a₁ a₂) :
    PGoodArgs ρ b (unoptArgs (resolveBoolArgs F a₁)) (vals a₂) := by
  induction has with
  | nil => trivial
  | @cons t _ x₁ _ _ _ hx _ ih =>
    cases t with
    | bool =>
      dsimp only [resolveBoolArgs, unoptArgs, vals]
      refine ⟨?_, ih⟩
      dsimp only [resolveBoolArg]
      cases hres : resolveBool? F x₁ with
      | some _ => exact ⟨(resolveBool?_opt_sound hF hG hx hres).symm, PInfoOk.empty _⟩
      | none => obtain ⟨_, _, _, hpg⟩ := argRel_pGoodOpt hG hx; exact hpg
    | _ => obtain ⟨_, _, _, hpg⟩ := argRel_pGoodOpt hG hx; exact ⟨hpg, ih⟩

/-- Soundness of `factsImpliedAtJump` on `PVal (CTOptV Val)` under `PGoodOptCtx`. -/
public theorem factsImpliedAtJump_opt_sound {ρ : PEnv} {baseD next : Nat}
    {F : List BoolFact} (hF : FactsOk ρ next F)
    {G : Ctx (PVal (CTOptV Val)) Val} (hG : PGoodOptCtx ρ next G)
    {ts : List Ty} {a₁ : Tup (Arg (PVal (CTOptV Val))) ts} {a₂ : Tup (Arg Val) ts}
    (hargs : TRel (ArgRel G) a₁ a₂) {reqFacts : List BoolFact}
    (himp : factsImpliedAtJump baseD F (resolveBoolArgs F a₁) reqFacts = true) :
    FactsOk (PEnv.updTup ρ baseD (vals a₂)) (baseD + ts.length) reqFacts := by
  rw [factsImpliedAtJump_shape_eq baseD F (trel_toPVals_unoptArgs_shape (resolveBoolArgs F a₁))
    reqFacts] at himp
  exact factsImpliedAtJump_sound hF (pGoodArgs_unopt_resolveBoolArgs hF hG hargs) himp

end CondThreadOptImpl

end LeanQbe.T
