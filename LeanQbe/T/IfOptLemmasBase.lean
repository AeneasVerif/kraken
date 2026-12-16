module

public import LeanQbe.T.IfOptLemmas2
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit

/-!
# Correctness of `ifOpt` (Base `callsOk`, `Wf`, and `WP` Proofs)
Main `WP`, `Wf`, `callsOk`, and `Func.ifOpt` specifications atop `LeanQbe.T.IfOptLemmas2`.
-/
set_option autoImplicit false
public section

namespace LeanQbe.T

open IfOptImpl

namespace IfOptImpl

/-! ## `callsOk` preservation helpers -/
private theorem mkPairIValArg_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {a b : Ty} (next : Nat) {x : Arg (IVal (fun _ => Unit)) a}
    {y : Arg (IVal (fun _ => Unit)) b}
    {cont : Nat → Arg (IVal (fun _ => Unit)) (.pair a b) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hcont : ∀ next' r, (cont next' r).callsOk allowed exits) :
    (mkPairIValArg next x y cont).callsOk allowed exits := by
  dsimp only [mkPairIValArg]
  cases iout x <;> cases iout y <;> exact hcont _ _
private theorem splitPairIVal_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {a b : Ty} (next : Nat) (p : Arg (IVal (fun _ => Unit)) (.pair a b))
    {cont : Nat → Arg (IVal (fun _ => Unit)) a → Arg (IVal (fun _ => Unit)) b →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hcont : ∀ next' a₁ b₁, (cont next' a₁ b₁).callsOk allowed exits) :
    (splitPairIVal next p cont).callsOk allowed exits := by
  dsimp only [splitPairIVal]
  cases iout p <;> exact hcont _ _ _
private theorem emitSelectTyIVal_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (c : Arg (fun _ => Unit) .bool) :
    (t : Ty) → (next : Nat) →
    (aT aE : Arg (IVal (fun _ => Unit)) t) →
    {cont : Nat → Arg (IVal (fun _ => Unit)) t → Expr (fun _ => Unit) (fun _ => Unit) rs} →
    (∀ next' r, (cont next' r).callsOk allowed exits) →
    (emitSelectTyIVal c t next aT aE cont).callsOk allowed exits
  | .bool, next, aT, aE, cont, hcont
  | .bits _, next, aT, aE, cont, hcont => by
    dsimp only [emitSelectTyIVal]
    cases fKeyBeq (ikey aT) (ikey aE) <;> exact hcont _ _
  | .float _, next, aT, _, cont, hcont => hcont next aT
  | .pair a b, next, aT, aE, cont, hcont => by
    dsimp only [emitSelectTyIVal]
    cases fKeyBeq (ikey aT) (ikey aE)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine splitPairIVal_callsOk next aT fun _ _ _ => ?_
      refine splitPairIVal_callsOk _ aE fun _ _ _ => ?_
      refine emitSelectTyIVal_callsOk c a _ _ _ fun _ _ => ?_
      refine emitSelectTyIVal_callsOk c b _ _ _ fun _ _ => ?_
      exact mkPairIValArg_callsOk _ hcont
    · exact hcont next aT
private theorem emitSelectTupIVal_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (c : Arg (fun _ => Unit) .bool) :
    (ts : List Ty) → (next : Nat) →
    (asT asE : Tup (Arg (IVal (fun _ => Unit))) ts) →
    {cont : Nat → Tup (Arg (IVal (fun _ => Unit))) ts → Expr (fun _ => Unit) (fun _ => Unit) rs} →
    (∀ next' sel, (cont next' sel).callsOk allowed exits) →
    (emitSelectTupIVal c ts next asT asE cont).callsOk allowed exits
  | [], next, (), (), _, hcont => hcont next ()
  | t :: ts, next, (aT, asT), (aE, asE), _, hcont =>
    emitSelectTyIVal_callsOk c t next aT aE fun _ r =>
      emitSelectTupIVal_callsOk c ts _ asT asE fun next' sel => hcont next' (r, sel)
private theorem emitSelectTy_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (c : Arg (fun _ => Unit) .bool) (t : Ty) (next : Nat)
    (aT aE : Arg (IVal (fun _ => Unit)) t)
    {cont : Nat → Arg (fun _ => Unit) t → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hcont : ∀ next' r, (cont next' r).callsOk allowed exits) :
    (emitSelectTy c t next aT aE cont).callsOk allowed exits :=
  emitSelectTyIVal_callsOk c t next aT aE fun next' r => hcont next' (iout r)
private theorem emitSelectTup_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (c : Arg (fun _ => Unit) .bool) (ts : List Ty) (next : Nat)
    (asT asE : Tup (Arg (IVal (fun _ => Unit))) ts)
    {cont : Tup (Arg (fun _ => Unit)) ts → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hcont : ∀ sel, (cont sel).callsOk allowed exits) :
    (emitSelectTup c ts next asT asE cont).callsOk allowed exits :=
  emitSelectTupIVal_callsOk c ts next asT asE fun _ sel => hcont (tupIOut sel)
private theorem hoistStoreTail_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (jTs : List Ty) :
    ∀ (p : StoreTail) (next : Nat) {e : Expr (IVal (fun _ => Unit)) (JLabel (fun _ => Unit)) rs}
      {cont : Nat → Tup (Arg (IVal (fun _ => Unit))) jTs →
        Expr (fun _ => Unit) (fun _ => Unit) rs},
    (∀ next' args, (cont next' args).callsOk allowed exits) →
    (hoistStoreTail jTs p next e cont).callsOk allowed exits
  | .jump, next, .jump _ _, cont, hcont => by
    dsimp only [hoistStoreTail]
    cases listTyDecEq _ jTs
    · exact trivial
    · exact hcont _ _
  | .ret, next, .ret _, cont, hcont => by
    dsimp only [hoistStoreTail]
    cases listTyDecEq rs jTs
    · exact trivial
    · exact hcont _ _
  | .let_ rest, next, .let_ _ _, cont, hcont =>
    hoistStoreTail_callsOk jTs rest _ hcont
  | .jump, _, .let_ _ _, _, _ | .jump, _, .roAddr _ _, _, _ | .jump, _, .fnAddr _ _, _, _
  | .jump, _, .load _ _ _, _, _ | .jump, _, .store _ _ _, _, _ | .jump, _, .call _ _ _ _, _, _
  | .jump, _, .callTable _ _ _ _, _, _ | .jump, _, .callInd _ _ _, _, _
  | .jump, _, .stackalloc _ _ _ _, _, _ | .jump, _, .jnz _ _ _, _, _ | .jump, _, .ret _, _, _
  | .jump, _, .exit _ _, _, _ | .jump, _, .hlt, _, _ | .jump, _, .group _ _, _, _
  | .ret, _, .let_ _ _, _, _ | .ret, _, .roAddr _ _, _, _ | .ret, _, .fnAddr _ _, _, _
  | .ret, _, .load _ _ _, _, _ | .ret, _, .store _ _ _, _, _ | .ret, _, .call _ _ _ _, _, _
  | .ret, _, .callTable _ _ _ _, _, _ | .ret, _, .callInd _ _ _, _, _
  | .ret, _, .stackalloc _ _ _ _, _, _ | .ret, _, .jnz _ _ _, _, _ | .ret, _, .jump _ _, _, _
  | .ret, _, .exit _ _, _, _ | .ret, _, .hlt, _, _ | .ret, _, .group _ _, _, _
  | .let_ _, _, .roAddr _ _, _, _ | .let_ _, _, .fnAddr _ _, _, _ | .let_ _, _, .load _ _ _, _, _
  | .let_ _, _, .store _ _ _, _, _ | .let_ _, _, .call _ _ _ _, _, _
  | .let_ _, _, .callTable _ _ _ _, _, _ | .let_ _, _, .callInd _ _ _, _, _
  | .let_ _, _, .stackalloc _ _ _ _, _, _ | .let_ _, _, .jnz _ _ _, _, _
  | .let_ _, _, .jump _ _, _, _ | .let_ _, _, .ret _, _, _ | .let_ _, _, .exit _ _, _, _
  | .let_ _, _, .hlt, _, _ | .let_ _, _, .group _ _, _, _ => trivial
private theorem hoistStoreStep_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (jTs : List Ty) (st : Ty) :
    ∀ (p : StoreStep) (next : Nat) (loads : List ((t : Ty) × IVal (fun _ => Unit) t))
      {e : Expr (IVal (fun _ => Unit)) (JLabel (fun _ => Unit)) rs}
      {cont : Nat → List ((t : Ty) × IVal (fun _ => Unit) t) →
        Arg (IVal (fun _ => Unit)) st → Arg (IVal (fun _ => Unit)) i64 →
        Tup (Arg (IVal (fun _ => Unit))) jTs → Expr (fun _ => Unit) (fun _ => Unit) rs},
    (∀ next' loads' v a args, (cont next' loads' v a args).callsOk allowed exits) →
    (hoistStoreStep jTs st p next loads e cont).callsOk allowed exits
  | .let_ rest, next, loads, .let_ _ _, cont, hcont =>
    hoistStoreStep_callsOk jTs st rest _ loads hcont
  | .loadEmit rest, next, loads, .load t _ _, cont, hcont => by
    dsimp only [hoistStoreStep]
    exact hoistStoreStep_callsOk jTs st rest (next + 1) (loads ++ [⟨t, (.var (), .var next)⟩]) hcont
  | .loadReuse slot rest, next, loads, .load t _ _, cont, hcont => by
    dsimp only [hoistStoreStep]
    cases loads[slot]? with
    | none => exact trivial
    | some entry =>
      rcases entry with ⟨t', _⟩
      dsimp only
      cases tyDecEq t' t with
      | isFalse _ => exact trivial
      | isTrue _ => exact hoistStoreStep_callsOk jTs st rest next loads hcont
  | .store tail, next, loads, .store (t := st') _ _ _, cont, hcont => by
    dsimp only [hoistStoreStep]
    cases tyDecEq st' st with
    | isFalse _ => exact trivial
    | isTrue _ =>
      exact hoistStoreTail_callsOk jTs tail next fun next' args => hcont next' loads _ _ args
  | .let_ _, _, _, .roAddr _ _, _, _ | .let_ _, _, _, .fnAddr _ _, _, _
  | .let_ _, _, _, .load _ _ _, _, _ | .let_ _, _, _, .store _ _ _, _, _
  | .let_ _, _, _, .call _ _ _ _, _, _ | .let_ _, _, _, .callTable _ _ _ _, _, _
  | .let_ _, _, _, .callInd _ _ _, _, _ | .let_ _, _, _, .stackalloc _ _ _ _, _, _
  | .let_ _, _, _, .jnz _ _ _, _, _ | .let_ _, _, _, .jump _ _, _, _
  | .let_ _, _, _, .ret _, _, _ | .let_ _, _, _, .exit _ _, _, _
  | .let_ _, _, _, .hlt, _, _ | .let_ _, _, _, .group _ _, _, _
  | .loadEmit _, _, _, .let_ _ _, _, _ | .loadEmit _, _, _, .roAddr _ _, _, _
  | .loadEmit _, _, _, .fnAddr _ _, _, _ | .loadEmit _, _, _, .store _ _ _, _, _
  | .loadEmit _, _, _, .call _ _ _ _, _, _ | .loadEmit _, _, _, .callTable _ _ _ _, _, _
  | .loadEmit _, _, _, .callInd _ _ _, _, _ | .loadEmit _, _, _, .stackalloc _ _ _ _, _, _
  | .loadEmit _, _, _, .jnz _ _ _, _, _ | .loadEmit _, _, _, .jump _ _, _, _
  | .loadEmit _, _, _, .ret _, _, _ | .loadEmit _, _, _, .exit _ _, _, _
  | .loadEmit _, _, _, .hlt, _, _ | .loadEmit _, _, _, .group _ _, _, _
  | .loadReuse _ _, _, _, .let_ _ _, _, _ | .loadReuse _ _, _, _, .roAddr _ _, _, _
  | .loadReuse _ _, _, _, .fnAddr _ _, _, _ | .loadReuse _ _, _, _, .store _ _ _, _, _
  | .loadReuse _ _, _, _, .call _ _ _ _, _, _ | .loadReuse _ _, _, _, .callTable _ _ _ _, _, _
  | .loadReuse _ _, _, _, .callInd _ _ _, _, _ | .loadReuse _ _, _, _, .stackalloc _ _ _ _, _, _
  | .loadReuse _ _, _, _, .jnz _ _ _, _, _ | .loadReuse _ _, _, _, .jump _ _, _, _
  | .loadReuse _ _, _, _, .ret _, _, _ | .loadReuse _ _, _, _, .exit _ _, _, _
  | .loadReuse _ _, _, _, .hlt, _, _ | .loadReuse _ _, _, _, .group _ _, _, _
  | .store _, _, _, .let_ _ _, _, _ | .store _, _, _, .roAddr _ _, _, _
  | .store _, _, _, .fnAddr _ _, _, _ | .store _, _, _, .load _ _ _, _, _
  | .store _, _, _, .call _ _ _ _, _, _ | .store _, _, _, .callTable _ _ _ _, _, _
  | .store _, _, _, .callInd _ _ _, _, _ | .store _, _, _, .stackalloc _ _ _ _, _, _
  | .store _, _, _, .jnz _ _ _, _, _ | .store _, _, _, .jump _ _, _, _
  | .store _, _, _, .ret _, _, _ | .store _, _, _, .exit _ _, _, _
  | .store _, _, _, .hlt, _, _ | .store _, _, _, .group _ _, _, _ => trivial
theorem hoistStoreArms_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (jTs : List Ty) (sp : StoreDiamondPlan) (next : Nat)
    (c : Arg (IVal (fun _ => Unit)) .bool)
    (t e : Expr (IVal (fun _ => Unit)) (JLabel (fun _ => Unit)) rs)
    {fin : Tup (Arg (fun _ => Unit)) jTs → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hfin : ∀ sel, (fin sel).callsOk allowed exits) :
    (hoistStoreArms jTs sp next c t e fin).callsOk allowed exits :=
  hoistStoreStep_callsOk jTs sp.storeTy sp.armT next [] fun next₁ loads₁ vT _ argsT =>
    hoistStoreStep_callsOk jTs sp.storeTy sp.armE next₁ loads₁ fun next₂ _ vE _ argsE =>
      emitSelectTy_callsOk (iout c) sp.storeTy next₂ vT vE fun next₃ _ =>
        emitSelectTup_callsOk (iout c) jTs next₃ argsT argsE hfin
private theorem hoistArm_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (jTs : List Ty) :
    ∀ (p : ArmPlan) (next : Nat) {e : Expr (IVal (fun _ => Unit)) (JLabel (fun _ => Unit)) rs}
      {cont : Nat → Tup (Arg (IVal (fun _ => Unit))) jTs →
        Expr (fun _ => Unit) (fun _ => Unit) rs},
    (∀ next' args, (cont next' args).callsOk allowed exits) →
    (hoistArm jTs p next e cont).callsOk allowed exits
  | .jump, next, .jump _ _, cont, hcont => by
    dsimp only [hoistArm]
    cases listTyDecEq _ jTs
    · exact trivial
    · exact hcont _ _
  | .ret, next, .ret _, cont, hcont => by
    dsimp only [hoistArm]
    cases listTyDecEq rs jTs
    · exact trivial
    · exact hcont _ _
  | .let_ rest, next, .let_ _ _, cont, hcont =>
    hoistArm_callsOk jTs rest _ hcont
  | .jnz pT pE, next, .jnz c t e, cont, hcont =>
    hoistArm_callsOk jTs pT next (e := t) fun next₁ _ =>
      hoistArm_callsOk jTs pE next₁ (e := e) fun next₂ _ =>
        emitSelectTupIVal_callsOk (iout c) jTs next₂ _ _ hcont
  | .jump, _, .let_ _ _, _, _ | .jump, _, .roAddr _ _, _, _ | .jump, _, .fnAddr _ _, _, _
  | .jump, _, .load _ _ _, _, _ | .jump, _, .store _ _ _, _, _ | .jump, _, .call _ _ _ _, _, _
  | .jump, _, .callTable _ _ _ _, _, _ | .jump, _, .callInd _ _ _, _, _
  | .jump, _, .stackalloc _ _ _ _, _, _ | .jump, _, .jnz _ _ _, _, _ | .jump, _, .ret _, _, _
  | .jump, _, .exit _ _, _, _ | .jump, _, .hlt, _, _ | .jump, _, .group _ _, _, _
  | .ret, _, .let_ _ _, _, _ | .ret, _, .roAddr _ _, _, _ | .ret, _, .fnAddr _ _, _, _
  | .ret, _, .load _ _ _, _, _ | .ret, _, .store _ _ _, _, _ | .ret, _, .call _ _ _ _, _, _
  | .ret, _, .callTable _ _ _ _, _, _ | .ret, _, .callInd _ _ _, _, _
  | .ret, _, .stackalloc _ _ _ _, _, _ | .ret, _, .jnz _ _ _, _, _ | .ret, _, .jump _ _, _, _
  | .ret, _, .exit _ _, _, _ | .ret, _, .hlt, _, _ | .ret, _, .group _ _, _, _
  | .let_ _, _, .roAddr _ _, _, _ | .let_ _, _, .fnAddr _ _, _, _ | .let_ _, _, .load _ _ _, _, _
  | .let_ _, _, .store _ _ _, _, _ | .let_ _, _, .call _ _ _ _, _, _
  | .let_ _, _, .callTable _ _ _ _, _, _ | .let_ _, _, .callInd _ _ _, _, _
  | .let_ _, _, .stackalloc _ _ _ _, _, _ | .let_ _, _, .jnz _ _ _, _, _
  | .let_ _, _, .jump _ _, _, _ | .let_ _, _, .ret _, _, _ | .let_ _, _, .exit _ _, _, _
  | .let_ _, _, .hlt, _, _ | .let_ _, _, .group _ _, _, _
  | .jnz _ _, _, .let_ _ _, _, _ | .jnz _ _, _, .roAddr _ _, _, _ | .jnz _ _, _, .fnAddr _ _, _, _
  | .jnz _ _, _, .load _ _ _, _, _ | .jnz _ _, _, .store _ _ _, _, _
  | .jnz _ _, _, .call _ _ _ _, _, _ | .jnz _ _, _, .callTable _ _ _ _, _, _
  | .jnz _ _, _, .callInd _ _ _, _, _ | .jnz _ _, _, .stackalloc _ _ _ _, _, _
  | .jnz _ _, _, .jump _ _, _, _ | .jnz _ _, _, .ret _, _, _ | .jnz _ _, _, .exit _ _, _, _
  | .jnz _ _, _, .hlt, _, _ | .jnz _ _, _, .group _ _, _, _ => trivial
theorem hoistJnzArms_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (jTs : List Ty) (pT pE : ArmPlan) (next : Nat) (c : Arg (IVal (fun _ => Unit)) .bool)
    (t e : Expr (IVal (fun _ => Unit)) (JLabel (fun _ => Unit)) rs)
    {fin : Tup (Arg (fun _ => Unit)) jTs → Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hfin : ∀ sel, (fin sel).callsOk allowed exits) :
    (hoistJnzArms jTs pT pE next c t e fin).callsOk allowed exits :=
  hoistArm_callsOk jTs pT next fun next₁ _ =>
    hoistArm_callsOk jTs pE next₁ fun next₂ _ =>
      emitSelectTupIVal_callsOk (iout c) jTs next₂ _ _ fun _ _ => hfin _
theorem hoistDiamond_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {jTs : List Ty} (jLbl : Unit) :
    ∀ (plan : DiamondPlan) (next : Nat) {G : Ctx (IVal (fun _ => Unit)) (fun _ => Unit)}
      {D : Ctx (JLabel (fun _ => Unit)) (fun _ => Unit)}
      {e₁ : Expr (IVal (fun _ => Unit)) (JLabel (fun _ => Unit)) rs}
      {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
    Wf G D e₁ e₂ → HasDiamondShape jTs plan e₂ → e₂.callsOk allowed exits →
    (hoistDiamond (jTs := jTs) jLbl plan next e₁).callsOk allowed exits
  | .jnz pT pE, next, _, _, _, _, hwf, _, _ => by
    cases hwf with
    | jnz _ _ _ =>
      dsimp only [hoistDiamond]
      exact hoistJnzArms_callsOk jTs pT pE next _ _ _ fun _ => trivial
    | _ => trivial
  | .jnzStore sp, next, _, _, _, _, hwf, _, _ => by
    cases hwf with
    | jnz _ _ _ =>
      dsimp only [hoistDiamond]
      exact hoistStoreArms_callsOk jTs sp next _ _ _ fun _ => trivial
    | _ => trivial
  | .let_ rest, next, _, _, _, _, hwf, hsh, hc => by
    cases hwf with
    | let_ _ hk =>
      exact hoistDiamond_callsOk jLbl rest (next + _)
        (hk (freshIVals _ (Tup.units _) next) (Tup.units _))
        (hsh (Tup.units _)) hc
    | _ => exact False.elim hsh
  | .load rest, next, _, _, _, _, hwf, hsh, hc => by
    cases hwf with
    | load _ _ hk =>
      exact hoistDiamond_callsOk jLbl rest (next + 1)
        (hk (.var (), .var next) ()) (hsh ()) hc
    | _ => exact False.elim hsh
  | .store rest, next, _, _, _, _, hwf, hsh, hc => by
    cases hwf with
    | store _ _ hk => exact hoistDiamond_callsOk jLbl rest next hk hsh hc
    | _ => exact False.elim hsh
  | .call rest, next, _, _, _, _, hwf, hsh, hc => by
    cases hwf with
    | call _ _ hk =>
      exact ⟨hc.1, hoistDiamond_callsOk jLbl rest (next + _)
        (hk (freshIVals _ (Tup.units _) next) (Tup.units _))
        (hsh (Tup.units _)) hc.2⟩
    | _ => exact False.elim hsh
theorem ifOptB_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (bitsOnly : Bool) (depth next : Nat) :
    {sig : List (List Ty)} →
    (bs : Blocks (IVal (fun _ => Unit)) (JLabel (fun _ => Unit)) rs sig) →
    (∀ {ts} (i : Member ts sig) xs,
      (ifOptWith bitsOnly depth (next + ts.length) (bs.get i (freshIVals ts xs next))).callsOk
        allowed exits) →
    (ifOptBWith bitsOnly depth next bs).callsOk allowed exits
  | _, .nil, _ => trivial
  | _, .cons _ bs, h =>
    ⟨h .here (Tup.units _), ifOptB_callsOk bitsOnly depth next bs fun i => h (.there i)⟩

/-! ## Diamond hoisting `WP` and jump normalization -/
theorem hoistDiamond_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {jTs : List Ty}
    (j : Cont jTs) :
    ∀ (plan : DiamondPlan) (next : Nat) {ρ : FEnv} {G : Ctx (IVal Val) Val}
      {D : Ctx (JLabel Cont) Cont} {e₁ : Expr (IVal Val) (JLabel Cont) rs}
      {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → DiamondSpec j next ρ plan e₂ → IGood ρ next G → ∀ m,
    wp Γ Q X e₂ m → wp Γ Q X (hoistDiamond j plan next e₁) m
  | .jnz pT pE, next, ρ, _, _, _, _, hwf, hsp, hG, m, hwp => by
    cases hwf with
    | jnz hc ht he =>
      rcases hsp with ⟨hsel, hspT, hspE⟩
      dsimp only [hoistDiamond]
      exact hoistJnzArms_wp (.jump j) hsel pT pE next hc ht he hspT hspE hG hwp fun sel hs => hs
    | _ => exact False.elim hsp
  | .jnzStore sp, next, ρ, _, _, _, _, hwf, hsp, hG, m, hwp => by
    cases hwf with
    | jnz hc ht he =>
      rcases hsp with ⟨hsel, hsp'⟩
      dsimp only [hoistDiamond]
      exact hoistStoreArms_wp (.jump j) hsel sp next hc ht he hsp' hG hwp fun sel _ hs => hs
    | _ => exact False.elim hsp
  | .let_ rest, next, ρ, _, _, _, _, hwf, hsp, hG, m, hwp => by
    cases hwf with
    | let_ hop hk =>
      cases hop with
      | @mk _ _ code _ args₂ hargs =>
        dsimp only [hoistDiamond, wp, Op.wp] at hwp ⊢
        rw [TRel.iout_vals hG hargs]
        exact OpCode.wp_mono code (vals args₂) (fun r hr =>
          hoistDiamond_wp j rest (next + _) (hk (freshIVals _ r next) r)
            (hsp r) (hG.freshIVals r) m hr) hwp
    | _ => exact False.elim hsp
  | .load rest, next, ρ, _, _, _, _, hwf, hsp, hG, m, hwp => by
    cases hwf with
    | load t ha hk =>
      dsimp only [hoistDiamond, wp] at hwp ⊢
      rcases hwp with ⟨v, hv, hk2⟩
      rw [argRel_iout_val hG ha]
      exact ⟨v, hv, hoistDiamond_wp j rest (next + 1) (hk (.var v, .var next) v)
        (hsp v) (hG.freshOne v) m hk2⟩
    | _ => exact False.elim hsp
  | .store rest, next, ρ, _, _, _, _, hwf, hsp, hG, m, hwp => by
    cases hwf with
    | store hv ha hk =>
      dsimp only [hoistDiamond, wp] at hwp ⊢
      rw [argRel_iout_val hG hv, argRel_iout_val hG ha]
      exact ⟨hwp.1, hoistDiamond_wp j rest next hk hsp hG _ hwp.2⟩
    | _ => exact False.elim hsp
  | .call rest, next, ρ, _, _, _, _, hwf, hsp, hG, m, hwp => by
    cases hwf with
    | call f hargs hk =>
      dsimp only [hoistDiamond, wp] at hwp ⊢
      rcases hwp with ⟨P, E, hΓ, hP, hE⟩
      rw [TRel.iout_vals hG hargs]
      exact ⟨P, E, hΓ, fun r m' hp =>
        hoistDiamond_wp j rest (next + _) (hk (freshIVals _ r next) r)
          (hsp r) (hG.freshIVals r) m' (hP r m' hp), hE⟩
    | _ => exact False.elim hsp
theorem ifOpt_jump_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} (rs : List Ty)
    {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {ts : List Ty}
    {j₁ : JLabel L₁ ts} {j₂ : JLabel L₂ ts}
    {args₁ : Tup (Arg (IVal V₁)) ts} {args₂ : Tup (Arg (IVal V₂)) ts}
    (hj : ⟨ts, j₁, j₂⟩ ∈ D) (hargs : TRel (ArgRel G) args₁ args₂)
    (hG : IRelG G' G) (hD : TagD D D') (bitsOnly : Bool) (depth next : Nat) :
    Wf G' D' (ifOptWith bitsOnly depth next (.jump (rs := rs) j₁ args₁))
             (ifOptWith bitsOnly depth next (.jump (rs := rs) j₂ args₂)) := by
  have hj' := hD _ hj
  cases j₁ <;> cases j₂ <;> dsimp only [ifOptWith, unwrapJLabel] <;> simp_all
  · exact .jump hj' (trel_iout hG hargs)
  · exact .jump hj'.2 (trel_iout hG hargs)
theorem ifOpt_jump_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont} {ts : List Ty}
    {j₁ : JLabel Cont ts} {j₂ : Cont ts}
    {args₁ : Tup (Arg (IVal Val)) ts} {args₂ : Tup (Arg Val) ts}
    (hj : ⟨ts, j₁, j₂⟩ ∈ D) (hargs : TRel (ArgRel G) args₁ args₂)
    {ρ : FEnv} {bitsOnly : Bool} {depth next : Nat} (hD : TagContD depth D) (hG : IGood ρ next G)
    {m : Mem 64} (hw : wp Γ Q X (.jump j₂ args₂) m) :
    wp Γ Q X (ifOptWith bitsOnly depth next (.jump j₁ args₁)) m := by
  have hj' := hD.1 _ hj
  cases j₁ with
  | outer l =>
    dsimp only at hj'
    dsimp only [ifOptWith, unwrapJLabel, wp] at hw ⊢
    rw [hj', TRel.iout_vals hG hargs]
    exact hw
  | tag _ l =>
    dsimp only at hj'
    dsimp only [ifOptWith, unwrapJLabel, wp] at hw ⊢
    rw [hj'.2, TRel.iout_vals hG hargs]
    exact hw
  | loc _ => exact False.elim hj'

end IfOptImpl

/-! ## `ifOptWith` `Wf`, `WP`, `callsOk`, and `Func` theorems -/
private theorem iKeyEq_freshIVals_mem {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → (n : Nat) → (xs₁ : Tup V₁ ts) → (xs₂ : Tup V₂ ts) →
    ∀ p ∈ Tup.zip (freshIVals ts xs₁ n) (freshIVals ts xs₂ n), p.2.1.2 = p.2.2.2
  | [], _, (), (), _, hp => nomatch hp
  | _ :: _, n, (_, xs₁), (_, xs₂), p, hp => by
    cases hp with
    | head => rfl
    | tail _ hp => exact iKeyEq_freshIVals_mem (n + 1) xs₁ xs₂ p hp
theorem iKeyEq_freshIVals {V₁ V₂ : Ty → Type} {G : Ctx (IVal V₁) (IVal V₂)}
    (hG : IKeyEq G) (ts : List Ty) (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (n : Nat) :
    IKeyEq (Tup.zip (freshIVals ts xs₁ n) (freshIVals ts xs₂ n) ++ G) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact iKeyEq_freshIVals_mem n xs₁ xs₂ p hp
  · exact hG p hp
private theorem iKeyEq_dummyIVals_mem {V₁ V₂ : Ty → Type} :
    (ts : List Ty) → (n : Nat) →
    ∀ p ∈ Tup.zip (dummyIVals (V := V₁) ts n) (dummyIVals (V := V₂) ts n), p.2.1.2 = p.2.2.2
  | [], _, _, hp => nomatch hp
  | _ :: ts, n, p, hp => by
    cases hp with
    | head => rfl
    | tail _ hp => exact iKeyEq_dummyIVals_mem ts (n + 1) p hp
private theorem iKeyEq_dummyIVals {V₁ V₂ : Ty → Type} {G : Ctx (IVal V₁) (IVal V₂)}
    (hG : IKeyEq G) (ts : List Ty) (n : Nat) :
    IKeyEq (Tup.zip (dummyIVals (V := V₁) ts n) (dummyIVals (V := V₂) ts n) ++ G) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact iKeyEq_dummyIVals_mem ts n p hp
  · exact hG p hp
private theorem tryPureJnzDiamond_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {next : Nat}
    {c₁ : Arg (IVal V₁) .bool} {c₂ : Arg (IVal V₂) .bool}
    {t₁ e₁ : Expr (IVal V₁) (JLabel L₁) rs} {t₂ e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (hc : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁ e₂)
    (hG : IRelG G' G) (hD : TagD D D') {r₁ : Expr V₁ L₁ rs}
    (h1 : tryPureJnzDiamond true next c₁ t₁ e₁ = some r₁) :
    ∃ r₂, tryPureJnzDiamond true next c₂ t₂ e₂ = some r₂ ∧ Wf G' D' r₁ r₂ := by
  dsimp only [tryPureJnzDiamond] at h1 ⊢
  rcases findFirstJump_eq_of_wf hD 8 ht with ⟨hf1, hf2⟩ | ⟨jTs, jId, l₁, l₂, hf1, hf2, hl⟩
  · rw [hf1] at h1; rw [hf2]; dsimp only at h1 ⊢
    cases hsel : isSelectSigWith true rs with
    | false => rw [hsel] at h1; simp at h1
    | true =>
      rw [hsel] at h1; simp only [↓reduceIte] at h1 ⊢
      rw [checkArm_eq_of_wf .ret ht (TagD.checkArm_compat hD) 2 4 next,
          checkArm_eq_of_wf .ret he (TagD.checkArm_compat hD) 2 4 next] at h1
      cases h1t : checkArm .ret 2 4 next t₂ with
      | none => rw [h1t] at h1; simp at h1
      | some resT =>
        cases h1e : checkArm .ret 2 4 next e₂ with
        | none => rw [h1t, h1e] at h1; simp at h1
        | some resE =>
          rw [h1t, h1e] at h1
          simp only [Option.some.injEq] at h1
          subst h1
          exact ⟨_, rfl, hoistJnzArms_wf rs _ _ next hc ht he
            (hasArmShape_of_checkArm .ret ht.symm h1t)
            (hasArmShape_of_checkArm .ret he.symm h1e) hG fun _ _ _ _ hsel' => .ret hsel'⟩
  · rw [hf1] at h1; rw [hf2]; dsimp only at h1 ⊢
    cases hsel : isSelectSigWith true jTs with
    | false => rw [hsel] at h1; simp at h1
    | true =>
      rw [hsel] at h1; simp only [↓reduceIte] at h1 ⊢
      rw [checkArm_eq_of_wf (.tag jId jTs) ht (TagD.checkArm_compat hD) 2 4 next,
          checkArm_eq_of_wf (.tag jId jTs) he (TagD.checkArm_compat hD) 2 4 next] at h1
      cases h1t : checkArm (.tag jId jTs) 2 4 next t₂ with
      | none => rw [h1t] at h1; simp at h1
      | some resT =>
        cases h1e : checkArm (.tag jId jTs) 2 4 next e₂ with
        | none => rw [h1t, h1e] at h1; simp at h1
        | some resE =>
          rw [h1t, h1e] at h1
          simp only [Option.some.injEq] at h1
          subst h1
          exact ⟨_, rfl, hoistJnzArms_wf jTs _ _ next hc ht he
            (hasArmShape_of_checkArm (.tag jId jTs) ht.symm h1t)
            (hasArmShape_of_checkArm (.tag jId jTs) he.symm h1e) hG
            fun _ _ _ _ hsel' => .jump hl hsel'⟩
private theorem tryStoreJnzDiamond_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {next : Nat}
    {c₁ : Arg (IVal V₁) .bool} {c₂ : Arg (IVal V₂) .bool}
    {t₁ e₁ : Expr (IVal V₁) (JLabel L₁) rs} {t₂ e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (hc : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁ e₂)
    (hG : IRelG G' G) (hD : TagD D D') (hKey : IKeyEq G) {r₁ : Expr V₁ L₁ rs}
    (h1 : tryStoreJnzDiamond true next c₁ t₁ e₁ = some r₁) :
    ∃ r₂, tryStoreJnzDiamond true next c₂ t₂ e₂ = some r₂ ∧ Wf G' D' r₁ r₂ := by
  dsimp only [tryStoreJnzDiamond] at h1 ⊢
  rcases findFirstJumpStore_eq_of_wf hD 16 ht with ⟨hf1, hf2⟩ | ⟨jTs, jId, l₁, l₂, hf1, hf2, hl⟩
  · rw [hf1] at h1; rw [hf2]; dsimp only at h1 ⊢
    cases hsel : isSelectSigWith true rs with
    | false => rw [hsel] at h1; simp at h1
    | true =>
      rw [hsel] at h1; simp only [↓reduceIte] at h1 ⊢
      rw [checkStoreArms_eq_of_wf true .ret next ht he hKey (TagD.checkArm_compat hD)] at h1
      cases hsp : checkStoreArms true .ret next t₂ e₂ with
      | none => rw [hsp] at h1; simp at h1
      | some sp =>
        rw [hsp] at h1
        rw [Option.map_some] at h1
        have h1' := Option.some.inj h1
        subst h1'
        have hsh := hasStoreStepShapes_of_checkStoreArms true .ret next ht.symm he.symm hsp
        exact ⟨_, rfl,
          hoistStoreArms_wf rs sp next hc ht he hsh.1 hsh.2 hG fun _ _ _ _ hsel' => .ret hsel'⟩
  · rw [hf1] at h1; rw [hf2]; dsimp only at h1 ⊢
    cases hsel : isSelectSigWith true jTs with
    | false => rw [hsel] at h1; simp at h1
    | true =>
      rw [hsel] at h1; simp only [↓reduceIte] at h1 ⊢
      rw [checkStoreArms_eq_of_wf true (.tag jId jTs) next ht he hKey
        (TagD.checkArm_compat hD)] at h1
      cases hsp : checkStoreArms true (.tag jId jTs) next t₂ e₂ with
      | none => rw [hsp] at h1; simp at h1
      | some sp =>
        rw [hsp] at h1
        rw [Option.map_some] at h1
        have h1' := Option.some.inj h1
        subst h1'
        have hsh :=
          hasStoreStepShapes_of_checkStoreArms true (.tag jId jTs) next ht.symm he.symm hsp
        exact ⟨_, rfl, hoistStoreArms_wf jTs sp next hc ht he hsh.1 hsh.2 hG
          fun _ _ _ _ hsel' => .jump hl hsel'⟩
private theorem tryPureJnzDiamond_none_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {D' : Ctx L₁ L₂} (next : Nat) {c₁ : Arg (IVal V₁) .bool} {c₂ : Arg (IVal V₂) .bool}
    {t₁ e₁ : Expr (IVal V₁) (JLabel L₁) rs} {t₂ e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (ht : Wf G D t₁ t₂) (he : Wf G D e₁ e₂) (hD : TagD D D')
    (h1 : tryPureJnzDiamond true next c₁ t₁ e₁ = none) :
    tryPureJnzDiamond true next c₂ t₂ e₂ = none := by
  dsimp only [tryPureJnzDiamond] at h1 ⊢
  rcases findFirstJump_eq_of_wf hD 8 ht with ⟨hf1, hf2⟩ | ⟨jTs, jId, _, _, hf1, hf2, _⟩
  · rw [hf1] at h1; rw [hf2]; dsimp only at h1 ⊢
    cases hsel : isSelectSigWith true rs with
    | false => rfl
    | true =>
      rw [hsel] at h1; simp only [↓reduceIte] at h1 ⊢
      rw [checkArm_eq_of_wf .ret ht (TagD.checkArm_compat hD) 2 4 next,
          checkArm_eq_of_wf .ret he (TagD.checkArm_compat hD) 2 4 next] at h1
      cases h1t : checkArm .ret 2 4 next t₂ with
      | none => rfl
      | some _ =>
        cases h1e : checkArm .ret 2 4 next e₂ with
        | none => rfl
        | some _ => rw [h1t, h1e] at h1; simp at h1
  · rw [hf1] at h1; rw [hf2]; dsimp only at h1 ⊢
    cases hsel : isSelectSigWith true jTs with
    | false => rfl
    | true =>
      rw [hsel] at h1; simp only [↓reduceIte] at h1 ⊢
      rw [checkArm_eq_of_wf (.tag jId jTs) ht (TagD.checkArm_compat hD) 2 4 next,
          checkArm_eq_of_wf (.tag jId jTs) he (TagD.checkArm_compat hD) 2 4 next] at h1
      cases h1t : checkArm (.tag jId jTs) 2 4 next t₂ with
      | none => rfl
      | some _ =>
        cases h1e : checkArm (.tag jId jTs) 2 4 next e₂ with
        | none => rfl
        | some _ => rw [h1t, h1e] at h1; simp at h1
private theorem tryStoreJnzDiamond_none_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {D' : Ctx L₁ L₂} (next : Nat) {c₁ : Arg (IVal V₁) .bool} {c₂ : Arg (IVal V₂) .bool}
    {t₁ e₁ : Expr (IVal V₁) (JLabel L₁) rs} {t₂ e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (ht : Wf G D t₁ t₂) (he : Wf G D e₁ e₂) (hD : TagD D D') (hKey : IKeyEq G)
    (h1 : tryStoreJnzDiamond true next c₁ t₁ e₁ = none) :
    tryStoreJnzDiamond true next c₂ t₂ e₂ = none := by
  dsimp only [tryStoreJnzDiamond] at h1 ⊢
  rcases findFirstJumpStore_eq_of_wf hD 16 ht with ⟨hf1, hf2⟩ | ⟨jTs, jId, _, _, hf1, hf2, _⟩
  · rw [hf1] at h1; rw [hf2]; dsimp only at h1 ⊢
    cases hsel : isSelectSigWith true rs with
    | false => rfl
    | true =>
      rw [hsel] at h1; simp only [↓reduceIte] at h1 ⊢
      rw [checkStoreArms_eq_of_wf true .ret next ht he hKey (TagD.checkArm_compat hD)] at h1
      cases hsp : checkStoreArms true .ret next t₂ e₂ with
      | none => rfl
      | some _ => rw [hsp] at h1; simp at h1
  · rw [hf1] at h1; rw [hf2]; dsimp only at h1 ⊢
    cases hsel : isSelectSigWith true jTs with
    | false => rfl
    | true =>
      rw [hsel] at h1; simp only [↓reduceIte] at h1 ⊢
      rw [checkStoreArms_eq_of_wf true (.tag jId jTs) next ht he hKey
        (TagD.checkArm_compat hD)] at h1
      cases hsp : checkStoreArms true (.tag jId jTs) next t₂ e₂ with
      | none => rfl
      | some _ => rw [hsp] at h1; simp at h1
private theorem tryJnzDiamond_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {next : Nat}
    {c₁ : Arg (IVal V₁) .bool} {c₂ : Arg (IVal V₂) .bool}
    {t₁ e₁ : Expr (IVal V₁) (JLabel L₁) rs} {t₂ e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (hc : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁ e₂)
    (hG : IRelG G' G) (hD : TagD D D') (hKey : IKeyEq G) {r₁ : Expr V₁ L₁ rs}
    (h1 : tryJnzDiamond true next c₁ t₁ e₁ = some r₁) :
    ∃ r₂, tryJnzDiamond true next c₂ t₂ e₂ = some r₂ ∧ Wf G' D' r₁ r₂ := by
  dsimp only [tryJnzDiamond] at h1 ⊢
  cases hp1 : tryPureJnzDiamond true next c₁ t₁ e₁ with
  | some rp₁ =>
    rw [hp1] at h1; injection h1 with h1'; subst h1'
    rcases tryPureJnzDiamond_wf hc ht he hG hD hp1 with ⟨r₂, hp2, hwfR⟩
    rw [hp2]; exact ⟨r₂, rfl, hwfR⟩
  | none =>
    rw [hp1] at h1; rw [tryPureJnzDiamond_none_eq next ht he hD hp1]
    exact tryStoreJnzDiamond_wf hc ht he hG hD hKey h1
private theorem tryJnzDiamond_none_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {D' : Ctx L₁ L₂} (next : Nat) {c₁ : Arg (IVal V₁) .bool} {c₂ : Arg (IVal V₂) .bool}
    {t₁ e₁ : Expr (IVal V₁) (JLabel L₁) rs} {t₂ e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (ht : Wf G D t₁ t₂) (he : Wf G D e₁ e₂) (hD : TagD D D') (hKey : IKeyEq G)
    (h1 : tryJnzDiamond true next c₁ t₁ e₁ = none) :
    tryJnzDiamond true next c₂ t₂ e₂ = none := by
  dsimp only [tryJnzDiamond] at h1 ⊢
  cases hp1 : tryPureJnzDiamond true next c₁ t₁ e₁ with
  | some _ => rw [hp1] at h1; cases h1
  | none =>
    rw [hp1] at h1; rw [tryPureJnzDiamond_none_eq next ht he hD hp1]
    exact tryStoreJnzDiamond_none_eq next ht he hD hKey h1
private theorem tryJnzDiamond_isSome_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {D' : Ctx L₁ L₂} (next : Nat) {c₁ : Arg (IVal V₁) .bool} {c₂ : Arg (IVal V₂) .bool}
    {t₁ e₁ : Expr (IVal V₁) (JLabel L₁) rs} {t₂ e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (_hc : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁ e₂)
    (hD : TagD D D') (hKey : IKeyEq G) :
    (tryJnzDiamond true next c₁ t₁ e₁).isSome = (tryJnzDiamond true next c₂ t₂ e₂).isSome := by
  cases h1 : tryJnzDiamond true next c₁ t₁ e₁ with
  | none => rw [tryJnzDiamond_none_eq next ht he hD hKey h1]; rfl
  | some _ =>
    have hKeySym : IKeyEq G.flip := fun p hp => by
      rcases List.mem_map.1 hp with ⟨q, hq, rfl⟩; exact (hKey q hq).symm
    have hDSym : TagD D.flip D'.flip := fun p hp => by
      rcases List.mem_map.1 hp with ⟨⟨ts, j₁, j₂⟩, hq, rfl⟩
      have hd := hD _ hq
      cases j₁ <;> cases j₂ <;> dsimp only [Ctx.flip] at hd ⊢ <;>
        first
        | exact False.elim hd
        | exact List.mem_map.2 ⟨⟨ts, _, _⟩, hd, rfl⟩
        | exact ⟨hd.1.symm, List.mem_map.2 ⟨⟨ts, _, _⟩, hd.2, rfl⟩⟩
    cases h2 : tryJnzDiamond true next c₂ t₂ e₂ with
    | some _ => rfl
    | none =>
      rw [tryJnzDiamond_none_eq next ht.symm he.symm hDSym hKeySym h2] at h1
      cases h1
private theorem hasShortCand_eq_of_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (bId : Nat) {D : Ctx (JLabel L₁) (JLabel L₂)} {D' : Ctx L₁ L₂}
    (hD : TagD D D') :
    ∀ (fuel next : Nat) {G : Ctx (IVal V₁) (IVal V₂)}
      {b0₁ : Expr (IVal V₁) (JLabel L₁) rs} {b0₂ : Expr (IVal V₂) (JLabel L₂) rs}
      {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs},
    IKeyEq G → Wf G D b0₁ b0₂ → Wf G D e₁ e₂ →
    hasShortCand bId b0₁ fuel next e₁ = hasShortCand bId b0₂ fuel next e₂
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, next, G, b0₁, b0₂, _, _, hKey, hb0, hwf => by
    cases hwf with
    | let_ _ hk =>
      exact hasShortCand_eq_of_wf bId hD fuel (next + _)
        (iKeyEq_dummyIVals hKey _ next)
        (hb0.weaken_G fun _ h => List.mem_append_right _ h)
        (hk (dummyIVals _ next) (dummyIVals _ next))
    | roAddr _ _ | fnAddr _ _ => rfl
    | load _ _ hk =>
      exact hasShortCand_eq_of_wf bId hD fuel (next + 1)
        (IKeyEq.oneSame hKey _ _ (.var next))
        (hb0.weaken_G fun _ h => List.mem_cons_of_mem _ h)
        (hk (.imm default, .var next) (.imm default, .var next))
    | store _ _ hk =>
      exact hasShortCand_eq_of_wf bId hD fuel next hKey hb0 hk
    | call _ _ hk =>
      exact hasShortCand_eq_of_wf bId hD fuel (next + _)
        (iKeyEq_dummyIVals hKey _ next)
        (hb0.weaken_G fun _ h => List.mem_append_right _ h)
        (hk (dummyIVals _ next) (dummyIVals _ next))
    | callTable _ _ _ hk | callInd _ _ hk =>
      exact hasShortCand_eq_of_wf bId hD fuel (next + _)
        (iKeyEq_dummyIVals hKey _ next)
        (hb0.weaken_G fun _ h => List.mem_append_right _ h)
        (hk (dummyIVals _ next) (dummyIVals _ next))
    | jnz hc ht he =>
      dsimp only [hasShortCand]
      rw [noTagJump_eq_of_wf bId hD 32 ht, noTagJump_eq_of_wf bId hD 32 he,
          isJumpTag0_eq_of_wf bId he hD, isJumpTag0_eq_of_wf bId ht hD,
          tryJnzDiamond_isSome_eq next hc ht he hD hKey,
          tryJnzDiamond_isSome_eq next hc ht hb0 hD hKey,
          tryJnzDiamond_isSome_eq next hc hb0 he hD hKey,
          hasShortCand_eq_of_wf bId hD fuel next hKey hb0 ht,
          hasShortCand_eq_of_wf bId hD fuel next hKey hb0 he]
    | jump _ _ | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => rfl
private theorem ifOptShort_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (bId : Nat) {D : Ctx (JLabel L₁) (JLabel L₂)} {D' : Ctx L₁ L₂} (hD : TagD D D') :
    ∀ (fuel next : Nat) {G : Ctx (IVal V₁) (IVal V₂)} {G' : Ctx V₁ V₂}
      {b0₁ : Expr (IVal V₁) (JLabel L₁) rs} {b0₂ : Expr (IVal V₂) (JLabel L₂) rs}
      {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs},
    IKeyEq G → IRelG G' G → Wf G D b0₁ b0₂ → Wf G D e₁ e₂ →
    Wf G' D' (ifOptShort bId b0₁ fuel next e₁) (ifOptShort bId b0₂ fuel next e₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => .hlt
  | fuel + 1, next, G, G', b0₁, b0₂, _, _, hKey, hG, hb0, hwf => by
    cases hwf with
    | let_ hop hk =>
      cases hop with
      | mk code hargs =>
        exact .let_ (.mk code (trel_iout hG hargs)) fun xs₁ xs₂ =>
          ifOptShort_wf bId hD fuel (next + _)
            (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next)
            (hb0.weaken_G fun _ h => List.mem_append_right _ h)
            (hk (freshIVals _ xs₁ next) (freshIVals _ xs₂ next))
    | roAddr sym hk =>
      exact .roAddr sym fun v₁ v₂ =>
        ifOptShort_wf bId hD fuel (next + 1)
          (IKeyEq.oneSame hKey _ _ (.var next)) (hG.freshOne v₁ v₂ next)
          (hb0.weaken_G fun _ h => List.mem_cons_of_mem _ h)
          (hk (.var v₁, .var next) (.var v₂, .var next))
    | fnAddr sym hk =>
      exact .fnAddr sym fun v₁ v₂ =>
        ifOptShort_wf bId hD fuel (next + 1)
          (IKeyEq.oneSame hKey _ _ (.var next)) (hG.freshOne v₁ v₂ next)
          (hb0.weaken_G fun _ h => List.mem_cons_of_mem _ h)
          (hk (.var v₁, .var next) (.var v₂, .var next))
    | load t ha hk =>
      exact .load t (argRel_iout hG ha) fun v₁ v₂ =>
        ifOptShort_wf bId hD fuel (next + 1)
          (IKeyEq.oneSame hKey _ _ (.var next)) (hG.freshOne v₁ v₂ next)
          (hb0.weaken_G fun _ h => List.mem_cons_of_mem _ h)
          (hk (.var v₁, .var next) (.var v₂, .var next))
    | store hv ha hk =>
      exact .store (argRel_iout hG hv) (argRel_iout hG ha)
        (ifOptShort_wf bId hD fuel next hKey hG hb0 hk)
    | call f hargs hk =>
      exact .call f (trel_iout hG hargs) fun xs₁ xs₂ =>
        ifOptShort_wf bId hD fuel (next + _)
          (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next)
          (hb0.weaken_G fun _ h => List.mem_append_right _ h)
          (hk (freshIVals _ xs₁ next) (freshIVals _ xs₂ next))
    | callTable tbl hidx hargs hk =>
      exact .callTable tbl (argRel_iout hG hidx) (trel_iout hG hargs) fun xs₁ xs₂ =>
        ifOptShort_wf bId hD fuel (next + _)
          (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next)
          (hb0.weaken_G fun _ h => List.mem_append_right _ h)
          (hk (freshIVals _ xs₁ next) (freshIVals _ xs₂ next))
    | callInd hfn hargs hk =>
      exact .callInd (argRel_iout hG hfn) (trel_iout hG hargs) fun xs₁ xs₂ =>
        ifOptShort_wf bId hD fuel (next + _)
          (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next)
          (hb0.weaken_G fun _ h => List.mem_append_right _ h)
          (hk (freshIVals _ xs₁ next) (freshIVals _ xs₂ next))
    | stackalloc _ _ _ _ => exact .hlt
    | @jnz _ _ c₁ c₂ t₁ t₂ e₁' e₂' hc ht he =>
      dsimp only [ifOptShort, tryShortJnz]
      have hfb : Wf G' D'
          (.jnz (iout c₁) (ifOptShort bId b0₁ fuel next t₁) (ifOptShort bId b0₁ fuel next e₁'))
          (.jnz (iout c₂) (ifOptShort bId b0₂ fuel next t₂) (ifOptShort bId b0₂ fuel next e₂')) :=
        .jnz (argRel_iout hG hc)
          (ifOptShort_wf bId hD fuel next hKey hG hb0 ht)
          (ifOptShort_wf bId hD fuel next hKey hG hb0 he)
      rw [noTagJump_eq_of_wf bId hD 32 ht, noTagJump_eq_of_wf bId hD 32 he,
          isJumpTag0_eq_of_wf bId he hD, isJumpTag0_eq_of_wf bId ht hD]
      by_cases h1 : (noTagJump 32 bId t₂ && noTagJump 32 bId e₂') = true
      · simp only [h1, ↓reduceIte]
        cases hd1 : tryJnzDiamond true next c₁ t₁ e₁' with
        | some r₁ =>
          rcases tryJnzDiamond_wf hc ht he hG hD hKey hd1 with ⟨r₂, hd2, hwfR⟩
          rw [hd2]; exact hwfR
        | none => rw [tryJnzDiamond_none_eq next ht he hD hKey hd1]; exact hfb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (isJumpTag0 bId e₂' && noTagJump 32 bId t₂) = true
        · simp only [h2, ↓reduceIte]
          cases hd1 : tryJnzDiamond true next c₁ t₁ b0₁ with
          | some r₁ =>
            rcases tryJnzDiamond_wf hc ht hb0 hG hD hKey hd1 with ⟨r₂, hd2, hwfR⟩
            rw [hd2]; exact hwfR
          | none => rw [tryJnzDiamond_none_eq next ht hb0 hD hKey hd1]; exact hfb
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (isJumpTag0 bId t₂ && noTagJump 32 bId e₂') = true
          · simp only [h3, ↓reduceIte]
            cases hd1 : tryJnzDiamond true next c₁ b0₁ e₁' with
            | some r₁ =>
              rcases tryJnzDiamond_wf hc hb0 he hG hD hKey hd1 with ⟨r₂, hd2, hwfR⟩
              rw [hd2]; exact hwfR
            | none => rw [tryJnzDiamond_none_eq next hb0 he hD hKey hd1]; exact hfb
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact hfb
    | @jump _ _ _ j₁ j₂ _ _ hj hargs =>
      have hj' := hD _ hj
      cases j₁ <;> cases j₂ <;> dsimp only [ifOptShort, unwrapJLabel] <;> simp_all
      · exact .jump hj' (trel_iout hG hargs)
      · exact .jump hj'.2 (trel_iout hG hargs)
    | ret hvs => exact .ret (trel_iout hG hvs)
    | exit f hargs => exact .exit f (trel_iout hG hargs)
    | hlt | group _ _ => exact .hlt
private theorem ifOptWith_wf_aux {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (hwf : Wf G D e₁ e₂) :
    IKeyEq G → ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂},
      IRelG G' G → TagD D D' → ∀ depth next,
        Wf G' D' (ifOptWith bitsOnly depth next e₁) (ifOptWith bitsOnly depth next e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro hKey G' D' hG hD depth next
    cases hop with
    | mk code hargs =>
      exact .let_ (.mk code (trel_iout hG hargs)) fun xs₁ xs₂ =>
        ih _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next) hD depth
          (next + _)
  | roAddr sym _ ih =>
    intro hKey G' D' hG hD depth next
    exact .roAddr sym fun v₁ v₂ =>
      ih _ _ (IKeyEq.oneSame hKey _ _ (.var next)) (hG.freshOne v₁ v₂ next) hD depth (next + 1)
  | fnAddr sym _ ih =>
    intro hKey G' D' hG hD depth next
    exact .fnAddr sym fun v₁ v₂ =>
      ih _ _ (IKeyEq.oneSame hKey _ _ (.var next)) (hG.freshOne v₁ v₂ next) hD depth (next + 1)
  | load t ha _ ih =>
    intro hKey G' D' hG hD depth next
    exact .load t (argRel_iout hG ha) fun v₁ v₂ =>
      ih _ _ (IKeyEq.oneSame hKey _ _ (.var next)) (hG.freshOne v₁ v₂ next) hD depth (next + 1)
  | store hv ha _ ih =>
    intro hKey G' D' hG hD depth next
    exact .store (argRel_iout hG hv) (argRel_iout hG ha) (ih hKey hG hD depth next)
  | call f hargs _ ih =>
    intro hKey G' D' hG hD depth next
    exact .call f (trel_iout hG hargs) fun xs₁ xs₂ =>
      ih _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next) hD depth
        (next + _)
  | callTable tbl hidx hargs _ ih =>
    intro hKey G' D' hG hD depth next
    exact .callTable tbl (argRel_iout hG hidx) (trel_iout hG hargs) fun xs₁ xs₂ =>
      ih _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next) hD depth
        (next + _)
  | callInd hfn hargs _ ih =>
    intro hKey G' D' hG hD depth next
    exact .callInd (argRel_iout hG hfn) (trel_iout hG hargs) fun xs₁ xs₂ =>
      ih _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next) hD depth
        (next + _)
  | stackalloc size align _ _ ihb ihk =>
    intro hKey G' D' hG hD depth next
    refine .stackalloc size align (fun p₁ p₂ d₁ d₂ => ?_) (fun xs₁ xs₂ => ?_)
    · have hDb : TagD [⟨_, .outer d₁, .outer d₂⟩] [⟨_, d₁, d₂⟩] := by
        intro p hp
        cases hp with
        | head => exact List.mem_cons_self
        | tail _ h' => exact nomatch h'
      exact ihb (.var p₁, .var next) (.var p₂, .var next) (.outer d₁) (.outer d₂)
        (IKeyEq.oneSame hKey _ _ (.var next)) (hG.freshOne p₁ p₂ next) hDb depth (next + 1)
    · exact ihk _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next) hD depth
        (next + _)
  | @jnz _ _ c₁ c₂ t₁ t₂ e₁' e₂' hc ht he iht ihe =>
    intro hKey G' D' hG hD depth next
    dsimp only [ifOptWith]
    cases bitsOnly
    · exact .jnz (argRel_iout hG hc) (iht hKey hG hD depth next) (ihe hKey hG hD depth next)
    · dsimp only [tryJnzDiamond]
      have hfb : Wf G' D' (.jnz (iout c₁) (ifOptWith true depth next t₁)
          (ifOptWith true depth next e₁'))
          (.jnz (iout c₂) (ifOptWith true depth next t₂) (ifOptWith true depth next e₂')) :=
        .jnz (argRel_iout hG hc) (iht hKey hG hD depth next) (ihe hKey hG hD depth next)
      cases hp1 : tryPureJnzDiamond true next c₁ t₁ e₁' with
      | some r₁ =>
        rcases tryPureJnzDiamond_wf hc ht he hG hD hp1 with ⟨r₂, hp2, hwfR⟩
        rw [hp2]; exact hwfR
      | none =>
        rw [tryPureJnzDiamond_none_eq next ht he hD hp1]; dsimp only
        cases hs1 : tryStoreJnzDiamond true next c₁ t₁ e₁' with
        | some r₁ =>
          rcases tryStoreJnzDiamond_wf hc ht he hG hD hKey hs1 with ⟨r₂, hs2, hwfR⟩
          rw [hs2]; exact hwfR
        | none =>
          rw [tryStoreJnzDiamond_none_eq next ht he hD hKey hs1]
          exact hfb
  | jump hj hargs =>
    intro _ G' D' hG hD depth next
    exact ifOpt_jump_wf _ hj hargs hG hD bitsOnly depth next
  | ret hvs =>
    intro _ G' _ hG _ _ _
    exact .ret (trel_iout hG hvs)
  | exit f hargs =>
    intro _ G' _ hG _ _ _
    exact .exit f (trel_iout hG hargs)
  | hlt =>
    intro _ _ _ _ _ _ _
    exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ hb hk ihb ihk =>
    intro hKey G' D' hG hD depth next
    cases bitsOnly
    · cases sig with
      | nil =>
        refine .group (fun Js₁ Js₂ => WfB.of_get fun i => nomatch i) fun Js₁ Js₂ => ?_
        exact ihk (Js₁.map fun _ l => .outer l) (Js₂.map fun _ l => .outer l)
          hKey hG (TagD.append_outer hD Js₁ Js₂) depth next
      | cons ts sig' =>
        cases sig' with
        | nil =>
          have hchk : checkDiamondWith false depth ts next (k₁ (.loc depth, ())) =
              checkDiamondWith false depth ts next (k₂ (.loc depth, ())) :=
            checkDiamond_eq_of_wf false depth ts (TagD.head_compat hD depth) next hKey
              (hk (.loc depth, ()) (.loc depth, ()))
          dsimp only [ifOptWith]
          refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) fun Js₁ Js₂ => ?_
          · rw [ifOptB_get, ifOptB_get]
            exact ihb (Js₁.map fun _ l => .outer l) (Js₂.map fun _ l => .outer l)
              i _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next)
              (TagD.append_outer hD Js₁ Js₂) (depth + 1) (next + _)
          · rw [hchk]
            cases hplan : checkDiamondWith false depth ts next (k₂ (.loc depth, ())) with
            | none =>
              exact ihk (Js₁.map fun _ l => .outer l) (Js₂.map fun _ l => .outer l)
                hKey hG (TagD.append_outer hD Js₁ Js₂) (depth + 1) next
            | some plan =>
              have hsh_k2 : HasDiamondShape ts plan (k₂ (.outer Js₂.1, ())) :=
                hasDiamondShape_of_checkDiamond false depth ts next plan
                  (hk (.loc depth, ()) (.outer Js₂.1, ())) (hchk.symm ▸ hplan)
              have hwf_out := hk (.outer Js₁.1, ()) (.outer Js₂.1, ())
              have hsh_k1 : HasDiamondShape ts plan (k₁ (.outer Js₁.1, ())) :=
                hasDiamondShape_of_rhs ts plan hwf_out hsh_k2
              exact hoistDiamond_wf List.mem_cons_self plan next hwf_out hsh_k1 hG
        | cons ts₂ rest =>
          refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) fun Js₁ Js₂ => ?_
          · rw [ifOptB_get, ifOptB_get]
            exact ihb (Js₁.map fun _ l => .outer l) (Js₂.map fun _ l => .outer l)
              i _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next)
              (TagD.append_outer hD Js₁ Js₂) (depth + rest.length + 2) (next + _)
          · exact ihk (Js₁.map fun _ l => .outer l) (Js₂.map fun _ l => .outer l)
              hKey hG (TagD.append_outer hD Js₁ Js₂) (depth + rest.length + 2) next
    · cases sig with
      | nil =>
        refine .group (fun Js₁ Js₂ => WfB.of_get fun i => nomatch i) fun Js₁ Js₂ => ?_
        exact ihk (tagLabels depth Js₁) (tagLabels depth Js₂)
          hKey hG (TagD.append_tag hD depth Js₁ Js₂) depth next
      | cons ts sig' =>
        cases sig' with
        | nil =>
          dsimp only [ifOptWith]
          refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) fun Js₁ Js₂ => ?_
          · rw [ifOptB_get, ifOptB_get]
            exact ihb (tagLabels depth Js₁) (tagLabels depth Js₂)
              i _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next)
              (TagD.append_tag hD depth Js₁ Js₂) (depth + 1) (next + _)
          · have hD₁ := TagD.append_tag hD depth Js₁ Js₂
            cases ts with
            | cons _ _ =>
              dsimp only [tryShortGroup]
              exact ihk (tagLabels depth Js₁) (tagLabels depth Js₂) hKey hG hD₁ (depth + 1) next
            | nil =>
              dsimp only [tryShortGroup]
              have hb0_raw := WfB.get (hb (tagLabels depth Js₁) (tagLabels depth Js₂)) .here () ()
              dsimp only [Tup.zip, List.nil_append] at hb0_raw
              have hkt := hk (tagLabels depth Js₁) (tagLabels depth Js₂)
              have hcan : canShortGroup depth (((b₁ (tagLabels depth Js₁)).get .here) ()) next
                  (k₁ (tagLabels depth Js₁)) =
                canShortGroup depth (((b₂ (tagLabels depth Js₂)).get .here) ()) next
                  (k₂ (tagLabels depth Js₂)) := by
                dsimp only [canShortGroup]
                rw [noTagJump_eq_of_wf depth hD₁ 32 hb0_raw, noGroupExpr_eq_of_wf 32 hkt,
                    hasShortCand_eq_of_wf depth hD₁ 32 next hKey hb0_raw hkt]
              rw [hcan]
              cases canShortGroup depth (((b₂ (tagLabels depth Js₂)).get .here) ()) next
                  (k₂ (tagLabels depth Js₂)) with
              | true => exact ifOptShort_wf depth hD₁ 32 next hKey hG hb0_raw hkt
              | false =>
                exact ihk (tagLabels depth Js₁) (tagLabels depth Js₂) hKey hG hD₁ (depth + 1) next
        | cons ts₂ rest =>
          dsimp only [ifOptWith]
          refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) fun Js₁ Js₂ => ?_
          · rw [ifOptB_get, ifOptB_get]
            exact ihb (tagLabels depth Js₁) (tagLabels depth Js₂)
              i _ _ (iKeyEq_freshIVals hKey _ xs₁ xs₂ next) (hG.freshIVals xs₁ xs₂ next)
              (TagD.append_tag hD depth Js₁ Js₂) (depth + rest.length + 2) (next + _)
          · exact ihk (tagLabels depth Js₁) (tagLabels depth Js₂)
              hKey hG (TagD.append_tag hD depth Js₁ Js₂) (depth + rest.length + 2) next
/-- Well-formedness preservation for `ifOptWith`, proved via `Wf.induct`. -/
theorem ifOptWith_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (bitsOnly : Bool) {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (hwf : Wf G D e₁ e₂)
    (hKey : IKeyEq G) {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (hG : IRelG G' G) (hD : OuterD D D') (depth next : Nat) :
    Wf G' D' (ifOptWith bitsOnly depth next e₁) (ifOptWith bitsOnly depth next e₂) :=
  ifOptWith_wf_aux bitsOnly hwf hKey hG (OuterD.to_tagD hD) depth next
/-- Well-formedness preservation for `ifOpt`, proved via `Wf.induct`. -/
theorem ifOpt_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs}
    (hwf : Wf G D e₁ e₂) :
    IKeyEq G → ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂},
      IRelG G' G → OuterD D D' → ∀ depth next,
        Wf G' D' (ifOpt depth next e₁) (ifOpt depth next e₂) :=
  fun hKey {_ _} hG hD depth next => ifOptWith_wf false hwf hKey hG hD depth next
private theorem tryPureJnzDiamond_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {depth next : Nat} {ρ : FEnv} {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
    {c₁ : Arg (IVal Val) .bool} {c₂ : Arg Val .bool}
    {t₁ e₁' : Expr (IVal Val) (JLabel Cont) rs} {t₂ e₂' : Expr Val Cont rs}
    (hc : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁' e₂')
    (hD : TagContD depth D) (hG : IGood ρ next G) {m : Mem 64}
    (hw : wp Γ Q X (.jnz c₂ t₂ e₂') m) {res : Expr Val Cont rs}
    (hp : tryPureJnzDiamond true next c₁ t₁ e₁' = some res) :
    wp Γ Q X res m := by
  dsimp only [tryPureJnzDiamond] at hp
  cases hff : findFirstJump 8 t₁ with
  | none =>
    rw [hff] at hp; dsimp only at hp
    cases hsel : isSelectSigWith true rs <;> rw [hsel] at hp
    · simp at hp
    · cases h1 : checkArm .ret 2 4 next t₁ with
      | none => rw [h1] at hp; simp at hp
      | some resT =>
        cases h2 : checkArm .ret 2 4 next e₁' with
        | none => rw [h1, h2] at hp; simp at hp
        | some resE =>
          rw [h1, h2] at hp; simp only [↓reduceIte, Option.some.injEq] at hp
          subst hp
          have hspT := armSpec_of_checkArm_ret ht h1
          have hspE := armSpec_of_checkArm_ret he h2
          exact hoistJnzArms_wp .ret (isSelectSigWith_imp true rs hsel) resT.1 resE.1 next
            hc ht he hspT hspE hG hw fun sel hs => by simpa [TermTarget.wp, wp] using hs
  | some tgt =>
    rcases tgt with ⟨jTs, jId, jLbl⟩
    rw [hff] at hp; dsimp only at hp
    cases hsel : isSelectSigWith true jTs <;> rw [hsel] at hp
    · simp at hp
    · cases h1 : checkArm (.tag jId jTs) 2 4 next t₁ with
      | none => rw [h1] at hp; simp at hp
      | some resT =>
        cases h2 : checkArm (.tag jId jTs) 2 4 next e₁' with
        | none => rw [h1, h2] at hp; simp at hp
        | some resE =>
          rw [h1, h2] at hp; simp only [↓reduceIte, Option.some.injEq] at hp
          subst hp
          have hj := findFirstJump_mem_of_wf depth hD 8 ht hff
          have hspT := armSpec_of_checkArm_tag jId jLbl jLbl depth ht hD hj h1
          have hspE := armSpec_of_checkArm_tag jId jLbl jLbl depth he hD hj h2
          exact hoistJnzArms_wp (.jump jLbl) (isSelectSigWith_imp true jTs hsel)
            resT.1 resE.1 next hc ht he hspT hspE hG hw fun sel hs => hs
private theorem tryStoreJnzDiamond_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {depth next : Nat} {ρ : FEnv} {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
    {c₁ : Arg (IVal Val) .bool} {c₂ : Arg Val .bool}
    {t₁ e₁' : Expr (IVal Val) (JLabel Cont) rs} {t₂ e₂' : Expr Val Cont rs}
    (hc : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁' e₂')
    (hD : TagContD depth D) (hG : IGood ρ next G) {m : Mem 64}
    (hw : wp Γ Q X (.jnz c₂ t₂ e₂') m) {res : Expr Val Cont rs}
    (hs : tryStoreJnzDiamond true next c₁ t₁ e₁' = some res) :
    wp Γ Q X res m := by
  dsimp only [tryStoreJnzDiamond] at hs
  cases hff : findFirstJumpStore 16 t₁ with
  | none =>
    rw [hff] at hs; dsimp only at hs
    cases hsel : isSelectSigWith true rs <;> rw [hsel] at hs
    · simp at hs
    · simp only [↓reduceIte] at hs
      cases hsp : checkStoreArms true .ret next t₁ e₁' <;> rw [hsp] at hs
      · cases hs
      · rename_i sp
        simp only [Option.map_some, Option.some.injEq] at hs
        subst hs
        have hspec := storeDiamondSpec_of_checkStoreArms_ret true next ρ ht he
          (symGIn_of_iGood hG) hsp
        exact hoistStoreArms_wp .ret (isSelectSigWith_imp true rs hsel) sp next hc ht he hspec hG
          hw fun sel _ hs' => by simpa [TermTarget.wp, wp] using hs'
  | some tgt =>
    rcases tgt with ⟨jTs, jId, jLbl⟩
    rw [hff] at hs; dsimp only at hs
    cases hsel : isSelectSigWith true jTs <;> rw [hsel] at hs
    · simp at hs
    · simp only [↓reduceIte] at hs
      cases hsp : checkStoreArms true (.tag jId jTs) next t₁ e₁' <;> rw [hsp] at hs
      · cases hs
      · rename_i sp
        simp only [Option.map_some, Option.some.injEq] at hs
        subst hs
        have hj := findFirstJumpStore_mem_of_wf depth hD 16 ht hff
        have hspec := storeDiamondSpec_of_checkStoreArms_tag true jId jLbl jLbl depth next ρ
          ht he hD hj (symGIn_of_iGood hG) hsp
        exact hoistStoreArms_wp (.jump jLbl) (isSelectSigWith_imp true jTs hsel) sp next
          hc ht he hspec hG hw fun sel _ hs' => hs'
private theorem ifOptWith_wp_aux {Γ : Env} {rs : List Ty}
    (bitsOnly : Bool) {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
    {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {depth}, TagContD depth D → ∀ next ρ, IGood ρ next G →
    ∀ {Q : Post rs} {X : XPost} m,
    wp Γ Q X e₂ m → wp Γ Q X (ifOptWith bitsOnly depth next e₁) m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro depth hD next ρ hG Q X m hw
    cases hop with
    | @mk _ _ code _ args₂ hargs =>
      dsimp only [ifOptWith, wp, Op.wp] at hw ⊢
      rw [TRel.iout_vals hG hargs]
      exact OpCode.wp_mono code (vals args₂) (fun r hr =>
        ih (freshIVals _ r next) r hD (next + _) (fupdTup ρ next r)
          (hG.freshIVals r) m hr) hw
  | roAddr _ _ _ | fnAddr _ _ _ => intro _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | load t ha _ ih =>
    intro depth hD next ρ hG Q X m ⟨v, hv, hk⟩; dsimp only [ifOptWith, wp]
    rw [argRel_iout_val hG ha]
    exact ⟨v, hv, ih (.var v, .var next) v hD (next + 1) (fupd ρ next v) (hG.freshOne v) m hk⟩
  | store hv ha _ ih =>
    intro depth hD next ρ hG Q X m ⟨hok, hk⟩; dsimp only [ifOptWith, wp]
    rw [argRel_iout_val hG hv, argRel_iout_val hG ha]; exact ⟨hok, ih hD next ρ hG _ hk⟩
  | call f hargs _ ih =>
    intro depth hD next ρ hG Q X m ⟨P, E, hΓ, hP, hE⟩; dsimp only [ifOptWith, wp]
    rw [TRel.iout_vals hG hargs]
    exact ⟨P, E, hΓ, fun r m' hp =>
      ih (freshIVals _ r next) r hD (next + _) (fupdTup ρ next r) (hG.freshIVals r) m' (hP r m' hp),
      hE⟩
  | callTable tbl hidx hargs _ ih =>
    intro depth hD next ρ hG Q X m ⟨f, hf, P, E, hΓ, hP, hE⟩; dsimp only [ifOptWith, wp]
    rw [argRel_iout_val hG hidx, TRel.iout_vals hG hargs]
    exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
      ih (freshIVals _ r next) r hD (next + _) (fupdTup ρ next r) (hG.freshIVals r) m' (hP r m' hp),
      hE⟩
  | callInd _ _ _ _ => intro _ _ _ _ _ _ _ _ hw; exact False.elim hw
  | @stackalloc _ _ size align ts _ _ _ k₂ _ _ ihb ihk =>
    intro depth hD next ρ hG Q X m ⟨hok, hw⟩
    dsimp only [ifOptWith, wp]
    refine ⟨hok, fun p bs hal hlen m_all hm done hd₂ => ?_⟩
    have hd₁ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₂ res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ =>
        hd₂ res m_out ⟨m', hm',
          ihk (freshIVals _ res next) res hD (next + _) (fupdTup ρ next res)
            (hG.freshIVals res) m' hk⟩
    have hDb : TagContD depth [⟨ts, .outer done, done⟩] :=
      OuterContD.to_tagContD (fun q hq => by
        cases hq with | head => rfl | tail _ h' => exact nomatch h') depth
    exact ihb (.var p, .var next) p (.outer done) done hDb (next + 1) (fupd ρ next (t := i64) p)
      (hG.freshOne (t := i64) p) m_all (hw p bs hal hlen m_all hm done hd₁)
  | @jnz _ _ c₁ c₂ t₁ t₂ e₁' e₂' hc ht he iht ihe =>
    intro depth hD next ρ hG Q X m hw
    have hfb : wp Γ Q X (.jnz (iout c₁) (ifOptWith bitsOnly depth next t₁)
        (ifOptWith bitsOnly depth next e₁')) m := by
      dsimp only [wp] at hw ⊢
      rw [argRel_iout_val hG hc]
      exact ⟨fun h => iht hD next ρ hG m (hw.1 h), fun h => ihe hD next ρ hG m (hw.2 h)⟩
    dsimp only [ifOptWith]
    cases bitsOnly
    · exact hfb
    · dsimp only [tryJnzDiamond]
      cases hp : tryPureJnzDiamond true next c₁ t₁ e₁' with
      | some res => exact tryPureJnzDiamond_wp hc ht he hD hG hw hp
      | none =>
        cases hs : tryStoreJnzDiamond true next c₁ t₁ e₁' with
        | some res => exact tryStoreJnzDiamond_wp hc ht he hD hG hw hs
        | none => exact hfb
  | jump hj hargs =>
    intro depth hD next ρ hG Q X m hw
    exact ifOpt_jump_wp hj hargs hD hG hw
  | ret hvs =>
    intro _ _ _ ρ hG Q X m hw
    dsimp only [ifOptWith, wp] at hw ⊢
    rw [TRel.iout_vals hG hvs]
    exact hw
  | exit f hargs =>
    intro _ _ _ ρ hG Q X m hw
    dsimp only [ifOptWith, wp] at hw ⊢
    rw [TRel.iout_vals hG hargs]
    exact hw
  | hlt =>
    intro _ _ _ _ _ _ _ _ hw
    exact hw
  | @group G D sig b₁ b₂ k₁ k₂ hb hk ihb ihk =>
    intro depth hD next ρ hG Q X m hw
    cases bitsOnly
    · cases sig with
      | nil =>
        dsimp only [ifOptWith, wp] at hw ⊢
        intro Js hclosed
        refine ihk (Js.map fun _ l => .outer l) Js (TagContD.append_outer hD Js) next ρ hG
          m (hw Js ?_)
        rw [closed_iff] at hclosed ⊢
        intro _ i
        exact nomatch i
      | cons ts sig' =>
        cases sig' with
        | nil =>
          dsimp only [ifOptWith, wp] at hw ⊢
          intro Js hclosed
          have hclosed₂ : Closed Γ Q X (b₂ Js) Js := by
            rw [closed_iff] at hclosed ⊢
            intro ts' i xs m' hb'
            apply hclosed i xs m'
            rw [ifOptB_get]
            exact ihb (Js.map fun _ l => .outer l) Js i (freshIVals ts' xs next) xs
              ((TagContD.append_outer hD Js).mono (Nat.le_succ _)) (next + ts'.length)
              (fupdTup ρ next xs) (hG.freshIVals xs) m' hb'
          have hw₂ := hw Js hclosed₂
          cases hplan : checkDiamondWith false depth ts next (k₁ (.loc depth, ())) with
          | none =>
            exact ihk (Js.map fun _ l => .outer l) Js
              ((TagContD.append_outer hD Js).mono (Nat.le_succ _)) next ρ hG m hw₂
          | some plan =>
            have hsp := diamondSpec_of_checkDiamond false depth Js.1 depth next ρ plan hD
              (hk (.loc depth, ()) Js) (symGIn_of_iGood hG) hplan
            exact hoistDiamond_wp Js.1 plan next (hk (.outer Js.1, ()) Js) hsp hG m hw₂
        | cons ts₂ rest =>
          dsimp only [ifOptWith, wp] at hw ⊢
          intro Js hclosed
          refine ihk (Js.map fun _ l => .outer l) Js
            ((TagContD.append_outer hD Js).mono (show depth ≤ depth + rest.length + 2 by omega))
            next ρ hG m (hw Js ?_)
          rw [closed_iff] at hclosed ⊢
          intro ts' i xs m' hb'
          apply hclosed i xs m'
          rw [ifOptB_get]
          exact ihb (Js.map fun _ l => .outer l) Js i (freshIVals ts' xs next) xs
            ((TagContD.append_outer hD Js).mono
              (show depth ≤ depth + rest.length + 2 by omega))
            (next + ts'.length) (fupdTup ρ next xs) (hG.freshIVals xs) m' hb'
    · cases sig with
      | nil =>
        dsimp only [ifOptWith, wp] at hw ⊢
        intro Js hclosed
        refine ihk (tagLabels depth Js) Js (TagContD.append_tag hD Js) next ρ hG m (hw Js ?_)
        rw [closed_iff] at hclosed ⊢
        intro _ i; exact nomatch i
      | cons ts sig' =>
        cases sig' with
        | nil =>
          dsimp only [ifOptWith, wp] at hw ⊢
          intro Js hclosed
          have hclosed_out : Closed Γ Q X (b₂ Js) Js := by
            rw [closed_iff] at hclosed ⊢
            intro ts' i xs m' hb'
            apply hclosed i xs m'
            rw [ifOptB_get]
            exact ihb (tagLabels depth Js) Js i (freshIVals ts' xs next) xs
              (TagContD.append_tag hD Js) (next + ts'.length)
              (fupdTup ρ next xs) (hG.freshIVals xs) m' hb'
          cases ts with
          | cons _ _ =>
            dsimp only [tryShortGroup]
            exact ihk (tagLabels depth Js) Js (TagContD.append_tag hD Js) next ρ hG m
              (hw Js hclosed_out)
          | nil =>
            dsimp only [tryShortGroup]
            cases hcan : canShortGroup depth (((b₁ (tagLabels depth Js)).get .here) ()) next
                (k₁ (tagLabels depth Js)) with
            | false =>
              exact ihk (tagLabels depth Js) Js (TagContD.append_tag hD Js) next ρ hG m
                (hw Js hclosed_out)
            | true =>
              rcases Js with ⟨J_out, ⟨⟩⟩
              dsimp only [id]
              simp only [canShortGroup, Bool.and_eq_true] at hcan
              let b0₁ := ((b₁ (tagLabels depth (J_out, ()))).get .here) ()
              let b0_out := ((b₂ (J_out, ())).get .here) ()
              let J_src : Cont [] := fun u m' => wp Γ Q X b0_out m' ∧ J_out u m'
              let Js_src : Tup Cont [[]] := (J_src, ())
              have hb0_out : Wf G (⟨[], .tag depth J_out, J_out⟩ :: D) b0₁ b0_out := by
                have h := WfB.get (hb (tagLabels depth (J_out, ())) (J_out, ())) .here () ()
                dsimp only [Tup.zip, List.nil_append] at h
                exact h
              have hb0_src : Wf G (⟨[], .tag depth J_out, J_src⟩ :: D) b0₁
                  (((b₂ Js_src).get .here) ()) := by
                have h := WfB.get (hb (tagLabels depth (J_out, ())) Js_src) .here () ()
                dsimp only [Tup.zip, List.nil_append] at h
                exact h
              have hrel : RelContD (⟨[], .tag depth J_out, J_src⟩ :: D)
                  (⟨[], .tag depth J_out, J_out⟩ :: D) :=
                RelContD.of_short hD (fun _ _ h => h.2)
              have hclosed_src : Closed Γ Q X (b₂ Js_src) Js_src := by
                rw [closed_iff]
                intro ts' i xs m' hbm
                cases i with
                | here =>
                  cases xs
                  have hbout : wp Γ Q X b0_out m' :=
                    wp_rel_mono b0₁ hb0_src hb0_out hrel hG hbm
                  have hjout : J_out () m' := by
                    rw [closed_iff] at hclosed_out
                    exact hclosed_out .here () m' hbout
                  exact ⟨hbout, hjout⟩
                | there i => nomatch i
              have hkt_src : Wf G (⟨[], .tag depth J_out, J_src⟩ :: D)
                  (k₁ (tagLabels depth (J_out, ()))) (k₂ Js_src) := by
                simpa [tagLabels, Tup.zip] using hk (tagLabels depth (J_out, ())) Js_src
              exact ifOptShort_wp hD hcan.1.1 (fun _ _ h => h) 32 hcan.1.2
                hkt_src hkt_src hb0_out hG (hw Js_src hclosed_src)
        | cons ts₂ rest =>
          dsimp only [ifOptWith, wp] at hw ⊢
          intro Js hclosed
          refine ihk (tagLabels depth Js) Js (TagContD.append_tag hD Js) next ρ hG m (hw Js ?_)
          rw [closed_iff] at hclosed ⊢
          intro ts' i xs m' hb'
          apply hclosed i xs m'
          rw [ifOptB_get]
          exact ihb (tagLabels depth Js) Js i (freshIVals ts' xs next) xs
            (TagContD.append_tag hD Js) (next + ts'.length)
            (fupdTup ρ next xs) (hG.freshIVals xs) m' hb'

/-- Weakest-precondition refinement for `ifOptWith`, proved via `Wf.induct`. -/
theorem ifOptWith_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (bitsOnly : Bool) {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
    {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    OuterContD D → ∀ depth next ρ, IGood ρ next G → ∀ m,
    wp Γ Q X e₂ m → wp Γ Q X (ifOptWith bitsOnly depth next e₁) m :=
  fun hD depth next ρ hG m hw =>
    ifOptWith_wp_aux bitsOnly hwf (OuterContD.to_tagContD hD depth) next ρ hG m hw

/-- Weakest-precondition refinement for `ifOpt`, proved via `Wf.induct`. -/
theorem ifOpt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
    {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    OuterContD D → ∀ depth next ρ, IGood ρ next G → ∀ m,
    wp Γ Q X e₂ m → wp Γ Q X (ifOpt depth next e₁) m :=
  ifOptWith_wp false hwf

end LeanQbe.T
