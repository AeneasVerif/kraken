module

public import LeanQbe.T.CondThreadOptLemmas0
import LeanQbe.T.PassEnvKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas

/-!
# Soundness Proofs for `CondThreadOpt` — Part 1 (`pathCondOpt_wf` & `rewriteCTAux_wf`)

Completes `pcStep_rel`, `pathCondOpt_wf`, `pathCondOpt_callsOk`, `Func.pathCondOptCore_*`,
`EvalThreadCases`, and relational well-formedness for `condThreadPass` through `rewriteCTAux_wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open CondThreadOpt

namespace CondThreadOptImpl

section
variable {V₁ V₂ : Ty → Type}

private theorem trel_cons_inv {f g : Ty → Type} {R : ∀ t, f t → g t → Prop} {t : Ty} {ts : List Ty}
    {xs : Tup f (t :: ts)} {ys : Tup g (t :: ts)}
    (h : TRel (as := t :: ts) R xs ys) : R t xs.1 ys.1 ∧ TRel R xs.2 ys.2 := by
  cases h with | cons ha hr => exact ⟨ha, hr⟩

private theorem pcStep_binBool_id_rel {G' : Ctx V₁ V₂} (code : OpCode [.bool, .bool] [.bool])
    {v₁ : V₁ .bool} {v₂ : V₂ .bool} {u₁ : V₁ .bool} {u₂ : V₂ .bool}
    (hma : ⟨.bool, v₁, v₂⟩ ∈ G') (hmb : ⟨.bool, u₁, u₂⟩ ∈ G')
    (cond : Bool) {e₁ : PVal V₁ .bool} {e₂ : PVal V₂ .bool} (he : PRelVal G' e₁ e₂)
    {w₁ : Tup V₁ [.bool] → Tup (PVal V₁) [.bool]} {w₂ : Tup V₂ [.bool] → Tup (PVal V₂) [.bool]}
    (hw : ∀ xs₁ xs₂, TRel (fun _ => PRelVal (Tup.zip xs₁ xs₂ ++ G')) (w₁ xs₁) (w₂ xs₂)) :
    PStepRel G'
      (if cond = true then .elim (e₁, ()) else .emit ⟨code, (.var v₁, .var u₁, ())⟩ w₁)
      (if cond = true then .elim (e₂, ()) else .emit ⟨code, (.var v₂, .var u₂, ())⟩ w₂) := by
  cases cond with
  | true => exact .elim (.cons he .nil)
  | false => exact .emit (.mk _ (.cons (.var hma) (.cons (.var hmb) .nil))) hw

private theorem pcStep_andBool_rel {G' : Ctx V₁ V₂} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : PRelG G' G) (F : List BoolFact) (next : Nat)
    {a₁ b₁ : Arg (PVal V₁) .bool} {a₂ b₂ : Arg (PVal V₂) .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) :
    PStepRel G' (pcStepAux (.and .bool) (a₁, b₁, ()) F next)
      (pcStepAux (.and .bool) (a₂, b₂, ()) F next) := by
  obtain ⟨hoa, hia⟩ := argRel_resolveBoolArg hG F ha
  obtain ⟨hob, hib⟩ := argRel_resolveBoolArg hG F hb
  have hva := argRel_resolveBoolArg_rel hG F ha; have hvb := argRel_resolveBoolArg_rel hG F hb
  dsimp only [pcStepAux]
  generalize pOut (resolveBoolArg F a₁) = xa₁ at hoa ⊢
  generalize pOut (resolveBoolArg F a₂) = xa₂ at hoa ⊢
  generalize pOut (resolveBoolArg F b₁) = xb₁ at hob ⊢
  generalize pOut (resolveBoolArg F b₂) = xb₂ at hob ⊢
  cases hoa with
  | var hma =>
    cases hob with
    | var hmb =>
      rw [hia, hib]
      exact pcStep_binBool_id_rel (.and .bool) hma hmb _ hva
        (fun xs₁ xs₂ => wrapBool_rel _ _ _ xs₁ xs₂)
    | imm cb =>
      cases cb
      · exact .elim (.cons (pRelVal_imm false) .nil)
      · exact .elim (.cons hva .nil)
  | imm ca =>
    cases hob with
    | var _ =>
      cases ca
      · exact .elim (.cons (pRelVal_imm false) .nil)
      · exact .elim (.cons hvb .nil)
    | imm cb =>
      cases ca <;> cases cb <;>
        first | exact .elim (.cons (pRelVal_imm false) .nil) | exact .elim (.cons hvb .nil)

private theorem pcStep_orBool_rel {G' : Ctx V₁ V₂} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : PRelG G' G) (F : List BoolFact) (next : Nat)
    {a₁ b₁ : Arg (PVal V₁) .bool} {a₂ b₂ : Arg (PVal V₂) .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) :
    PStepRel G' (pcStepAux (.or .bool) (a₁, b₁, ()) F next)
      (pcStepAux (.or .bool) (a₂, b₂, ()) F next) := by
  obtain ⟨hoa, hia⟩ := argRel_resolveBoolArg hG F ha
  obtain ⟨hob, hib⟩ := argRel_resolveBoolArg hG F hb
  have hva := argRel_resolveBoolArg_rel hG F ha; have hvb := argRel_resolveBoolArg_rel hG F hb
  dsimp only [pcStepAux]
  generalize pOut (resolveBoolArg F a₁) = xa₁ at hoa ⊢
  generalize pOut (resolveBoolArg F a₂) = xa₂ at hoa ⊢
  generalize pOut (resolveBoolArg F b₁) = xb₁ at hob ⊢
  generalize pOut (resolveBoolArg F b₂) = xb₂ at hob ⊢
  cases hoa with
  | var hma =>
    cases hob with
    | var hmb =>
      rw [hia, hib]
      exact pcStep_binBool_id_rel (.or .bool) hma hmb _ hva
        (fun xs₁ xs₂ => wrapBool_rel _ _ _ xs₁ xs₂)
    | imm cb =>
      cases cb
      · exact .elim (.cons hva .nil)
      · exact .elim (.cons (pRelVal_imm true) .nil)
  | imm ca =>
    cases hob with
    | var _ =>
      cases ca
      · exact .elim (.cons hvb .nil)
      · exact .elim (.cons (pRelVal_imm true) .nil)
    | imm cb =>
      cases ca <;> cases cb <;>
        first | exact .elim (.cons hvb .nil) | exact .elim (.cons (pRelVal_imm true) .nil)

private theorem pcStep_xorBool_rel {G' : Ctx V₁ V₂} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : PRelG G' G) (F : List BoolFact) (next : Nat)
    {a₁ b₁ : Arg (PVal V₁) .bool} {a₂ b₂ : Arg (PVal V₂) .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) :
    PStepRel G' (pcStepAux (.xor .bool) (a₁, b₁, ()) F next)
      (pcStepAux (.xor .bool) (a₂, b₂, ()) F next) := by
  obtain ⟨hoa, hia⟩ := argRel_resolveBoolArg hG F ha
  obtain ⟨hob, hib⟩ := argRel_resolveBoolArg hG F hb
  have hva := argRel_resolveBoolArg_rel hG F ha; have hvb := argRel_resolveBoolArg_rel hG F hb
  dsimp only [pcStepAux]
  generalize pOut (resolveBoolArg F a₁) = xa₁ at hoa ⊢
  generalize pOut (resolveBoolArg F a₂) = xa₂ at hoa ⊢
  generalize pOut (resolveBoolArg F b₁) = xb₁ at hob ⊢
  generalize pOut (resolveBoolArg F b₂) = xb₂ at hob ⊢
  cases hoa with
  | var hma =>
    cases hob with
    | var hmb =>
      rw [hia, hib]
      exact pcStep_binBool_id_rel (.xor .bool) hma hmb _ (pRelVal_imm false)
        (fun xs₁ xs₂ => trel_freshPVals_rel xs₁ xs₂ next)
    | imm cb =>
      cases cb
      · exact .elim (.cons hva .nil)
      · rw [hia]
        exact .emit (.mk _ (.cons (.var hma) (.cons (ArgRel.imm (t := .bool) true) .nil)))
          fun xs₁ xs₂ => wrapBool_rel _ _ _ xs₁ xs₂
  | imm ca =>
    cases hob with
    | var hmb =>
      cases ca
      · exact .elim (.cons hvb .nil)
      · rw [hib]
        exact .emit (.mk _ (.cons (ArgRel.imm (t := .bool) true) (.cons (.var hmb) .nil)))
          fun xs₁ xs₂ => wrapBool_rel _ _ _ xs₁ xs₂
    | imm cb => cases ca <;> cases cb <;> exact .elim (.cons (pRelVal_imm _) .nil)

private theorem pcStep_ext_rel {G' : Ctx V₁ V₂} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : PRelG G' G) (F : List BoolFact) (next m n : Nat) (kind : ExtKind)
    {a₁ : Arg (PVal V₁) (.bits m)} {a₂ : Arg (PVal V₂) (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    PStepRel G'
      (pcStepAux (match kind with | .zext => .zext m n | .sext => .sext m n) (a₁, ()) F next)
      (pcStepAux (match kind with | .zext => .zext m n | .sext => .sext m n) (a₂, ()) F next) := by
  cases kind <;> dsimp only [pcStepAux] <;> rw [pRelArg_pFKey_eq hG ha] <;>
    (by_cases hm : m ≤ n
     · rw [dite_eq_left hm, dite_eq_left hm]
       cases pFKey _ with
       | some sk =>
         exact .emit (.mk _ (.cons (argRel_pRel hG ha).1 .nil))
           fun xs₁ xs₂ => wrapExt_rel next _ m n hm sk xs₁ xs₂
       | none =>
         exact .emit (.mk _ (.cons (argRel_pRel hG ha).1 .nil))
           fun xs₁ xs₂ => trel_freshPVals_rel xs₁ xs₂ next
     · rw [dite_eq_right hm, dite_eq_right hm]
       exact .emit (.mk _ (.cons (argRel_pRel hG ha).1 .nil))
         fun xs₁ xs₂ => trel_freshPVals_rel xs₁ xs₂ next)

private theorem pcStep_cmpBits_rel {G' : Ctx V₁ V₂} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : PRelG G' G) (F : List BoolFact) (next : Nat) (o : CmpOp) (w : Nat)
    {a₁ b₁ : Arg (PVal V₁) (.bits w)} {a₂ b₂ : Arg (PVal V₂) (.bits w)}
    (ha : ArgRel G (.bits w) a₁ a₂) (hb : ArgRel G (.bits w) b₁ b₂) :
    PStepRel G' (pcStepAux (.cmp o (.bits w)) (a₁, b₁, ()) F next)
      (pcStepAux (.cmp o (.bits w)) (a₂, b₂, ()) F next) := by
  have hiea := pRelArg_imm?_eq (argRel_pRel hG ha).1
  have hieb := pRelArg_imm?_eq (argRel_pRel hG hb).1
  cases h2a : (pOut a₂).imm? with
  | none =>
    rw [pcStepAux_cmpBits_n_ F next o (hiea.trans h2a), pcStepAux_cmpBits_n_ F next o h2a]
    exact pcCmpBitsSym_rel hG F next o o ha hb ha hb
  | some _ =>
    cases h2b : (pOut b₂).imm? with
    | none =>
      rw [pcStepAux_cmpBits_sn F next o (hiea.trans h2a) (hieb.trans h2b),
        pcStepAux_cmpBits_sn F next o h2a h2b]
      exact pcCmpBitsSym_rel hG F next o o.swap ha hb hb ha
    | some _ =>
      rw [pcStepAux_cmpBits_ss F next o (hiea.trans h2a) (hieb.trans h2b),
        pcStepAux_cmpBits_ss F next o h2a h2b]
      exact .elim (.cons (pRelVal_imm _) .nil)

private theorem pcStep_cmpBool_rel {G' : Ctx V₁ V₂} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : PRelG G' G) (F : List BoolFact) (next : Nat) (o : CmpOp)
    {a₁ b₁ : Arg (PVal V₁) .bool} {a₂ b₂ : Arg (PVal V₂) .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) :
    PStepRel G' (pcStepAux (.cmp o .bool) (a₁, b₁, ()) F next)
      (pcStepAux (.cmp o .bool) (a₂, b₂, ()) F next) := by
  obtain ⟨hoa, hia⟩ := argRel_resolveBoolArg hG F ha
  obtain ⟨hob, hib⟩ := argRel_resolveBoolArg hG F hb
  have hva := argRel_resolveBoolArg_rel hG F ha; have hvb := argRel_resolveBoolArg_rel hG F hb
  have hiea := pRelArg_imm?_eq hoa; have hieb := pRelArg_imm?_eq hob
  cases h2a : (pOut (resolveBoolArg F a₂)).imm? with
  | none =>
    rw [pcStepAux_cmpBool_tail F next o (Or.inl (hiea.trans h2a)),
      pcStepAux_cmpBool_tail F next o (Or.inl h2a)]
    exact pcCmpBoolTail_rel F next o hoa hia hob hib hva hvb
  | some _ =>
    cases h2b : (pOut (resolveBoolArg F b₂)).imm? with
    | none =>
      rw [pcStepAux_cmpBool_tail F next o (Or.inr (hieb.trans h2b)),
        pcStepAux_cmpBool_tail F next o (Or.inr h2b)]
      exact pcCmpBoolTail_rel F next o hoa hia hob hib hva hvb
    | some _ =>
      rw [pcStepAux_cmpBool_ss F next o (hiea.trans h2a) (hieb.trans h2b),
        pcStepAux_cmpBool_ss F next o h2a h2b]
      exact .elim (.cons (pRelVal_imm _) .nil)

public theorem pcStep_rel {G' : Ctx V₁ V₂} {G : Ctx (PVal V₁) (PVal V₂)} (hG : PRelG G' G)
    (F : List BoolFact) (next : Nat) {sig ts : List Ty} (code : OpCode sig ts)
    {args₁ : Tup (Arg (PVal V₁)) sig} {args₂ : Tup (Arg (PVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) :
    PStepRel G' (pcStepAux code args₁ F next) (pcStepAux code args₂ F next) := by
  cases pcStepAux_cases code with
  | copy _ =>
    rcases args₁ with ⟨_, ⟨⟩⟩; rcases args₂ with ⟨_, ⟨⟩⟩; dsimp only [pcStepAux]
    cases (trel_cons_inv hargs).1 with
    | var h => exact .elim (.cons (hG _ h) .nil)
    | imm c => exact .elim (.cons ⟨.imm c, rfl⟩ .nil)
  | notBool =>
    rcases args₁ with ⟨_, ⟨⟩⟩; rcases args₂ with ⟨_, ⟨⟩⟩
    obtain ⟨ho, hi⟩ := argRel_resolveBoolArg hG F (trel_cons_inv hargs).1
    dsimp only [pcStepAux]; rw [hi]
    generalize pOut (resolveBoolArg F _) = x₁ at ho ⊢
    generalize pOut (resolveBoolArg F _) = x₂ at ho ⊢
    cases ho with
    | var hm => exact .emit (.mk _ (.cons (.var hm) .nil)) fun xs₁ xs₂ => wrapBool_rel _ _ _ xs₁ xs₂
    | imm c => exact .elim (.cons (pRelVal_imm (!c)) .nil)
  | andBool =>
    rcases args₁ with ⟨_, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, ⟨⟩⟩
    have ⟨ha, hr⟩ := trel_cons_inv hargs; exact pcStep_andBool_rel hG F next ha (trel_cons_inv hr).1
  | orBool =>
    rcases args₁ with ⟨_, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, ⟨⟩⟩
    have ⟨ha, hr⟩ := trel_cons_inv hargs; exact pcStep_orBool_rel hG F next ha (trel_cons_inv hr).1
  | xorBool =>
    rcases args₁ with ⟨_, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, ⟨⟩⟩
    have ⟨ha, hr⟩ := trel_cons_inv hargs; exact pcStep_xorBool_rel hG F next ha (trel_cons_inv hr).1
  | select _ =>
    rcases args₁ with ⟨_, _, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, _, ⟨⟩⟩
    have ⟨hc, hr1⟩ := trel_cons_inv hargs; have ⟨hx, hr2⟩ := trel_cons_inv hr1
    have hy := (trel_cons_inv hr2).1
    obtain ⟨hoc, _⟩ := argRel_resolveBoolArg hG F hc
    dsimp only [pcStepAux]
    generalize pOut (resolveBoolArg F _) = xc₁ at hoc ⊢
    generalize pOut (resolveBoolArg F _) = xc₂ at hoc ⊢
    cases hoc with
    | var hm =>
      exact .emit (.mk _ (.cons (.var hm)
          (.cons (argRel_pRel hG hx).1 (.cons (argRel_pRel hG hy).1 .nil))))
        fun xs₁ xs₂ => trel_freshPVals_rel xs₁ xs₂ next
    | imm cb =>
      cases cb
      · exact .elim (.cons (argRel_toPVal_rel hG hy) .nil)
      · exact .elim (.cons (argRel_toPVal_rel hG hx) .nil)
  | zext m n =>
    rcases args₁ with ⟨_, ⟨⟩⟩; rcases args₂ with ⟨_, ⟨⟩⟩
    exact pcStep_ext_rel hG F next m n .zext (trel_cons_inv hargs).1
  | sext m n =>
    rcases args₁ with ⟨_, ⟨⟩⟩; rcases args₂ with ⟨_, ⟨⟩⟩
    exact pcStep_ext_rel hG F next m n .sext (trel_cons_inv hargs).1
  | cmpBits o w =>
    rcases args₁ with ⟨_, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, ⟨⟩⟩
    have ⟨ha, hr⟩ := trel_cons_inv hargs
    exact pcStep_cmpBits_rel hG F next o w ha (trel_cons_inv hr).1
  | cmpBool o =>
    rcases args₁ with ⟨_, _, ⟨⟩⟩; rcases args₂ with ⟨_, _, ⟨⟩⟩
    have ⟨ha, hr⟩ := trel_cons_inv hargs
    exact pcStep_cmpBool_rel hG F next o ha (trel_cons_inv hr).1
  | fallback code heq =>
    rw [heq, heq]
    exact .emit (.mk _ (trel_pOut_rel hG hargs)) fun xs₁ xs₂ => trel_freshPVals_rel xs₁ xs₂ next

end

public theorem pathCondOpt_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal V₁) (PVal V₂)} {D : Ctx L₁ L₂}
    {e₁ : Expr (PVal V₁) L₁ rs} {e₂ : Expr (PVal V₂) L₂ rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂}, PRelG G' G → ∀ b F, Wf G' D (pathCondOpt b F e₁) (pathCondOpt b F e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro G' hG b F; cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      have hrel := pcStep_rel hG F b code hargs
      rw [pathCondOpt_let, pathCondOpt_let]; dsimp only [pcStep]
      generalize pcStepAux code args₁ F b = st₁ at hrel ⊢
      generalize pcStepAux code args₂ F b = st₂ at hrel ⊢
      cases hrel with
      | elim hr => exact ih _ _ (hG.append_tup hr) b F
      | emit hop' hw =>
        exact .let_ hop' fun xs₁ xs₂ =>
          ih _ _ ((hG.weaken fun _ hq => List.mem_append_right _ hq).append_tup (hw xs₁ xs₂))
            (b + ts.length) F
  | roAddr sym _ ih =>
    intro G' hG b F; exact .roAddr sym fun v₁ v₂ => ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) F
  | fnAddr sym _ ih =>
    intro G' hG b F; exact .fnAddr sym fun v₁ v₂ => ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) F
  | load t ha _ ih =>
    intro G' hG b F
    exact .load t (argRel_pRel hG ha).1 fun v₁ v₂ => ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) F
  | store hv ha _ ih =>
    intro G' hG b F; exact .store (argRel_pRel hG hv).1 (argRel_pRel hG ha).1 (ih hG b F)
  | call f hargs _ ih =>
    intro G' hG b F
    exact .call f (trel_pOut_rel hG hargs) fun xs₁ xs₂ => ih _ _ (hG.freshPVals xs₁ xs₂ b) (b + _) F
  | callTable tbl hidx hargs _ ih =>
    intro G' hG b F
    exact .callTable tbl (argRel_pRel hG hidx).1 (trel_pOut_rel hG hargs) fun xs₁ xs₂ =>
      ih _ _ (hG.freshPVals xs₁ xs₂ b) (b + _) F
  | callInd hfn hargs _ ih =>
    intro G' hG b F
    exact .callInd (argRel_pRel hG hfn).1 (trel_pOut_rel hG hargs) fun xs₁ xs₂ =>
      ih _ _ (hG.freshPVals xs₁ xs₂ b) (b + _) F
  | stackalloc size align _ _ ihb ihk =>
    intro G' hG b F
    exact .stackalloc size align
      (fun p₁ p₂ d₁ d₂ => ihb _ _ d₁ d₂ (hG.freshOne p₁ p₂ b) (b + 1) F)
      (fun xs₁ xs₂ => ihk _ _ (hG.freshPVals xs₁ xs₂ b) (b + _) F)
  | jnz hc _ _ iht ihe =>
    intro G' hG b F; obtain ⟨ho, hi⟩ := argRel_pRel hG hc
    dsimp only [pathCondOpt]; rw [pRelArg_resolveBool?_eq hG F hc]
    cases resolveBool? F _ with
    | some bv => cases bv with | false => exact ihe hG b F | true => exact iht hG b F
    | none => rw [hi]; exact .jnz ho (iht hG b _) (ihe hG b _)
  | jump hj hargs => intro G' hG _ F; exact .jump hj (trel_resolveBoolArgs_rel hG F hargs)
  | ret hvs => intro G' hG _ F; exact .ret (trel_resolveBoolArgs_rel hG F hvs)
  | exit f hargs => intro G' hG _ F; exact .exit f (trel_resolveBoolArgs_rel hG F hargs)
  | hlt => intro _ _ _ _; exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro G' hG b F
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_)
      (fun Js₁ Js₂ => ihk Js₁ Js₂ hG b F)
    rw [pathCondOptB_get, pathCondOptB_get]
    exact ihb Js₁ Js₂ i _ _ (hG.freshPVals xs₁ xs₂ b) (b + _) F

private theorem pathCondOptB_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (b : Nat) (F : List BoolFact) {sig : List (List Ty)}
    (bs₁ : Blocks (PVal (fun _ => Unit)) (fun _ => Unit) rs sig)
    (bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig)
    (h : ∀ {ts} (i : Member ts sig), (bs₂.get i (Tup.units ts)).callsOk allowed exits →
      (pathCondOpt (b + ts.length) F (bs₁.get i (freshPVals ts (Tup.units ts) b))).callsOk
        allowed exits)
    (hc : bs₂.callsOk allowed exits) : (pathCondOptB b F bs₁).callsOk allowed exits := by
  induction sig with
  | nil => cases bs₁; trivial
  | cons _ _ ih => cases bs₁; cases bs₂; exact ⟨h .here hc.1, ih _ _ (fun i => h (.there i)) hc.2⟩

public theorem pathCondOpt_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx (PVal (fun _ => Unit)) (fun _ => Unit)} {D : Ctx (fun _ => Unit) (fun _ => Unit)}
    {e₁ : Expr (PVal (fun _ => Unit)) (fun _ => Unit) rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ b F, e₂.callsOk allowed exits → (pathCondOpt b F e₁).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ _ _ ih =>
    intro b F hc; rw [pathCondOpt_let]; dsimp only [pcStep]
    cases pcStepAux op₁.code op₁.args F b with
    | elim res => exact ih res (Tup.units ts) b F hc
    | emit op' wrap => exact ih (wrap (Tup.units ts)) (Tup.units ts) (b + ts.length) F hc
  | roAddr _ _ ih | fnAddr _ _ ih => intro b F hc; exact ih _ () (b + 1) F hc
  | load _ _ _ ih => intro b F hc; exact ih _ () (b + 1) F hc
  | store _ _ _ ih => intro b F hc; exact ih b F hc
  | call _ _ _ ih => intro b F hc; exact ⟨hc.1, ih _ (Tup.units _) (b + _) F hc.2⟩
  | callTable _ _ _ _ ih => intro b F hc; exact ⟨hc.1, ih _ (Tup.units _) (b + _) F hc.2⟩
  | callInd _ _ _ ih => intro b F hc; exact ih _ (Tup.units _) (b + _) F hc
  | stackalloc _ _ _ _ ihb ihk =>
    intro b F ⟨hb, hk⟩
    exact ⟨ihb _ () () () (b + 1) F hb, ihk _ (Tup.units _) (b + _) F hk⟩
  | jnz _ _ _ iht ihe =>
    intro b F ⟨ht, he⟩; dsimp only [pathCondOpt]
    cases resolveBool? F _ with
    | some bv => cases bv with | false => exact ihe b F he | true => exact iht b F ht
    | none => exact ⟨iht b _ ht, ihe b _ he⟩
  | jump _ _ | ret _ | hlt => intro _ _ _; trivial
  | exit _ _ => intro _ _ hc; exact hc
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro b F hc
    exact ⟨pathCondOptB_callsOk b F _ _
      (fun i hci => ihb (Tup.units sig) (Tup.units sig) i _ (Tup.units _) _ F hci) hc.1,
      ihk (Tup.units sig) (Tup.units sig) b F hc.2⟩

end CondThreadOptImpl

public theorem Func.pathCondOptCore_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.pathCondOptCore f).Wf := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have hrel := CondThreadOptImpl.PRelG.freshPVals (G := []) (G' := [])
    (fun _ hp => nomatch hp) xs₁ xs₂ 0
  rw [List.append_nil, List.append_nil] at hrel
  exact CondThreadOptImpl.pathCondOpt_wf
    (hf (PVal V₁) (PVal V₂) L₁ L₂ (freshPVals as xs₁ 0) (freshPVals as xs₂ 0))
    hrel as.length []

public theorem Func.pathCondOptCore_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.pathCondOptCore f) xs m Q X := by
  have hgood := CondThreadOptImpl.PGoodCtx.freshPVals (ρ := fun _ => none) (b := 0) (G := [])
    (fun _ hp => nomatch hp) xs
  rw [List.append_nil, Nat.zero_add] at hgood
  exact CondThreadOptImpl.pathCondOpt_wp
    (hf (PVal Val) Val Cont Cont (freshPVals as xs 0) xs)
    (fun _ hp => nomatch hp) as.length _ [] hgood CondThreadOptImpl.FactsOk.nil m h

public theorem Func.pathCondOptCore_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.pathCondOptCore f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits :=
  CondThreadOptImpl.pathCondOpt_callsOk
    (hf (PVal (fun _ => Unit)) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
      (freshPVals as (Tup.units as) 0) (Tup.units as)) as.length [] hc

/-! ## Part 2: Soundness of `condThreadPass` -/

namespace CondThreadOptImpl

/-! ### `Member` tuple operations (`getTupMem`, `dropTupMem`, `insertTupMem`) -/

public theorem insertTupMem_get_drop {f : Ty → Type} {u : Ty} {ts : List Ty}
    (m : Member u ts) (xs : Tup f ts) :
    insertTupMem m (getTupMem m xs) (dropTupMem m xs) = xs := by
  induction m with
  | here => rcases xs with ⟨_, _⟩; rfl
  | there _ ih => rcases xs with ⟨_, xs⟩; exact Prod.ext rfl (ih xs)

public theorem getTupMem_vals {u : Ty} {ts : List Ty}
    (m : Member u ts) (args : Tup (Arg Val) ts) :
    (getTupMem m args).val = getTupMem m (vals args) := by
  induction m with
  | here => rcases args with ⟨_, _⟩; rfl
  | there _ ih => rcases args with ⟨_, args⟩; exact ih args

public theorem dropTupMem_vals {u : Ty} {ts : List Ty}
    (m : Member u ts) (args : Tup (Arg Val) ts) :
    vals (dropTupMem m args) = dropTupMem m (vals args) := by
  induction m with
  | here => rcases args with ⟨_, _⟩; rfl
  | there _ ih => rcases args with ⟨_, args⟩; exact Prod.ext rfl (ih args)

private theorem getTupMem_toArgTup {V : Ty → Type} {u : Ty} {ts : List Ty}
    (m : Member u ts) (xs : Tup V ts) :
    getTupMem m (toArgTup xs) = .var (getTupMem m xs) := by
  induction m with
  | here => rcases xs with ⟨_, _⟩; rfl
  | there _ ih => rcases xs with ⟨_, xs⟩; exact ih xs

public theorem dropTupMem_toArgTup {V : Ty → Type} {u : Ty} {ts : List Ty}
    (m : Member u ts) (xs : Tup V ts) :
    dropTupMem m (toArgTup xs) = toArgTup (dropTupMem m xs) := by
  induction m with
  | here => rcases xs with ⟨_, _⟩; rfl
  | there _ ih => rcases xs with ⟨_, xs⟩; exact Prod.ext rfl (ih xs)

private theorem trel_getTupMem {f g : Ty → Type} {R : ∀ t, f t → g t → Prop} {u : Ty}
    {ts : List Ty} (m : Member u ts) {xs : Tup f ts} {ys : Tup g ts}
    (h : TRel R xs ys) : R u (getTupMem m xs) (getTupMem m ys) := by
  induction m with
  | here => cases h with | cons hx _ => exact hx
  | there _ ih => cases h with | cons _ hs => exact ih hs

private theorem trel_dropTupMem {f g : Ty → Type} {R : ∀ t, f t → g t → Prop} {u : Ty}
    {ts : List Ty} (m : Member u ts) {xs : Tup f ts} {ys : Tup g ts}
    (h : TRel R xs ys) : TRel R (dropTupMem m xs) (dropTupMem m ys) := by
  induction m with
  | here => cases h with | cons _ hs => exact hs
  | there _ ih => cases h with | cons hx hs => exact .cons hx (ih hs)

public theorem trel_insertTupMem {f g : Ty → Type} {R : ∀ t, f t → g t → Prop} {u : Ty}
    {ts : List Ty} (m : Member u ts) {v₁ : f u} {v₂ : g u} (hv : R u v₁ v₂)
    {xs : Tup f (eraseMem m)} {ys : Tup g (eraseMem m)}
    (hxs : TRel R xs ys) : TRel R (insertTupMem m v₁ xs) (insertTupMem m v₂ ys) := by
  induction m with
  | here => exact .cons hv hxs
  | there m' ih =>
    cases m' <;> (cases hxs with | cons hx hxs' => exact .cons hx (ih hxs'))

/-! ### `immsTup`, `EvalThreadCases`, and `evalThreadLet?` lemmas -/

public theorem immsTup_vals {ts : List Ty} (cs : Tup Val ts) : vals (immsTup cs) = cs := by
  induction ts with
  | nil => cases cs; rfl
  | cons _ _ ih => rcases cs with ⟨_, cs⟩; exact Prod.ext rfl (ih cs)

/-- Two-case classification view of `OpCode` matching `evalThreadLet?`. -/
public inductive EvalThreadCases : {sig dts : List Ty} → OpCode sig dts → Prop
  | copy (t : Ty) : EvalThreadCases (.copy t)
  | other {sig dts : List Ty} (code : OpCode sig dts) :
      (∀ {V : Ty → Type} (a : Tup (Arg V) sig),
        evalThreadLet? code a =
          if isThreadSafeOp code then ((tupImms? a).bind code.eval?).map immsTup else none) →
      EvalThreadCases code

public theorem evalThreadLet?_cases {sig dts : List Ty} (code : OpCode sig dts) :
    EvalThreadCases code := by
  cases code with
  | copy t => exact .copy t
  | _ => exact .other _ fun _ => rfl

private theorem tupImms?_shape_eq {V₁ V₂ : Ty → Type} {ts : List Ty}
    {a₁ : Tup (Arg V₁) ts} {a₂ : Tup (Arg V₂) ts}
    (h : TRel (fun _ x₁ x₂ => x₁.imm? = x₂.imm?) a₁ a₂) : tupImms? a₁ = tupImms? a₂ := by
  induction h with
  | nil => rfl
  | cons hx _ ih => dsimp only [tupImms?]; rw [hx, ih]

private theorem trel_immsTup_gen {V₁ V₂ : Ty → Type}
    {R : ∀ t, Arg V₁ t → Arg V₂ t → Prop} (hImm : ∀ {t} (c : Val t), R t (.imm c) (.imm c))
    {ts : List Ty} (cs : Tup Val ts) : TRel R (immsTup cs) (immsTup cs) := by
  induction ts with
  | nil => cases cs; exact .nil
  | cons _ _ ih => rcases cs with ⟨c, cs⟩; exact .cons (hImm c) (ih cs)

private theorem evalThreadLet?_gen {V₁ V₂ : Ty → Type}
    {R : ∀ t, Arg V₁ t → Arg V₂ t → Prop}
    (hSh : ∀ {t x₁ x₂}, R t x₁ x₂ → x₁.imm? = x₂.imm?)
    (hImm : ∀ {t} (c : Val t), R t (.imm c) (.imm c))
    {sig dts : List Ty} (code : OpCode sig dts)
    {a₁ : Tup (Arg V₁) sig} {a₂ : Tup (Arg V₂) sig} (ha : TRel R a₁ a₂) :
    (evalThreadLet? code a₁ = none ∧ evalThreadLet? code a₂ = none) ∨
    ∃ o₁ o₂, evalThreadLet? code a₁ = some o₁ ∧ evalThreadLet? code a₂ = some o₂ ∧
      TRel R o₁ o₂ := by
  cases evalThreadLet?_cases code with
  | copy _ =>
    rcases a₁ with ⟨x₁, ⟨⟩⟩; rcases a₂ with ⟨x₂, ⟨⟩⟩
    exact Or.inr ⟨(x₁, ()), (x₂, ()), rfl, rfl, .cons (trel_cons_inv ha).1 .nil⟩
  | other code heq =>
    rw [heq, heq]
    cases isThreadSafeOp code with
    | false => exact Or.inl ⟨rfl, rfl⟩
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl, tupImms?_shape_eq (TRel.mono (fun _ _ _ h => hSh h) ha)]
      cases (tupImms? a₂).bind code.eval? with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some cs => exact Or.inr ⟨immsTup cs, immsTup cs, rfl, rfl, trel_immsTup_gen hImm cs⟩

public theorem evalThreadLet?_shape {V₁ V₂ : Ty → Type} {sig dts : List Ty}
    (code : OpCode sig dts) {a₁ : Tup (Arg V₁) sig} {a₂ : Tup (Arg V₂) sig}
    (hsh : TRel (fun _ x₁ x₂ => x₁.imm? = x₂.imm?) a₁ a₂) :
    (evalThreadLet? code a₁ = none ∧ evalThreadLet? code a₂ = none) ∨
    ∃ o₁ o₂, evalThreadLet? code a₁ = some o₁ ∧ evalThreadLet? code a₂ = some o₂ ∧
      TRel (fun _ x₁ x₂ => x₁.imm? = x₂.imm?) o₁ o₂ :=
  evalThreadLet?_gen (V₁ := V₁) (V₂ := V₂) (R := fun _ x₁ x₂ => x₁.imm? = x₂.imm?)
    (fun h => h) (fun _ => rfl) code hsh

/-! ### Relational invariants for `CTOptV`, `rewriteCTAux`, and `validateCTPlan` -/

/-- Shape compatibility between `Arg V₁` and `Arg V₂` (matching tag and constant). -/
@[expose] public def ArgShapeEq {V₁ V₂ : Ty → Type} {t : Ty}
    (a₁ : Arg V₁ t) (a₂ : Arg V₂ t) : Prop :=
  a₁.imm? = a₂.imm?

public theorem ArgShapeEq.flattenArg {V₁ V₂ : Ty → Type} {G : Ctx (Arg V₁) (Arg V₂)}
    (hG : ∀ p ∈ G, ArgShapeEq p.2.1 p.2.2) {t : Ty} {a₁ : Arg (Arg V₁) t} {a₂ : Arg (Arg V₂) t} :
    ArgRel G t a₁ a₂ → ArgShapeEq (LeanQbe.T.flattenArg a₁) (LeanQbe.T.flattenArg a₂) := by
  intro h; cases h with | var hm => exact hG _ hm | imm _ => rfl

public theorem trel_flattenArgs_shape {V₁ V₂ : Ty → Type} {G : Ctx (Arg V₁) (Arg V₂)}
    (hG : ∀ p ∈ G, ArgShapeEq p.2.1 p.2.2) {ts : List Ty} {a₁ : Tup (Arg (Arg V₁)) ts}
    {a₂ : Tup (Arg (Arg V₂)) ts} (ha : TRel (ArgRel G) a₁ a₂) :
    TRel (fun _ => ArgShapeEq) (flattenArgs a₁) (flattenArgs a₂) :=
  TRel.tupMapArg_rel (fun _ => flattenArg) (fun _ => flattenArg)
    (fun h => ArgShapeEq.flattenArg hG h) ha

public theorem toOptArgTup_shape_zip {V₁ V₂ : Ty → Type} {ts : List Ty}
    (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) :
    ∀ p ∈ Tup.zip (toOptArgTup xs₁) (toOptArgTup xs₂), ArgShapeEq p.2.1 p.2.2 := by
  induction ts with
  | nil => intro _ hp; nomatch hp
  | cons _ _ ih => rcases xs₁ with ⟨_, xs₁⟩; rcases xs₂ with ⟨_, xs₂⟩
                   exact CtxPred.cons (P := fun _ => ArgShapeEq) rfl (ih xs₁ xs₂)

public theorem none_toOptArgTup_shape_zip {V₁ V₂ : Ty → Type} {ts : List Ty}
    (xs₂ : Tup V₂ ts) :
    ∀ p ∈ Tup.zip (noneArgTup (V := V₁) ts) (toOptArgTup xs₂), ArgShapeEq p.2.1 p.2.2 := by
  induction ts with
  | nil => intro _ hp; nomatch hp
  | cons _ _ ih => rcases xs₂ with ⟨_, xs₂⟩
                   exact CtxPred.cons (P := fun _ => ArgShapeEq) rfl (ih xs₂)

public theorem ArgShapeEq.mem_zip {V₁ V₂ : Ty → Type} {ts : List Ty}
    {a₁ : Tup (Arg V₁) ts} {a₂ : Tup (Arg V₂) ts}
    (h : TRel (fun _ => ArgShapeEq) a₁ a₂) :
    ∀ p ∈ Tup.zip a₁ a₂, ArgShapeEq p.2.1 p.2.2 := by
  have h0 := CtxPred.append_zip (P := fun _ => ArgShapeEq) (G := []) h (CtxPred.nil _)
  rwa [List.append_nil] at h0

/-- Optionalized operand relation disallowing `.var none`. -/
public inductive OptArgRel {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂) :
    (t : Ty) → Arg (CTOptV V₁) t → Arg (CTOptV V₂) t → Prop
  | var {t : Ty} {v₁ : V₁ t} {v₂ : V₂ t} : ⟨t, v₁, v₂⟩ ∈ G' →
      OptArgRel G' t (.var (some v₁)) (.var (some v₂))
  | imm {t : Ty} (c : Val t) : OptArgRel G' t (.imm c) (.imm c)

public theorem OptArgRel.weaken {V₁ V₂ : Ty → Type} {G₁ G₂ : Ctx V₁ V₂}
    (hG : ∀ p ∈ G₁, p ∈ G₂) {t : Ty} {a₁ : Arg (CTOptV V₁) t} {a₂ : Arg (CTOptV V₂) t} :
    OptArgRel G₁ t a₁ a₂ → OptArgRel G₂ t a₁ a₂ := by
  intro h; cases h with | var hm => exact .var (hG _ hm) | imm c => exact .imm c

public theorem OptArgRel.shape {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {a₁ : Arg (CTOptV V₁) t} {a₂ : Arg (CTOptV V₂) t} :
    OptArgRel G' t a₁ a₂ → ArgShapeEq a₁ a₂ := by
  intro h; cases h <;> rfl

public theorem OptArgRel.toRealArg? {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {a₁ : Arg (CTOptV V₁) t} {a₂ : Arg (CTOptV V₂) t} :
    OptArgRel G' t a₁ a₂ →
    ∃ r₁ r₂, LeanQbe.T.CondThreadOpt.toRealArg? a₁ = some r₁ ∧
      LeanQbe.T.CondThreadOpt.toRealArg? a₂ = some r₂ ∧ ArgRel G' t r₁ r₂ := by
  intro h; cases h with
  | var hm => exact ⟨.var _, .var _, rfl, rfl, .var hm⟩
  | imm c => exact ⟨.imm c, .imm c, rfl, rfl, .imm c⟩

public theorem trel_toRealArgs?_rel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {ts : List Ty}
    {a₁ : Tup (Arg (CTOptV V₁)) ts} {a₂ : Tup (Arg (CTOptV V₂)) ts}
    (h : TRel (OptArgRel G') a₁ a₂) :
    ∃ r₁ r₂, LeanQbe.T.CondThreadOpt.toRealArgs? a₁ = some r₁ ∧
      LeanQbe.T.CondThreadOpt.toRealArgs? a₂ = some r₂ ∧ TRel (ArgRel G') r₁ r₂ := by
  induction h with
  | nil => exact ⟨(), (), rfl, rfl, .nil⟩
  | cons ha _ ih =>
    obtain ⟨r₁, r₂, hr₁, hr₂, hra⟩ := ha.toRealArg?
    obtain ⟨rs₁, rs₂, hrs₁, hrs₂, hras⟩ := ih
    refine ⟨(r₁, rs₁), (r₂, rs₂), ?_, ?_, .cons hra hras⟩
    · dsimp only [LeanQbe.T.CondThreadOpt.toRealArgs?]; rw [hr₁, hrs₁]; rfl
    · dsimp only [LeanQbe.T.CondThreadOpt.toRealArgs?]; rw [hr₂, hrs₂]; rfl

public theorem OptArgRel.flattenArg {V₁ V₂ : Ty → Type}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
    {G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) {t : Ty}
    {a₁ : Arg (Arg (CTOptV V₁)) t} {a₂ : Arg (Arg (CTOptV V₂)) t} :
    ArgRel G t a₁ a₂ → OptArgRel G' t (LeanQbe.T.flattenArg a₁) (LeanQbe.T.flattenArg a₂) := by
  intro h; cases h with | var hm => exact hG _ hm | imm c => exact .imm c

private theorem trel_flattenArgs_opt {V₁ V₂ : Ty → Type}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
    {G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) {ts : List Ty}
    {a₁ : Tup (Arg (Arg (CTOptV V₁))) ts} {a₂ : Tup (Arg (Arg (CTOptV V₂))) ts}
    (ha : TRel (ArgRel G) a₁ a₂) :
    TRel (OptArgRel G') (flattenArgs a₁) (flattenArgs a₂) :=
  TRel.tupMapArg_rel (fun _ => flattenArg) (fun _ => flattenArg)
    (fun h => OptArgRel.flattenArg hG h) ha

public theorem toOptArgTup_trel {V₁ V₂ : Ty → Type} {ts : List Ty}
    (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) :
    TRel (OptArgRel (Tup.zip xs₁ xs₂)) (toOptArgTup xs₁) (toOptArgTup xs₂) := by
  induction ts with
  | nil => cases xs₁; cases xs₂; exact .nil
  | cons _ _ ih =>
    rcases xs₁ with ⟨_, xs₁⟩; rcases xs₂ with ⟨_, xs₂⟩
    exact .cons (.var List.mem_cons_self)
      (TRel.mono (fun _ _ _ h => h.weaken (fun _ hp => List.mem_cons_of_mem _ hp)) (ih xs₁ xs₂))

private theorem mem_zip_optArgRel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {ts : List Ty}
    {a₁ : Tup (Arg (CTOptV V₁)) ts} {a₂ : Tup (Arg (CTOptV V₂)) ts}
    (h : TRel (OptArgRel G') a₁ a₂) :
    ∀ p ∈ Tup.zip a₁ a₂, OptArgRel G' p.1 p.2.1 p.2.2 := by
  have h0 := CtxPred.append_zip (P := OptArgRel G') (G := []) h (CtxPred.nil _)
  rwa [List.append_nil] at h0

private theorem ctx_optArgRel_append {V₁ V₂ : Ty → Type}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
    {G' H' : Ctx V₁ V₂} {H : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
    (hH : ∀ p ∈ H, OptArgRel H' p.1 p.2.1 p.2.2)
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) :
    ∀ p ∈ H ++ G, OptArgRel (H' ++ G') p.1 p.2.1 p.2.2 :=
  CtxPred.append (CtxPred.mono (fun h => h.weaken fun _ hm => List.mem_append_left _ hm) hH)
    (CtxPred.mono (fun h => h.weaken fun _ hm => List.mem_append_right _ hm) hG)

private theorem ctx_optArgRel_append_same {V₁ V₂ : Ty → Type}
    {G H : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {G' : Ctx V₁ V₂}
    (hH : ∀ p ∈ H, OptArgRel G' p.1 p.2.1 p.2.2)
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) :
    ∀ p ∈ H ++ G, OptArgRel G' p.1 p.2.1 p.2.2 :=
  CtxPred.append hH hG

private theorem ctx_optArgRel_cons_var {V₁ V₂ : Ty → Type}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {G' : Ctx V₁ V₂}
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) {t : Ty} (v₁ : V₁ t) (v₂ : V₂ t) :
    ∀ p ∈ (⟨t, .var (some v₁), .var (some v₂)⟩ :: G),
      OptArgRel (⟨t, v₁, v₂⟩ :: G') p.1 p.2.1 p.2.2 :=
  CtxPred.cons (.var List.mem_cons_self)
    (CtxPred.mono (fun h => h.weaken fun _ hm => List.mem_cons_of_mem _ hm) hG)

public theorem mem_zip_toOptArgTup {V₁ V₂ : Ty → Type} {ts : List Ty}
    (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) :
    ∀ p ∈ Tup.zip (toOptArgTup xs₁) (toOptArgTup xs₂),
      OptArgRel (Tup.zip xs₁ xs₂) p.1 p.2.1 p.2.2 :=
  mem_zip_optArgRel (toOptArgTup_trel xs₁ xs₂)

private theorem evalThreadLet?_opt_rel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {sig dts : List Ty}
    (code : OpCode sig dts) {a₁ : Tup (Arg (CTOptV V₁)) sig} {a₂ : Tup (Arg (CTOptV V₂)) sig}
    (ha : TRel (OptArgRel G') a₁ a₂) :
    (evalThreadLet? code a₁ = none ∧ evalThreadLet? code a₂ = none) ∨
    ∃ o₁ o₂, evalThreadLet? code a₁ = some o₁ ∧ evalThreadLet? code a₂ = some o₂ ∧
      TRel (OptArgRel G') o₁ o₂ :=
  evalThreadLet?_gen (R := OptArgRel G') (fun h => h.shape) (fun c => .imm c) code ha

/-- Structural shape equivalence between two `CTTarget`s (agreeing on `.canEmit`). -/
public def CTTargetShape {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} :
    {ts : List Ty} → CTTarget V₁ L₁ ts → CTTarget V₂ L₂ ts → Prop
  | _, .keep _, .keep _ => True
  | _, .dead, .dead => True
  | _, .split m₁ lT1? lF1? lD1?, .split m₂ lT2? lF2? lD2? =>
      HEq m₁ m₂ ∧ (lT1?.isSome = lT2?.isSome) ∧ (lF1?.isSome = lF2?.isSome) ∧
        (lD1?.isSome = lD2?.isSome)
  | _, _, _ => False

public theorem CTTargetShape.keep {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {ts : List Ty} (l₁ : L₁ ts) (l₂ : L₂ ts) :
    CTTargetShape (V₁ := V₁) (V₂ := V₂) (.keep l₁) (.keep l₂) := trivial

private theorem argShapeEq_bool_elim {W₁ W₂ : Ty → Type}
    {x₁ : Arg W₁ .bool} {x₂ : Arg W₂ .bool} (h : ArgShapeEq x₁ x₂) {P : Prop}
    (hvar : ∀ v₁ v₂, x₁ = .var v₁ → x₂ = .var v₂ → P)
    (himm : ∀ b, x₁ = .imm b → x₂ = .imm b → P) : P := by
  cases x₁ with
  | var v₁ => cases x₂ with | var v₂ => exact hvar v₁ v₂ rfl rfl | imm _ => cases h
  | imm b₁ => cases x₂ with | var _ => cases h | imm b₂ => cases h; exact himm b₁ rfl rfl

public theorem CTTargetShape.canEmit_eq {W₁ W₂ V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {ts : List Ty} {t₁ : CTTarget V₁ L₁ ts} {t₂ : CTTarget V₂ L₂ ts}
    (ht : CTTargetShape t₁ t₂) {a₁ : Tup (Arg W₁) ts} {a₂ : Tup (Arg W₂) ts}
    (ha : TRel (fun _ => ArgShapeEq) a₁ a₂) : t₁.canEmit a₁ = t₂.canEmit a₂ := by
  cases t₁ <;> cases t₂ <;> dsimp only [CTTargetShape] at ht <;> try contradiction
  · rfl
  · rfl
  · rcases ht with ⟨hm, hT, hF, hD⟩; cases hm; dsimp only [CTTarget.canEmit]
    exact argShapeEq_bool_elim (trel_getTupMem _ ha)
      (fun _ _ e₁ e₂ => by rw [e₁, e₂, hD, hT, hF])
      (fun b e₁ e₂ => by rw [e₁, e₂]; cases b <;> first | exact hT | exact hF)

/-- Full relational invariant on `CTTarget` for `Wf` proofs (`rewriteCTAux_wf`). -/
public def CTTargetRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    (D' : Ctx L₁ L₂) : {ts : List Ty} → CTTarget V₁ L₁ ts → CTTarget V₂ L₂ ts → Prop
  | ts, .keep l₁, .keep l₂ => ⟨ts, l₁, l₂⟩ ∈ D'
  | _, .dead, .dead => True
  | ts, .split m₁ lT1? lF1? lD1?, .split m₂ lT2? lF2? lD2? =>
      ∃ hm : m₁ = m₂,
        ORel (fun l₁ l₂ => ⟨eraseMem m₁, l₁, l₂⟩ ∈ D') lT1? (hm ▸ lT2?) ∧
        ORel (fun l₁ l₂ => ⟨eraseMem m₁, l₁, l₂⟩ ∈ D') lF1? (hm ▸ lF2?) ∧
        ORel (fun l₁ l₂ => ⟨ts, l₁, l₂⟩ ∈ D') lD1? lD2?
  | _, _, _ => False

private theorem oRel_elim {α β : Type} {R : α → β → Prop} {o₁ : Option α} {o₂ : Option β}
    (ho : ORel R o₁ o₂) {P : Prop}
    (hnone : o₁ = none → o₂ = none → P)
    (hsome : ∀ a b, o₁ = some a → o₂ = some b → R a b → P) : P := by
  cases o₁ <;> cases o₂ <;>
    first | exact hnone rfl rfl | exact False.elim ho | exact hsome _ _ rfl rfl ho

private theorem oRel_mem_weaken {L₁ L₂ : List Ty → Type} {D₁ D₂ : Ctx L₁ L₂}
    (hD : ∀ p ∈ D₁, p ∈ D₂) {ts : List Ty} {o₁ : Option (L₁ ts)} {o₂ : Option (L₂ ts)}
    (ho : ORel (fun l₁ l₂ => ⟨ts, l₁, l₂⟩ ∈ D₁) o₁ o₂) :
    ORel (fun l₁ l₂ => ⟨ts, l₁, l₂⟩ ∈ D₂) o₁ o₂ :=
  oRel_elim ho (fun h1 h2 => by rw [h1, h2]; trivial)
    (fun _ _ h1 h2 hm => by rw [h1, h2]; exact hD _ hm)

private theorem oRel_isSome_eq {α β : Type} {R : α → β → Prop} {o₁ : Option α} {o₂ : Option β}
    (ho : ORel R o₁ o₂) : o₁.isSome = o₂.isSome :=
  oRel_elim ho (fun h1 h2 => by rw [h1, h2]; rfl) (fun _ _ h1 h2 _ => by rw [h1, h2]; rfl)

private theorem CTTargetRel.weaken {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {D₁ D₂ : Ctx L₁ L₂} (hD : ∀ p ∈ D₁, p ∈ D₂) {ts : List Ty}
    {t₁ : CTTarget V₁ L₁ ts} {t₂ : CTTarget V₂ L₂ ts} :
    CTTargetRel D₁ t₁ t₂ → CTTargetRel D₂ t₁ t₂ := by
  cases t₁ <;> cases t₂ <;> dsimp only [CTTargetRel] <;> try exact id
  · exact fun h => hD _ h
  · rintro ⟨rfl, hT, hF, hDi⟩
    exact ⟨rfl, oRel_mem_weaken hD hT, oRel_mem_weaken hD hF, oRel_mem_weaken hD hDi⟩

private theorem CTTargetRel.shape {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {D' : Ctx L₁ L₂} {ts : List Ty} {t₁ : CTTarget V₁ L₁ ts} {t₂ : CTTarget V₂ L₂ ts} :
    CTTargetRel D' t₁ t₂ → CTTargetShape t₁ t₂ := by
  cases t₁ <;> cases t₂ <;> dsimp only [CTTargetRel, CTTargetShape] <;>
    try first | exact id | exact fun _ => trivial
  rintro ⟨rfl, hT, hF, hD⟩
  exact ⟨HEq.rfl, oRel_isSome_eq hT, oRel_isSome_eq hF, oRel_isSome_eq hD⟩

private theorem CTTargetRel.emit_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {rs ts : List Ty}
    {t₁ : CTTarget V₁ L₁ ts} {t₂ : CTTarget V₂ L₂ ts} (ht : CTTargetRel D' t₁ t₂)
    {a₁ : Tup (Arg (CTOptV V₁)) ts} {a₂ : Tup (Arg (CTOptV V₂)) ts}
    (ha : TRel (OptArgRel G') a₁ a₂) :
    Wf G' D' (t₁.emit (rs := rs) a₁) (t₂.emit (rs := rs) a₂) := by
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel ha
  cases t₁ <;> cases t₂ <;> dsimp only [CTTargetRel] at ht <;> try exact False.elim ht
  · dsimp only [CTTarget.emit]; rw [hr₁, hr₂]; exact .jump ht hr
  · exact .hlt
  · rename_i m lT1? lF1? lD1? _ lT2? lF2? lD2?
    rcases ht with ⟨rfl, hT, hF, hD⟩; dsimp only at hT hF
    have hmem := trel_getTupMem m ha
    obtain ⟨dr₁, dr₂, hdr₁, hdr₂, hdr⟩ := trel_toRealArgs?_rel (trel_dropTupMem m ha)
    dsimp only [CTTarget.emit]
    generalize getTupMem m a₁ = c₁ at hmem ⊢
    generalize getTupMem m a₂ = c₂ at hmem ⊢
    cases hmem with
    | var hm =>
      refine oRel_elim hD
        (fun h1 h2 => by
          rw [h1, h2]; dsimp only; rw [hdr₁, hdr₂]
          refine oRel_elim hT (fun h1 h2 => by rw [h1, h2]; exact .hlt)
            (fun _ _ h1 h2 htm => oRel_elim hF (fun h1' h2' => by rw [h1, h2, h1', h2']; exact .hlt)
              (fun _ _ h1' h2' hfm => by
                rw [h1, h2, h1', h2']; exact .jnz (.var hm) (.jump htm hdr) (.jump hfm hdr))))
        (fun _ _ h1 h2 hdm => by rw [h1, h2]; dsimp only; rw [hr₁, hr₂]; exact .jump hdm hr)
    | imm b =>
      cases b
      · rw [hdr₁, hdr₂]
        exact oRel_elim hF (fun h1 h2 => by rw [h1, h2]; exact .hlt)
          (fun _ _ h1 h2 hfm => by rw [h1, h2]; exact .jump hfm hdr)
      · rw [hdr₁, hdr₂]
        exact oRel_elim hT (fun h1 h2 => by rw [h1, h2]; exact .hlt)
          (fun _ _ h1 h2 htm => by rw [h1, h2]; exact .jump htm hdr)

/-- `CTLabelRel` pairs two `CTLabel`s for both `Wf` proofs and `validateInline` simulation. -/
public def CTLabelRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂) {ts : List Ty}
    (l₁ : CTLabel V₁ L₁ rs ts) (l₂ : CTLabel V₂ L₂ rs ts) : Prop :=
  CTTargetRel D' l₁.target l₂.target ∧
    (∀ {G'' D''}, (∀ p ∈ G', p ∈ G'') → (∀ p ∈ D', p ∈ D'') →
      ∀ (a₁ : Tup (Arg (CTOptV V₁)) ts) (a₂ : Tup (Arg (CTOptV V₂)) ts),
        TRel (OptArgRel G'') a₁ a₂ → ORel (Wf G'' D'') (l₁.inline? a₁) (l₂.inline? a₂)) ∧
    (∀ (a₁ : Tup (Arg (CTOptV V₁)) ts) (a₂ : Tup (Arg (CTOptV V₂)) ts),
      TRel (fun _ => ArgShapeEq) a₁ a₂ → (l₁.inline? a₁).isSome = (l₂.inline? a₂).isSome)

private theorem CTLabelRel.weaken {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G₁ G₂ : Ctx V₁ V₂} {D₁ D₂ : Ctx L₁ L₂}
    (hG : ∀ p ∈ G₁, p ∈ G₂) (hD : ∀ p ∈ D₁, p ∈ D₂) {ts : List Ty}
    {l₁ : CTLabel V₁ L₁ rs ts} {l₂ : CTLabel V₂ L₂ rs ts}
    (h : CTLabelRel G₁ D₁ l₁ l₂) : CTLabelRel G₂ D₂ l₁ l₂ :=
  ⟨h.1.weaken hD,
   fun hG' hD' => h.2.1 (fun _ hp => hG' _ (hG _ hp)) (fun _ hp => hD' _ (hD _ hp)), h.2.2⟩

@[expose] public def CTDRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂)
    (D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)) : Prop :=
  ∀ p ∈ D, CTLabelRel G' D' p.2.1 p.2.2

private theorem CTDRel.weaken {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G₁ G₂ : Ctx V₁ V₂} {D₁ D₂ : Ctx L₁ L₂} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    (hG : ∀ p ∈ G₁, p ∈ G₂) (hD : ∀ p ∈ D₁, p ∈ D₂) (h : CTDRel G₁ D₁ D) : CTDRel G₂ D₂ D :=
  fun p hp => (h p hp).weaken hG hD

private theorem CTDRel.append {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {H D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    (hH : CTDRel G' D' H) (hD : CTDRel G' D' D) : CTDRel G' D' (H ++ D) :=
  CtxPred.append (P := fun _ => CTLabelRel G' D') hH hD

/-- Inline-safety coherence for `CTLabel`: matching `canEmit` and `inline?.isSome` under shape. -/
@[expose] public def CTLabelSim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {ts : List Ty} (l₁ : CTLabel V₁ L₁ rs ts) (l₂ : CTLabel V₂ L₂ rs ts) : Prop :=
  CTTargetShape l₁.target l₂.target ∧
    ∀ (a₁ : Tup (Arg (CTOptV V₁)) ts) (a₂ : Tup (Arg (CTOptV V₂)) ts),
      TRel (fun _ => ArgShapeEq) a₁ a₂ → (l₁.inline? a₁).isSome = (l₂.inline? a₂).isSome

@[expose] public def CTDSim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)) : Prop :=
  ∀ p ∈ D, CTLabelSim p.2.1 p.2.2

public theorem CTDSim.append {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {H D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    (hH : CTDSim H) (hD : CTDSim D) : CTDSim (H ++ D) :=
  CtxPred.append (P := fun _ => CTLabelSim) hH hD

private theorem CTLabelRel.toSim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {ts : List Ty}
    {l₁ : CTLabel V₁ L₁ rs ts} {l₂ : CTLabel V₂ L₂ rs ts}
    (h : CTLabelRel G' D' l₁ l₂) : CTLabelSim l₁ l₂ := ⟨h.1.shape, h.2.2⟩

private theorem CTDRel.toSim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)} (h : CTDRel G' D' D) : CTDSim D :=
  fun p hp => (h p hp).toSim

private theorem CTLabel.emitJump_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs ts : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (tryInl : Bool)
    {l₁ : CTLabel V₁ L₁ rs ts} {l₂ : CTLabel V₂ L₂ rs ts} (hl : CTLabelRel G' D' l₁ l₂)
    {a₁ : Tup (Arg (CTOptV V₁)) ts} {a₂ : Tup (Arg (CTOptV V₂)) ts}
    (ha : TRel (OptArgRel G') a₁ a₂) :
    Wf G' D' (l₁.emitJump tryInl a₁) (l₂.emitJump tryInl a₂) := by
  dsimp only [CTLabel.emitJump]
  cases tryInl
  · exact hl.1.emit_wf ha
  · exact oRel_elim (hl.2.1 (fun _ h => h) (fun _ h => h) a₁ a₂ ha)
      (fun h1 h2 => by rw [h1, h2]; exact hl.1.emit_wf ha)
      (fun _ _ h1 h2 h => by rw [h1, h2]; exact h)

/-! ### Inline peeling, inline validation, and `rewriteCTInline` relational soundness -/

section PrivateCT
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}

private theorem peelThreadHead_const_ok
    {R : ∀ t, Arg (CTOptV V₁) t → Arg (CTOptV V₂) t → Prop}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {e₁ : Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {e₂ : Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs}
    {fuel : Nat} {res : Bool} {p : CTPlan} (hG : ∀ p ∈ G, R p.1 p.2.1 p.2.2) (hwf : Wf G D e₁ e₂)
    (h1 : peelThreadHead fuel res p e₁ = (res, p, e₁))
    (h2 : peelThreadHead fuel res p e₂ = (res, p, e₂)) :
    let r₁ := peelThreadHead fuel res p e₁; let r₂ := peelThreadHead fuel res p e₂
    r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧
      ∃ G₁, (∀ p ∈ G₁, R p.1 p.2.1 p.2.2) ∧ Wf G₁ D r₁.2.2 r₂.2.2 := by
  dsimp only; rw [h1, h2]; exact ⟨rfl, rfl, G, hG, hwf⟩

private theorem peelThreadHead_gen
    {R : ∀ t, Arg (CTOptV V₁) t → Arg (CTOptV V₂) t → Prop}
    (hSh : ∀ {t x₁ x₂}, R t x₁ x₂ → ArgShapeEq x₁ x₂)
    (hImm : ∀ {t} (c : Val t), R t (.imm c) (.imm c))
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {e₁ : Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {e₂ : Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs} (hwf : Wf G D e₁ e₂) :
    ∀ (fuel : Nat) (res : Bool) (p : CTPlan), (∀ p ∈ G, R p.1 p.2.1 p.2.2) →
    let r₁ := peelThreadHead fuel res p e₁; let r₂ := peelThreadHead fuel res p e₂
    r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧
      ∃ G₁, (∀ p ∈ G₁, R p.1 p.2.1 p.2.2) ∧ Wf G₁ D r₁.2.2 r₂.2.2 := by
  induction hwf using Wf.induct with
  | @let_ G D ts _ _ k₁ k₂ hop hk ih =>
    intro fuel res p hG
    cases fuel with
    | zero => exact ⟨rfl, rfl, G, hG, .let_ hop hk⟩
    | succ fuel =>
      cases p with
      | node1 pk =>
        rcases hop with ⟨code, hargs⟩
        have hfa : TRel R (flattenArgs _) (flattenArgs _) :=
          TRel.tupMapArg_rel (fun _ => flattenArg) (fun _ => flattenArg)
            (fun h => by cases h with | var hm => exact hG _ hm | imm c => exact hImm c) hargs
        dsimp only [peelThreadHead]
        rcases evalThreadLet?_gen hSh hImm code hfa with ⟨he₁, he₂⟩ | ⟨o₁, o₂, he₁, he₂, ho⟩
        · rw [he₁, he₂]; exact ⟨rfl, rfl, G, hG, .let_ (.mk code hargs) hk⟩
        · rw [he₁, he₂]; exact ih o₁ o₂ fuel res pk (CtxPred.append_zip (P := R) ho hG)
      | _ => exact ⟨rfl, rfl, G, hG, .let_ hop hk⟩
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ hc ht he iht ihe =>
    intro fuel res p hG
    cases fuel with
    | zero => exact ⟨rfl, rfl, G, hG, .jnz hc ht he⟩
    | succ fuel =>
      cases p with
      | node2 pt pe =>
        dsimp only [peelThreadHead]
        exact argShapeEq_bool_elim (ArgShapeEq.flattenArg (fun _ hm => hSh (hG _ hm)) hc)
          (fun _ _ ec₁ ec₂ => by rw [ec₁, ec₂]; exact ⟨rfl, rfl, G, hG, .jnz hc ht he⟩)
          (fun b ec₁ ec₂ => by rw [ec₁, ec₂]; cases b with
            | false => exact ihe fuel true pe hG | true => exact iht fuel true pt hG)
      | _ => exact ⟨rfl, rfl, G, hG, .jnz hc ht he⟩
  | roAddr sym hk _ | fnAddr sym hk _ | load _ _ hk _ | store _ _ hk _ | call _ _ hk _
  | callTable _ _ _ hk _ | callInd _ _ hk _ | stackalloc _ _ _ hk _ _ | jump _ _ | ret _
  | exit _ _ | hlt | group _ _ _ _ =>
    exact fun f r p hG => peelThreadHead_const_ok hG (by first
      | exact .roAddr _ hk | exact .fnAddr _ hk | exact .load _ ‹_› hk | exact .store ‹_› ‹_› hk
      | exact .call _ ‹_› hk | exact .callTable _ ‹_› ‹_› hk | exact .callInd ‹_› ‹_› hk
      | exact .stackalloc _ _ ‹_› hk | exact .jump ‹_› ‹_› | exact .ret ‹_›
      | exact .exit _ ‹_› | exact .hlt | exact .group ‹_› ‹_›)
      (by cases f <;> cases p <;> rfl) (by cases f <;> cases p <;> rfl)

private theorem peelThreadHead_wf (fuel : Nat) (res : Bool) (p : CTPlan)
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {e₁ : Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {e₂ : Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs}
    (hwf : Wf G D e₁ e₂) {G' : Ctx V₁ V₂} (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) :
    let r₁ := peelThreadHead fuel res p e₁; let r₂ := peelThreadHead fuel res p e₂
    r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧
      ∃ G₁, (∀ p ∈ G₁, OptArgRel G' p.1 p.2.1 p.2.2) ∧ Wf G₁ D r₁.2.2 r₂.2.2 :=
  peelThreadHead_gen (R := OptArgRel G') (fun h => h.shape) (fun c => .imm c) hwf fuel res p hG

end PrivateCT

public theorem peelThreadHead_sim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (fuel : Nat) : ∀ (res : Bool) (p : CTPlan)
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
    {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {e₁ : Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {e₂ : Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs},
    Wf G D e₁ e₂ → (∀ p ∈ G, ArgShapeEq p.2.1 p.2.2) →
    let r₁ := peelThreadHead fuel res p e₁
    let r₂ := peelThreadHead fuel res p e₂
    r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧
      ∃ G₁, (∀ p ∈ G₁, ArgShapeEq p.2.1 p.2.2) ∧ Wf G₁ D r₁.2.2 r₂.2.2 :=
  fun res p {_ _ _ _} hwf hG =>
    peelThreadHead_gen (R := fun _ => ArgShapeEq (V₁ := CTOptV V₁) (V₂ := CTOptV V₂))
      (fun h => h) (fun _ => rfl) hwf fuel res p hG

private theorem mem_zip_noneArgTup_shape {V₁ V₂ : Ty → Type} {ts : List Ty} :
    ∀ p ∈ Tup.zip (noneArgTup (V := V₁) ts) (noneArgTup (V := V₂) ts),
      ArgShapeEq p.2.1 p.2.2 := by
  induction ts with
  | nil => intro _ hp; nomatch hp
  | cons _ _ ih => exact CtxPred.cons (P := fun _ => ArgShapeEq) rfl ih

public theorem validateInline_sim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (budget : Nat) (p : CTPlan)
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
    {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {e₁ : Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {e₂ : Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs}
    (hwf : Wf G D e₁ e₂) (hG : ∀ p ∈ G, ArgShapeEq p.2.1 p.2.2) (hD : CTDSim D) :
    validateInline budget p e₁ = validateInline budget p e₂ := by
  revert budget p hG hD
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro budget p hG hD
    cases budget with
    | zero => cases p <;> rfl
    | succ b =>
      cases p with
      | node1 pk =>
        rcases hop with ⟨code, hargs⟩; dsimp only [validateInline]
        rcases evalThreadLet?_shape code (trel_flattenArgs_shape hG hargs) with
          ⟨he₁, he₂⟩ | ⟨o₁, o₂, he₁, he₂, ho⟩
        · rw [he₁, he₂]
          exact congrArg (Option.map (· + 1)) (ih _ _ b pk
            (CtxPred.append (P := fun _ => ArgShapeEq) mem_zip_noneArgTup_shape hG) hD)
        · rw [he₁, he₂]
          exact ih o₁ o₂ (b + 1) pk
            (CtxPred.append (P := fun _ => ArgShapeEq) (ArgShapeEq.mem_zip ho) hG) hD
      | _ => rfl
  | roAddr _ _ ih | fnAddr _ _ ih | load _ _ _ ih =>
    intro budget p hG hD
    cases budget with | zero => cases p <;> rfl | succ b =>
      cases p with
      | node1 pk =>
        exact congrArg (Option.map (· + 1))
          (ih _ _ b pk (CtxPred.cons (P := fun _ => ArgShapeEq) rfl hG) hD)
      | _ => rfl
  | store _ _ _ ih =>
    intro budget p hG hD
    cases budget with | zero => cases p <;> rfl | succ b =>
      cases p with | node1 pk => exact congrArg (Option.map (· + 1)) (ih b pk hG hD) | _ => rfl
  | call _ _ _ ih | callTable _ _ _ _ ih | callInd _ _ _ ih =>
    intro budget p hG hD
    cases budget with | zero => cases p <;> rfl | succ b =>
      cases p with
      | node1 pk =>
        exact congrArg (Option.map (· + 1)) (ih _ _ b pk
          (CtxPred.append (P := fun _ => ArgShapeEq) mem_zip_noneArgTup_shape hG) hD)
      | _ => rfl
  | jnz hc _ _ iht ihe =>
    intro budget p hG hD
    cases budget with | zero => cases p <;> rfl | succ b =>
      cases p with
      | node2 pt pe =>
        dsimp only [validateInline]
        exact argShapeEq_bool_elim (ArgShapeEq.flattenArg hG hc)
          (fun _ _ ec₁ ec₂ => by
            rw [ec₁, ec₂, iht b pt hG hD]; dsimp only [Bind.bind, Option.bind]
            cases validateInline b pt _ with
            | none => rfl | some st => dsimp only; rw [ihe (b - st) pe hG hD])
          (fun bv ec₁ ec₂ => by
            rw [ec₁, ec₂]; cases bv with
            | false => exact ihe (b + 1) pe hG hD | true => exact iht (b + 1) pt hG hD)
      | _ => rfl
  | jump hj hargs =>
    intro budget p hG hD
    cases budget with | zero => cases p <;> rfl | succ b =>
      cases p with
      | jump _ =>
        obtain ⟨hts, hsinl⟩ := hD _ hj; have hfa := trel_flattenArgs_shape hG hargs
        dsimp only [validateInline]; rw [hts.canEmit_eq hfa, hsinl _ _ hfa]
      | _ => rfl
  | stackalloc _ _ _ _ _ _ | ret _ | exit _ _ | hlt | group _ _ _ _ =>
    intro budget p _ _; cases budget <;> cases p <;> rfl

/-! ### Shared Step Helpers for `rewriteCTInline_wf` & `rewriteCTAux_wf` -/

section PrivateCTSteps
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
variable {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
variable {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
variable {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}

private theorem ctLet_wf_step {sig ts : List Ty} (code : OpCode sig ts)
    {a₁ : Tup (Arg (Arg (CTOptV V₁))) sig} {a₂ : Tup (Arg (Arg (CTOptV V₂))) sig}
    {k₁ : Tup (Arg (CTOptV V₁)) ts → Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {k₂ : Tup (Arg (CTOptV V₂)) ts → Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs}
    {rw₁ : CTPlan → Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs → Expr V₁ L₁ rs}
    {rw₂ : CTPlan → Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs → Expr V₂ L₂ rs}
    (pk : CTPlan) (hargs : TRel (ArgRel G) a₁ a₂)
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) (hD : CTDRel G' D' D)
    (ih : ∀ xs₁ xs₂ {G'' D''},
      (∀ p ∈ Tup.zip xs₁ xs₂ ++ G, OptArgRel G'' p.1 p.2.1 p.2.2) → CTDRel G'' D'' D →
      Wf G'' D'' (rw₁ pk (k₁ xs₁)) (rw₂ pk (k₂ xs₂))) :
    Wf G' D'
      (match evalThreadLet? code (flattenArgs a₁) with
        | some out => rw₁ pk (k₁ out)
        | none => match toRealArgs? (flattenArgs a₁) with
          | some r => .let_ ⟨code, r⟩ fun xs => rw₁ pk (k₁ (toOptArgTup xs)) | none => .hlt)
      (match evalThreadLet? code (flattenArgs a₂) with
        | some out => rw₂ pk (k₂ out)
        | none => match toRealArgs? (flattenArgs a₂) with
          | some r => .let_ ⟨code, r⟩ fun xs => rw₂ pk (k₂ (toOptArgTup xs)) | none => .hlt) := by
  have hfa := trel_flattenArgs_opt hG hargs
  rcases evalThreadLet?_opt_rel code hfa with ⟨he₁, he₂⟩ | ⟨o₁, o₂, he₁, he₂, ho⟩
  · rw [he₁, he₂]; obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel hfa; rw [hr₁, hr₂]
    exact .let_ (.mk code hr) fun xs₁ xs₂ =>
      ih _ _ (ctx_optArgRel_append (mem_zip_toOptArgTup xs₁ xs₂) hG)
        (hD.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))
  · rw [he₁, he₂]; exact ih o₁ o₂ (ctx_optArgRel_append_same (mem_zip_optArgRel ho) hG) hD

private theorem ctJnz_wf_step
    {c₁ : Arg (Arg (CTOptV V₁)) .bool} {c₂ : Arg (Arg (CTOptV V₂)) .bool}
    (hc : ArgRel G .bool c₁ c₂) (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2)
    {t₁ e₁ : Expr V₁ L₁ rs} {t₂ e₂ : Expr V₂ L₂ rs}
    (ht : Wf G' D' t₁ t₂) (he : Wf G' D' e₁ e₂) :
    Wf G' D'
      (match flattenArg c₁ with
        | .imm true => t₁ | .imm false => e₁
        | .var (some v) => .jnz (.var v) t₁ e₁ | .var none => .hlt)
      (match flattenArg c₂ with
        | .imm true => t₂ | .imm false => e₂
        | .var (some v) => .jnz (.var v) t₂ e₂ | .var none => .hlt) := by
  have hfl := OptArgRel.flattenArg hG hc
  generalize flattenArg c₁ = x₁ at hfl ⊢; generalize flattenArg c₂ = x₂ at hfl ⊢
  cases hfl with
  | var hm => exact .jnz (.var hm) ht he
  | imm b => cases b with | false => exact he | true => exact ht

private theorem ctBindOne_wf {t : Ty} {k₁ : V₁ t → Expr V₁ L₁ rs} {k₂ : V₂ t → Expr V₂ L₂ rs}
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) (hD : CTDRel G' D' D)
    (ih : ∀ (v₁ : V₁ t) (v₂ : V₂ t),
      (∀ p ∈ ⟨t, .var (some v₁), .var (some v₂)⟩ :: G,
        OptArgRel (⟨t, v₁, v₂⟩ :: G') p.1 p.2.1 p.2.2) →
      CTDRel (⟨t, v₁, v₂⟩ :: G') D' D → Wf (⟨t, v₁, v₂⟩ :: G') D' (k₁ v₁) (k₂ v₂)) :
    ∀ v₁ v₂, Wf (⟨t, v₁, v₂⟩ :: G') D' (k₁ v₁) (k₂ v₂) := fun v₁ v₂ =>
  ih v₁ v₂ (ctx_optArgRel_cons_var hG v₁ v₂)
    (hD.weaken (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h))

private theorem ctBindTup_wf {bs : List Ty}
    {k₁ : Tup V₁ bs → Expr V₁ L₁ rs} {k₂ : Tup V₂ bs → Expr V₂ L₂ rs}
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) (hD : CTDRel G' D' D)
    (ih : ∀ (xs₁ : Tup V₁ bs) (xs₂ : Tup V₂ bs),
      (∀ p ∈ Tup.zip (toOptArgTup xs₁) (toOptArgTup xs₂) ++ G,
        OptArgRel (Tup.zip xs₁ xs₂ ++ G') p.1 p.2.1 p.2.2) →
      CTDRel (Tup.zip xs₁ xs₂ ++ G') D' D → Wf (Tup.zip xs₁ xs₂ ++ G') D' (k₁ xs₁) (k₂ xs₂)) :
    ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G') D' (k₁ xs₁) (k₂ xs₂) :=
  fun xs₁ xs₂ => ih xs₁ xs₂ (ctx_optArgRel_append (mem_zip_toOptArgTup xs₁ xs₂) hG)
    (hD.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))

private theorem rewriteCTInline_wf
    {e₁ : Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {e₂ : Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs} (hwf : Wf G D e₁ e₂) :
    ∀ (p : CTPlan) {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂},
      (∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) → CTDRel G' D' D →
      Wf G' D' (rewriteCTInline p e₁) (rewriteCTInline p e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      rcases hop with ⟨code, hargs⟩; dsimp only [rewriteCTInline]
      exact ctLet_wf_step code pk hargs hG hD fun xs₁ xs₂ {_ _} hG' hD' => ih xs₁ xs₂ pk hG' hD'
    | _ => exact .hlt
  | roAddr sym _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      exact .roAddr sym (ctBindOne_wf hG hD fun v₁ v₂ => ih (.var (some v₁)) (.var (some v₂)) pk)
    | _ => exact .hlt
  | fnAddr sym _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      exact .fnAddr sym (ctBindOne_wf hG hD fun v₁ v₂ => ih (.var (some v₁)) (.var (some v₂)) pk)
    | _ => exact .hlt
  | load t ha _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hr₁, hr₂, hr⟩ := (OptArgRel.flattenArg hG ha).toRealArg?
      dsimp only [rewriteCTInline]; rw [hr₁, hr₂]
      exact .load t hr (ctBindOne_wf hG hD fun v₁ v₂ => ih (.var (some v₁)) (.var (some v₂)) pk)
    | _ => exact .hlt
  | store hv ha _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hrv₁, hrv₂, hrv⟩ := (OptArgRel.flattenArg hG hv).toRealArg?
      obtain ⟨_, _, hra₁, hra₂, hra⟩ := (OptArgRel.flattenArg hG ha).toRealArg?
      dsimp only [rewriteCTInline]; rw [hrv₁, hrv₂, hra₁, hra₂]; exact .store hrv hra (ih pk hG hD)
    | _ => exact .hlt
  | call f hargs _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hargs)
      dsimp only [rewriteCTInline]; rw [hr₁, hr₂]
      exact .call f hr (ctBindTup_wf hG hD fun xs₁ xs₂ => ih (toOptArgTup xs₁) (toOptArgTup xs₂) pk)
    | _ => exact .hlt
  | callTable tbl hidx hargs _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hi₁, hi₂, hi⟩ := (OptArgRel.flattenArg hG hidx).toRealArg?
      obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hargs)
      dsimp only [rewriteCTInline]; rw [hi₁, hi₂, hr₁, hr₂]
      exact .callTable tbl hi hr
        (ctBindTup_wf hG hD fun xs₁ xs₂ => ih (toOptArgTup xs₁) (toOptArgTup xs₂) pk)
    | _ => exact .hlt
  | callInd hfn hargs _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hf₁, hf₂, hf⟩ := (OptArgRel.flattenArg hG hfn).toRealArg?
      obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hargs)
      dsimp only [rewriteCTInline]; rw [hf₁, hf₂, hr₁, hr₂]
      exact .callInd hf hr
        (ctBindTup_wf hG hD fun xs₁ xs₂ => ih (toOptArgTup xs₁) (toOptArgTup xs₂) pk)
    | _ => exact .hlt
  | stackalloc _ _ _ _ _ _ | hlt | group _ _ _ _ => intro p _ _ _ _; cases p <;> exact .hlt
  | jnz hc _ _ iht ihe => intro p G' D' hG hD; cases p with
    | node2 pt pe =>
      dsimp only [rewriteCTInline]; exact ctJnz_wf_step hc hG (iht pt hG hD) (ihe pe hG hD)
    | _ => exact .hlt
  | jump hj hargs => intro p G' D' hG hD; cases p with
    | jump _ =>
      have hhl := hD _ hj; have hfa := trel_flattenArgs_opt hG hargs
      dsimp only [rewriteCTInline]
      rw [hhl.1.shape.canEmit_eq (TRel.mono (fun _ _ _ h => h.shape) hfa)]
      cases (CTLabel.target _).canEmit (flattenArgs _) with
      | true => rw [ite_eq_left rfl, ite_eq_left rfl]; exact hhl.1.emit_wf hfa
      | false =>
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        exact oRel_elim (hhl.2.1 (fun _ h => h) (fun _ h => h) _ _ hfa)
          (fun h1 h2 => by rw [h1, h2]; exact .hlt) (fun _ _ h1 h2 h => by rw [h1, h2]; exact h)
    | _ => exact .hlt
  | ret hvs => intro p G' _ hG _; cases p with
    | leaf => obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hvs)
              dsimp only [rewriteCTInline]; rw [hr₁, hr₂]; exact .ret hr
    | _ => exact .hlt
  | exit f hargs => intro p G' _ hG _; cases p with
    | leaf => obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hargs)
              dsimp only [rewriteCTInline]; rw [hr₁, hr₂]; exact .exit f hr
    | _ => exact .hlt

end PrivateCTSteps

/-! ### `splitLabelTup`, `buildTargets`, `attachInlines`, `rewriteCTBlocks`, `rewriteCTAux_wf` -/

section PrivateCTGroup
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}

private theorem splitLabelTup_rel {D' : Ctx L₁ L₂}
    (as bs : List (List Ty)) : ∀ (js₁ : Tup L₁ (as ++ bs)) (js₂ : Tup L₂ (as ++ bs)),
    (∀ p ∈ Tup.zip js₁ js₂, p ∈ D') →
    (∀ p ∈ Tup.zip (splitLabelTup as bs js₁).1 (splitLabelTup as bs js₂).1, p ∈ D') ∧
      (∀ p ∈ Tup.zip (splitLabelTup as bs js₁).2 (splitLabelTup as bs js₂).2, p ∈ D') := by
  induction as with
  | nil => intro js₁ js₂ h; exact And.intro (fun _ hp => by cases hp) h
  | cons _ as ih =>
    intro ⟨j₁, js₁⟩ ⟨j₂, js₂⟩ h
    have hrec := ih js₁ js₂ fun _ hp => h _ (List.mem_cons_of_mem _ hp)
    refine ⟨fun p hp => ?_, hrec.2⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h _ List.mem_cons_self
    · exact hrec.1 _ hp'

private theorem splitOptLabel_rel {D' : Ctx L₁ L₂} {ts : List Ty} (b : Bool) {rest : List (List Ty)}
    (js₁ : Tup L₁ ((if b then [ts] else []) ++ rest))
    (js₂ : Tup L₂ ((if b then [ts] else []) ++ rest)) (h : ∀ p ∈ Tup.zip js₁ js₂, p ∈ D') :
    ORel (fun l₁ l₂ => ⟨ts, l₁, l₂⟩ ∈ D') (splitOptLabel b js₁).1 (splitOptLabel b js₂).1 ∧
    (∀ p ∈ Tup.zip (splitOptLabel b js₁).2 (splitOptLabel b js₂).2, p ∈ D') := by
  cases b with
  | false => exact ⟨trivial, h⟩
  | true =>
    rcases js₁ with ⟨_, _⟩; rcases js₂ with ⟨_, _⟩
    exact ⟨h _ List.mem_cons_self, fun _ hp => h _ (List.mem_cons_of_mem _ hp)⟩

private theorem mkActTarget_rel {D' : Ctx L₁ L₂} (ts : List Ty) (act : BlockAct)
    (js₁ : Tup L₁ (actSig ts act)) (js₂ : Tup L₂ (actSig ts act))
    (h : ∀ p ∈ Tup.zip js₁ js₂, p ∈ D') :
    CTTargetRel (V₁ := V₁) (V₂ := V₂) D' (mkActTarget ts act js₁) (mkActTarget ts act js₂) := by
  cases act with
  | keep kb _ =>
    cases kb with | true => exact h _ List.mem_cons_self | false => exact trivial
  | splitBool p keepT keepF keepDisp _ _ =>
    dsimp only [actSig] at js₁ js₂ h; dsimp only [mkActTarget]
    revert js₁ js₂ h; generalize splitMember? p ts = sp
    cases sp with
    | none => intro js₁ js₂ h; exact h _ List.mem_cons_self
    | some _ =>
      intro js₁ js₂ h
      have hD := splitOptLabel_rel keepDisp _ _ h
      have hT := splitOptLabel_rel keepT _ _ hD.2
      have hF := splitOptLabel_rel keepF _ _ hT.2
      exact ⟨rfl, hT.1, hF.1, hD.1⟩

private theorem buildTargets_rel {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (acts : List BlockAct) (sig : List (List Ty))
    (js₁ : Tup L₁ (threadSig acts sig)) (js₂ : Tup L₂ (threadSig acts sig))
    (h : ∀ p ∈ Tup.zip js₁ js₂, p ∈ D') :
    CTDRel G' D' (Tup.zip (buildTargets (V := V₁) (rs := rs) acts sig js₁)
      (buildTargets (V := V₂) (rs := rs) acts sig js₂)) := by
  induction sig generalizing acts with
  | nil => intro _ hp; nomatch hp
  | cons ts sig ih =>
    cases acts with
    | nil =>
      rcases js₁ with ⟨j₁, js₁⟩; rcases js₂ with ⟨j₂, js₂⟩
      exact CtxPred.cons (P := fun _ => CTLabelRel G' D')
        ⟨h _ List.mem_cons_self, fun _ _ _ _ _ => trivial, fun _ _ _ => rfl⟩
        (ih [] js₁ js₂ fun _ hq => h _ (List.mem_cons_of_mem _ hq))
    | cons a acts =>
      have hsp := splitLabelTup_rel (actSig ts a) (threadSig acts sig) js₁ js₂ h
      exact CtxPred.cons (P := fun _ => CTLabelRel G' D')
        ⟨mkActTarget_rel ts a _ _ hsp.1, fun _ _ _ _ _ => trivial, fun _ _ _ => rfl⟩
        (ih acts _ _ hsp.2)

private theorem tryMakeInlineLabel_sim {ts : List Ty}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    (hG : ∀ p ∈ G, ArgShapeEq p.2.1 p.2.2) (hD : CTDSim D)
    {b₁ : Tup (Arg (CTOptV V₁)) ts → Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {b₂ : Tup (Arg (CTOptV V₂)) ts → Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs}
    (hb : ∀ a₁ a₂, Wf (Tup.zip a₁ a₂ ++ G) D (b₁ a₁) (b₂ a₂))
    (a : BlockAct) (pb : CTPlan) {l₁ : CTLabel V₁ L₁ rs ts} {l₂ : CTLabel V₂ L₂ rs ts}
    (hl : CTLabelSim l₁ l₂) :
    CTLabelSim (tryMakeInlineLabel a pb b₁ l₁) (tryMakeInlineLabel a pb b₂ l₂) := by
  have hcheck : ∀ a₁ a₂, TRel (fun _ => ArgShapeEq) a₁ a₂ → ∀ (budget : Nat),
      (peelThreadHead 4 false pb (b₁ a₁)).1 = (peelThreadHead 4 false pb (b₂ a₂)).1 ∧
      (peelThreadHead 4 false pb (b₁ a₁)).2.1 = (peelThreadHead 4 false pb (b₂ a₂)).2.1 ∧
      (validateInline budget (peelThreadHead 4 false pb (b₁ a₁)).2.1
        (peelThreadHead 4 false pb (b₁ a₁)).2.2).isSome =
      (validateInline budget (peelThreadHead 4 false pb (b₂ a₂)).2.1
        (peelThreadHead 4 false pb (b₂ a₂)).2.2).isSome := by
    intro a₁ a₂ ha budget
    obtain ⟨hres, hp', G₁, hG₁, hwf₁⟩ := peelThreadHead_sim 4 false pb (hb a₁ a₂)
      (CtxPred.append (P := fun _ => ArgShapeEq) (ArgShapeEq.mem_zip ha) hG)
    exact ⟨hres, hp', by rw [hp', validateInline_sim budget _ hwf₁ hG₁ hD]⟩
  cases a with
  | keep _ allow =>
    cases allow with | false => exact hl | true =>
      refine ⟨hl.1, fun a₁ a₂ ha => ?_⟩
      obtain ⟨hres, _, hval⟩ :=
        hcheck a₁ a₂ ha (if (peelThreadHead 4 false pb (b₂ a₂)).1 then 8 else 3)
      dsimp only [tryMakeInlineLabel]; rw [hres, hval]; cases (validateInline _ _ _).isSome <;> rfl
  | splitBool _ _ _ _ inlT inlF =>
    dsimp only [tryMakeInlineLabel]
    cases hinl : (inlT || inlF) with | false => exact hl | true =>
      refine ⟨hl.1, fun a₁ a₂ ha => ?_⟩
      obtain ⟨hres, _, hval8⟩ := hcheck a₁ a₂ ha 8
      rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only; rw [hres, hval8]
      cases (peelThreadHead 4 false pb (b₂ a₂)).1 <;> cases (validateInline 8 _ _).isSome <;> rfl

private theorem peel_validate_wf {ts : List Ty}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {G' G'' : Ctx V₁ V₂} {D' D'' : Ctx L₁ L₂}
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) (hD : CTDRel G' D' D)
    (hG'' : ∀ p ∈ G', p ∈ G'') (hD'' : ∀ p ∈ D', p ∈ D'')
    {b₁ : Tup (Arg (CTOptV V₁)) ts → Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {b₂ : Tup (Arg (CTOptV V₂)) ts → Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs}
    (hb : ∀ a₁ a₂, Wf (Tup.zip a₁ a₂ ++ G) D (b₁ a₁) (b₂ a₂)) (pb : CTPlan)
    {a₁ : Tup (Arg (CTOptV V₁)) ts} {a₂ : Tup (Arg (CTOptV V₂)) ts}
    (ha : TRel (OptArgRel G'') a₁ a₂) (budget : Nat) :
    let r₁ := peelThreadHead 4 false pb (b₁ a₁); let r₂ := peelThreadHead 4 false pb (b₂ a₂)
    r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 ∧
      (validateInline budget r₁.2.1 r₁.2.2).isSome =
        (validateInline budget r₂.2.1 r₂.2.2).isSome ∧
      Wf G'' D'' (rewriteCTInline r₁.2.1 r₁.2.2) (rewriteCTInline r₂.2.1 r₂.2.2) := by
  obtain ⟨hres, hp', G₁, hG₁, hwf₁⟩ := peelThreadHead_wf 4 false pb (hb a₁ a₂)
    (ctx_optArgRel_append_same (mem_zip_optArgRel ha) (fun p hp => (hG p hp).weaken hG''))
  refine ⟨hres, hp', ?_, ?_⟩
  · rw [hp', validateInline_sim budget _ hwf₁ (fun p hp => (hG₁ p hp).shape) hD.toSim]
  · rw [hp']; exact rewriteCTInline_wf hwf₁ _ hG₁ (hD.weaken hG'' hD'')

private theorem tryMakeInlineLabel_rel {ts : List Ty}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) (hD : CTDRel G' D' D)
    {b₁ : Tup (Arg (CTOptV V₁)) ts → Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {b₂ : Tup (Arg (CTOptV V₂)) ts → Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs}
    (hb : ∀ a₁ a₂, Wf (Tup.zip a₁ a₂ ++ G) D (b₁ a₁) (b₂ a₂))
    (a : BlockAct) (pb : CTPlan) {l₁ : CTLabel V₁ L₁ rs ts} {l₂ : CTLabel V₂ L₂ rs ts}
    (hl : CTLabelRel G' D' l₁ l₂) :
    CTLabelRel G' D' (tryMakeInlineLabel a pb b₁ l₁) (tryMakeInlineLabel a pb b₂ l₂) := by
  have hsimLbl := tryMakeInlineLabel_sim (fun p hp => (hG p hp).shape) hD.toSim hb a pb hl.toSim
  cases a with
  | keep _ allow =>
    cases allow with | false => exact hl | true =>
      refine ⟨hl.1, fun {G'' D''} hG'' hD'' a₁ a₂ ha => ?_, hsimLbl.2⟩
      obtain ⟨hres, _, hval, hrw⟩ := peel_validate_wf hG hD hG'' hD'' hb pb ha
        (if (peelThreadHead 4 false pb (b₂ a₂)).1 then 8 else 3)
      dsimp only [tryMakeInlineLabel]; rw [hres, hval]
      cases (validateInline _ (peelThreadHead 4 false pb (b₂ a₂)).2.1
          (peelThreadHead 4 false pb (b₂ a₂)).2.2).isSome with
      | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; trivial
      | true => rw [ite_eq_left rfl, ite_eq_left rfl]; exact hrw
  | splitBool _ _ _ _ inlT inlF =>
    dsimp only [tryMakeInlineLabel]
    by_cases hinl : (inlT || inlF) = true
    · rw [ite_eq_left hinl, ite_eq_left hinl]
      have hsim2 := hsimLbl.2; dsimp only [tryMakeInlineLabel] at hsim2
      rw [ite_eq_left hinl, ite_eq_left hinl] at hsim2
      refine ⟨hl.1, fun {G'' D''} hG'' hD'' a₁ a₂ ha => ?_, hsim2⟩
      obtain ⟨hres, _, hval8, hrw⟩ := peel_validate_wf hG hD hG'' hD'' hb pb ha 8
      dsimp only; rw [hres, hval8]
      cases (peelThreadHead 4 false pb (b₂ a₂)).1 <;>
        cases (validateInline 8 (peelThreadHead 4 false pb (b₂ a₂)).2.1
          (peelThreadHead 4 false pb (b₂ a₂)).2.2).isSome <;>
        first | trivial | (rw [Bool.true_and, ite_eq_left rfl, ite_eq_left rfl]; exact hrw)
    · rw [ite_eq_right hinl, ite_eq_right hinl]; exact hl

private theorem attachInlines_gen
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {P : ∀ ts, CTLabel V₁ L₁ rs ts → CTLabel V₂ L₂ rs ts → Prop}
    (htry : ∀ {ts} (a : BlockAct) (pb : CTPlan)
      {b₁ : Tup (Arg (CTOptV V₁)) ts → Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
      {b₂ : Tup (Arg (CTOptV V₂)) ts → Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs},
      (∀ a₁ a₂, Wf (Tup.zip a₁ a₂ ++ G) D (b₁ a₁) (b₂ a₂)) →
      ∀ {l₁ l₂}, P ts l₁ l₂ → P ts (tryMakeInlineLabel a pb b₁ l₁) (tryMakeInlineLabel a pb b₂ l₂))
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs₁ : Blocks (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs sig)
    (bs₂ : Blocks (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs sig) (hwfB : WfB G D bs₁ bs₂)
    (ls₁ : Tup (CTLabel V₁ L₁ rs) sig) (ls₂ : Tup (CTLabel V₂ L₂ rs) sig)
    (hls : ∀ p ∈ Tup.zip ls₁ ls₂, P p.1 p.2.1 p.2.2) :
    ∀ p ∈ Tup.zip (attachInlines acts pbs bs₁ ls₁) (attachInlines acts pbs bs₂ ls₂),
      P p.1 p.2.1 p.2.2 := by
  induction sig generalizing acts pbs with
  | nil => cases bs₁; cases bs₂; cases ls₁; cases ls₂; intro _ hp; nomatch hp
  | cons _ _ ih =>
    cases bs₁; cases bs₂; obtain ⟨hb, hbs⟩ := hwfB.cons_inv
    rcases ls₁ with ⟨l₁, ls₁⟩; rcases ls₂ with ⟨l₂, ls₂⟩
    have hl0 := hls _ List.mem_cons_self
    have hls' : ∀ p ∈ Tup.zip ls₁ ls₂, P p.1 p.2.1 p.2.2 :=
      fun _ hq => hls _ (List.mem_cons_of_mem _ hq)
    cases acts with
    | nil => cases pbs <;> exact CtxPred.cons (P := P) hl0 (ih [] .nil _ _ hbs ls₁ ls₂ hls')
    | cons a acts =>
      cases pbs with
      | nil => exact CtxPred.cons (P := P) hl0 (ih [] .nil _ _ hbs ls₁ ls₂ hls')
      | cons pb pbs =>
        exact CtxPred.cons (P := P) (htry a pb hb hl0) (ih acts pbs _ _ hbs ls₁ ls₂ hls')

private theorem attachInlines_rel
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))} {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (hG : ∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) (hD : CTDRel G' D' D)
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs₁ : Blocks (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs sig)
    (bs₂ : Blocks (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs sig) (hwfB : WfB G D bs₁ bs₂)
    (ls₁ : Tup (CTLabel V₁ L₁ rs) sig) (ls₂ : Tup (CTLabel V₂ L₂ rs) sig)
    (hls : CTDRel G' D' (Tup.zip ls₁ ls₂)) :
    CTDRel G' D' (Tup.zip (attachInlines acts pbs bs₁ ls₁) (attachInlines acts pbs bs₂ ls₂)) :=
  attachInlines_gen (P := fun _ => CTLabelRel G' D')
    (fun {_} a pb {_ _} hb {_ _} hl => tryMakeInlineLabel_rel hG hD hb a pb hl)
    acts pbs bs₁ bs₂ hwfB ls₁ ls₂ hls

end PrivateCTGroup

public theorem attachInlines_sim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
    {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    (hG : ∀ p ∈ G, ArgShapeEq p.2.1 p.2.2) (hD : CTDSim D)
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs₁ : Blocks (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs sig)
    (bs₂ : Blocks (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs sig)
    (hwfB : WfB G D bs₁ bs₂)
    (ls₁ : Tup (CTLabel V₁ L₁ rs) sig) (ls₂ : Tup (CTLabel V₂ L₂ rs) sig)
    (hls : CTDSim (Tup.zip ls₁ ls₂)) :
    CTDSim (Tup.zip (attachInlines acts pbs bs₁ ls₁) (attachInlines acts pbs bs₂ ls₂)) :=
  attachInlines_gen (P := fun _ => CTLabelSim)
    (fun {_} a pb {_ _} hb {_ _} hl => tryMakeInlineLabel_sim hG hD hb a pb hl)
    acts pbs bs₁ bs₂ hwfB ls₁ ls₂ hls

public theorem validTargets_buildTargets_sim {V₂ : Ty → Type} {L₂ : List Ty → Type} {rs : List Ty}
    (acts : List BlockAct) (sig : List (List Ty)) :
    ∀ (Js₂ : Tup L₂ (threadSig acts sig)),
    CTDSim (Tup.zip (validTargets (rs := rs) acts sig)
      (buildTargets (V := V₂) (rs := rs) acts sig Js₂)) := by
  induction sig generalizing acts with
  | nil => intro _ _ hp; nomatch hp
  | cons ts sig ih =>
    intro Js₂
    cases acts with
    | nil =>
      rcases Js₂ with ⟨_, js₂⟩
      exact CtxPred.cons (P := fun _ => CTLabelSim) ⟨trivial, fun _ _ _ => rfl⟩ (ih [] js₂)
    | cons a acts =>
      refine CtxPred.cons (P := fun _ => CTLabelSim) ⟨?_, fun _ _ _ => rfl⟩ (ih acts _)
      cases a with
      | keep kb _ => cases kb <;> trivial
      | splitBool p keepT keepF keepDisp _ _ =>
        dsimp only [validTargets, buildTargets, mkActTarget, CTLabel.noInline]
        dsimp only [threadSig, actSig] at Js₂ ⊢
        revert Js₂; generalize splitMember? p ts = sp
        cases sp with
        | none => intro _; trivial
        | some _ =>
          intro _; dsimp only [CTTargetShape]
          refine ⟨HEq.rfl, ?_, ?_, ?_⟩
          · cases keepT <;> cases keepDisp <;> rfl
          · cases keepT <;> cases keepF <;> cases keepDisp <;> rfl
          · cases keepDisp <;> rfl

public theorem buildTargets_self_sim {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List BlockAct) (sig : List (List Ty)) :
    ∀ (Js : Tup L (threadSig acts sig)),
    CTDSim (Tup.zip (buildTargets (V := V) (rs := rs) acts sig Js)
      (buildTargets (V := V) (rs := rs) acts sig Js)) := by
  induction sig generalizing acts with
  | nil => intro _ _ hp; nomatch hp
  | cons ts sig ih =>
    intro Js
    cases acts with
    | nil =>
      rcases Js with ⟨_, js⟩
      exact CtxPred.cons (P := fun _ => CTLabelSim) ⟨trivial, fun _ _ _ => rfl⟩ (ih [] js)
    | cons a acts =>
      refine CtxPred.cons (P := fun _ => CTLabelSim) ⟨?_, fun _ _ _ => rfl⟩ (ih acts _)
      cases a with
      | keep kb _ => cases kb <;> trivial
      | splitBool p keepT keepF keepDisp _ _ =>
        dsimp only [buildTargets, mkActTarget, CTLabel.noInline]
        dsimp only [threadSig, actSig] at Js ⊢
        revert Js; generalize splitMember? p ts = sp
        cases sp with
        | none => intro _; trivial
        | some _ => intro _; exact ⟨HEq.rfl, rfl, rfl, rfl⟩

section PrivateCTBlocks
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}

private theorem blocksAppend_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {s₁ s₂ : List (List Ty)}
    {bs₁ : Blocks V₁ L₁ rs s₁} {bs₁' : Blocks V₂ L₂ rs s₁}
    {bs₂ : Blocks V₁ L₁ rs s₂} {bs₂' : Blocks V₂ L₂ rs s₂}
    (h₁ : WfB G D bs₁ bs₁') (h₂ : WfB G D bs₂ bs₂') :
    WfB G D (blocksAppend bs₁ bs₂) (blocksAppend bs₁' bs₂') := by
  induction s₁ with
  | nil => cases bs₁; cases bs₁'; exact h₂
  | cons _ _ ih => cases bs₁; cases bs₁'; obtain ⟨hb₁, ht₁⟩ := h₁.cons_inv; exact .cons hb₁ (ih ht₁)

private theorem condConsBlock_wf {ts : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (b : Bool)
    {blk₁ : Unit → Tup V₁ ts → Expr V₁ L₁ rs} {blk₂ : Unit → Tup V₂ ts → Expr V₂ L₂ rs}
    {rest : List (List Ty)} {tl₁ : Blocks V₁ L₁ rs rest} {tl₂ : Blocks V₂ L₂ rs rest}
    (hblk : b = true → ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (blk₁ () xs₁) (blk₂ () xs₂))
    (htl : WfB G D tl₁ tl₂) : WfB G D (condConsBlock b blk₁ tl₁) (condConsBlock b blk₂ tl₂) := by
    cases b with | false => exact htl | true => exact .cons (hblk rfl) htl

private theorem mkHltBlocks_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (sig : List (List Ty)) :
    WfB G D (mkHltBlocks (V := V₁) (rs := rs) sig) (mkHltBlocks (V := V₂) (rs := rs) sig) := by
  induction sig with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fun _ _ => .hlt) ih

private theorem mkSplitBlocks_wf {ts : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (m : Member .bool ts) (keepDisp keepT keepF : Bool)
    {l₁ : CTLabel V₁ L₁ rs ts} {l₂ : CTLabel V₂ L₂ rs ts} (hl : CTTargetRel D l₁.target l₂.target)
    {rwT₁ rwF₁ : Tup V₁ (eraseMem m) → Expr V₁ L₁ rs}
    {rwT₂ rwF₂ : Tup V₂ (eraseMem m) → Expr V₂ L₂ rs}
    (hT : ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (rwT₁ xs₁) (rwT₂ xs₂))
    (hF : ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (rwF₁ xs₁) (rwF₂ xs₂)) :
    WfB G D (mkSplitBlocks m keepDisp keepT keepF l₁ rwT₁ rwF₁)
      (mkSplitBlocks m keepDisp keepT keepF l₂ rwT₂ rwF₂) := by
  refine condConsBlock_wf keepDisp (fun _ xs₁ xs₂ => ?_)
    (condConsBlock_wf keepT (fun _ => hT) (condConsBlock_wf keepF (fun _ => hF) .nil))
  revert hl
  cases l₁.target <;> cases l₂.target <;> intro hl <;>
    try first | exact .hlt | exact False.elim hl
  rename_i m₁ lT1? lF1? _ m₂ lT2? lF2? _
  rcases hl with ⟨rfl, hlt, hlf, _⟩; dsimp only at hlt hlf
  refine oRel_elim hlt (fun h1 h2 => by rw [h1, h2]; exact .hlt)
    fun _ _ h1 h2 htm => oRel_elim hlf (fun h1' h2' => by rw [h1, h2, h1', h2']; exact .hlt)
      fun _ _ h1' h2' hfm => by
        rw [h1, h2, h1', h2']
        have hvar : ArgRel (Tup.zip xs₁ xs₂ ++ G) .bool
            (.var (getTupMem m₁ xs₁)) (.var (getTupMem m₁ xs₂)) := by
          have hm := trel_getTupMem m₁ (toArgTup_trel xs₁ xs₂)
          rw [getTupMem_toArgTup, getTupMem_toArgTup] at hm
          exact hm.weaken (fun _ hp => List.mem_append_left _ hp)
        have hdrop : TRel (ArgRel (Tup.zip xs₁ xs₂ ++ G))
            (dropTupMem m₁ (toArgTup xs₁)) (dropTupMem m₁ (toArgTup xs₂)) :=
          TRel.argRel_weaken (fun _ hp => List.mem_append_left _ hp)
            (trel_dropTupMem m₁ (toArgTup_trel xs₁ xs₂))
        exact .jnz hvar (.jump htm hdrop) (.jump hfm hdrop)

private theorem rewriteCTBlocks_wf {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs₁ : Blocks (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs sig)
    (bs₂ : Blocks (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs sig)
    (ls₁ : Tup (CTLabel V₁ L₁ rs) sig) (ls₂ : Tup (CTLabel V₂ L₂ rs) sig)
    (hls : CTDRel G' D' (Tup.zip ls₁ ls₂))
    (h : ∀ {ts} (i : Member ts sig) pb (a₁ : Tup (Arg (CTOptV V₁)) ts)
        (a₂ : Tup (Arg (CTOptV V₂)) ts) {H'},
        (∀ p ∈ Tup.zip a₁ a₂, OptArgRel H' p.1 p.2.1 p.2.2) →
        Wf (H' ++ G') D' (rewriteCTAux pb (bs₁.get i a₁)) (rewriteCTAux pb (bs₂.get i a₂))) :
    WfB G' D' (rewriteCTBlocks acts pbs bs₁ ls₁) (rewriteCTBlocks acts pbs bs₂ ls₂) := by
  induction sig generalizing acts pbs with
  | nil => cases bs₁; cases bs₂; cases pbs <;> exact mkHltBlocks_wf _
  | cons ts _ ih =>
    cases bs₁; cases bs₂; rcases ls₁ with ⟨l₁, tls₁⟩; rcases ls₂ with ⟨l₂, tls₂⟩
    cases acts with
    | nil => cases pbs <;> exact mkHltBlocks_wf _
    | cons a acts =>
      cases pbs with
      | nil => exact mkHltBlocks_wf _
      | cons pb pbs =>
        refine blocksAppend_wf ?_ (ih acts pbs _ _ tls₁ tls₂
          (fun _ hp => hls _ (List.mem_cons_of_mem _ hp)) (fun i => h (.there i)))
        cases a with
        | keep kb _ =>
          cases kb with
          | true => exact .cons (fun xs₁ xs₂ => h .here pb _ _ (mem_zip_toOptArgTup xs₁ xs₂)) .nil
          | false => exact .nil
        | splitBool p keepT keepF keepDisp _ _ =>
          dsimp only [actSig]; generalize splitMember? p ts = sp
          cases sp with
          | none => exact .cons (fun xs₁ xs₂ => h .here pb _ _ (mem_zip_toOptArgTup xs₁ xs₂)) .nil
          | some m =>
            exact mkSplitBlocks_wf m keepDisp keepT keepF (hls _ List.mem_cons_self).1
              (fun xs₁ xs₂ => h .here pb _ _ (mem_zip_optArgRel
                (trel_insertTupMem m (OptArgRel.imm (t := .bool) true)
                  (toOptArgTup_trel xs₁ xs₂))))
              (fun xs₁ xs₂ => h .here pb _ _ (mem_zip_optArgRel
                (trel_insertTupMem m (OptArgRel.imm (t := .bool) false)
                  (toOptArgTup_trel xs₁ xs₂))))

end PrivateCTBlocks

public theorem rewriteCTAux_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (Arg (CTOptV V₁)) (Arg (CTOptV V₂))}
    {D : Ctx (CTLabel V₁ L₁ rs) (CTLabel V₂ L₂ rs)}
    {e₁ : Expr (Arg (CTOptV V₁)) (CTLabel V₁ L₁ rs) rs}
    {e₂ : Expr (Arg (CTOptV V₂)) (CTLabel V₂ L₂ rs) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (p : CTPlan) {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂},
      (∀ p ∈ G, OptArgRel G' p.1 p.2.1 p.2.2) → CTDRel G' D' D →
      Wf G' D' (rewriteCTAux p e₁) (rewriteCTAux p e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      rcases hop with ⟨code, hargs⟩; dsimp only [rewriteCTAux]
      exact ctLet_wf_step code pk hargs hG hD fun xs₁ xs₂ {_ _} hG' hD' => ih xs₁ xs₂ pk hG' hD'
    | _ => exact .hlt
  | roAddr sym _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      exact .roAddr sym (ctBindOne_wf hG hD fun v₁ v₂ => ih (.var (some v₁)) (.var (some v₂)) pk)
    | _ => exact .hlt
  | fnAddr sym _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      exact .fnAddr sym (ctBindOne_wf hG hD fun v₁ v₂ => ih (.var (some v₁)) (.var (some v₂)) pk)
    | _ => exact .hlt
  | load t ha _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hr₁, hr₂, hr⟩ := (OptArgRel.flattenArg hG ha).toRealArg?
      dsimp only [rewriteCTAux]; rw [hr₁, hr₂]
      exact .load t hr (ctBindOne_wf hG hD fun v₁ v₂ => ih (.var (some v₁)) (.var (some v₂)) pk)
    | _ => exact .hlt
  | store hv ha _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hrv₁, hrv₂, hrv⟩ := (OptArgRel.flattenArg hG hv).toRealArg?
      obtain ⟨_, _, hra₁, hra₂, hra⟩ := (OptArgRel.flattenArg hG ha).toRealArg?
      dsimp only [rewriteCTAux]; rw [hrv₁, hrv₂, hra₁, hra₂]; exact .store hrv hra (ih pk hG hD)
    | _ => exact .hlt
  | call f hargs _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hargs)
      dsimp only [rewriteCTAux]; rw [hr₁, hr₂]
      exact .call f hr (ctBindTup_wf hG hD fun xs₁ xs₂ => ih (toOptArgTup xs₁) (toOptArgTup xs₂) pk)
    | _ => exact .hlt
  | callTable tbl hidx hargs _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hi₁, hi₂, hi⟩ := (OptArgRel.flattenArg hG hidx).toRealArg?
      obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hargs)
      dsimp only [rewriteCTAux]; rw [hi₁, hi₂, hr₁, hr₂]
      exact .callTable tbl hi hr
        (ctBindTup_wf hG hD fun xs₁ xs₂ => ih (toOptArgTup xs₁) (toOptArgTup xs₂) pk)
    | _ => exact .hlt
  | callInd hfn hargs _ ih => intro p G' D' hG hD; cases p with
    | node1 pk =>
      obtain ⟨_, _, hf₁, hf₂, hf⟩ := (OptArgRel.flattenArg hG hfn).toRealArg?
      obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hargs)
      dsimp only [rewriteCTAux]; rw [hf₁, hf₂, hr₁, hr₂]
      exact .callInd hf hr
        (ctBindTup_wf hG hD fun xs₁ xs₂ => ih (toOptArgTup xs₁) (toOptArgTup xs₂) pk)
    | _ => exact .hlt
  | stackalloc size align _ _ ihb ihk => intro p G' D' hG hD; cases p with
    | node2 pb pk =>
      refine .stackalloc size align (fun p₁ p₂ d₁ d₂ => ?_)
        (ctBindTup_wf hG hD fun xs₁ xs₂ => ihk (toOptArgTup xs₁) (toOptArgTup xs₂) pk)
      exact ihb (.var (some p₁)) (.var (some p₂))
        (CTLabel.noInline (.keep d₁)) (CTLabel.noInline (.keep d₂)) pb
        (ctx_optArgRel_cons_var hG p₁ p₂)
        (fun q hq => by
          rcases List.mem_singleton.mp hq with rfl
          exact ⟨List.mem_cons_self, fun _ _ _ _ _ => trivial, fun _ _ _ => rfl⟩)
    | _ => exact .hlt
  | jnz hc _ _ iht ihe => intro p G' D' hG hD; cases p with
    | node2 pt pe =>
      dsimp only [rewriteCTAux]; exact ctJnz_wf_step hc hG (iht pt hG hD) (ihe pe hG hD)
    | _ => exact .hlt
  | jump hj hargs => intro p G' D' hG hD; cases p with
    | jump tryInl => exact CTLabel.emitJump_wf tryInl (hD _ hj) (trel_flattenArgs_opt hG hargs)
    | _ => exact .hlt
  | ret hvs => intro p G' _ hG _; cases p with
    | leaf => obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hvs)
              dsimp only [rewriteCTAux]; rw [hr₁, hr₂]; exact .ret hr
    | _ => exact .hlt
  | exit f hargs => intro p G' _ hG _; cases p with
    | leaf => obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_rel (trel_flattenArgs_opt hG hargs)
              dsimp only [rewriteCTAux]; rw [hr₁, hr₂]; exact .exit f hr
    | _ => exact .hlt
  | hlt => intro p _ _ _ _; cases p <;> exact .hlt
  | @group _ Dc sig b₁ b₂ k₁ k₂ hb _ ihb ihk =>
    intro p G' D' hG hD; cases p with
    | group acts pbs pk =>
      have hGroupRel : ∀ (Js₁ : Tup L₁ (threadSig acts sig))
          (Js₂ : Tup L₂ (threadSig acts sig)),
          let lsNo₁ := buildTargets (V := V₁) (rs := rs) acts sig Js₁
          let lsNo₂ := buildTargets (V := V₂) (rs := rs) acts sig Js₂
          let lsBody₁ := attachInlines acts pbs (b₁ lsNo₁) lsNo₁
          let lsBody₂ := attachInlines acts pbs (b₂ lsNo₂) lsNo₂
          CTDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsNo₁ lsNo₂) ∧
          CTDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsBody₁ lsBody₂ ++ Dc) := by
        intro Js₁ Js₂
        have hNo : CTDRel G' (Tup.zip Js₁ Js₂ ++ D')
            (Tup.zip (buildTargets (V := V₁) (rs := rs) acts sig Js₁)
              (buildTargets (V := V₂) (rs := rs) acts sig Js₂)) :=
          buildTargets_rel acts sig Js₁ Js₂ fun _ hp => List.mem_append_left _ hp
        have hD_sub : CTDRel G' (Tup.zip Js₁ Js₂ ++ D') Dc :=
          hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right (Tup.zip Js₁ Js₂) h)
        exact ⟨hNo, (attachInlines_rel hG (hNo.append hD_sub) acts pbs _ _
          (hb _ _) _ _ hNo).append hD_sub⟩
      refine .group (sig := threadSig acts sig)
        (fun Js₁ Js₂ => rewriteCTBlocks_wf acts pbs _ _ _ _ (hGroupRel Js₁ Js₂).1
          fun {ts} i pb a₁ a₂ {H'} ha => ihb _ _ i a₁ a₂ pb (ctx_optArgRel_append ha hG)
            ((hGroupRel Js₁ Js₂).2.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h)))
        (fun Js₁ Js₂ => ihk _ _ pk hG (hGroupRel Js₁ Js₂).2)
    | _ => exact .hlt

end CondThreadOptImpl

end LeanQbe.T
