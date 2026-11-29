module

public import LeanQbe.T.BedrockWord.Exec
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GroupLfpLemmas

/-!
# Shared Prefix and Diagonal-Context Lemmas for Unified CFG Passes (`Unified.CfgDiagLemmas`)

Shared helper leaf imported privately by `CfgRecoveryLemmas`, `CfgRecoveryProof`, and
`CfgContifyProof` while keeping `FlatLemmas` and `GroupLfpLemmas` private in those modules.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Unified

open LeanQbe.T
open LeanQbe.T.BedrockWord

private theorem listGet?_isSome_lt {α : Type} :
    (xs : List α) → {i : Nat} → (listGet? xs i).isSome = true → i < xs.length
  | [], _, h => by cases h
  | _ :: _, 0, _ => Nat.zero_lt_succ _
  | _ :: xs, _ + 1, h => Nat.succ_lt_succ (listGet?_isSome_lt xs h)

private theorem listGet?_append_left {α : Type} :
    (xs ys : List α) → {i : Nat} → i < xs.length →
    listGet? (xs ++ ys) i = listGet? xs i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, _ + 1, h => listGet?_append_left xs ys (Nat.lt_of_succ_lt_succ h)

private theorem checkArg_idx_lt_local {Γ : List Ty} {t : Ty} {i : Nat}
    (hchk : checkArg Γ t (.var i) = true) : i < Γ.length := by
  apply listGet?_isSome_lt Γ
  dsimp only [checkArg] at hchk
  cases hg : listGet? Γ i with
  | none => rw [hg] at hchk; cases hchk
  | some _ => rfl

/-- Length equality between a typing context and its matching binder list. -/
theorem ctxTypes_length {α : Type} {f : α → Type} :
    {Γ : List α} → {bvs : List ((a : α) × f a)} → CtxTypes Γ bvs → Γ.length = bvs.length
  | _, _, .nil => rfl
  | _, _, .cons h => congrArg Nat.succ (ctxTypes_length h)

/-- Looking up a well-typed variable ignores appended tail binders. -/
theorem lookupV_prefix {V : Ty → Type} {Γ : List Ty}
    {bvs : List ((t : Ty) × V t)} (vsTail : List ((t : Ty) × V t))
    (hctx : CtxTypes Γ bvs) {t : Ty} {i : Nat} (hchk : checkArg Γ t (.var i) = true) :
    lookupV (bvs ++ vsTail) t i = lookupV bvs t i := by
  have hlt : i < bvs.length := by rw [← ctxTypes_length hctx]; exact checkArg_idx_lt_local hchk
  dsimp only [lookupV]
  rw [listGet?_append_left bvs vsTail hlt]

/-- Evaluating a well-typed argument ignores appended tail binders. -/
theorem denoteArg_prefix {V : Ty → Type} {Γ : List Ty}
    {bvs : List ((t : Ty) × V t)} (vsTail : List ((t : Ty) × V t))
    (hctx : CtxTypes Γ bvs) {t : Ty} {a : Arg K t} (hchk : checkArg Γ t a = true) :
    denoteArg (bvs ++ vsTail) a = denoteArg bvs a := by
  cases a with
  | imm _ => rfl
  | var _ =>
      dsimp only [denoteArg]
      rw [lookupV_prefix vsTail hctx hchk]

/-- Evaluating a well-typed argument tuple ignores appended tail binders. -/
theorem denoteArgs_prefix {V : Ty → Type} {Γ : List Ty}
    {bvs : List ((t : Ty) × V t)} (vsTail : List ((t : Ty) × V t))
    (hctx : CtxTypes Γ bvs) :
    {ts : List Ty} → {as : Tup (Arg K) ts} → checkArgs Γ as = true →
    denoteArgs (bvs ++ vsTail) as = denoteArgs bvs as
  | [], (), _ => rfl
  | _ :: _, (_, _), hchk => by
      dsimp only [checkArgs] at hchk
      simp only [Bool.and_eq_true] at hchk
      dsimp only [denoteArgs]
      rw [denoteArg_prefix vsTail hctx hchk.1, denoteArgs_prefix vsTail hctx hchk.2]

/-- Evaluating a well-typed `RegsExpr` ignores appended tail binders. -/
theorem denoteRegsExpr_prefix {V : Ty → Type} {Γ : List Ty}
    {bvs : List ((t : Ty) × V t)} (vsTail : List ((t : Ty) × V t))
    (hctx : CtxTypes Γ bvs) {e : RegsExpr K} (hchk : checkRegsExpr Γ e = true) :
    denoteRegsExpr (bvs ++ vsTail) e = denoteRegsExpr bvs e := by
  dsimp only [checkRegsExpr] at hchk
  simp only [Bool.and_eq_true] at hchk
  dsimp only [denoteRegsExpr]
  rw [denoteArg_prefix vsTail hctx hchk.1.1.1.1.1,
      denoteArg_prefix vsTail hctx hchk.1.1.1.1.2,
      denoteArg_prefix vsTail hctx hchk.1.1.1.2,
      denoteArg_prefix vsTail hctx hchk.1.1.2,
      denoteArg_prefix vsTail hctx hchk.1.2,
      denoteArg_prefix vsTail hctx hchk.2]

/-- Diagonal value context pairing each bound value with itself. -/
def diagCtxOfV : List ((t : Ty) × Val t) → Ctx Val Val :=
  List.map (fun ⟨t, v⟩ => ⟨t, v, v⟩)

/-- Diagonal label context pairing each bound continuation with itself. -/
@[expose] def diagCtxOfL : List ((ts : List Ty) × Cont ts) → Ctx Cont Cont :=
  List.map (fun ⟨ts, l⟩ => ⟨ts, l, l⟩)

/-- Diagonal value context relates a binder list to itself. -/
theorem ctxRel_diagV : (vs : List ((t : Ty) × Val t)) → CtxRel (diagCtxOfV vs) vs vs
  | [] => .nil
  | _ :: vs => .cons List.mem_cons_self
      ((ctxRel_diagV vs).mono fun _ hp => List.mem_cons_of_mem _ hp)

/-- Diagonal value context satisfies `DiagV`. -/
theorem diagV_diagCtx : (vs : List ((t : Ty) × Val t)) → DiagV (diagCtxOfV vs)
  | [], _, h => nomatch h
  | _ :: vs, p, hp => by
      cases hp with
      | head => rfl
      | tail _ hp => exact diagV_diagCtx vs p hp

/-- Diagonal label context relates a continuation list to itself. -/
theorem ctxRel_diagL : (ls : List ((ts : List Ty) × Cont ts)) →
    CtxRel (diagCtxOfL ls) ls ls
  | [] => .nil
  | _ :: ls => .cons List.mem_cons_self
      ((ctxRel_diagL ls).mono fun _ hp => List.mem_cons_of_mem _ hp)

/-- Diagonal label context satisfies `MonoD`. -/
theorem monoD_diagL : (ls : List ((ts : List Ty) × Cont ts)) → MonoD (diagCtxOfL ls)
  | [], _, h => nomatch h
  | _ :: ls, p, hp => by
      cases hp with
      | head => exact fun _ _ h => h
      | tail _ hp => exact monoD_diagL ls p hp

end LeanQbe.T.Unified
