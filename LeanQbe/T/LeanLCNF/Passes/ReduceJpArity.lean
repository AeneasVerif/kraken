module

public import LeanQbe.T.LeanLCNF.Passes.ElimDead

/-!
# Verified Join-Point Arity Reduction & Simplification (`ReduceJpArity`)

Bottom-up join-point optimization pass over impure `LeanLCNF` (`LcCode`) combining unused-JP
elimination, dead JP param elimination, trivial-jump simplification (`.ret`, `.jmp`, `.unreach`),
and single-use non-recursive JP inlining. Proved unconditionally sound against `Sem.PWp`
(`reduceJpArity_sound`, `<= std3`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 0. Compact Proof Helpers (Zero `simp` / `split`) -/

private theorem and_t_l {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true_iff.mp h).1
private theorem and_t_r {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true_iff.mp h).2
private theorem and_mk {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl
private theorem or_t_l {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
private theorem or_t_r {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a <;> first | rfl | exact h
private theorem or_f_l {a b : Bool} (h : (a || b) = false) : a = false :=
  (Bool.or_eq_false_iff.mp h).1
private theorem or_f_r {a b : Bool} (h : (a || b) = false) : b = false :=
  (Bool.or_eq_false_iff.mp h).2
private theorem or_f_mk {a b : Bool} (ha : a = false) (hb : b = false) : (a || b) = false := by
  rw [ha, hb]; rfl
private theorem not_eq_t {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h

private theorem pvalSet_ne {ρ : PValEnv} {x y : Nat} {v : PVal} (h : y ≠ x) :
    ρ.set x v y = ρ y := by dsimp only [PValEnv.set]; exact ite_eq_right h
private theorem pvalSet_eq (ρ : PValEnv) (x : Nat) (v : PVal) : ρ.set x v x = some v := by
  dsimp only [PValEnv.set]; exact ite_eq_left rfl
private theorem pjSet_ne {J : PJEnv} {j i : Nat} {P : List PVal → Prop} (h : i ≠ j) :
    J.set j P i = J i := by dsimp only [PJEnv.set]; exact ite_eq_right h
private theorem pjSet_eq (J : PJEnv) (j : Nat) (P : List PVal → Prop) : J.set j P j = P := by
  dsimp only [PJEnv.set]; exact ite_eq_left rfl

private theorem oset_step {ar : PArity} {Δ : PEnv} {J₁ J₂ : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {x i : Nat} {y : LcArg} {k₁ k₂ : LcCode}
    (hk : ∀ xv', PWp ar Δ J₁ (ρ.set x xv') Q X k₁ → PWp ar Δ J₂ (ρ.set x xv') Q X k₂) :
    PWp ar Δ J₁ ρ Q X (.oset x i y k₁) → PWp ar Δ J₂ ρ Q X (.oset x i y k₂) := by
  dsimp only [PWp]; cases ρ x with | none => exact id | some xv =>
  cases ρ.evalArg y with | none => exact id | some yv =>
  dsimp only; cases xv.setObj i yv with | none => exact id | some xv' => exact hk xv'

private theorem uset_step {ar : PArity} {Δ : PEnv} {J₁ J₂ : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {x i y : Nat} {k₁ k₂ : LcCode}
    (hk : ∀ xv', PWp ar Δ J₁ (ρ.set x xv') Q X k₁ → PWp ar Δ J₂ (ρ.set x xv') Q X k₂) :
    PWp ar Δ J₁ ρ Q X (.uset x i y k₁) → PWp ar Δ J₂ ρ Q X (.uset x i y k₂) := by
  dsimp only [PWp]; cases ρ x with | none => exact id | some xv =>
  cases ρ y with | none => exact id | some yv =>
  dsimp only; cases xv.setUsize i yv with | none => exact id | some xv' => exact hk xv'

private theorem sset_step {ar : PArity} {Δ : PEnv} {J₁ J₂ : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {x n off y : Nat} {ty : LcTy} {k₁ k₂ : LcCode}
    (hk : ∀ xv', PWp ar Δ J₁ (ρ.set x xv') Q X k₁ → PWp ar Δ J₂ (ρ.set x xv') Q X k₂) :
    PWp ar Δ J₁ ρ Q X (.sset x n off y ty k₁) → PWp ar Δ J₂ ρ Q X (.sset x n off y ty k₂) := by
  dsimp only [PWp]; cases ρ x with | none => exact id | some xv =>
  cases ρ y with | none => exact id | some yv =>
  dsimp only; cases xv.setScalar n off ty yv with | none => exact id | some xv' => exact hk xv'

/-! ## 1. Dead Join-Point Parameter Elimination -/

/-- Filter a list by a parallel boolean mask. -/
@[expose] def filterByMask {α : Type} : List Bool → List α → List α
  | b :: bs, x :: xs => if b then x :: filterByMask bs xs else filterByMask bs xs
  | _, _ => []

theorem filterByMask_length_eq {α β : Type} :
    ∀ {keep : List Bool} {xs : List α} {ys : List β},
      keep.length = xs.length → keep.length = ys.length →
      (filterByMask keep xs).length = (filterByMask keep ys).length
  | [], [], [], _, _ => rfl
  | b :: _, _ :: _, _ :: _, h1, h2 => by
    dsimp only [filterByMask]
    cases b with
    | false => exact filterByMask_length_eq (Nat.succ.inj h1) (Nat.succ.inj h2)
    | true => exact congrArg Nat.succ (filterByMask_length_eq (Nat.succ.inj h1) (Nat.succ.inj h2))
  | [], _ :: _, _, h1, _ | _ :: _, [], _, h1, _ => nomatch h1
  | [], [], _ :: _, _, h2 | _ :: _, _ :: _, [], _, h2 => nomatch h2

theorem evalArgs_length_eq {ρ : PValEnv} :
    ∀ {as : List LcArg} {vs : List PVal}, ρ.evalArgs as = some vs → vs.length = as.length := by
  intro as
  induction as with
  | nil => intro vs h; cases h; rfl
  | cons a rest ih =>
    intro vs h; dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a with
    | none => rw [ha] at h; cases h
    | some v =>
      rw [ha] at h
      cases has : ρ.evalArgs rest with
      | none => rw [has] at h; cases h
      | some vs' => rw [has] at h; cases h; exact congrArg Nat.succ (ih has)

theorem evalArgs_filterByMask {ρ : PValEnv} :
    ∀ {keep : List Bool} {as : List LcArg} {vs : List PVal},
      keep.length = as.length → ρ.evalArgs as = some vs →
      ρ.evalArgs (filterByMask keep as) = some (filterByMask keep vs) := by
  intro keep
  induction keep with
  | nil =>
    intro as vs hlen hev
    cases as with
    | nil => cases hev; rfl
    | cons _ _ => cases hlen
  | cons b bs ih =>
    intro as vs hlen hev
    cases as with
    | nil => cases hlen
    | cons a rest =>
      have hlen' := Nat.succ.inj hlen
      dsimp only [PValEnv.evalArgs] at hev
      cases ha : ρ.evalArg a with
      | none => rw [ha] at hev; cases hev
      | some v =>
        rw [ha] at hev
        cases has : ρ.evalArgs rest with
        | none => rw [has] at hev; cases hev
        | some vs' =>
          rw [has] at hev; cases hev
          cases b with
          | false =>
            dsimp only [filterByMask]
            rw [ite_eq_right (by decide), ite_eq_right (by decide)]
            exact ih hlen' has
          | true =>
            dsimp only [filterByMask]
            rw [ite_eq_left rfl, ite_eq_left rfl]
            dsimp only [PValEnv.evalArgs]; rw [ha, ih hlen' has]

theorem argsUseVar_filterByMask {y : Nat} :
    ∀ {keep : List Bool} {as : List LcArg},
      argsUseVar y (filterByMask keep as) = true → argsUseVar y as = true
  | [], _, h | _ :: _, [], h => nomatch h
  | b :: _, _ :: _, h => by
    dsimp only [filterByMask] at h
    cases b with
    | false => exact or_t_r (argsUseVar_filterByMask h)
    | true =>
      exact (Bool.or_eq_true_iff.mp h).elim or_t_l (fun h' => or_t_r (argsUseVar_filterByMask h'))

theorem bindAll_filterByMask_agree (body : LcCode) :
    ∀ {ps : List LcParam} {as : List PVal} {ρ₁ ρ₂ : PValEnv} {y : Nat},
      as.length = ps.length → codeUsesVar y body = true → ρ₁ y = ρ₂ y →
      ρ₁.bindAll ps as y =
        ρ₂.bindAll (filterByMask (ps.map fun p => codeUsesVar p.id body) ps)
          (filterByMask (ps.map fun p => codeUsesVar p.id body) as) y := by
  intro ps
  induction ps with
  | nil => intro as _ _ _ hlen _ heq; cases as with | nil => exact heq | cons _ _ => cases hlen
  | cons p rest ih =>
    intro as ρ₁ ρ₂ y hlen hy heq
    cases as with
    | nil => cases hlen
    | cons v vs =>
      have hlen' := Nat.succ.inj hlen
      dsimp only [List.map, filterByMask]
      cases hp : codeUsesVar p.id body with
      | true =>
        dsimp only [PValEnv.bindAll]
        refine ih hlen' hy ?_
        by_cases hyx : y = p.id
        · subst hyx; rw [pvalSet_eq, pvalSet_eq]
        · rw [pvalSet_ne hyx, pvalSet_ne hyx, heq]
      | false =>
        dsimp only [PValEnv.bindAll]
        have hne : y ≠ p.id := fun h0 => by rw [h0, hp] at hy; cases hy
        exact ih hlen' hy (by rw [pvalSet_ne hne, heq])

@[expose] def matchJpOpt (j : Nat) (arity? : Option Nat) (j' : Nat) (as : List LcArg) : Bool :=
  j' == j && match arity? with | none => true | some n => as.length == n

def arityMatch (arity? : Option Nat) (len : Nat) : Prop :=
  match arity? with | none => True | some n => len = n

mutual
/-- Replace every non-shadowed `.jmp j as` (matching `arity?`) with `mkTarget as`. -/
@[expose] def replaceJpOpt (j : Nat) (arity? : Option Nat) (mkTarget : List LcArg → LcCode) :
    LcCode → LcCode
  | .let_ x ty v k => .let_ x ty v (replaceJpOpt j arity? mkTarget k)
  | .jp j' ps b k =>
    if j' == j then .jp j' ps b k
    else .jp j' ps (replaceJpOpt j arity? mkTarget b) (replaceJpOpt j arity? mkTarget k)
  | .jmp j' as => if matchJpOpt j arity? j' as then mkTarget as else .jmp j' as
  | .cases x alts => .cases x (replaceJpOptAlts j arity? mkTarget alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (replaceJpOpt j arity? mkTarget k)
  | .uset x i y k => .uset x i y (replaceJpOpt j arity? mkTarget k)
  | .sset x n off y ty k => .sset x n off y ty (replaceJpOpt j arity? mkTarget k)
  | .setTag x cidx k => .setTag x cidx (replaceJpOpt j arity? mkTarget k)
  | .inc x n chk k => .inc x n chk (replaceJpOpt j arity? mkTarget k)
  | .dec x n chk k => .dec x n chk (replaceJpOpt j arity? mkTarget k)
  | .del x k => .del x (replaceJpOpt j arity? mkTarget k)

@[expose] def replaceJpOptAlts (j : Nat) (arity? : Option Nat) (mkTarget : List LcArg → LcCode) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest =>
    (p, replaceJpOpt j arity? mkTarget b) :: replaceJpOptAlts j arity? mkTarget rest
end

mutual
/-- Check that `jmpOk as = true` at every non-shadowed `.jmp j as` in `c`. -/
@[expose] def allJmpsOk (j : Nat) (jmpOk : List LcArg → Bool) : LcCode → Bool
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => allJmpsOk j jmpOk k
  | .jp j' _ b' k' => if j' == j then true else allJmpsOk j jmpOk b' && allJmpsOk j jmpOk k'
  | .jmp j' as => if j' == j then jmpOk as else true
  | .cases _ alts => allJmpsOkAlts j jmpOk alts
  | .ret _ | .unreach => true

@[expose] def allJmpsOkAlts (j : Nat) (jmpOk : List LcArg → Bool) :
    List (LcPat × LcCode) → Bool
  | [] => true
  | (_, arm) :: rest => allJmpsOk j jmpOk arm && allJmpsOkAlts j jmpOk rest
end

mutual
private theorem allJmpsOk_true (j : Nat) :
    ∀ (c : LcCode), allJmpsOk j (fun _ => true) c = true
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => allJmpsOk_true j k
  | .jp j' _ b' k' => by
    dsimp only [allJmpsOk]
    by_cases hjj : (j' == j) = true
    · rw [ite_eq_left hjj]
    · rw [ite_eq_right hjj]; exact and_mk (allJmpsOk_true j b') (allJmpsOk_true j k')
  | .jmp j' _ => by
    dsimp only [allJmpsOk]
    by_cases hjj : (j' == j) = true
    · rw [ite_eq_left hjj]
    · rw [ite_eq_right hjj]
  | .cases _ alts => allJmpsOkAlts_true j alts
  | .ret _ | .unreach => rfl

private theorem allJmpsOkAlts_true (j : Nat) :
    ∀ (alts : List (LcPat × LcCode)), allJmpsOkAlts j (fun _ => true) alts = true
  | [] => rfl
  | (_, arm) :: rest => and_mk (allJmpsOk_true j arm) (allJmpsOkAlts_true j rest)
end

private abbrev RplCtx :=
  Nat × Option Nat × (List LcArg → LcCode) × (List LcArg → Bool) ×
    (Nat → Bool) × (Nat → Bool) × PValEnv × PJEnv

private def RplCode (ctx : RplCtx) (c : LcCode) : Prop :=
  allJmpsOk ctx.1 ctx.2.2.2.1 c = true ∧
  (∀ y, ctx.2.2.2.2.1 y = true → codeBindsOrMutates y c = false) ∧
  (∀ i, ctx.2.2.2.2.2.1 i = true → codeBindsJp i c = false)

private def RplAlts (ctx : RplCtx) (alts : List (LcPat × LcCode)) : Prop :=
  allJmpsOkAlts ctx.1 ctx.2.2.2.1 alts = true ∧
  (∀ y, ctx.2.2.2.2.1 y = true → altsBindOrMutate y alts = false) ∧
  (∀ i, ctx.2.2.2.2.2.1 i = true → altsBindJp i alts = false)

private def RplEnv {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (ctx : RplCtx) (J₁ J₂ : PJEnv) (ρ : PValEnv) : Prop :=
  (∀ y, ctx.2.2.2.2.1 y = true → ctx.2.2.2.2.2.2.1 y = ρ y) ∧
  (∀ i, ctx.2.2.2.2.2.1 i = true → ctx.2.2.2.2.2.2.2 i = J₂ i) ∧
  ctx.2.2.2.2.2.2.2 ctx.1 = J₂ ctx.1 ∧
  (∀ i, i ≠ ctx.1 → J₁ i = J₂ i) ∧
  (∀ as vs (ρ' : PValEnv) (J' : PJEnv),
    ctx.2.2.2.1 as = true →
    (∀ y, ctx.2.2.2.2.1 y = true → ctx.2.2.2.2.2.2.1 y = ρ' y) →
    (∀ i, ctx.2.2.2.2.2.1 i = true → ctx.2.2.2.2.2.2.2 i = J' i) →
    ctx.2.2.2.2.2.2.2 ctx.1 = J' ctx.1 →
    ρ'.evalArgs as = some vs → J₁ ctx.1 vs →
    arityMatch ctx.2.1 vs.length ∧ PWp ar Δ J' ρ' Q X (ctx.2.2.1 as))

private theorem rplEnv_setVar {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {ctx : RplCtx} {J₁ J₂ : PJEnv} {ρ : PValEnv} (x : Nat) (v : PVal)
    (henv : RplEnv (ar := ar) (Δ := Δ) (Q := Q) (X := X) ctx J₁ J₂ ρ)
    (hx : ∀ y, ctx.2.2.2.2.1 y = true → (x == y) = false) :
    RplEnv (ar := ar) (Δ := Δ) (Q := Q) (X := X) ctx J₁ J₂ (ρ.set x v) :=
  ⟨fun y hy => by rw [pvalSet_ne (Ne.symm (beq_eq_false_iff_ne.mp (hx y hy)))]; exact henv.1 y hy,
    henv.2⟩

private theorem rplEnv_setJp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {ctx : RplCtx} {J₁ J₂ : PJEnv} {ρ : PValEnv} {j' : Nat} (Jj : List PVal → Prop)
    (henv : RplEnv (ar := ar) (Δ := Δ) (Q := Q) (X := X) ctx J₁ J₂ ρ)
    (hne' : j' ≠ ctx.1) (hfree : ∀ i, ctx.2.2.2.2.2.1 i = true → (j' == i) = false) :
    RplEnv (ar := ar) (Δ := Δ) (Q := Q) (X := X) ctx (J₁.set j' Jj) (J₂.set j' Jj) ρ :=
  ⟨henv.1,
    fun i hi => by
      rw [pjSet_ne (Ne.symm (beq_eq_false_iff_ne.mp (hfree i hi)))]; exact henv.2.1 i hi,
    by rw [pjSet_ne (Ne.symm hne')]; exact henv.2.2.1,
    fun i hi => by
      by_cases hij : i = j'
      · subst hij; rw [pjSet_eq, pjSet_eq]
      · rw [pjSet_ne hij, pjSet_ne hij]; exact henv.2.2.2.1 i hi,
    fun as vs ρ' J' hok hρ' hJ' hJ'j has hv => by
      rw [pjSet_ne (Ne.symm hne')] at hv
      exact henv.2.2.2.2 as vs ρ' J' hok hρ' hJ' hJ'j has hv⟩

private theorem rplCode_step {ctx : RplCtx} {x : Nat} {c k : LcCode} (hc : RplCode ctx c)
    (hs : allJmpsOk ctx.1 ctx.2.2.2.1 c = allJmpsOk ctx.1 ctx.2.2.2.1 k)
    (hfv : ∀ y, codeBindsOrMutates y c = ((x == y) || codeBindsOrMutates y k))
    (hfj : ∀ i, codeBindsJp i c = codeBindsJp i k) :
    RplCode ctx k ∧ (∀ y, ctx.2.2.2.2.1 y = true → (x == y) = false) :=
  ⟨⟨hs ▸ hc.1, fun y hy => or_f_r (hfv y ▸ hc.2.1 y hy), fun i hi => hfj i ▸ hc.2.2 i hi⟩,
    fun y hy => or_f_l (hfv y ▸ hc.2.1 y hy)⟩

mutual
/-- Unified soundness of `replaceJpOpt` covering arity reduction, unreachable-JP inlining,
trivial-JP forwarding, and single-use non-recursive JP inlining. -/
private theorem replaceJpOpt_sound_go {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (ctx : RplCtx) :
    ∀ (c : LcCode) {J₁ J₂ : PJEnv} {ρ : PValEnv},
      RplCode ctx c → RplEnv (ar := ar) (Δ := Δ) (Q := Q) (X := X) ctx J₁ J₂ ρ →
      PWp ar Δ J₁ ρ Q X c → PWp ar Δ J₂ ρ Q X (replaceJpOpt ctx.1 ctx.2.1 ctx.2.2.1 c)
  | .let_ x _ _ k, _, _, _, hc, henv, hwp => by
    dsimp only [replaceJpOpt, PWp] at hwp ⊢
    obtain ⟨hkc, hneX⟩ := rplCode_step (x := x) (k := k) hc rfl (fun _ => rfl) (fun _ => rfl)
    exact PVal.wp_conseq (PEnv.le_refl Δ)
      (fun r hk => replaceJpOpt_sound_go ctx k hkc (rplEnv_setVar x r henv hneX) hk)
      (fun _ hx => hx) hwp
  | .jp j' ps b k, J₁, J₂, ρ, hc, henv, hwp => by
    dsimp only [replaceJpOpt]
    by_cases hjj : (j' == ctx.1) = true
    · rw [ite_eq_left hjj]
      have heq : j' = ctx.1 := beq_iff_eq.mp hjj
      dsimp only [PWp] at hwp ⊢; intro Jj hcl
      have hsetEq : J₁.set j' Jj = J₂.set j' Jj := by
        funext i
        by_cases hi : i = j'
        · subst hi; rw [pjSet_eq, pjSet_eq]
        · rw [pjSet_ne hi, pjSet_ne hi]; exact henv.2.2.2.1 i (heq ▸ hi)
      rw [← hsetEq]; exact hwp Jj fun as hlen hb => hcl as hlen (hsetEq ▸ hb)
    · rw [ite_eq_right hjj]
      have hs0 := hc.1; dsimp only [allJmpsOk] at hs0; rw [ite_eq_right hjj] at hs0
      have hne' : j' ≠ ctx.1 := fun h0 => hjj (h0 ▸ beq_self_eq_true _)
      dsimp only [PWp] at hwp ⊢; intro Jj hcl
      have henvS := rplEnv_setJp Jj henv hne' (fun i hi => or_f_l (or_f_l (hc.2.2 i hi)))
      refine replaceJpOpt_sound_go ctx k
        ⟨and_t_r hs0, fun y hy => or_f_r (hc.2.1 y hy), fun i hi => or_f_r (hc.2.2 i hi)⟩
        henvS (hwp Jj fun as hlen hb => hcl as hlen (replaceJpOpt_sound_go ctx b
          ⟨and_t_l hs0, fun y hy => or_f_r (or_f_l (hc.2.1 y hy)),
            fun i hi => or_f_r (or_f_l (hc.2.2 i hi))⟩
          ⟨fun y hy => by
              rw [PValEnv.bindAll_of_not_mem (or_f_l (or_f_l (hc.2.1 y hy)))]; exact henv.1 y hy,
            henvS.2⟩ hb))
  | .jmp j' as, _, J₂, ρ, hc, henv, hwp => by
    dsimp only [replaceJpOpt, PWp] at hwp ⊢
    cases has : ρ.evalArgs as with
    | none => rw [has] at hwp; exact False.elim hwp
    | some vs =>
      rw [has] at hwp
      by_cases hjj : j' = ctx.1
      · have hs0 := hc.1; dsimp only [allJmpsOk] at hs0
        rw [ite_eq_left (hjj ▸ beq_self_eq_true _)] at hs0
        obtain ⟨har, hmt⟩ := henv.2.2.2.2 as vs ρ J₂ hs0 henv.1 henv.2.1 henv.2.2.1 has (hjj ▸ hwp)
        have hm : matchJpOpt ctx.1 ctx.2.1 j' as = true := by
          dsimp only [matchJpOpt]; rw [hjj, beq_self_eq_true, Bool.true_and]
          cases ha' : ctx.2.1 with
          | none => rfl
          | some _ =>
            rw [ha'] at har; exact beq_iff_eq.mpr ((evalArgs_length_eq has).symm.trans har)
        rw [ite_eq_left hm]; exact hmt
      · have hm : matchJpOpt ctx.1 ctx.2.1 j' as = false := by
          dsimp only [matchJpOpt]; rw [beq_false_of_ne hjj]; rfl
        rw [ite_eq_right (by rw [hm]; decide)]
        dsimp only [PWp]; rw [has, ← henv.2.2.2.1 j' hjj]; exact hwp
  | .cases x alts, _, _, ρ, hc, henv, hwp => by
    dsimp only [replaceJpOpt, PWp] at hwp ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => rw [ht] at hwp; exact hwp
    | some _ =>
      rw [ht] at hwp
      exact replaceJpOptAlts_ctor_sound ctx alts hc henv
        (replaceJpOptAlts_dflt_sound ctx alts hc henv) hwp
  | .ret _, _, _, _, _, _, hwp | .unreach, _, _, _, _, _, hwp => hwp
  | .oset x _ _ k, _, _, _, hc, henv, hwp =>
    let ⟨hkc, hneX⟩ := rplCode_step (x := x) (k := k) hc rfl (fun _ => rfl) (fun _ => rfl)
    oset_step (fun xv' hk => replaceJpOpt_sound_go ctx k hkc (rplEnv_setVar x xv' henv hneX) hk) hwp
  | .uset x _ _ k, _, _, _, hc, henv, hwp =>
    let ⟨hkc, hneX⟩ := rplCode_step (x := x) (k := k) hc rfl (fun _ => rfl) (fun _ => rfl)
    uset_step (fun xv' hk => replaceJpOpt_sound_go ctx k hkc (rplEnv_setVar x xv' henv hneX) hk) hwp
  | .sset x _ _ _ _ k, _, _, _, hc, henv, hwp =>
    let ⟨hkc, hneX⟩ := rplCode_step (x := x) (k := k) hc rfl (fun _ => rfl) (fun _ => rfl)
    sset_step (fun xv' hk => replaceJpOpt_sound_go ctx k hkc (rplEnv_setVar x xv' henv hneX) hk) hwp
  | .setTag x cidx k, _, _, ρ, hc, henv, hwp => by
    dsimp only [replaceJpOpt, PWp] at hwp ⊢
    obtain ⟨hkc, hneX⟩ := rplCode_step (x := x) (k := k) hc rfl (fun _ => rfl) (fun _ => rfl)
    cases hst : (ρ x).bind (·.setTag cidx) with
    | none => rw [hst] at hwp; exact hwp
    | some xv' =>
      rw [hst] at hwp
      exact replaceJpOpt_sound_go ctx k hkc (rplEnv_setVar x xv' henv hneX) hwp
  | .inc _ _ _ k, _, _, _, hc, henv, hwp
  | .dec _ _ _ k, _, _, _, hc, henv, hwp
  | .del _ k, _, _, _, hc, henv, hwp => replaceJpOpt_sound_go ctx k hc henv hwp

private theorem replaceJpOptAlts_ctor_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (ctx : RplCtx) {J₁ J₂ : PJEnv} {ρ : PValEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop},
      RplAlts ctx alts → RplEnv (ar := ar) (Δ := Δ) (Q := Q) (X := X) ctx J₁ J₂ ρ →
      (kD₁ → kD₂) → PWpCtorAlts ar Δ J₁ ρ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J₂ ρ Q X tag (replaceJpOptAlts ctx.1 ctx.2.1 ctx.2.2.1 alts) kD₂
  | [], _, _, _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, ha, henv, hkD, hwp => by
    dsimp only [replaceJpOptAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      exact replaceJpOpt_sound_go ctx b
        ⟨and_t_l ha.1, fun y hy => or_f_l (ha.2.1 y hy), fun i hi => or_f_l (ha.2.2 i hi)⟩
        henv hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact replaceJpOptAlts_ctor_sound ctx rest
        ⟨and_t_r ha.1, fun y hy => or_f_r (ha.2.1 y hy), fun i hi => or_f_r (ha.2.2 i hi)⟩
        henv hkD hwp
  | (.dflt, _) :: rest, _, _, ha, henv, hkD, hwp =>
    replaceJpOptAlts_ctor_sound ctx rest
      ⟨and_t_r ha.1, fun y hy => or_f_r (ha.2.1 y hy), fun i hi => or_f_r (ha.2.2 i hi)⟩
      henv hkD hwp

private theorem replaceJpOptAlts_dflt_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (ctx : RplCtx) {J₁ J₂ : PJEnv} {ρ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)),
      RplAlts ctx alts → RplEnv (ar := ar) (Δ := Δ) (Q := Q) (X := X) ctx J₁ J₂ ρ →
      PWpDfltAlts ar Δ J₁ ρ Q X alts →
      PWpDfltAlts ar Δ J₂ ρ Q X (replaceJpOptAlts ctx.1 ctx.2.1 ctx.2.2.1 alts)
  | [], _, _, h => False.elim h
  | (.dflt, b) :: _, ha, henv, hwp =>
    replaceJpOpt_sound_go ctx b
      ⟨and_t_l ha.1, fun y hy => or_f_l (ha.2.1 y hy), fun i hi => or_f_l (ha.2.2 i hi)⟩ henv hwp
  | (.ctor _ _, _) :: rest, ha, henv, hwp =>
    replaceJpOptAlts_dflt_sound ctx rest
      ⟨and_t_r ha.1, fun y hy => or_f_r (ha.2.1 y hy), fun i hi => or_f_r (ha.2.2 i hi)⟩ henv hwp
end

/-- Rewrite every non-shadowed `.jmp j as` (of arity `keep.length`) to filter `as` by `keep`. -/
abbrev rewriteJmpArgs (j : Nat) (keep : List Bool) : LcCode → LcCode :=
  replaceJpOpt j (some keep.length) (fun as => .jmp j (filterByMask keep as))

abbrev rewriteJmpArgsAlts (j : Nat) (keep : List Bool) :
    List (LcPat × LcCode) → List (LcPat × LcCode) :=
  replaceJpOptAlts j (some keep.length) (fun as => .jmp j (filterByMask keep as))

mutual
private theorem codeUsesVar_rewriteJmpArgs (j : Nat) (keep : List Bool) (y : Nat) :
    ∀ (c : LcCode), codeUsesVar y (rewriteJmpArgs j keep c) = true → codeUsesVar y c = true
  | .let_ _ _ _ k, h =>
    (Bool.or_eq_true_iff.mp h).elim or_t_l fun hr =>
      or_t_r (and_mk (and_t_l hr) (codeUsesVar_rewriteJmpArgs j keep y k (and_t_r hr)))
  | .jp j' _ b k, h => by
    dsimp only [rewriteJmpArgs, replaceJpOpt] at h
    by_cases hjj : (j' == j) = true
    · rw [ite_eq_left hjj] at h; exact h
    · rw [ite_eq_right hjj] at h
      exact (Bool.or_eq_true_iff.mp h).elim
        (fun hl =>
          or_t_l (and_mk (and_t_l hl) (codeUsesVar_rewriteJmpArgs j keep y b (and_t_r hl))))
        (fun hr => or_t_r (codeUsesVar_rewriteJmpArgs j keep y k hr))
  | .jmp j' as, h => by
    dsimp only [rewriteJmpArgs, replaceJpOpt] at h
    by_cases hc : matchJpOpt j (some keep.length) j' as = true
    · rw [ite_eq_left hc] at h; exact argsUseVar_filterByMask h
    · rw [ite_eq_right hc] at h; exact h
  | .cases _ alts, h =>
    (Bool.or_eq_true_iff.mp h).elim or_t_l
      (fun hr => or_t_r (altsUseVar_rewriteJmpArgs j keep y alts hr))
  | .ret _, h | .unreach, h => h
  | .oset _ _ _ k, h | .uset _ _ _ k, h | .sset _ _ _ _ _ k, h
  | .setTag _ _ k, h | .inc _ _ _ k, h | .dec _ _ _ k, h | .del _ k, h =>
    (Bool.or_eq_true_iff.mp h).elim or_t_l
      (fun hr => or_t_r (codeUsesVar_rewriteJmpArgs j keep y k hr))

private theorem altsUseVar_rewriteJmpArgs (j : Nat) (keep : List Bool) (y : Nat) :
    ∀ (alts : List (LcPat × LcCode)),
      altsUseVar y (rewriteJmpArgsAlts j keep alts) = true → altsUseVar y alts = true
  | [], h => h
  | (_, b) :: rest, h =>
    (Bool.or_eq_true_iff.mp h).elim
      (fun hl => or_t_l (codeUsesVar_rewriteJmpArgs j keep y b hl))
      (fun hr => or_t_r (altsUseVar_rewriteJmpArgs j keep y rest hr))
end

private theorem rewriteJmpArgs_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) (keep : List Bool) (c : LcCode) {J₁ J₂ : PJEnv}
    (hne : ∀ j', j' ≠ j → J₁ j' = J₂ j')
    (hj : ∀ vs, J₁ j vs → vs.length = keep.length ∧ J₂ j (filterByMask keep vs))
    (ρ : PValEnv) (hwp : PWp ar Δ J₁ ρ Q X c) :
    PWp ar Δ J₂ ρ Q X (rewriteJmpArgs j keep c) :=
  replaceJpOpt_sound_go
    (j, some keep.length, (fun as => .jmp j (filterByMask keep as)),
      (fun _ => true), (fun _ => false), (fun _ => false), ρ, J₂)
    c ⟨allJmpsOk_true j c, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl, hne,
      fun as vs ρ' J' _ _ _ hJ'j has hv => by
        obtain ⟨hvlen, hJ2⟩ := hj vs hv
        have halen : keep.length = as.length := hvlen.symm.trans (evalArgs_length_eq has)
        exact ⟨hvlen, by dsimp only [PWp]; rw [evalArgs_filterByMask halen has, ← hJ'j]; exact hJ2⟩⟩
    hwp

theorem elimDeadJpParams_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (b k : LcCode)
    (h : PWp ar Δ J ρ Q X (.jp j ps b k)) :
    let keep := ps.map fun p => codeUsesVar p.id b
    PWp ar Δ J ρ Q X (.jp j (filterByMask keep ps)
      (rewriteJmpArgs j keep b) (rewriteJmpArgs j keep k)) := by
  intro keep; dsimp only [PWp] at h ⊢; intro Jj' hcl'
  let Jj : List PVal → Prop := fun as => as.length = ps.length ∧ Jj' (filterByMask keep as)
  have hne : ∀ j', j' ≠ j → (J.set j Jj) j' = (J.set j Jj') j' :=
    fun j' hne' => by rw [pjSet_ne hne', pjSet_ne hne']
  have hj : ∀ vs, (J.set j Jj) j vs →
      vs.length = keep.length ∧ (J.set j Jj') j (filterByMask keep vs) := by
    intro vs hv; rw [pjSet_eq] at hv ⊢; exact ⟨hv.1.trans (List.length_map _).symm, hv.2⟩
  refine rewriteJmpArgs_sound j keep k hne hj ρ (h Jj fun as hlen hb => ?_)
  refine ⟨hlen, hcl' (filterByMask keep as)
    (filterByMask_length_eq ((List.length_map _).trans hlen.symm) (List.length_map _)) ?_⟩
  exact PWp_agree_var (rewriteJmpArgs j keep b)
    (fun y hy => bindAll_filterByMask_agree b hlen (codeUsesVar_rewriteJmpArgs j keep y b hy) rfl)
    (rewriteJmpArgs_sound j keep b hne hj (ρ.bindAll ps as) hb)

/-! ## 2. Trivial Join-Point Simplification (`.unreach`, `.ret`, `.jmp`) -/

/-- Substitute parameter list `ps` with arguments `as` (last matching param wins, matching
`PValEnv.bindAll`). -/
@[expose] def substParamVar (ps : List LcParam) (as : List LcArg) (x : Nat) : LcArg :=
  match ps, as with
  | p :: ps', a :: as' =>
    if paramsHasId x ps' then substParamVar ps' as' x
    else if p.id == x then a
    else substParamVar ps' as' x
  | _, _ => .var x

/-- Apply `substParamVar` to an `LcArg`. -/
@[expose] def substParamArg (ps : List LcParam) (as : List LcArg) : LcArg → LcArg
  | .erased => .erased
  | .var x => substParamVar ps as x

theorem evalArg_substParamVar {ρ ρk : PValEnv} :
    ∀ {ps : List LcParam} {as : List LcArg} {vs : List PVal} {x : Nat},
      as.length = ps.length → ρk.evalArgs as = some vs →
      (paramsHasId x ps = false → ρ x = ρk x) →
      ρ.bindAll ps vs x = ρk.evalArg (substParamVar ps as x) := by
  intro ps
  induction ps generalizing ρ with
  | nil =>
    intro as vs x hlen hev hfree
    cases as with | nil => cases hev; exact hfree rfl | cons _ _ => cases hlen
  | cons p ps' ih =>
    intro as vs x hlen hev hfree
    cases as with
    | nil => cases hlen
    | cons a0 as' =>
      have hlen' := Nat.succ.inj hlen; dsimp only [PValEnv.evalArgs] at hev
      cases ha0 : ρk.evalArg a0 with
      | none => rw [ha0] at hev; cases hev
      | some v0 =>
        rw [ha0] at hev
        cases has' : ρk.evalArgs as' with
        | none => rw [has'] at hev; cases hev
        | some vs' =>
          rw [has'] at hev; cases hev
          dsimp only [PValEnv.bindAll, substParamVar]
          cases htail : paramsHasId x ps' with
          | true => exact ih hlen' has' (fun h0 => by rw [htail] at h0; cases h0)
          | false =>
            rw [ite_eq_right (by decide), PValEnv.bindAll_of_not_mem htail]
            by_cases hpx : p.id = x
            · subst hpx; rw [ite_eq_left (beq_self_eq_true _), pvalSet_eq, ha0]
            · rw [ite_eq_right (by rw [beq_false_of_ne hpx]; decide), pvalSet_ne (Ne.symm hpx)]
              have hfree' : ρ x = ρk x := hfree (or_f_mk (beq_false_of_ne hpx) htail)
              have h1 := ih (ρ := ρ) hlen' has' (fun _ => hfree')
              rwa [PValEnv.bindAll_of_not_mem htail] at h1

theorem evalArg_substParamArg {ρ ρk : PValEnv} {ps : List LcParam} {as : List LcArg}
    {vs : List PVal} {a : LcArg}
    (hlen : as.length = ps.length) (hev : ρk.evalArgs as = some vs)
    (hfree : ∀ y, argUsesVar y a = true → paramsHasId y ps = false → ρ y = ρk y) :
    (ρ.bindAll ps vs).evalArg a = ρk.evalArg (substParamArg ps as a) := by
  cases a with
  | erased => rfl
  | var x => exact evalArg_substParamVar hlen hev (hfree x (beq_self_eq_true x))

theorem evalArgs_substParamArg {ρ ρk : PValEnv} {ps : List LcParam} {as : List LcArg}
    {vs : List PVal} (hlen : as.length = ps.length) (hev : ρk.evalArgs as = some vs) :
    ∀ {targets : List LcArg},
      (∀ y, argsUseVar y targets = true → paramsHasId y ps = false → ρ y = ρk y) →
      (ρ.bindAll ps vs).evalArgs targets = ρk.evalArgs (targets.map (substParamArg ps as))
  | [], _ => rfl
  | _ :: _, hfree => by
    dsimp only [List.map, PValEnv.evalArgs]
    rw [evalArg_substParamArg hlen hev (fun y hy => hfree y (or_t_l hy)),
      evalArgs_substParamArg hlen hev (fun y hy => hfree y (or_t_r hy))]

/-- Replace every non-shadowed `.jmp j as` with `.unreach`. -/
abbrev inlineUnreachJp (j : Nat) : LcCode → LcCode :=
  replaceJpOpt j none (fun _ => .unreach)

abbrev inlineUnreachJpAlts (j : Nat) : List (LcPat × LcCode) → List (LcPat × LcCode) :=
  replaceJpOptAlts j none (fun _ => .unreach)

private theorem inlineUnreachJp_sound_go {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (j : Nat) (c : LcCode) {J₁ J₂ : PJEnv}
    (hne : ∀ j', j' ≠ j → J₁ j' = J₂ j') (hj : ∀ vs, J₁ j vs → X panicUnreachable)
    (ρ : PValEnv) (hwp : PWp ar Δ J₁ ρ Q X c) :
    PWp ar Δ J₂ ρ Q X (inlineUnreachJp j c) :=
  replaceJpOpt_sound_go
    (j, none, (fun _ => .unreach), (fun _ => true), (fun _ => false), (fun _ => false), ρ, J₂)
    c ⟨allJmpsOk_true j c, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl, hne,
      fun _ vs _ _ _ _ _ _ _ hv => ⟨trivial, hj vs hv⟩⟩ hwp

/-- Replace every non-shadowed `.jmp j as` (with `as.length == arity`) with `mkTarget as`. -/
abbrev replaceJp (j : Nat) (arity : Nat) (mkTarget : List LcArg → LcCode) : LcCode → LcCode :=
  replaceJpOpt j (some arity) mkTarget

abbrev replaceJpAlts (j : Nat) (arity : Nat) (mkTarget : List LcArg → LcCode) :
    List (LcPat × LcCode) → List (LcPat × LcCode) :=
  replaceJpOptAlts j (some arity) mkTarget

/-- Safety check for inlining `.jp j ps (.ret a) k`. -/
@[expose] def canInlineRetJp (ps : List LcParam) (a : LcArg) (k : LcCode) : Bool :=
  match a with
  | .erased => true
  | .var y => paramsHasId y ps || !codeBindsOrMutates y k

/-- Safety check for forwarding `.jp j ps (.jmp j' targetArgs) k`. -/
@[expose] def canInlineFwdJp (j : Nat) (ps : List LcParam) (j' : Nat)
    (targetArgs : List LcArg) (k : LcCode) : Bool :=
  j' != j && !codeBindsJp j' k &&
  targetArgs.all fun a =>
    match a with | .erased => true | .var y => paramsHasId y ps || !codeBindsOrMutates y k

private theorem mem_of_argsUseVar {y : Nat} :
    ∀ {ts : List LcArg}, argsUseVar y ts = true → LcArg.var y ∈ ts
  | [], h => nomatch h
  | a :: _, h =>
    (Bool.or_eq_true_iff.mp h).elim
      (fun ha =>
        match a with | .erased => nomatch ha | .var _ => beq_iff_eq.mp ha ▸ List.mem_cons_self)
      (fun hr => List.mem_cons_of_mem _ (mem_of_argsUseVar hr))

theorem inlineRetJp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (a : LcArg) (k : LcCode)
    (hsafe : canInlineRetJp ps a k = true) (h : PWp ar Δ J ρ Q X (.jp j ps (.ret a) k)) :
    PWp ar Δ J ρ Q X (replaceJp j ps.length (fun as => .ret (substParamArg ps as a)) k) := by
  let Jj : List PVal → Prop := fun vs =>
    vs.length = ps.length ∧ PWp ar Δ J (ρ.bindAll ps vs) Q X (.ret a)
  refine replaceJpOpt_sound_go
    (j, some ps.length, (fun as => .ret (substParamArg ps as a)), (fun _ => true),
      (fun y => argUsesVar y a && !paramsHasId y ps), (fun _ => false), ρ, J)
    k ⟨allJmpsOk_true j k, fun y hy => ?_, (fun _ h0 => nomatch h0)⟩
    ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun i hi => pjSet_ne hi,
      fun as vs ρ' _ _ hρ' _ _ has hv => ?_⟩ (h Jj fun _ hlen hb => ⟨hlen, hb⟩)
  · dsimp only at hy
    cases a with
    | erased => cases and_t_l hy
    | var z =>
      have hz := beq_iff_eq.mp (and_t_l hy); have hnp := not_eq_t (and_t_r hy)
      dsimp only [canInlineRetJp] at hsafe; rw [hz, hnp, Bool.false_or] at hsafe
      exact not_eq_t hsafe
  · rw [pjSet_eq] at hv; refine ⟨hv.1, ?_⟩
    have hret := hv.2; dsimp only [PWp] at hret ⊢
    rwa [← evalArg_substParamArg ((evalArgs_length_eq has).symm.trans hv.1) has
      fun y hy hnp => hρ' y (and_mk hy (by rw [hnp]; rfl))]

theorem inlineFwdJp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (j' : Nat)
    (targetArgs : List LcArg) (k : LcCode)
    (hsafe : canInlineFwdJp j ps j' targetArgs k = true)
    (h : PWp ar Δ J ρ Q X (.jp j ps (.jmp j' targetArgs) k)) :
    PWp ar Δ J ρ Q X
      (replaceJp j ps.length (fun as => .jmp j' (targetArgs.map (substParamArg ps as))) k) := by
  have h12 := and_t_l hsafe; have hneJ := bne_iff_ne.mp (and_t_l h12)
  have hnbJ := not_eq_t (and_t_r h12); have hall := List.all_eq_true.mp (and_t_r hsafe)
  let Jj : List PVal → Prop := fun vs =>
    vs.length = ps.length ∧ PWp ar Δ J (ρ.bindAll ps vs) Q X (.jmp j' targetArgs)
  have hk : PWp ar Δ (J.set j Jj) ρ Q X k := h Jj fun as hlen hb => by
    refine ⟨hlen, ?_⟩; dsimp only [PWp] at hb ⊢
    cases has : (ρ.bindAll ps as).evalArgs targetArgs with
    | none => rw [has] at hb; exact hb
    | some _ => rw [has] at hb; dsimp only at hb ⊢; rw [pjSet_ne hneJ] at hb; exact hb
  refine replaceJpOpt_sound_go
    (j, some ps.length, (fun as => .jmp j' (targetArgs.map (substParamArg ps as))),
      (fun _ => true), (fun y => argsUseVar y targetArgs && !paramsHasId y ps),
      (fun i => i == j'), ρ, J)
    k ⟨allJmpsOk_true j k, fun y hy => ?_, fun i hi => beq_iff_eq.mp hi ▸ hnbJ⟩
    ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun i hi => pjSet_ne hi,
      fun as vs ρ' J' _ hρ' hJ' _ has hv => ?_⟩ hk
  · dsimp only at hy
    have hnp := not_eq_t (and_t_r hy)
    have h0 := hall (.var y) (mem_of_argsUseVar (and_t_l hy))
    dsimp only at h0; rw [hnp, Bool.false_or] at h0; exact not_eq_t h0
  · rw [pjSet_eq] at hv; refine ⟨hv.1, ?_⟩
    have hjp := hv.2; dsimp only [PWp] at hjp ⊢
    rw [← evalArgs_substParamArg ((evalArgs_length_eq has).symm.trans hv.1) has
        fun y hy hnp => hρ' y (and_mk hy (by rw [hnp]; rfl)),
      ← hJ' j' (beq_self_eq_true j')]
    exact hjp

/-! ## 3. Single-Use Non-Recursive Join-Point Inlining -/

mutual
/-- Count non-shadowed jumps to `j` in `c`. -/
@[expose] def countJpUses (j : Nat) : LcCode → Nat
  | .let_ _ _ _ k => countJpUses j k
  | .jp j' _ b k => if j' == j then 0 else countJpUses j b + countJpUses j k
  | .jmp j' _ => if j' == j then 1 else 0
  | .cases _ alts => countJpUsesAlts j alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => countJpUses j k
  | .ret _ | .unreach => 0

@[expose] def countJpUsesAlts (j : Nat) : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => countJpUses j b + countJpUsesAlts j rest
end

/-- Whether all parameter ids in `ps` are pairwise distinct. -/
@[expose] def paramsNodup : List LcParam → Bool
  | [] => true
  | p :: ps => !paramsHasId p.id ps && paramsNodup ps

/-- Extract variable ids from an argument list when every argument is `.var y`. -/
@[expose] def extractVarArgs? : List LcArg → Option (List Nat)
  | [] => some []
  | .var y :: rest => (extractVarArgs? rest).map (y :: ·)
  | .erased :: _ => none

mutual
/-- Check that no variable bound or mutated in `k` is a free variable of `b` outside `ps`. -/
@[expose] def codeNoFreeVarCapture (ps : List LcParam) (b : LcCode) : LcCode → Bool
  | .let_ x _ _ k => (paramsHasId x ps || !codeUsesVar x b) && codeNoFreeVarCapture ps b k
  | .jp _ ps' b' k' =>
    ps'.all (fun p => paramsHasId p.id ps || !codeUsesVar p.id b) &&
    codeNoFreeVarCapture ps b b' && codeNoFreeVarCapture ps b k'
  | .cases _ alts => altsNoFreeVarCapture ps b alts
  | .oset x _ _ k | .uset x _ _ k | .sset x _ _ _ _ k | .setTag x _ k =>
    (paramsHasId x ps || !codeUsesVar x b) && codeNoFreeVarCapture ps b k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeNoFreeVarCapture ps b k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsNoFreeVarCapture (ps : List LcParam) (b : LcCode) :
    List (LcPat × LcCode) → Bool
  | [] => true
  | (_, arm) :: rest => codeNoFreeVarCapture ps b arm && altsNoFreeVarCapture ps b rest
end

mutual
/-- Check that no join point bound in `k` is jumped to free in `b`. -/
@[expose] def codeNoFreeJpCapture (b : LcCode) : LcCode → Bool
  | .let_ _ _ _ k => codeNoFreeJpCapture b k
  | .jp j' _ b' k' => !codeUsesJp j' b && codeNoFreeJpCapture b b' && codeNoFreeJpCapture b k'
  | .cases _ alts => altsNoFreeJpCapture b alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeNoFreeJpCapture b k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsNoFreeJpCapture (b : LcCode) : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, arm) :: rest => codeNoFreeJpCapture b arm && altsNoFreeJpCapture b rest
end

@[expose] def singleJmpOk (ps : List LcParam) (b : LcCode) (as : List LcArg) : Bool :=
  match extractVarArgs? as with
  | some ys => as.length == ps.length && ys.all (fun y => !codeBindsOrMutates y b)
  | none => false

/-- Check that every non-shadowed `.jmp j as` in `k` passes variable arguments safe to substitute
into `b` (no shadowing of `ys` in `b`). -/
abbrev jmpsSafeToInline (j : Nat) (ps : List LcParam) (b : LcCode) : LcCode → Bool :=
  allJmpsOk j (singleJmpOk ps b)

abbrev altsJmpsSafeToInline (j : Nat) (ps : List LcParam) (b : LcCode) :
    List (LcPat × LcCode) → Bool :=
  allJmpsOkAlts j (singleJmpOk ps b)

/-- Full decidable safety & profitability check for single-use non-recursive JP inlining. -/
@[expose] def canInlineSingleJp (j : Nat) (ps : List LcParam) (b k : LcCode) : Bool :=
  !codeUsesJp j b && countJpUses j k == 1 && paramsNodup ps &&
  ps.all (fun p => !codeMutatesVar p.id b) &&
  codeNoFreeVarCapture ps b k && codeNoFreeJpCapture b k && jmpsSafeToInline j ps b k

/-- Inline `b` at a `.jmp j as` site by substituting `ps ↦ ys`. -/
@[expose] def mkInlineBody (ps : List LcParam) (b : LcCode) (as : List LcArg) : LcCode :=
  match extractVarArgs? as with
  | some ys => substCode ((ps.map (·.id)).zip ys) b
  | none => .unreach

private theorem bindAll_zip_substVar {ρ ρk : PValEnv} :
    ∀ {ps : List LcParam} {as : List LcArg} {ys : List Nat} {vs : List PVal} {z : Nat},
      paramsNodup ps = true → as.length = ps.length →
      extractVarArgs? as = some ys → ρk.evalArgs as = some vs →
      (paramsHasId z ps = false → ρ z = ρk z) →
      ρ.bindAll ps vs z = ρk (substVar ((ps.map (·.id)).zip ys) z) := by
  intro ps
  induction ps generalizing ρ with
  | nil =>
    intro as ys vs z _ hlen hex hev hfree
    cases as with | nil => cases hex; cases hev; exact hfree rfl | cons _ _ => cases hlen
  | cons p ps' ih =>
    intro as ys vs z hnd hlen hex hev hfree
    cases as with
    | nil => cases hlen
    | cons a as' =>
      cases a with
      | erased => cases hex
      | var y =>
        have hnd1 := not_eq_t (and_t_l hnd); have hnd2 := and_t_r hnd
        have hlen' := Nat.succ.inj hlen; dsimp only [extractVarArgs?] at hex
        cases hys' : extractVarArgs? as' with
        | none => rw [hys'] at hex; cases hex
        | some ys' =>
          rw [hys'] at hex; cases hex; dsimp only [PValEnv.evalArgs, PValEnv.evalArg] at hev
          cases hy : ρk y with
          | none => rw [hy] at hev; cases hev
          | some v =>
            rw [hy] at hev
            cases hvs' : ρk.evalArgs as' with
            | none => rw [hvs'] at hev; cases hev
            | some vs' =>
              rw [hvs'] at hev; cases hev
              dsimp only [PValEnv.bindAll, List.map, List.zip, List.zipWith]
              by_cases hzp : z = p.id
              · subst hzp; rw [substVar_cons_eq, PValEnv.bindAll_of_not_mem hnd1, pvalSet_eq, hy]
              · rw [substVar_cons_ne _ hzp]
                refine ih hnd2 hlen' hys' hvs' fun hnm => ?_
                rw [pvalSet_ne hzp]; exact hfree (or_f_mk (beq_false_of_ne (Ne.symm hzp)) hnm)

private theorem mem_zip_snd {α β : Type} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.2 ∈ ys
  | [], _, _, h | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, _, h =>
    (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self)
      (fun htl => List.mem_cons_of_mem _ (mem_zip_snd htl))

private theorem mem_zip_fst {α β : Type} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.1 ∈ xs
  | [], _, _, h | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, _, h =>
    (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self)
      (fun htl => List.mem_cons_of_mem _ (mem_zip_fst htl))

private theorem beq_false_of_cap {ps : List LcParam} {b : LcCode} {x y : Nat}
    (h : (paramsHasId x ps || !codeUsesVar x b) = true)
    (hy : codeUsesVar y b = true) (hnp : paramsHasId y ps = false) : (x == y) = false :=
  beq_false_of_ne fun heq => by
    subst heq
    rcases Bool.or_eq_true_iff.mp h with hp | hu
    · rw [hnp] at hp; cases hp
    · rw [hy] at hu; cases hu

private theorem paramsHasId_false_of_cap {ps : List LcParam} {b : LcCode} {y : Nat}
    (hy : codeUsesVar y b = true) (hnp : paramsHasId y ps = false) :
    ∀ {ps' : List LcParam},
      ps'.all (fun p => paramsHasId p.id ps || !codeUsesVar p.id b) = true →
      paramsHasId y ps' = false
  | [], _ => rfl
  | _ :: _, h =>
    or_f_mk (beq_false_of_cap (and_t_l h) hy hnp) (paramsHasId_false_of_cap hy hnp (and_t_r h))

mutual
private theorem noFreeVarCapture_implies {ps : List LcParam} {b : LcCode} :
    ∀ (k : LcCode), codeNoFreeVarCapture ps b k = true →
      ∀ y, codeUsesVar y b = true → paramsHasId y ps = false → codeBindsOrMutates y k = false
  | .let_ _ _ _ k, h, y, hy, hnp
  | .oset _ _ _ k, h, y, hy, hnp | .uset _ _ _ k, h, y, hy, hnp
  | .sset _ _ _ _ _ k, h, y, hy, hnp | .setTag _ _ k, h, y, hy, hnp =>
    or_f_mk (beq_false_of_cap (and_t_l h) hy hnp) (noFreeVarCapture_implies k (and_t_r h) y hy hnp)
  | .jp _ _ b' k', h, y, hy, hnp =>
    or_f_mk
      (or_f_mk (paramsHasId_false_of_cap hy hnp (and_t_l (and_t_l h)))
        (noFreeVarCapture_implies b' (and_t_r (and_t_l h)) y hy hnp))
      (noFreeVarCapture_implies k' (and_t_r h) y hy hnp)
  | .cases _ alts, h, y, hy, hnp => altsNoFreeVarCapture_implies alts h y hy hnp
  | .inc _ _ _ k, h, y, hy, hnp | .dec _ _ _ k, h, y, hy, hnp | .del _ k, h, y, hy, hnp =>
    noFreeVarCapture_implies k h y hy hnp
  | .jmp _ _, _, _, _, _ | .ret _, _, _, _, _ | .unreach, _, _, _, _ => rfl

private theorem altsNoFreeVarCapture_implies {ps : List LcParam} {b : LcCode} :
    ∀ (alts : List (LcPat × LcCode)), altsNoFreeVarCapture ps b alts = true →
      ∀ y, codeUsesVar y b = true → paramsHasId y ps = false → altsBindOrMutate y alts = false
  | [], _, _, _, _ => rfl
  | (_, c) :: rest, h, y, hy, hnp =>
    or_f_mk (noFreeVarCapture_implies c (and_t_l h) y hy hnp)
      (altsNoFreeVarCapture_implies rest (and_t_r h) y hy hnp)
end

mutual
private theorem noFreeJpCapture_implies {b : LcCode} :
    ∀ (k : LcCode), codeNoFreeJpCapture b k = true →
      ∀ i, codeUsesJp i b = true → codeBindsJp i k = false
  | .let_ _ _ _ k, h, i, hi
  | .oset _ _ _ k, h, i, hi | .uset _ _ _ k, h, i, hi | .sset _ _ _ _ _ k, h, i, hi
  | .setTag _ _ k, h, i, hi | .inc _ _ _ k, h, i, hi | .dec _ _ _ k, h, i, hi
  | .del _ k, h, i, hi => noFreeJpCapture_implies k h i hi
  | .jp j' _ b' k', h, i, hi => by
    have h1 := and_t_l h
    have hne : j' ≠ i := fun heq => by rw [heq, hi] at h1; cases and_t_l h1
    exact or_f_mk (or_f_mk (beq_false_of_ne hne) (noFreeJpCapture_implies b' (and_t_r h1) i hi))
      (noFreeJpCapture_implies k' (and_t_r h) i hi)
  | .cases _ alts, h, i, hi => altsNoFreeJpCapture_implies alts h i hi
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreach, _, _, _ => rfl

private theorem altsNoFreeJpCapture_implies {b : LcCode} :
    ∀ (alts : List (LcPat × LcCode)), altsNoFreeJpCapture b alts = true →
      ∀ i, codeUsesJp i b = true → altsBindJp i alts = false
  | [], _, _, _ => rfl
  | (_, c) :: rest, h, i, hi =>
    or_f_mk (noFreeJpCapture_implies c (and_t_l h) i hi)
      (altsNoFreeJpCapture_implies rest (and_t_r h) i hi)
end

theorem inlineSingleJp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (b k : LcCode)
    (hsafe : canInlineSingleJp j ps b k = true) (h : PWp ar Δ J ρ Q X (.jp j ps b k)) :
    PWp ar Δ J ρ Q X (replaceJp j ps.length (mkInlineBody ps b) k) := by
  have hjsafe := and_t_r hsafe; have h5 := and_t_l hsafe
  have hfjCap := and_t_r h5; have h4 := and_t_l h5
  have hfvCap := and_t_r h4; have h3 := and_t_l h4
  have hpmut := List.all_eq_true.mp (and_t_r h3); have h2 := and_t_l h3
  have hnd := and_t_r h2; have hnrec := not_eq_t (and_t_l (and_t_l h2))
  let Jj : List PVal → Prop := fun vs => vs.length = ps.length ∧ PWp ar Δ J (ρ.bindAll ps vs) Q X b
  have hk : PWp ar Δ (J.set j Jj) ρ Q X k := h Jj fun as hlen hb =>
    ⟨hlen, PWp_agree_jp b (fun i hi => pjSet_ne fun heq => by rw [heq, hnrec] at hi; cases hi)
      (ρ.bindAll ps as) hb⟩
  refine replaceJpOpt_sound_go
    (j, some ps.length, mkInlineBody ps b, singleJmpOk ps b,
      (fun y => codeUsesVar y b && !paramsHasId y ps), (fun i => codeUsesJp i b), ρ, J)
    k ⟨hjsafe,
      fun y hy => noFreeVarCapture_implies k hfvCap y (and_t_l hy) (not_eq_t (and_t_r hy)),
      noFreeJpCapture_implies k hfjCap⟩
    ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun i hi => pjSet_ne hi,
      fun as vs ρ' J' hok hρ' hJ' _ has hv => ?_⟩ hk
  rw [pjSet_eq] at hv; obtain ⟨hvlen, hbody⟩ := hv
  refine ⟨hvlen, ?_⟩
  dsimp only [singleJmpOk, mkInlineBody] at hok ⊢
  cases hex : extractVarArgs? as with
  | none => rw [hex] at hok; cases hok
  | some ys =>
    rw [hex] at hok; have hysOk := List.all_eq_true.mp (and_t_r hok)
    exact PWp_substCode b ((ps.map (·.id)).zip ys)
      (fun z hz => bindAll_zip_substVar hnd ((evalArgs_length_eq has).symm.trans hvlen) hex has
        fun hnp => hρ' z (and_mk hz (by rw [hnp]; rfl)))
      (fun p hp => not_eq_t (hysOk p.2 (mem_zip_snd hp)))
      (fun p hp => by
        obtain ⟨q, hqm, hqid⟩ := List.mem_map.mp (mem_zip_fst hp)
        exact hqid ▸ not_eq_t (hpmut q hqm))
      (PWp_agree_jp b hJ' (ρ.bindAll ps vs) hbody)

/-! ## 4. Composed `reduceJpArity` Pass & Unconditional Soundness -/

/-- Dispatch join-point body simplifications after dead-parameter elimination. -/
@[expose] def simplifyJpBody (j : Nat) (ps' : List LcParam) (b' k' : LcCode) : LcCode :=
  match b' with
  | .unreach => inlineUnreachJp j k'
  | .ret a =>
    if canInlineRetJp ps' a k' then
      replaceJp j ps'.length (fun as => .ret (substParamArg ps' as a)) k'
    else .jp j ps' b' k'
  | .jmp j' targetArgs =>
    if canInlineFwdJp j ps' j' targetArgs k' then
      replaceJp j ps'.length (fun as => .jmp j' (targetArgs.map (substParamArg ps' as))) k'
    else .jp j ps' b' k'
  | _ =>
    if canInlineSingleJp j ps' b' k' then
      replaceJp j ps'.length (mkInlineBody ps' b') k'
    else .jp j ps' b' k'

/-- Simplify one join point `(j, ps, b, k)` after its subtrees `b` and `k` are optimized. -/
@[expose] def simplifyJp (j : Nat) (ps : List LcParam) (b k : LcCode) : LcCode :=
  if !codeUsesJp j k then k
  else
    let keep := ps.map fun p => codeUsesVar p.id b
    let (ps', b', k') :=
      if keep.any (· == false) then
        (filterByMask keep ps, rewriteJmpArgs j keep b, rewriteJmpArgs j keep k)
      else (ps, b, k)
    simplifyJpBody j ps' b' k'

private theorem simplifyJpBody_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps' : List LcParam) (b' k' : LcCode)
    (hjp : PWp ar Δ J ρ Q X (.jp j ps' b' k')) :
    PWp ar Δ J ρ Q X (simplifyJpBody j ps' b' k') := by
  have hsingle : ∀ (b'' : LcCode), PWp ar Δ J ρ Q X (.jp j ps' b'' k') →
      PWp ar Δ J ρ Q X (if canInlineSingleJp j ps' b'' k' then
        replaceJp j ps'.length (mkInlineBody ps' b'') k' else .jp j ps' b'' k') := fun b'' h0 => by
    by_cases hs : canInlineSingleJp j ps' b'' k' = true
    · rw [ite_eq_left hs]; exact inlineSingleJp_sound j ps' b'' k' hs h0
    · rw [ite_eq_right hs]; exact h0
  cases b' with
  | unreach =>
    exact inlineUnreachJp_sound_go j k' (fun _ hi => pjSet_ne hi)
      (fun _ hv => by rw [pjSet_eq] at hv; exact hv) ρ
      (hjp (fun _ => X panicUnreachable) (fun _ _ hb => hb))
  | ret a =>
    dsimp only [simplifyJpBody]
    by_cases hs : canInlineRetJp ps' a k' = true
    · rw [ite_eq_left hs]; exact inlineRetJp_sound j ps' a k' hs hjp
    · rw [ite_eq_right hs]; exact hjp
  | jmp j' targetArgs =>
    dsimp only [simplifyJpBody]
    by_cases hs : canInlineFwdJp j ps' j' targetArgs k' = true
    · rw [ite_eq_left hs]; exact inlineFwdJp_sound j ps' j' targetArgs k' hs hjp
    · rw [ite_eq_right hs]; exact hjp
  | let_ _ _ _ _ | jp _ _ _ _ | cases _ _ | oset _ _ _ _ | uset _ _ _ _
  | sset _ _ _ _ _ _ | setTag _ _ _ | inc _ _ _ _ | dec _ _ _ _ | del _ _ => exact hsingle _ hjp

private theorem simplifyJp_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (j : Nat) (ps : List LcParam) (b k : LcCode)
    (h : PWp ar Δ J ρ Q X (.jp j ps b k)) : PWp ar Δ J ρ Q X (simplifyJp j ps b k) := by
  dsimp only [simplifyJp]
  by_cases hunused : (!codeUsesJp j k) = true
  · rw [ite_eq_left hunused]
    have hnu := not_eq_t hunused
    exact PWp_agree_jp k (fun _ hi => pjSet_ne fun heq => by rw [heq, hnu] at hi; cases hi)
      ρ (h (fun _ => True) (fun _ _ _ => trivial))
  · rw [ite_eq_right hunused]
    by_cases hmask : ((ps.map fun p => codeUsesVar p.id b).any (· == false)) = true
    · rw [ite_eq_left hmask]; exact simplifyJpBody_sound j _ _ _ (elimDeadJpParams_sound j ps b k h)
    · rw [ite_eq_right hmask]; exact simplifyJpBody_sound j ps b k h

mutual
/-- Bottom-up join-point arity-reduction & simplification pass on `LcCode`. -/
@[expose] def reduceJpArity : LcCode → LcCode
  | .let_ x ty v k => .let_ x ty v (reduceJpArity k)
  | .jp j ps b k => simplifyJp j ps (reduceJpArity b) (reduceJpArity k)
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (reduceJpArityAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (reduceJpArity k)
  | .uset x i y k => .uset x i y (reduceJpArity k)
  | .sset x n off y ty k => .sset x n off y ty (reduceJpArity k)
  | .setTag x cidx k => .setTag x cidx (reduceJpArity k)
  | .inc x n chk k => .inc x n chk (reduceJpArity k)
  | .dec x n chk k => .dec x n chk (reduceJpArity k)
  | .del x k => .del x (reduceJpArity k)

/-- Apply `reduceJpArity` over `cases` alternatives. -/
@[expose] def reduceJpArityAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, reduceJpArity b) :: reduceJpArityAlts rest
end

mutual
/-- Unconditional Tier-P soundness of `reduceJpArity` against `LeanQbe.T.LeanLCNF.Sem.PWp`. -/
theorem reduceJpArity_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (reduceJpArity c)
  | .let_ _ _ _ k, _, _, h =>
    PVal.wp_conseq (PEnv.le_refl Δ) (fun _ hk => reduceJpArity_sound k hk) (fun _ hx => hx) h
  | .jp j ps b k, _, _, h => by
    dsimp only [reduceJpArity]
    refine simplifyJp_sound j ps (reduceJpArity b) (reduceJpArity k) ?_
    dsimp only [PWp] at h ⊢; intro Jj hcl
    exact reduceJpArity_sound k (h Jj fun as hlen hb => hcl as hlen (reduceJpArity_sound b hb))
  | .jmp _ _, _, _, h | .ret _, _, _, h | .unreach, _, _, h => h
  | .cases x alts, _, ρ, h => by
    dsimp only [reduceJpArity, PWp] at h ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => rw [ht] at h; exact h
    | some _ =>
      rw [ht] at h; exact reduceJpArityAlts_ctor_sound alts (reduceJpArityAlts_dflt_sound alts) h
  | .oset _ _ _ k, _, _, h => oset_step (fun _ hk => reduceJpArity_sound k hk) h
  | .uset _ _ _ k, _, _, h => uset_step (fun _ hk => reduceJpArity_sound k hk) h
  | .sset _ _ _ _ _ k, _, _, h => sset_step (fun _ hk => reduceJpArity_sound k hk) h
  | .setTag x cidx k, _, ρ, h => by
    dsimp only [reduceJpArity, PWp] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => rw [hs] at h; exact h
    | some _ => rw [hs] at h; exact reduceJpArity_sound k h
  | .inc _ _ _ k, _, _, h | .dec _ _ _ k, _, _, h | .del _ k, _, _, h => reduceJpArity_sound k h

private theorem reduceJpArityAlts_ctor_sound {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop}, (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ Q X tag (reduceJpArityAlts alts) kD₂
  | [], _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, hkD, h => by
    dsimp only [reduceJpArityAlts, PWpCtorAlts] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢; exact reduceJpArity_sound b h
    · rw [ite_eq_right hci] at h ⊢; exact reduceJpArityAlts_ctor_sound rest hkD h
  | (.dflt, _) :: rest, _, _, hkD, h => reduceJpArityAlts_ctor_sound rest hkD h

private theorem reduceJpArityAlts_dflt_sound {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {ρ : PValEnv} {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)),
      PWpDfltAlts ar Δ J ρ Q X alts → PWpDfltAlts ar Δ J ρ Q X (reduceJpArityAlts alts)
  | [], h => False.elim h
  | (.dflt, b) :: _, h => reduceJpArity_sound b h
  | (.ctor _ _, _) :: rest, h => reduceJpArityAlts_dflt_sound rest h
end

/-- Apply `reduceJpArity` to a single declaration. -/
@[expose] def reduceJpArityDecl (d : LcDecl) : LcDecl := { d with body := reduceJpArity d.body }

/-- Apply `reduceJpArity` to every declaration in a module. -/
@[expose] def reduceJpArityModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map reduceJpArityDecl }

end LeanQbe.T.LeanLCNF.Passes
