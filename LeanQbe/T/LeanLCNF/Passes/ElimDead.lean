module

public import LeanQbe.T.LeanLCNF.Passes.GrindAttr

/-!
# Verified Dead-Code Elimination for Impure `LeanLCNF` (`ElimDead`)

Bottom-up dead-code elimination `elimDead : LcCode → LcCode` removing unused pure `let` bindings
(`valIsEliminable`) and unreachable/unused `jp` join points, proved sound unconditionally against
`LeanQbe.T.LeanLCNF.Sem.PWp` (`elimDead_sound`, `<= std3`) using `Passes.PassKit` and
`Passes.GrindAttr`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## Bottom-Up Dead-Code Elimination (`elimDead`) & Soundness -/

mutual
/-- Bottom-up dead-code elimination removing unused pure `let` bindings and unused `jp`s. -/
@[expose] def elimDead : LcCode → LcCode
  | .let_ x ty v k =>
    let k' := elimDead k
    if valIsEliminable v && !codeUsesVar x k' then k'
    else .let_ x ty v k'
  | .jp j ps b k =>
    let k' := elimDead k
    if !codeUsesJp j k' then k'
    else .jp j ps (elimDead b) k'
  | .cases x alts => .cases x (elimDeadAlts alts)
  | .oset x i y k => .oset x i y (elimDead k)
  | .uset x i y k => .uset x i y (elimDead k)
  | .sset x n off y ty k => .sset x n off y ty (elimDead k)
  | .setTag x cidx k => .setTag x cidx (elimDead k)
  | .inc x n chk k => .inc x n chk (elimDead k)
  | .dec x n chk k => .dec x n chk (elimDead k)
  | .del x k => .del x (elimDead k)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .unreach => .unreach

/-- Apply `elimDead` to every alternative of a `cases`. -/
@[expose] def elimDeadAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, elimDead b) :: elimDeadAlts rest
end

mutual
/-- Soundness of `elimDead` directly against `LeanQbe.T.LeanLCNF.Sem.PWp`. -/
theorem elimDead_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (elimDead c)
  | .let_ x ty v k, J, ρ, h => by
    dsimp only [elimDead]
    by_cases hdrop : (valIsEliminable v && !codeUsesVar x (elimDead k)) = true
    · rw [ite_eq_left hdrop]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
      obtain ⟨r, hr⟩ := PVal.wp_elim hdrop.1 h
      exact PWp_agree_var (elimDead k) (fun _ _ => by grind) (elimDead_sound k hr)
    · rw [ite_eq_right hdrop]
      exact PVal.wp_conseq (PEnv.le_refl Δ)
        (fun _ hr => elimDead_sound k hr) (fun _ hx => hx) h
  | .jp j ps b k, J, ρ, h => by
    dsimp only [elimDead]
    by_cases hdrop : (!codeUsesJp j (elimDead k)) = true
    · rw [ite_eq_left hdrop]
      simp only [Bool.not_eq_true'] at hdrop
      have hk : PWp ar Δ (J.set j (fun _ => True)) ρ Q X k :=
        h (fun _ => True) (fun _ _ _ => trivial)
      exact PWp_agree_jp (elimDead k) (fun _ _ => by grind) ρ (elimDead_sound k hk)
    · rw [ite_eq_right hdrop]
      dsimp only [PWp] at h ⊢
      intro Jj hcl
      refine elimDead_sound k (h Jj fun as hlen hb => ?_)
      exact hcl as hlen (elimDead_sound b hb)
  | .jmp _ _, _, _, h | .ret _, _, _, h | .unreach, _, _, h => h
  | .cases x alts, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at h
    | some tag =>
      simp only [ht] at h ⊢
      exact elimDeadAlts_ctor_sound alts (elimDeadAlts_dflt_sound alts) h
  | .oset x i y k, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ.evalArg y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp [hs] at h ⊢
    exact elimDead_sound k h
  | .uset x i y k, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv <;> simp [hs] at h ⊢
    exact elimDead_sound k h
  | .sset x n off y ty k, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv <;> simp [hs] at h ⊢
    exact elimDead_sound k h
  | .setTag x cidx k, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) <;> simp [hs] at h ⊢
    exact elimDead_sound k h
  | .inc _ _ _ k, _, _, h | .dec _ _ _ k, _, _, h | .del _ k, _, _, h =>
    elimDead_sound k h

theorem elimDeadAlts_ctor_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop}, (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ Q X tag (elimDeadAlts alts) kD₂
  | [], _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, hkD, h => by
    dsimp only [elimDeadAlts, PWpCtorAlts] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢; exact elimDead_sound b h
    · rw [ite_eq_right hci] at h ⊢; exact elimDeadAlts_ctor_sound rest hkD h
  | (.dflt, _) :: rest, _, _, hkD, h => elimDeadAlts_ctor_sound rest hkD h

theorem elimDeadAlts_dflt_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)),
      PWpDfltAlts ar Δ J ρ Q X alts →
      PWpDfltAlts ar Δ J ρ Q X (elimDeadAlts alts)
  | [], h => False.elim h
  | (.dflt, b) :: _, h => elimDead_sound b h
  | (.ctor _ _, _) :: rest, h => elimDeadAlts_dflt_sound rest h
end

/-- Apply `elimDead` to a single declaration. -/
@[expose] def elimDeadDecl (d : LcDecl) : LcDecl :=
  { d with body := elimDead d.body }

/-- Apply `elimDead` to every declaration in a module. -/
@[expose] def elimDeadModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map elimDeadDecl }

end LeanQbe.T.LeanLCNF.Passes
