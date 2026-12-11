module

public import LeanQbe.T.LeanLCNF.Passes.Control.Lower1Sim

/-!
# `LExpr` Group-Pushdown & `Lower`/`Lower1` Binder-Bound / Compile-Time Totality Kit (`JpTrack`)

Supports `JpInline.lean` with:
1. `lExprBindersGe` and `inlineGroupLExpr` + `inlineGroupLExpr_wp` (pushing a non-recursive
   1-block `.group [(target, pvs, eb)]` down `ek` directly onto `.jump target` sites in `LExprSem`).
2. `LMTrack` / `CPS1Track` across `Lower.lean` & `Lower1.lean` (proving counter monotonicity,
   `lExprBindersGe`, `.ok` congruence under continuation refinement, and `inlineGroupLExpr`
   commutation across `lowerVal` and `lowerCases`).
3. `LMAnyOk` / `CPS1AnyOk` (proving compile-time `.ok` preservation of `lowerVal` and `lowerCases`
   across contexts sharing identical `LcTy` shapes regardless of concrete `LArg` widths).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

/-! ## 1. `lExprBindersGe`, `inlineGroupLExpr`, and `inlineGroupLExpr_wp` -/

mutual
/-- Every `LVar` binder ID and `.group` block label ID inside `e` is `≥ q`. -/
@[expose] def lExprBindersGe (q : Nat) : LExpr → Bool
  | .let_ _ bs k => bs.all (fun v => decide (q ≤ v.id)) && lExprBindersGe q k
  | .roAddr _ b k => decide (q ≤ b.id) && lExprBindersGe q k
  | .load _ _ b k => decide (q ≤ b.id) && lExprBindersGe q k
  | .store _ _ _ k => lExprBindersGe q k
  | .call _ _ _ _ bs k => bs.all (fun v => decide (q ≤ v.id)) && lExprBindersGe q k
  | .callTable _ _ _ _ _ bs k => bs.all (fun v => decide (q ≤ v.id)) && lExprBindersGe q k
  | .stackalloc _ _ ptr doneLbl outs body k =>
    decide (q ≤ ptr.id) && decide (q ≤ doneLbl) &&
      outs.all (fun v => decide (q ≤ v.id)) &&
      lExprBindersGe q body && lExprBindersGe q k
  | .jnz _ t e => lExprBindersGe q t && lExprBindersGe q e
  | .jump _ _ _ | .ret _ _ | .exit _ _ _ | .hlt => true
  | .group blks k => lBlocksBindersGe q blks && lExprBindersGe q k

@[expose] def lBlocksBindersGe (q : Nat) : List (Nat × List LVar × LExpr) → Bool
  | [] => true
  | (lbl, ps, b) :: rest =>
    decide (q ≤ lbl) && ps.all (fun v => decide (q ≤ v.id)) &&
      lExprBindersGe q b && lBlocksBindersGe q rest
end

mutual
theorem lExprBindersGe_mono {q₁ q₂ : Nat} (hle : q₁ ≤ q₂) :
    ∀ (e : LExpr), lExprBindersGe q₂ e = true → lExprBindersGe q₁ e = true
  | .let_ _ bs k, h => by
    simp only [lExprBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨fun v hv => Nat.le_trans hle (h.1 v hv), lExprBindersGe_mono hle k h.2⟩
  | .roAddr _ b k, h => by
    simp only [lExprBindersGe, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Nat.le_trans hle h.1, lExprBindersGe_mono hle k h.2⟩
  | .load _ _ b k, h => by
    simp only [lExprBindersGe, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨Nat.le_trans hle h.1, lExprBindersGe_mono hle k h.2⟩
  | .store _ _ _ k, h => lExprBindersGe_mono hle k h
  | .call _ _ _ _ bs k, h => by
    simp only [lExprBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨fun v hv => Nat.le_trans hle (h.1 v hv), lExprBindersGe_mono hle k h.2⟩
  | .callTable _ _ _ _ _ bs k, h => by
    simp only [lExprBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨fun v hv => Nat.le_trans hle (h.1 v hv), lExprBindersGe_mono hle k h.2⟩
  | .stackalloc _ _ _ _ _ body k, h => by
    simp only [lExprBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨⟨Nat.le_trans hle h.1.1.1.1, Nat.le_trans hle h.1.1.1.2⟩,
      fun v hv => Nat.le_trans hle (h.1.1.2 v hv)⟩,
      lExprBindersGe_mono hle body h.1.2⟩, lExprBindersGe_mono hle k h.2⟩
  | .jnz _ t e, h => by
    simp only [lExprBindersGe, Bool.and_eq_true] at h ⊢
    exact ⟨lExprBindersGe_mono hle t h.1, lExprBindersGe_mono hle e h.2⟩
  | .jump _ _ _, _ | .ret _ _, _ | .exit _ _ _, _ | .hlt, _ => rfl
  | .group blks k, h => by
    simp only [lExprBindersGe, Bool.and_eq_true] at h ⊢
    exact ⟨lBlocksBindersGe_mono hle blks h.1, lExprBindersGe_mono hle k h.2⟩

theorem lBlocksBindersGe_mono {q₁ q₂ : Nat} (hle : q₁ ≤ q₂) :
    ∀ (blks : List (Nat × List LVar × LExpr)),
      lBlocksBindersGe q₂ blks = true → lBlocksBindersGe q₁ blks = true
  | [], _ => rfl
  | (lbl, ps, b) :: rest, h => by
    simp only [lBlocksBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨Nat.le_trans hle h.1.1.1, fun v hv => Nat.le_trans hle (h.1.1.2 v hv)⟩,
      lExprBindersGe_mono hle b h.1.2⟩, lBlocksBindersGe_mono hle rest h.2⟩
end

theorem mkFreshVars_all_ge :
    ∀ (ts : List Ty) (m q : Nat), q ≤ m →
      (mkFreshVars ts m).all (fun v => decide (q ≤ v.id)) = true
  | [], _, _, _ => rfl
  | _ :: ts, m, q, hle => by
    simp only [mkFreshVars, List.all, hle, decide_true, Bool.true_and]
    exact mkFreshVars_all_ge ts (m + 1) q (Nat.le_trans hle (Nat.le_succ _))

mutual
/-- Replace every `.jump target ts args` in `e` with
`.group [(target, pvs, eb)] (.jump target ts args)`. -/
@[expose] def inlineGroupLExpr (target : Nat) (pvs : List LVar) (eb : LExpr) : LExpr → LExpr
  | .let_ op bs k => .let_ op bs (inlineGroupLExpr target pvs eb k)
  | .roAddr sym b k => .roAddr sym b (inlineGroupLExpr target pvs eb k)
  | .load t a b k => .load t a b (inlineGroupLExpr target pvs eb k)
  | .store t v a k => .store t v a (inlineGroupLExpr target pvs eb k)
  | .call f as bs args vs k => .call f as bs args vs (inlineGroupLExpr target pvs eb k)
  | .callTable tbl as bs idx args vs k =>
    .callTable tbl as bs idx args vs (inlineGroupLExpr target pvs eb k)
  | .stackalloc sz al ptr doneLbl outs body k =>
    .stackalloc sz al ptr doneLbl outs body (inlineGroupLExpr target pvs eb k)
  | .jnz c t e => .jnz c (inlineGroupLExpr target pvs eb t) (inlineGroupLExpr target pvs eb e)
  | .jump lid ts args =>
    if lid == target then .group [(target, pvs, eb)] (.jump target ts args)
    else .jump lid ts args
  | .ret rs args => .ret rs args
  | .exit f as args => .exit f as args
  | .hlt => .hlt
  | .group blks k =>
    .group (inlineGroupLBlocks target pvs eb blks) (inlineGroupLExpr target pvs eb k)

@[expose] def inlineGroupLBlocks (target : Nat) (pvs : List LVar) (eb : LExpr) :
    List (Nat × List LVar × LExpr) → List (Nat × List LVar × LExpr)
  | [] => []
  | (lbl, ps, b) :: rest =>
    (lbl, ps, inlineGroupLExpr target pvs eb b) :: inlineGroupLBlocks target pvs eb rest
end

private theorem venv_bind_below {q : Nat} :
    ∀ (bs : List LVar) (ts : List Ty) (xs : Tup Val ts) (ρ : VEnv),
      (∀ v ∈ bs, q ≤ v.id) → ∀ i < q, (ρ.bind bs ts xs) i = ρ i
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl
  | b :: bs, t :: ts, xs, ρ, hbs, i, hi => by
    dsimp only [VEnv.bind]
    rw [venv_bind_below bs ts xs.2 (ρ.set b.id t xs.1)
      (fun v hv => hbs v (List.mem_cons_of_mem _ hv)) i hi]
    dsimp only [VEnv.set]
    have hne : i ≠ b.id := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (hbs b (List.mem_cons_self ..)))
    simp [hne]

private theorem castListTy_eq_some {L : List Ty → Type} {us ts : List Ty}
    {k₀ : L us} {k : L ts} (h : castListTy us ts k₀ = some k) :
    ∃ eq : us = ts, eq ▸ k₀ = k := by
  dsimp only [castListTy] at h
  cases hd : listTyDecEq us ts with
  | isFalse _ => rw [hd] at h; cases h
  | isTrue heq => rw [hd] at h; injection h with h'; exact ⟨heq, h'⟩

private def unmapTup (target : Nat) (pvs : List LVar) (eb : LExpr) :
    ∀ (blks : List (Nat × List LVar × LExpr)),
      Tup Cont (lBlockSig (inlineGroupLBlocks target pvs eb blks)) →
      Tup Cont (lBlockSig blks)
  | [], _ => ()
  | (_, _, _) :: rest, (k, ks) => (k, unmapTup target pvs eb rest ks)

private theorem jenv_bind_unmap (target : Nat) (pvs : List LVar) (eb : LExpr) :
    ∀ (blks : List (Nat × List LVar × LExpr)) (J : JEnv)
      (Js : Tup Cont (lBlockSig (inlineGroupLBlocks target pvs eb blks))),
      J.bind (lBlockIds (inlineGroupLBlocks target pvs eb blks))
        (lBlockSig (inlineGroupLBlocks target pvs eb blks)) Js =
      J.bind (lBlockIds blks) (lBlockSig blks) (unmapTup target pvs eb blks Js)
  | [], _, _ => rfl
  | (lbl, ps, _) :: rest, J, (k, ks) => by
    dsimp only [inlineGroupLBlocks, lBlockIds, lBlockSig, List.map, JEnv.bind, unmapTup]
    exact jenv_bind_unmap target pvs eb rest (J.set lbl (ps.map (·.ty)) k) ks

private theorem jenv_bind_blks_below {q : Nat} :
    ∀ (blks : List (Nat × List LVar × LExpr)) (J : JEnv) (Js : Tup Cont (lBlockSig blks)),
      lBlocksBindersGe q blks = true →
      ∀ l₀ < q, (J.bind (lBlockIds blks) (lBlockSig blks) Js) l₀ = J l₀
  | [], _, _, _, _, _ => rfl
  | (lbl, ps, _) :: rest, J, (k, ks), hge, l₀, hl₀ => by
    have hge' : q ≤ lbl ∧ lBlocksBindersGe q rest = true := by
      simp only [lBlocksBindersGe, Bool.and_eq_true, decide_eq_true_eq] at hge
      exact ⟨hge.1.1.1, hge.2⟩
    change (J.set lbl (ps.map (·.ty)) k).bind (lBlockIds rest) (lBlockSig rest) ks l₀ = J l₀
    rw [jenv_bind_blks_below rest (J.set lbl (ps.map (·.ty)) k) ks hge'.2 l₀ hl₀]
    dsimp only [JEnv.set]
    have hne : l₀ ≠ lbl := Nat.ne_of_lt (Nat.lt_of_lt_of_le hl₀ hge'.1)
    simp [hne]

private theorem jenv_bind_eq_ne {target : Nat} :
    ∀ (blks : List (Nat × List LVar × LExpr)) (Js₀ : Tup Cont (lBlockSig blks))
      (J₁ J₂ : JEnv),
      (∀ l, l ≠ target → J₁ l = J₂ l) →
      ∀ l, l ≠ target →
        (J₁.bind (lBlockIds blks) (lBlockSig blks) Js₀) l =
        (J₂.bind (lBlockIds blks) (lBlockSig blks) Js₀) l
  | [], _, _, _, hJeq, l, hne => hJeq l hne
  | (lbl, ps, _) :: tl, (kh, ktl), J₁, J₂, hJeq, l, hne => by
    dsimp only [lBlockIds, lBlockSig, List.map, JEnv.bind]
    exact jenv_bind_eq_ne tl ktl (J₁.set lbl (ps.map (·.ty)) kh) (J₂.set lbl (ps.map (·.ty)) kh)
      (fun l' hne' => by
        dsimp only [JEnv.set]
        by_cases h : l' = lbl
        · simp [h]
        · simp [h, hJeq l' hne']) l hne

mutual
private theorem inlineGroupLExpr_walk {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {target q₁ : Nat} {ts : List Ty} {pvs : List LVar} {eb₁ : LExpr}
    {ρ₀ : VEnv} {J₀ : JEnv} {K₁ : Cont ts}
    (htlt : target < q₁) (hpvs : pvs.map (·.ty) = ts)
    (hK₁ : ∀ xs m', K₁ xs m' →
      ∀ (ρ_s : VEnv) (J_s : JEnv),
        (∀ i < target, ρ_s i = ρ₀ i) → (∀ l < target, J_s l = J₀ l) →
        LExpr.wp Γ Q X eb₁ (ρ_s.bind pvs ts xs) J_s m') :
    ∀ (e : LExpr) (ρ : VEnv) (J₁ J₂ : JEnv) (m : Mem 64),
      lExprBindersGe q₁ e = true →
      (∀ i < target, ρ i = ρ₀ i) →
      (∀ l < target, J₂ l = J₀ l) →
      (∀ l, l ≠ target → J₁ l = J₂ l) →
      J₁ target = some ⟨ts, K₁⟩ →
      LExpr.wp Γ Q X e ρ J₁ m →
      LExpr.wp Γ Q X (inlineGroupLExpr target pvs eb₁ e) ρ J₂ m
  | .let_ op bs k, ρ, J₁, J₂, m, hge, hρ, hJ, hJeq, hJt, ⟨hbs, xs, hev, hop⟩ => by
    simp only [lExprBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hge
    refine ⟨hbs, xs, hev, OpCode.wp_mono op.code xs (fun r hr => ?_) hop⟩
    exact inlineGroupLExpr_walk htlt hpvs hK₁ k (ρ.bind bs op.rs r) J₁ J₂ m hge.2
      (fun i hi => (venv_bind_below bs op.rs r ρ hge.1 i (Nat.lt_trans hi htlt)).trans (hρ i hi))
      hJ hJeq hJt hr
  | .roAddr _ _ _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .load t a b k, ρ, J₁, J₂, m, hge, hρ, hJ, hJeq, hJt, ⟨hb, ptr, hev, val, hld, hwk⟩ => by
    simp only [lExprBindersGe, Bool.and_eq_true, decide_eq_true_eq] at hge
    refine ⟨hb, ptr, hev, val, hld,
      inlineGroupLExpr_walk htlt hpvs hK₁ k (ρ.set b.id t val) J₁ J₂ m hge.2 (fun i hi => ?_)
        hJ hJeq hJt hwk⟩
    dsimp only [VEnv.set]
    have hne : i ≠ b.id := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hi htlt) hge.1)
    simp [hne, hρ i hi]
  | .store t v a k, ρ, J₁, J₂, m, hge, hρ, hJ, hJeq, hJt, ⟨x, p, hx, hp, hok, hwk⟩ =>
    ⟨x, p, hx, hp, hok, inlineGroupLExpr_walk htlt hpvs hK₁ k ρ J₁ J₂ _ hge hρ hJ hJeq hJt hwk⟩
  | .call f as bs args vs k, ρ, J₁, J₂, m, hge, hρ, hJ, hJeq, hJt,
      ⟨hvs, xs, hev, Ppost, Epost, hΓ, hP, hE⟩ => by
    simp only [lExprBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hge
    refine ⟨hvs, xs, hev, Ppost, Epost, hΓ, fun r m' hr => ?_, hE⟩
    exact inlineGroupLExpr_walk htlt hpvs hK₁ k (ρ.bind vs bs r) J₁ J₂ m' hge.2
      (fun i hi => (venv_bind_below vs bs r ρ hge.1 i (Nat.lt_trans hi htlt)).trans (hρ i hi))
      hJ hJeq hJt (hP r m' hr)
  | .callTable tbl as bs idx args vs k, ρ, J₁, J₂, m, hge, hρ, hJ, hJeq, hJt,
      ⟨hvs, idxV, xs, hidx, hev, f, hf, Ppost, Epost, hΓ, hP, hE⟩ => by
    simp only [lExprBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hge
    refine ⟨hvs, idxV, xs, hidx, hev, f, hf, Ppost, Epost, hΓ, fun r m' hr => ?_, hE⟩
    exact inlineGroupLExpr_walk htlt hpvs hK₁ k (ρ.bind vs bs r) J₁ J₂ m' hge.2
      (fun i hi => (venv_bind_below vs bs r ρ hge.1 i (Nat.lt_trans hi htlt)).trans (hρ i hi))
      hJ hJeq hJt (hP r m' hr)
  | .stackalloc sz al ptr doneLbl outs body k, ρ, J₁, J₂, m, hge, hρ, hJ, hJeq, hJt,
      ⟨hptr, hok, hbody⟩ => by
    simp only [lExprBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hge
    rcases hge with ⟨⟨⟨⟨_, _⟩, houts⟩, _⟩, hgek⟩
    refine ⟨hptr, hok, fun p bs hal hlen m_all hm_all done hdone₂ => ?_⟩
    refine hbody p bs hal hlen m_all hm_all done fun res m_out ⟨m', hreg, hwk⟩ =>
      hdone₂ res m_out ⟨m', hreg, ?_⟩
    exact inlineGroupLExpr_walk htlt hpvs hK₁ k (ρ.bind outs (outs.map (·.ty)) res)
      J₁ J₂ m' hgek
      (fun i hi =>
        (venv_bind_below outs (outs.map (·.ty)) res ρ houts i
          (Nat.lt_trans hi htlt)).trans (hρ i hi))
      hJ hJeq hJt hwk
  | .jnz c t e, ρ, J₁, J₂, m, hge, hρ, hJ, hJeq, hJt, ⟨bv, hev, htb, hfb⟩ => by
    simp only [lExprBindersGe, Bool.and_eq_true] at hge
    exact ⟨bv, hev,
      fun hbt => inlineGroupLExpr_walk htlt hpvs hK₁ t ρ J₁ J₂ m hge.1 hρ hJ hJeq hJt (htb hbt),
      fun hbf => inlineGroupLExpr_walk htlt hpvs hK₁ e ρ J₁ J₂ m hge.2 hρ hJ hJeq hJt (hfb hbf)⟩
  | .ret _ _, _, _, _, _, _, _, _, _, _, h => h
  | .exit _ _ _, _, _, _, _, _, _, _, _, _, h => h
  | .hlt, _, _, _, _, _, _, _, _, _, h => h
  | .jump lid ts' args, ρ, J₁, J₂, m, _, hρ, hJ, hJeq, hJt, hwp => by
    dsimp only [inlineGroupLExpr]
    cases hlid : lid == target
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : lid ≠ target := fun heq => by rw [heq, beq_self_eq_true] at hlid; cases hlid
      rcases hwp with ⟨k₁, xs, hget, hev, hk₁⟩
      exact ⟨k₁, xs, by dsimp only [JEnv.get] at hget ⊢; rw [← hJeq lid hne]; exact hget,
        hev, hk₁⟩
    · simp only [↓reduceIte]
      have heq_lid : lid = target := beq_iff_eq.mp hlid; subst heq_lid
      rcases hwp with ⟨k₁, xs, hget, hev, hk₁⟩
      dsimp only [JEnv.get] at hget; rw [hJt] at hget
      obtain ⟨htseq, hkeq⟩ := castListTy_eq_some hget
      subst htseq; subst hkeq
      dsimp only [LExpr.wp, LExpr.closed, lBlockSig, lBlockIds, List.map, JEnv.bind]
      cases hpvs
      intro ⟨K', ()⟩ ⟨hcl', _⟩
      refine ⟨K', xs, jenv_get_set_self J₂ lid (pvs.map (·.ty)) K', hev, ?_⟩
      apply hcl' xs m
      exact hK₁ xs m hk₁ ρ (J₂.set lid (pvs.map (·.ty)) K') hρ fun l hl => by
        dsimp only [JEnv.set]
        have hne : l ≠ lid := Nat.ne_of_lt hl
        simp [hne, hJ l hl]
  | .group blks k, ρ, J₁, J₂, m, hge, hρ, hJ, hJeq, hJt, hwpG => by
    simp only [lExprBindersGe, Bool.and_eq_true] at hge
    dsimp only [inlineGroupLExpr, LExpr.wp] at hwpG ⊢
    intro Js hcl'
    rw [jenv_bind_unmap] at hcl' ⊢
    let Js₀ := unmapTup target pvs eb₁ blks Js
    let J₁' := J₁.bind (lBlockIds blks) (lBlockSig blks) Js₀
    let J₂' := J₂.bind (lBlockIds blks) (lBlockSig blks) Js₀
    have hJ' : ∀ l < target, J₂' l = J₀ l := fun l hl =>
      (jenv_bind_blks_below blks J₂ Js₀ hge.1 l (Nat.lt_trans hl htlt)).trans (hJ l hl)
    have hJeq' : ∀ l, l ≠ target → J₁' l = J₂' l :=
      jenv_bind_eq_ne blks Js₀ J₁ J₂ hJeq
    have hJt' : J₁' target = some ⟨ts, K₁⟩ :=
      (jenv_bind_blks_below blks J₁ Js₀ hge.1 target htlt).trans hJt
    have hcl₀ :=
      inlineGroupLBlocks_walk htlt hpvs hK₁ blks ρ J₁' J₂' Js hge.1 hρ hJ' hJeq' hJt' hcl'
    exact inlineGroupLExpr_walk htlt hpvs hK₁ k ρ J₁' J₂' m hge.2 hρ hJ' hJeq' hJt' (hwpG Js₀ hcl₀)

private theorem inlineGroupLBlocks_walk {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {target q₁ : Nat} {ts : List Ty} {pvs : List LVar} {eb₁ : LExpr}
    {ρ₀ : VEnv} {J₀ : JEnv} {K₁ : Cont ts}
    (htlt : target < q₁) (hpvs : pvs.map (·.ty) = ts)
    (hK₁ : ∀ xs m', K₁ xs m' →
      ∀ (ρ_s : VEnv) (J_s : JEnv),
        (∀ i < target, ρ_s i = ρ₀ i) → (∀ l < target, J_s l = J₀ l) →
        LExpr.wp Γ Q X eb₁ (ρ_s.bind pvs ts xs) J_s m') :
    ∀ (blks : List (Nat × List LVar × LExpr)) (ρ : VEnv) (J₁' J₂' : JEnv)
      (Js : Tup Cont (lBlockSig (inlineGroupLBlocks target pvs eb₁ blks))),
      lBlocksBindersGe q₁ blks = true →
      (∀ i < target, ρ i = ρ₀ i) →
      (∀ l < target, J₂' l = J₀ l) →
      (∀ l, l ≠ target → J₁' l = J₂' l) →
      J₁' target = some ⟨ts, K₁⟩ →
      LExpr.closed Γ Q X (inlineGroupLBlocks target pvs eb₁ blks) ρ J₂' Js →
      LExpr.closed Γ Q X blks ρ J₁' (unmapTup target pvs eb₁ blks Js)
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | (_, ps, b) :: rest, ρ, J₁', J₂', (K_hd, Js_tl), hge, hρ, hJ', hJeq', hJt', ⟨hhd, htl⟩ => by
    have hge_b : lExprBindersGe q₁ b = true ∧ (∀ v ∈ ps, q₁ ≤ v.id) ∧
        lBlocksBindersGe q₁ rest = true := by
      simp only [lBlocksBindersGe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hge
      exact ⟨hge.1.2, hge.1.1.2, hge.2⟩
    refine ⟨fun xs m' hwb => hhd xs m' ?_,
      inlineGroupLBlocks_walk htlt hpvs hK₁ rest ρ J₁' J₂' Js_tl hge_b.2.2 hρ hJ' hJeq' hJt' htl⟩
    exact inlineGroupLExpr_walk htlt hpvs hK₁ b (ρ.bind ps (ps.map (·.ty)) xs) J₁' J₂' m' hge_b.1
      (fun i hi =>
        (venv_bind_below ps (ps.map (·.ty)) xs ρ hge_b.2.1 i (Nat.lt_trans hi htlt)).trans
          (hρ i hi))
      hJ' hJeq' hJt' hwb
end

/-- Push a non-recursive 1-block `.group [(target, pvs, eb₁)]` down `ek₁` onto every
`.jump target` site inside `ek₁`. -/
theorem inlineGroupLExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {target q₁ : Nat} {ts : List Ty} {pvs : List LVar} {eb₁ ek₁ : LExpr}
    {ρ₀ : VEnv} {J₀ : JEnv} {m₀ : Mem 64}
    (htlt : target < q₁) (hpvs : pvs.map (·.ty) = ts)
    (hge : lExprBindersGe q₁ ek₁ = true)
    (heb_frame : ∀ (xs : Tup Val ts) (m' : Mem 64) (ρ_s : VEnv) (J_s : JEnv),
      (∀ i < target, ρ_s i = ρ₀ i) → (∀ l < target, J_s l = J₀ l) →
      LExpr.wp Γ Q X eb₁ (ρ₀.bind pvs ts xs) J₀ m' →
      LExpr.wp Γ Q X eb₁ (ρ_s.bind pvs ts xs) J_s m')
    (heb_strip : ∀ (xs : Tup Val ts) (m' : Mem 64) (K : Cont ts),
      LExpr.wp Γ Q X eb₁ (ρ₀.bind pvs ts xs) (J₀.set target ts K) m' →
      LExpr.wp Γ Q X eb₁ (ρ₀.bind pvs ts xs) J₀ m')
    (hwpG : LExpr.wp Γ Q X (.group [(target, pvs, eb₁)] ek₁) ρ₀ J₀ m₀) :
    LExpr.wp Γ Q X (inlineGroupLExpr target pvs eb₁ ek₁) ρ₀ J₀ m₀ := by
  dsimp only [LExpr.wp, LExpr.closed, lBlockIds, lBlockSig, List.map, JEnv.bind] at hwpG
  cases hpvs
  let K₁ : Cont (pvs.map (·.ty)) :=
    fun xs m' => LExpr.wp Γ Q X eb₁ (ρ₀.bind pvs (pvs.map (·.ty)) xs) J₀ m'
  have hcl₁ : ∀ xs m',
      LExpr.wp Γ Q X eb₁ (ρ₀.bind pvs (pvs.map (·.ty)) xs)
        (J₀.set target (pvs.map (·.ty)) K₁) m' → K₁ xs m' :=
    fun xs m' h => heb_strip xs m' K₁ h
  have hwk₁ : LExpr.wp Γ Q X ek₁ ρ₀ (J₀.set target (pvs.map (·.ty)) K₁) m₀ :=
    hwpG (K₁, ()) ⟨hcl₁, trivial⟩
  exact inlineGroupLExpr_walk htlt rfl
    (fun xs m' hk ρ_s J_s hρ hJ => heb_frame xs m' ρ_s J_s hρ hJ hk)
    ek₁ ρ₀ (J₀.set target (pvs.map (·.ty)) K₁) J₀ m₀ hge
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun l hne => by dsimp only [JEnv.set]; simp [hne])
    (by simp [JEnv.set, K₁])
    hwk₁

/-! ## 2. `LMTrack` & `CPS1Track` Across `Lower.lean` and `Lower1.lean` -/

/-- Optional `inlineGroupLExpr` configuration (`none` = identity, `some` = `inlineGroupLExpr`). -/
@[expose] def optIg : Option (Nat × List LVar × LExpr) → LExpr → LExpr
  | none, e => e
  | some (target, pvs, eb), e => inlineGroupLExpr target pvs eb e

/-- Every configured `target` is strictly below `base`. -/
@[expose] def optIgBelow : Option (Nat × List LVar × LExpr) → Nat → Prop
  | none, _ => True
  | some (target, _, _), base => target < base

theorem optIgBelow_mono {cfg : Option (Nat × List LVar × LExpr)} {b₁ b₂ : Nat}
    (hle : b₁ ≤ b₂) (h : optIgBelow cfg b₁) : optIgBelow cfg b₂ := by
  cases cfg with
  | none => trivial
  | some _ => exact Nat.lt_of_lt_of_le h hle

theorem optIg_jump_ge {cfg : Option (Nat × List LVar × LExpr)} {base lid : Nat}
    (hcfg : optIgBelow cfg base) (hlid : base ≤ lid) (ts : List Ty) (args : List LArg) :
    optIg cfg (.jump lid ts args) = .jump lid ts args := by
  cases cfg with
  | none => rfl
  | some p =>
    rcases p with ⟨target, _, _⟩
    dsimp only [optIg, inlineGroupLExpr]
    have hne : (lid == target) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le hcfg hlid))
    simp [hne]

/-- Two `LM LExpr` actions at counter `m ≥ base` advancing `m ≤ m'`, emitting binders `≥ base`,
and mapping `act₁`'s output `e₁` to `optIg cfg e₁` on `act₂`. -/
@[expose] def LMTrack (cfg : Option (Nat × List LVar × LExpr)) (base m : Nat)
    (act₁ act₂ : LM LExpr) : Prop :=
  optIgBelow cfg base → base ≤ m →
  ∀ {e₁ : LExpr} {m' : Nat}, act₁.run m = .ok (e₁, m') →
    m ≤ m' ∧ lExprBindersGe base e₁ = true ∧ act₂.run m = .ok (optIg cfg e₁, m')

/-- Self-contained `LM LExpr` action at `m ≥ base` emitting binders `≥ base` and no target jump. -/
@[expose] def LMSelfTrack (cfg : Option (Nat × List LVar × LExpr)) (base m : Nat)
    (act : LM LExpr) : Prop :=
  optIgBelow cfg base → base ≤ m →
  ∀ {e : LExpr} {m' : Nat}, act.run m = .ok (e, m') →
    m ≤ m' ∧ lExprBindersGe base e = true ∧ optIg cfg e = e

/-- 1-argument CPS builder lifting `LMTrack` across `k₁, k₂`. -/
@[expose] def CPS1Track (F : (LArg → LM LExpr) → LM LExpr) : Prop :=
  ∀ (cfg : Option (Nat × List LVar × LExpr)) (base m : Nat) (k₁ k₂ : LArg → LM LExpr),
    (∀ u, m ≤ u → ∀ r, LMTrack cfg base u (k₁ r) (k₂ r)) →
    LMTrack cfg base m (F k₁) (F k₂)

/-- 0-argument CPS builder lifting `LMTrack` across `k₁, k₂`. -/
@[expose] def CPS0Track (F : LM LExpr → LM LExpr) : Prop :=
  ∀ (cfg : Option (Nat × List LVar × LExpr)) (base m : Nat) (k₁ k₂ : LM LExpr),
    (∀ u, m ≤ u → LMTrack cfg base u k₁ k₂) →
    LMTrack cfg base m (F k₁) (F k₂)

theorem LMSelfTrack.toLMTrack {cfg} {base m : Nat} {act : LM LExpr}
    (h : LMSelfTrack cfg base m act) : LMTrack cfg base m act act :=
  fun hcfg hbm _ _ hrun =>
    have ⟨hle, hge, heq⟩ := h hcfg hbm hrun
    ⟨hle, hge, heq.symm ▸ hrun⟩

theorem CPS1Track.toSelf {F : (LArg → LM LExpr) → LM LExpr} (hF : CPS1Track F)
    {cfg} {base m : Nat} {k : LArg → LM LExpr}
    (hk : ∀ u, m ≤ u → ∀ r, LMSelfTrack cfg base u (k r)) : LMSelfTrack cfg base m (F k) := by
  intro hcfg hbm e m' hrun
  obtain ⟨hle, hge, hrun₂⟩ :=
    hF cfg base m k k (fun u hu r => (hk u hu r).toLMTrack) hcfg hbm hrun
  rw [hrun] at hrun₂; injection hrun₂ with hp
  exact ⟨hle, hge, (Prod.mk.inj hp).1.symm⟩

theorem CPS0Track.toSelf {F : LM LExpr → LM LExpr} (hF : CPS0Track F)
    {cfg} {base m : Nat} {k : LM LExpr}
    (hk : ∀ u, m ≤ u → LMSelfTrack cfg base u k) : LMSelfTrack cfg base m (F k) := by
  intro hcfg hbm e m' hrun
  obtain ⟨hle, hge, hrun₂⟩ :=
    hF cfg base m k k (fun u hu => (hk u hu).toLMTrack) hcfg hbm hrun
  rw [hrun] at hrun₂; injection hrun₂ with hp
  exact ⟨hle, hge, (Prod.mk.inj hp).1.symm⟩

theorem LMTrack.lfail {cfg} {base m : Nat} (msg : String) (act₂ : LM LExpr) :
    LMTrack cfg base m (LeanLCNF.lfail msg) act₂ :=
  fun _ _ _ _ h => by cases h

theorem CPS1Track.lfail (msg : String) : CPS1Track (fun _ => LeanLCNF.lfail msg) :=
  fun _ _ _ _ _ _ _ _ _ _ h => by cases h

theorem CPS1Track.pure (r : LArg) : CPS1Track (fun k => k r) :=
  fun _ _ m _ _ hk => hk m (Nat.le_refl _) r

theorem CPS1Track.bind {F : (LArg → LM LExpr) → LM LExpr}
    {G : LArg → (LArg → LM LExpr) → LM LExpr}
    (hF : CPS1Track F) (hG : ∀ r, CPS1Track (G r)) :
    CPS1Track (fun k => F (fun r => G r k)) :=
  fun cfg base m k₁ k₂ hk => hF cfg base m _ _ fun u hu r =>
    hG r cfg base u k₁ k₂ fun v hv => hk v (Nat.le_trans hu hv)

theorem CPS1Track.bind0 {F : (LArg → LM LExpr) → LM LExpr} {G : LArg → LM LExpr → LM LExpr}
    (hF : CPS1Track F) (hG : ∀ r, CPS0Track (G r)) :
    CPS1Track (fun k => F (fun r => G r (k r))) :=
  fun cfg base m k₁ k₂ hk => hF cfg base m _ _ fun u hu r =>
    hG r cfg base u (k₁ r) (k₂ r) fun v hv => hk v (Nat.le_trans hu hv) r

theorem LMSelfTrack.pure_ok {cfg} {base m : Nat} {e : LExpr}
    (hge : lExprBindersGe base e = true) (hopt : optIgBelow cfg base → optIg cfg e = e) :
    LMSelfTrack cfg base m (pure e) := by
  intro hcfg _ _ _ h
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  exact ⟨Nat.le_refl _, hge, hopt hcfg⟩

theorem LMSelfTrack.pure_jump_ge {cfg} {base m lid : Nat}
    (hlid : base ≤ lid) (ts : List Ty) (args : List LArg) :
    LMSelfTrack cfg base m (pure (.jump lid ts args)) :=
  LMSelfTrack.pure_ok rfl fun hcfg => optIg_jump_ge hcfg hlid ts args

theorem LMSelfTrack.pure_jnz {cfg} {base m : Nat} (c : LArg) {et ef : LExpr}
    (hget : lExprBindersGe base et = true) (heqt : optIgBelow cfg base → optIg cfg et = et)
    (hgef : lExprBindersGe base ef = true) (heqf : optIgBelow cfg base → optIg cfg ef = ef) :
    LMSelfTrack cfg base m (pure (.jnz c et ef)) :=
  LMSelfTrack.pure_ok (by simp [lExprBindersGe, hget, hgef]) fun hcfg => by
    cases cfg with
    | none => rfl
    | some p =>
      rcases p with ⟨_, _, _⟩
      have ht := heqt hcfg; have hf := heqf hcfg
      dsimp only [optIg, inlineGroupLExpr] at ht hf ⊢
      rw [ht, hf]

theorem LMSelfTrack.bind_expr {cfg} {base m : Nat} {mAct : LM LExpr} {k : LExpr → LM LExpr}
    (hm : LMSelfTrack cfg base m mAct)
    (hk : ∀ e u, m ≤ u → lExprBindersGe base e = true → optIg cfg e = e →
      LMSelfTrack cfg base u (k e)) :
    LMSelfTrack cfg base m (mAct >>= k) := by
  intro hcfg hbm eOut m' h
  rw [lm_bind_run] at h; rcases h with ⟨e₁, u, he₁, hr⟩
  obtain ⟨hu, hge₁, heq₁⟩ := hm hcfg hbm he₁
  obtain ⟨hm', hge₂, heq₂⟩ := hk e₁ u hu hge₁ heq₁ hcfg (Nat.le_trans hbm hu) hr
  exact ⟨Nat.le_trans hu hm', hge₂, heq₂⟩

theorem LMTrack.jnz {cfg} {base m : Nat} (c : LArg)
    {t₁ t₂ f₁ f₂ : LM LExpr} (ht : LMTrack cfg base m t₁ t₂)
    (hf : ∀ u, m ≤ u → LMTrack cfg base u f₁ f₂) :
    LMTrack cfg base m (do pure (.jnz c (← t₁) (← f₁))) (do pure (.jnz c (← t₂) (← f₂))) := by
  intro hcfg hbm e m' h
  rw [lm_bind_run] at h; rcases h with ⟨et, u, het, hr⟩
  rw [lm_bind_run] at hr; rcases hr with ⟨ef, v, hef, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  obtain ⟨hu, hget, het₂⟩ := ht hcfg hbm het
  obtain ⟨hv, hgef, hef₂⟩ := hf u hu hcfg (Nat.le_trans hbm hu) hef
  have hopt : optIg cfg (.jnz c et ef) = .jnz c (optIg cfg et) (optIg cfg ef) := by
    cases cfg <;> rfl
  refine ⟨Nat.le_trans hu hv, by simp [lExprBindersGe, hget, hgef], ?_⟩
  rw [hopt, lm_bind_run]; refine ⟨optIg cfg et, u, het₂, ?_⟩
  rw [lm_bind_run]; exact ⟨optIg cfg ef, v, hef₂, rfl⟩

theorem op1_track (t : Ty) {sig : List Ty} (code : OpCode sig [t]) (as : List LArg) :
    CPS1Track (LeanLCNF.op1 t code as) := by
  intro cfg base m k₁ k₂ hk hcfg hbm e₁ m' h
  dsimp only [LeanLCNF.op1] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨v, _, hv, hr⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩
  rw [lm_bind_run] at hr; rcases hr with ⟨ek₁, end₁, hek₁, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  obtain ⟨hle, hge, hek₂⟩ :=
    hk (m + 1) (Nat.le_succ _) (.var m t) hcfg (by omega) hek₁
  refine ⟨by omega, by simp [lExprBindersGe, hbm, hge], ?_⟩
  have hopt : optIg cfg (.let_ { rs := [t], sig, code, args := as }
      [{ id := m, name := "", ty := t }] ek₁) =
      .let_ { rs := [t], sig, code, args := as }
        [{ id := m, name := "", ty := t }] (optIg cfg ek₁) := by
    cases cfg <;> rfl
  rw [hopt, lm_bind_run]; refine ⟨_, m + 1, rfl, ?_⟩
  rw [lm_bind_run]; exact ⟨optIg cfg ek₁, end₁, hek₂, rfl⟩

theorem op2_selfTrack (t u : Ty) {sig : List Ty} (code : OpCode sig [t, u]) (as : List LArg)
    {cfg} {base m : Nat} {k : LArg → LArg → LM LExpr}
    (hk : ∀ s, m ≤ s → ∀ r₁ r₂, LMSelfTrack cfg base s (k r₁ r₂)) :
    LMSelfTrack cfg base m (LeanLCNF.op2 t u code as k) := by
  intro hcfg hbm e m' h
  dsimp only [LeanLCNF.op2] at h
  rw [lm_bind_run] at h; rcases h with ⟨v₁, _, hv₁, hr1⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₁; rcases hv₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at hr1; rcases hr1 with ⟨v₂, _, hv₂, hr2⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₂; rcases hv₂ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at hr2; rcases hr2 with ⟨ek, end₁, hek, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  obtain ⟨hle, hge, heq⟩ :=
    hk (m + 2) (by omega) (.var m t) (.var (m + 1) u) hcfg (by omega) hek
  have hbm1 : base ≤ m + 1 := by omega
  refine ⟨by omega, by simp [lExprBindersGe, hbm, hbm1, hge], ?_⟩
  cases cfg with
  | none => rfl
  | some _ => dsimp only [optIg, inlineGroupLExpr] at heq ⊢; rw [heq]

theorem addrOf_track (x : LArg) (off : Nat) : CPS1Track (addrOf x off) := by
  unfold addrOf
  by_cases h0 : (off == 0) = true
  · simp only [h0, ↓reduceIte]; exact CPS1Track.pure x
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact op1_track i64 (.add i64) [x, imm64 off]

theorem loadAt_track (t : Ty) (x : LArg) (off : Nat) : CPS1Track (loadAt t x off) := by
  unfold loadAt
  refine CPS1Track.bind (addrOf_track x off) fun a cfg base m k₁ k₂ hk hcfg hbm e₁ m' h => ?_
  rw [lm_bind_run] at h; rcases h with ⟨v, _, hv, hr⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv; rcases hv with ⟨rfl, rfl⟩
  rw [lm_bind_run] at hr; rcases hr with ⟨ek₁, end₁, hek₁, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  obtain ⟨hle, hge, hek₂⟩ :=
    hk (m + 1) (Nat.le_succ _) (.var m t) hcfg (by omega) hek₁
  refine ⟨by omega, by simp [lExprBindersGe, hbm, hge], ?_⟩
  have hopt : optIg cfg (.load t a { id := m, name := "", ty := t } ek₁) =
      .load t a { id := m, name := "", ty := t } (optIg cfg ek₁) := by cases cfg <;> rfl
  rw [hopt, lm_bind_run]; refine ⟨_, m + 1, rfl, ?_⟩
  rw [lm_bind_run]; exact ⟨optIg cfg ek₁, end₁, hek₂, rfl⟩

theorem storeAt_track (t : Ty) (v x : LArg) (off : Nat) : CPS0Track (storeAt t v x off) := by
  intro cfg base m k₁ k₂ hk
  unfold storeAt
  refine addrOf_track x off cfg base m _ _ fun u hu a hcfg hbu e₁ m' h => ?_
  rw [lm_bind_run] at h; rcases h with ⟨ek₁, end₁, hek₁, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  obtain ⟨hle, hge, hek₂⟩ := hk u hu hcfg hbu hek₁
  have hopt : optIg cfg (.store t v a ek₁) = .store t v a (optIg cfg ek₁) := by
    cases cfg <;> rfl
  refine ⟨hle, hge, ?_⟩
  rw [hopt, lm_bind_run]; exact ⟨optIg cfg ek₁, end₁, hek₂, rfl⟩

theorem callN_track (f : Sym) (as bs : List Ty) (args : List LArg) {cfg} {base m : Nat}
    {k₁ k₂ : List LArg → LM LExpr}
    (hk : ∀ rs, rs.length = bs.length → LMTrack cfg base (m + bs.length) (k₁ rs) (k₂ rs)) :
    LMTrack cfg base m (callN f as bs args k₁) (callN f as bs args k₂) := by
  intro hcfg hbm e₁ m' h; dsimp only [callN] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨vs, _, hvs, hr⟩
  rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hvs; rcases hvs with ⟨rfl, rfl⟩
  rw [lm_bind_run] at hr; rcases hr with ⟨ek₁, end₁, hek₁, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  have hlen : ((mkFreshVars bs m).map vArg).length = bs.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨hle, hge, hek₂⟩ := hk _ hlen hcfg (by omega) hek₁
  refine ⟨by omega,
    by simp [lExprBindersGe, mkFreshVars_all_ge bs m base hbm, hge], ?_⟩
  have hopt : optIg cfg (.call f as bs args (mkFreshVars bs m) ek₁) =
      .call f as bs args (mkFreshVars bs m) (optIg cfg ek₁) := by cases cfg <;> rfl
  rw [hopt, lm_bind_run]; refine ⟨mkFreshVars bs m, m + bs.length, mapM_freshVar_run bs m, ?_⟩
  rw [lm_bind_run]; exact ⟨optIg cfg ek₁, end₁, hek₂, rfl⟩

theorem call1_track (f : Sym) (as : List Ty) (b : Ty) (args : List LArg) :
    CPS1Track (call1 f as b args) := by
  intro cfg base m k₁ k₂ hk; unfold call1
  refine callN_track f as [b] args fun rs hlen => ?_
  rcases rs with _ | ⟨r, _ | _⟩ <;> simp at hlen
  exact hk (m + 1) (Nat.le_succ _) r

theorem call0_track (f : Sym) (as : List Ty) (args : List LArg) :
    CPS0Track (call0 f as args) := by
  intro cfg base m k₁ k₂ hk; unfold call0
  exact callN_track f as [] args fun _ _ => hk m (Nat.le_refl _)

theorem withJoin_track (ts : List Ty) {cfg} {base m : Nat}
    {rest₁ rest₂ : List LArg → LM LExpr} {pre : (List LArg → LExpr) → LM LExpr}
    (hrest : ∀ rs, rs.length = ts.length →
      LMTrack cfg base (m + 1 + ts.length) (rest₁ rs) (rest₂ rs))
    (hpre : ∀ u, m ≤ u → LMSelfTrack cfg m u (pre (fun args => .jump m ts args))) :
    LMTrack cfg base m (withJoin ts rest₁ pre) (withJoin ts rest₂ pre) := by
  intro hcfg hbm e₁ m' h; dsimp only [withJoin] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨lbl, _, hlbl, h1⟩
  rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl; rcases hlbl with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h1; rcases h1 with ⟨ps, _, hps, h2⟩
  rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hps; rcases hps with ⟨rfl, rfl⟩
  rw [lm_bind_run] at h2; rcases h2 with ⟨blk₁, q₁, hblk₁, h3⟩
  rw [lm_bind_run] at h3; rcases h3 with ⟨body₁, r₁, hbody₁, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  have hlen : ((mkFreshVars ts (m + 1)).map vArg).length = ts.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨hq₁, hge_blk, hblk₂⟩ := hrest _ hlen hcfg (by omega) hblk₁
  have hm_q₁ : m ≤ q₁ := by omega
  obtain ⟨hr₁, hge_body, heq_body⟩ :=
    hpre q₁ hm_q₁ (optIgBelow_mono hbm hcfg) hm_q₁ hbody₁
  refine ⟨by omega, ?_, ?_⟩
  · simp [lExprBindersGe, lBlocksBindersGe, hbm,
      mkFreshVars_all_ge ts (m + 1) base (by omega), hge_blk,
      lExprBindersGe_mono hbm body₁ hge_body]
  · have hopt : optIg cfg (.group [(m, mkFreshVars ts (m + 1), blk₁)] body₁) =
        .group [(m, mkFreshVars ts (m + 1), optIg cfg blk₁)] body₁ := by
      cases cfg with
      | none => rfl
      | some _ =>
        dsimp only [optIg, inlineGroupLExpr, inlineGroupLBlocks] at heq_body ⊢
        rw [heq_body]
    rw [hopt, lm_bind_run]; refine ⟨m, m + 1, rfl, ?_⟩
    rw [lm_bind_run]; refine ⟨mkFreshVars ts (m + 1), m + 1 + ts.length,
      mapM_freshVar_run ts (m + 1), ?_⟩
    rw [lm_bind_run]; refine ⟨optIg cfg blk₁, q₁, hblk₂, ?_⟩
    rw [lm_bind_run]; exact ⟨body₁, r₁, hbody₁, rfl⟩

theorem withJoin1_track (t : Ty) {pre : (LArg → LExpr) → LM LExpr}
    (hpre : ∀ cfg lbl u, lbl ≤ u → LMSelfTrack cfg lbl u (pre (fun r => .jump lbl [t] [r]))) :
    CPS1Track (fun k => withJoin1 t k pre) := by
  intro cfg base m k₁ k₂ hk; unfold withJoin1
  refine withJoin_track [t] (fun rs hlen => ?_) (fun u hu => hpre cfg m u hu)
  rcases rs with _ | ⟨r, _ | _⟩ <;> simp at hlen
  exact hk (m + 1 + 1) (by omega) r

theorem isScalarObj_track (x : LArg) : CPS1Track (isScalarObj x) := by
  intro cfg base m k₁ k₂ hk; unfold isScalarObj and64 cmpOp
  exact CPS1Track.bind (op1_track i64 (.and i64) [x, imm64 1])
    (fun b => op1_track .bool (.cmp .ne i64) [b, imm64 0]) cfg base m k₁ k₂ hk

theorem convW_track (w₁ w₂ : Nat) (x : LArg) : CPS1Track (convW w₁ w₂ x) := by
  unfold convW
  by_cases h1 : (w₁ == w₂) = true
  · simp only [h1, ↓reduceIte]; exact CPS1Track.pure x
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : w₁ < w₂
    · simp only [h2, ↓reduceIte]; exact op1_track (.bits w₂) (.zext w₁ w₂) [x]
    · simp only [h2, ↓reduceIte]; exact op1_track (.bits w₂) (.trunc w₁ w₂) [x]

private theorem rtCall1Go_track (rt : LArg) (fn : Sym) (resW : Nat) :
    ∀ (args acc : List LArg), CPS1Track (fun k => rtCall1.go rt fn resW k args acc)
  | [], acc => by
    intro cfg base m k₁ k₂ hk; unfold rtCall1.go
    exact CPS1Track.bind
      (call1_track fn (List.replicate (acc.length + 1) i64) i64 (rt :: acc))
      (fun r => convW_track 64 resW r) cfg base m k₁ k₂ hk
  | a :: rest, acc => by
    intro cfg base m k₁ k₂ hk; unfold rtCall1.go
    exact CPS1Track.bind (convW_track (argBitsWidth a) 64 a)
      (fun a64 => rtCall1Go_track rt fn resW rest (acc ++ [a64])) cfg base m k₁ k₂ hk

theorem rtCall1_track (rt : LArg) (fn : Sym) (args : List LArg) (resW : Nat) :
    CPS1Track (rtCall1 rt fn args resW) :=
  rtCall1Go_track rt fn resW args []

theorem boolToU8_track (b : LArg) : CPS1Track (boolToU8 b) :=
  op1_track i8 (.ofBool 8) [b]

theorem incRef_track (x : LArg) (n : Nat) : CPS0Track (incRef x n) := by
  intro cfg base m k₁ k₂ hk; unfold incRef
  refine loadAt_track i32 x 0 cfg base m _ _ fun u₁ hu₁ rc => ?_
  refine op1_track .bool (.cmp .sgt i32) [rc, imm 32 0] cfg base u₁ _ _ fun u₂ hu₂ pos => ?_
  refine op1_track i32 (.ofBool 32) [pos] cfg base u₂ _ _ fun u₃ hu₃ b => ?_
  have hmul : CPS1Track (if n == 1 then fun k' => k' b
      else LeanLCNF.op1 i32 (.mul i32) [b, imm 32 n]) := by
    by_cases hn : (n == 1) = true
    · simp only [hn, ↓reduceIte]; exact CPS1Track.pure b
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact op1_track i32 (.mul i32) [b, imm 32 n]
  refine hmul cfg base u₃ _ _ fun u₄ hu₄ d => ?_
  refine op1_track i32 (.add i32) [rc, d] cfg base u₄ _ _ fun u₅ hu₅ rc' => ?_
  exact storeAt_track i32 rc' x 0 cfg base u₅ k₁ k₂ fun u₆ hu₆ => hk u₆ (by omega)

theorem decRefJ_selfTrack {cfg} {lbl u : Nat} (rt x : LArg) (ts : List Ty) (args : List LArg) :
    LMSelfTrack cfg lbl u (decRefJ rt x (.jump lbl ts args)) := by
  unfold decRefJ
  refine (loadAt_track i32 x 0).toSelf fun _ _ rc => ?_
  refine (op1_track .bool (.cmp .eq i32) [rc, imm 32 1]).toSelf fun _ _ is1 => ?_
  refine LMSelfTrack.bind_expr
    ((call0_track "lcnf_dec_ref_cold" [i64, i64] [rt, x]).toSelf fun _ _ =>
      LMSelfTrack.pure_jump_ge (base := lbl) (Nat.le_refl _) ts args)
    fun ecold _ _ hgc hec => ?_
  refine LMSelfTrack.bind_expr ?_ fun ehot _ _ hgh heh =>
    LMSelfTrack.pure_jnz is1 hgc (fun _ => hec) hgh (fun _ => heh)
  refine (op1_track .bool (.cmp .sgt i32) [rc, imm 32 1]).toSelf fun _ _ gt => ?_
  refine (op1_track i32 (.ofBool 32) [gt]).toSelf fun _ _ b => ?_
  refine (op1_track i32 (.sub i32) [rc, b]).toSelf fun _ _ rc' => ?_
  exact (storeAt_track i32 rc' x 0).toSelf fun _ _ =>
    LMSelfTrack.pure_jump_ge (base := lbl) (Nat.le_refl _) ts args

theorem emitInc_track (x : LArg) (ty : LcTy) (n : Nat) (chk : Bool) :
    CPS0Track (emitInc x ty n chk) := by
  intro cfg base m k₁ k₂ hk; unfold emitInc
  split
  · exact hk m (Nat.le_refl _)
  · split
    · exact incRef_track x n cfg base m k₁ k₂ hk
    · refine isScalarObj_track x cfg base m _ _ fun u₁ hu₁ s => ?_
      refine withJoin_track [] (fun _ _ => hk (u₁ + 1) (by omega)) fun _ _ => ?_
      refine LMSelfTrack.bind_expr
        ((incRef_track x n).toSelf fun _ _ => LMSelfTrack.pure_jump_ge (Nat.le_refl _) [] [])
        fun einc _ _ hgi hei =>
          LMSelfTrack.pure_jnz s (hget := rfl)
            (fun hcfg => optIg_jump_ge hcfg (Nat.le_refl _) [] []) hgi (fun _ => hei)

theorem emitDec1_track (rt x : LArg) (ty : LcTy) (chk : Bool) :
    CPS0Track (emitDec1 rt x ty chk) := by
  intro cfg base m k₁ k₂ hk; unfold emitDec1
  split
  · exact hk m (Nat.le_refl _)
  · split
    · exact withJoin_track [] (fun _ _ => hk (m + 1) (Nat.le_succ _)) fun _ _ =>
        decRefJ_selfTrack rt x [] []
    · refine isScalarObj_track x cfg base m _ _ fun u₁ hu₁ s => ?_
      refine withJoin_track [] (fun _ _ => hk (u₁ + 1) (by omega)) fun _ _ => ?_
      refine LMSelfTrack.bind_expr (decRefJ_selfTrack rt x [] []) fun edec _ _ hgd hed =>
        LMSelfTrack.pure_jnz s (hget := rfl)
          (fun hcfg => optIg_jump_ge hcfg (Nat.le_refl _) [] []) hgd (fun _ => hed)

theorem emitDec_track (rt x : LArg) (ty : LcTy) :
    ∀ (n : Nat) (chk : Bool), CPS0Track (emitDec rt x ty n chk)
  | 0, _ => fun _ _ m _ _ hk => hk m (Nat.le_refl _)
  | n + 1, chk => fun cfg base m k₁ k₂ hk =>
    emitDec1_track rt x ty chk cfg base m _ _ fun u hu =>
      emitDec_track rt x ty n chk cfg base u k₁ k₂ fun v hv => hk v (Nat.le_trans hu hv)

theorem allocObj_track (rt : LArg) (sz hdr : Nat) : CPS1Track (allocObj rt sz hdr) :=
  CPS1Track.bind0 (call1_track "lcnf_alloc" [i64, i64] i64 [rt, imm64 sz]) fun p =>
    storeAt_track i64 (imm64 hdr) p 0

theorem storeFields_track (p : LArg) :
    ∀ (off : Nat) (vs : List LArg), CPS0Track (storeFields p off vs)
  | _, [] => fun _ _ m _ _ hk => hk m (Nat.le_refl _)
  | off, v :: vs => fun cfg base m k₁ k₂ hk =>
    storeAt_track i64 v p off cfg base m _ _ fun u hu =>
      storeFields_track p (off + 8) vs cfg base u k₁ k₂ fun w hw => hk w (Nat.le_trans hu hw)

theorem boxU64_track (rt x : LArg) : CPS1Track (boxU64 rt x) := by
  intro cfg base m k₁ k₂ hk; unfold boxU64
  exact CPS1Track.bind0 (allocObj_track rt 16 _)
    (fun p => storeAt_track i64 x p 8) cfg base m k₁ k₂ hk

theorem boxSmall_track (x : LArg) : CPS1Track (boxSmall x) := by
  intro cfg base m k₁ k₂ hk; unfold boxSmall shl64 or64
  exact CPS1Track.bind (op1_track i64 (.shl i64) [x, imm64 1])
    (fun s => op1_track i64 (.or i64) [s, imm64 1]) cfg base m k₁ k₂ hk

theorem tagBin_track (rt : LArg) (slowFn : Sym) (code resW : Nat) (a b : LArg)
    {fast : LM LExpr → (LArg → LExpr) → LM LExpr}
    (hfast : ∀ cfg lbl u (slow : LM LExpr),
      (∀ s, LMSelfTrack cfg lbl s slow) →
      LMSelfTrack cfg lbl u (fast slow (fun r => .jump lbl [.bits resW] [r]))) :
    CPS1Track (tagBin rt slowFn code resW a b fast) := by
  intro cfg base m k₁ k₂ hk; unfold tagBin and64
  refine (CPS1Track.bind (op1_track i64 (.and i64) [a, b]) fun ab =>
    CPS1Track.bind (isScalarObj_track ab) fun both =>
    withJoin1_track (.bits resW) fun cfg' lbl u _ => ?_) cfg base m k₁ k₂ hk
  have hslow : ∀ s, LMSelfTrack cfg' lbl s
      (call1 slowFn [i64, i64, i64, i64] i64 [rt, imm64 code, a, b] fun r =>
        convW 64 resW r fun r' => pure (.jump lbl [.bits resW] [r'])) :=
    fun _ => (call1_track _ _ _ _).toSelf fun _ _ r =>
      (convW_track 64 resW r).toSelf fun _ _ r' =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) [.bits resW] [r']
  refine LMSelfTrack.bind_expr (hfast cfg' lbl u _ hslow) fun efast _ _ hgf hef => ?_
  refine LMSelfTrack.bind_expr (hslow _) fun eslow _ _ hgs hes =>
    LMSelfTrack.pure_jnz both hgf (fun _ => hef) hgs (fun _ => hes)

theorem uintOfNat_track (rt : LArg) (w : Nat) (a : LArg) : CPS1Track (uintOfNat rt w a) := by
  intro cfg base m k₁ k₂ hk; unfold uintOfNat
  refine (CPS1Track.bind (isScalarObj_track a) fun s =>
    withJoin1_track (.bits w) fun cfg' lbl u _ => ?_) cfg base m k₁ k₂ hk
  refine LMSelfTrack.bind_expr
    ((call1_track "lcnf_nat_slow" [i64, i64, i64, i64] i64
      [rt, imm64 (natOpCode "ofNat"), a, imm64 w]).toSelf fun _ _ r =>
      (convW_track 64 w r).toSelf fun _ _ r' =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) [.bits w] [r'])
    fun esl _ _ hgs hes => ?_
  refine LMSelfTrack.bind_expr
    ((op1_track i64 (.lshr i64) [a, imm64 1]).toSelf fun _ _ x =>
      (convW_track 64 w x).toSelf fun _ _ r =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) [.bits w] [r])
    fun efa _ _ hgf hef =>
      LMSelfTrack.pure_jnz s hgf (fun _ => hef) hgs (fun _ => hes)

theorem uintToNat_track (rt : LArg) (w : Nat) (a : LArg) : CPS1Track (uintToNat rt w a) := by
  intro cfg base m k₁ k₂ hk; unfold uintToNat
  by_cases hw : w < 64
  · simp only [hw, ↓reduceIte]
    exact CPS1Track.bind (convW_track w 64 a) (fun x => boxSmall_track x) cfg base m k₁ k₂ hk
  · simp only [hw, ↓reduceIte]
    refine (CPS1Track.bind (convW_track w 64 a) fun x =>
      withJoin1_track i64 fun _ lbl _ _ => ?_) cfg base m k₁ k₂ hk
    refine LMSelfTrack.bind_expr
      ((call1_track "lcnf_nat_slow" [i64, i64, i64, i64] i64
        [rt, imm64 (natOpCode "toNat"), x, imm64 0]).toSelf fun _ _ r =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) [i64] [r])
      fun esl _ _ hgs hes => ?_
    refine LMSelfTrack.bind_expr
      ((boxSmall_track x).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) [i64] [r])
      fun efa _ _ hgf hef => ?_
    refine (op1_track i64 (.lshr i64) [x, imm64 63]).toSelf fun _ _ top => ?_
    refine (op1_track .bool (.cmp .eq i64) [top, imm64 0]).toSelf fun _ _ ok =>
      LMSelfTrack.pure_jnz ok hgf (fun _ => hef) hgs (fun _ => hes)

theorem add64_track (a b : LArg) : CPS1Track (add64 a b) := op1_track i64 (.add i64) [a, b]
theorem sub64_track (a b : LArg) : CPS1Track (sub64 a b) := op1_track i64 (.sub i64) [a, b]
theorem and64_track (a b : LArg) : CPS1Track (and64 a b) := op1_track i64 (.and i64) [a, b]
theorem or64_track (a b : LArg) : CPS1Track (or64 a b) := op1_track i64 (.or i64) [a, b]
theorem shl64_track (a b : LArg) : CPS1Track (shl64 a b) := op1_track i64 (.shl i64) [a, b]
theorem lshr64_track (a b : LArg) : CPS1Track (lshr64 a b) := op1_track i64 (.lshr i64) [a, b]
theorem cmpOp_track (o : CmpOp) (w : Nat) (a b : LArg) : CPS1Track (cmpOp o w a b) :=
  op1_track .bool (.cmp o (.bits w)) [a, b]

theorem intFitsSmall_track (x : LArg) : CPS1Track (intFitsSmall x) := by
  intro cfg base m k₁ k₂ hk; unfold intFitsSmall
  exact CPS1Track.bind (add64_track x _)
    (fun t => cmpOp_track .ult 64 t _) cfg base m k₁ k₂ hk

private theorem natCmpFast_track (rt : LArg) (op : String) (o : CmpOp) (a b : LArg) :
    CPS1Track (natBin rt op 8 a b
      (fun _ j => cmpOp o 64 a b fun c => boolToU8 c fun r => pure (j r))) := by
  intro cfg base m k₁ k₂ hk; unfold natBin
  exact tagBin_track rt "lcnf_nat_slow" (natOpCode op) 8 a b (fun _ _ _ _ _ =>
    (cmpOp_track o 64 a b).toSelf fun _ _ c =>
      (boolToU8_track c).toSelf fun _ _ r =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r]) cfg base m k₁ k₂ hk

private theorem natDivModFast_track (rt : LArg) (op : String)
    (code : OpCode [i64, i64] [i64]) (a b zVal : LArg) :
    CPS1Track (natBin rt op 64 a b (fun _ j =>
      lshr64 b (imm64 1) fun y => cmpOp .eq 64 y (imm64 0) fun z => do
        let e ← lshr64 a (imm64 1) fun x =>
          LeanLCNF.op1 i64 code [x, y] fun q => boxSmall q fun r => pure (j r)
        pure (.jnz z (j zVal) e))) := by
  intro cfg base m k₁ k₂ hk; unfold natBin
  exact tagBin_track rt "lcnf_nat_slow" (natOpCode op) 64 a b (fun _ lbl _ _ _ =>
    (lshr64_track b (imm64 1)).toSelf fun _ _ y =>
      (cmpOp_track .eq 64 y (imm64 0)).toSelf fun _ _ z =>
        LMSelfTrack.bind_expr
          ((lshr64_track a (imm64 1)).toSelf fun _ _ x =>
            (op1_track i64 code [x, y]).toSelf fun _ _ q =>
              (boxSmall_track q).toSelf fun _ _ r =>
                LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
          fun ee _ _ hge hee =>
            LMSelfTrack.pure_jnz (base := lbl) z (et := .jump lbl [i64] [zVal]) (ef := ee)
              rfl (fun h => optIg_jump_ge h (Nat.le_refl _) _ _) hge (fun _ => hee))
    cfg base m k₁ k₂ hk

section PrimTrack
private def LTrk (cfg : Option (Nat × List LVar × LExpr)) (base m : Nat)
    (e₁ e₂ : LM LExpr) : Prop := True → LMTrack cfg base m e₁ e₂
private theorem LTrk.mk {cfg base m e₁ e₂} (h : LMTrack cfg base m e₁ e₂) :
    LTrk cfg base m e₁ e₂ := fun _ => h
private theorem LTrk.out {cfg base m e₁ e₂} (h : LTrk cfg base m e₁ e₂) :
    LMTrack cfg base m e₁ e₂ := h trivial
private theorem LTrk.lf {cfg base m} {msg : String} {y : LM LExpr} :
    LTrk cfg base m (LeanLCNF.lfail msg) y := fun _ => LMTrack.lfail msg y
private theorem eqLTrk {α : Type} [DecidableEq α]
    (cfg : Option (Nat × List LVar × LExpr)) (base m : Nat) (f₁ f₂ : α → LM LExpr) (x s : α)
    (ht : LTrk cfg base m (f₁ s) (f₂ s)) (he : x ≠ s → LTrk cfg base m (f₁ x) (f₂ x)) :
    LTrk cfg base m (f₁ x) (f₂ x) :=
  if h : x = s then h ▸ ht else he h
private theorem dite_step_eq {P : Prop} [Decidable P] {α : Type} {a : P → α} {b : ¬ P → α}
    {r : α} (h : ¬ P) (hb : ∀ h', b h' = r) : dite P a b = r :=
  (dite_eq_right h).trans (hb h)
private theorem dite_dead_fl {α : Type} {f : String → List LArg → α} {x y : String}
    {bs : List LArg} {b : ¬ (x = y) → α} (hb : ∀ h', b h' = f x bs) :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f y bs) h else b h) = f x bs :=
  if h : x = y then by subst h; exact dite_eq_left rfl else (dite_eq_right h).trans (hb h)
private theorem dite_fa {α : Type} {f : String → LArg → α} {x y : String} {a : LArg} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f y a) h else f x a) = f x a :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_hd {α : Type} {f : List String → α} {x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (y :: tl)) h else f (x :: tl)) =
      f (x :: tl) := if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_hd2 {α : Type} {f : List String → α} {a x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (a :: y :: tl)) h
     else f (a :: x :: tl)) = f (a :: x :: tl) :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_hd3 {α : Type} {f : List String → α} {a b x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (a :: b :: y :: tl)) h
     else f (a :: b :: x :: tl)) = f (a :: b :: x :: tl) :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_f2 {α : Type} {f : String → String → α} {x y b : String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f y b) h else f x b) = f x b :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_f2r {α : Type} {f : String → String → α} {a x y : String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f a y) h else f a x) = f a x :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
local macro "prim_fl " m:ident : tactic =>
  `(tactic| (unfold $m; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
             repeat (first | refine dite_step_eq ‹_› fun _ => ?_ | refine dite_dead_fl fun _ => ?_)
             rfl))
local macro "prim_fl0 " m:ident : tactic =>
  `(tactic| (unfold $m; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
             repeat (refine dite_dead_fl fun _ => ?_)
             rfl))

theorem natPrim_track (rt : LArg) (op : String) (as : List LArg) :
    CPS1Track (natPrim rt op as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  let tr {p : (LArg → LM LExpr) → LM LExpr} (hp : CPS1Track p) : LTrk cfg base m (p k₁) (p k₂) :=
    LTrk.mk (hp cfg base m k₁ k₂ hk)
  have hbad : ∀ {bs}, (∀ {α : Type}
      {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22},
      natPrim.match_1 (fun _ _ => α) op bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        h16 h17 h18 h19 h20 h21 h22 = h22 op bs) →
      LTrk cfg base m (natPrim rt op bs k₁) (natPrim rt op bs k₂) :=
    fun hm => by unfold natPrim; rw [hm]; exact LTrk.lf
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact hbad (by intros; prim_fl0 natPrim.match_1)
  · let g := eqLTrk cfg base m (natPrim rt · [a] k₁) (natPrim rt · [a] k₂) op
    refine g "pred" ?_ fun _ =>
      g "log2" (tr (rtCall1_track rt "lcnf_nat_slow" [imm64 (natOpCode "log2"), a, imm64 1] 64))
        fun _ =>
      g "reprFast" (tr (rtCall1_track rt "lcnf_nat_to_str" [a] 64)) fun _ =>
      hbad (by intros; prim_fl natPrim.match_1)
    dsimp only [natPrim]
    refine tr (CPS1Track.bind (isScalarObj_track a) fun s =>
      withJoin1_track i64 fun _ lbl _ _ => ?_)
    refine LMSelfTrack.bind_expr
      ((rtCall1_track rt "lcnf_nat_slow" _ 64).toSelf fun _ _ r =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
      fun esl _ _ hgs hes => ?_
    refine LMSelfTrack.bind_expr ?_ fun efa _ _ hgf hef =>
      LMSelfTrack.pure_jnz s hgf (fun _ => hef) hgs (fun _ => hes)
    exact (cmpOp_track .eq 64 a (imm64 1)).toSelf fun _ _ z =>
      LMSelfTrack.bind_expr
        ((sub64_track a (imm64 2)).toSelf fun _ _ r =>
          LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
        fun esub _ _ hgsub hesub =>
          LMSelfTrack.pure_jnz (base := lbl) z (et := .jump lbl [i64] [imm64 1]) (ef := esub)
            rfl (fun h => optIg_jump_ge h (Nat.le_refl _) _ _) hgsub (fun _ => hesub)
  · let g := eqLTrk cfg base m (natPrim rt · [a, b] k₁) (natPrim rt · [a, b] k₂) op
    let cmp s o := tr (natCmpFast_track rt s o a b)
    let call s := tr (rtCall1_track rt "lcnf_nat_slow" [imm64 (natOpCode s), a, b] 64)
    refine g "add" ?_ fun _ => g "sub" ?_ fun _ => g "mul" ?_ fun _ =>
      g "div" (tr (natDivModFast_track rt "div" (.udiv 64) a b (imm64 1))) fun _ =>
      g "mod" (tr (natDivModFast_track rt "mod" (.urem 64) a b a)) fun _ =>
      g "decEq" (cmp "decEq" .eq) fun _ => g "beq" (cmp "decEq" .eq) fun _ =>
      g "decLt" (cmp "decLt" .ult) fun _ => g "blt" (cmp "decLt" .ult) fun _ =>
      g "decLe" (cmp "decLe" .ule) fun _ => g "ble" (cmp "decLe" .ule) fun _ =>
      g "shiftRight" ?_ fun _ => g "land" ?_ fun _ => g "lor" ?_ fun _ => g "xor" ?_ fun _ =>
      g "shiftLeft" ?_ fun _ => g "pow" (call "pow") fun _ => g "gcd" (call "gcd") fun _ =>
      hbad (by intros; prim_fl natPrim.match_1)
    all_goals dsimp only [natPrim, natBin]
    · refine tr (tagBin_track rt "lcnf_nat_slow" _ 64 a b fun _ lbl _ _ hslow => ?_)
      exact (sub64_track a (imm64 1)).toSelf fun _ _ s => (add64_track s b).toSelf fun _ _ r =>
        (cmpOp_track .ult 64 r b).toSelf fun _ _ ovf =>
          LMSelfTrack.bind_expr (hslow _) fun esl _ _ hgs hes =>
            LMSelfTrack.pure_jnz (base := lbl) ovf (et := esl) (ef := .jump lbl [i64] [r])
              hgs (fun _ => hes) rfl fun h => optIg_jump_ge h (Nat.le_refl _) _ _
    · refine tr (tagBin_track rt "lcnf_nat_slow" _ 64 a b fun _ lbl _ _ _ => ?_)
      exact (cmpOp_track .ult 64 a b).toSelf fun _ _ lt =>
        LMSelfTrack.bind_expr
          ((sub64_track a b).toSelf fun _ _ d => (add64_track d (imm64 1)).toSelf fun _ _ r =>
            LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
          fun ee _ _ hge hee =>
            LMSelfTrack.pure_jnz (base := lbl) lt (et := .jump lbl [i64] [imm64 1]) (ef := ee)
              rfl (fun h => optIg_jump_ge h (Nat.le_refl _) _ _) hge (fun _ => hee)
    · refine tr (tagBin_track rt "lcnf_nat_slow" _ 64 a b fun _ lbl _ _ hslow => ?_)
      exact (lshr64_track a (imm64 1)).toSelf fun _ _ x =>
        (lshr64_track b (imm64 1)).toSelf fun _ _ y =>
        op2_selfTrack i64 i64 (.umulw 64) [x, y] fun _ _ lo hi =>
          (lshr64_track lo (imm64 63)).toSelf fun _ _ top =>
            (or64_track hi top).toSelf fun _ _ bad =>
            (cmpOp_track .ne 64 bad (imm64 0)).toSelf fun _ _ ovf =>
              LMSelfTrack.bind_expr
                ((boxSmall_track lo).toSelf fun _ _ r =>
                  LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
                fun ee _ _ hge hee =>
                  LMSelfTrack.bind_expr (hslow _) fun esl _ _ hgs hes =>
                    LMSelfTrack.pure_jnz ovf hgs (fun _ => hes) hge (fun _ => hee)
    · refine tr (tagBin_track rt "lcnf_nat_slow" _ 64 a b fun _ lbl _ _ _ => ?_)
      exact (lshr64_track b (imm64 1)).toSelf fun _ _ y =>
        (cmpOp_track .ult 64 y (imm64 63)).toSelf fun _ _ ok =>
        LMSelfTrack.bind_expr
          ((add64_track y (imm64 1)).toSelf fun _ _ y1 => (lshr64_track a y1).toSelf fun _ _ x =>
            (boxSmall_track x).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
          fun ee _ _ hge hee =>
            LMSelfTrack.pure_jnz (base := lbl) ok (et := ee) (ef := .jump lbl [i64] [imm64 1])
              hge (fun _ => hee) rfl fun h => optIg_jump_ge h (Nat.le_refl _) _ _
    · exact tr (tagBin_track rt "lcnf_nat_slow" _ 64 a b fun _ _ _ _ _ =>
        (and64_track a b).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
    · exact tr (tagBin_track rt "lcnf_nat_slow" _ 64 a b fun _ _ _ _ _ =>
        (or64_track a b).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
    · exact tr (tagBin_track rt "lcnf_nat_slow" _ 64 a b fun _ _ _ _ _ =>
        (op1_track i64 (.xor i64) [a, b]).toSelf fun _ _ x =>
          (or64_track x (imm64 1)).toSelf fun _ _ r =>
            LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
    · refine tr (tagBin_track rt "lcnf_nat_slow" _ 64 a b fun cfg' lbl _ _ hslow => ?_)
      refine (lshr64_track b (imm64 1)).toSelf fun _ _ y =>
        (cmpOp_track .ult 64 y (imm64 63)).toSelf fun _ _ ok =>
        LMSelfTrack.bind_expr ?_ fun esh _ _ hgsh hesh =>
          LMSelfTrack.bind_expr (hslow _) fun esl _ _ hgs hes =>
            LMSelfTrack.pure_jnz ok hgsh (fun _ => hesh) hgs (fun _ => hes)
      exact (lshr64_track a (imm64 1)).toSelf fun _ _ x => (shl64_track x y).toSelf fun _ _ z =>
        (lshr64_track z y).toSelf fun _ _ x' => (cmpOp_track .eq 64 x' x).toSelf fun _ _ ok1 =>
        (lshr64_track z (imm64 63)).toSelf fun _ _ top =>
        (cmpOp_track .eq 64 top (imm64 0)).toSelf fun _ _ ok2 =>
        LMSelfTrack.bind_expr
          ((boxSmall_track z).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
          fun ebx _ _ hgbx hebx =>
        LMSelfTrack.bind_expr (hslow _) fun es1 _ _ hgs1 hes1 =>
        LMSelfTrack.bind_expr (hslow _) fun es2 _ _ hgs2 hes2 =>
          LMSelfTrack.pure_jnz ok1 (et := .jnz ok2 ebx es1) (ef := es2)
            (by simp [lExprBindersGe, hgbx, hgs1])
            (fun _ => by
              cases cfg' with
              | none => rfl
              | some _ => dsimp only [optIg, inlineGroupLExpr] at hebx hes1 ⊢; rw [hebx, hes1])
            hgs2 (fun _ => hes2)
  · exact hbad (by intros; prim_fl0 natPrim.match_1)

private theorem uintDivMod_track (w : Nat) (code : OpCode [.bits w, .bits w] [.bits w])
    (a b zVal : LArg) :
    CPS1Track (fun k => withJoin1 (.bits w) k fun j => do
      let e ← LeanLCNF.op1 (.bits w) code [a, b] fun q => pure (j q)
      cmpOp .eq w b (imm w 0) fun z => pure (.jnz z (j zVal) e)) :=
  withJoin1_track (.bits w) fun _ lbl _ _ =>
    LMSelfTrack.bind_expr
      ((op1_track (.bits w) code [a, b]).toSelf fun _ _ q =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [q])
      fun ee _ _ hge hee =>
        (cmpOp_track .eq w b (imm w 0)).toSelf fun _ _ z =>
          LMSelfTrack.pure_jnz (base := lbl) z (et := .jump lbl [.bits w] [zVal]) (ef := ee)
            rfl (fun h => optIg_jump_ge h (Nat.le_refl _) _ _) hge (fun _ => hee)

theorem uintPrim_track (rt : LArg) (w : Nat) (op : String) (as : List LArg) :
    CPS1Track (uintPrim rt w op as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  let tr {p : (LArg → LM LExpr) → LM LExpr} (hp : CPS1Track p) : LTrk cfg base m (p k₁) (p k₂) :=
    LTrk.mk (hp cfg base m k₁ k₂ hk)
  have hbad : ∀ {bs}, (∀ {α : Type}
      {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
       h24 h25 h26 h27 h28 h29 h30 h31 h32},
      uintPrim.match_1 (fun _ _ => α) op bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 = h32 op bs) →
      LTrk cfg base m (uintPrim rt w op bs k₁) (uintPrim rt w op bs k₂) :=
    fun hm => by unfold uintPrim; rw [hm]; exact LTrk.lf
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact hbad (by intros; prim_fl0 uintPrim.match_1)
  · let g := eqLTrk cfg base m (uintPrim rt w · [a] k₁) (uintPrim rt w · [a] k₂) op
    exact g "complement" (tr (op1_track (.bits w) (.not (.bits w)) [a])) fun _ =>
      g "neg" (tr (op1_track (.bits w) (.neg (.bits w)) [a])) fun _ =>
      g "ofNat" (tr (uintOfNat_track rt w a)) fun _ =>
      g "ofNatLT" (tr (uintOfNat_track rt w a)) fun _ =>
      g "ofBitVec" (tr (CPS1Track.bind0 (uintOfNat_track rt w a) fun _ =>
        emitDec1_track rt a .tobject true)) fun _ =>
      g "toNat" (tr (uintToNat_track rt w a)) fun _ =>
      g "toBitVec" (tr (uintToNat_track rt w a)) fun _ =>
      g "repr" (LTrk.mk ((CPS1Track.bind (uintToNat_track rt w a) fun n =>
        rtCall1_track rt "lcnf_nat_to_str" [n] 64) cfg base m k₁ k₂ hk)) fun _ =>
      g "toUInt8" (tr (convW_track w 8 a)) fun _ =>
      g "toUInt16" (tr (convW_track w 16 a)) fun _ =>
      g "toUInt32" (tr (convW_track w 32 a)) fun _ =>
      g "toUInt64" (tr (convW_track w 64 a)) fun _ =>
      g "toUSize" (tr (convW_track w 64 a)) fun _ =>
      g "toFloat" (LTrk.mk ((CPS1Track.bind (convW_track w 64 a) fun x =>
        rtCall1_track rt "lcnf_float_un" [imm64 15, x] 64) cfg base m k₁ k₂ hk)) fun _ =>
      hbad (by intros; prim_fl uintPrim.match_1)
  · let g := eqLTrk cfg base m (uintPrim rt w · [a, b] k₁) (uintPrim rt w · [a, b] k₂) op
    let bop (c : OpCode [.bits w, .bits w] [.bits w]) := tr (op1_track (.bits w) c [a, b])
    let sh (c : OpCode [.bits w, .bits w] [.bits w]) :=
      LTrk.mk ((CPS1Track.bind (op1_track (.bits w) (.and (.bits w)) [b, imm w (w - 1)])
        fun s => op1_track (.bits w) c [a, s]) cfg base m k₁ k₂ hk)
    let cmp (o : CmpOp) :=
      LTrk.mk ((CPS1Track.bind (cmpOp_track o w a b) boolToU8_track) cfg base m k₁ k₂ hk)
    exact g "add" (bop (.add _)) fun _ => g "sub" (bop (.sub _)) fun _ =>
      g "mul" (bop (.mul _)) fun _ => g "land" (bop (.and _)) fun _ =>
      g "lor" (bop (.or _)) fun _ => g "xor" (bop (.xor _)) fun _ =>
      g "shiftLeft" (sh (.shl _)) fun _ => g "shiftRight" (sh (.lshr _)) fun _ =>
      g "div" (tr (uintDivMod_track w (.udiv w) a b (imm w 0))) fun _ =>
      g "mod" (tr (uintDivMod_track w (.urem w) a b a)) fun _ =>
      g "decEq" (cmp .eq) fun _ => g "beq" (cmp .eq) fun _ =>
      g "decLt" (cmp .ult) fun _ => g "blt" (cmp .ult) fun _ =>
      g "decLe" (cmp .ule) fun _ => g "ble" (cmp .ule) fun _ =>
      g "ofNatLT" (tr (uintOfNat_track rt w a)) fun _ =>
      hbad (by intros; prim_fl uintPrim.match_1)
  · exact hbad (by intros; prim_fl0 uintPrim.match_1)

theorem arrayPrim_track (rt : LArg) (op : String) (as : List LArg) :
    CPS1Track (arrayPrim rt op as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  have hbad : ∀ {bs}, (∀ {α : Type}
      {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23},
      arrayPrim.match_1 (fun _ _ => α) op bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        h16 h17 h18 h19 h20 h21 h22 h23 = h23 op bs) →
      LTrk cfg base m (arrayPrim rt op bs k₁) (arrayPrim rt op bs k₂) :=
    fun hm => by unfold arrayPrim; rw [hm]; exact LTrk.lf
  rcases as with _ | ⟨u, _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
  · exact hbad (by intros; prim_fl0 arrayPrim.match_1)
  · let g := eqLTrk cfg base m (arrayPrim rt · [u] k₁) (arrayPrim rt · [u] k₂) op
    exact g "empty" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      hbad (by intros; prim_fl arrayPrim.match_1)
  · let g := eqLTrk cfg base m (arrayPrim rt · [u, a] k₁) (arrayPrim rt · [u, a] k₂) op
    refine g "mkEmpty" ?_ fun _ => g "emptyWithCapacity" ?_ fun _ => g "mk" ?_ fun _ =>
      g "toList" ?_ fun _ => g "size" ?_ fun _ => g "usize" ?_ fun _ => g "pop" ?_ fun _ =>
      hbad (by intros; prim_fl arrayPrim.match_1)
    all_goals dsimp only [arrayPrim]
    all_goals first
      | exact LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)
      | exact LTrk.mk ((CPS1Track.bind (loadAt_track i64 a 8) boxSmall_track) cfg base m k₁ k₂ hk)
      | exact LTrk.mk (loadAt_track i64 a 8 cfg base m k₁ k₂ hk)
  · let g := eqLTrk cfg base m (arrayPrim rt · [u, a, b] k₁) (arrayPrim rt · [u, a, b] k₂) op
    exact g "push" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      g "replicate" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
        hbad (by intros; prim_fl arrayPrim.match_1)
  · let g := eqLTrk cfg base m (arrayPrim rt · [u, a, b, c] k₁) (arrayPrim rt · [u, a, b, c] k₂) op
    refine g "get!Internal" ?_ fun _ => g "get!InternalBorrowed" ?_ fun _ =>
      g "getInternal" ?_ fun _ => g "getInternalBorrowed" ?_ fun _ =>
      g "uget" ?_ fun _ => g "ugetBorrowed" ?_ fun _ => g "set!" ?_ fun _ =>
      g "swapIfInBounds" ?_ fun _ => g "propagateMark" ?_ fun _ =>
      hbad (by intros; prim_fl arrayPrim.match_1)
    all_goals dsimp only [arrayPrim]
    all_goals first
      | exact LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)
      | exact LTrk.mk (CPS1Track.pure c cfg base m k₁ k₂ hk)
  · let g := eqLTrk cfg base m
      (arrayPrim rt · [u, a, b, c, d] k₁) (arrayPrim rt · [u, a, b, c, d] k₂) op
    exact g "set" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      g "uset" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
        hbad (by intros; prim_fl arrayPrim.match_1)
  · let g := eqLTrk cfg base m
      (arrayPrim rt · [u, a, b, c, d, e] k₁) (arrayPrim rt · [u, a, b, c, d, e] k₂) op
    exact g "swap" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      hbad (by intros; prim_fl arrayPrim.match_1)
  · exact hbad (by intros; prim_fl0 arrayPrim.match_1)

private theorem runExtPrim_track (rt : LArg) (parts : List String) (as : List LArg) :
    CPS1Track (runExtPrim rt parts as) := by
  intro cfg base m k₁ k₂ hk; unfold runExtPrim
  cases extPrimSpec? parts as.length with
  | none => exact LMTrack.lfail _ _
  | some act =>
    cases act with
    | rtCall fn specs rw =>
      exact rtCall1_track rt fn (specs.map (evalExtArgSpec as)) rw cfg base m k₁ k₂ hk
    | rtSpill0Call sidx fn specs rw =>
      let sarg := as.getD sidx (imm64 0)
      refine convW_track (argBitsWidth sarg) 64 sarg cfg base m _ _ fun u₁ hu₁ s64 => ?_
      refine storeAt_track i64 s64 rt 0 cfg base u₁ _ _ fun u₂ hu₂ => ?_
      exact rtCall1_track rt fn (specs.map (evalExtArgSpec as)) rw cfg base u₂ k₁ k₂
        fun u₃ hu₃ r => hk u₃ (Nat.le_trans hu₁ (Nat.le_trans hu₂ hu₃)) r
    | constImm w v =>
      exact hk m (Nat.le_refl _) (imm w v)

theorem stringPrim_track (rt : LArg) (parts : List String) (as : List LArg) :
    CPS1Track (stringPrim rt parts as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  have hx {bs} : LTrk cfg base m (runExtPrim rt ("String" :: parts) bs k₁)
      (runExtPrim rt ("String" :: parts) bs k₂) :=
    LTrk.mk (runExtPrim_track rt _ bs cfg base m k₁ k₂ hk)
  rcases as with _ | ⟨s, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩
  · exact hx
  · let g := eqLTrk cfg base m (stringPrim rt · [s] k₁) (stringPrim rt · [s] k₂) parts
    refine g ["length"] ?_ fun h1 => g ["Internal", "length"] ?_ fun h2 =>
      g ["utf8ByteSize"] ?_ fun h3 => g ["toListImpl"] ?_ fun h4 => g ["data"] ?_ fun h5 =>
      g ["ofList"] ?_ fun h6 => g ["mk"] ?_ fun h7 => ?_
    rotate_right 1
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8} :
          stringPrim.match_1 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 = f8 parts := by
        unfold stringPrim.match_1
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h3 h4 h5 h6 h7
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h2
          by_cases hp0 : p0 = "Internal"
          · subst hp0; simp only [true_and] at h2
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd]
        · simp only [dite_hd, dite_hd2]
      unfold stringPrim; dsimp only; rw [hm, hm]; exact hx
    all_goals dsimp only [stringPrim]
    all_goals first
      | exact LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)
      | exact LTrk.mk ((CPS1Track.bind (loadAt_track i64 s 24) boxSmall_track) cfg base m k₁ k₂ hk)
      | exact LTrk.mk ((CPS1Track.bind (loadAt_track i64 s 8) fun n =>
          CPS1Track.bind (op1_track i64 (.sub i64) [n, imm64 1]) boxSmall_track)
          cfg base m k₁ k₂ hk)
  · let g := eqLTrk cfg base m (stringPrim rt · [s, a] k₁) (stringPrim rt · [s, a] k₂) parts
    refine g ["push"] ?_ fun h1 => g ["propagateMark"] ?_ fun h2 => g ["append"] ?_ fun h3 =>
      g ["Internal", "append"] ?_ fun h4 => g ["decEq"] ?_ fun h5 =>
      g ["decidableLT"] ?_ fun h6 => g ["compare"] ?_ fun h7 =>
      g ["Pos", "Raw", "get"] ?_ fun h8 => g ["Pos", "Raw", "get!"] ?_ fun h9 =>
      g ["get"] ?_ fun h10 => g ["get!"] ?_ fun h11 => g ["Internal", "get"] ?_ fun h12 =>
      g ["Pos", "Raw", "next"] ?_ fun h13 => g ["next"] ?_ fun h14 =>
      g ["Internal", "next"] ?_ fun h15 => g ["Pos", "Raw", "atEnd"] ?_ fun h16 =>
      g ["atEnd"] ?_ fun h17 => g ["Internal", "atEnd"] ?_ fun h18 =>
      g ["Pos", "Raw", "isValid"] ?_ fun h19 => ?_
    rotate_right 1
    · have hm {α : Type}
          {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20} :
          stringPrim.match_3 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
            f16 f17 f18 f19 f20 = f20 parts := by
        unfold stringPrim.match_3
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h2 h3 h5 h6 h7 h10 h11 h14 h17
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h4 h12 h15 h18
          by_cases hp0 : p0 = "Internal"
          · subst hp0; simp only [true_and] at h4 h12 h15 h18
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h8 h9 h13 h16 h19
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h8 h9 h13 h16 h19
            by_cases hp1 : p1 = "Raw"
            · subst hp1; simp only [true_and] at h8 h9 h13 h16 h19
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [dite_hd, dite_hd2, dite_hd3]
      unfold stringPrim; dsimp only; rw [hm, hm]; exact hx
    all_goals dsimp only [stringPrim]
    all_goals first
      | exact LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)
      | exact LTrk.mk (CPS1Track.pure a cfg base m k₁ k₂ hk)
  · let g := eqLTrk cfg base m (stringPrim rt · [s, a, b] k₁) (stringPrim rt · [s, a, b] k₂) parts
    refine g ["Pos", "Raw", "get'"] ?_ fun h1 => g ["get'"] ?_ fun h2 =>
      g ["decodeChar"] ?_ fun h3 => g ["Pos", "Raw", "next'"] ?_ fun h4 =>
      g ["Pos", "next"] ?_ fun h5 => g ["Pos", "Raw", "extract"] ?_ fun h6 =>
      g ["extract"] ?_ fun h7 => g ["Internal", "extract"] ?_ fun h8 =>
      g ["getUTF8Byte"] ?_ fun h9 => g ["getUtf8Byte"] ?_ fun h10 =>
      g ["Internal", "getUTF8Byte"] ?_ fun h11 => ?_
    rotate_right 1
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12} :
          stringPrim.match_5 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 =
            f12 parts := by
        unfold stringPrim.match_5
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h2 h3 h7 h9 h10
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h5 h8 h11
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h5
            simp only [*, dite_false, dite_true, String.reduceEq, dite_hd2]
          · by_cases hp0' : p0 = "Internal"
            · subst hp0'; simp only [true_and] at h8 h11
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h4 h6
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h1 h4 h6
            by_cases hp1 : p1 = "Raw"
            · subst hp1; simp only [true_and] at h1 h4 h6
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_true, String.reduceEq, dite_hd2]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [dite_hd, dite_hd2, dite_hd3]
      unfold stringPrim; dsimp only; rw [hm, hm]; exact hx
    all_goals exact LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)
  · exact hx

theorem byteArrayPrim_track (rt : LArg) (op : String) (as : List LArg) :
    CPS1Track (byteArrayPrim rt op as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  have hbad : ∀ {bs}, (∀ {α : Type}
      {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22},
      byteArrayPrim.match_1 (fun _ _ => α) op bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        h15 h16 h17 h18 h19 h20 h21 h22 = h22 op bs) →
      LTrk cfg base m (byteArrayPrim rt op bs k₁) (byteArrayPrim rt op bs k₂) :=
    fun hm => by unfold byteArrayPrim; rw [hm]; exact LTrk.lf
  have hx {o bs} : LTrk cfg base m (runExtPrim rt ["ByteArray", o] bs k₁)
      (runExtPrim rt ["ByteArray", o] bs k₂) :=
    LTrk.mk (runExtPrim_track rt _ bs cfg base m k₁ k₂ hk)
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
  · let g := eqLTrk cfg base m (byteArrayPrim rt · [] k₁) (byteArrayPrim rt · [] k₂) op
    exact g "empty" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      hbad (by intros; prim_fl byteArrayPrim.match_1)
  · let g := eqLTrk cfg base m (byteArrayPrim rt · [a] k₁) (byteArrayPrim rt · [a] k₂) op
    refine g "emptyWithCapacity" ?_ fun _ => g "mk" ?_ fun _ => g "data" ?_ fun _ =>
      g "size" ?_ fun _ => g "usize" ?_ fun _ => g "hash" hx fun _ => g "validateUTF8" hx fun _ =>
      hbad (by intros; prim_fl byteArrayPrim.match_1)
    all_goals dsimp only [byteArrayPrim]
    all_goals first
      | exact LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)
      | exact LTrk.mk ((CPS1Track.bind (loadAt_track i64 a 8) boxSmall_track) cfg base m k₁ k₂ hk)
      | exact LTrk.mk (loadAt_track i64 a 8 cfg base m k₁ k₂ hk)
  · let g := eqLTrk cfg base m (byteArrayPrim rt · [a, b] k₁) (byteArrayPrim rt · [a, b] k₂) op
    refine g "push" ?_ fun _ => g "get!" ?_ fun _ => g "beq" ?_ fun _ => g "decEq" ?_ fun _ =>
      g "decidableLT" ?_ fun _ => g "compare" ?_ fun _ => g "propagateMark" ?_ fun _ =>
      hbad (by intros; prim_fl byteArrayPrim.match_1)
    all_goals dsimp only [byteArrayPrim]
    all_goals first
      | exact LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)
      | exact LTrk.mk (CPS1Track.pure b cfg base m k₁ k₂ hk)
  · let g := eqLTrk cfg base m
      (byteArrayPrim rt · [a, b, c] k₁) (byteArrayPrim rt · [a, b, c] k₂) op
    exact g "get" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      g "uget" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      g "set!" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
        hbad (by intros; prim_fl byteArrayPrim.match_1)
  · let g := eqLTrk cfg base m
      (byteArrayPrim rt · [a, b, c, d] k₁) (byteArrayPrim rt · [a, b, c, d] k₂) op
    exact g "set" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      g "uset" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
        hbad (by intros; prim_fl byteArrayPrim.match_1)
  · exact hbad (by intros; prim_fl0 byteArrayPrim.match_1)
  · let g := eqLTrk cfg base m
      (byteArrayPrim rt · [a, b, c, d, e, f] k₁) (byteArrayPrim rt · [a, b, c, d, e, f] k₂) op
    exact g "copySlice" hx fun _ => hbad (by intros; prim_fl byteArrayPrim.match_1)
  · exact hbad (by intros; prim_fl0 byteArrayPrim.match_1)

theorem floatPrim_track (rt : LArg) (op : String) (as : List LArg) :
    CPS1Track (floatPrim rt op as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · have hm {α : Type} {h1 h2 h3 h4 h5 h6 h7 h8} :
        floatPrim.match_3 (fun _ _ => α) op [] h1 h2 h3 h4 h5 h6 h7 h8 = h8 op [] := by
      prim_fl0 floatPrim.match_3
    unfold floatPrim; rw [hm]; exact LTrk.lf
  · let g := eqLTrk cfg base m (floatPrim rt · [a] k₁) (floatPrim rt · [a] k₂) op
    refine g "toBits" (LTrk.mk (CPS1Track.pure a cfg base m k₁ k₂ hk)) fun _ =>
      g "ofBits" (LTrk.mk (CPS1Track.pure a cfg base m k₁ k₂ hk)) fun _ =>
      g "toModel" (LTrk.mk (CPS1Track.pure a cfg base m k₁ k₂ hk)) fun _ =>
      g "ofModel" (LTrk.mk (CPS1Track.pure a cfg base m k₁ k₂ hk)) fun _ => ?_
    have hm {α : Type} {h1 h2 h3 h4 h5 h6 h7 h8} :
        floatPrim.match_3 (fun _ _ => α) op [a] h1 h2 h3 h4 h5 h6 h7 h8 = h7 op a := by
      unfold floatPrim.match_3
      dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
      simp only [*, dite_false, dite_fa]
    unfold floatPrim; rw [hm, hm]
    cases floatUnCode op with
    | none => exact LTrk.lf
    | some _ => exact LTrk.mk (rtCall1_track rt _ _ _ cfg base m k₁ k₂ hk)
  · have hm {α : Type} {h1 h2 h3 h4 h5 h6 h7 h8} :
        floatPrim.match_3 (fun _ _ => α) op [a, b] h1 h2 h3 h4 h5 h6 h7 h8 = h6 op a b := by
      unfold floatPrim.match_3
      dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
      have hd {f : String → LArg → LArg → α} {x y : String} :
          (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f y a b) h else f x a b) =
            f x a b :=
        if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
      simp only [hd]
    unfold floatPrim; rw [hm, hm]
    cases floatBinCode op with
    | none => exact LTrk.lf
    | some _ => exact LTrk.mk (rtCall1_track rt _ _ _ cfg base m k₁ k₂ hk)
  · let g := eqLTrk cfg base m (floatPrim rt · [a, b, c] k₁) (floatPrim rt · [a, b, c] k₂) op
    refine g "ofScientific" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ => ?_
    have hm {α : Type} {h1 h2 h3 h4 h5 h6 h7 h8} :
        floatPrim.match_3 (fun _ _ => α) op [a, b, c] h1 h2 h3 h4 h5 h6 h7 h8 =
          h8 op [a, b, c] := by prim_fl floatPrim.match_3
    unfold floatPrim; rw [hm]; exact LTrk.lf
  · have hm {α : Type} {h1 h2 h3 h4 h5 h6 h7 h8} :
        floatPrim.match_3 (fun _ _ => α) op (a :: b :: c :: d :: rest) h1 h2 h3 h4 h5 h6 h7 h8 =
          h8 op (a :: b :: c :: d :: rest) := by
      prim_fl0 floatPrim.match_3
    unfold floatPrim; rw [hm]; exact LTrk.lf

theorem charPrim_track (rt : LArg) (op : String) (as : List LArg) :
    CPS1Track (charPrim rt op as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · have hm {α : Type} {h1 h2 h3 h4} :
        charPrim.match_1 (fun _ _ => α) op [] h1 h2 h3 h4 = h4 op [] := by
      prim_fl0 charPrim.match_1
    unfold charPrim; rw [hm]; exact LTrk.lf
  · let g := eqLTrk cfg base m (charPrim rt · [a] k₁) (charPrim rt · [a] k₂) op
    refine g "ofNat" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ =>
      g "utf8Size" (LTrk.mk (rtCall1_track _ _ _ _ cfg base m k₁ k₂ hk)) fun _ => ?_
    have hm {α : Type} {h1 h2 h3 h4} :
        charPrim.match_1 (fun _ _ => α) op [a] h1 h2 h3 h4 = h4 op [a] := by
      prim_fl charPrim.match_1
    unfold charPrim; rw [hm]; exact LTrk.lf
  · let g := eqLTrk cfg base m (charPrim rt · [a, b] k₁) (charPrim rt · [a, b] k₂) op
    refine g "ofNatAux" (LTrk.mk ((CPS1Track.bind (uintPrim_track rt 64 "ofNat" [a]) fun r =>
      convW_track 64 32 r) cfg base m k₁ k₂ hk)) fun _ => ?_
    have hm {α : Type} {h1 h2 h3 h4} :
        charPrim.match_1 (fun _ _ => α) op [a, b] h1 h2 h3 h4 = h4 op [a, b] := by
      prim_fl charPrim.match_1
    unfold charPrim; rw [hm]; exact LTrk.lf
  · have hm {α : Type} {h1 h2 h3 h4} :
        charPrim.match_1 (fun _ _ => α) op (a :: b :: c :: rest) h1 h2 h3 h4 =
          h4 op (a :: b :: c :: rest) := by
      prim_fl0 charPrim.match_1
    unfold charPrim; rw [hm]; exact LTrk.lf

private theorem intNatLike_track (rt : LArg) (op : String) (a : LArg) :
    CPS1Track (fun k => isScalarObj a fun s => withJoin1 i64 k fun j => do
      let slow : LM LExpr := intCall rt op a (imm64 1) 64 fun r => pure (j r)
      let fast ← lshr64 a (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok => do
        pure (.jnz ok (j a) (← slow))
      pure (.jnz s fast (← slow))) :=
  CPS1Track.bind (isScalarObj_track a) fun s =>
    withJoin1_track i64 fun _ lbl _ _ =>
      have hslow : ∀ u, LMSelfTrack _ lbl u
          (intCall rt op a (imm64 1) 64 fun r => pure (.jump lbl [i64] [r])) :=
        fun _ => (rtCall1_track _ _ _ _).toSelf fun _ _ r =>
          LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r]
      LMSelfTrack.bind_expr
        ((lshr64_track a _).toSelf fun _ _ top =>
          (cmpOp_track .eq 64 top _).toSelf fun _ _ ok =>
            LMSelfTrack.bind_expr (hslow _) fun esl2 _ _ hgs2 hes2 =>
              LMSelfTrack.pure_jnz (base := lbl) ok (et := .jump lbl [i64] [a]) (ef := esl2)
                rfl (fun h => optIg_jump_ge h (Nat.le_refl _) _ _) hgs2 (fun _ => hes2))
        fun efa _ _ hgf hef =>
          LMSelfTrack.bind_expr (hslow _) fun esl _ _ hgs hes =>
            LMSelfTrack.pure_jnz (et := efa) (ef := esl) s hgf (fun _ => hef) hgs (fun _ => hes)

private theorem intAddSub_track (rt : LArg) (op : String)
    (code : OpCode [i64, i64] [i64]) (a b : LArg) :
    CPS1Track (tagBin rt "lcnf_int_op" (intOpCode op) 64 a b (fun slow j =>
      LeanLCNF.op1 i64 (.ashr i64) [a, imm64 1] fun x =>
      LeanLCNF.op1 i64 (.ashr i64) [b, imm64 1] fun y =>
      LeanLCNF.op1 i64 code [x, y] fun s => intFitsSmall s fun ok => do
        let e ← boxSmall s fun r => pure (j r)
        pure (.jnz ok e (← slow)))) :=
  tagBin_track rt "lcnf_int_op" (intOpCode op) 64 a b fun _ _ _ _ hslow =>
    (op1_track i64 (.ashr i64) [a, imm64 1]).toSelf fun _ _ x =>
      (op1_track i64 (.ashr i64) [b, imm64 1]).toSelf fun _ _ y =>
      (op1_track i64 code [x, y]).toSelf fun _ _ s =>
      (intFitsSmall_track s).toSelf fun _ _ ok =>
        LMSelfTrack.bind_expr
          ((boxSmall_track s).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
          fun ee _ _ hge hee =>
            LMSelfTrack.bind_expr (hslow _) fun esl _ _ hgs hes =>
              LMSelfTrack.pure_jnz (et := ee) (ef := esl) ok hge (fun _ => hee) hgs (fun _ => hes)

private theorem intCmp_track (rt : LArg) (op : String) (o : CmpOp) (a b : LArg) :
    CPS1Track (tagBin rt "lcnf_int_op" (intOpCode op) 8 a b
      (fun _ j => cmpOp o 64 a b fun c => boolToU8 c fun r => pure (j r))) :=
  tagBin_track rt "lcnf_int_op" (intOpCode op) 8 a b fun _ _ _ _ _ =>
    (cmpOp_track o 64 a b).toSelf fun _ _ c =>
      (boolToU8_track c).toSelf fun _ _ r =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r]

theorem intPrim_track (rt : LArg) (op : String) (as : List LArg) :
    CPS1Track (intPrim rt op as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  let tr {p : (LArg → LM LExpr) → LM LExpr} (hp : CPS1Track p) : LTrk cfg base m (p k₁) (p k₂) :=
    LTrk.mk (hp cfg base m k₁ k₂ hk)
  have hbad : ∀ {bs}, (∀ {α : Type}
      {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17},
      intPrim.match_1 (fun _ _ => α) op bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        h16 h17 = h17 op bs) →
      LTrk cfg base m (intPrim rt op bs k₁) (intPrim rt op bs k₂) :=
    fun hm => by unfold intPrim; rw [hm]; exact LTrk.lf
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exact hbad (by intros; prim_fl0 intPrim.match_1)
  · let g := eqLTrk cfg base m (intPrim rt · [a] k₁) (intPrim rt · [a] k₂) op
    exact g "ofNat" (tr (intNatLike_track rt "ofNat" a)) fun _ =>
      g "natAbs" (tr (intNatLike_track rt "natAbs" a)) fun _ =>
      g "negSucc" (tr (rtCall1_track _ _ _ _)) fun _ =>
      g "neg" (tr (rtCall1_track _ _ _ _)) fun _ =>
      g "decNonneg" (tr (rtCall1_track _ _ _ _)) fun _ => hbad (by intros; prim_fl intPrim.match_1)
  · let g := eqLTrk cfg base m (intPrim rt · [a, b] k₁) (intPrim rt · [a, b] k₂) op
    exact g "add" (tr (intAddSub_track rt "add" (.add i64) a b)) fun _ =>
      g "sub" (tr (intAddSub_track rt "sub" (.sub i64) a b)) fun _ =>
      g "decEq" (tr (intCmp_track rt "decEq" .eq a b)) fun _ =>
      g "decLt" (tr (intCmp_track rt "decLt" .slt a b)) fun _ =>
      g "decLe" (tr (intCmp_track rt "decLe" .sle a b)) fun _ =>
      g "mul" (tr (rtCall1_track _ _ _ _)) fun _ => g "ediv" (tr (rtCall1_track _ _ _ _)) fun _ =>
      g "emod" (tr (rtCall1_track _ _ _ _)) fun _ => g "tdiv" (tr (rtCall1_track _ _ _ _)) fun _ =>
      g "tmod" (tr (rtCall1_track _ _ _ _)) fun _ => hbad (by intros; prim_fl intPrim.match_1)
  · let g := eqLTrk cfg base m (intPrim rt · [a, b, c] k₁) (intPrim rt · [a, b, c] k₂) op
    exact g "divExact" (tr (rtCall1_track _ _ _ _)) fun _ =>
      hbad (by intros; prim_fl intPrim.match_1)
  · exact hbad (by intros; prim_fl0 intPrim.match_1)

theorem int64Prim_track (rt : LArg) (op : String) (as : List LArg) :
    CPS1Track (int64Prim rt op as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out
  let tr {p : (LArg → LM LExpr) → LM LExpr} (hp : CPS1Track p) : LTrk cfg base m (p k₁) (p k₂) :=
    LTrk.mk (hp cfg base m k₁ k₂ hk)
  let g0 := eqLTrk cfg base m (int64Prim rt · as k₁) (int64Prim rt · as k₂) op
  refine g0 "add" ?_ fun _ => g0 "sub" ?_ fun _ => g0 "mul" ?_ fun _ => g0 "land" ?_ fun _ =>
    g0 "lor" ?_ fun _ => g0 "xor" ?_ fun _ => g0 "neg" ?_ fun _ => g0 "complement" ?_ fun _ => ?_
  all_goals try exact tr (uintPrim_track rt 64 _ as)
  clear g0
  have hbad : ∀ {bs}, (∀ {α : Type} {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14},
      int64Prim.match_1 (fun _ _ => α) op bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =
        h14 op bs) → LTrk cfg base m (int64Prim rt op bs k₁) (int64Prim rt op bs k₂) :=
    fun hm => by
      unfold int64Prim; rw [hm, hm]
      exact LTrk.mk (runExtPrim_track rt _ _ cfg base m k₁ k₂ hk)
  rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exact hbad (by intros; prim_fl int64Prim.match_1)
  · let g := eqLTrk cfg base m (int64Prim rt · [a] k₁) (int64Prim rt · [a] k₂) op
    refine g "ofNat" (tr (uintOfNat_track rt 64 a)) fun _ =>
      g "toInt" ?_ fun _ => hbad (by intros; prim_fl int64Prim.match_1)
    refine LTrk.mk ((CPS1Track.bind (convW_track (argBitsWidth a) 64 a) fun x =>
      withJoin1_track i64 fun _ _ _ _ => ?_) cfg base m k₁ k₂ hk)
    refine LMSelfTrack.bind_expr
      ((rtCall1_track _ _ _ _).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
      fun esl _ _ hgs hes => LMSelfTrack.bind_expr
        ((boxSmall_track x).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
        fun efa _ _ hgf hef => (intFitsSmall_track x).toSelf fun _ _ ok =>
          LMSelfTrack.pure_jnz ok hgf (fun _ => hef) hgs (fun _ => hes)
  · let g := eqLTrk cfg base m (int64Prim rt · [a, b] k₁) (int64Prim rt · [a, b] k₂) op
    let cmp o := tr (CPS1Track.bind (cmpOp_track o 64 a b) boolToU8_track)
    exact g "decEq" (cmp .eq) fun _ => g "decLt" (cmp .slt) fun _ => g "decLe" (cmp .sle) fun _ =>
      hbad (by intros; prim_fl int64Prim.match_1)
  · exact hbad (by intros; prim_fl int64Prim.match_1)

theorem objTagNat_track (x : LArg) : CPS1Track (objTagNat x) := by
  intro cfg base m k₁ k₂ hk; unfold objTagNat
  refine (CPS1Track.bind (isScalarObj_track x) fun s =>
    withJoin1_track i64 fun _ _ _ _ => ?_) cfg base m k₁ k₂ hk
  refine LMSelfTrack.bind_expr
    ((loadAt_track i8 x 7).toSelf fun _ _ t => (convW_track 8 64 t).toSelf fun _ _ t64 =>
      (boxSmall_track t64).toSelf fun _ _ r => LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [r])
    fun ee _ _ hge hee =>
      LMSelfTrack.pure_jnz s rfl (fun h => optIg_jump_ge h (Nat.le_refl _) _ _) hge (fun _ => hee)

theorem externPrim_track (rt : LArg) (name : String) (as : List LArg) :
    CPS1Track (externPrim rt name as) := by
  intro cfg base m k₁ k₂ hk; apply LTrk.out; unfold externPrim
  let tr {p : (LArg → LM LExpr) → LM LExpr} (hp : CPS1Track p) : LTrk cfg base m (p k₁) (p k₂) :=
    LTrk.mk (hp cfg base m k₁ k₂ hk)
  generalize splitDot name = sp
  rcases sp with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, ps⟩⟩⟩⟩
  · exact tr (runExtPrim_track rt _ as)
  · by_cases h0 : p0 = "String"; · subst h0; exact tr (stringPrim_track rt [] as)
    by_cases h1 : p0 = "getObjTagNat"
    · subst h1; rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact LTrk.lf
      · exact tr (objTagNat_track a)
      · exact tr (objTagNat_track b)
      · exact LTrk.lf
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f13 [p0] := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        simp only [*, dite_false, dite_hd]
      rw [hm, hm]; exact tr (runExtPrim_track rt _ as)
  · by_cases h0 : p0 = "Nat"; · subst h0; exact tr (natPrim_track rt p1 as)
    by_cases h1 : p0 = "Array"; · subst h1; exact tr (arrayPrim_track rt p1 as)
    by_cases h2 : p0 = "String"; · subst h2; exact tr (stringPrim_track rt [p1] as)
    by_cases h3 : p0 = "ByteArray"; · subst h3; exact tr (byteArrayPrim_track rt p1 as)
    by_cases h4 : p0 = "Float"; · subst h4; exact tr (floatPrim_track rt p1 as)
    by_cases h5 : p0 = "Char"; · subst h5; exact tr (charPrim_track rt p1 as)
    by_cases h6 : p0 = "Int"; · subst h6; exact tr (intPrim_track rt p1 as)
    by_cases h7 : p0 = "Int64"; · subst h7; exact tr (int64Prim_track rt p1 as)
    by_cases hoob : p0 = "outOfBounds" ∧ p1 = "_redArg"
    · rcases hoob with ⟨rfl, rfl⟩; rcases as with _ | ⟨dv, _ | _⟩
      · exact LTrk.lf
      · exact tr (rtCall1_track rt "lcnf_oob" [dv] 64)
      · exact LTrk.lf
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0, p1] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f12 p0 p1 := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        by_cases h8 : p0 = "outOfBounds"
        · subst h8; simp only [true_and] at hoob
          simp only [*, dite_false, dite_true, String.reduceEq]
        · simp only [*, dite_false, dite_f2, dite_f2r]
      rw [hm, hm]; cases uintWidth? p0 with
      | none => exact tr (runExtPrim_track rt _ as) | some w => exact tr (uintPrim_track rt w p1 as)
  · by_cases h0 : p0 = "String"; · subst h0; exact tr (stringPrim_track rt [p1, p2] as)
    by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
    · rcases hsys with ⟨rfl, rfl, rfl⟩; exact tr (CPS1Track.pure (imm64 (2 * 64 + 1)))
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0, p1, p2] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f13 [p0, p1, p2] := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        by_cases h1 : p0 = "System"
        · subst h1; simp only [true_and] at hsys
          by_cases h2 : p1 = "Platform"
          · subst h2; simp only [true_and] at hsys
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_true, String.reduceEq]
        · simp only [*, dite_false, dite_hd, dite_hd2]
      rw [hm, hm]; exact tr (runExtPrim_track rt _ as)
  · by_cases h0 : p0 = "String"
    · subst h0; exact LTrk.mk (stringPrim_track rt _ as cfg base m k₁ k₂ hk)
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) (p0 :: p1 :: p2 :: p3 :: ps) f1 f2 f3 f4 f5 f6 f7 f8 f9
            f10 f11 f12 f13 = f13 (p0 :: p1 :: p2 :: p3 :: ps) := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        simp only [*, dite_false, dite_hd, dite_hd2, dite_hd3]
      rw [hm, hm]; exact tr (runExtPrim_track rt _ as)
end PrimTrack

/-! ### `Lower1.lean` `CPS1Track` (`callFn`, `lowerVal`, `dispatchAlts`, `lowerCases`) -/

theorem spillExtras_track (rt : LArg) :
    ∀ (i : Nat) (args : List (LArg × Ty)), CPS0Track (spillExtras rt i args)
  | _, [] => fun _ _ m _ _ hk => hk m (Nat.le_refl _)
  | i, (a, t) :: rest => fun cfg base m k₁ k₂ hk =>
    storeAt_track t a rt (extraSlotOff i) cfg base m _ _ fun u hu =>
      spillExtras_track rt (i + 1) rest cfg base u k₁ k₂ fun v hv => hk v (Nat.le_trans hu hv)

theorem callFn_track (rt : LArg) (sym : Sym) (args : List (LArg × Ty)) (ret : Ty) :
    CPS1Track (callFn rt sym args ret) := by
  intro cfg base m k₁ k₂ hk; unfold callFn
  split
  · exact LMTrack.lfail _ _
  · exact spillExtras_track rt 0 (args.drop regArgs) cfg base m _ _ fun u hu =>
      call1_track sym _ ret _ cfg base u k₁ k₂ fun v hv => hk v (Nat.le_trans hu hv)

private theorem readOnceCell_track (rt : LArg) (slot : Nat)
    {build : (LArg → LM LExpr) → LM LExpr} (hbuild : CPS1Track build) :
    CPS1Track (readOnceCell rt slot build) := by
  intro cfg base m k₁ k₂ hk; unfold readOnceCell
  refine (CPS1Track.bind (loadAt_track i64 rt (globalSlotOff slot)) fun g =>
    withJoin1_track i64 fun _ lbl _ _ => ?_) cfg base m k₁ k₂ hk
  refine LMSelfTrack.bind_expr
    (hbuild.toSelf fun _ _ r =>
      (call0_track "lcnf_mark_persistent" [i64, i64] [rt, r]).toSelf fun _ _ =>
        (storeAt_track i64 r rt (globalSlotOff slot)).toSelf fun _ _ =>
          LMSelfTrack.pure_jump_ge (Nat.le_refl _) [i64] [r])
    fun einit _ _ hgi hei =>
      (op1_track .bool (.cmp .eq i64) [g, imm64 0]).toSelf fun _ _ z =>
        LMSelfTrack.pure_jnz (base := lbl) z (et := einit) (ef := .jump lbl [i64] [g])
          hgi (fun _ => hei) rfl fun h => optIg_jump_ge h (Nat.le_refl _) _ _

private theorem readConst_track (rt : LArg) (sym : Sym) (slot : Nat) :
    CPS1Track (readConst rt sym slot) :=
  readOnceCell_track rt slot (call1_track sym [i64] i64 [rt])

private theorem readStrLit_track (rt : LArg) (slot : Nat) (s : String) :
    CPS1Track (readStrLit rt slot s) := by
  intro cfg base m k₁ k₂ hk; unfold readStrLit
  exact readOnceCell_track rt slot
    (CPS1Track.bind0 (call1_track "lcnf_str_alloc" [i64, i64, i64] i64 _)
      fun p => storeFields_track p 32 _) cfg base m k₁ k₂ hk

private theorem readBigNatLit_track (rt : LArg) (slot n : Nat) :
    CPS1Track (readBigNatLit rt slot n) := by
  intro cfg base m k₁ k₂ hk; unfold readBigNatLit
  exact readOnceCell_track rt slot
    (CPS1Track.bind0 (call1_track "lcnf_nat_alloc" [i64, i64] i64 _)
      fun p => storeFields_track p 16 _) cfg base m k₁ k₂ hk

private theorem lm_reader_track {α : Type} {cfg} {base m : Nat} (rd : LM α)
    (hrd : ∀ v s, rd.run m = .ok (v, s) → s = m)
    {f₁ f₂ : α → LM LExpr} (hf : ∀ v, LMTrack cfg base m (f₁ v) (f₂ v)) :
    LMTrack cfg base m (rd >>= f₁) (rd >>= f₂) := by
  intro hcfg hbm e₁ m' h
  rw [lm_bind_run] at h; rcases h with ⟨v, s, hv, h1⟩
  have hs := hrd v s hv; rw [hs] at h1
  obtain ⟨hle, hge, h2⟩ := hf v hcfg hbm h1
  refine ⟨hle, hge, ?_⟩
  rw [lm_bind_run]; exact ⟨v, m, hs ▸ hv, h2⟩

private theorem cvar_run_state (c : LCtx) (x m : Nat) :
    ∀ p s, (c.var x).run m = .ok (p, s) → s = m := by
  intro p s h; dsimp only [LCtx.var] at h
  cases hlu : c.vars.lookup x <;> rw [hlu] at h
  · cases h
  · rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm

private theorem argAt_run_state (c : LCtx) (a : LcArg) (t : LcTy) (m : Nat) :
    ∀ r s, (argAt c a t).run m = .ok (r, s) → s = m := by
  intro r s h; cases a with
  | erased =>
    dsimp only [argAt] at h
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | var x =>
    dsimp only [argAt] at h; rw [lm_bind_run] at h; rcases h with ⟨⟨v, vt⟩, u, hv, h1⟩
    have hu := cvar_run_state c x m _ u hv; rw [hu] at h1
    split at h1
    · rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.symm
    · cases h1

private theorem argOwn_run_state (c : LCtx) (a : LcArg) (m : Nat) :
    ∀ r s, (argOwn c a).run m = .ok (r, s) → s = m := by
  intro r s h; cases a with
  | erased =>
    dsimp only [argOwn] at h
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | var x =>
    dsimp only [argOwn] at h; rw [lm_bind_run] at h; rcases h with ⟨p, u, hv, h1⟩
    have hu := cvar_run_state c x m _ u hv; rw [hu] at h1
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h1; exact h1.2.symm

private theorem mapM_run_state {α β : Type} {f : α → LM β}
    (hf : ∀ x m v s, (f x).run m = .ok (v, s) → s = m) :
    ∀ (xs : List α) (m₀ : Nat) (vs : List β) (s : Nat),
      (xs.mapM f).run m₀ = .ok (vs, s) → s = m₀
  | [], _, _, _, h => by
    simp only [List.mapM_nil, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | x :: xs, m₀, _, s, h => by
    simp only [List.mapM_cons] at h
    rw [lm_bind_run] at h; rcases h with ⟨v, u, hv, h1⟩
    have hu := hf x m₀ v u hv; rw [hu] at h1
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl, w, htl, h2⟩
    have hw := mapM_run_state hf xs m₀ tl w htl; rw [hw] at h2
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h2; exact h2.2.symm

theorem lowerReset_track (c : LCtx) (n : Nat) (x : LArg) : CPS1Track (lowerReset c n x) := by
  intro cfg base m k₁ k₂ hk; unfold lowerReset
  refine withJoin1_track i64 (fun cfg' lbl u _ => ?_) cfg base m k₁ k₂ hk
  have hdec : ∀ (i s : Nat),
      LMSelfTrack cfg' lbl s (lowerReset.decFields c n x (fun r => .jump lbl [i64] [r]) i) := by
    intro i; induction i with
    | zero =>
      intro s; unfold lowerReset.decFields; exact LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ _
    | succ i ih =>
      intro s; unfold lowerReset.decFields
      exact (loadAt_track i64 x _).toSelf fun _ _ y =>
        (emitDec1_track c.rt y .tobject true).toSelf fun _ _ =>
          (storeAt_track i64 (imm64 1) x _).toSelf fun _ _ => ih _
  refine LMSelfTrack.bind_expr (hdec n u) fun eex _ _ hgex heex => ?_
  refine LMSelfTrack.bind_expr
    ((emitDec1_track c.rt x .object false).toSelf fun _ _ =>
      LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ _)
    fun esh _ _ hgsh hesh => ?_
  refine (loadAt_track i32 x 0).toSelf fun _ _ rc =>
    (op1_track .bool (.cmp .eq i32) [rc, imm 32 1]).toSelf fun _ _ e =>
      LMSelfTrack.pure_jnz e hgex (fun _ => heex) hgsh (fun _ => hesh)

theorem lowerReuse_track (c : LCtx) (x : LArg) (ci : LcCtor) (upd : Bool) (vs : List LArg) :
    CPS1Track (lowerReuse c x ci upd vs) := by
  intro cfg base m k₁ k₂ hk; unfold lowerReuse
  refine isScalarObj_track x cfg base m _ _ fun u₁ hu₁ s =>
    withJoin_track [i64]
      (fun rs hlen => by
        rcases rs with _ | ⟨p, _ | _⟩ <;> simp at hlen
        exact storeFields_track p 8 vs cfg base (u₁ + 2) (k₁ p) (k₂ p) fun w hw =>
          hk w (by omega) p)
      (fun u₂ _ => ?_)
  refine LMSelfTrack.bind_expr
    ((allocObj_track c.rt ci.byteSize _).toSelf fun _ _ p =>
      LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [p])
    fun efresh _ _ hgf hef => ?_
  cases upd
  · dsimp only
    exact LMSelfTrack.bind_expr (LMSelfTrack.pure_jump_ge (Nat.le_refl _) [i64] [x])
      fun ekeep _ _ hgk hek => LMSelfTrack.pure_jnz s hgf (fun _ => hef) hgk (fun _ => hek)
  · dsimp only
    exact LMSelfTrack.bind_expr
      ((storeAt_track i8 (imm 8 ci.cidx) x 7).toSelf fun _ _ =>
        LMSelfTrack.pure_jump_ge (Nat.le_refl _) [i64] [x])
      fun ekeep _ _ hgk hek => LMSelfTrack.pure_jnz s hgf (fun _ => hef) hgk (fun _ => hek)

theorem lowerFap_track (env : LEnv) (c : LCtx) (f : String) (as : List LcArg) (ty : LcTy) :
    CPS1Track (lowerFap env c f as ty) := by
  intro cfg base m k₁ k₂ hk; unfold lowerFap
  cases env.decls.lookup f with
  | none =>
    exact lm_reader_track (as.mapM (argOwn c))
      (mapM_run_state (argOwn_run_state c) as m)
      fun args => externPrim_track c.rt f args cfg base m k₁ k₂ hk
  | some d =>
    dsimp only
    split
    · cases env.globals.lookup f with
      | none => exact LMTrack.lfail _ _
      | some slot => exact readConst_track c.rt (mangleLc f) slot cfg base m k₁ k₂ hk
    · split
      · exact LMTrack.lfail _ _
      · refine lm_reader_track
          ((as.zip d.params).mapM fun (a, (p : LcParam)) =>
            do pure (← argAt c a p.ty, p.ty.toTTy))
          (mapM_run_state (fun ⟨a, p⟩ u _ s h => by
            rw [lm_bind_run] at h; rcases h with ⟨r, w, hr, hp⟩
            have hw := argAt_run_state c a p.ty u r w hr; rw [hw] at hp
            rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; exact hp.2.symm) _ m)
          fun args => CPS1Track.bind (callFn_track c.rt (mangleLc f) args d.retTy.toTTy)
            (fun r => convW_track d.retTy.width ty.width r) cfg base m k₁ k₂ hk

theorem lowerPap_track (env : LEnv) (c : LCtx) (f : String) (as : List LcArg) :
    CPS1Track (lowerPap env c f as) := by
  intro cfg base m k₁ k₂ hk; unfold lowerPap
  cases env.funIds.lookup f with
  | none => exact LMTrack.lfail _ _
  | some fid =>
    cases env.decls.lookup f with
    | none => exact LMTrack.lfail _ _
    | some d =>
      dsimp only
      refine lm_reader_track (as.mapM (argOwn c)) (mapM_run_state (argOwn_run_state c) as m)
        fun vs => allocObj_track c.rt _ _ cfg base m _ _ fun u₁ hu₁ p =>
          storeAt_track i64 (imm64 fid) p 8 cfg base u₁ _ _ fun u₂ hu₂ =>
          storeAt_track i32 (imm 32 _) p 16 cfg base u₂ _ _ fun u₃ hu₃ =>
          storeAt_track i32 (imm 32 0) p 20 cfg base u₃ _ _ fun u₄ hu₄ =>
          storeFields_track p 24 vs cfg base u₄ (k₁ p) (k₂ p) fun u₅ hu₅ =>
            hk u₅ (by omega) p

theorem lowerVal_track (env : LEnv) (c : LCtx) (ty : LcTy) (v : LcVal) :
    CPS1Track (lowerVal env c ty v) := by
  intro cfg base m k₁ k₂ hk
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      have hnat : ∀ kk, lowerVal env c ty (.lit (.nat n)) kk =
          if n < 2 ^ 63 then kk (imm64 (2 * n + 1))
          else match env.bigNatLits.lookup n with
            | some slot => readBigNatLit c.rt slot n kk
            | none => lfail s!"LeanLCNF ({c.fn}): big Nat literal {n} has no global slot" :=
        fun _ => rfl
      rw [hnat, hnat]; split
      · exact hk m (Nat.le_refl _) _
      · cases env.bigNatLits.lookup n with
        | none => exact LMTrack.lfail _ _
        | some slot => exact readBigNatLit_track c.rt slot n cfg base m k₁ k₂ hk
    | scalar n => exact hk m (Nat.le_refl _) _
    | str s =>
      dsimp only [lowerVal]
      cases env.strLits.lookup s with
      | none => exact LMTrack.lfail _ _
      | some slot => exact readStrLit_track c.rt slot s cfg base m k₁ k₂ hk
  | erased => exact hk m (Nat.le_refl _) _
  | ap f as =>
    dsimp only [lowerVal]
    refine lm_reader_track (c.var f) (cvar_run_state c f m) fun ⟨fa, _⟩ =>
      lm_reader_track (as.mapM (argOwn c)) (mapM_run_state (argOwn_run_state c) as m)
        fun vs => callFn_track c.rt _ _ i64 cfg base m k₁ k₂ hk
  | ctor ci as =>
    have hctor : ∀ kk, lowerVal env c ty (.ctor ci as) kk =
        if ci.isScalar then kk (imm ty.width (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1))
        else (do
          let vs ← as.mapM fun a => argAt c a .tobject
          allocObj c.rt ci.byteSize ci.header fun p => storeFields p 8 vs (kk p)) :=
      fun _ => rfl
    rw [hctor, hctor]; split
    · exact hk m (Nat.le_refl _) _
    · refine lm_reader_track (as.mapM fun a => argAt c a .tobject)
        (mapM_run_state (fun a => argAt_run_state c a .tobject) as m)
        fun vs => CPS1Track.bind0 (allocObj_track c.rt ci.byteSize _)
          (fun p => storeFields_track p 8 vs) cfg base m k₁ k₂ hk
  | oproj i x | uproj i x =>
    dsimp only [lowerVal]
    exact lm_reader_track (c.var x) (cvar_run_state c x m) fun ⟨xa, _⟩ =>
      loadAt_track i64 xa (8 + 8 * i) cfg base m k₁ k₂ hk
  | sproj n off x =>
    dsimp only [lowerVal]
    exact lm_reader_track (c.var x) (cvar_run_state c x m) fun ⟨xa, _⟩ =>
      loadAt_track ty.toTTy xa (8 + 8 * n + off) cfg base m k₁ k₂ hk
  | fap f as => exact lowerFap_track env c f as ty cfg base m k₁ k₂ hk
  | pap f as =>
    have hpap : ∀ kk, lowerVal env c ty (.pap f as) kk = lowerPap env c f as kk := fun _ => rfl
    rw [hpap, hpap]; exact lowerPap_track env c f as cfg base m k₁ k₂ hk
  | reset n x =>
    have hres : ∀ kk, lowerVal env c ty (.reset n x) kk =
        (do lowerReset c n (← c.var x).1 kk) := fun _ => rfl
    rw [hres, hres]
    exact lm_reader_track (c.var x) (cvar_run_state c x m) fun ⟨xa, _⟩ =>
      lowerReset_track c n xa cfg base m k₁ k₂ hk
  | reuse x ci upd as =>
    have hreu : ∀ kk, lowerVal env c ty (.reuse x ci upd as) kk =
        (do
          let vs ← as.mapM fun a => argAt c a .tobject
          lowerReuse c (← c.var x).1 ci upd vs kk) := fun _ => rfl
    rw [hreu, hreu]
    exact lm_reader_track (as.mapM fun a => argAt c a .tobject)
      (mapM_run_state (fun a => argAt_run_state c a .tobject) as m) fun vs =>
      lm_reader_track (c.var x) (cvar_run_state c x m) fun ⟨xa, _⟩ =>
        lowerReuse_track c xa ci upd vs cfg base m k₁ k₂ hk
  | box t x =>
    dsimp only [lowerVal]
    refine lm_reader_track (c.var x) (cvar_run_state c x m) fun ⟨xa, _⟩ => ?_
    cases t <;> first
      | exact boxU64_track c.rt xa cfg base m k₁ k₂ hk
      | exact CPS1Track.bind (convW_track _ 64 xa) boxSmall_track cfg base m k₁ k₂ hk
      | exact hk m (Nat.le_refl _) xa
  | unbox x =>
    dsimp only [lowerVal]
    refine lm_reader_track (c.var x) (cvar_run_state c x m) fun ⟨xa, _⟩ => ?_
    cases ty <;> first
      | exact loadAt_track i64 xa 8 cfg base m k₁ k₂ hk
      | exact CPS1Track.bind (op1_track i64 (.lshr i64) [xa, imm64 1])
          (convW_track 64 _) cfg base m k₁ k₂ hk
  | isShared x =>
    dsimp only [lowerVal]
    exact lm_reader_track (c.var x) (cvar_run_state c x m) fun ⟨xa, _⟩ =>
      (CPS1Track.bind (loadAt_track i32 xa 0) fun rc =>
        CPS1Track.bind (op1_track .bool (.cmp .ne i32) [rc, imm 32 1]) boolToU8_track)
        cfg base m k₁ k₂ hk

/-- Pairwise `LMTrack` across paired `cases` alternatives. -/
@[expose] def AltsTrack (cfg : Option (Nat × List LVar × LExpr)) (base m : Nat) :
    List (LcPat × LM LExpr) → List (LcPat × LM LExpr) → Prop
  | [], [] => True
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ =>
    p₁ = p₂ ∧ (∀ u, m ≤ u → LMTrack cfg base u b₁ b₂) ∧ AltsTrack cfg base m r₁ r₂
  | _, _ => False

private theorem AltsTrack.mono {cfg} {base m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    ∀ {as₁ as₂}, AltsTrack cfg base m₁ as₁ as₂ → AltsTrack cfg base m₂ as₁ as₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hp, hb, hr⟩ =>
    ⟨hp, fun u hu => hb u (Nat.le_trans hle hu), AltsTrack.mono hle hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem AltsTrack.filter (f : LcPat → Bool) {cfg} {base m : Nat} :
    ∀ {as₁ as₂}, AltsTrack cfg base m as₁ as₂ →
      AltsTrack cfg base m (as₁.filter fun p => f p.1) (as₂.filter fun p => f p.1)
  | [], [], _ => trivial
  | (p₁, _) :: _, (_, _) :: _, ⟨rfl, hb, hr⟩ => by
    dsimp only [List.filter]; cases f p₁
    · exact AltsTrack.filter f hr
    · exact ⟨rfl, hb, AltsTrack.filter f hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem AltsTrack.append {cfg} {base m : Nat} :
    ∀ {xs₁ xs₂ ys₁ ys₂},
      AltsTrack cfg base m xs₁ xs₂ → AltsTrack cfg base m ys₁ ys₂ →
      AltsTrack cfg base m (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, _, hy => hy
  | _ :: _, _ :: _, _, _, ⟨hp, hb, hx⟩, hy => ⟨hp, hb, AltsTrack.append hx hy⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => False.elim h

theorem dispatchAlts_track {cfg} {base : Nat} (tag : LArg) (w : Nat) :
    ∀ {as₁ as₂ : List (LcPat × LM LExpr)} (m : Nat),
      AltsTrack cfg base m as₁ as₂ →
      LMTrack cfg base m (dispatchAlts tag w as₁) (dispatchAlts tag w as₂)
  | [], [], _, _ => (LMSelfTrack.pure_ok rfl fun _ => by cases cfg <;> rfl).toLMTrack
  | [(_, _)], [(_, _)], m, ⟨_, hb, _⟩ => hb m (Nat.le_refl _)
  | (p₁, b₁) :: q₁ :: r₁, (_, b₂) :: q₂ :: r₂, m, ⟨rfl, hb, hqr⟩ => by
    cases p₁ with
    | dflt => exact hb m (Nat.le_refl _)
    | ctor ci _ =>
      dsimp only [dispatchAlts]
      exact op1_track .bool (.cmp .eq (.bits w)) [tag, imm w ci] cfg base m _ _ fun u hu e =>
        LMTrack.jnz e (hb u hu) fun v hv =>
          dispatchAlts_track tag w v (hqr.mono (Nat.le_trans hu hv))
  | [], _ :: _, _, h | _ :: _, [], _, h
  | [_], _ :: _ :: _, _, ⟨_, _, h⟩ | _ :: _ :: _, [_], _, ⟨_, _, h⟩ => False.elim h

theorem lowerCases_track {cfg} {base m : Nat} (c : LCtx) (x : Nat)
    {alts₁ alts₂ : List (LcPat × LM LExpr)} (halts : AltsTrack cfg base m alts₁ alts₂) :
    LMTrack cfg base m (lowerCases c x alts₁) (lowerCases c x alts₂) := by
  rw [lowerCases_eq, lowerCases_eq]
  refine lm_reader_track (c.var x) (cvar_run_state c x m) fun ⟨xa, xt⟩ => ?_
  have hsort : AltsTrack cfg base m
      ((alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1))
      ((alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1)) :=
    AltsTrack.append (halts.filter isCtorPat) (halts.filter fun p => !isCtorPat p)
  rcases h1 : (alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨p₁, a₁⟩, _ | ⟨b₁, r₁⟩⟩ <;>
  rcases h2 : (alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨p₂, a₂⟩, _ | ⟨b₂, r₂⟩⟩ <;>
  rw [h1, h2] at hsort
  · exact (LMSelfTrack.pure_ok rfl fun _ => by cases cfg <;> rfl).toLMTrack
  · exact False.elim hsort
  · exact False.elim hsort
  · exact False.elim hsort
  · exact hsort.2.1 m (Nat.le_refl _)
  · exact False.elim hsort.2.2
  · exact False.elim hsort
  · exact False.elim hsort.2.2
  · dsimp only [lowerCasesBody]
    split
    · exact dispatchAlts_track xa xt.width m hsort
    · split
      · exact loadAt_track i8 xa 7 cfg base m _ _ fun u hu t =>
          dispatchAlts_track t 8 u (hsort.mono hu)
      · split
        · exact op1_track i64 (.lshr i64) [xa, imm64 1] cfg base m _ _ fun u hu t =>
            dispatchAlts_track t 64 u (hsort.mono hu)
        · refine isScalarObj_track xa cfg base m _ _ fun u₁ hu₁ s => ?_
          refine withJoin_track [i64]
            (fun rs hlen => by
              rcases rs with _ | ⟨t, _ | _⟩ <;> simp at hlen
              exact dispatchAlts_track t 64 (u₁ + 2) (hsort.mono (by omega)))
            fun u₂ _ => ?_
          refine LMSelfTrack.bind_expr
            ((loadAt_track i8 xa 7).toSelf fun _ _ t8 =>
              (convW_track 8 64 t8).toSelf fun _ _ t =>
                LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [t])
            fun eptr _ _ hgp hep => ?_
          refine LMSelfTrack.bind_expr
            ((op1_track i64 (.lshr i64) [xa, imm64 1]).toSelf fun _ _ t =>
              LMSelfTrack.pure_jump_ge (Nat.le_refl _) _ [t])
            fun esc _ _ hgs hes =>
              LMSelfTrack.pure_jnz s hgs (fun _ => hes) hgp (fun _ => hep)

/-! ## 3. `LMAnyOk` & `CPS1AnyOk` Compile-Time `.ok` Preservation Under Arbitrary `LArg`s -/

/-- If `act₁` succeeds at some counter `n₁`, then `act₂` succeeds at every counter `n₂`. -/
@[expose] def LMAnyOk (act₁ act₂ : LM LExpr) : Prop :=
  ∀ {n₁ : Nat} {e₁ : LExpr} {n₁' : Nat}, act₁.run n₁ = .ok (e₁, n₁') →
    ∀ n₂ : Nat, ∃ e₂ n₂', act₂.run n₂ = .ok (e₂, n₂')

/-- Every `LM LExpr` execution of `act` succeeds from any counter `n`. -/
@[expose] def LMTotal (act : LM LExpr) : Prop :=
  ∀ n : Nat, ∃ e n', act.run n = .ok (e, n')

/-- 1-arg CPS builder that never calls `lfail` on its own. -/
@[expose] def CPS1Total (F : (LArg → LM LExpr) → LM LExpr) : Prop :=
  ∀ {k : LArg → LM LExpr}, (∀ r, LMTotal (k r)) → LMTotal (F k)

/-- 0-arg CPS builder that never calls `lfail` on its own. -/
@[expose] def CPS0Total (F : LM LExpr → LM LExpr) : Prop :=
  ∀ {k : LM LExpr}, LMTotal k → LMTotal (F k)

theorem LMAnyOk.lfail (msg : String) (act₂ : LM LExpr) : LMAnyOk (LeanLCNF.lfail msg) act₂ :=
  fun h => by cases h

theorem LMTotal.pure (e : LExpr) : LMTotal (pure e) := fun n => ⟨e, n, rfl⟩

theorem LMTotal.bind_expr {mAct : LM LExpr} {k : LExpr → LM LExpr}
    (hm : LMTotal mAct) (hk : ∀ e, LMTotal (k e)) : LMTotal (mAct >>= k) := by
  intro n; obtain ⟨e₁, u, h1⟩ := hm n; obtain ⟨e₂, v, h2⟩ := hk e₁ u
  exact ⟨e₂, v, by rw [lm_bind_run]; exact ⟨e₁, u, h1, h2⟩⟩

theorem CPS1Total.pure (r : LArg) : CPS1Total (fun k => k r) := fun hk => hk r

theorem CPS1Total.bind {F : (LArg → LM LExpr) → LM LExpr}
    {G : LArg → (LArg → LM LExpr) → LM LExpr}
    (hF : CPS1Total F) (hG : ∀ r, CPS1Total (G r)) :
    CPS1Total (fun k => F (fun r => G r k)) :=
  fun hk => hF fun r => hG r hk

theorem CPS1Total.bind0 {F : (LArg → LM LExpr) → LM LExpr}
    {G : LArg → LM LExpr → LM LExpr}
    (hF : CPS1Total F) (hG : ∀ r, CPS0Total (G r)) :
    CPS1Total (fun k => F (fun r => G r (k r))) :=
  fun hk => hF fun r => hG r (hk r)

theorem op1_total (t : Ty) {sig : List Ty} (code : OpCode sig [t]) (as : List LArg) :
    CPS1Total (LeanLCNF.op1 t code as) := by
  intro k hk n; obtain ⟨ek, u, hek⟩ := hk (.var n t) (n + 1)
  refine ⟨.let_ { rs := [t], sig, code, args := as } [{ id := n, name := "", ty := t }] ek, u, ?_⟩
  dsimp only [LeanLCNF.op1]; rw [lm_bind_run]; refine ⟨_, n + 1, rfl, ?_⟩
  rw [lm_bind_run]; exact ⟨ek, u, hek, rfl⟩

theorem op2_total (t u : Ty) {sig : List Ty} (code : OpCode sig [t, u]) (as : List LArg)
    {k : LArg → LArg → LM LExpr} (hk : ∀ r₁ r₂, LMTotal (k r₁ r₂)) :
    LMTotal (LeanLCNF.op2 t u code as k) := by
  intro n; obtain ⟨ek, w, hek⟩ := hk (.var n t) (.var (n + 1) u) (n + 2)
  refine ⟨.let_ { rs := [t, u], sig, code, args := as }
    [{ id := n, name := "", ty := t }, { id := n + 1, name := "", ty := u }] ek, w, ?_⟩
  dsimp only [LeanLCNF.op2]; rw [lm_bind_run]; refine ⟨_, n + 1, rfl, ?_⟩
  rw [lm_bind_run]; refine ⟨_, n + 2, rfl, ?_⟩
  rw [lm_bind_run]; exact ⟨ek, w, hek, rfl⟩

theorem addrOf_total (x : LArg) (off : Nat) : CPS1Total (addrOf x off) := by
  unfold addrOf; split
  · exact CPS1Total.pure x
  · exact op1_total i64 (.add i64) [x, imm64 off]

theorem loadAt_total (t : Ty) (x : LArg) (off : Nat) : CPS1Total (loadAt t x off) := by
  intro k hk; unfold loadAt
  refine addrOf_total x off fun a n => ?_
  obtain ⟨ek, u, hek⟩ := hk (.var n t) (n + 1)
  refine ⟨.load t a { id := n, name := "", ty := t } ek, u, ?_⟩
  rw [lm_bind_run]; refine ⟨_, n + 1, rfl, ?_⟩
  rw [lm_bind_run]; exact ⟨ek, u, hek, rfl⟩

theorem storeAt_total (t : Ty) (v x : LArg) (off : Nat) : CPS0Total (storeAt t v x off) := by
  intro k hk; unfold storeAt
  refine addrOf_total x off fun a n => ?_
  obtain ⟨ek, u, hek⟩ := hk n
  exact ⟨.store t v a ek, u, by rw [lm_bind_run]; exact ⟨ek, u, hek, rfl⟩⟩

theorem callN_total (f : Sym) (as bs : List Ty) (args : List LArg)
    {k : List LArg → LM LExpr} (hk : ∀ rs, rs.length = bs.length → LMTotal (k rs)) :
    LMTotal (callN f as bs args k) := by
  intro n
  have hlen : ((mkFreshVars bs n).map vArg).length = bs.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨ek, u, hek⟩ := hk _ hlen (n + bs.length)
  refine ⟨.call f as bs args (mkFreshVars bs n) ek, u, ?_⟩
  dsimp only [callN]; rw [lm_bind_run]
  refine ⟨mkFreshVars bs n, n + bs.length, mapM_freshVar_run bs n, ?_⟩
  rw [lm_bind_run]; exact ⟨ek, u, hek, rfl⟩

theorem call1_total (f : Sym) (as : List Ty) (b : Ty) (args : List LArg) :
    CPS1Total (call1 f as b args) := by
  intro k hk; unfold call1
  refine callN_total f as [b] args fun rs hlen => ?_
  rcases rs with _ | ⟨r, _ | _⟩ <;> simp at hlen
  exact hk r

theorem call0_total (f : Sym) (as : List Ty) (args : List LArg) :
    CPS0Total (call0 f as args) := by
  intro k hk; unfold call0; exact callN_total f as [] args fun _ _ => hk

theorem withJoin_total (ts : List Ty) {rest : List LArg → LM LExpr}
    {pre : (List LArg → LExpr) → LM LExpr}
    (hrest : ∀ rs, rs.length = ts.length → LMTotal (rest rs))
    (hpre : ∀ lbl, LMTotal (pre (fun args => .jump lbl ts args))) :
    LMTotal (withJoin ts rest pre) := by
  intro n
  have hlen : ((mkFreshVars ts (n + 1)).map vArg).length = ts.length := by
    rw [List.length_map, mkFreshVars_length]
  obtain ⟨eb, q, heb⟩ := hrest _ hlen (n + 1 + ts.length)
  obtain ⟨ep, r, hep⟩ := hpre n q
  refine ⟨.group [(n, mkFreshVars ts (n + 1), eb)] ep, r, ?_⟩
  dsimp only [withJoin]; rw [lm_bind_run]; refine ⟨n, n + 1, rfl, ?_⟩
  rw [lm_bind_run]; refine ⟨_, n + 1 + ts.length, mapM_freshVar_run ts (n + 1), ?_⟩
  rw [lm_bind_run]; refine ⟨eb, q, heb, ?_⟩
  rw [lm_bind_run]; exact ⟨ep, r, hep, rfl⟩

theorem withJoin1_total (t : Ty) {pre : (LArg → LExpr) → LM LExpr}
    (hpre : ∀ lbl, LMTotal (pre (fun r => .jump lbl [t] [r]))) :
    CPS1Total (fun k => withJoin1 t k pre) := by
  intro k hk; unfold withJoin1
  refine withJoin_total [t] (fun rs hlen => ?_) hpre
  rcases rs with _ | ⟨r, _ | _⟩ <;> simp at hlen
  exact hk r

theorem isScalarObj_total (x : LArg) : CPS1Total (isScalarObj x) := by
  intro k hk; unfold isScalarObj and64 cmpOp
  exact CPS1Total.bind (op1_total i64 (.and i64) [x, imm64 1])
    (fun b => op1_total .bool (.cmp .ne i64) [b, imm64 0]) hk

theorem convW_total (w₁ w₂ : Nat) (x : LArg) : CPS1Total (convW w₁ w₂ x) := by
  unfold convW; split
  · exact CPS1Total.pure x
  · split <;> exact op1_total _ _ [x]

private theorem rtCall1Go_total (rt : LArg) (fn : Sym) (resW : Nat) :
    ∀ (args acc : List LArg), CPS1Total (fun k => rtCall1.go rt fn resW k args acc)
  | [], acc => fun hk => by
    unfold rtCall1.go
    exact CPS1Total.bind (call1_total fn _ i64 (rt :: acc)) (convW_total 64 resW) hk
  | a :: rest, acc => fun hk => by
    unfold rtCall1.go
    exact CPS1Total.bind (convW_total (argBitsWidth a) 64 a)
      (fun a64 => rtCall1Go_total rt fn resW rest (acc ++ [a64])) hk

theorem rtCall1_total (rt : LArg) (fn : Sym) (args : List LArg) (resW : Nat) :
    CPS1Total (rtCall1 rt fn args resW) :=
  rtCall1Go_total rt fn resW args []

theorem boolToU8_total (b : LArg) : CPS1Total (boolToU8 b) :=
  op1_total i8 (.ofBool 8) [b]

theorem incRef_total (x : LArg) (n : Nat) : CPS0Total (incRef x n) := by
  intro k hk; unfold incRef
  refine loadAt_total i32 x 0 fun rc => op1_total .bool _ [rc, imm 32 0] fun pos =>
    op1_total i32 _ [pos] fun b => ?_
  have hmul : CPS1Total (if n == 1 then fun k' => k' b
      else LeanLCNF.op1 i32 (.mul i32) [b, imm 32 n]) := by
    split
    · exact CPS1Total.pure b
    · exact op1_total i32 _ _
  exact hmul fun d => op1_total i32 _ [rc, d] fun rc' => storeAt_total i32 rc' x 0 hk

theorem decRefJ_total (rt x : LArg) (j : LExpr) : LMTotal (decRefJ rt x j) := by
  unfold decRefJ
  refine loadAt_total i32 x 0 fun rc => op1_total .bool _ [rc, imm 32 1] fun is1 => ?_
  refine LMTotal.bind_expr (call0_total _ _ [rt, x] (LMTotal.pure j)) fun ecold =>
    LMTotal.bind_expr ?_ fun ehot => LMTotal.pure (.jnz is1 ecold ehot)
  exact op1_total .bool _ [rc, imm 32 1] fun gt =>
    op1_total i32 _ [gt] fun b => op1_total i32 _ [rc, b] fun rc' =>
      storeAt_total i32 rc' x 0 (LMTotal.pure j)

theorem emitInc_total (x : LArg) (ty : LcTy) (n : Nat) (chk : Bool) :
    CPS0Total (emitInc x ty n chk) := by
  intro k hk; unfold emitInc; split
  · exact hk
  · split
    · exact incRef_total x n hk
    · exact isScalarObj_total x fun s => withJoin_total [] (fun _ _ => hk) fun lbl =>
        LMTotal.bind_expr (incRef_total x n (LMTotal.pure (.jump lbl [] []))) fun e =>
          LMTotal.pure (.jnz s (.jump lbl [] []) e)

theorem emitDec1_total (rt x : LArg) (ty : LcTy) (chk : Bool) :
    CPS0Total (emitDec1 rt x ty chk) := by
  intro k hk; unfold emitDec1; split
  · exact hk
  · split
    · exact withJoin_total [] (fun _ _ => hk) fun lbl => decRefJ_total rt x (.jump lbl [] [])
    · exact isScalarObj_total x fun s => withJoin_total [] (fun _ _ => hk) fun lbl =>
        LMTotal.bind_expr (decRefJ_total rt x (.jump lbl [] [])) fun e =>
          LMTotal.pure (.jnz s (.jump lbl [] []) e)

theorem emitDec_total (rt x : LArg) (ty : LcTy) :
    ∀ (n : Nat) (chk : Bool), CPS0Total (emitDec rt x ty n chk)
  | 0, _ => id
  | n + 1, chk => fun hk => emitDec1_total rt x ty chk (emitDec_total rt x ty n chk hk)

theorem allocObj_total (rt : LArg) (sz hdr : Nat) : CPS1Total (allocObj rt sz hdr) :=
  CPS1Total.bind0 (call1_total "lcnf_alloc" [i64, i64] i64 [rt, imm64 sz]) fun p =>
    storeAt_total i64 (imm64 hdr) p 0

theorem storeFields_total (p : LArg) :
    ∀ (off : Nat) (vs : List LArg), CPS0Total (storeFields p off vs)
  | _, [] => id
  | off, v :: vs => fun hk => storeAt_total i64 v p off (storeFields_total p (off + 8) vs hk)

theorem boxU64_total (rt x : LArg) : CPS1Total (boxU64 rt x) := by
  intro k hk; unfold boxU64
  exact CPS1Total.bind0 (allocObj_total rt 16 _) (fun p => storeAt_total i64 x p 8) hk

theorem boxSmall_total (x : LArg) : CPS1Total (boxSmall x) := by
  intro k hk; unfold boxSmall shl64 or64
  exact CPS1Total.bind (op1_total i64 (.shl i64) [x, imm64 1])
    (fun s => op1_total i64 (.or i64) [s, imm64 1]) hk

theorem tagBin_total (rt : LArg) (slowFn : Sym) (code resW : Nat) (a b : LArg)
    {fast : LM LExpr → (LArg → LExpr) → LM LExpr}
    (hfast : ∀ lbl (slow : LM LExpr), LMTotal slow →
      LMTotal (fast slow (fun r => .jump lbl [.bits resW] [r]))) :
    CPS1Total (tagBin rt slowFn code resW a b fast) := by
  intro k hk; unfold tagBin and64
  refine op1_total i64 (.and i64) [a, b] fun ab => isScalarObj_total ab fun both =>
    withJoin1_total (.bits resW) (fun lbl => ?_) hk
  have hslow : LMTotal (call1 slowFn [i64, i64, i64, i64] i64 [rt, imm64 code, a, b] fun r =>
      convW 64 resW r fun r' => pure (.jump lbl [.bits resW] [r'])) :=
    call1_total _ _ _ _ fun r => convW_total 64 resW r fun r' => LMTotal.pure _
  exact LMTotal.bind_expr (hfast lbl _ hslow) fun ef =>
    LMTotal.bind_expr hslow fun es => LMTotal.pure (.jnz both ef es)

theorem uintOfNat_total (rt : LArg) (w : Nat) (a : LArg) : CPS1Total (uintOfNat rt w a) := by
  intro k hk; unfold uintOfNat
  refine isScalarObj_total a fun s => withJoin1_total (.bits w) (fun lbl => ?_) hk
  exact LMTotal.bind_expr
    (call1_total _ _ _ _ fun r => convW_total 64 w r fun _ => LMTotal.pure _) fun es =>
    LMTotal.bind_expr
      (op1_total i64 _ _ fun x => convW_total 64 w x fun _ => LMTotal.pure _) fun ef =>
      LMTotal.pure (.jnz s ef es)

theorem uintToNat_total (rt : LArg) (w : Nat) (a : LArg) : CPS1Total (uintToNat rt w a) := by
  intro k hk; unfold uintToNat
  refine convW_total w 64 a fun x => ?_
  split
  · exact boxSmall_total x hk
  · refine withJoin1_total i64 (fun lbl => ?_) hk
    exact LMTotal.bind_expr (call1_total _ _ _ _ fun _ => LMTotal.pure _) fun es =>
      LMTotal.bind_expr (boxSmall_total x fun _ => LMTotal.pure _) fun ef =>
      op1_total i64 _ _ fun top => op1_total .bool _ _ fun ok =>
        LMTotal.pure (.jnz ok ef es)

theorem intFitsSmall_total (x : LArg) : CPS1Total (intFitsSmall x) := by
  intro k hk; unfold intFitsSmall add64 cmpOp
  exact op1_total i64 _ [x, _] fun t => op1_total .bool _ [t, _] hk

/-- Non-failing `CPS1` builder that both invokes its continuation on `.ok` and is `CPS1Total`. -/
@[expose] def CAT1 (F : (LArg → LM LExpr) → LM LExpr) : Prop :=
  (∀ (k : LArg → LM LExpr) (n : Nat) (e : LExpr) (n' : Nat),
    (F k).run n = .ok (e, n') → ∃ r m ek m', (k r).run m = .ok (ek, m')) ∧
  CPS1Total F

/-- Non-failing `CPS0` builder that both invokes its continuation on `.ok` and is `CPS0Total`. -/
@[expose] def CAT0 (G : LM LExpr → LM LExpr) : Prop :=
  (∀ (k : LM LExpr) (n : Nat) (e : LExpr) (n' : Nat),
    (G k).run n = .ok (e, n') → ∃ m ek m', k.run m = .ok (ek, m')) ∧
  CPS0Total G

theorem CAT1.toAnyOk {F₁ F₂ : (LArg → LM LExpr) → LM LExpr}
    (h₁ : CAT1 F₁) (h₂ : CAT1 F₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) : LMAnyOk (F₁ k₁) (F₂ k₂) := by
  intro n₁ e₁ n₁' hrun₁ n₂
  obtain ⟨r₁, m₁, ek₁, m₁', hek₁⟩ := h₁.1 k₁ n₁ e₁ n₁' hrun₁
  exact h₂.2 (fun r₂ => hk r₁ r₂ hek₁) n₂

theorem CAT0.toAnyOk {G₁ G₂ : LM LExpr → LM LExpr}
    (h₁ : CAT0 G₁) (h₂ : CAT0 G₂) {k₁ k₂ : LM LExpr}
    (hk : LMAnyOk k₁ k₂) : LMAnyOk (G₁ k₁) (G₂ k₂) := by
  intro n₁ e₁ n₁' hrun₁ n₂
  obtain ⟨m₁, ek₁, m₁', hek₁⟩ := h₁.1 k₁ n₁ e₁ n₁' hrun₁
  exact h₂.2 (hk hek₁) n₂

theorem CAT1.pure (r : LArg) : CAT1 (fun k => k r) :=
  ⟨fun _ n e n' h => ⟨r, n, e, n', h⟩, CPS1Total.pure r⟩

theorem CAT1.bind {F : (LArg → LM LExpr) → LM LExpr}
    {G : LArg → (LArg → LM LExpr) → LM LExpr}
    (hF : CAT1 F) (hG : ∀ r, CAT1 (G r)) : CAT1 (fun k => F (fun r => G r k)) :=
  ⟨fun k n e n' h => by
    obtain ⟨r, m, eg, m', hg⟩ := hF.1 _ n e n' h
    exact (hG r).1 k m eg m' hg,
   CPS1Total.bind hF.2 fun r => (hG r).2⟩

theorem CAT1.bind0 {F : (LArg → LM LExpr) → LM LExpr}
    {G : LArg → LM LExpr → LM LExpr}
    (hF : CAT1 F) (hG : ∀ r, CAT0 (G r)) : CAT1 (fun k => F (fun r => G r (k r))) :=
  ⟨fun k n e n' h => by
    obtain ⟨r, m, eg, m', hg⟩ := hF.1 _ n e n' h
    obtain ⟨u, ek, u', hek⟩ := (hG r).1 (k r) m eg m' hg
    exact ⟨r, u, ek, u', hek⟩,
   CPS1Total.bind0 hF.2 fun r => (hG r).2⟩

theorem CAT0.id : CAT0 (fun k => k) :=
  ⟨fun _ n e n' h => ⟨n, e, n', h⟩, fun h => h⟩

theorem CAT0.comp {G₁ G₂ : LM LExpr → LM LExpr} (h₁ : CAT0 G₁) (h₂ : CAT0 G₂) :
    CAT0 (fun k => G₁ (G₂ k)) :=
  ⟨fun k n e n' h => by
    obtain ⟨m, eg, m', hg⟩ := h₁.1 _ n e n' h
    exact h₂.1 k m eg m' hg,
   fun hk => h₁.2 (h₂.2 hk)⟩

theorem op1_cat (t : Ty) {sig : List Ty} (code : OpCode sig [t]) (as : List LArg) :
    CAT1 (LeanLCNF.op1 t code as) :=
  ⟨fun _ _ _ _ h => by
    dsimp only [LeanLCNF.op1] at h; rw [lm_bind_run] at h; rcases h with ⟨v, s, _, hr⟩
    rw [lm_bind_run] at hr; rcases hr with ⟨ek, u, hek, _⟩
    exact ⟨vArg v, s, ek, u, hek⟩,
   op1_total t code as⟩

theorem addrOf_cat (x : LArg) (off : Nat) : CAT1 (addrOf x off) := by
  unfold addrOf; split
  · exact CAT1.pure x
  · exact op1_cat i64 (.add i64) [x, imm64 off]

theorem loadAt_cat (t : Ty) (x : LArg) (off : Nat) : CAT1 (loadAt t x off) := by
  unfold loadAt
  refine CAT1.bind (addrOf_cat x off) fun a => ⟨fun _ _ _ _ h => ?_, ?_⟩
  · rw [lm_bind_run] at h; rcases h with ⟨v, s, _, hr⟩
    rw [lm_bind_run] at hr; rcases hr with ⟨ek, u, hek, _⟩
    exact ⟨vArg v, s, ek, u, hek⟩
  · intro k hk n; obtain ⟨ek, u, hek⟩ := hk (.var n t) (n + 1)
    exact ⟨.load t a { id := n, name := "", ty := t } ek, u,
      by rw [lm_bind_run]; refine ⟨_, n + 1, rfl, ?_⟩; rw [lm_bind_run]; exact ⟨ek, u, hek, rfl⟩⟩

theorem storeAt_cat (t : Ty) (v x : LArg) (off : Nat) : CAT0 (storeAt t v x off) :=
  ⟨fun k n e n' h => by
    unfold storeAt at h
    obtain ⟨_, m, eg, m', hg⟩ := (addrOf_cat x off).1 _ n e n' h
    rw [lm_bind_run] at hg; rcases hg with ⟨ek, u, hek, _⟩
    exact ⟨m, ek, u, hek⟩,
   storeAt_total t v x off⟩

theorem call1_cat (f : Sym) (as : List Ty) (b : Ty) (args : List LArg) :
    CAT1 (call1 f as b args) :=
  ⟨fun _ _ _ _ h => by
    unfold call1 callN at h
    rw [lm_bind_run] at h; rcases h with ⟨vs, s, hvs, hr⟩
    rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hvs
    rcases hvs with ⟨hvs_eq, _⟩; subst hvs_eq
    rw [lm_bind_run] at hr; rcases hr with ⟨ek, u, hek, _⟩
    dsimp only [mkFreshVars, List.map] at hek
    exact ⟨_, s, ek, u, hek⟩,
   call1_total f as b args⟩

theorem call0_cat (f : Sym) (as : List Ty) (args : List LArg) :
    CAT0 (call0 f as args) :=
  ⟨fun _ _ _ _ h => by
    unfold call0 callN at h
    rw [lm_bind_run] at h; rcases h with ⟨_, s, _, hr⟩
    rw [lm_bind_run] at hr; rcases hr with ⟨ek, u, hek, _⟩
    exact ⟨s, ek, u, hek⟩,
   call0_total f as args⟩

theorem withJoin0_cat {pre : (List LArg → LExpr) → LM LExpr}
    (hpre : ∀ lbl, LMTotal (pre (fun args => .jump lbl [] args))) :
    CAT0 (fun k => withJoin [] (fun _ => k) pre) :=
  ⟨fun _ _ _ _ h => by
    dsimp only [withJoin] at h
    rw [lm_bind_run] at h; rcases h with ⟨_, _, _, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨_, s, _, h2⟩
    rw [lm_bind_run] at h2; rcases h2 with ⟨eb, q, heb, _⟩
    exact ⟨s, eb, q, heb⟩,
   fun hk => withJoin_total [] (fun _ _ => hk) hpre⟩

theorem withJoin1_cat (t : Ty) {pre : (LArg → LExpr) → LM LExpr}
    (hpre : ∀ lbl, LMTotal (pre (fun r => .jump lbl [t] [r]))) :
    CAT1 (fun k => withJoin1 t k pre) :=
  ⟨fun _ _ _ _ h => by
    unfold withJoin1 withJoin at h
    rw [lm_bind_run] at h; rcases h with ⟨_, _, _, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨ps, s, hps, h2⟩
    rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hps
    rcases hps with ⟨hps_eq, _⟩; subst hps_eq
    rw [lm_bind_run] at h2; rcases h2 with ⟨eb, q, heb, _⟩
    dsimp only [mkFreshVars, List.map] at heb
    exact ⟨_, s, eb, q, heb⟩,
   withJoin1_total t hpre⟩

theorem isScalarObj_cat (x : LArg) : CAT1 (isScalarObj x) := by
  unfold isScalarObj and64 cmpOp
  exact CAT1.bind (op1_cat i64 (.and i64) [x, imm64 1]) fun b =>
    op1_cat .bool (.cmp .ne i64) [b, imm64 0]

theorem convW_cat (w₁ w₂ : Nat) (x : LArg) : CAT1 (convW w₁ w₂ x) := by
  unfold convW; split
  · exact CAT1.pure x
  · split <;> exact op1_cat _ _ [x]

private theorem rtCall1Go_cat (rt : LArg) (fn : Sym) (resW : Nat) :
    ∀ (args acc : List LArg), CAT1 (fun k => rtCall1.go rt fn resW k args acc)
  | [], acc => by
    conv => arg 1; ext k; unfold rtCall1.go
    exact CAT1.bind (call1_cat fn _ i64 (rt :: acc)) (convW_cat 64 resW)
  | a :: rest, acc => by
    conv => arg 1; ext k; unfold rtCall1.go
    exact CAT1.bind (convW_cat _ 64 a) fun a64 => rtCall1Go_cat rt fn resW rest (acc ++ [a64])

theorem rtCall1_cat (rt : LArg) (fn : Sym) (args : List LArg) (resW : Nat) :
    CAT1 (rtCall1 rt fn args resW) := rtCall1Go_cat rt fn resW args []
theorem boolToU8_cat (b : LArg) : CAT1 (boolToU8 b) := op1_cat i8 (.ofBool 8) [b]
theorem boxSmall_cat (x : LArg) : CAT1 (boxSmall x) := by
  unfold boxSmall shl64 or64
  exact CAT1.bind (op1_cat i64 (.shl i64) [x, imm64 1]) fun s =>
    op1_cat i64 (.or i64) [s, imm64 1]

theorem storeFields_cat (p : LArg) : ∀ (off : Nat) (vs : List LArg), CAT0 (storeFields p off vs)
  | _, [] => by (conv => arg 1; ext k; unfold storeFields); exact CAT0.id
  | off, v :: vs => by
    conv => arg 1; ext k; unfold storeFields
    exact CAT0.comp (storeAt_cat i64 v p off) (storeFields_cat p (off + 8) vs)

theorem allocObj_cat (rt : LArg) (sz hdr : Nat) : CAT1 (allocObj rt sz hdr) :=
  CAT1.bind0 (call1_cat "lcnf_alloc" [i64, i64] i64 [rt, imm64 sz]) fun p =>
    storeAt_cat i64 (imm64 hdr) p 0
theorem boxU64_cat (rt x : LArg) : CAT1 (boxU64 rt x) := by
  unfold boxU64; exact CAT1.bind0 (allocObj_cat rt 16 _) fun p => storeAt_cat i64 x p 8

theorem emitInc_cat (x : LArg) (ty : LcTy) (n : Nat) (chk : Bool) : CAT0 (emitInc x ty n chk) := by
  have hincRef : CAT0 (incRef x n) := by
    unfold incRef; refine ⟨fun k m e m' h => ?_, incRef_total x n⟩
    obtain ⟨rc, m1, e1, m1', h1⟩ := (loadAt_cat i32 x 0).1 _ m e m' h
    obtain ⟨pos, m2, e2, m2', h2⟩ := (op1_cat .bool _ [rc, imm 32 0]).1 _ m1 e1 m1' h1
    obtain ⟨b, m3, e3, m3', h3⟩ := (op1_cat i32 _ [pos]).1 _ m2 e2 m2' h2
    have hmul : CAT1 (if n == 1 then fun k' => k' b
        else LeanLCNF.op1 i32 (.mul i32) [b, imm 32 n]) := by
      split; · exact CAT1.pure b
      · exact op1_cat i32 _ _
    obtain ⟨d, m4, e4, m4', h4⟩ := hmul.1 _ m3 e3 m3' h3
    obtain ⟨rc', m5, e5, m5', h5⟩ := (op1_cat i32 _ [rc, d]).1 _ m4 e4 m4' h4
    exact (storeAt_cat i32 rc' x 0).1 k m5 e5 m5' h5
  unfold emitInc; split
  · exact CAT0.id
  · split
    · exact hincRef
    · refine ⟨fun k m e m' h => ?_, fun hk => ?_⟩
      · obtain ⟨s, m1, e1, m1', h1⟩ := (isScalarObj_cat x).1 _ m e m' h
        exact (withJoin0_cat fun lbl =>
          LMTotal.bind_expr (incRef_total x n (LMTotal.pure (.jump lbl [] []))) fun ei =>
            LMTotal.pure (.jnz s (.jump lbl [] []) ei)).1 k m1 e1 m1' h1
      · exact isScalarObj_total x fun s => withJoin_total [] (fun _ _ => hk) fun lbl =>
          LMTotal.bind_expr (incRef_total x n (LMTotal.pure (.jump lbl [] []))) fun ei =>
            LMTotal.pure (.jnz s (.jump lbl [] []) ei)

theorem emitDec1_cat (rt x : LArg) (ty : LcTy) (chk : Bool) : CAT0 (emitDec1 rt x ty chk) := by
  unfold emitDec1; split
  · exact CAT0.id
  · split
    · exact withJoin0_cat fun lbl => decRefJ_total rt x (.jump lbl [] [])
    · refine ⟨fun k m e m' h => ?_, fun hk => ?_⟩
      · obtain ⟨s, m1, e1, m1', h1⟩ := (isScalarObj_cat x).1 _ m e m' h
        exact (withJoin0_cat fun lbl =>
          LMTotal.bind_expr (decRefJ_total rt x (.jump lbl [] [])) fun ed =>
            LMTotal.pure (.jnz s (.jump lbl [] []) ed)).1 k m1 e1 m1' h1
      · exact isScalarObj_total x fun s => withJoin_total [] (fun _ _ => hk) fun lbl =>
          LMTotal.bind_expr (decRefJ_total rt x (.jump lbl [] [])) fun ed =>
            LMTotal.pure (.jnz s (.jump lbl [] []) ed)

theorem emitDec_cat (rt x : LArg) (ty : LcTy) : ∀ (n : Nat) (chk : Bool),
    CAT0 (emitDec rt x ty n chk)
  | 0, _ => by (conv => arg 1; ext k; unfold emitDec); exact CAT0.id
  | n + 1, chk => by
    conv => arg 1; ext k; unfold emitDec
    exact CAT0.comp (emitDec1_cat rt x ty chk) (emitDec_cat rt x ty n chk)

end LeanQbe.T.LeanLCNF.Passes.Control
