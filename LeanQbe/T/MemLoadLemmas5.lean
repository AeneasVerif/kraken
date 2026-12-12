module

public import LeanQbe.T.MemLoad
public import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.PassFlatKit

/-!
# `AssumeElim` Correctness (`assumeElim_wp`, `assumeElim_wf`, `Func.assumeElim_*`)
-/

set_option autoImplicit false

namespace LeanQbe.T

/-! ## `AssumeElim` correctness (`assumeElim_wp`, `assumeElim_wf`, `Func.assumeElim_*`) -/
theorem Expr.isHlt_true_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {e : Expr V L rs} (h : e.isHlt = true) : e = .hlt := by
  cases e <;> first | rfl | exact Bool.noConfusion h
theorem Wf.isHlt_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (h : Wf G D e₁ e₂) : e₁.isHlt = e₂.isHlt := by cases h <;> rfl
theorem assumeElimB_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → {ts : List Ty} → (bs : Blocks V L rs sig) →
    (i : Member ts sig) → (xs : Tup V ts) → (assumeElimB bs).get i xs = assumeElim (bs.get i xs)
  | _, _, .cons _ _, .here, _ => rfl | _, _, .cons _ bs, .there i, xs => assumeElimB_get bs i xs

private theorem assumeElim_wp_aux {Γ : Env} {rs : List Ty} (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost} m, wp Γ Q X e m → wp Γ Q X (assumeElim e) m := by
  induction e using Expr.induct with
  | let_ _ _ ih => intro _ _ m h; exact Op.wp_mono (fun r => ih r m) h
  | roAddr _ _ _ | fnAddr _ _ _ | callInd _ _ _ _ => intro _ _ _ h; exact False.elim h
  | load _ _ _ ih => intro _ _ m ⟨v, hv, hk⟩; exact ⟨v, hv, ih v m hk⟩
  | store _ _ k ih =>
    intro Q X m ⟨hok, hk⟩; dsimp only [assumeElim]; cases hk' : (assumeElim k).isHlt with
    | false => exact ⟨hok, ih _ hk⟩
    | true => exact False.elim (by have h := ih _ hk; rwa [Expr.isHlt_true_eq hk'] at h)
  | call _ _ _ ih =>
    intro _ _ m ⟨P, E, hΓ, hP, hE⟩
    exact ⟨P, E, hΓ, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | callTable _ _ _ _ ih =>
    intro _ _ m ⟨f, hf, P, E, hΓ, hP, hE⟩
    exact ⟨f, hf, P, E, hΓ, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | stackalloc size align _ k ihb ihk =>
    intro Q X m ⟨hok, hw⟩
    dsimp only [assumeElim, wp]
    refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone₂ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ => hdone res m_out ⟨m', hm', ihk res m' hkr⟩
    exact ihb p done m_all (hw p bs hal hlen m_all hm done hdone₂)
  | jnz c t e iht ihe =>
    intro Q X m h; dsimp only [assumeElim, mkJnzAssume]; cases he : (assumeElim e).isHlt with
    | true =>
      simp only [↓reduceIte]; cases hc : c.val with
      | true => exact iht m (h.1 hc)
      | false =>
        exact False.elim (by have hw' := ihe m (h.2 hc); rwa [Expr.isHlt_true_eq he] at hw')
    | false =>
      cases ht : (assumeElim t).isHlt with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
                 exact ⟨fun hc => iht m (h.1 hc), fun hc => ihe m (h.2 hc)⟩
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]; cases hc : c.val with
        | false => exact ihe m (h.2 hc)
        | true =>
          exact False.elim (by have hw' := iht m (h.1 hc); rwa [Expr.isHlt_true_eq ht] at hw')
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q X m h Js hc; refine ihk Js m (h Js ?_); rw [closed_iff] at hc ⊢
    exact fun i xs m' hb => hc i xs m' (assumeElimB_get (bodies Js) i xs ▸ ihb Js i xs m' hb)

/-- Weakest-precondition preservation for `assumeElim`, proved via `Expr.induct`. -/
public theorem assumeElim_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (e : Expr Val Cont rs) : ∀ m, wp Γ Q X e m → wp Γ Q X (assumeElim e) m :=
  assumeElim_wp_aux e

/-- Relational well-formedness preservation for `assumeElim`, proved via `Wf.induct`. -/
public theorem assumeElim_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (hwf : Wf G D e₁ e₂) : Wf G D (assumeElim e₁) (assumeElim e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih => exact .let_ hop ih | roAddr sym _ ih => exact .roAddr sym ih
  | fnAddr sym _ ih => exact .fnAddr sym ih
  | load t ha _ ih => exact .load t ha ih
  | store hv ha _ ih =>
    dsimp only [assumeElim]; rw [ih.isHlt_eq]; split; exact .hlt; exact .store hv ha ih
  | call f hargs _ ih => exact .call f hargs ih
  | callTable tbl hidx hargs _ ih => exact .callTable tbl hidx hargs ih
  | callInd hfn hargs _ ih => exact .callInd hfn hargs ih
  | stackalloc size align _ _ ihb ihk => exact .stackalloc size align ihb ihk
  | jnz hc _ _ iht ihe => dsimp only [assumeElim, mkJnzAssume]; rw [iht.isHlt_eq, ihe.isHlt_eq]
                          split; exact iht; split; exact ihe; exact .jnz hc iht ihe
  | jump hj hargs => exact .jump hj hargs | ret hvs => exact .ret hvs
  | exit f hargs => exact .exit f hargs | hlt => exact .hlt
  | group _ _ ihb ihk => refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) ihk
                         rw [assumeElimB_get, assumeElimB_get]; exact ihb Js₁ Js₂ i xs₁ xs₂
private def trueTupCont : (sig : List (List Ty)) → Tup Cont sig
  | [] => () | _ :: sig => (fun _ _ => True, trueTupCont sig)
private theorem closed_trueTupCont (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → Closed Γ Q X bs (trueTupCont sig)
  | [], .nil => trivial | _ :: _, .cons _ bs => ⟨fun _ _ _ => trivial, closed_trueTupCont Γ Q X bs⟩

mutual
/-- `TFlat.assumeElim` preserves `TFlat.wfCheck`. -/
public theorem TFlat.wfCheck_assumeElim {rs : List Ty} :
    {Γ : List Ty} → {Δ : List (List Ty)} → {tf : TFlat rs} →
    tf.wfCheck Γ Δ = true → tf.assumeElim.wfCheck Γ Δ = true
  | _, _, .roAddr _ k, hwf | _, _, .fnAddr _ k, hwf => TFlat.wfCheck_assumeElim (tf := k) hwf
  | Γ, Δ, .let_ _ k, hwf | Γ, Δ, .load _ _ k, hwf | Γ, Δ, .store _ _ k, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf; dsimp only [TFlat.assumeElim]
    split <;> simp_all [TFlat.wfCheck, TFlat.wfCheck_assumeElim]
  | Γ, Δ, .call f bs args k _, hwf => by
    simp only [TFlat.wfCheck, TFlat.assumeElim, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, TFlat.wfCheck_assumeElim hwf.2⟩
  | Γ, Δ, .callTable tbl bs idx args k, hwf => by
    simp only [TFlat.wfCheck, TFlat.assumeElim, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, TFlat.wfCheck_assumeElim hwf.2⟩
  | Γ, Δ, .callInd fn bs args k, hwf => by
    simp only [TFlat.wfCheck, TFlat.assumeElim, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, TFlat.wfCheck_assumeElim hwf.2⟩
  | Γ, Δ, .stackalloc size align ts body k, hwf => by
    simp only [TFlat.wfCheck, TFlat.assumeElim, Bool.and_eq_true] at hwf ⊢
    exact ⟨TFlat.wfCheck_assumeElim hwf.1, TFlat.wfCheck_assumeElim hwf.2⟩
  | Γ, Δ, .jnz c t e, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    have ht := TFlat.wfCheck_assumeElim hwf.1.2; have he := TFlat.wfCheck_assumeElim hwf.2
    dsimp only [TFlat.assumeElim, TFlat.mkJnzAssume]; split <;> split <;> simp_all [TFlat.wfCheck]
  | _, _, .jump _ _, hwf | _, _, .ret _, hwf | _, _, .exit _ _, hwf | _, _, .hlt, hwf => hwf
  | Γ, Δ, .group bodies k, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    have hb := TBlocks.wfCheck_assumeElim hwf.1; have hk := TFlat.wfCheck_assumeElim hwf.2
    dsimp only [TFlat.assumeElim]; split <;> simp_all [TFlat.wfCheck]
/-- Block-list companion of `TFlat.wfCheck_assumeElim`. -/
public theorem TBlocks.wfCheck_assumeElim {rs : List Ty} :
    {sig : List (List Ty)} → {Γ : List Ty} → {Δ : List (List Ty)} → {tb : TBlocks rs sig} →
    tb.wfCheck Γ Δ = true → tb.assumeElim.wfCheck Γ Δ = true
  | _, _, _, .nil, hwf => hwf | _, Γ, Δ, .cons b bs, hwf => by
    simp only [TBlocks.wfCheck, TBlocks.assumeElim, Bool.and_eq_true] at hwf ⊢
    exact ⟨TFlat.wfCheck_assumeElim hwf.1, TBlocks.wfCheck_assumeElim hwf.2⟩
end

/-- Soundness of semantic `.hlt` recognition on `TFlat`: `tf.isHlt = true` contradicts `wp`. -/
public theorem TFlat.isHlt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} (m : Mem 64) :
    (tf : TFlat rs) → tf.isHlt = true → wp Γ Q X (denote Val Cont tf vs ls) m → False
  | .hlt, _, hw => hw
  | .let_ op k, hk, hw => by
    dsimp only [denote] at hw; cases ha : denoteArgs vs op.args with
    | none => rw [ha] at hw; exact hw
    | some _ => rw [ha] at hw; exact op.code.wp_false _ (OpCode.wp_mono _ _ (fun _ =>
        TFlat.isHlt_wp m k hk) hw)
  | .load t a k, hk, hw => by
    dsimp only [denote] at hw; cases ha : denoteArg vs a with
    | none => rw [ha] at hw; exact hw
    | some _ => rw [ha] at hw; obtain ⟨_, _, hkv⟩ := hw; exact TFlat.isHlt_wp m k hk hkv
  | .store v a k, hk, hw => by
    dsimp only [denote] at hw; cases hv : denoteArg vs v <;> cases ha : denoteArg vs a <;>
      simp only [hv, ha] at hw <;> first | exact hw | exact TFlat.isHlt_wp _ k hk hw.2
  | .jnz c t e, hte, hw => by
    simp only [TFlat.isHlt, Bool.and_eq_true] at hte; dsimp only [denote] at hw
    cases hc : denoteArg vs c with
    | none => rw [hc] at hw; exact hw
    | some c' => rw [hc] at hw; cases hv : c'.val with
      | true => exact TFlat.isHlt_wp m t hte.1 (hw.1 hv)
      | false => exact TFlat.isHlt_wp m e hte.2 (hw.2 hv)
  | .group (sig := sig) _ k, hk, hw =>
    TFlat.isHlt_wp m k hk (hw (trueTupCont sig) (closed_trueTupCont Γ Q X _))

mutual
private theorem assumeElim_wp_aux_tf {Γ : Env} {rs : List Ty} :
    (tf : TFlat rs) → ∀ (Q : Post rs) (X : XPost) vs ls m,
    wp Γ Q X (denote Val Cont tf vs ls) m → wp Γ Q X (denote Val Cont tf.assumeElim vs ls) m
  | .let_ op k, Q, X, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢; cases ha : denoteArgs vs op.args with
    | none => rw [ha] at hw; split; exact hw; simpa [denote, ha] using hw
    | some args' =>
      rw [ha] at hw; dsimp only [wp] at hw ⊢; split
      · next hk => exact op.code.wp_false _ (Op.wp_mono (fun _ => TFlat.isHlt_wp m k.assumeElim hk)
          (Op.wp_mono (fun r hr => assumeElim_wp_aux_tf k Q X (pushTup r vs) ls m hr) hw))
      · simpa [denote, ha, wp] using
          Op.wp_mono (fun r => assumeElim_wp_aux_tf k Q X (pushTup r vs) ls m) hw
  | .roAddr _ _, _, _, _, _, _, hw | .fnAddr _ _, _, _, _, _, _, hw => False.elim hw
  | .load t a k, Q, X, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢; cases ha : denoteArg vs a with
    | none => rw [ha] at hw; split; exact hw; simpa [denote, ha] using hw
    | some _ =>
      rw [ha] at hw; obtain ⟨v, hv, hkv⟩ := hw; split
      · next hk => exact TFlat.isHlt_wp m _ hk (assumeElim_wp_aux_tf k Q X (⟨t, v⟩ :: vs) ls m hkv)
      · simpa [denote, ha] using ⟨v, hv, assumeElim_wp_aux_tf k Q X (⟨t, v⟩ :: vs) ls m hkv⟩
  | .store v a k, Q, X, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢; cases hv : denoteArg vs v with
    | none => rw [hv] at hw; split <;> simp [denote, hv, hw]
    | some _ => cases ha : denoteArg vs a with
      | none => rw [hv, ha] at hw; split <;> simp [denote, hv, ha, hw]
      | some _ =>
        simp only [hv, ha] at hw; split
        · next hk =>
          exact TFlat.isHlt_wp _ k.assumeElim hk (assumeElim_wp_aux_tf k Q X vs ls _ hw.2)
        · simpa [denote, hv, ha] using ⟨hw.1, assumeElim_wp_aux_tf k Q X vs ls _ hw.2⟩
  | .call f bs args k _, Q, X, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢; cases ha : denoteArgs vs args with
    | none => rw [ha] at hw; exact hw
    | some _ => rw [ha] at hw; obtain ⟨P, E, hΓ, hP, hE⟩ := hw; exact ⟨P, E, hΓ,
        fun r m' hr => assumeElim_wp_aux_tf k Q X (pushTup r vs) ls m' (hP r m' hr), hE⟩
  | .callTable tbl bs idx args k, Q, X, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢
    cases hi : denoteArg vs idx with
    | none => rw [hi] at hw; exact hw
    | some _ =>
      cases ha : denoteArgs vs args with
      | none => rw [hi, ha] at hw; exact hw
      | some _ =>
        rw [hi, ha] at hw; obtain ⟨f, hf, P, E, hΓ, hP, hE⟩ := hw
        exact ⟨f, hf, P, E, hΓ,
          fun r m' hr => assumeElim_wp_aux_tf k Q X (pushTup r vs) ls m' (hP r m' hr), hE⟩
  | .callInd fn _ args _, _, _, vs, _, _, hw => by
    dsimp only [denote] at hw
    cases hfn : denoteArg vs fn <;> simp only [hfn] at hw
    · exact False.elim hw
    · cases ha : denoteArgs vs args <;> simp only [ha] at hw <;> exact False.elim hw
  | .stackalloc size align ts body k, Q, X, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote, wp] at hw ⊢
    refine ⟨hw.1, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone₂ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wp Γ Q X (denote Val Cont k (pushTup res vs) ls) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm', assumeElim_wp_aux_tf k Q X (pushTup res vs) ls m' hkr⟩
    exact assumeElim_wp_aux_tf body
      (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
      (fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
      (⟨i64, p⟩ :: vs) [⟨ts, done⟩] m_all (hw.2 p bs hal hlen m_all hm done hdone₂)
  | .jnz c t e, Q, X, vs, ls, m, hw => by
    dsimp only [denote] at hw; cases hc : denoteArg vs c with
    | none => rw [hc] at hw; exact False.elim hw
    | some c' =>
      rw [hc] at hw; dsimp only [TFlat.assumeElim, TFlat.mkJnzAssume]; split <;> split
      · next he ht => cases hv : c'.val with
        | true =>
          exact TFlat.isHlt_wp m t.assumeElim ht (assumeElim_wp_aux_tf t Q X vs ls m (hw.1 hv))
        | false =>
          exact TFlat.isHlt_wp m e.assumeElim he (assumeElim_wp_aux_tf e Q X vs ls m (hw.2 hv))
      · next he _ => cases hv : c'.val with
        | true => exact assumeElim_wp_aux_tf t Q X vs ls m (hw.1 hv)
        | false =>
          exact False.elim (TFlat.isHlt_wp m _ he (assumeElim_wp_aux_tf _ Q X _ _ _ (hw.2 hv)))
      · next _ ht => cases hv : c'.val with
        | true =>
          exact False.elim (TFlat.isHlt_wp m _ ht (assumeElim_wp_aux_tf _ Q X _ _ _ (hw.1 hv)))
        | false => exact assumeElim_wp_aux_tf e Q X vs ls m (hw.2 hv)
      · simpa [denote, hc] using ⟨fun hv => assumeElim_wp_aux_tf t Q X vs ls m (hw.1 hv),
          fun hv => assumeElim_wp_aux_tf e Q X vs ls m (hw.2 hv)⟩
  | .jump _ _, _, _, _, _, _, hw | .ret _, _, _, _, _, _, hw
  | .exit _ _, _, _, _, _, _, hw | .hlt, _, _, _, _, _, hw => hw
  | .group (sig := sig) bodies k, Q, X, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim]; split
    · next hk => exact TFlat.isHlt_wp m k.assumeElim hk (assumeElim_wp_aux_tf k Q X vs
        (pushTup (trueTupCont sig) ls) m (hw (trueTupCont sig) (closed_trueTupCont Γ Q X _)))
    · intro Js hcl; exact assumeElim_wp_aux_tf k Q X vs (pushTup Js ls) m
        (hw Js (assumeElim_closed_aux_tb bodies Q X vs (pushTup Js ls) Js hcl))
private theorem assumeElim_closed_aux_tb {Γ : Env} {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → ∀ (Q : Post rs) (X : XPost) vs ls
    (Js : Tup Cont sig),
    Closed Γ Q X (denoteB Val Cont tb.assumeElim vs ls) Js →
    Closed Γ Q X (denoteB Val Cont tb vs ls) Js
  | _, .nil, _, _, _, _, (), hc => hc | _, .cons b bs, Q, X, vs, ls, (_, Js), hc =>
    ⟨fun xs m hb => hc.1 xs m (assumeElim_wp_aux_tf b Q X (pushTup xs vs) ls m hb),
      assumeElim_closed_aux_tb bs Q X vs ls Js hc.2⟩
end

/-- Weakest-precondition preservation for semantic `TFlat.assumeElim`. -/
public theorem TFlat.assumeElim_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (tf : TFlat rs) : ∀ vs ls m,
    wp Γ Q X (denote Val Cont tf vs ls) m → wp Γ Q X (denote Val Cont tf.assumeElim vs ls) m :=
  assumeElim_wp_aux_tf tf Q X

/-- Block-list companion of `TFlat.assumeElim_wp` for `Closed`. -/
public theorem TBlocks.assumeElim_closed {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : ∀ vs ls (Js : Tup Cont sig),
    Closed Γ Q X (denoteB Val Cont tb.assumeElim vs ls) Js →
    Closed Γ Q X (denoteB Val Cont tb vs ls) Js :=
  assumeElim_closed_aux_tb tb Q X

public theorem Func.assumeElim_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.assumeElim f).Wf := Func.wf_of_denote (TFlat.assumeElim (reifyFunc f)) rfl
public theorem Func.assumeElim_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.assumeElim f) xs m Q X :=
  TFlat.assumeElim_wp (reifyFunc f) (pushTup xs []) [] m (Func.renorm_spec hf h)
end LeanQbe.T
