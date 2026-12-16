module

public import LeanQbe.T.OptFlatBranchLemmas0
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.CondThreadOptLemmas2
import LeanQbe.T.OptFlatBranchShortcircuitLemmas

/-!
# Conditional Branch Threading Equivalence Proofs (`OptFlatBranchLemmas`)

Proves exact `=` correspondence (`std3` axioms only) between the native `TFlat` pass
`OptFlatBranch.condThreadPassFlat` and `Func.condThreadPass` (and re-exports
`OptFlatBranchLemmas0` for `tailDupFlat`):

* `OptFlatBranch.condThreadWithPlanFlat_eq`
* `OptFlatBranch.condThreadPassFlat_eq`
* `OptFlatBranch.denoteFunc_condThreadPassFlat`
* `OptFlatBranch.condThreadPassFlat_wfCheck`
* `OptFlatBranch.condThreadPassFlatFn_toFn` / `OptFlatBranch.condThreadPassFlatFn_wfCheck`
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatBranch

open OptFlatPlanKit
open OptFlatSimKit
open CondThreadOpt

/-! ## 1. `CTTarget`, `ValidLFlat`, `CTLabelFlat`, and `denote` Step Helpers -/

private theorem orel_isSome {α β : Type} {R : α → β → Prop} {o₁ : Option α} {o₂ : Option β}
    (ho : ORel R o₁ o₂) : o₁.isSome = o₂.isSome := by
  cases o₁ <;> cases o₂ <;> first | rfl | exact False.elim ho

private theorem orel_elim {α β : Type} {R : α → β → Prop} {o₁ : Option α} {o₂ : Option β}
    (ho : ORel R o₁ o₂) {P : Prop}
    (hnone : o₁ = none → o₂ = none → P)
    (hsome : ∀ a b, o₁ = some a → o₂ = some b → R a b → P) : P := by
  cases o₁ <;> cases o₂ <;>
    first | exact hnone rfl rfl | exact False.elim ho | exact hsome _ _ rfl rfl ho

private theorem orel_ite_some {α β : Type} {R : α → β → Prop} (c₁ c₂ : Bool)
    (hc : c₁ = c₂) (a : α) (b : β) (hab : c₂ = true → R a b) :
    ORel R (if c₁ then some a else none) (if c₂ then some b else none) := by
  subst hc; cases c₁ with | false => trivial | true => exact hab rfl

private theorem isSome_ite_some {α : Type} (c : Bool) (a : α) :
    (if c then some a else none).isSome = c := by
  cases c <;> rfl

private theorem emitCTTargetFlat_eq {rs ts : List Ty} (ovd old : Nat)
    (args : Tup (Arg (CTOptV K)) ts) (tgt : CTTarget K KL ts) :
    toTFlat (CTTarget.emit (rs := rs) args tgt) ovd old = emitCTTargetFlat ovd old args tgt := by
  cases tgt with
  | keep _ => dsimp only [CTTarget.emit, emitCTTargetFlat]; cases toRealArgs? args <;> rfl
  | dead => rfl
  | split m lT? lF? lD? =>
    dsimp only [CTTarget.emit, emitCTTargetFlat]
    cases getTupMem m args with
    | imm b => cases b with
      | true =>
        cases lT? with | none => rfl | some _ => cases toRealArgs? (dropTupMem m args) <;> rfl
      | false =>
        cases lF? with | none => rfl | some _ => cases toRealArgs? (dropTupMem m args) <;> rfl
    | var v? => cases v? with
      | none => rfl
      | some _ => cases lD? with
        | some _ => cases toRealArgs? args <;> rfl
        | none => cases lT? with
          | none => rfl
          | some _ => cases lF? with
            | none => rfl
            | some _ => cases toRealArgs? (dropTupMem m args) <;> rfl

/-- Validation-time simulation relation between `ValidLFlat` and `CondThreadOpt.ValidL`. -/
private def ValidLFlatMatch {rs ts : List Ty} (jl : ValidLFlat rs ts) (j : ValidL rs ts) : Prop :=
  jl.target = j.target ∧ ∀ args, jl.inlineOk? args = (j.inline? args).isSome

/-- Rewriter-time simulation relation between `CTLabelFlat` and `CTLabel K KL`. -/
private def CTLabelFlatMatch {rs ts : List Ty}
    (jl : CTLabelFlat rs ts) (j : CTLabel K KL rs ts) : Prop :=
  jl.target = j.target ∧
    ∀ ovd old args,
      ORel (fun tf e => tf = toTFlat e ovd old) (jl.inline? ovd old args) (j.inline? args)

private theorem CTLabelFlat_emitJump_eq {rs ts : List Ty} (tryInl : Bool)
    {jl : CTLabelFlat rs ts} {j : CTLabel K KL rs ts}
    (hm : CTLabelFlatMatch jl j) (ovd old : Nat) (args : Tup (Arg (CTOptV K)) ts) :
    toTFlat (j.emitJump tryInl args) ovd old = jl.emitJump tryInl ovd old args := by
  dsimp only [CTLabel.emitJump, CTLabelFlat.emitJump]
  cases tryInl with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hm.1]
    exact emitCTTargetFlat_eq ovd old args j.target
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact orel_elim (hm.2 ovd old args)
      (fun h1 h2 => by rw [h1, h2, hm.1]; exact emitCTTargetFlat_eq ovd old args j.target)
      (fun _ _ h1 h2 hr => by rw [h1, h2]; exact hr.symm)

private theorem mkFreshOptArg_eq_toOptArgTup (ts : List Ty) (inVD outVD : Nat) :
    mkFreshTup (fun _ _ od => Arg.var (some od)) ts inVD outVD =
      toOptArgTup (Tup.levels ts outVD) := by
  induction ts generalizing inVD outVD with
  | nil => rfl
  | cons _ _ ih => dsimp only [mkFreshTup, Tup.levels, toOptArgTup]; rw [ih]

private theorem trieCtxMatch_freshOpt {inVD : Nat} {inVE : Trie ((t : Ty) × Arg (CTOptV K) t)}
    {vs : List ((t : Ty) × Arg (CTOptV K) t)} (hmV : TrieCtxMatch inVD inVE vs)
    (ts : List Ty) (outVD : Nat) :
    TrieCtxMatch (inVD + ts.length)
      (insertFreshWith (fun _ _ od => Arg.var (some od)) inVD outVD ts inVE)
      (pushTup (toOptArgTup (Tup.levels ts outVD)) vs) := by
  have h := trieCtxMatch_insertFreshWith (fun _ _ od => Arg.var (some od)) hmV ts outVD
  rwa [mkFreshOptArg_eq_toOptArgTup] at h

private theorem tupFreshSomeOpt_eq (ts : List Ty) (xs : Tup K ts) (n : Nat) :
    tupFreshWith (fun x _ => Arg.var (some x)) ts xs n = toOptArgTup xs := by
  induction ts generalizing n with
  | nil => cases xs; rfl
  | cons _ _ ih => rcases xs with ⟨_, xs⟩; dsimp only [tupFreshWith, toOptArgTup]; rw [ih]

private theorem tupFreshUnitOpt_eq (ts : List Ty) (xs : Tup K ts) (n : Nat) :
    tupFreshWith (fun _ _ => Arg.var (some ())) ts xs n = toOptArgTup (Tup.units ts) := by
  induction ts generalizing n with
  | nil => cases xs; rfl
  | cons _ _ ih =>
    rcases xs with ⟨_, xs⟩; dsimp only [tupFreshWith, Tup.units, toOptArgTup]; rw [ih]

section DenoteSteps
variable {W : Ty → Type} {L : List Ty → Type} {rs : List Ty}
  {Γ : List Ty} {vs : List ((t : Ty) × Arg (CTOptV W) t)}
  {ls : List ((ts : List Ty) × L ts)}
  {inVD : Nat} {inVE : Trie ((t : Ty) × Arg (CTOptV W) t)}

private theorem denote_let_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    {ts : List Ty} {op : Op K ts} (ha : checkArgs Γ op.args = true) (k : TFlat rs) :
    denote (Arg (CTOptV W)) L (.let_ op k) vs ls =
      .let_ ⟨op.code, resolveEnvArgs inVD inVE op.args ctDflt⟩
        (fun xs => denote (Arg (CTOptV W)) L k (pushTup xs vs) ls) := by
  dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha ctDflt]

private theorem denote_load_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    (t : Ty) {a : Arg K i64} (ha : checkArg Γ i64 a = true) (k : TFlat rs) :
    denote (Arg (CTOptV W)) L (.load t a k) vs ls =
      .load t (resolveEnvArg inVD inVE a ctDflt)
        (fun v => denote (Arg (CTOptV W)) L k (⟨t, v⟩ :: vs) ls) := by
  dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha ctDflt]

private theorem denote_store_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    {t : Ty} {v : Arg K t} {a : Arg K i64} (hv : checkArg Γ t v = true)
    (ha : checkArg Γ i64 a = true) (k : TFlat rs) :
    denote (Arg (CTOptV W)) L (.store v a k) vs ls =
      .store (resolveEnvArg inVD inVE v ctDflt) (resolveEnvArg inVD inVE a ctDflt)
        (denote (Arg (CTOptV W)) L k vs ls) := by
  dsimp only [denote]
  rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv ctDflt,
    denoteArg_eq_some_resolveEnvArg hΓ hmV a ha ctDflt]

private theorem denote_call_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    (f : Sym) {as : List Ty} (bs : List Ty) {args : Tup (Arg K) as}
    (ha : checkArgs Γ args = true) (k : TFlat rs) (hint : InlineHint) :
    denote (Arg (CTOptV W)) L (.call f bs (hint := hint) args k) vs ls =
      .call f (bs := bs) (hint := hint) (resolveEnvArgs inVD inVE args ctDflt)
        (fun xs => denote (Arg (CTOptV W)) L k (pushTup xs vs) ls) := by
  dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha ctDflt]

private theorem denote_callTable_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    (tbl : CallTable) {as : List Ty} (bs : List Ty) {idx : Arg K i32} {args : Tup (Arg K) as}
    (hi : checkArg Γ i32 idx = true) (ha : checkArgs Γ args = true) (k : TFlat rs) :
    denote (Arg (CTOptV W)) L (.callTable tbl bs idx args k) vs ls =
      .callTable tbl (bs := bs) (resolveEnvArg inVD inVE idx ctDflt)
        (resolveEnvArgs inVD inVE args ctDflt)
        (fun xs => denote (Arg (CTOptV W)) L k (pushTup xs vs) ls) := by
  dsimp only [denote]
  rw [denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi ctDflt,
    denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha ctDflt]

private theorem denote_callInd_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    {as : List Ty} (bs : List Ty) {fn : Arg K i64} {args : Tup (Arg K) as}
    (hf : checkArg Γ i64 fn = true) (ha : checkArgs Γ args = true) (k : TFlat rs) :
    denote (Arg (CTOptV W)) L (.callInd fn bs args k) vs ls =
      .callInd (bs := bs) (resolveEnvArg inVD inVE fn ctDflt)
        (resolveEnvArgs inVD inVE args ctDflt)
        (fun xs => denote (Arg (CTOptV W)) L k (pushTup xs vs) ls) := by
  dsimp only [denote]
  rw [denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf ctDflt,
    denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha ctDflt]

private theorem denote_jnz_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    {c : Arg K .bool} (hc : checkArg Γ .bool c = true) (t e : TFlat rs) :
    denote (Arg (CTOptV W)) L (.jnz c t e) vs ls =
      .jnz (resolveEnvArg inVD inVE c ctDflt)
        (denote (Arg (CTOptV W)) L t vs ls) (denote (Arg (CTOptV W)) L e vs ls) := by
  dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc ctDflt]

private theorem denote_jump_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    {ts : List Ty} {j : Nat} {w : L ts} (hlk : lookupL ls ts j = some w)
    {args : Tup (Arg K) ts} (ha : checkArgs Γ args = true) :
    denote (Arg (CTOptV W)) L (TFlat.jump (rs := rs) j args) vs ls =
      .jump w (resolveEnvArgs inVD inVE args ctDflt) := by
  dsimp only [denote]; rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha ctDflt]

private theorem denote_ret_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    {vs' : Tup (Arg K) rs} (ha : checkArgs Γ vs' = true) :
    denote (Arg (CTOptV W)) L (.ret vs') vs ls = .ret (resolveEnvArgs inVD inVE vs' ctDflt) := by
  dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' ha ctDflt]

private theorem denote_exit_ct (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs)
    (f : Sym) {as : List Ty} {args : Tup (Arg K) as} (ha : checkArgs Γ args = true) :
    denote (Arg (CTOptV W)) L (TFlat.exit (rs := rs) f args) vs ls =
      .exit f (resolveEnvArgs inVD inVE args ctDflt) := by
  dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha ctDflt]

end DenoteSteps

/-! ## 2. `peelThreadHeadFlat`, `validateInlineFlat`, and `rewriteCTInlineFlat` Equivalence -/

private theorem peel_step {W : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {fuel : Nat} {res : Bool} {p : CTPlan} {tf : TFlat rs}
    {e' : Expr (Arg (CTOptV W)) (CTLabel W L rs) rs}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × Arg (CTOptV W) t)}
    {ls : List ((ts : List Ty) × CTLabel W L rs ts)}
    {inVD : Nat} {inVE : Trie ((t : Ty) × Arg (CTOptV W) t)}
    (hΓ : CtxTypes Γ vs) (hmV : TrieCtxMatch inVD inVE vs) (hwf : tf.wfCheck Γ Δ = true)
    (hden : denote (Arg (CTOptV W)) (CTLabel W L rs) tf vs ls = e')
    (hfl : peelThreadHeadFlat (fuel + 1) res p inVD inVE tf = (res, p, inVD, inVE, tf))
    (he : peelThreadHead (fuel + 1) res p e' = (res, p, e')) :
    ∃ Γ' vs',
      let r := peelThreadHeadFlat (fuel + 1) res p inVD inVE tf
      CtxTypes Γ' vs' ∧ TrieCtxMatch r.2.2.1 r.2.2.2.1 vs' ∧
        r.2.2.2.2.wfCheck Γ' Δ = true ∧
        peelThreadHead (fuel + 1) res p (denote (Arg (CTOptV W)) (CTLabel W L rs) tf vs ls) =
          (r.1, r.2.1, denote (Arg (CTOptV W)) (CTLabel W L rs) r.2.2.2.2 vs' ls) := by
  rw [hfl]; refine ⟨Γ, vs, hΓ, hmV, hwf, ?_⟩; dsimp only; rw [hden]; exact he

private theorem peelThreadHeadFlat_eq {W : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fuel : Nat) (res : Bool) (p : CTPlan) (tf : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × Arg (CTOptV W) t)}
    {ls : List ((ts : List Ty) × CTLabel W L rs ts)}
    {inVD : Nat} {inVE : Trie ((t : Ty) × Arg (CTOptV W) t)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hwf : tf.wfCheck Γ Δ = true) :
    ∃ Γ' vs',
      let r := peelThreadHeadFlat fuel res p inVD inVE tf
      CtxTypes Γ' vs' ∧ TrieCtxMatch r.2.2.1 r.2.2.2.1 vs' ∧
        r.2.2.2.2.wfCheck Γ' Δ = true ∧
        peelThreadHead fuel res p (denote (Arg (CTOptV W)) (CTLabel W L rs) tf vs ls) =
          (r.1, r.2.1, denote (Arg (CTOptV W)) (CTLabel W L rs) r.2.2.2.2 vs' ls) := by
  induction fuel generalizing res p tf Γ vs inVD inVE with
  | zero => exact ⟨Γ, vs, hΓ, hmV, hwf, rfl⟩
  | succ fuel ih =>
    cases p with
    | leaf | jump _ | group _ _ _ => exact peel_step hΓ hmV hwf rfl rfl rfl
    | node1 pk =>
      cases tf with
      | let_ op k =>
        obtain ⟨ha, hk⟩ := wf_let hwf
        dsimp only [peelThreadHeadFlat]
        cases hev : evalThreadLet? op.code (flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt))
        · refine ⟨Γ, vs, hΓ, hmV, hwf, ?_⟩
          rw [denote_let_ct hΓ hmV ha]; dsimp only [peelThreadHead]; rw [hev]
        · rename_i out
          rw [denote_let_ct hΓ hmV ha]; dsimp only [peelThreadHead]; rw [hev]
          exact ih res pk k (ctxTypes_pushTup_rev out hΓ) (trieCtxMatch_insertTupEnv hmV out) hk
      | roAddr _ _ | fnAddr _ _ | stackalloc _ _ _ _ _ | hlt | group _ _ =>
        exact peel_step hΓ hmV hwf rfl rfl rfl
      | load t _ k => exact peel_step hΓ hmV hwf (denote_load_ct hΓ hmV t (wf_load hwf).1 k) rfl rfl
      | store _ _ k =>
        obtain ⟨hv, ha, _⟩ := wf_store hwf
        exact peel_step hΓ hmV hwf (denote_store_ct hΓ hmV hv ha k) rfl rfl
      | call f bs _ k hint =>
        exact peel_step hΓ hmV hwf (denote_call_ct hΓ hmV f bs (wf_call hwf).1 k hint) rfl rfl
      | callTable tbl bs _ _ k =>
        obtain ⟨hi, ha, _⟩ := wf_callTable hwf
        exact peel_step hΓ hmV hwf (denote_callTable_ct hΓ hmV tbl bs hi ha k) rfl rfl
      | callInd _ bs _ k =>
        obtain ⟨hf, ha, _⟩ := wf_callInd hwf
        exact peel_step hΓ hmV hwf (denote_callInd_ct hΓ hmV bs hf ha k) rfl rfl
      | jnz _ t e => exact peel_step hΓ hmV hwf (denote_jnz_ct hΓ hmV (wf_jnz hwf).1 t e) rfl rfl
      | jump _ _ =>
        obtain ⟨hj, ha⟩ := wf_jump hwf
        obtain ⟨_, hlk⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hj)
        exact peel_step hΓ hmV hwf (denote_jump_ct hΓ hmV hlk ha) rfl rfl
      | ret _ => exact peel_step hΓ hmV hwf (denote_ret_ct hΓ hmV hwf) rfl rfl
      | exit _ _ => exact peel_step hΓ hmV hwf (denote_exit_ct hΓ hmV _ hwf) rfl rfl
    | node2 pt pe =>
      cases tf with
      | jnz c t e =>
        obtain ⟨hc, ht, he⟩ := wf_jnz hwf
        dsimp only [peelThreadHeadFlat]
        cases hc' : flattenArg (resolveEnvArg inVD inVE c ctDflt) with
        | imm b =>
          rw [denote_jnz_ct hΓ hmV hc]; dsimp only [peelThreadHead]; rw [hc']
          cases b with
          | true => exact ih true pt t hΓ hmV ht
          | false => exact ih true pe e hΓ hmV he
        | var _ =>
          refine ⟨Γ, vs, hΓ, hmV, hwf, ?_⟩
          rw [denote_jnz_ct hΓ hmV hc]; dsimp only [peelThreadHead]; rw [hc']
      | roAddr _ _ | fnAddr _ _ | stackalloc _ _ _ _ _ | hlt | group _ _ =>
        exact peel_step hΓ hmV hwf rfl rfl rfl
      | let_ _ k => exact peel_step hΓ hmV hwf (denote_let_ct hΓ hmV (wf_let hwf).1 k) rfl rfl
      | load t _ k => exact peel_step hΓ hmV hwf (denote_load_ct hΓ hmV t (wf_load hwf).1 k) rfl rfl
      | store _ _ k =>
        obtain ⟨hv, ha, _⟩ := wf_store hwf
        exact peel_step hΓ hmV hwf (denote_store_ct hΓ hmV hv ha k) rfl rfl
      | call f bs _ k hint =>
        exact peel_step hΓ hmV hwf (denote_call_ct hΓ hmV f bs (wf_call hwf).1 k hint) rfl rfl
      | callTable tbl bs _ _ k =>
        obtain ⟨hi, ha, _⟩ := wf_callTable hwf
        exact peel_step hΓ hmV hwf (denote_callTable_ct hΓ hmV tbl bs hi ha k) rfl rfl
      | callInd _ bs _ k =>
        obtain ⟨hf, ha, _⟩ := wf_callInd hwf
        exact peel_step hΓ hmV hwf (denote_callInd_ct hΓ hmV bs hf ha k) rfl rfl
      | jump _ _ =>
        obtain ⟨hj, ha⟩ := wf_jump hwf
        obtain ⟨_, hlk⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hj)
        exact peel_step hΓ hmV hwf (denote_jump_ct hΓ hmV hlk ha) rfl rfl
      | ret _ => exact peel_step hΓ hmV hwf (denote_ret_ct hΓ hmV hwf) rfl rfl
      | exit _ _ => exact peel_step hΓ hmV hwf (denote_exit_ct hΓ hmV _ hwf) rfl rfl

private theorem validateInlineFlat_zero {W : Ty → Type} {LFlat L : List Ty → Type} {rs : List Ty}
    (checkJ : ∀ {ts : List Ty}, LFlat ts → Tup (Arg (CTOptV W)) ts → Bool)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × LFlat ts)) (plan : CTPlan)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg (CTOptV W) t)) (tf : TFlat rs)
    (e : Expr (Arg (CTOptV W)) (CTLabel W L rs) rs) :
    validateInlineFlat checkJ inLD inLE 0 plan inVD inVE tf = validateInline 0 plan e := by
  cases plan <;> rfl

private theorem validateInlineFlat_eq {W : Ty → Type} {LFlat L : List Ty → Type} {rs : List Ty}
    (R : (ts : List Ty) → LFlat ts → CTLabel W L rs ts → Prop)
    (checkJ : ∀ {ts : List Ty}, LFlat ts → Tup (Arg (CTOptV W)) ts → Bool)
    (hJ : ∀ {ts jl j a}, R ts jl j → checkJ jl a = (j.target.canEmit a || (j.inline? a).isSome))
    (budget : Nat) (plan : CTPlan) (tf : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × Arg (CTOptV W) t)}
    {ls : List ((ts : List Ty) × CTLabel W L rs ts)}
    {inVD inLD : Nat} {inVE : Trie ((t : Ty) × Arg (CTOptV W) t)}
    {inLE : Trie ((ts : List Ty) × LFlat ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hmL : TrieRelMatch R inLD inLE ls) (hwf : tf.wfCheck Γ Δ = true) :
    validateInlineFlat checkJ inLD inLE budget plan inVD inVE tf =
      validateInline budget plan (denote (Arg (CTOptV W)) (CTLabel W L rs) tf vs ls) := by
  refine (relSim_mutual (rs := rs)
    (W := Arg (CTOptV W)) (L₁ := LFlat) (L₂ := CTLabel W L rs) (S := Nat × CTPlan) (SB := Unit)
    (LR := fun Δ inLD inLE ls => CtxTypes Δ ls ∧ TrieRelMatch R inLD inLE ls)
    (P := fun s tf _ _ vs ls inVD inVE inLD inLE _ _ =>
      validateInlineFlat checkJ inLD inLE s.1 s.2 inVD inVE tf =
        validateInline s.1 s.2 (denote (Arg (CTOptV W)) (CTLabel W L rs) tf vs ls))
    (PB := fun _ _ _ _ _ _ _ _ _ _ _ _ => True) ⟨
    @fun ts _ _ _ _ inVD _ _ _ inVE _ ⟨b, plan⟩ op k hΓ _ hmV hlr hwf ih => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b =>
        obtain ⟨ha, hk⟩ := wf_let hwf; rw [denote_let_ct hΓ hmV ha]
        cases plan with
        | node1 pk =>
          dsimp only [validateInlineFlat, validateInline]
          cases evalThreadLet? op.code (flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)) with
          | some out =>
            exact ih (outVD' := 0) (outLD' := 0) (b + 1, pk) (ctxTypes_pushTup_rev out hΓ)
              (trieCtxMatch_insertTupEnv hmV out) hlr hk
          | none =>
            exact congrArg (Option.map (· + 1)) (ih (outVD' := 0) (outLD' := 0) (b, pk)
              (ctxTypes_pushTup_rev (noneArgTup ts) hΓ)
              (trieCtxMatch_insertTupEnv hmV (noneArgTup ts)) hlr hk)
        | _ => rfl,
    fun ⟨b, plan⟩ _ k hΓ _ hmV hlr hwf ih => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b => cases plan with
        | node1 pk =>
          exact congrArg (Option.map (· + 1)) (ih (outVD' := 0) (outLD' := 0) (b, pk)
            (.cons hΓ) (hmV.cons i64 (Arg.var none)) hlr hwf)
        | _ => rfl,
    fun ⟨b, plan⟩ _ k hΓ _ hmV hlr hwf ih => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b => cases plan with
        | node1 pk =>
          exact congrArg (Option.map (· + 1)) (ih (outVD' := 0) (outLD' := 0) (b, pk)
            (.cons hΓ) (hmV.cons i64 (Arg.var none)) hlr hwf)
        | _ => rfl,
    fun ⟨b, plan⟩ t a k hΓ _ hmV hlr hwf ih => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b =>
        obtain ⟨ha, hk⟩ := wf_load hwf; rw [denote_load_ct hΓ hmV t ha]
        cases plan with
        | node1 pk =>
          exact congrArg (Option.map (· + 1))
            (ih (outVD' := 0) (outLD' := 0) (b, pk) (.cons hΓ) (hmV.cons t (Arg.var none)) hlr hk)
        | _ => rfl,
    fun ⟨b, plan⟩ v a k hΓ _ hmV hlr hwf ih => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b =>
        obtain ⟨hv, ha, hk⟩ := wf_store hwf; rw [denote_store_ct hΓ hmV hv ha]
        cases plan with
        | node1 pk =>
          exact congrArg (Option.map (· + 1)) (ih (outVD' := 0) (outLD' := 0) (b, pk) hΓ hmV hlr hk)
        | _ => rfl,
    fun ⟨b, plan⟩ _ bs args k hΓ _ hmV hlr hwf ih => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b =>
        obtain ⟨ha, hk⟩ := wf_call hwf; rw [denote_call_ct hΓ hmV _ bs ha]
        cases plan with
        | node1 pk =>
          exact congrArg (Option.map (· + 1)) (ih (outVD' := 0) (outLD' := 0) (b, pk)
            (ctxTypes_pushTup_rev (noneArgTup bs) hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk)
        | _ => rfl,
    fun ⟨b, plan⟩ _ bs idx args k hΓ _ hmV hlr hwf ih => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b =>
        obtain ⟨hi, ha, hk⟩ := wf_callTable hwf; rw [denote_callTable_ct hΓ hmV _ bs hi ha]
        cases plan with
        | node1 pk =>
          exact congrArg (Option.map (· + 1)) (ih (outVD' := 0) (outLD' := 0) (b, pk)
            (ctxTypes_pushTup_rev (noneArgTup bs) hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk)
        | _ => rfl,
    fun ⟨b, plan⟩ fn bs args k hΓ _ hmV hlr hwf ih => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b =>
        obtain ⟨hf, ha, hk⟩ := wf_callInd hwf; rw [denote_callInd_ct hΓ hmV bs hf ha]
        cases plan with
        | node1 pk =>
          exact congrArg (Option.map (· + 1)) (ih (outVD' := 0) (outLD' := 0) (b, pk)
            (ctxTypes_pushTup_rev (noneArgTup bs) hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk)
        | _ => rfl,
    fun ⟨b, plan⟩ _ _ _ _ _ _ _ _ _ _ _ _ => by
      cases b with | zero => exact validateInlineFlat_zero .. | succ _ => cases plan <;> rfl,
    @fun _ _ vs ls inVD _ _ _ inVE _ ⟨b, plan⟩ c t e hΓ _ hmV _ hwf iht ihe => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ b =>
        obtain ⟨hc, ht, he⟩ := wf_jnz hwf; rw [denote_jnz_ct hΓ hmV hc]
        cases plan with
        | node2 pt pe =>
          dsimp only [validateInlineFlat, validateInline]
          cases flattenArg (resolveEnvArg inVD inVE c ctDflt) with
          | imm bVal =>
            cases bVal with | true => exact iht (b + 1, pt) ht | false => exact ihe (b + 1, pe) he
          | var _ =>
            dsimp only; rw [iht (b, pt) ht]
            cases validateInline b pt (denote (Arg (CTOptV W)) (CTLabel W L rs) t vs ls) with
            | none => rfl
            | some st => dsimp only [Bind.bind, Option.bind]; rw [ihe (b - st, pe) he]
        | _ => rfl,
    fun ⟨b, plan⟩ j args hΓ _ hmV hlr hwf => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ _ =>
        obtain ⟨hj, ha⟩ := wf_jump hwf
        obtain ⟨_, _, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hlr.1 hlr.2 hj
        rw [denote_jump_ct hΓ hmV hlk ha]
        cases plan with
        | jump _ =>
          dsimp only [validateInlineFlat, validateInline]; rw [hres]
          exact congrArg (fun b => if b then some 1 else none) (hJ hm)
        | _ => rfl,
    fun ⟨b, plan⟩ vs' hΓ _ hmV _ hwf => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ _ => rw [denote_ret_ct hΓ hmV hwf]; cases plan <;> rfl,
    fun ⟨b, plan⟩ _ args hΓ _ hmV _ hwf => by
      cases b with
      | zero => exact validateInlineFlat_zero ..
      | succ _ => rw [denote_exit_ct hΓ hmV _ hwf]; cases plan <;> rfl,
    fun ⟨b, plan⟩ _ _ _ _ _ => by
      cases b with | zero => exact validateInlineFlat_zero .. | succ _ => cases plan <;> rfl,
    fun ⟨b, plan⟩ _ _ _ _ _ _ _ _ _ => by
      cases b with | zero => exact validateInlineFlat_zero .. | succ _ => cases plan <;> rfl,
    fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ _ => trivial⟩).1 tf (budget, plan) hΓ hΔ hmV ⟨hΔ, hmL⟩ hwf
      (outVD := 0) (outLD := 0)

private theorem rewriteCTInlineFlat_eq {rs : List Ty} (plan : CTPlan) (tf : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × Arg (CTOptV K) t)}
    {ls : List ((ts : List Ty) × CTLabel K KL rs ts)}
    {inVD inLD outVD outLD : Nat}
    {inVE : Trie ((t : Ty) × Arg (CTOptV K) t)}
    {inLE : Trie ((ts : List Ty) × CTLabelFlat rs ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hmL : TrieRelMatch (fun _ => CTLabelFlatMatch (rs := rs)) inLD inLE ls)
    (hwf : tf.wfCheck Γ Δ = true) :
    toTFlat (rewriteCTInline plan (denote (Arg (CTOptV K)) (CTLabel K KL rs) tf vs ls))
        outVD outLD =
      rewriteCTInlineFlat inLD inLE plan inVD inVE outVD outLD tf := by
  refine (relSim_mutual (rs := rs)
    (W := Arg (CTOptV K)) (L₁ := CTLabelFlat rs) (L₂ := CTLabel K KL rs)
    (S := CTPlan) (SB := Unit)
    (LR := fun Δ inLD inLE ls =>
      CtxTypes Δ ls ∧ TrieRelMatch (fun _ => CTLabelFlatMatch (rs := rs)) inLD inLE ls)
    (P := fun plan tf _ _ vs ls inVD inVE inLD inLE outVD outLD =>
      toTFlat (rewriteCTInline plan (denote (Arg (CTOptV K)) (CTLabel K KL rs) tf vs ls))
          outVD outLD =
        rewriteCTInlineFlat inLD inLE plan inVD inVE outVD outLD tf)
    (PB := fun _ _ _ _ _ _ _ _ _ _ _ _ => True) ⟨
    @fun ts _ _ _ _ inVD outVD _ _ inVE _ plan op k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf; rw [denote_let_ct hΓ hmV ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases evalThreadLet? op.code (flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)) with
        | some out =>
          exact ih pk (ctxTypes_pushTup_rev out hΓ) (trieCtxMatch_insertTupEnv hmV out) hlr hk
        | none =>
          cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)) with
          | none => rfl
          | some _ =>
            exact congrArg (TFlat.let_ _)
              (ih pk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV ts outVD) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ outVD _ _ _ _ plan sym k hΓ _ hmV hlr hwf ih => by
      cases plan with
      | node1 pk =>
        exact congrArg (TFlat.roAddr sym)
          (ih pk (.cons hΓ) (hmV.cons i64 (Arg.var (some outVD))) hlr hwf)
      | _ => rfl,
    @fun _ _ _ _ _ outVD _ _ _ _ plan sym k hΓ _ hmV hlr hwf ih => by
      cases plan with
      | node1 pk =>
        exact congrArg (TFlat.fnAddr sym)
          (ih pk (.cons hΓ) (hmV.cons i64 (Arg.var (some outVD))) hlr hwf)
      | _ => rfl,
    @fun _ _ _ _ inVD outVD _ _ inVE _ plan t a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf; rw [denote_load_ct hΓ hmV t ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases toRealArg? (flattenArg (resolveEnvArg inVD inVE a ctDflt)) with
        | none => rfl
        | some _ =>
          exact congrArg (TFlat.load t _)
            (ih pk (.cons hΓ) (hmV.cons t (Arg.var (some outVD))) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ inVD _ _ _ inVE _ plan v a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf; rw [denote_store_ct hΓ hmV hv ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases toRealArg? (flattenArg (resolveEnvArg inVD inVE v ctDflt)) with
        | none => rfl
        | some _ => cases toRealArg? (flattenArg (resolveEnvArg inVD inVE a ctDflt)) with
          | none => rfl
          | some _ => exact congrArg (TFlat.store _ _) (ih pk hΓ hmV hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ inVD outVD _ _ inVE _ hint plan f bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf; rw [denote_call_ct hΓ hmV f bs ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) with
        | none => rfl
        | some _ =>
          exact congrArg (TFlat.call f bs _ · hint)
            (ih pk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV bs outVD) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ inVD outVD _ _ inVE _ plan tbl bs idx args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf; rw [denote_callTable_ct hΓ hmV tbl bs hi ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases toRealArg? (flattenArg (resolveEnvArg inVD inVE idx ctDflt)) with
        | none => rfl
        | some _ => cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) with
          | none => rfl
          | some _ =>
            exact congrArg (TFlat.callTable tbl bs _ _)
              (ih pk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV bs outVD) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ inVD outVD _ _ inVE _ plan fn bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf; rw [denote_callInd_ct hΓ hmV bs hf ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases toRealArg? (flattenArg (resolveEnvArg inVD inVE fn ctDflt)) with
        | none => rfl
        | some _ => cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) with
          | none => rfl
          | some _ =>
            exact congrArg (TFlat.callInd _ bs _)
              (ih pk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV bs outVD) hlr hk)
      | _ => rfl,
    fun plan _ _ _ _ _ _ _ _ _ _ _ _ => by cases plan <;> rfl,
    @fun _ _ _ _ inVD _ _ _ inVE _ plan c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf; rw [denote_jnz_ct hΓ hmV hc]
      cases plan with
      | node2 pt pe =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases flattenArg (resolveEnvArg inVD inVE c ctDflt) with
        | imm b => cases b with | true => exact iht pt ht | false => exact ihe pe he
        | var v? => cases v? with
          | none => rfl
          | some _ => dsimp only [toTFlat]; rw [iht pt ht, ihe pe he]
      | _ => rfl,
    @fun _ _ _ _ _ inVD outVD _ outLD inVE _ plan j args hΓ _ hmV hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, w₂, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hlr.1 hlr.2 hj
      rw [denote_jump_ct hΓ hmV hlk ha]
      cases plan with
      | jump _ =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]; rw [hres]; dsimp only; rw [hm.1]
        cases w₂.target.canEmit (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) with
        | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact emitCTTargetFlat_eq outVD outLD _ w₂.target
        | false =>
          rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
          exact orel_elim (hm.2 outVD outLD (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)))
            (fun h1 h2 => by rw [h1, h2]; rfl)
            (fun _ _ h1 h2 hr => by rw [h1, h2]; exact hr.symm)
      | _ => rfl,
    @fun _ _ _ _ inVD _ _ _ inVE _ plan vs' hΓ _ hmV _ hwf => by
      rw [denote_ret_ct hΓ hmV hwf]
      cases plan with
      | leaf =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE vs' ctDflt)) <;> rfl
      | _ => rfl,
    @fun _ _ _ _ _ inVD _ _ _ inVE _ plan _ args hΓ _ hmV _ hwf => by
      rw [denote_exit_ct hΓ hmV _ hwf]
      cases plan with
      | leaf =>
        dsimp only [rewriteCTInline, rewriteCTInlineFlat]
        cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) <;> rfl
      | _ => rfl,
    fun plan _ _ _ _ _ => by cases plan <;> rfl,
    fun plan _ _ _ _ _ _ _ _ _ => by cases plan <;> rfl,
    fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ _ => trivial⟩).1 tf plan hΓ hΔ hmV ⟨hΔ, hmL⟩ hwf

/-! ## 3. Shared Head-Inline Helper & `validateCTPlanFlat` Equivalence -/

private theorem peelValidate_eq {W : Ty → Type} {LFlat L : List Ty → Type} {rs ts : List Ty}
    (R : (ts' : List Ty) → LFlat ts' → CTLabel W L rs ts' → Prop)
    (checkJ : ∀ {ts' : List Ty}, LFlat ts' → Tup (Arg (CTOptV W)) ts' → Bool)
    (hJ : ∀ {ts' jl j a}, R ts' jl j → checkJ jl a = (j.target.canEmit a || (j.inline? a).isSome))
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × Arg (CTOptV W) t)} {ls : List ((ts' : List Ty) × CTLabel W L rs ts')}
    {inVD inLD : Nat} {inVE : Trie ((t : Ty) × Arg (CTOptV W) t)}
    {inLE : Trie ((ts' : List Ty) × LFlat ts')}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hmL : TrieRelMatch R inLD inLE ls) (pb : CTPlan) (b : TFlat rs)
    (hb : b.wfCheck (pushTypes ts Γ) Δ = true) (args : Tup (Arg (CTOptV W)) ts)
    (budgetFn : Bool → Nat) :
    let r := peelThreadHeadFlat 4 false pb (inVD + ts.length) (insertTupEnv inVD inVE args) b
    let resP := peelThreadHead 4 false pb
      (denote (Arg (CTOptV W)) (CTLabel W L rs) b (pushTup args vs) ls)
    ∃ Γ' vs', CtxTypes Γ' vs' ∧ TrieCtxMatch r.2.2.1 r.2.2.2.1 vs' ∧
      r.2.2.2.2.wfCheck Γ' Δ = true ∧
      resP = (r.1, r.2.1, denote (Arg (CTOptV W)) (CTLabel W L rs) r.2.2.2.2 vs' ls) ∧
      validateInlineFlat checkJ inLD inLE (budgetFn r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 =
        validateInline (budgetFn resP.1) resP.2.1 resP.2.2 := by
  obtain ⟨Γ', vs', hΓ', hmV', hwf', hpeel⟩ :=
    peelThreadHeadFlat_eq 4 false pb b (ctxTypes_pushTup_rev args hΓ) hΔ
      (trieCtxMatch_insertTupEnv hmV args) hb
  refine ⟨Γ', vs', hΓ', hmV', hwf', hpeel, ?_⟩
  rw [hpeel]
  exact validateInlineFlat_eq R checkJ hJ _ _ _ hΓ' hΔ hmV' hmL hwf'

private theorem validTargetsFlat_match {rs : List Ty} (acts : List BlockAct)
    (sig : List (List Ty)) :
    TRel (fun _ => ValidLFlatMatch (rs := rs))
      (validTargetsFlat acts sig) (validTargets acts sig) := by
  induction sig generalizing acts with
  | nil => exact .nil
  | cons _ _ ih => cases acts with
    | nil => exact .cons ⟨rfl, fun _ => rfl⟩ (ih [])
    | cons _ acts => exact .cons ⟨rfl, fun _ => rfl⟩ (ih acts)

private theorem tryMakeValidInlineFlat_match {rs ts : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × Arg (CTOptV UnitV) t)}
    {ls : List ((ts' : List Ty) × ValidL rs ts')}
    {inVD inLD : Nat}
    {inVE : Trie ((t : Ty) × Arg (CTOptV UnitV) t)}
    {inLE : Trie ((ts' : List Ty) × ValidLFlat rs ts')}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hmL : TrieRelMatch (fun _ => ValidLFlatMatch (rs := rs)) inLD inLE ls)
    (act : BlockAct) (pb : CTPlan) (b : TFlat rs) (hb : b.wfCheck (pushTypes ts Γ) Δ = true)
    {lF : ValidLFlat rs ts} {lP : ValidL rs ts} (hl : ValidLFlatMatch lF lP) :
    ValidLFlatMatch (tryMakeValidInlineFlat inVD inVE inLD inLE act pb b lF)
      (tryMakeInlineLabel act pb (fun args => denote (Arg (CTOptV UnitV)) (ValidL rs) b
        (pushTup args vs) ls) lP) := by
  have hJ : ∀ {ts' : List Ty} {jl : ValidLFlat rs ts'} {j : ValidL rs ts'}
      {a : Tup (Arg (CTOptV UnitV)) ts'},
      ValidLFlatMatch jl j → (jl.target.canEmit a || jl.inlineOk? a) =
        (j.target.canEmit a || (j.inline? a).isSome) := fun hm => by rw [hm.1, hm.2 _]
  have hvalid : ∀ (needRes : Bool) (budgetFn : Bool → Nat) (args : Tup (Arg (CTOptV UnitV)) ts),
      let r := peelThreadHeadFlat 4 false pb (inVD + ts.length) (insertTupEnv inVD inVE args) b
      let resP := peelThreadHead 4 false pb
        (denote (Arg (CTOptV UnitV)) (ValidL rs) b (pushTup args vs) ls)
      ((!needRes || r.1) &&
          (validateInlineFlat (fun jl a => jl.target.canEmit a || jl.inlineOk? a)
            inLD inLE (budgetFn r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2).isSome) =
      (if (!needRes || resP.1) && (validateInline (budgetFn resP.1) resP.2.1 resP.2.2).isSome
        then some (rewriteCTInline resP.2.1 resP.2.2) else none).isSome := by
    intro needRes budgetFn args
    obtain ⟨_, _, _, _, _, hpeel, hval⟩ := peelValidate_eq
      (fun _ => ValidLFlatMatch (rs := rs)) _ hJ hΓ hΔ hmV hmL pb b hb args budgetFn
    dsimp only; rw [isSome_ite_some, hval, hpeel]
  cases act with
  | keep _ bInl => cases bInl with
    | false => exact hl
    | true =>
      refine ⟨hl.1, fun args => ?_⟩
      have h := hvalid false (fun res => if res then 8 else 3) args
      dsimp only [Bool.not_false, Bool.true_and] at h; exact h
  | splitBool _ _ _ _ inlT inlF =>
    dsimp only [tryMakeValidInlineFlat, tryMakeInlineLabel]
    cases inlT || inlF with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact hl
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      refine ⟨hl.1, fun args => ?_⟩
      have h := hvalid true (fun _ => 8) args
      dsimp only [Bool.not_true, Bool.false_or] at h; exact h

private theorem attachInlinesGen_match {W : Ty → Type} {LFlat L : List Ty → Type} {rs : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × Arg (CTOptV W) t)}
    {ls : List ((ts : List Ty) × CTLabel W L rs ts)}
    (R : (ts : List Ty) → LFlat ts → CTLabel W L rs ts → Prop)
    (tryF : ∀ {ts : List Ty}, BlockAct → CTPlan → TFlat rs → LFlat ts → LFlat ts)
    (attachF : List BlockAct → CTPlanB → ∀ {sig : List (List Ty)},
      TBlocks rs sig → Tup LFlat sig → Tup LFlat sig)
    (hNilActs : ∀ {ts : List Ty} {sig : List (List Ty)} (pbs : CTPlanB)
      (b : TFlat rs) (bs : TBlocks rs sig) (l : LFlat ts) (ls : Tup LFlat sig),
      attachF [] pbs (.cons b bs) (l, ls) = (l, attachF [] .nil bs ls))
    (hNilPbs : ∀ {ts : List Ty} {sig : List (List Ty)} (acts : List BlockAct)
      (b : TFlat rs) (bs : TBlocks rs sig) (l : LFlat ts) (ls : Tup LFlat sig),
      attachF acts .nil (.cons b bs) (l, ls) = (l, attachF [] .nil bs ls))
    (hCons : ∀ {ts : List Ty} {sig : List (List Ty)}
      (a : BlockAct) (acts : List BlockAct) (pb : CTPlan) (pbs : CTPlanB)
      (b : TFlat rs) (bs : TBlocks rs sig) (l : LFlat ts) (ls : Tup LFlat sig),
      attachF (a :: acts) (.cons pb pbs) (.cons b bs) (l, ls) =
        (tryF a pb b l, attachF acts pbs bs ls))
    (htry : ∀ {ts : List Ty} (a : BlockAct) (pb : CTPlan) (b : TFlat rs),
      b.wfCheck (pushTypes ts Γ) Δ = true → ∀ {lF : LFlat ts} {lP : CTLabel W L rs ts},
      R ts lF lP → R ts (tryF a pb b lF) (tryMakeInlineLabel a pb
        (fun args => denote (Arg (CTOptV W)) (CTLabel W L rs) b (pushTup args vs) ls) lP))
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)} (tb : TBlocks rs sig)
    {lsF : Tup LFlat sig} {lsP : Tup (CTLabel W L rs) sig}
    (hrel : TRel R lsF lsP) (hwf : tb.wfCheck Γ Δ = true) :
    TRel R (attachF acts pbs tb lsF)
      (attachInlines acts pbs (denoteB (Arg (CTOptV W)) (CTLabel W L rs) tb vs ls) lsP) := by
  induction sig generalizing acts pbs with
  | nil => cases tb; cases hrel; exact .nil
  | cons _ _ ih =>
    cases tb with | cons b bs =>
    cases hrel with | cons hl hls =>
    obtain ⟨hb, hbs⟩ := wf_cons hwf
    cases acts with
    | nil => rw [hNilActs]; exact .cons hl (ih [] .nil bs hls hbs)
    | cons a acts' => cases pbs with
      | nil => rw [hNilPbs]; exact .cons hl (ih [] .nil bs hls hbs)
      | cons pb pbs' =>
        rw [hCons]; dsimp only [denoteB, attachInlines]
        exact .cons (htry a pb b hb hl) (ih acts' pbs' bs hls hbs)

private theorem validateCTPlanFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD} {_outVD : Nat} {inLD} {_outLD : Nat} {inVE inLE}
      (plan : CTPlan),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧
        TrieRelMatch (fun _ => ValidLFlatMatch (rs := rs)) inLD inLE ls) →
      tf.wfCheck Γ Δ = true →
      validateCTPlanFlat plan inVD inVE inLD inLE tf =
        validateCTPlan plan (denote (Arg (CTOptV UnitV)) (ValidL rs) tf vs ls)) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD} {_outVD : Nat} {inLD} {_outLD : Nat} {inVE inLE}
      (sp : List BlockAct × CTPlanB),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧
        TrieRelMatch (fun _ => ValidLFlatMatch (rs := rs)) inLD inLE ls) →
      tb.wfCheck Γ Δ = true →
      validateCTBlocksFlat sp.1 sp.2 inVD inVE inLD inLE tb =
        validateCTBlocks sp.1 sp.2 (denoteB (Arg (CTOptV UnitV)) (ValidL rs) tb vs ls)) := by
  refine relSim_mutual
    (LR := fun Δ inLD inLE ls =>
      CtxTypes Δ ls ∧ TrieRelMatch (fun _ => ValidLFlatMatch (rs := rs)) inLD inLE ls) ⟨
    @fun ts _ _ _ _ inVD _ _ _ inVE _ plan op k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf; rw [denote_let_ct hΓ hmV ha]
      cases plan with
      | node1 pk =>
        dsimp only [validateCTPlanFlat, validateCTPlan]
        cases evalThreadLet? op.code (flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)) with
        | some out =>
          exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev out hΓ)
            (trieCtxMatch_insertTupEnv hmV out) hlr hk
        | none =>
          exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
            (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | _ => rfl,
    fun plan _ k hΓ _ hmV hlr hwf ih => by
      cases plan with
      | node1 pk =>
        exact ih (outVD' := 0) (outLD' := 0) pk (.cons hΓ)
          (hmV.cons i64 (Arg.var (some ()))) hlr hwf
      | _ => rfl,
    fun plan _ k hΓ _ hmV hlr hwf ih => by
      cases plan with
      | node1 pk =>
        exact ih (outVD' := 0) (outLD' := 0) pk (.cons hΓ)
          (hmV.cons i64 (Arg.var (some ()))) hlr hwf
      | _ => rfl,
    fun plan t a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf; rw [denote_load_ct hΓ hmV t ha]
      cases plan with
      | node1 pk =>
        exact ih (outVD' := 0) (outLD' := 0) pk (.cons hΓ) (hmV.cons t (Arg.var (some ()))) hlr hk
      | _ => rfl,
    fun plan v a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf; rw [denote_store_ct hΓ hmV hv ha]
      cases plan with
      | node1 pk => exact ih (outVD' := 0) (outLD' := 0) pk hΓ hmV hlr hk
      | _ => rfl,
    fun plan _ bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf; rw [denote_call_ct hΓ hmV _ bs ha]
      cases plan with
      | node1 pk =>
        exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | _ => rfl,
    fun plan _ bs idx args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf; rw [denote_callTable_ct hΓ hmV _ bs hi ha]
      cases plan with
      | node1 pk =>
        exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | _ => rfl,
    fun plan fn bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf; rw [denote_callInd_ct hΓ hmV bs hf ha]
      cases plan with
      | node1 pk =>
        exact ih (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
          (trieCtxMatch_insertTupEnv hmV _) hlr hk
      | _ => rfl,
    fun plan _ _ ts body k hΓ _ hmV hlr hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      cases plan with
      | node2 pb pk =>
        have hmL' : TrieRelMatch (f₁ := ValidLFlat rs) (f₂ := ValidL rs)
            (fun ts => ValidLFlatMatch (rs := rs) (ts := ts)) 1
            (Trie.empty.insert 0 ⟨ts, (⟨.keep (), fun _ => false⟩ : ValidLFlat rs ts)⟩)
            ([⟨ts, (CTLabel.noInline (.keep ()) : ValidL rs ts)⟩] :
              List ((ts : List Ty) × ValidL rs ts)) :=
          (TrieRelMatch.empty (R := fun ts => ValidLFlatMatch (rs := rs) (ts := ts))).cons
            ⟨rfl, fun _ => rfl⟩
        exact congr (congrArg (· && ·)
            (ihb (outVD' := 0) (outLD' := 0) pb (.cons hΓ) (.cons .nil)
              (hmV.cons i64 (Arg.var (some ()))) ⟨.cons .nil, hmL'⟩ hb))
          (ihk (outVD' := 0) (outLD' := 0) pk (ctxTypes_pushTup_rev _ hΓ)
            (trieCtxMatch_insertTupEnv hmV _) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ inVD _ _ _ inVE _ plan c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf; rw [denote_jnz_ct hΓ hmV hc]
      cases plan with
      | node2 pt pe =>
        dsimp only [validateCTPlanFlat, validateCTPlan]
        cases flattenArg (resolveEnvArg inVD inVE c ctDflt) with
        | imm b => cases b with | true => exact iht pt ht | false => exact ihe pe he
        | var _ => dsimp only; rw [iht pt ht, ihe pe he]
      | _ => rfl,
    @fun _ _ _ _ _ inVD _ _ _ inVE _ plan j args hΓ _ hmV hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, w₂, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hlr.1 hlr.2 hj
      rw [denote_jump_ct hΓ hmV hlk ha]
      cases plan with
      | jump tryInl =>
        dsimp only [validateCTPlanFlat, validateCTPlan]; rw [hres]; dsimp only; rw [hm.1]
        cases tryInl with
        | false => rfl
        | true =>
          rw [hm.2 (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))]
          cases w₂.inline? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) <;> rfl
      | _ => rfl,
    fun plan vs' hΓ _ hmV _ hwf => by rw [denote_ret_ct hΓ hmV hwf]; cases plan <;> rfl,
    fun plan _ args hΓ _ hmV _ hwf => by rw [denote_exit_ct hΓ hmV _ hwf]; cases plan <;> rfl,
    fun plan _ _ _ _ _ => by cases plan <;> rfl,
    @fun sig _ Δ vs ls inVD outVD inLD outLD inVE inLE plan bodies k hΓ hΔ hmV hlr hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      cases plan with
      | group acts pbs pk =>
        have hno := validTargetsFlat_match (rs := rs) acts sig
        have hbody := attachInlinesGen_match (fun _ => ValidLFlatMatch (rs := rs))
          (tryMakeValidInlineFlat inVD inVE _ _) (attachValidInlinesFlat inVD inVE _ _)
          (fun pbs _ _ _ _ => by cases pbs <;> rfl) (fun acts _ _ _ _ => by cases acts <;> rfl)
          (fun _ _ _ _ _ _ _ _ => rfl)
          (tryMakeValidInlineFlat_match hΓ (ctxTypes_pushTup_rev _ hΔ) hmV
            (TrieRelMatch.pushTup hno hlr.2))
          acts pbs bodies hno hb
        have hmBody := TrieRelMatch.pushTup hbody hlr.2
        have hΔ' := ctxTypes_pushTup_rev
          (attachInlines acts pbs (denoteB (Arg (CTOptV UnitV)) (ValidL rs) bodies vs
            (pushTup (validTargets acts sig) ls)) (validTargets acts sig)) hΔ
        exact congr (congrArg (· && ·)
            (ihB (outLD' := outLD) (acts, pbs) hΔ' ⟨hΔ', hmBody⟩ hb))
          (ihK (outLD' := outLD) pk hΔ' ⟨hΔ', hmBody⟩ hk)
      | _ => rfl,
    fun ⟨acts, pbs⟩ _ _ _ _ _ => by cases pbs <;> cases acts <;> rfl,
    @fun ts _ _ _ _ _ _ _ _ _ _ _ ⟨acts, pbs⟩ b bs hΓ _ hmV hlr hwf ih ihs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      cases pbs with
      | nil => cases acts <;> rfl
      | cons pb pbs' => cases acts with
        | nil => rfl
        | cons a acts' =>
          have hrest := ihs (acts', pbs') hbs
          have hpb (args : Tup (Arg (CTOptV UnitV)) ts) :=
            ih (outVD' := 0) (outLD' := 0) pb (ctxTypes_pushTup_rev args hΓ)
              (trieCtxMatch_insertTupEnv hmV args) hlr hb
          cases a with
          | keep keepB allowThread => cases keepB with
            | false =>
              exact congrArg (validateAct ts (.keep false allowThread) && true && ·) hrest
            | true =>
              exact congr (congrArg (· && ·)
                (congrArg (validateAct ts (.keep true allowThread) && ·) (hpb _))) hrest
          | splitBool p keepT keepF keepDisp inlT inlF =>
            refine congr (congrArg (· && ·) (congrArg
              (validateAct ts (.splitBool p keepT keepF keepDisp inlT inlF) && ·) ?_)) hrest
            dsimp only
            cases splitMember? p ts with
            | none => exact hpb _
            | some m => dsimp only; rw [hpb _, hpb _]⟩

/-! ## 4. `rewriteCTFlat` Equivalence -/

private theorem toTBlocks_append {rs : List Ty} {s₁ s₂ : List (List Ty)}
    (b₁ : Blocks K KL rs s₁) (b₂ : Blocks K KL rs s₂) (vd ld : Nat) :
    toTBlocks (blocksAppend b₁ b₂) vd ld =
      tblocksAppend (toTBlocks b₁ vd ld) (toTBlocks b₂ vd ld) := by
  induction s₁ with
  | nil => cases b₁; rfl
  | cons _ _ ih =>
    cases b₁ with | cons _ b₁ =>
    dsimp only [blocksAppend, toTBlocks, tblocksAppend]; exact congrArg (TBlocks.cons _) (ih b₁)

private theorem toTBlocks_mkHltBlocks {rs : List Ty} (sig : List (List Ty)) (vd ld : Nat) :
    toTBlocks (mkHltBlocks (V := K) (L := KL) (rs := rs) sig) vd ld = mkHltTBlocks sig := by
  induction sig with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [mkHltBlocks, toTBlocks, toTFlat, mkHltTBlocks]
    exact congrArg (TBlocks.cons .hlt) ih

private theorem toTBlocks_condConsBlock {rs ts : List Ty} (b : Bool)
    (blk : Unit → Tup K ts → Expr K KL rs) {rest : List (List Ty)}
    (tl : Blocks K KL rs rest) (vd ld : Nat) :
    toTBlocks (condConsBlock b blk tl) vd ld =
      condConsTBlock b (fun () => toTFlat (blk () (Tup.levels ts vd)) (vd + ts.length) ld)
        (toTBlocks tl vd ld) := by
  cases b <;> rfl

private theorem toTBlocks_mkSplitBlocks {rs ts : List Ty} (m : Member .bool ts)
    (keepDisp keepT keepF : Bool) {lF : CTLabelFlat rs ts} {lP : CTLabel K KL rs ts}
    (htgt : lF.target = lP.target) (rwT rwF : Tup K (eraseMem m) → Expr K KL rs)
    (vd ld : Nat) :
    toTBlocks (mkSplitBlocks m keepDisp keepT keepF lP rwT rwF) vd ld =
      mkSplitBlocksFlat m keepDisp keepT keepF lF vd ld
        (toTFlat (rwT (Tup.levels (eraseMem m) vd)) (vd + (eraseMem m).length) ld)
        (toTFlat (rwF (Tup.levels (eraseMem m) vd)) (vd + (eraseMem m).length) ld) := by
  dsimp only [mkSplitBlocks, mkSplitBlocksFlat]
  rw [toTBlocks_condConsBlock, toTBlocks_condConsBlock, toTBlocks_condConsBlock]
  refine congrArg (condConsTBlock keepDisp · _) ?_
  funext (); rw [htgt]
  cases lP.target with
  | keep _ | dead => rfl
  | split _ lT? lF? _ => cases lT? <;> cases lF? <;> rfl

private theorem toTBlocks_mkSplitCurBlocks {rs ts : List Ty} (keepT keepF keepDisp : Bool)
    {lF : CTLabelFlat rs ts} {lP : CTLabel K KL rs ts} (htgt : lF.target = lP.target)
    (rwId : Tup K ts → Expr K KL rs)
    (rwSplit : (m : Member .bool ts) → Bool → Tup K (eraseMem m) → Expr K KL rs)
    (vd ld : Nat) (sp : Option (Member .bool ts)) :
    toTBlocks (mkSplitCurBlocks keepT keepF keepDisp lP rwId rwSplit sp) vd ld =
      mkSplitCurBlocksFlat keepT keepF keepDisp lF vd ld
        (toTFlat (rwId (Tup.levels ts vd)) (vd + ts.length) ld)
        (fun m bVal => toTFlat (rwSplit m bVal (Tup.levels (eraseMem m) vd))
          (vd + (eraseMem m).length) ld) sp := by
  cases sp with
  | none => rfl
  | some m => exact toTBlocks_mkSplitBlocks m keepDisp keepT keepF htgt _ _ vd ld

private theorem buildTargetsFlat_match {rs : List Ty} (acts : List BlockAct)
    (sig : List (List Ty)) (Js : Tup KL (threadSig acts sig)) :
    TRel (fun _ => CTLabelFlatMatch (rs := rs))
      (buildTargetsFlat acts sig Js) (buildTargets acts sig Js) := by
  induction sig generalizing acts with
  | nil => cases Js; exact .nil
  | cons _ _ ih => cases acts with
    | nil => rcases Js with ⟨_, js⟩; exact .cons ⟨rfl, fun _ _ _ => trivial⟩ (ih [] js)
    | cons _ acts =>
      dsimp only [buildTargetsFlat, buildTargets]
      exact .cons ⟨rfl, fun _ _ _ => trivial⟩ (ih acts _)

private theorem tryMakeInlineLabelFlat_match {rs ts : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × Arg (CTOptV K) t)}
    {ls : List ((ts' : List Ty) × CTLabel K KL rs ts')}
    {inVD inLD : Nat}
    {inVE : Trie ((t : Ty) × Arg (CTOptV K) t)}
    {inLE : Trie ((ts' : List Ty) × CTLabelFlat rs ts')}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hmL : TrieRelMatch (fun _ => CTLabelFlatMatch (rs := rs)) inLD inLE ls)
    (act : BlockAct) (pb : CTPlan) (b : TFlat rs) (hb : b.wfCheck (pushTypes ts Γ) Δ = true)
    {lF : CTLabelFlat rs ts} {lP : CTLabel K KL rs ts} (hl : CTLabelFlatMatch lF lP) :
    CTLabelFlatMatch (tryMakeInlineLabelFlat inVD inVE inLD inLE act pb b lF)
      (tryMakeInlineLabel act pb (fun args => denote (Arg (CTOptV K)) (CTLabel K KL rs) b
        (pushTup args vs) ls) lP) := by
  have hJ : ∀ {ts' : List Ty} {jl : CTLabelFlat rs ts'} {j : CTLabel K KL rs ts'}
      {a : Tup (Arg (CTOptV K)) ts'},
      CTLabelFlatMatch jl j → (jl.target.canEmit a || (jl.inline? 0 0 a).isSome) =
        (j.target.canEmit a || (j.inline? a).isSome) :=
    fun hm => by rw [hm.1, orel_isSome (hm.2 0 0 _)]
  have hcore : ∀ (needRes : Bool) (budgetFn : Bool → Nat) (ovd old : Nat)
      (args : Tup (Arg (CTOptV K)) ts),
      let r := peelThreadHeadFlat 4 false pb (inVD + ts.length) (insertTupEnv inVD inVE args) b
      let resP := peelThreadHead 4 false pb
        (denote (Arg (CTOptV K)) (CTLabel K KL rs) b (pushTup args vs) ls)
      ORel (fun tf e => tf = toTFlat e ovd old)
        (if (!needRes || r.1) &&
            (validateInlineFlat (fun jl a => jl.target.canEmit a || (jl.inline? 0 0 a).isSome)
              inLD inLE (budgetFn r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2).isSome
          then some (rewriteCTInlineFlat inLD inLE r.2.1 r.2.2.1 r.2.2.2.1 ovd old r.2.2.2.2)
          else none)
        (if (!needRes || resP.1) && (validateInline (budgetFn resP.1) resP.2.1 resP.2.2).isSome
          then some (rewriteCTInline resP.2.1 resP.2.2) else none) := by
    intro needRes budgetFn ovd old args
    obtain ⟨Γ', vs', hΓ', hmV', hwf', hpeel, hval⟩ := peelValidate_eq
      (fun _ => CTLabelFlatMatch (rs := rs)) _ hJ hΓ hΔ hmV hmL pb b hb args budgetFn
    exact orel_ite_some _ _ (by rw [hval, hpeel]) _ _ fun _ => by
      rw [hpeel]; exact (rewriteCTInlineFlat_eq _ _ hΓ' hΔ hmV' hmL hwf').symm
  cases act with
  | keep _ bInl => cases bInl with
    | false => exact hl
    | true =>
      refine ⟨hl.1, fun ovd old args => ?_⟩
      have h := hcore false (fun res => if res then 8 else 3) ovd old args
      dsimp only [Bool.not_false, Bool.true_and] at h; exact h
  | splitBool _ _ _ _ inlT inlF =>
    dsimp only [tryMakeInlineLabelFlat, tryMakeInlineLabel]
    cases inlT || inlF with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact hl
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      refine ⟨hl.1, fun ovd old args => ?_⟩
      have h := hcore true (fun _ => 8) ovd old args
      dsimp only [Bool.not_true, Bool.false_or] at h; exact h

private theorem rewriteCTFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (plan : CTPlan),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧
        TrieRelMatch (fun _ => CTLabelFlatMatch (rs := rs)) inLD inLE ls) →
      tf.wfCheck Γ Δ = true →
      toTFlat (rewriteCTAux plan (denote (Arg (CTOptV K)) (CTLabel K KL rs) tf vs ls))
          outVD outLD =
        rewriteCTFlat plan inVD inVE inLD inLE outVD outLD tf) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (sp : List BlockAct × CTPlanB),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧
        TrieRelMatch (fun _ => CTLabelFlatMatch (rs := rs)) inLD inLE ls) →
      tb.wfCheck Γ Δ = true →
      ∀ {lsF : Tup (CTLabelFlat rs) sig} {lsP : Tup (CTLabel K KL rs) sig},
        TRel (fun _ => CTLabelFlatMatch (rs := rs)) lsF lsP →
        toTBlocks (rewriteCTBlocks sp.1 sp.2
            (denoteB (Arg (CTOptV K)) (CTLabel K KL rs) tb vs ls) lsP) outVD outLD =
          rewriteCTBlocksFlat sp.1 sp.2 inVD inVE inLD inLE outVD outLD tb lsF) := by
  refine relSim_mutual
    (LR := fun Δ inLD inLE ls =>
      CtxTypes Δ ls ∧ TrieRelMatch (fun _ => CTLabelFlatMatch (rs := rs)) inLD inLE ls) ⟨
    @fun ts _ _ _ _ inVD outVD _ _ inVE _ plan op k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf; rw [denote_let_ct hΓ hmV ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases evalThreadLet? op.code (flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)) with
        | some out =>
          exact ih pk (ctxTypes_pushTup_rev out hΓ) (trieCtxMatch_insertTupEnv hmV out) hlr hk
        | none =>
          cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)) with
          | none => rfl
          | some _ =>
            exact congrArg (TFlat.let_ _)
              (ih pk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV ts outVD) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ outVD _ _ _ _ plan sym k hΓ _ hmV hlr hwf ih => by
      cases plan with
      | node1 pk =>
        exact congrArg (TFlat.roAddr sym)
          (ih pk (.cons hΓ) (hmV.cons i64 (Arg.var (some outVD))) hlr hwf)
      | _ => rfl,
    @fun _ _ _ _ _ outVD _ _ _ _ plan sym k hΓ _ hmV hlr hwf ih => by
      cases plan with
      | node1 pk =>
        exact congrArg (TFlat.fnAddr sym)
          (ih pk (.cons hΓ) (hmV.cons i64 (Arg.var (some outVD))) hlr hwf)
      | _ => rfl,
    @fun _ _ _ _ inVD outVD _ _ inVE _ plan t a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf; rw [denote_load_ct hΓ hmV t ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases toRealArg? (flattenArg (resolveEnvArg inVD inVE a ctDflt)) with
        | none => rfl
        | some _ =>
          exact congrArg (TFlat.load t _)
            (ih pk (.cons hΓ) (hmV.cons t (Arg.var (some outVD))) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ inVD _ _ _ inVE _ plan v a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf; rw [denote_store_ct hΓ hmV hv ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases toRealArg? (flattenArg (resolveEnvArg inVD inVE v ctDflt)) with
        | none => rfl
        | some _ => cases toRealArg? (flattenArg (resolveEnvArg inVD inVE a ctDflt)) with
          | none => rfl
          | some _ => exact congrArg (TFlat.store _ _) (ih pk hΓ hmV hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ inVD outVD _ _ inVE _ hint plan f bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf; rw [denote_call_ct hΓ hmV f bs ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) with
        | none => rfl
        | some _ =>
          exact congrArg (TFlat.call f bs _ · hint)
            (ih pk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV bs outVD) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ inVD outVD _ _ inVE _ plan tbl bs idx args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf; rw [denote_callTable_ct hΓ hmV tbl bs hi ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases toRealArg? (flattenArg (resolveEnvArg inVD inVE idx ctDflt)) with
        | none => rfl
        | some _ => cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) with
          | none => rfl
          | some _ =>
            exact congrArg (TFlat.callTable tbl bs _ _)
              (ih pk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV bs outVD) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ _ inVD outVD _ _ inVE _ plan fn bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf; rw [denote_callInd_ct hΓ hmV bs hf ha]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases toRealArg? (flattenArg (resolveEnvArg inVD inVE fn ctDflt)) with
        | none => rfl
        | some _ => cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) with
          | none => rfl
          | some _ =>
            exact congrArg (TFlat.callInd _ bs _)
              (ih pk (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV bs outVD) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ inVD outVD _ outLD inVE _ plan size align ts body k
        hΓ _ hmV hlr hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      cases plan with
      | node2 pb pk =>
        have hmL' : TrieRelMatch (f₁ := CTLabelFlat rs) (f₂ := CTLabel K KL rs)
            (fun ts => CTLabelFlatMatch (rs := rs) (ts := ts)) 1
            (Trie.empty.insert 0 ⟨ts, (CTLabelFlat.noInline (.keep 0) : CTLabelFlat rs ts)⟩)
            ([⟨ts, (CTLabel.noInline (.keep 0) : CTLabel K KL rs ts)⟩] :
              List ((ts : List Ty) × CTLabel K KL rs ts)) :=
          (TrieRelMatch.empty (R := fun ts => CTLabelFlatMatch (rs := rs) (ts := ts))).cons
            ⟨rfl, fun _ _ _ => trivial⟩
        exact congr (congrArg (TFlat.stackalloc size align ts)
            (ihb (outVD' := outVD + 1) (outLD' := 1) pb (.cons hΓ) (.cons .nil)
              (hmV.cons i64 (Arg.var (some outVD))) ⟨.cons .nil, hmL'⟩ hb))
          (ihk (outVD' := outVD + ts.length) (outLD' := outLD) pk
            (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV ts outVD) hlr hk)
      | _ => rfl,
    @fun _ _ _ _ inVD _ _ _ inVE _ plan c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf; rw [denote_jnz_ct hΓ hmV hc]
      cases plan with
      | node2 pt pe =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases flattenArg (resolveEnvArg inVD inVE c ctDflt) with
        | imm b => cases b with | true => exact iht pt ht | false => exact ihe pe he
        | var v? => cases v? with
          | none => rfl
          | some _ => dsimp only [toTFlat]; rw [iht pt ht, ihe pe he]
      | _ => rfl,
    @fun _ _ _ _ _ inVD outVD _ outLD inVE _ plan j args hΓ _ hmV hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, _, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hlr.1 hlr.2 hj
      rw [denote_jump_ct hΓ hmV hlk ha]
      cases plan with
      | jump tryInl =>
        dsimp only [rewriteCTAux, rewriteCTFlat]; rw [hres]
        exact CTLabelFlat_emitJump_eq tryInl hm outVD outLD _
      | _ => rfl,
    @fun _ _ _ _ inVD _ _ _ inVE _ plan vs' hΓ _ hmV _ hwf => by
      rw [denote_ret_ct hΓ hmV hwf]
      cases plan with
      | leaf =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE vs' ctDflt)) <;> rfl
      | _ => rfl,
    @fun _ _ _ _ _ inVD _ _ _ inVE _ plan _ args hΓ _ hmV _ hwf => by
      rw [denote_exit_ct hΓ hmV _ hwf]
      cases plan with
      | leaf =>
        dsimp only [rewriteCTAux, rewriteCTFlat]
        cases toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt)) <;> rfl
      | _ => rfl,
    fun plan _ _ _ _ _ => by cases plan <;> rfl,
    @fun sig _ Δ vs ls inVD outVD inLD outLD inVE inLE plan bodies k hΓ hΔ hmV hlr hwf
        ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      cases plan with
      | group acts pbs pk =>
        have hno :=
          buildTargetsFlat_match (rs := rs) acts sig (Tup.levels (threadSig acts sig) outLD)
        have hbody := attachInlinesGen_match (fun _ => CTLabelFlatMatch (rs := rs))
          (tryMakeInlineLabelFlat inVD inVE _ _) (attachInlinesFlat inVD inVE _ _)
          (fun pbs _ _ _ _ => by cases pbs <;> rfl) (fun acts _ _ _ _ => by cases acts <;> rfl)
          (fun _ _ _ _ _ _ _ _ => rfl)
          (tryMakeInlineLabelFlat_match hΓ (ctxTypes_pushTup_rev _ hΔ) hmV
            (TrieRelMatch.pushTup hno hlr.2))
          acts pbs bodies hno hb
        have hmBody := TrieRelMatch.pushTup hbody hlr.2
        have hΔ' := ctxTypes_pushTup_rev
          (attachInlines acts pbs (denoteB (Arg (CTOptV K)) (CTLabel K KL rs) bodies vs
            (pushTup (buildTargets acts sig (Tup.levels (threadSig acts sig) outLD)) ls))
            (buildTargets acts sig (Tup.levels (threadSig acts sig) outLD))) hΔ
        exact congr (congrArg TFlat.group
            (ihB (outLD' := outLD + (threadSig acts sig).length) (acts, pbs) hΔ'
              ⟨hΔ', hmBody⟩ hb hno))
          (ihK (outLD' := outLD + (threadSig acts sig).length) pk hΔ' ⟨hΔ', hmBody⟩ hk)
      | _ => rfl,
    @fun _ _ _ _ _ outVD _ outLD _ _ ⟨acts, pbs⟩ _ _ _ _ _ _ _ hrel => by
      cases hrel; cases pbs <;> exact toTBlocks_mkHltBlocks (threadSig acts []) outVD outLD,
    @fun ts _ _ _ vs ls inVD outVD inLD outLD inVE inLE ⟨acts, pbs⟩ b bs
        hΓ _ hmV hlr hwf ih ihs lsF lsP hrel => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf; cases hrel with | cons hl hls =>
      cases pbs with
      | nil => cases acts <;> exact toTBlocks_mkHltBlocks _ outVD outLD
      | cons pb pbs' => cases acts with
        | nil => exact toTBlocks_mkHltBlocks _ outVD outLD
        | cons a acts' =>
          refine (toTBlocks_append _ _ outVD outLD).trans
            (congr (congrArg tblocksAppend ?_) (ihs (acts', pbs') hbs hls))
          cases a with
          | keep keepB _ => cases keepB with
            | false => rfl
            | true =>
              exact congrArg (TBlocks.cons · .nil)
                (ih (outVD' := outVD + ts.length) (outLD' := outLD) pb
                  (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV ts outVD) hlr hb)
          | splitBool p keepT keepF keepDisp _ _ =>
            have h1 := toTBlocks_mkSplitCurBlocks keepT keepF keepDisp hl.1
              (fun xs => rewriteCTAux pb (denote (Arg (CTOptV K)) (CTLabel K KL rs) b
                (pushTup (toOptArgTup xs) vs) ls))
              (fun m bVal xs => rewriteCTAux pb (denote (Arg (CTOptV K)) (CTLabel K KL rs) b
                (pushTup (insertTupMem m (.imm bVal) (toOptArgTup xs)) vs) ls))
              outVD outLD (splitMember? p ts)
            refine h1.trans ?_
            rw [ih (outVD' := outVD + ts.length) (outLD' := outLD) pb
              (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_freshOpt hmV ts outVD) hlr hb]
            refine congrArg (mkSplitCurBlocksFlat keepT keepF keepDisp _ outVD outLD _ · _) ?_
            funext m bVal
            exact ih (outVD' := outVD + (eraseMem m).length) (outLD' := outLD) pb
              (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hb⟩

/-! ## 5. Public `condThreadPassFlat` Equivalence Theorems -/

/-- `condThreadWithPlanFlat as plan tf = reifyFunc (Func.condThreadWithPlan plan (denoteFunc tf))`
under `wfCheck = true`. -/
public theorem condThreadWithPlanFlat_eq {as rs : List Ty} (plan : CTPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    condThreadWithPlanFlat as plan tf =
      reifyFunc (Func.condThreadWithPlan plan (denoteFunc (as := as) tf)) := by
  dsimp only [condThreadWithPlanFlat, Func.condThreadWithPlan, reifyFunc]
  have hmUnit := trieCtxMatch_initEnv
    (fun {t} (_ : K t) _ => (Arg.var (some ()) : Arg (CTOptV UnitV) t)) as
  rw [tupFreshUnitOpt_eq] at hmUnit
  have hval : validateCTPlanFlat plan as.length
      (initEnv (fun {t} (_ : K t) _ => (Arg.var (some ()) : Arg (CTOptV UnitV) t)) as)
      0 Trie.empty tf =
      validateCTPlan plan (denoteFunc (as := as) tf (Arg (CTOptV UnitV)) (ValidL rs)
        (toOptArgTup (Tup.units as))) :=
    validateCTPlanFlat_both.1 tf plan
      (ctxTypes_pushTup_rev (toOptArgTup (Tup.units as)) .nil) .nil hmUnit
      ⟨.nil, TrieRelMatch.empty (fun _ => ValidLFlatMatch (rs := rs))⟩ hwf
      (_outVD := 0) (_outLD := 0)
  rw [hval]
  by_cases hval' : validateCTPlan plan (denoteFunc (as := as) tf (Arg (CTOptV UnitV)) (ValidL rs)
      (toOptArgTup (Tup.units as))) = true
  · rw [ite_eq_left hval', ite_eq_left hval']
    have hmK := trieCtxMatch_initEnv
      (fun {t} (x : K t) _ => (Arg.var (some x) : Arg (CTOptV K) t)) as
    rw [tupFreshSomeOpt_eq] at hmK
    exact (rewriteCTFlat_both.1 tf plan
      (ctxTypes_pushTup_rev (toOptArgTup (Tup.levels as 0)) .nil) .nil hmK
      ⟨.nil, TrieRelMatch.empty (fun _ => CTLabelFlatMatch (rs := rs))⟩ hwf
      (outVD := as.length) (outLD := 0)).symm
  · rw [ite_eq_right hval', ite_eq_right hval']
    exact (reifyFunc_denoteFunc_eq tf hwf).symm

/-- `condThreadPassOnceFlat` agrees with `Func.condThreadPassOnce` on `changed` and `.1`. -/
public theorem condThreadPassOnceFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (splitOnly : Bool := false) (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (condThreadPassOnceFlat as splitOnly tf).1 =
        reifyFunc (Func.condThreadPassOnce splitOnly (denoteFunc (as := as) tf)).1 ∧
      (condThreadPassOnceFlat as splitOnly tf).2 =
        (Func.condThreadPassOnce splitOnly (denoteFunc (as := as) tf)).2 := by
  dsimp only [condThreadPassOnceFlat, Func.condThreadPassOnce, Func.boolShortcircuit]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  cases (buildCTPlan [] tf (collectStats 0 tf).fst splitOnly).hasChanges with
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine ⟨?_, rfl⟩
    let plan := buildCTPlan [] tf (collectStats 0 tf).fst splitOnly
    rw [← condThreadWithPlanFlat_eq plan tf hwf]
    have hwf1 : (condThreadWithPlanFlat as plan tf).wfCheck (pushTypes as []) [] = true := by
      rw [condThreadWithPlanFlat_eq plan tf hwf]
      exact PassFlatKit.reifyFunc_wfCheck
        (Func.condThreadWithPlan_wf plan (Func.wf_of_denote tf rfl))
    exact (reifyFunc_denoteFunc_eq _ (boolShortcircuitFlat_wfCheck _ hwf1)).symm
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    exact ⟨(reifyFunc_denoteFunc_eq _ (boolShortcircuitFlat_wfCheck tf hwf)).symm, rfl⟩

/-- `condThreadPassFlat as tf = reifyFunc (Func.condThreadPass (denoteFunc tf))` under
`wfCheck = true`. -/
public theorem condThreadPassFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    condThreadPassFlat as tf =
      reifyFunc (Func.condThreadPass (denoteFunc (as := as) tf)) := by
  delta Func.condThreadPass; dsimp only [condThreadPassFlat]
  have h1 := condThreadPassOnceFlat_eq tf false hwf
  rw [h1.2]
  cases (Func.condThreadPassOnce false (denoteFunc (as := as) tf)).2 with
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hwf1 : (Func.condThreadPassOnce false (denoteFunc (as := as) tf)).1.Wf :=
      Func.condThreadPassOnce_wf false (Func.wf_of_denote tf rfl)
    have hwfFlat : (condThreadPassOnceFlat as false tf).1.wfCheck (pushTypes as []) [] = true := by
      rw [h1.1]; exact PassFlatKit.reifyFunc_wfCheck hwf1
    have h2 := condThreadPassOnceFlat_eq (condThreadPassOnceFlat as false tf).1 true hwfFlat
    rw [h2.1, h1.1]
    exact congrArg reifyFunc (congrArg (fun g => (Func.condThreadPassOnce true g).1)
      (Func.renorm_eq_self hwf1))
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    exact h1.1

public section
flat_pass_corollaries condThreadPassFlat, Func.condThreadPass, Func.condThreadPass_wf,
  condThreadPassFlat_eq, denoteFunc_condThreadPassFlat, condThreadPassFlat_wfCheck,
  condThreadPassFlatFn, condThreadPassFlatFn_toFn, condThreadPassFlatFn_wfCheck
end

end OptFlatBranch
end LeanQbe.T
