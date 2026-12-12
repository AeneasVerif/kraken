module

public import LeanQbe.T.IfOptLemmas1
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit

/-!
# Store-Sinking Diamond Hoisting `WP` Soundness

Split from `LeanQbe.T.IfOptLemmas` to keep every file `< 1,800` LOC.
Proves `hoistStoreTail_*_wp`, `hoistStoreStep_{taken,untaken_E,untaken_T}_wp`,
and `hoistStoreArms_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open IfOptImpl

namespace IfOptImpl

/-! ## Store-sinking `WP` helpers -/

private theorem iargGood_of_argRel {ρ : FEnv} {b : Nat} {G : Ctx (IVal Val) Val}
    (hG : IGood ρ b G) {t : Ty} {a₁ : Arg (IVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) : IArgGood ρ b a₁ a₂.val := by
  cases ha with
  | var hm => exact hG _ hm
  | imm _ => exact ⟨rfl, rfl, trivial⟩

private theorem fev_fupd_of_not_in {ρ : FEnv} {D : Nat → Bool} {t : Ty} (vn : Nat) (v : Val t)
    (hnot : D vn = false) :
    ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev (fupd ρ vn v) = fk.fev ρ
  | _, .var i, hi => by
    have hne : i ≠ vn := fun h => by subst h; simp [KeyIn, hnot] at hi
    exact fupd_ne ρ v hne
  | _, .imm _, _ => rfl

private theorem fev_fupdTup_of_disjoint {ρ : FEnv} {D : Nat → Bool} :
    {ts : List Ty} → (s : Nat) → (r : Tup Val ts) →
    (∀ i, s ≤ i → i < s + ts.length → D i = false) →
    ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev (fupdTup ρ s r) = fk.fev ρ
  | [], _, (), _, _, _, _ => rfl
  | _ :: ts, s, (v, r), hdisj, _, fk, hk => by
    have h1 := fev_fupdTup_of_disjoint (ρ := fupd ρ s v) (ts := ts) (s + 1) r
      (fun i hi1 hi2 => hdisj i (by omega) (by simp only [List.length_cons]; omega)) fk hk
    have h2 := fev_fupd_of_not_in (ρ := ρ) s v
      (hdisj s (Nat.le_refl _) (by simp only [List.length_cons]; omega)) fk hk
    have h0 : fk.fev (fupdTup (ts := _ :: ts) ρ s (v, r)) =
        fk.fev (fupdTup (fupd ρ s v) (s + 1) r) := by
      cases fk <;> rfl
    exact h0.trans (h1.trans h2)

private theorem fKeysEval_congr_in {D : Nat → Bool} {ρ ρ' : FEnv}
    (heq : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ' = fk.fev ρ) :
    {ts : List Ty} → {ks : Tup FKey ts} → fKeysIn D ks → fKeysEval ρ' ks = fKeysEval ρ ks
  | [], (), _ => rfl
  | _ :: _, (_, _), ⟨h1, h2⟩ => Prod.ext (heq _ h1) (fKeysEval_congr_in heq h2)

private theorem addKeys_disjoint_lt {D : Nat → Bool} {b : Nat} :
    {ts : List Ty} → {ks : Tup FKey ts} →
    fKeysLt b ks → (∀ i, D i = true → i < b) → ∀ i, addKeys D ks i = true → i < b
  | [], (), _, hD, i, hi => hD i hi
  | _ :: _, (k, ks), ⟨hk1, hk2⟩, hD, i, hi => by
    refine addKeys_disjoint_lt hk2 ?_ i hi
    intro j hj
    cases k with
    | imm _ => exact hD j hj
    | var v =>
      simp only [addKey, addVN, Bool.or_eq_true, beq_iff_eq] at hj
      rcases hj with hj | rfl
      · exact hD j hj
      · exact hk1

private theorem addKey_eq_of_keyIn {D : Nat → Bool} {u : Ty} :
    {k : FKey u} → KeyIn D k → ∀ i, addKey D k i = D i
  | .imm _, _, _ => rfl
  | .var v, hk, i => by
    dsimp only [addKey, addVN]
    by_cases h : i = v
    · subst h; simp only [KeyIn] at hk; simp [hk]
    · simp [h]

private theorem addKeys_congr {D₁ D₂ : Nat → Bool} (h : ∀ i, D₁ i = D₂ i) :
    {ts : List Ty} → (ks : Tup FKey ts) → ∀ i, addKeys D₁ ks i = addKeys D₂ ks i
  | [], (), i => h i
  | _ :: _, (k, ks), i => by
    dsimp only [addKeys]
    refine addKeys_congr (fun j => ?_) ks i
    cases k with
    | imm _ => exact h j
    | var v => simp only [addKey, addVN, h j]

private theorem addKeys_eq_of_fKeysIn {D : Nat → Bool} :
    {ts : List Ty} → {ks : Tup FKey ts} →
    fKeysIn D ks → ∀ i, addKeys D ks i = D i
  | [], (), _, _ => rfl
  | _ :: _, (k, ks), ⟨hk1, hk2⟩, i => by
    dsimp only [addKeys]
    exact (addKeys_congr (addKey_eq_of_keyIn hk1) ks i).trans (addKeys_eq_of_fKeysIn hk2 i)

private theorem addKeys_freshFKeys_spec :
    (ts : List Ty) → (D : Nat → Bool) → (s i : Nat) →
    addKeys D (freshFKeys ts s) i =
      (D i || (decide (s ≤ i) && decide (i < s + ts.length)))
  | [], D, s, i => by
    dsimp only [freshFKeys, addKeys, List.length_nil]
    cases D i with
    | true => simp
    | false =>
      have hzero : (decide (s ≤ i) && decide (i < s + 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [Bool.false_or, hzero]
  | _ :: ts, D, s, i => by
    dsimp only [freshFKeys, addKeys, addKey, addVN, List.length_cons]
    rw [addKeys_freshFKeys_spec ts _ (s + 1) i]
    dsimp only [addVN]
    cases D i with
    | true => simp
    | false =>
      simp only [Bool.false_or]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega

private theorem fKeysIn_freshFKeys_of_all {D : Nat → Bool} :
    (ts : List Ty) → (s : Nat) →
    (∀ i, s ≤ i → i < s + ts.length → D i = true) →
    fKeysIn D (freshFKeys ts s)
  | [], _, _ => trivial
  | _ :: ts, s, hall => by
    refine ⟨hall s (Nat.le_refl _) (by simp only [List.length_cons]; omega), ?_⟩
    exact fKeysIn_freshFKeys_of_all ts (s + 1)
      (fun i h1 h2 => hall i (by omega) (by simp only [List.length_cons]; omega))

private theorem fKeysIn_freshFKeys_addVN {D : Nat → Bool} {vn : Nat} :
    (ts : List Ty) → (s : Nat) → (vn < s ∨ s + ts.length ≤ vn) →
    fKeysIn (addVN D vn) (freshFKeys ts s) → fKeysIn D (freshFKeys ts s)
  | [], _, _, _ => trivial
  | _ :: ts, s, hdisj, ⟨h1, h2⟩ => by
    have hne : s ≠ vn := by simp only [List.length_cons] at hdisj; omega
    have h1' : D s = true := by
      simp only [KeyIn, addVN, Bool.or_eq_true, beq_iff_eq] at h1
      exact h1.resolve_right hne
    refine ⟨h1', fKeysIn_freshFKeys_addVN ts (s + 1) ?_ h2⟩
    simp only [List.length_cons] at hdisj; omega

private theorem fKeysIn_freshFKeys_addKeys_disjoint {D : Nat → Bool}
    {ts₀ : List Ty} {s₀ : Nat} :
    (ts : List Ty) → (s : Nat) → (s + ts.length ≤ s₀ ∨ s₀ + ts₀.length ≤ s) →
    fKeysIn (addKeys D (freshFKeys ts₀ s₀)) (freshFKeys ts s) →
    fKeysIn D (freshFKeys ts s)
  | [], _, _, _ => trivial
  | _ :: ts, s, hdisj, ⟨h1, h2⟩ => by
    simp only [KeyIn] at h1
    rw [addKeys_freshFKeys_spec] at h1
    have hnot : ¬ (s₀ ≤ s ∧ s < s₀ + ts₀.length) := by
      simp only [List.length_cons] at hdisj; omega
    have h1' : D s = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.resolve_right hnot
    refine ⟨h1', fKeysIn_freshFKeys_addKeys_disjoint ts (s + 1) ?_ h2⟩
    simp only [List.length_cons] at hdisj; omega

/-! ## Store-tail hoisting `WP` -/

private theorem hoistStoreTail_untaken_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) :
    ∀ (p : StoreTail) (next : Nat) {ρ : FEnv} {G : Ctx (IVal Val) Val}
      {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreTailSpec tgt p e₂ → IGood ρ next G →
    {cont : Nat → Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ next' ρ' args₁ vs₂, next ≤ next' →
      (∀ {u} (k : FKey u), k.FLt next → k.fev ρ' = k.fev ρ) →
      IArgsGood ρ' next' args₁ vs₂ → wp Γ Q X (cont next' args₁) m) →
    wp Γ Q X (hoistStoreTail jTs p next e₁ cont) m
  | .jump, next, ρ, _, _, _, _, hwf, hsp, hG, cont, hcont => by
    cases hwf with
    | @jump _ _ ts _ _ args₁ args₂ _ hargs =>
      cases tgt with
      | ret => exact False.elim hsp
      | jump j =>
        rcases hsp with ⟨rfl, rfl⟩
        rw [hoistStoreTail_jump_eq]
        exact hcont next ρ args₁ (vals args₂) (Nat.le_refl _) (fun _ _ => rfl)
          (IArgsGood.of_trel hG hargs)
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _
    | callTable _ _ _ _ | callInd _ _ _ | jnz _ _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _
    | group _ _ => exact False.elim (by cases tgt <;> exact hsp)
  | .ret, next, ρ, _, _, _, _, hwf, hsp, hG, cont, hcont => by
    cases hwf with
    | ret hvs =>
      cases tgt with
      | jump _ => exact False.elim hsp
      | ret =>
        rw [hoistStoreTail_ret_eq]
        exact hcont next ρ _ _ (Nat.le_refl _) (fun _ _ => rfl) (IArgsGood.of_trel hG hvs)
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _
    | callTable _ _ _ _ | callInd _ _ _ | jnz _ _ _
    | jump _ _ | exit _ _ | hlt | stackalloc _ _ _ _
    | group _ _ => exact False.elim (by cases tgt <;> exact hsp)
  | .let_ rest, next, ρ, _, _, _, _, hwf, hsp, hG, cont, hcont => by
    cases hwf with
    | let_ hop hk =>
      cases hop with
      | @mk _ _ code args₁ _ _ =>
        rcases hsp with ⟨hsafe, hsp'⟩
        dsimp only [hoistStoreTail, wp, Op.wp]
        refine OpCode.wp_of_isSafeOp code hsafe (vals (tupIOut args₁)) fun r => ?_
        refine hoistStoreTail_untaken_wp tgt rest (next + _) (hk (freshIVals _ r next) r)
          (hsp' r) (hG.freshIVals r) fun next' ρ' args₁ vs₂ hle hev hargs' => ?_
        refine hcont next' ρ' args₁ vs₂ (Nat.le_trans (Nat.le_add_right _ _) hle)
          (fun {u} k hk => ?_) hargs'
        exact (hev k (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r hk)
    | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp

private theorem hoistStoreTail_taken_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mIn mOut : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) :
    ∀ (p : StoreTail) (next : Nat) {ρ : FEnv} {G : Ctx (IVal Val) Val}
      {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreTailSpec tgt p e₂ → IGood ρ next G → wp Γ Q X e₂ mIn →
    {cont : Nat → Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ next' ρ' args₁ vs₂, next ≤ next' →
      (∀ {u} (k : FKey u), k.FLt next → k.fev ρ' = k.fev ρ) →
      IArgsGood ρ' next' args₁ vs₂ → tgt.wp Q vs₂ mIn → wp Γ Q X (cont next' args₁) mOut) →
    wp Γ Q X (hoistStoreTail jTs p next e₁ cont) mOut
  | .jump, next, ρ, _, _, _, _, hwf, hsp, hG, hwp, cont, hcont => by
    cases hwf with
    | @jump _ _ ts _ _ args₁ args₂ _ hargs =>
      cases tgt with
      | ret => exact False.elim hsp
      | jump j =>
        rcases hsp with ⟨rfl, rfl⟩
        rw [hoistStoreTail_jump_eq]
        dsimp only [wp] at hwp
        exact hcont next ρ args₁ (vals args₂) (Nat.le_refl _) (fun _ _ => rfl)
          (IArgsGood.of_trel hG hargs) hwp
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _
    | callTable _ _ _ _ | callInd _ _ _ | jnz _ _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _
    | group _ _ => exact False.elim (by cases tgt <;> exact hsp)
  | .ret, next, ρ, _, _, _, _, hwf, hsp, hG, hwp, cont, hcont => by
    cases hwf with
    | ret hvs =>
      cases tgt with
      | jump _ => exact False.elim hsp
      | ret =>
        rw [hoistStoreTail_ret_eq]
        dsimp only [wp] at hwp
        exact hcont next ρ _ _ (Nat.le_refl _) (fun _ _ => rfl) (IArgsGood.of_trel hG hvs) hwp
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _
    | callTable _ _ _ _ | callInd _ _ _ | jnz _ _ _
    | jump _ _ | exit _ _ | hlt | stackalloc _ _ _ _
    | group _ _ => exact False.elim (by cases tgt <;> exact hsp)
  | .let_ rest, next, ρ, _, _, _, _, hwf, hsp, hG, hwp, cont, hcont => by
    cases hwf with
    | let_ hop hk =>
      cases hop with
      | @mk _ _ code _ args₂ hargs =>
        rcases hsp with ⟨_, hsp'⟩
        dsimp only [hoistStoreTail, wp, Op.wp] at hwp ⊢
        rw [TRel.iout_vals hG hargs]
        refine OpCode.wp_mono code (vals args₂) (fun r hr => ?_) hwp
        refine hoistStoreTail_taken_wp tgt rest (next + _) (hk (freshIVals _ r next) r)
          (hsp' r) (hG.freshIVals r) hr fun next' ρ' args₁ vs₂ hle hev hargs' hj => ?_
        refine hcont next' ρ' args₁ vs₂ (Nat.le_trans (Nat.le_add_right _ _) hle)
          (fun {u} k hk => ?_) hargs' hj
        exact (hev k (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r hk)
    | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp

/-! ## Symbolic table soundness (`SymTblOk`, `LoadsMatchSym`, `PartialTblOk`) -/

@[expose] def SymTblOk (m : Mem 64) (ρ : FEnv) (tbl : SymTbl) : Prop :=
  (∀ e ∈ tbl.ops, ∀ {P : Tup Val e.ts → Prop},
    OpCode.wp e.code (fKeysEval ρ e.args) P ↔ P (fKeysEval ρ e.res)) ∧
  (∀ l ∈ tbl.loads, loadVal m l.lt (l.addr.fev ρ) = some (ρ l.lt l.vn))

private theorem symTblOk_empty (m : Mem 64) (ρ : FEnv) (b : Nat) :
    SymTblOk m ρ ⟨b, [], []⟩ :=
  ⟨(fun _ h {_} => by cases h), (fun _ h => by cases h)⟩

private theorem symTblOk_congr {base : Nat} {m : Mem 64} {tbl : SymTbl} {ρ ρ' : FEnv}
    (hTwf : SymTblWf base tbl) (hOk : SymTblOk m ρ tbl)
    (heq : ∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ' = fk.fev ρ) :
    SymTblOk m ρ' tbl := by
  refine ⟨fun e he {P} => ?_, fun l hl => ?_⟩
  · rcases hTwf.2.1 e he with ⟨s, hrs, _, hsle, _, hka⟩
    have hargsEq : fKeysEval ρ' e.args = fKeysEval ρ e.args :=
      fKeysEval_fupdTup heq (hka.le (by omega))
    have hresEq : fKeysEval ρ' e.res = fKeysEval ρ e.res :=
      fKeysEval_fupdTup heq (hrs ▸ (fKeysLt_freshFKeys e.ts s).le hsle)
    rw [hargsEq, hresEq]
    exact hOk.1 e he
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
    have ⟨_, _, hvn, hla⟩ := hTwf.2.2.1 j l hj
    have ha : l.addr.fev ρ' = l.addr.fev ρ := heq l.addr (hla.le (Nat.le_of_lt hvn))
    have hv : ρ' l.lt l.vn = ρ l.lt l.vn := heq (.var l.vn) hvn
    rw [ha, hv]
    exact hOk.2 l hl

private theorem symTblOk_step_let {base : Nat} {m : Mem 64} {tbl : SymTbl} {ρ : FEnv}
    (hTwf : SymTblWf base tbl) (hOk : SymTblOk m ρ tbl)
    {sig ts : List Ty} (code : OpCode sig ts) (hs : isSafeOp code = true)
    (kArgs : Tup FKey sig) (hkLt : fKeysLt tbl.vnNext kArgs) (r₀ : Tup Val ts)
    (hiff : ∀ (P : Tup Val ts → Prop), OpCode.wp code (fKeysEval ρ kArgs) P ↔ P r₀) :
    ∃ ρ', (∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ' = fk.fev ρ) ∧
      fKeysEval ρ' (tbl.internOp code kArgs).1 = r₀ ∧
      SymTblOk m ρ' (tbl.internOp code kArgs).2 := by
  unfold SymTbl.internOp
  split
  · refine ⟨ρ, fun _ _ => rfl, ?_, hOk⟩
    exact ((hiff (fun x => x = _)).1 rfl).symm
  · cases hf : findSymOp tbl.ops sig ts code kArgs with
    | some res =>
      have hmem := findSymOp_mem tbl.ops sig ts code kArgs res hf
      have hres_eq : fKeysEval ρ res = r₀ := by
        have h1 := (hOk.1 _ hmem (P := fun x => x = fKeysEval ρ res)).2 rfl
        exact ((hiff _).1 h1).symm
      exact ⟨ρ, fun _ _ => rfl, hres_eq, hOk⟩
    | none =>
      refine ⟨fupdTup ρ tbl.vnNext r₀, fun fk hfk => FKey.fev_fupdTup r₀ hfk,
        fKeysEval_freshFKeys ρ ts tbl.vnNext r₀, ?_⟩
      refine ⟨fun e he {P} => ?_, fun l hl => ?_⟩
      · cases he with
        | head =>
          dsimp only
          rw [fKeysEval_fupdTup (fun fk hfk => FKey.fev_fupdTup r₀ hfk) hkLt,
              fKeysEval_freshFKeys ρ ts tbl.vnNext r₀]
          exact hiff P
        | tail _ he' =>
          exact (symTblOk_congr hTwf hOk (fun fk hfk => FKey.fev_fupdTup r₀ hfk)).1 e he'
      · exact (symTblOk_congr hTwf hOk (fun fk hfk => FKey.fev_fupdTup r₀ hfk)).2 l hl

private theorem symTblOk_loadEmit {base : Nat} {m : Mem 64} {tbl : SymTbl} {ρ : FEnv}
    (hTwf : SymTblWf base tbl) (hOk : SymTblOk m ρ tbl)
    (t : Ty) (aKey : FKey i64) (haLt : aKey.FLt tbl.vnNext) (v : Val t)
    (hv : loadVal m t (aKey.fev ρ) = some v) :
    let entry : SymLoadEntry := ⟨tbl.loads.length, t, aKey, tbl.vnNext⟩
    let tbl' : SymTbl := { tbl with vnNext := tbl.vnNext + 1, loads := tbl.loads ++ [entry] }
    let ρ' := fupd ρ tbl.vnNext v
    (∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ' = fk.fev ρ) ∧
    ρ' t tbl.vnNext = v ∧
    SymTblOk m ρ' tbl' := by
  intro entry tbl' ρ'
  have hcongr := symTblOk_congr hTwf hOk
    (fun {u} fk hfk => FKey.fev_fupd (ρ := ρ) (b := tbl.vnNext) v hfk)
  refine ⟨fun {u} fk hfk => FKey.fev_fupd v hfk, by dsimp only [ρ']; exact fupd_eq ρ tbl.vnNext v,
    fun e he {P} => hcongr.1 e he, fun l hl => ?_⟩
  rcases List.mem_append.1 hl with hl | hl
  · exact hcongr.2 l hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    dsimp only [entry, ρ']
    rw [FKey.fev_fupd v haLt, fupd_eq]
    exact hv

@[expose] def LoadsMatchSym (ρh ρs : FEnv) (hn : Nat)
    (loads : List ((t : Ty) × IVal Val t)) (tblLoads : List SymLoadEntry) : Prop :=
  loads.length = tblLoads.length ∧
  ∀ (i : Nat) {t : Ty} {iv : IVal Val t} {sl : SymLoadEntry},
    loads[i]? = some ⟨t, iv⟩ → tblLoads[i]? = some sl →
    ∃ h : sl.lt = t, sl.slot = i ∧ iv.1 = .var (h ▸ ρs sl.lt sl.vn) ∧
      iv.2.fev ρh = (h ▸ ρs sl.lt sl.vn) ∧ iv.2.FLt hn

private theorem loadsMatchSym_empty (ρh ρs : FEnv) (hn : Nat) :
    LoadsMatchSym ρh ρs hn [] [] := by
  refine ⟨rfl, ?_⟩
  intro _ _ _ _ h1 _
  cases h1

private theorem loadsMatchSym_mono_h {ρh ρh' ρs : FEnv} {hn hn' : Nat}
    {loads : List ((t : Ty) × IVal Val t)} {tblLoads : List SymLoadEntry}
    (hle : hn ≤ hn') (heq : ∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh)
    (hL : LoadsMatchSym ρh ρs hn loads tblLoads) :
    LoadsMatchSym ρh' ρs hn' loads tblLoads := by
  refine ⟨hL.1, fun i {_} {_} {_} h1 h2 => ?_⟩
  rcases hL.2 i h1 h2 with ⟨h, hsl, hv1, hv2, hlt⟩
  exact ⟨h, hsl, hv1, (heq _ hlt).trans hv2, hlt.le hle⟩

private theorem loadsMatchSym_mono_s {base : Nat} {tbl : SymTbl} {ρh ρs ρs' : FEnv} {hn : Nat}
    {loads : List ((t : Ty) × IVal Val t)}
    (hTwf : SymTblWf base tbl)
    (heq : ∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρs' = fk.fev ρs)
    (hL : LoadsMatchSym ρh ρs hn loads tbl.loads) :
    LoadsMatchSym ρh ρs' hn loads tbl.loads := by
  refine ⟨hL.1, fun i {_} {_} {sl} h1 h2 => ?_⟩
  rcases hL.2 i h1 h2 with ⟨h, hsl, hv1, hv2, hlt⟩
  have hvn : sl.vn < tbl.vnNext := (hTwf.2.2.1 i sl h2).2.2.1
  have hveq : ρs' sl.lt sl.vn = ρs sl.lt sl.vn := heq (.var sl.vn) hvn
  refine ⟨h, hsl, ?_, ?_, hlt⟩
  · rw [hveq]; exact hv1
  · rw [hveq]; exact hv2

private theorem loadsMatchSym_append {ρh ρs : FEnv} {hn vn : Nat}
    {loads : List ((t : Ty) × IVal Val t)} {tblLoads : List SymLoadEntry}
    {t : Ty} (aKey : FKey i64) (v : Val t)
    (hL : LoadsMatchSym ρh ρs hn loads tblLoads)
    (ρh' ρs' : FEnv)
    (hEqH : ∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh)
    (hEqS : ∀ (sl : SymLoadEntry), sl ∈ tblLoads → ρs' sl.lt sl.vn = ρs sl.lt sl.vn)
    (hNewH : FKey.fev ρh' (.var (t := t) hn) = v) (hNewS : ρs' t vn = v) :
    LoadsMatchSym ρh' ρs' (hn + 1)
      (loads ++ [⟨t, (.var v, .var hn)⟩])
      (tblLoads ++ [⟨tblLoads.length, t, aKey, vn⟩]) := by
  refine ⟨by simp [hL.1], fun i t' iv sl h1 h2 => ?_⟩
  by_cases hi : i < loads.length
  · have hi2 : i < tblLoads.length := hL.1 ▸ hi
    rw [List.getElem?_append_left hi] at h1
    rw [List.getElem?_append_left hi2] at h2
    rcases hL.2 i h1 h2 with ⟨h, hsl, hv1, hv2, hlt⟩
    have hveq := hEqS sl (List.mem_of_getElem? h2)
    refine ⟨h, hsl, ?_, ?_, hlt.le (Nat.le_succ _)⟩
    · rw [hveq]; exact hv1
    · rw [hveq]; exact (hEqH _ hlt).trans hv2
  · have hi1 : loads.length ≤ i := Nat.le_of_not_lt hi
    have hi2 : tblLoads.length ≤ i := hL.1 ▸ hi1
    rw [List.getElem?_append_right hi1] at h1
    rw [List.getElem?_append_right hi2] at h2
    rw [hL.1] at h1
    cases hidx : i - tblLoads.length with
    | zero =>
      simp only [hidx, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      cases h1; cases h2
      refine ⟨rfl, by dsimp only; omega, ?_, ?_, Nat.lt_succ_self _⟩
      · dsimp only; rw [hNewS]
      · dsimp only; rw [hNewS]; exact hNewH
    | succ k => simp [hidx] at h1

private theorem loadsMatchSym_lookup {ρh ρs : FEnv} {hn : Nat}
    {loads : List ((t : Ty) × IVal Val t)} {tblLoads : List SymLoadEntry}
    {slot : Nat} {sl : SymLoadEntry} {t : Ty}
    (hL : LoadsMatchSym ρh ρs hn loads tblLoads)
    (hsl : tblLoads[slot]? = some sl) (hlt : sl.lt = t) :
    ∃ (iv : IVal Val t),
      loads[slot]? = some ⟨t, iv⟩ ∧ iv.1 = .var (ρs t sl.vn) ∧
        iv.2.fev ρh = ρs t sl.vn ∧ iv.2.FLt hn := by
  have hslot : slot < tblLoads.length := (List.getElem?_eq_some_iff.1 hsl).1
  have hslot1 : slot < loads.length := hL.1 ▸ hslot
  cases hget : loads[slot]? with
  | none => exact absurd (List.getElem?_eq_none_iff.1 hget) (by omega)
  | some p =>
    rcases p with ⟨t', iv⟩
    rcases hL.2 slot hget hsl with ⟨heq, _, hv1, hv2, hfl⟩
    have htt : t' = t := heq.symm.trans hlt
    subst htt
    subst hlt
    exact ⟨iv, rfl, hv1, hv2, hfl⟩

/-! ## Store-step hoisting `WP` (taken, untaken `E`, untaken `T`) -/

private theorem hoistStoreStep_taken_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) (st : Ty)
    (allowNew : Bool) (base : Nat) (Qend : List Nat → SymTbl → Prop) :
    ∀ (p : StoreStep) (hn : Nat) (loads : List ((t : Ty) × IVal Val t))
      (ρh ρs : FEnv) (tbl : SymTbl) (Dvn : Nat → Bool) (hits : List Nat) (aGoal : FKey i64)
      {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreStepSpec tgt st allowNew Qend p tbl Dvn hits aGoal ρs e₂ →
    SymTblWf base tbl → SymTblOk m ρs tbl → IGood ρh hn G →
    LoadsMatchSym ρh ρs hn loads tbl.loads →
    (∀ i, Dvn i = true → i < tbl.vnNext) → wp Γ Q X e₂ m →
    {cont : Nat → List ((t : Ty) × IVal Val t) → Arg (IVal Val) st → Arg (IVal Val) i64 →
      Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ hn' loads' ρh' ρs' tbl' hits' v₁ (v₂ : Val st) a₁ (a₂ : Arg Val i64) args₁ vs₂,
      hn ≤ hn' → tbl.vnNext ≤ tbl'.vnNext →
      (∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh) →
      (∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρs' = fk.fev ρs) →
      SymTblWf base tbl' → SymTblOk m ρs' tbl' → Qend hits' tbl' →
      LoadsMatchSym ρh' ρs' hn' loads' tbl'.loads →
      IArgGood ρh' hn' v₁ v₂ → IArgGood ρh' hn' a₁ a₂.val →
      aGoal.fev ρs' = a₂.val → IArgsGood ρh' hn' args₁ vs₂ →
      tgt.wp Q vs₂ (storeMem m st a₂.val v₂) → storeOk m st a₂.val →
      wp Γ Q X (cont hn' loads' v₁ a₁ args₁) m) →
    wp Γ Q X (hoistStoreStep jTs st p hn loads e₁ cont) m
  | .let_ rest, hn, loads, ρh, ρs, tbl, Dvn, hits, aGoal, _, _, _, _, hwf, hsp,
    hTwf, hOk, hG, hL, hDlt, hwp, cont, hcont => by
    cases hwf with
    | let_ hop hk =>
      cases hop with
      | @mk _ _ code args₁ args₂ hargs =>
        rcases hsp with ⟨hsafe, kArgs, hkev, _, hkLt, hsp'⟩
        dsimp only [hoistStoreStep, wp, Op.wp] at hwp ⊢
        rw [TRel.iout_vals hG hargs]
        obtain ⟨r₀, hiff⟩ := OpCode.wp_isSafeOp_iff code hsafe (vals args₂)
        have hk_wp := (hiff _).1 hwp
        have hiff_k : ∀ P, OpCode.wp code (fKeysEval ρs kArgs) P ↔ P r₀ := fun P => by
          rw [hkev]; exact hiff P
        rcases symTblOk_step_let hTwf hOk code hsafe kArgs hkLt r₀ hiff_k with
          ⟨ρs', hsEq, hresEq, hOk'⟩
        have hInt := symTblWf_internOp hTwf code hsafe kArgs hkLt
        refine (hiff _).2 ?_
        have hG' := hG.freshIVals r₀
        have hDlt' : ∀ i, addKeys Dvn (tbl.internOp code kArgs).1 i = true →
            i < (tbl.internOp code kArgs).2.vnNext :=
          addKeys_disjoint_lt hInt.2.2.1 (fun i hi => Nat.lt_of_lt_of_le (hDlt i hi) hInt.2.1)
        have hsp_next := hsp' r₀ ρs' (fun fk hk => by
          cases fk with
          | imm _ => rfl
          | var v => exact hsEq _ (hDlt v hk)) hresEq
        refine hoistStoreStep_taken_wp tgt st allowNew base Qend rest (hn + _) loads
          (fupdTup ρh hn r₀) ρs' (tbl.internOp code kArgs).2
          (addKeys Dvn (tbl.internOp code kArgs).1) hits aGoal
          (hk (freshIVals _ r₀ hn) r₀) hsp_next hInt.1 hOk' hG'
          (loadsMatchSym_mono_h (Nat.le_add_right _ _)
            (fun fk hfk => FKey.fev_fupdTup r₀ hfk)
            (hInt.2.2.2.2 ▸ loadsMatchSym_mono_s hTwf hsEq hL))
          hDlt' hk_wp
          fun hn' loads' ρh' ρs'' tbl' hits' v₁ v₂ a₁ a₂ args₁ vs₂ hleH hleS
            heqH heqS hTwf' hOk'' hQend hL'' hv ha haev hargs' htgt hstok => ?_
        exact hcont hn' loads' ρh' ρs'' tbl' hits' v₁ v₂ a₁ a₂ args₁ vs₂
          (Nat.le_trans (Nat.le_add_right _ _) hleH) (Nat.le_trans hInt.2.1 hleS)
          (fun fk hk => (heqH fk (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r₀ hk))
          (fun fk hk => (heqS fk (hk.le hInt.2.1)).trans (hsEq fk hk))
          hTwf' hOk'' hQend hL'' hv ha haev hargs' htgt hstok
    | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp
  | .loadEmit rest, hn, loads, ρh, ρs, tbl, Dvn, hits, aGoal, _, _, _, _, hwf, hsp,
    hTwf, hOk, hG, hL, hDlt, hwp, cont, hcont => by
    cases hwf with
    | load t ha hk =>
      rcases hsp with ⟨rfl, aKey, haev, _, haLt, _, hsp'⟩
      dsimp only [hoistStoreStep, wp] at hwp ⊢
      rcases hwp with ⟨v, hv, hk2⟩
      rw [argRel_iout_val hG ha]
      refine ⟨v, hv, ?_⟩
      have hv_sym : loadVal m t (aKey.fev ρs) = some v := by rw [haev]; exact hv
      rcases symTblOk_loadEmit hTwf hOk t aKey haLt v hv_sym with ⟨hsEq, _, hOk'⟩
      have hTwf1 := symTblWf_loadEmit hTwf t aKey haLt
      have hG' := hG.freshOne v
      have hL' := loadsMatchSym_append aKey v hL (fupd ρh hn v) (fupd ρs tbl.vnNext v)
        (fun fk hfk => FKey.fev_fupd v hfk)
        (fun sl hsl => by
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hsl
          have hvn := (hTwf.2.2.1 j sl hj).2.2.1
          exact FKey.fev_fupd (ρ := ρs) (b := tbl.vnNext) (κ := .var sl.vn) v hvn)
        (by dsimp only [FKey.fev]; exact fupd_eq ρh hn v) (fupd_eq ρs tbl.vnNext v)
      have hDlt' : ∀ i, addVN Dvn tbl.vnNext i = true → i < tbl.vnNext + 1 := by
        intro i hi
        simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hi
        rcases hi with hi | rfl
        · exact Nat.lt_succ_of_lt (hDlt i hi)
        · exact Nat.lt_succ_self _
      have hsp_next := hsp' v (fupd ρs tbl.vnNext v)
        (fun fk hk => by cases fk with | imm _ => rfl | var w => exact hsEq _ (hDlt w hk))
        (fupd_eq ρs tbl.vnNext v)
      refine hoistStoreStep_taken_wp tgt st true base Qend rest (hn + 1)
        (loads ++ [⟨t, (.var v, .var hn)⟩]) (fupd ρh hn v) (fupd ρs tbl.vnNext v) _
        (addVN Dvn tbl.vnNext) (tbl.loads.length :: hits) aGoal
        (hk (.var v, .var hn) v) hsp_next hTwf1 hOk' hG' hL' hDlt' hk2
        fun hn' loads' ρh' ρs'' tbl' hits' v₁ v₂ a₁ a₂ args₁ vs₂ hleH hleS
          heqH heqS hTwf' hOk'' hQend hL'' hv' ha' haev' hargs' htgt hstok => ?_
      exact hcont hn' loads' ρh' ρs'' tbl' hits' v₁ v₂ a₁ a₂ args₁ vs₂
        (Nat.le_trans (Nat.le_succ _) hleH) (Nat.le_trans (Nat.le_succ _) hleS)
        (fun fk hk => (heqH fk (hk.le (Nat.le_succ _))).trans (FKey.fev_fupd v hk))
        (fun fk hk => (heqS fk (hk.le (Nat.le_succ _))).trans (hsEq fk hk))
        hTwf' hOk'' hQend hL'' hv' ha' haev' hargs' htgt hstok
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp
  | .loadReuse slot rest, hn, loads, ρh, ρs, tbl, Dvn, hits, aGoal, G, _, _, _, hwf, hsp,
    hTwf, hOk, hG, hL, hDlt, hwp, cont, hcont => by
    cases hwf with
    | load t _ hk =>
      rcases hsp with ⟨aKey, entry, haev, _, _, hfind, rfl, hsp'⟩
      dsimp only [wp] at hwp
      rcases hwp with ⟨v, hv, hk2⟩
      have hmem := findSymLoad_mem tbl.loads t aKey entry hfind
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem.1
      have ⟨hsl, _, hvn, _⟩ := hTwf.2.2.1 j entry hj
      have hload_ok := hOk.2 entry hmem.1
      rw [hmem.2.1, hmem.2.2, haev] at hload_ok
      have hveq : v = ρs t entry.vn := Option.some.inj (hv.symm.trans hload_ok)
      rcases loadsMatchSym_lookup hL (hsl ▸ hj) hmem.2.1 with
        ⟨iv, hl_eq, hiv1, hiv2, hivlt⟩
      dsimp only [hoistStoreStep]
      rw [hl_eq]; dsimp only
      cases hdec : tyDecEq t t with
      | isFalse hne => exact absurd rfl hne
      | isTrue _ =>
        have hG' : IGood ρh hn (⟨t, iv, v⟩ :: G) := fun p hp => by
          cases hp with
          | head => exact ⟨by rw [hiv1, hveq]; rfl, hiv2.trans hveq.symm, hivlt⟩
          | tail _ hm => exact hG p hm
        have hDlt' : ∀ i, addVN Dvn entry.vn i = true → i < tbl.vnNext := by
          intro i hi
          simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hi
          rcases hi with hi | rfl
          · exact hDlt i hi
          · exact hvn
        have hsp_next := hsp' v ρs (fun _ _ => rfl) hveq.symm
        exact hoistStoreStep_taken_wp tgt st allowNew base Qend rest hn loads ρh ρs tbl
          (addVN Dvn entry.vn) _ aGoal (hk iv v) hsp_next hTwf hOk hG' hL hDlt' hk2 hcont
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp
  | .store tail, hn, loads, ρh, ρs, tbl, _, _, aGoal, _, _, _, _, hwf, hsp,
    hTwf, hOk, hG, hL, _, hwp, cont, hcont => by
    cases hwf with
    | store hv ha hk =>
      rcases hsp with ⟨hst, haev, _, hQend, htail⟩
      subst hst
      dsimp only [hoistStoreStep]
      cases hdec : tyDecEq _ _ with
      | isFalse hne => exact absurd rfl hne
      | isTrue _ =>
        dsimp only [wp] at hwp
        refine hoistStoreTail_taken_wp (mOut := m) tgt tail hn hk htail hG hwp.2
          fun hn' ρh' args₁ vs₂ hle hev hargs' htgt => ?_
        have hL' := loadsMatchSym_mono_h hle hev hL
        have hv' := iargGood_mono hle hev (iargGood_of_argRel hG hv)
        have ha' := iargGood_mono hle hev (iargGood_of_argRel hG ha)
        exact hcont hn' loads ρh' ρs tbl _ _ _ _ _ args₁ vs₂
          hle (Nat.le_refl _) hev (fun _ _ => rfl) hTwf hOk hQend hL'
          hv' ha' haev hargs' htgt hwp.1
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp

private theorem hoistStoreStep_untaken_E_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) (st : Ty)
    (base : Nat) (Qend : List Nat → SymTbl → Prop) :
    ∀ (p : StoreStep) (hn : Nat) (loads : List ((t : Ty) × IVal Val t))
      (ρh ρs : FEnv) (tbl : SymTbl) (Dvn : Nat → Bool) (hits : List Nat) (aGoal : FKey i64)
      {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreStepSpec tgt st false Qend p tbl Dvn hits aGoal ρs e₂ →
    SymTblWf base tbl → SymTblOk m ρs tbl → IGood ρh hn G →
    LoadsMatchSym ρh ρs hn loads tbl.loads → (∀ i, Dvn i = true → i < tbl.vnNext) →
    {cont : Nat → List ((t : Ty) × IVal Val t) → Arg (IVal Val) st → Arg (IVal Val) i64 →
      Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ hn' ρh' v₁ (v₂ : Val st) (a₁ : Arg (IVal Val) i64) args₁ vs₂,
      hn ≤ hn' → (∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh) →
      IArgGood ρh' hn' v₁ v₂ → IArgsGood ρh' hn' args₁ vs₂ →
      wp Γ Q X (cont hn' loads v₁ a₁ args₁) m) →
    wp Γ Q X (hoistStoreStep jTs st p hn loads e₁ cont) m
  | .let_ rest, hn, loads, ρh, ρs, tbl, Dvn, hits, aGoal, _, _, _, _, hwf, hsp,
    hTwf, hOk, hG, hL, hDlt, cont, hcont => by
    cases hwf with
    | let_ hop hk =>
      cases hop with
      | @mk _ _ code args₁ args₂ hargs =>
        rcases hsp with ⟨hsafe, kArgs, hkev, _, hkLt, hsp'⟩
        dsimp only [hoistStoreStep, wp, Op.wp]
        rw [TRel.iout_vals hG hargs]
        obtain ⟨r₀, hiff⟩ := OpCode.wp_isSafeOp_iff code hsafe (vals args₂)
        have hiff_k : ∀ P, OpCode.wp code (fKeysEval ρs kArgs) P ↔ P r₀ := fun P => by
          rw [hkev]; exact hiff P
        rcases symTblOk_step_let hTwf hOk code hsafe kArgs hkLt r₀ hiff_k with
          ⟨ρs', hsEq, hresEq, hOk'⟩
        have hInt := symTblWf_internOp hTwf code hsafe kArgs hkLt
        refine (hiff _).2 ?_
        have hG' := hG.freshIVals r₀
        have hDlt' : ∀ i, addKeys Dvn (tbl.internOp code kArgs).1 i = true →
            i < (tbl.internOp code kArgs).2.vnNext :=
          addKeys_disjoint_lt hInt.2.2.1 (fun i hi => Nat.lt_of_lt_of_le (hDlt i hi) hInt.2.1)
        have hsp_next := hsp' r₀ ρs' (fun fk hk => by
          cases fk with | imm _ => rfl | var w => exact hsEq _ (hDlt w hk)) hresEq
        refine hoistStoreStep_untaken_E_wp tgt st base Qend rest (hn + _) loads
          (fupdTup ρh hn r₀) ρs' (tbl.internOp code kArgs).2
          (addKeys Dvn (tbl.internOp code kArgs).1) hits aGoal
          (hk (freshIVals _ r₀ hn) r₀) hsp_next hInt.1 hOk' hG'
          (loadsMatchSym_mono_h (Nat.le_add_right _ _)
            (fun fk hfk => FKey.fev_fupdTup r₀ hfk)
            (hInt.2.2.2.2 ▸ loadsMatchSym_mono_s hTwf hsEq hL))
          hDlt' fun hn' ρh' v₁ v₂ a₁ args₁ vs₂ hle hev hv hargs' => ?_
        exact hcont hn' ρh' v₁ v₂ a₁ args₁ vs₂ (Nat.le_trans (Nat.le_add_right _ _) hle)
          (fun fk hk => (hev fk (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r₀ hk))
          hv hargs'
    | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | stackalloc _ _ _ _
    | jnz _ _ _ | jump _ _ | ret _ | exit _ _ | hlt | group _ _ => exact False.elim hsp
  | .loadEmit _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, hsp, _, _, _, _, _, _, _ => by
    cases hwf with
    | load _ _ _ => exact False.elim (Bool.false_ne_true hsp.1)
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | stackalloc _ _ _ _
    | jnz _ _ _ | jump _ _ | ret _ | exit _ _ | hlt | group _ _ => exact False.elim hsp
  | .loadReuse slot rest, hn, loads, ρh, ρs, tbl, Dvn, hits, aGoal, G, _, _, _, hwf, hsp,
    hTwf, hOk, hG, hL, hDlt, cont, hcont => by
    cases hwf with
    | load t _ hk =>
      rcases hsp with ⟨aKey, entry, _, _, _, hfind, rfl, hsp'⟩
      have hmem := findSymLoad_mem tbl.loads t aKey entry hfind
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem.1
      have ⟨hsl, _, hvn, _⟩ := hTwf.2.2.1 j entry hj
      rcases loadsMatchSym_lookup hL (hsl ▸ hj) hmem.2.1 with
        ⟨iv, hl_eq, hiv1, hiv2, hivlt⟩
      dsimp only [hoistStoreStep]
      rw [hl_eq]; dsimp only
      cases hdec : tyDecEq t t with
      | isFalse hne => exact absurd rfl hne
      | isTrue _ =>
        have hG' : IGood ρh hn (⟨t, iv, ρs t entry.vn⟩ :: G) := fun p hp => by
          cases hp with
          | head => exact ⟨by rw [hiv1]; rfl, hiv2, hivlt⟩
          | tail _ hm => exact hG p hm
        have hDlt' : ∀ i, addVN Dvn entry.vn i = true → i < tbl.vnNext := by
          intro i hi
          simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hi
          rcases hi with hi | rfl
          · exact hDlt i hi
          · exact hvn
        have hsp_next := hsp' (ρs t entry.vn) ρs (fun _ _ => rfl) rfl
        exact hoistStoreStep_untaken_E_wp tgt st base Qend rest hn loads ρh ρs tbl
          (addVN Dvn entry.vn) _ aGoal (hk iv (ρs t entry.vn)) hsp_next hTwf hOk hG' hL hDlt'
          hcont
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp
  | .store tail, hn, loads, ρh, ρs, tbl, _, _, _, _, _, _, _, hwf, hsp,
    _, _, hG, _, _, cont, hcont => by
    cases hwf with
    | store hv ha hk =>
      rcases hsp with ⟨hst, _, _, _, htail⟩
      subst hst
      dsimp only [hoistStoreStep]
      cases hdec : tyDecEq _ _ with
      | isFalse hne => exact absurd rfl hne
      | isTrue _ =>
        refine hoistStoreTail_untaken_wp tgt tail hn hk htail hG
          fun hn' ρh' args₁ vs₂ hle hev hargs' => ?_
        have hv' := iargGood_mono hle hev (iargGood_of_argRel hG hv)
        exact hcont hn' ρh' _ _ _ args₁ vs₂ hle hev hv' hargs'
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp

@[expose] def PartialTblOk (m : Mem 64) (D : Nat → Bool) (ρ : FEnv) (tbl : SymTbl) : Prop :=
  (∀ e ∈ tbl.ops, fKeysIn D e.res →
    fKeysIn D e.args ∧
    ∀ {P : Tup Val e.ts → Prop}, OpCode.wp e.code (fKeysEval ρ e.args) P ↔ P (fKeysEval ρ e.res)) ∧
  (∀ l ∈ tbl.loads, D l.vn = true →
    KeyIn D l.addr ∧ loadVal m l.lt (l.addr.fev ρ) = some (ρ l.lt l.vn))

@[expose] def DAtom (ops : List SymOpEntry) (D : Nat → Bool) : Prop :=
  ∀ e ∈ ops, ∀ s, e.res = freshFKeys e.ts s →
    (∀ i, s ≤ i → i < s + e.ts.length → D i = true) ∨
    (∀ i, s ≤ i → i < s + e.ts.length → D i = false)

private theorem not_fKeysIn_freshFKeys_of_lt (base : Nat) :
    (ts : List Ty) → ts ≠ [] → ∀ s, base ≤ s →
    ¬ fKeysIn (fun i => decide (i < base)) (freshFKeys ts s)
  | [], hne, _, _, _ => absurd rfl hne
  | _ :: _, _, s, hbs, hIn => by
    dsimp only [fKeysIn, freshFKeys, KeyIn] at hIn
    have hD : decide (s < base) = true := hIn.1
    simp only [decide_eq_true_eq] at hD; omega

private theorem partialTblOk_of_symTblWf_base (m : Mem 64) (ρ : FEnv) {base : Nat}
    {tbl : SymTbl} (hTwf : SymTblWf base tbl) :
    PartialTblOk m (fun i => decide (i < base)) ρ tbl ∧
    DAtom tbl.ops (fun i => decide (i < base)) := by
  have hallF : ∀ e ∈ tbl.ops, ∀ s, e.res = freshFKeys e.ts s →
      ∀ i, s ≤ i → i < s + e.ts.length → decide (i < base) = false := by
    intro e he s hrs i hi1 _
    rcases hTwf.2.1 e he with ⟨s', hrs', hbs, _, hsafe, _⟩
    have hpos := isSafeOp_ts_pos e.code hsafe
    rcases freshFKeys_start_eq (hrs.symm.trans hrs') with hnil | rfl
    · have : e.ts.length = 0 := by simp [hnil]
      omega
    · exact decide_eq_false (by omega)
  refine ⟨⟨fun e he hIn => ?_, fun l hl hIn => ?_⟩, fun e he s hrs => Or.inr (hallF e he s hrs)⟩
  · rcases hTwf.2.1 e he with ⟨s, hrs, hbs, _, hsafe, _⟩
    have hpos := isSafeOp_ts_pos e.code hsafe
    have hne : e.ts ≠ [] := by intro hnil; rw [hnil] at hpos; cases hpos
    rw [hrs] at hIn
    exact absurd hIn (not_fKeysIn_freshFKeys_of_lt base e.ts hne s hbs)
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
    have hbs := (hTwf.2.2.1 j l hj).2.1
    exact absurd hIn (by simp; omega)

private theorem dAtom_mono_eq {ops : List SymOpEntry} {D₁ D₂ : Nat → Bool}
    (heq : ∀ i, D₂ i = D₁ i) (hA : DAtom ops D₁) : DAtom ops D₂ := by
  intro e he s hrs
  rcases hA e he s hrs with hT | hF
  · exact Or.inl fun i h1 h2 => (heq i).symm ▸ hT i h1 h2
  · exact Or.inr fun i h1 h2 => (heq i).symm ▸ hF i h1 h2

private theorem partialTblOk_mono_eq {m : Mem 64} {D₁ D₂ : Nat → Bool} {ρ : FEnv}
    {tbl : SymTbl} (heq : ∀ i, D₂ i = D₁ i) (hOk : PartialTblOk m D₁ ρ tbl) :
    PartialTblOk m D₂ ρ tbl := by
  have hsub1 : ∀ i, D₂ i = true → D₁ i = true := fun i h => by rw [← heq i]; exact h
  have hsub2 : ∀ i, D₁ i = true → D₂ i = true := fun i h => by rw [heq i]; exact h
  refine ⟨fun e he hIn => ?_, fun l hl hIn => ?_⟩
  · rcases hOk.1 e he (fKeysIn_mono hsub1 hIn) with ⟨h1, h2⟩
    exact ⟨fKeysIn_mono hsub2 h1, h2⟩
  · rcases hOk.2 l hl (hsub1 l.vn hIn) with ⟨h1, h2⟩
    exact ⟨keyIn_mono hsub2 h1, h2⟩

private theorem symTblWf_res_eq_or_disjoint {base : Nat} {tbl : SymTbl}
    (hTwf : SymTblWf base tbl)
    {e₁ e₂ : SymOpEntry} (he₁ : e₁ ∈ tbl.ops) (he₂ : e₂ ∈ tbl.ops)
    {s₁ s₂ : Nat} (hrs₁ : e₁.res = freshFKeys e₁.ts s₁)
    (hrs₂ : e₂.res = freshFKeys e₂.ts s₂) :
    e₁ = e₂ ∧ s₁ = s₂ ∨ (s₁ + e₁.ts.length ≤ s₂ ∨ s₂ + e₂.ts.length ≤ s₁) := by
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_getElem?.1 he₁
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_getElem?.1 he₂
  by_cases h : i₁ = i₂
  · subst h; rw [hi₁] at hi₂; cases Option.some.inj hi₂
    rcases hTwf.2.1 e₁ he₁ with ⟨_, _, _, _, hsafe, _⟩
    have hpos := isSafeOp_ts_pos e₁.code hsafe
    rcases freshFKeys_start_eq (hrs₁.symm.trans hrs₂) with hnil | rfl
    · have : e₁.ts.length = 0 := by simp [hnil]
      omega
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact Or.inr (Or.inr (hTwf.2.2.2.1 i₁ i₂ e₁ e₂ hlt hi₁ hi₂ s₁ s₂ hrs₁ hrs₂))
    · exact Or.inr (Or.inl (hTwf.2.2.2.1 i₂ i₁ e₂ e₁ hgt hi₂ hi₁ s₂ s₁ hrs₂ hrs₁))

private theorem partialTblOk_let_step {m : Mem 64} {base : Nat} {tbl : SymTbl}
    {D : Nat → Bool} {ρ : FEnv} (hTwf : SymTblWf base tbl) (hOk : PartialTblOk m D ρ tbl)
    (hDlt : ∀ i, D i = true → i < tbl.vnNext) (hAtom : DAtom tbl.ops D)
    {sig ts : List Ty} (code : OpCode sig ts) (hs : isSafeOp code = true)
    (kArgs : Tup FKey sig) (hkIn : fKeysIn D kArgs) (hkLt : fKeysLt tbl.vnNext kArgs)
    (r₀ : Tup Val ts)
    (hiff : ∀ (P : Tup Val ts → Prop), OpCode.wp code (fKeysEval ρ kArgs) P ↔ P r₀) :
    let (resKeys, tbl1) := tbl.internOp code kArgs
    let D' := addKeys D resKeys
    ∃ ρ₁, (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ) ∧
      fKeysEval ρ₁ resKeys = r₀ ∧ PartialTblOk m D' ρ₁ tbl1 ∧ DAtom tbl1.ops D' := by
  dsimp only
  revert hiff; revert hkLt; revert hkIn
  unfold SymTbl.internOp
  split
  · intro hkIn _ hiff
    have hD_eq := addKeys_eq_of_fKeysIn hkIn
    refine ⟨ρ, fun _ _ => rfl, ?_, partialTblOk_mono_eq hD_eq hOk, dAtom_mono_eq hD_eq hAtom⟩
    exact ((hiff (fun x => x = _)).1 rfl).symm
  · intro hkIn hkLt hiff
    cases hf : findSymOp tbl.ops sig ts code kArgs with
    | some res =>
      have hmem := findSymOp_mem tbl.ops sig ts code kArgs res hf
      rcases hTwf.2.1 _ hmem with ⟨s, hrs, _, _, _, _⟩
      dsimp only at hrs
      have hAddSpec : ∀ i, addKeys D res i =
          (D i || (decide (s ≤ i) && decide (i < s + ts.length))) :=
        fun i => by rw [hrs]; exact addKeys_freshFKeys_spec ts D s i
      rcases hAtom _ hmem s hrs with hAllT | hAllF
      · have hIn : fKeysIn D res := hrs ▸ fKeysIn_freshFKeys_of_all ts s hAllT
        have hD_eq := addKeys_eq_of_fKeysIn hIn
        rcases hOk.1 _ hmem hIn with ⟨_, hOkE⟩
        have heq : fKeysEval ρ res = r₀ :=
          ((hiff _).1 ((hOkE (P := fun x => x = fKeysEval ρ res)).2 rfl)).symm
        exact ⟨ρ, fun _ _ => rfl, heq, partialTblOk_mono_eq hD_eq hOk, dAtom_mono_eq hD_eq hAtom⟩
      · let ρ₁ := fupdTup ρ s r₀
        have hfev1 : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ :=
          fev_fupdTup_of_disjoint s r₀ hAllF
        have hres1 : fKeysEval ρ₁ res = r₀ := by
          rw [hrs]; exact fKeysEval_freshFKeys ρ ts s r₀
        have hkArgs1 : fKeysEval ρ₁ kArgs = fKeysEval ρ kArgs := fKeysEval_congr_in hfev1 hkIn
        refine ⟨ρ₁, hfev1, hres1, ⟨fun e' he' hIn' => ?_, fun l hl hIn' => ?_⟩, ?_⟩
        · rcases hTwf.2.1 e' he' with ⟨s', hrs', _, _, _, _⟩
          rcases symTblWf_res_eq_or_disjoint hTwf he' hmem hrs' hrs with ⟨rfl, rfl⟩ | hdisj'
          · refine ⟨fKeysIn_mono (addKeys_sub D res) hkIn, fun {P} => ?_⟩
            dsimp only
            rw [hkArgs1, hres1]
            exact hiff P
          · have hIn0 : fKeysIn D e'.res :=
              hrs' ▸ fKeysIn_freshFKeys_addKeys_disjoint e'.ts s' hdisj' (hrs ▸ hrs' ▸ hIn')
            rcases hOk.1 e' he' hIn0 with ⟨hargs0, hwp0⟩
            refine ⟨fKeysIn_mono (addKeys_sub D res) hargs0, fun {P} => ?_⟩
            rw [fKeysEval_congr_in hfev1 hargs0, fKeysEval_congr_in hfev1 hIn0]; exact hwp0
        · have hdisj_l := hTwf.2.2.2.2.1 _ hmem l hl s hrs
          dsimp only at hdisj_l
          have hIn0 : D l.vn = true := by
            rw [hAddSpec] at hIn'
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hIn'
            exact hIn'.resolve_right (by omega)
          rcases hOk.2 l hl hIn0 with ⟨ha0, hld0⟩
          refine ⟨keyIn_mono (addKeys_sub D res) ha0, ?_⟩
          have hveq : ρ₁ l.lt l.vn = ρ l.lt l.vn := hfev1 (.var l.vn) hIn0
          rw [hfev1 l.addr ha0, hveq]
          exact hld0
        · intro e' he' s' hrs'
          rcases symTblWf_res_eq_or_disjoint hTwf he' hmem hrs' hrs with ⟨rfl, rfl⟩ | hdisj'
          · left; intro i h1 h2; rw [hAddSpec]; simp [h1, h2]
          · dsimp only at hdisj'
            rcases hAtom e' he' s' hrs' with hT | hF
            · left; intro i h1 h2; exact addKeys_sub D res i (hT i h1 h2)
            · right; intro i h1 h2
              have hnot' : (decide (s ≤ i) && decide (i < s + ts.length)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              rw [hAddSpec, hF i h1 h2, hnot']; rfl
    | none =>
      let res := freshFKeys ts tbl.vnNext
      let ρ₁ := fupdTup ρ tbl.vnNext r₀
      have hdisj : ∀ i, tbl.vnNext ≤ i → i < tbl.vnNext + ts.length → D i = false :=
        fun i h1 _ => Bool.eq_false_iff.2 fun ht => absurd (hDlt i ht) (by omega)
      have hfev1 : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ :=
        fev_fupdTup_of_disjoint tbl.vnNext r₀ hdisj
      have hfev_lt : ∀ {u} (fk : FKey u), fk.FLt tbl.vnNext → fk.fev ρ₁ = fk.fev ρ :=
        fun fk hfk => FKey.fev_fupdTup r₀ hfk
      have hAddSpec : ∀ i, addKeys D res i =
          (D i || (decide (tbl.vnNext ≤ i) && decide (i < tbl.vnNext + ts.length))) :=
        fun i => addKeys_freshFKeys_spec ts D tbl.vnNext i
      refine ⟨ρ₁, hfev1, fKeysEval_freshFKeys ρ ts tbl.vnNext r₀, ⟨fun e' he' hIn' => ?_,
          fun l hl hIn' => ?_⟩, ?_⟩
      · cases he' with
        | head =>
          refine ⟨fKeysIn_mono (addKeys_sub D res) hkIn, fun {P} => ?_⟩
          dsimp only
          rw [fKeysEval_fupdTup hfev_lt hkLt, fKeysEval_freshFKeys ρ ts tbl.vnNext r₀]
          exact hiff P
        | tail _ he' =>
          rcases hTwf.2.1 e' he' with ⟨s', hrs', _, hsle', _, hka'⟩
          have hIn0 : fKeysIn D e'.res :=
            hrs' ▸ fKeysIn_freshFKeys_addKeys_disjoint e'.ts s' (Or.inl hsle') (hrs' ▸ hIn')
          rcases hOk.1 e' he' hIn0 with ⟨hargs0, hwp0⟩
          refine ⟨fKeysIn_mono (addKeys_sub D res) hargs0, fun {P} => ?_⟩
          rw [fKeysEval_fupdTup hfev_lt (hka'.le (by omega)),
              fKeysEval_fupdTup hfev_lt (hrs' ▸ (fKeysLt_freshFKeys e'.ts s').le hsle')]
          exact hwp0
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
        have hvn := (hTwf.2.2.1 j l hj).2.2.1
        have hIn0 : D l.vn = true := by
          rw [hAddSpec] at hIn'
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hIn'
          exact hIn'.resolve_right (by omega)
        rcases hOk.2 l hl hIn0 with ⟨ha0, hld0⟩
        refine ⟨keyIn_mono (addKeys_sub D res) ha0, ?_⟩
        have hveq : ρ₁ l.lt l.vn = ρ l.lt l.vn := hfev_lt (.var l.vn) hvn
        rw [hfev1 l.addr ha0, hveq]
        exact hld0
      · intro e' he' s' hrs'
        cases he' with
        | head =>
          dsimp only at hrs'
          have hpos := isSafeOp_ts_pos code hs
          rcases freshFKeys_start_eq hrs' with hnil | rfl
          · have : ts.length = 0 := by simp [hnil]
            omega
          · left; intro i h1 h2; rw [hAddSpec]; simp [h1, h2]
        | tail _ he' =>
          rcases hTwf.2.1 e' he' with ⟨s₂, hrs₂, _, hsle₂, hsafe₂, _⟩
          have hpos₂ := isSafeOp_ts_pos e'.code hsafe₂
          rcases freshFKeys_start_eq (hrs'.symm.trans hrs₂) with hnil | rfl
          · have : e'.ts.length = 0 := by simp [hnil]
            omega
          · rcases hAtom e' he' s' hrs' with hT | hF
            · left; intro i h1 h2; exact addKeys_sub D res i (hT i h1 h2)
            · right; intro i h1 h2
              have hnot' :
                  (decide (tbl.vnNext ≤ i) && decide (i < tbl.vnNext + ts.length)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              rw [hAddSpec, hF i h1 h2, hnot']; rfl

private theorem partialTblOk_loadReuse_step {m : Mem 64} {base : Nat} {tbl : SymTbl}
    {D : Nat → Bool} {ρ : FEnv} (hTwf : SymTblWf base tbl) (hOk : PartialTblOk m D ρ tbl)
    (hDlt : ∀ i, D i = true → i < tbl.vnNext) (hAtom : DAtom tbl.ops D)
    {t : Ty} (aKey : FKey i64) (haIn : KeyIn D aKey) {aVal : Val i64} (haev : aKey.fev ρ = aVal)
    (entry : SymLoadEntry) (hmem : entry ∈ tbl.loads) (het : entry.lt = t)
    (haddr : entry.addr = aKey) (v : Val t)
    (hv : loadVal m t aVal = some v) :
    ∃ ρ₁, (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ) ∧
      ρ₁ t entry.vn = v ∧ PartialTblOk m (addVN D entry.vn) ρ₁ tbl ∧
      (∀ i, addVN D entry.vn i = true → i < tbl.vnNext) ∧ DAtom tbl.ops (addVN D entry.vn) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
  have hvn := (hTwf.2.2.1 j entry hj).2.2.1
  by_cases hDvn : D entry.vn = true
  · have hld := (hOk.2 entry hmem hDvn).2
    rw [haddr, het, haev] at hld
    have hveq : v = ρ t entry.vn := Option.some.inj (hv.symm.trans hld)
    have hD_eq : ∀ i, addVN D entry.vn i = D i := by
      intro i
      by_cases heq : i = entry.vn
      · subst heq; simp [addVN, hDvn]
      · simp [addVN, heq]
    exact ⟨ρ, fun _ _ => rfl, hveq.symm, partialTblOk_mono_eq hD_eq hOk,
      fun i hi => hDlt i (by rw [← hD_eq i]; exact hi), dAtom_mono_eq hD_eq hAtom⟩
  · have hnot : D entry.vn = false := Bool.eq_false_iff.2 hDvn
    let ρ₁ := fupd ρ entry.vn v
    have hfev1 : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ :=
      fev_fupd_of_not_in entry.vn v hnot
    refine ⟨ρ₁, hfev1, by dsimp only [ρ₁]; exact fupd_eq ρ entry.vn v,
        ⟨fun e he hIn => ?_, fun l hl hIn => ?_⟩, ?_, ?_⟩
    · rcases hTwf.2.1 e he with ⟨s, hrs, _, _, _, _⟩
      have hdisj := hTwf.2.2.2.2.1 e he entry hmem s hrs
      have hIn0 : fKeysIn D e.res := hrs ▸ fKeysIn_freshFKeys_addVN e.ts s hdisj (hrs ▸ hIn)
      rcases hOk.1 e he hIn0 with ⟨hargs0, hwp0⟩
      refine ⟨fKeysIn_mono (addVN_sub D entry.vn) hargs0, fun {P} => ?_⟩
      rw [fKeysEval_congr_in hfev1 hargs0, fKeysEval_congr_in hfev1 hIn0]; exact hwp0
    · by_cases hvnEq : l.vn = entry.vn
      · obtain ⟨jl, hjl⟩ := List.mem_iff_getElem?.1 hl
        if hjeq : jl = j then
          subst hjeq; rw [hj] at hjl; cases Option.some.inj hjl
          refine ⟨keyIn_mono (addVN_sub D entry.vn) (haddr ▸ haIn), ?_⟩
          dsimp only [ρ₁]
          rw [het, haddr, hfev1 aKey haIn, haev, fupd_eq]
          exact hv
        else
          exact absurd hvnEq (hTwf.2.2.2.2.2 jl j l entry hjeq hjl hj)
      · have hIn0 : D l.vn = true := by
          simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hIn
          exact hIn.resolve_right hvnEq
        rcases hOk.2 l hl hIn0 with ⟨ha0, hld0⟩
        refine ⟨keyIn_mono (addVN_sub D entry.vn) ha0, ?_⟩
        have hveq : ρ₁ l.lt l.vn = ρ l.lt l.vn := fupd_ne ρ v hvnEq
        rw [hfev1 l.addr ha0, hveq]
        exact hld0
    · intro i hi
      simp only [addVN, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with hi | rfl
      · exact hDlt i hi
      · exact hvn
    · intro e he s hrs
      have hdisj := hTwf.2.2.2.2.1 e he entry hmem s hrs
      rcases hAtom e he s hrs with hT | hF
      · left; intro i h1 h2; exact addVN_sub D entry.vn i (hT i h1 h2)
      · right; intro i h1 h2
        have hne : i ≠ entry.vn := by omega
        simp [addVN, hF i h1 h2, hne]

private theorem storeArmE_extract_taken {Γ : Env} {rs jTs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {tgt : TermTarget rs jTs} (st : Ty) (base : Nat)
    (Qend : List Nat → SymTbl → Prop) (aGoal : FKey i64) :
    ∀ (p : StoreStep) {tbl : SymTbl} {D : Nat → Bool} {hits : List Nat} {ρ : FEnv}
      {e₂ : Expr Val Cont rs},
    StoreStepSpec tgt st false Qend p tbl D hits aGoal ρ e₂ →
    SymTblWf base tbl → PartialTblOk m D ρ tbl →
    (∀ i, D i = true → i < tbl.vnNext) → DAtom tbl.ops D →
    (∀ l ∈ tbl.loads, l.slot ∈ hits → D l.vn = true) → wp Γ Q X e₂ m →
    ∃ (D' : Nat → Bool) (ρ' : FEnv) (tbl' : SymTbl) (hits' : List Nat),
      (∀ i, D i = true → D' i = true) ∧
      (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ' = fk.fev ρ) ∧
      SymTblWf base tbl' ∧ tbl.vnNext ≤ tbl'.vnNext ∧ tbl'.loads = tbl.loads ∧
      (∀ e ∈ tbl.ops, e ∈ tbl'.ops) ∧
      PartialTblOk m D' ρ' tbl' ∧ DAtom tbl'.ops D' ∧
      (∀ l ∈ tbl'.loads, l.slot ∈ hits' → D' l.vn = true) ∧
      Qend hits' tbl' ∧ KeyIn D' aGoal
  | .let_ rest, tbl, D, hits, ρ, .let_ op k, hsp, hTwf, hOk, hDlt, hAtom, hHits, hwp => by
    rcases hsp with ⟨hsafe, kArgs, hkev, hkIn, hkLt, hsp'⟩
    dsimp only [wp, Op.wp] at hwp
    obtain ⟨r₀, hiff⟩ := OpCode.wp_isSafeOp_iff op.code hsafe (vals op.args)
    have hk_wp := (hiff _).1 hwp
    have hiff_k : ∀ P, OpCode.wp op.code (fKeysEval ρ kArgs) P ↔ P r₀ := fun P => by
      rw [hkev]; exact hiff P
    have hInt := symTblWf_internOp hTwf op.code hsafe kArgs hkLt
    rcases partialTblOk_let_step hTwf hOk hDlt hAtom op.code hsafe kArgs hkIn hkLt r₀ hiff_k
      with ⟨ρ₁, hfev1, hres1, hOk1, hAtom1⟩
    have hDlt1 : ∀ i, addKeys D (tbl.internOp op.code kArgs).1 i = true →
        i < (tbl.internOp op.code kArgs).2.vnNext :=
      addKeys_disjoint_lt hInt.2.2.1 (fun i hi => Nat.lt_of_lt_of_le (hDlt i hi) hInt.2.1)
    have hHits1 : ∀ l ∈ (tbl.internOp op.code kArgs).2.loads, l.slot ∈ hits →
        addKeys D (tbl.internOp op.code kArgs).1 l.vn = true :=
      fun l hl hm => addKeys_sub D _ l.vn (hHits l (hInt.2.2.2.2 ▸ hl) hm)
    rcases storeArmE_extract_taken st base Qend aGoal rest
      (hsp' r₀ ρ₁ hfev1 hres1) hInt.1 hOk1 hDlt1 hAtom1 hHits1 hk_wp with
      ⟨D', ρ', tbl', hits', hsub', hfev', hTwf', hle', hloads', hops', hOk', hAtom',
        hHits', hQend, haG⟩
    exact ⟨D', ρ', tbl', hits',
      fun i hi => hsub' i (addKeys_sub D _ i hi),
      fun fk hk => (hfev' fk (keyIn_mono (addKeys_sub D _) hk)).trans (hfev1 fk hk),
      hTwf', Nat.le_trans hInt.2.1 hle', hloads'.trans hInt.2.2.2.2,
      fun e he => hops' e (hInt.2.2.2.1 e he), hOk', hAtom', hHits', hQend, haG⟩
  | .loadEmit _, _, _, _, _, .load _ _ _, hsp, _, _, _, _, _, _ =>
    False.elim (Bool.false_ne_true hsp.1)
  | .loadReuse slot rest, tbl, D, hits, ρ, .load t a k,
    hsp, hTwf, hOk, hDlt, hAtom, hHits, hwp => by
    rcases hsp with ⟨aKey, entry, haev, haIn, _, hfind, rfl, hsp'⟩
    dsimp only [wp] at hwp
    rcases hwp with ⟨v, hv, hk2⟩
    have hmem := findSymLoad_mem tbl.loads t aKey entry hfind
    rcases partialTblOk_loadReuse_step hTwf hOk hDlt hAtom aKey haIn haev entry
      hmem.1 hmem.2.1 hmem.2.2 v hv with ⟨ρ₁, hfev1, hveq, hOk1, hDlt1, hAtom1⟩
    have hHits1 : ∀ l ∈ tbl.loads,
        l.slot ∈ (if hits.contains entry.slot then hits else entry.slot :: hits) →
        addVN D entry.vn l.vn = true := by
      intro l hl hm
      by_cases hc : hits.contains entry.slot = true
      · simp only [hc, ↓reduceIte] at hm; exact addVN_sub D entry.vn _ (hHits l hl hm)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
        rcases hm with hslot | hm
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem.1
          obtain ⟨jl, hjl⟩ := List.mem_iff_getElem?.1 hl
          have hs1 := (hTwf.2.2.1 j entry hj).1
          have hs2 := (hTwf.2.2.1 jl l hjl).1
          by_cases hjne : j = jl
          · subst hjne; rw [hj] at hjl; cases Option.some.inj hjl; simp [addVN]
          · omega
        · exact addVN_sub D entry.vn _ (hHits l hl hm)
    rcases storeArmE_extract_taken st base Qend aGoal rest
      (hsp' v ρ₁ hfev1 hveq) hTwf hOk1 hDlt1 hAtom1 hHits1 hk2 with
      ⟨D', ρ', tbl', hits', hsub', hfev', hTwf', hle', hloads', hops', hOk', hAtom',
        hHits', hQend, haG⟩
    exact ⟨D', ρ', tbl', hits',
      fun i hi => hsub' i (addVN_sub D entry.vn i hi),
      fun fk hk => (hfev' fk (keyIn_mono (addVN_sub D entry.vn) hk)).trans (hfev1 fk hk),
      hTwf', hle', hloads', hops', hOk', hAtom', hHits', hQend, haG⟩
  | .store _, tbl, D, hits, ρ, .store _ _ _, hsp, hTwf, hOk, _, hAtom, hHits, _ => by
    rcases hsp with ⟨rfl, _, haIn, hQend, _⟩
    exact ⟨D, ρ, tbl, hits, fun _ h => h, fun _ _ => rfl, hTwf, Nat.le_refl _, rfl, fun _ h => h,
      hOk, hAtom, hHits, hQend, haIn⟩
  | .let_ _, _, _, _, _, .load _ _ _, hsp, _, _, _, _, _, _
  | .let_ _, _, _, _, _, .store _ _ _, hsp, _, _, _, _, _, _
  | .let_ _, _, _, _, _, .call _ _ _ _, hsp, _, _, _, _, _, _
  | .let_ _, _, _, _, _, .jnz _ _ _, hsp, _, _, _, _, _, _
  | .let_ _, _, _, _, _, .jump _ _, hsp, _, _, _, _, _, _
  | .let_ _, _, _, _, _, .ret _, hsp, _, _, _, _, _, _
  | .let_ _, _, _, _, _, .exit _ _, hsp, _, _, _, _, _, _
  | .let_ _, _, _, _, _, .hlt, hsp, _, _, _, _, _, _
  | .let_ _, _, _, _, _, .group _ _, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .let_ _ _, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .store _ _ _, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .call _ _ _ _, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .jnz _ _ _, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .jump _ _, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .ret _, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .exit _ _, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .hlt, hsp, _, _, _, _, _, _
  | .loadEmit _, _, _, _, _, .group _ _, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .let_ _ _, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .store _ _ _, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .call _ _ _ _, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .jnz _ _ _, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .jump _ _, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .ret _, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .exit _ _, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .hlt, hsp, _, _, _, _, _, _
  | .loadReuse _ _, _, _, _, _, .group _ _, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .let_ _ _, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .load _ _ _, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .call _ _ _ _, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .jnz _ _ _, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .jump _ _, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .ret _, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .exit _ _, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .hlt, hsp, _, _, _, _, _, _
  | .store _, _, _, _, _, .group _ _, hsp, _, _, _, _, _, _ => False.elim hsp

private theorem opsFwd_reverse_of_symTblWf {base : Nat} {tbl : SymTbl}
    (hTwf : SymTblWf base tbl) :
    (∀ e ∈ tbl.ops.reverse, ∃ s, e.res = freshFKeys e.ts s ∧ base ≤ s ∧
      isSafeOp e.code = true ∧ fKeysLt s e.args) ∧
    (∀ (i₁ i₂ : Nat) (e₁ e₂ : SymOpEntry), i₁ < i₂ →
      tbl.ops.reverse[i₁]? = some e₁ → tbl.ops.reverse[i₂]? = some e₂ →
      ∀ s₁ s₂, e₁.res = freshFKeys e₁.ts s₁ → e₂.res = freshFKeys e₂.ts s₂ →
      s₁ + e₁.ts.length ≤ s₂) := by
  refine ⟨fun e he => ?_, fun i₁ i₂ e₁ e₂ hlt h1 h2 s₁ s₂ hrs₁ hrs₂ => ?_⟩
  · rcases hTwf.2.1 e (List.mem_reverse.1 he) with ⟨s, hrs, hbs, _, hsafe, hka⟩
    exact ⟨s, hrs, hbs, hsafe, hka⟩
  · have hl₁ := (List.getElem?_eq_some_iff.1 h1).1
    have hl₂ := (List.getElem?_eq_some_iff.1 h2).1
    rw [List.length_reverse] at hl₁ hl₂
    rw [List.getElem?_reverse (by simpa using hl₁)] at h1
    rw [List.getElem?_reverse (by simpa using hl₂)] at h2
    exact hTwf.2.2.2.1 (tbl.ops.length - 1 - i₂) (tbl.ops.length - 1 - i₁) e₂ e₁
      (by omega) h2 h1 s₂ s₁ hrs₂ hrs₁

private theorem completeSymTbl_aux (D : Nat → Bool) (ρ₀ : FEnv) :
    ∀ (ops : List SymOpEntry) (lo : Nat),
    (∀ e ∈ ops, ∃ s, e.res = freshFKeys e.ts s ∧ lo ≤ s ∧
      isSafeOp e.code = true ∧ fKeysLt s e.args) →
    (∀ (i₁ i₂ : Nat) (e₁ e₂ : SymOpEntry), i₁ < i₂ →
      ops[i₁]? = some e₁ → ops[i₂]? = some e₂ →
      ∀ s₁ s₂, e₁.res = freshFKeys e₁.ts s₁ → e₂.res = freshFKeys e₂.ts s₂ →
      s₁ + e₁.ts.length ≤ s₂) →
    (∀ e ∈ ops, fKeysIn D e.res →
      fKeysIn D e.args ∧ ∀ {P : Tup Val e.ts → Prop},
        OpCode.wp e.code (fKeysEval ρ₀ e.args) P ↔ P (fKeysEval ρ₀ e.res)) →
    DAtom ops D →
    ∀ (ρ : FEnv), (∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ = fk.fev ρ₀) →
    ∃ ρ',
      (∀ {u} (fk : FKey u), (KeyIn D fk ∨ fk.FLt lo) → fk.fev ρ' = fk.fev ρ) ∧
      (∀ e ∈ ops, ∀ {P : Tup Val e.ts → Prop},
        OpCode.wp e.code (fKeysEval ρ' e.args) P ↔ P (fKeysEval ρ' e.res))
  | [], _, _, _, _, _, ρ, _ => ⟨ρ, fun _ _ => rfl, fun _ h => by cases h⟩
  | e :: rest, lo, hAll, hOrd, hOkD, hAtom, ρ, hFix => by
    rcases hAll e List.mem_cons_self with ⟨s, hrs, hlo, hsafe, hka⟩
    have hstep : ∃ ρ₁,
        (∀ {u} (fk : FKey u), (KeyIn D fk ∨ fk.FLt lo) → fk.fev ρ₁ = fk.fev ρ) ∧
        ∀ {P : Tup Val e.ts → Prop},
          OpCode.wp e.code (fKeysEval ρ₁ e.args) P ↔ P (fKeysEval ρ₁ e.res) := by
      rcases hAtom e List.mem_cons_self s hrs with hT | hF
      · have hIn := hrs ▸ fKeysIn_freshFKeys_of_all e.ts s hT
        rcases hOkD e List.mem_cons_self hIn with ⟨hArgsIn, hOkE⟩
        refine ⟨ρ, fun _ _ => rfl, fun {P} => ?_⟩
        rw [fKeysEval_congr_in hFix hArgsIn, fKeysEval_congr_in hFix hIn]
        exact hOkE
      · obtain ⟨r, hiff⟩ := OpCode.wp_isSafeOp_iff e.code hsafe (fKeysEval ρ e.args)
        let ρ₁ := fupdTup ρ s r
        have hfev1 : ∀ {u} (fk : FKey u), (KeyIn D fk ∨ fk.FLt lo) → fk.fev ρ₁ = fk.fev ρ := by
          intro u fk hfk
          rcases hfk with hkD | hkLt
          · exact fev_fupdTup_of_disjoint s r hF fk hkD
          · exact FKey.fev_fupdTup r (hkLt.le hlo)
        refine ⟨ρ₁, hfev1, fun {P} => ?_⟩
        rw [fKeysEval_fupdTup (fun fk hfk => FKey.fev_fupdTup r hfk) hka,
            hrs, fKeysEval_freshFKeys ρ e.ts s r]
        exact hiff P
    rcases hstep with ⟨ρ₁, hfev1, hOkE⟩
    have hAll' : ∀ e' ∈ rest, ∃ s', e'.res = freshFKeys e'.ts s' ∧ s + e.ts.length ≤ s' ∧
        isSafeOp e'.code = true ∧ fKeysLt s' e'.args := by
      intro e' he'
      rcases hAll e' (List.mem_cons_of_mem _ he') with ⟨s', hrs', _, hs', hk'⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he'
      have hle := hOrd 0 (j + 1) e e' (Nat.succ_pos j) rfl hj s s' hrs hrs'
      exact ⟨s', hrs', hle, hs', hk'⟩
    have hOrd' : ∀ (i₁ i₂ : Nat) (e₁ e₂ : SymOpEntry), i₁ < i₂ →
        rest[i₁]? = some e₁ → rest[i₂]? = some e₂ →
        ∀ s₁ s₂, e₁.res = freshFKeys e₁.ts s₁ → e₂.res = freshFKeys e₂.ts s₂ →
        s₁ + e₁.ts.length ≤ s₂ :=
      fun i₁ i₂ e₁ e₂ hlt h1 h2 => hOrd (i₁ + 1) (i₂ + 1) e₁ e₂ (by omega) h1 h2
    have hOkD' : ∀ e' ∈ rest, fKeysIn D e'.res →
        fKeysIn D e'.args ∧ ∀ {P : Tup Val e'.ts → Prop},
          OpCode.wp e'.code (fKeysEval ρ₀ e'.args) P ↔ P (fKeysEval ρ₀ e'.res) :=
      fun e' he' => hOkD e' (List.mem_cons_of_mem _ he')
    have hAtom' : DAtom rest D := fun e' he' => hAtom e' (List.mem_cons_of_mem _ he')
    have hFix' : ∀ {u} (fk : FKey u), KeyIn D fk → fk.fev ρ₁ = fk.fev ρ₀ :=
      fun fk hk => (hfev1 fk (Or.inl hk)).trans (hFix fk hk)
    rcases completeSymTbl_aux D ρ₀ rest (s + e.ts.length)
        hAll' hOrd' hOkD' hAtom' ρ₁ hFix' with
      ⟨ρ₂, hfev2, hDone2⟩
    refine ⟨ρ₂, fun fk hk => ?_, fun e' he' {P} => ?_⟩
    · rcases hk with hkD | hkLt
      · exact (hfev2 fk (Or.inl hkD)).trans (hfev1 fk (Or.inl hkD))
      · exact (hfev2 fk (Or.inr (hkLt.le (by omega)))).trans (hfev1 fk (Or.inr hkLt))
    · cases he' with
      | head =>
        have hevA : fKeysEval ρ₂ e.args = fKeysEval ρ₁ e.args :=
          fKeysEval_fupdTup (fun fk hfk => hfev2 fk (Or.inr hfk)) (hka.le (Nat.le_add_right _ _))
        have hevR : fKeysEval ρ₂ e.res = fKeysEval ρ₁ e.res :=
          fKeysEval_fupdTup (fun fk hfk => hfev2 fk (Or.inr hfk))
            (hrs ▸ fKeysLt_freshFKeys e.ts s)
        rw [hevA, hevR]; exact hOkE
      | tail _ hm => exact hDone2 e' hm

private theorem completeSymTbl {m : Mem 64} {base : Nat} {tbl : SymTbl} {D : Nat → Bool}
    {ρ₀ : FEnv} (hTwf : SymTblWf base tbl) (hOk : PartialTblOk m D ρ₀ tbl)
    (hAtom : DAtom tbl.ops D) (hLoads : ∀ l ∈ tbl.loads, D l.vn = true) :
    ∃ ρ', (∀ {u} (fk : FKey u), (KeyIn D fk ∨ fk.FLt base) → fk.fev ρ' = fk.fev ρ₀) ∧
      SymTblOk m ρ' tbl := by
  have hFwd := opsFwd_reverse_of_symTblWf hTwf
  have hOkRev : ∀ e ∈ tbl.ops.reverse, fKeysIn D e.res →
      fKeysIn D e.args ∧ ∀ {P : Tup Val e.ts → Prop},
        OpCode.wp e.code (fKeysEval ρ₀ e.args) P ↔ P (fKeysEval ρ₀ e.res) :=
    fun e he => hOk.1 e (List.mem_reverse.1 he)
  have hAtomRev : DAtom tbl.ops.reverse D := fun e he => hAtom e (List.mem_reverse.1 he)
  rcases completeSymTbl_aux D ρ₀ tbl.ops.reverse base hFwd.1 hFwd.2 hOkRev hAtomRev ρ₀
      (fun _ _ => rfl) with
    ⟨ρ', hfev, hOps⟩
  refine ⟨ρ', hfev, fun e he {P} => hOps e (List.mem_reverse.2 he), fun l hl => ?_⟩
  have hDvn := hLoads l hl
  rcases hOk.2 l hl hDvn with ⟨haD, hld⟩
  have ha : l.addr.fev ρ' = l.addr.fev ρ₀ := hfev l.addr (Or.inl haD)
  have hv : ρ' l.lt l.vn = ρ₀ l.lt l.vn := hfev (.var l.vn) (Or.inl hDvn)
  rw [ha, hv]
  exact hld

@[expose] def TblSub (t₁ t₂ : SymTbl) : Prop :=
  (∀ e ∈ t₁.ops, e ∈ t₂.ops) ∧ (∀ l ∈ t₁.loads, l ∈ t₂.loads)

private theorem internOp_sub (tbl : SymTbl) : {sig ts : List Ty} →
    (code : OpCode sig ts) → (args : Tup FKey sig) →
    (∀ e ∈ tbl.ops, e ∈ (tbl.internOp code args).2.ops) ∧
    (tbl.internOp code args).2.loads = tbl.loads
  | _, _, .copy _, (_, ()) => ⟨fun _ h => h, rfl⟩
  | sig, ts, code, args => by
    unfold SymTbl.internOp
    split
    · exact ⟨fun _ h => h, rfl⟩
    · cases findSymOp tbl.ops sig ts code args with
      | some _ => exact ⟨fun _ h => h, rfl⟩
      | none => exact ⟨fun _ h => List.mem_cons_of_mem _ h, rfl⟩

private theorem symTblOk_internOp_wp {m : Mem 64} {tbl tbl₁ : SymTbl} {ρs : FEnv}
    (hOk1 : SymTblOk m ρs tbl₁)
    {sig ts : List Ty} (code : OpCode sig ts) (kArgs : Tup FKey sig)
    (hSub0 : ∀ e ∈ tbl.ops, e ∈ tbl₁.ops)
    (hSub1 : ∀ e ∈ (tbl.internOp code kArgs).2.ops, e ∈ tbl₁.ops)
    {P : Tup Val ts → Prop} :
    OpCode.wp code (fKeysEval ρs kArgs) P ↔ P (fKeysEval ρs (tbl.internOp code kArgs).1) := by
  revert hSub1
  unfold SymTbl.internOp
  split
  · intro _; exact Iff.rfl
  · intro hSub1
    cases hf : findSymOp tbl.ops sig ts code kArgs with
    | some res =>
      exact hOk1.1 _ (hSub0 _ (findSymOp_mem tbl.ops sig ts code kArgs res hf))
    | none =>
      rw [hf] at hSub1
      exact hOk1.1 _ (hSub1 _ List.mem_cons_self)

private theorem tblSub_of_storeStepSpec {rs jTs : List Ty} {tgt : TermTarget rs jTs} {st : Ty}
    {tbl₁ : SymTbl} :
    ∀ (p : StoreStep) {tbl : SymTbl} {D : Nat → Bool} {hits : List Nat} {aGoal : FKey i64}
      {ρ : FEnv} {e₂ : Expr Val Cont rs},
    StoreStepSpec tgt st true (fun _ t => t = tbl₁) p tbl D hits aGoal ρ e₂ →
    TblSub tbl tbl₁
  | .let_ rest, tbl, _, _, _, ρ, .let_ op k, hsp => by
    rcases hsp with ⟨_, kArgs, _, _, _, hsp'⟩
    have ih : TblSub (tbl.internOp op.code kArgs).2 tbl₁ := tblSub_of_storeStepSpec rest
      (hsp' (fKeysEval ρ (tbl.internOp op.code kArgs).1) ρ (fun _ _ => rfl) rfl)
    have hsub := internOp_sub tbl op.code kArgs
    exact ⟨fun e he => ih.1 e (hsub.1 e he), fun l hl => ih.2 l (by rw [hsub.2]; exact hl)⟩
  | .loadEmit rest, tbl, _, _, _, ρ, .load t _ k, hsp => by
    rcases hsp with ⟨_, _, _, _, _, _, hsp'⟩
    have ih := tblSub_of_storeStepSpec rest (hsp' (ρ t tbl.vnNext) ρ (fun _ _ => rfl) rfl)
    exact ⟨ih.1, fun l hl => ih.2 l (List.mem_append_left _ hl)⟩
  | .loadReuse _ rest, tbl, _, _, _, ρ, .load t _ k, hsp => by
    rcases hsp with ⟨_, entry, _, _, _, _, _, hsp'⟩
    exact tblSub_of_storeStepSpec rest (hsp' (ρ t entry.vn) ρ (fun _ _ => rfl) rfl)
  | .store _, _, _, _, _, _, .store _ _ _, hsp => by
    rcases hsp with ⟨_, _, _, rfl, _⟩
    exact ⟨fun _ h => h, fun _ h => h⟩
  | .let_ _, _, _, _, _, _, .load _ _ _, hsp | .let_ _, _, _, _, _, _, .store _ _ _, hsp
  | .let_ _, _, _, _, _, _, .call _ _ _ _, hsp | .let_ _, _, _, _, _, _, .jnz _ _ _, hsp
  | .let_ _, _, _, _, _, _, .jump _ _, hsp | .let_ _, _, _, _, _, _, .ret _, hsp
  | .let_ _, _, _, _, _, _, .exit _ _, hsp | .let_ _, _, _, _, _, _, .hlt, hsp
  | .let_ _, _, _, _, _, _, .group _ _, hsp
  | .loadEmit _, _, _, _, _, _, .let_ _ _, hsp | .loadEmit _, _, _, _, _, _, .store _ _ _, hsp
  | .loadEmit _, _, _, _, _, _, .call _ _ _ _, hsp | .loadEmit _, _, _, _, _, _, .jnz _ _ _, hsp
  | .loadEmit _, _, _, _, _, _, .jump _ _, hsp | .loadEmit _, _, _, _, _, _, .ret _, hsp
  | .loadEmit _, _, _, _, _, _, .exit _ _, hsp | .loadEmit _, _, _, _, _, _, .hlt, hsp
  | .loadEmit _, _, _, _, _, _, .group _ _, hsp
  | .loadReuse _ _, _, _, _, _, _, .let_ _ _, hsp
  | .loadReuse _ _, _, _, _, _, _, .store _ _ _, hsp
  | .loadReuse _ _, _, _, _, _, _, .call _ _ _ _, hsp
  | .loadReuse _ _, _, _, _, _, _, .jnz _ _ _, hsp
  | .loadReuse _ _, _, _, _, _, _, .jump _ _, hsp
  | .loadReuse _ _, _, _, _, _, _, .ret _, hsp
  | .loadReuse _ _, _, _, _, _, _, .exit _ _, hsp | .loadReuse _ _, _, _, _, _, _, .hlt, hsp
  | .loadReuse _ _, _, _, _, _, _, .group _ _, hsp
  | .store _, _, _, _, _, _, .let_ _ _, hsp | .store _, _, _, _, _, _, .load _ _ _, hsp
  | .store _, _, _, _, _, _, .call _ _ _ _, hsp | .store _, _, _, _, _, _, .jnz _ _ _, hsp
  | .store _, _, _, _, _, _, .jump _ _, hsp | .store _, _, _, _, _, _, .ret _, hsp
  | .store _, _, _, _, _, _, .exit _ _, hsp | .store _, _, _, _, _, _, .hlt, hsp
  | .store _, _, _, _, _, _, .group _ _, hsp => False.elim hsp

private theorem hoistStoreStep_untaken_T_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {jTs : List Ty} (tgt : TermTarget rs jTs) (st : Ty)
    (base : Nat) (tbl₁ : SymTbl) (ρs : FEnv) (hOk1 : SymTblOk m ρs tbl₁) :
    ∀ (p : StoreStep) (hn : Nat) (loads : List ((t : Ty) × IVal Val t))
      (ρh : FEnv) (tbl : SymTbl) (Dvn : Nat → Bool) (hits : List Nat) (aGoal : FKey i64)
      {G : Ctx (IVal Val) Val} {D : Ctx (JLabel Cont) Cont}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G D e₁ e₂ → StoreStepSpec tgt st true (fun _ t => t = tbl₁) p tbl Dvn hits aGoal ρs e₂ →
    SymTblWf base tbl → TblSub tbl tbl₁ → IGood ρh hn G →
    LoadsMatchSym ρh ρs hn loads tbl.loads →
    {cont : Nat → List ((t : Ty) × IVal Val t) → Arg (IVal Val) st → Arg (IVal Val) i64 →
      Tup (Arg (IVal Val)) jTs → Expr Val Cont rs} →
    (∀ hn' loads' ρh' v₁ (v₂ : Val st) a₁ (a₂ : Arg Val i64) args₁ vs₂,
      hn ≤ hn' → (∀ {u} (fk : FKey u), fk.FLt hn → fk.fev ρh' = fk.fev ρh) →
      LoadsMatchSym ρh' ρs hn' loads' tbl₁.loads →
      IArgGood ρh' hn' v₁ v₂ → IArgGood ρh' hn' a₁ a₂.val →
      aGoal.fev ρs = a₂.val → IArgsGood ρh' hn' args₁ vs₂ →
      wp Γ Q X (cont hn' loads' v₁ a₁ args₁) m) →
    wp Γ Q X (hoistStoreStep jTs st p hn loads e₁ cont) m
  | .let_ rest, hn, loads, ρh, tbl, Dvn, hits, aGoal, _, _, _, _, hwf, hsp,
    hTwf, hSub, hG, hL, cont, hcont => by
    cases hwf with
    | let_ hop hk =>
      cases hop with
      | @mk _ _ code args₁ args₂ hargs =>
        rcases hsp with ⟨hsafe, kArgs, hkev, _, hkLt, hsp'⟩
        dsimp only [hoistStoreStep, wp, Op.wp]
        rw [TRel.iout_vals hG hargs]
        let r₀ := fKeysEval ρs (tbl.internOp code kArgs).1
        have hsp_next := hsp' r₀ ρs (fun _ _ => rfl) rfl
        have hSub1 := tblSub_of_storeStepSpec rest hsp_next
        have hInt := symTblWf_internOp hTwf code hsafe kArgs hkLt
        have hiff : ∀ (P : Tup Val _ → Prop), OpCode.wp code (vals args₂) P ↔ P r₀ := fun P => by
          rw [← hkev]
          exact symTblOk_internOp_wp hOk1 code kArgs hSub.1 hSub1.1
        refine (hiff _).2 ?_
        refine hoistStoreStep_untaken_T_wp tgt st base tbl₁ ρs hOk1 rest (hn + _) loads
          (fupdTup ρh hn r₀) (tbl.internOp code kArgs).2
          (addKeys Dvn (tbl.internOp code kArgs).1) hits aGoal
          (hk (freshIVals _ r₀ hn) r₀) hsp_next hInt.1 hSub1 (hG.freshIVals r₀)
          (loadsMatchSym_mono_h (Nat.le_add_right _ _)
            (fun fk hfk => FKey.fev_fupdTup r₀ hfk) (hInt.2.2.2.2 ▸ hL))
          fun hn' loads' ρh' v₁ v₂ a₁ a₂ args₁ vs₂ hle hev hL'' hv ha haev hargs' => ?_
        exact hcont hn' loads' ρh' v₁ v₂ a₁ a₂ args₁ vs₂
          (Nat.le_trans (Nat.le_add_right _ _) hle)
          (fun fk hk => (hev fk (hk.le (Nat.le_add_right _ _))).trans (FKey.fev_fupdTup r₀ hk))
          hL'' hv ha haev hargs'
    | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp
  | .loadEmit rest, hn, loads, ρh, tbl, Dvn, hits, aGoal, _, _, _, _, hwf, hsp,
    hTwf, _, hG, hL, cont, hcont => by
    cases hwf with
    | load t ha hk =>
      rcases hsp with ⟨_, aKey, haev, _, haLt, _, hsp'⟩
      dsimp only [hoistStoreStep, wp]
      rw [argRel_iout_val hG ha, ← haev]
      let v : Val t := ρs t tbl.vnNext
      have hsp_next := hsp' v ρs (fun _ _ => rfl) rfl
      have hSub1 := tblSub_of_storeStepSpec rest hsp_next
      have hentry_in : ⟨tbl.loads.length, t, aKey, tbl.vnNext⟩ ∈ tbl₁.loads :=
        hSub1.2 _ (by simp)
      have hv : loadVal m t (aKey.fev ρs) = some v := hOk1.2 _ hentry_in
      refine ⟨v, hv, ?_⟩
      have hTwf1 := symTblWf_loadEmit hTwf t aKey haLt
      have hL' := loadsMatchSym_append aKey v hL (fupd ρh hn v) ρs
        (fun fk hfk => FKey.fev_fupd v hfk) (fun _ _ => rfl)
        (by dsimp only [FKey.fev]; exact fupd_eq ρh hn v) rfl
      refine hoistStoreStep_untaken_T_wp tgt st base tbl₁ ρs hOk1 rest (hn + 1)
        (loads ++ [⟨t, (.var v, .var hn)⟩]) (fupd ρh hn v) _
        (addVN Dvn tbl.vnNext) (tbl.loads.length :: hits) aGoal
        (hk (.var v, .var hn) v) hsp_next hTwf1 hSub1 (hG.freshOne v) hL'
        fun hn' loads' ρh' v₁ v₂ a₁ a₂ args₁ vs₂ hle hev hL'' hv' ha' haev' hargs' => ?_
      exact hcont hn' loads' ρh' v₁ v₂ a₁ a₂ args₁ vs₂ (Nat.le_trans (Nat.le_succ _) hle)
        (fun fk hk => (hev fk (hk.le (Nat.le_succ _))).trans (FKey.fev_fupd v hk))
        hL'' hv' ha' haev' hargs'
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp
  | .loadReuse slot rest, hn, loads, ρh, tbl, Dvn, hits, aGoal, G, _, _, _, hwf, hsp,
    hTwf, hSub, hG, hL, cont, hcont => by
    cases hwf with
    | load t _ hk =>
      rcases hsp with ⟨aKey, entry, _, _, _, hfind, rfl, hsp'⟩
      have hmem := findSymLoad_mem tbl.loads t aKey entry hfind
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem.1
      have hsl := (hTwf.2.2.1 j entry hj).1
      rcases loadsMatchSym_lookup hL (hsl ▸ hj) hmem.2.1 with
        ⟨iv, hl_eq, hiv1, hiv2, hivlt⟩
      dsimp only [hoistStoreStep]
      rw [hl_eq]; dsimp only
      cases hdec : tyDecEq t t with
      | isFalse hne => exact absurd rfl hne
      | isTrue _ =>
        have hG' : IGood ρh hn (⟨t, iv, ρs t entry.vn⟩ :: G) := fun p hp => by
          cases hp with
          | head => exact ⟨by rw [hiv1]; rfl, hiv2, hivlt⟩
          | tail _ hm => exact hG p hm
        have hsp_next := hsp' (ρs t entry.vn) ρs (fun _ _ => rfl) rfl
        exact hoistStoreStep_untaken_T_wp tgt st base tbl₁ ρs hOk1 rest hn loads ρh tbl
          (addVN Dvn entry.vn) _ aGoal (hk iv (ρs t entry.vn)) hsp_next hTwf hSub hG' hL hcont
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp
  | .store tail, hn, loads, ρh, tbl, _, _, aGoal, _, _, _, _, hwf, hsp,
    _, _, hG, hL, cont, hcont => by
    cases hwf with
    | store hv ha hk =>
      rcases hsp with ⟨hst, haev, _, htbl, htail⟩
      subst hst; subst htbl
      dsimp only [hoistStoreStep]
      cases hdec : tyDecEq _ _ with
      | isFalse hne => exact absurd rfl hne
      | isTrue _ =>
        refine hoistStoreTail_untaken_wp tgt tail hn hk htail hG
          fun hn' ρh' args₁ vs₂ hle hev hargs' => ?_
        have hL' := loadsMatchSym_mono_h hle hev hL
        have hv' := iargGood_mono hle hev (iargGood_of_argRel hG hv)
        have ha' := iargGood_mono hle hev (iargGood_of_argRel hG ha)
        exact hcont hn' loads ρh' _ _ _ _ args₁ vs₂ hle hev hL' hv' ha' haev hargs'
    | let_ _ _ | roAddr _ _ | fnAddr _ _ | load _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _ | jnz _ _ _ | jump _ _
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => exact False.elim hsp

/-! ## Store-sinking diamond hoisting `WP` (`hoistStoreArms_wp`) -/

theorem hoistStoreArms_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {jTs : List Ty} (tgt : TermTarget rs jTs) (hsig : isSelectSig jTs = true)
    (sp : StoreDiamondPlan) (next : Nat) {ρ : FEnv} {G : Ctx (IVal Val) Val}
    {D_T D_E : Ctx (JLabel Cont) Cont}
    {c₁ : Arg (IVal Val) .bool} {c₂ : Arg Val .bool}
    {t₁ e₁ : Expr (IVal Val) (JLabel Cont) rs} {t₂ e₂ : Expr Val Cont rs}
    (hc : ArgRel G .bool c₁ c₂) (ht : Wf G D_T t₁ t₂) (he : Wf G D_E e₁ e₂)
    (hsp : StoreDiamondSpec tgt sp next ρ t₂ e₂) (hG : IGood ρ next G)
    (hwp : wp Γ Q X (.jnz c₂ t₂ e₂) m)
    {fin : Tup (Arg Val) jTs → Expr Val Cont rs}
    (hfin : ∀ (sel : Tup (Arg Val) jTs) (m' : Mem 64),
      tgt.wp Q (vals sel) m' → wp Γ Q X (fin sel) m') :
    wp Γ Q X (hoistStoreArms jTs sp next c₁ t₁ e₁ fin) m := by
  rcases hsp with ⟨hselTy, tbl₁, aGoal, hTwf1, _, haLt, hspT, hspE⟩
  dsimp only [hoistStoreArms]
  dsimp only [wp] at hwp
  have hce := argRel_iout_val hG hc
  refine bool_val_cases hce (fun hcv hcv1 => ?_) (fun hcv hcv1 => ?_)
  · have hspT0 := hspT ρ (fun _ _ => rfl)
    refine hoistStoreStep_taken_wp tgt sp.storeTy true next (fun _ tbl => tbl = tbl₁) sp.armT
      next [] ρ ρ ⟨next, [], []⟩ (fun i => decide (i < next)) [] aGoal ht hspT0
      (symTblWf_empty next) (symTblOk_empty m ρ next) hG (loadsMatchSym_empty ρ ρ next)
      (fun i hi => by simpa using hi) (hwp.1 hcv)
      fun hn₁ loads₁ ρh₁ ρs₁ tbl₁' _ vT₁ vT₂ aT₁ aT₂ argsT₁ vsT hleH₁ _
        heqH₁ heqS₁ _ hOk₁ htblEq hL₁ hvT haT haevT hargsT htgtT hstokT => ?_
    rw [htblEq] at hOk₁ hL₁
    have hspE1 := hspE ρs₁ (fun fk hfk => heqS₁ fk hfk)
    refine hoistStoreStep_untaken_E_wp tgt sp.storeTy next
      (fun hits tbl => tbl.loads = tbl₁.loads ∧ ∀ s, s < tbl₁.loads.length → s ∈ hits)
      sp.armE hn₁ loads₁ ρh₁ ρs₁ tbl₁ (fun i => decide (i < next)) [] aGoal he hspE1
      hTwf1 hOk₁ (hG.mono hleH₁ heqH₁) hL₁
      (fun i hi => Nat.lt_of_lt_of_le (by simpa using hi) hTwf1.1)
      fun hn₂ ρh₂ vE₁ vE₂ _ argsE₁ vsE hleH₂ heqH₂ hvE hargsE => ?_
    have hvT₂ := iargGood_mono hleH₂ heqH₂ hvT
    have haT₂ := iargGood_mono hleH₂ heqH₂ haT
    have hargsT₂ := iargsGood_mono hleH₂ heqH₂ hargsT
    refine emitSelectTy_ext_wp (iout c₁) sp.storeTy hselTy ρh₂ hn₂ hvT₂ hvE
      fun ρh₃ hn₃ selV hle₃ heq₃ hselV => ?_
    have haT₃ := iargGood_mono hle₃ heq₃ haT₂
    have hargsT₃ := iargsGood_mono hle₃ heq₃ hargsT₂
    have hargsE₃ := iargsGood_mono hle₃ heq₃ hargsE
    dsimp only [wp]
    rw [haT₃.1, hselV, hcv1]
    refine ⟨hstokT, ?_⟩
    refine emitSelectTup_wp (iout c₁) jTs hsig ρh₃ hn₃ hargsT₃ hargsE₃ fun sel hsel_eq => ?_
    refine hfin sel (storeMem m sp.storeTy aT₂.val vT₂) ?_
    simpa [hsel_eq, hcv1] using htgtT
  · have hD0_lt : ∀ i, decide (i < next) = true → i < tbl₁.vnNext :=
      fun i hi => Nat.lt_of_lt_of_le (by simpa using hi) hTwf1.1
    rcases partialTblOk_of_symTblWf_base m ρ hTwf1 with ⟨hPOk0, hAtom0⟩
    rcases storeArmE_extract_taken sp.storeTy next
      (fun hits tbl => tbl.loads = tbl₁.loads ∧ ∀ s, s < tbl₁.loads.length → s ∈ hits) aGoal
      sp.armE (hspE ρ (fun _ _ => rfl)) hTwf1 hPOk0 hD0_lt hAtom0
      (fun _ _ hm => by cases hm) (hwp.2 hcv) with
      ⟨D_E, ρ_E, tbl_E, _, hsubE, hfevE, _, _, hloadsE, hopsE, hPOkE, hAtomE, hHitsE,
        ⟨_, hallHits⟩, _⟩
    have hPOk1 : PartialTblOk m D_E ρ_E tbl₁ :=
      ⟨fun e he => hPOkE.1 e (hopsE e he), fun l hl => hPOkE.2 l (hloadsE.symm ▸ hl)⟩
    have hAtom1 : DAtom tbl₁.ops D_E := fun e he => hAtomE e (hopsE e he)
    have hLoads1 : ∀ l ∈ tbl₁.loads, D_E l.vn = true := by
      intro l hl
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      have hsl := (hTwf1.2.2.1 j l hj).1
      have hjlt : j < tbl₁.loads.length := (List.getElem?_eq_some_iff.1 hj).1
      exact hHitsE l (hloadsE.symm ▸ hl) (hsl ▸ hallHits j hjlt)
    rcases completeSymTbl hTwf1 hPOk1 hAtom1 hLoads1 with ⟨ρ_sh, hfev_sh, hOk_sh⟩
    have hEq_sh : ∀ {u} (fk : FKey u), fk.FLt next → fk.fev ρ_sh = fk.fev ρ := by
      intro u fk hfk
      have hD : KeyIn (fun i => decide (i < next)) fk := by
        cases fk with | imm _ => trivial | var i => exact decide_eq_true hfk
      have hDE : KeyIn D_E fk := keyIn_mono hsubE hD
      exact (hfev_sh fk (Or.inl hDE)).trans (hfevE fk hD)
    refine hoistStoreStep_untaken_T_wp tgt sp.storeTy next tbl₁ ρ_sh hOk_sh sp.armT
      next [] ρ ⟨next, [], []⟩ (fun i => decide (i < next)) [] aGoal ht
      (hspT ρ_sh hEq_sh) (symTblWf_empty next) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      hG (loadsMatchSym_empty ρ ρ_sh next)
      fun hn₁ loads₁ ρh₁ vT₁ vT₂ aT₁ aT₂ argsT₁ vsT hleH₁ heqH₁ hL₁ hvT haT haevT hargsT => ?_
    refine hoistStoreStep_taken_wp tgt sp.storeTy false next
      (fun hits tbl => tbl.loads = tbl₁.loads ∧ ∀ s, s < tbl₁.loads.length → s ∈ hits)
      sp.armE hn₁ loads₁ ρh₁ ρ_sh tbl₁ (fun i => decide (i < next)) [] aGoal he
      (hspE ρ_sh hEq_sh) hTwf1 hOk_sh (hG.mono hleH₁ heqH₁) hL₁
      (fun i hi => Nat.lt_of_lt_of_le (by simpa using hi) hTwf1.1) (hwp.2 hcv)
      fun hn₂ loads₂ ρh₂ ρs₂ tbl₂ _ vE₁ vE₂ _ aE₂ argsE₁ vsE hleH₂ _
        heqH₂ heqS₂ _ _ _ _ hvE _ haevE hargsE htgtE hstokE => ?_
    have hvT₂ := iargGood_mono hleH₂ heqH₂ hvT
    have haT₂ := iargGood_mono hleH₂ heqH₂ haT
    have hargsT₂ := iargsGood_mono hleH₂ heqH₂ hargsT
    have haeq : aE₂.val = aT₂.val :=
      haevE.symm.trans ((heqS₂ aGoal haLt).trans haevT)
    refine emitSelectTy_ext_wp (iout c₁) sp.storeTy hselTy ρh₂ hn₂ hvT₂ hvE
      fun ρh₃ hn₃ selV hle₃ heq₃ hselV => ?_
    have haT₃ := iargGood_mono hle₃ heq₃ haT₂
    have hargsT₃ := iargsGood_mono hle₃ heq₃ hargsT₂
    have hargsE₃ := iargsGood_mono hle₃ heq₃ hargsE
    dsimp only [wp]
    rw [haT₃.1, hselV, hcv1, ← haeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hstokE, ?_⟩
    refine emitSelectTup_wp (iout c₁) jTs hsig ρh₃ hn₃ hargsT₃ hargsE₃ fun sel hsel_eq => ?_
    refine hfin sel (storeMem m sp.storeTy aE₂.val vE₂) ?_
    simpa [hsel_eq, hcv1] using htgtE

/-! ## Short-circuit 0-parameter `.group` helpers -/

theorem isJumpTag0_eq_of_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (bId : Nat) {G : Ctx (IVal V₁) (IVal V₂)} {D : Ctx (JLabel L₁) (JLabel L₂)}
    {D' : Ctx L₁ L₂} {e₁ : Expr (IVal V₁) (JLabel L₁) rs}
    {e₂ : Expr (IVal V₂) (JLabel L₂) rs} (hwf : Wf G D e₁ e₂) (hD : TagD D D') :
    isJumpTag0 bId e₁ = isJumpTag0 bId e₂ := by
  cases hwf with
  | @jump _ _ ts j₁ j₂ _ _ hj _ =>
    have hj' := hD _ hj
    cases ts with
    | cons _ _ => cases j₁ <;> cases j₂ <;> rfl
    | nil => cases j₁ <;> cases j₂ <;> dsimp only [isJumpTag0] <;> simp_all
  | _ => rfl

theorem noTagJump_eq_of_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (bId : Nat) {D : Ctx (JLabel L₁) (JLabel L₂)} {D' : Ctx L₁ L₂}
    (hD : TagD D D') :
    ∀ (fuel : Nat) {G : Ctx (IVal V₁) (IVal V₂)}
      {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs},
    Wf G D e₁ e₂ → noTagJump fuel bId e₁ = noTagJump fuel bId e₂
  | 0, _, _, _, _ => rfl
  | fuel + 1, _, _, _, hwf => by
    cases hwf with
    | let_ _ hk => exact noTagJump_eq_of_wf bId hD fuel (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | roAddr _ hk =>
      exact noTagJump_eq_of_wf bId hD fuel (hk (.imm default, .var 0) (.imm default, .var 0))
    | fnAddr _ hk =>
      exact noTagJump_eq_of_wf bId hD fuel (hk (.imm default, .var 0) (.imm default, .var 0))
    | load _ _ hk =>
      exact noTagJump_eq_of_wf bId hD fuel (hk (.imm default, .var 0) (.imm default, .var 0))
    | store _ _ hk => exact noTagJump_eq_of_wf bId hD fuel hk
    | call _ _ hk => exact noTagJump_eq_of_wf bId hD fuel (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | callTable _ _ _ hk =>
      exact noTagJump_eq_of_wf bId hD fuel (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | callInd _ _ hk =>
      exact noTagJump_eq_of_wf bId hD fuel (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | jnz _ ht he =>
      dsimp only [noTagJump]
      rw [noTagJump_eq_of_wf bId hD fuel ht, noTagJump_eq_of_wf bId hD fuel he]
    | @jump _ _ _ j₁ j₂ _ _ hj _ =>
      have hj' := hD _ hj
      cases j₁ <;> cases j₂ <;> dsimp only [noTagJump] <;> simp_all
    | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => rfl

theorem noGroupExpr_eq_of_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {D : Ctx (JLabel L₁) (JLabel L₂)} :
    ∀ (fuel : Nat) {G : Ctx (IVal V₁) (IVal V₂)}
      {e₁ : Expr (IVal V₁) (JLabel L₁) rs} {e₂ : Expr (IVal V₂) (JLabel L₂) rs},
    Wf G D e₁ e₂ → noGroupExpr fuel e₁ = noGroupExpr fuel e₂
  | 0, _, _, _, _ => rfl
  | fuel + 1, _, _, _, hwf => by
    cases hwf with
    | let_ _ hk => exact noGroupExpr_eq_of_wf fuel (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | roAddr _ hk =>
      exact noGroupExpr_eq_of_wf fuel (hk (.imm default, .var 0) (.imm default, .var 0))
    | fnAddr _ hk =>
      exact noGroupExpr_eq_of_wf fuel (hk (.imm default, .var 0) (.imm default, .var 0))
    | load _ _ hk =>
      exact noGroupExpr_eq_of_wf fuel (hk (.imm default, .var 0) (.imm default, .var 0))
    | store _ _ hk => exact noGroupExpr_eq_of_wf fuel hk
    | call _ _ hk => exact noGroupExpr_eq_of_wf fuel (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | callTable _ _ _ hk => exact noGroupExpr_eq_of_wf fuel (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | callInd _ _ hk => exact noGroupExpr_eq_of_wf fuel (hk (dummyIVals _ 0) (dummyIVals _ 0))
    | jnz _ ht he =>
      dsimp only [noGroupExpr]
      rw [noGroupExpr_eq_of_wf fuel ht, noGroupExpr_eq_of_wf fuel he]
    | jump _ _ | ret _ | exit _ _ | hlt | stackalloc _ _ _ _ | group _ _ => rfl

theorem findFirstJump_ne_of_noTagJump {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} {bId : Nat} :
    ∀ {f1 f2 : Nat} {e : Expr (IVal V) (JLabel L) rs} {tgt : TaggedTarget L},
      f1 ≤ f2 → noTagJump f2 bId e = true → findFirstJump f1 e = some tgt → tgt.jId ≠ bId
  | 0, _, _, _, _, _, h => nomatch h
  | _ + 1, 0, _, _, hle, _, _ => absurd hle (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | _ + 1, _ + 1, .jump (.tag _ _) _, _, _, hno, hff => by
    simp only [findFirstJump, Option.some.injEq] at hff; subst hff
    simpa [noTagJump] using hno
  | _ + 1, _ + 1, .let_ _ _, _, hle, hno, hff =>
    findFirstJump_ne_of_noTagJump (Nat.le_of_succ_le_succ hle) hno hff
  | _ + 1, _ + 1, .jnz _ _ _, _, hle, hno, hff => by
    simp only [noTagJump, Bool.and_eq_true] at hno
    exact findFirstJump_ne_of_noTagJump (Nat.le_of_succ_le_succ hle) hno.1 hff
  | _ + 1, _ + 1, .jump (.outer _) _, _, _, _, hff
  | _ + 1, _ + 1, .jump (.loc _) _, _, _, _, hff
  | _ + 1, _ + 1, .roAddr _ _, _, _, _, hff
  | _ + 1, _ + 1, .fnAddr _ _, _, _, _, hff
  | _ + 1, _ + 1, .load _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .store _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .call _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .callTable _ _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .callInd _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .stackalloc _ _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .ret _, _, _, _, hff
  | _ + 1, _ + 1, .exit _ _, _, _, _, hff
  | _ + 1, _ + 1, .hlt, _, _, _, hff
  | _ + 1, _ + 1, .group _ _, _, _, _, hff => nomatch hff

theorem findFirstJumpStore_ne_of_noTagJump {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} {bId : Nat} :
    ∀ {f1 f2 : Nat} {e : Expr (IVal V) (JLabel L) rs} {tgt : TaggedTarget L},
      f1 ≤ f2 → noTagJump f2 bId e = true → findFirstJumpStore f1 e = some tgt → tgt.jId ≠ bId
  | 0, _, _, _, _, _, h => nomatch h
  | _ + 1, 0, _, _, hle, _, _ => absurd hle (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | _ + 1, _ + 1, .jump (.tag _ _) _, _, _, hno, hff => by
    simp only [findFirstJumpStore, Option.some.injEq] at hff; subst hff
    simpa [noTagJump] using hno
  | _ + 1, _ + 1, .let_ _ _, _, hle, hno, hff =>
    findFirstJumpStore_ne_of_noTagJump (Nat.le_of_succ_le_succ hle) hno hff
  | _ + 1, _ + 1, .load _ _ _, _, hle, hno, hff =>
    findFirstJumpStore_ne_of_noTagJump (Nat.le_of_succ_le_succ hle) hno hff
  | _ + 1, _ + 1, .store _ _ _, _, hle, hno, hff =>
    findFirstJumpStore_ne_of_noTagJump (Nat.le_of_succ_le_succ hle) hno hff
  | _ + 1, _ + 1, .jump (.outer _) _, _, _, _, hff
  | _ + 1, _ + 1, .jump (.loc _) _, _, _, _, hff
  | _ + 1, _ + 1, .roAddr _ _, _, _, _, hff
  | _ + 1, _ + 1, .fnAddr _ _, _, _, _, hff
  | _ + 1, _ + 1, .call _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .callTable _ _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .callInd _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .stackalloc _ _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .jnz _ _ _, _, _, _, hff
  | _ + 1, _ + 1, .ret _, _, _, _, hff
  | _ + 1, _ + 1, .exit _ _, _, _, _, hff
  | _ + 1, _ + 1, .hlt, _, _, _, hff
  | _ + 1, _ + 1, .group _ _, _, _, _, hff => nomatch hff

@[expose] def RelContD (D₁ D₂ : Ctx (JLabel Cont) Cont) : Prop :=
  (∀ p ∈ D₁, match p.2.1 with | .outer l => l = p.2.2 | _ => True) ∧
  (∀ p ∈ D₂, match p.2.1 with | .outer l => l = p.2.2 | _ => True) ∧
  (∀ {ts} (j : JLabel Cont ts) (c₁ c₂ : Cont ts),
    ⟨ts, j, c₁⟩ ∈ D₁ → ⟨ts, j, c₂⟩ ∈ D₂ → ∀ xs m, c₁ xs m → c₂ xs m)

theorem RelContD.of_short {bId : Nat} {J_out J_src : Cont []}
    {D₀ : Ctx (JLabel Cont) Cont} (hD₀ : TagContD bId D₀)
    (hJ : ∀ u m, J_src u m → J_out u m) :
    RelContD (⟨[], .tag bId J_out, J_src⟩ :: D₀) (⟨[], .tag bId J_out, J_out⟩ :: D₀) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun {ts} j c₁ c₂ h1 h2 xs m hc => ?_⟩
  · cases hp with
    | head => trivial
    | tail _ hm => have hd := hD₀.1 p hm; cases hp1 : p.2.1 <;> simp_all
  · cases hp with
    | head => trivial
    | tail _ hm => have hd := hD₀.1 p hm; cases hp1 : p.2.1 <;> simp_all
  · cases h1 with
    | head =>
      cases h2 with
      | head => exact hJ xs m hc
      | tail _ h2' =>
        have hd := hD₀.1 _ h2'
        exact absurd hd.1 (Nat.lt_irrefl bId)
    | tail _ h1' =>
      have hd1 := hD₀.1 _ h1'
      cases h2 with
      | head => exact absurd hd1.1 (Nat.lt_irrefl bId)
      | tail _ h2' =>
        have hd2 := hD₀.1 _ h2'
        cases j <;> simp_all

theorem RelContD.append_outer {D₁ D₂ : Ctx (JLabel Cont) Cont} (hD : RelContD D₁ D₂) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    RelContD (Tup.zip (Js.map fun _ l => .outer l) Js ++ D₁)
             (Tup.zip (Js.map fun _ l => .outer l) Js ++ D₂)
  | [], () => hD
  | ts0 :: tail, (J, Js) => by
    have ih := RelContD.append_outer hD Js
    have ho1 : ∀ p ∈ ⟨ts0, JLabel.outer J, J⟩ :: (Tup.zip (Js.map fun _ l => .outer l) Js ++ D₁),
        match p.2.1 with | .outer l => l = p.2.2 | _ => True := by
      intro p hp
      cases hp with
      | head => rfl
      | tail _ hm => exact ih.1 p hm
    have ho2 : ∀ p ∈ ⟨ts0, JLabel.outer J, J⟩ :: (Tup.zip (Js.map fun _ l => .outer l) Js ++ D₂),
        match p.2.1 with | .outer l => l = p.2.2 | _ => True := by
      intro p hp
      cases hp with
      | head => rfl
      | tail _ hm => exact ih.2.1 p hm
    refine ⟨ho1, ho2, fun {ts} j c₁ c₂ h1 h2 xs m hc => ?_⟩
    cases j with
    | outer l =>
      have e1 : l = c₁ := ho1 ⟨ts, .outer l, c₁⟩ h1
      have e2 : l = c₂ := ho2 ⟨ts, .outer l, c₂⟩ h2
      subst e1; subst e2; exact hc
    | loc id =>
      simp only [Tup.map, Tup.zip, List.cons_append] at h1 h2
      cases h1 with
      | tail _ h1' =>
        cases h2 with
        | tail _ h2' => exact ih.2.2 (.loc id) c₁ c₂ h1' h2' xs m hc
    | tag id l =>
      simp only [Tup.map, Tup.zip, List.cons_append] at h1 h2
      cases h1 with
      | tail _ h1' =>
        cases h2 with
        | tail _ h2' => exact ih.2.2 (.tag id l) c₁ c₂ h1' h2' xs m hc

private theorem wp_rel_mono_aux {Γ : Env} {rs : List Ty}
    (e₁ : Expr (IVal Val) (JLabel Cont) rs) :
    ∀ {Q : Post rs} {X : XPost} {G : Ctx (IVal Val) Val} {D₁ D₂ : Ctx (JLabel Cont) Cont}
      {e_a e_b : Expr Val Cont rs} {ρ : FEnv} {next : Nat} {m : Mem 64},
    Wf G D₁ e₁ e_a → Wf G D₂ e₁ e_b → RelContD D₁ D₂ → IGood ρ next G →
    wp Γ Q X e_a m → wp Γ Q X e_b m := by
  induction e₁ using Expr.induct with
  | let_ op k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | let_ hop_a hk_a =>
      cases h2 with
      | let_ hop_b hk_b =>
        cases hop_a with
        | mk code hargs_a =>
          cases hop_b with
          | mk _ hargs_b =>
            dsimp only [wp, Op.wp] at hw ⊢
            rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hw
            exact OpCode.wp_mono code _ (fun r hr =>
              ih (freshIVals _ r next) (hk_a _ r) (hk_b _ r) hD (hG.freshIVals r) hr) hw
  | roAddr sym k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | roAddr _ hk_a => exact False.elim hw
  | fnAddr sym k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | fnAddr _ hk_a => exact False.elim hw
  | load t a k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | load _ ha_a hk_a =>
      cases h2 with
      | load _ ha_b hk_b =>
        rcases hw with ⟨v, hv, hka⟩
        rw [← argRel_iout_val hG ha_a, argRel_iout_val hG ha_b] at hv
        exact ⟨v, hv, ih (.var v, .var next) (hk_a _ v) (hk_b _ v) hD (hG.freshOne v) hka⟩
  | store v a k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | store hv_a ha_a hk_a =>
      cases h2 with
      | store hv_b ha_b hk_b =>
        dsimp only [wp] at hw ⊢
        rw [← argRel_iout_val hG hv_a, argRel_iout_val hG hv_b,
            ← argRel_iout_val hG ha_a, argRel_iout_val hG ha_b] at hw
        exact ⟨hw.1, ih hk_a hk_b hD hG hw.2⟩
  | call f args k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | call _ hargs_a hk_a =>
      cases h2 with
      | call _ hargs_b hk_b =>
        rcases hw with ⟨P, E, hΓ, hP, hE⟩
        rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hΓ
        exact ⟨P, E, hΓ, fun r m' hp =>
          ih (freshIVals _ r next) (hk_a _ r) (hk_b _ r) hD (hG.freshIVals r) (hP r m' hp), hE⟩
  | callTable tbl idx args k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | callTable _ hidx_a hargs_a hk_a =>
      cases h2 with
      | callTable _ hidx_b hargs_b hk_b =>
        rcases hw with ⟨f, hf, P, E, hΓ, hP, hE⟩
        rw [← argRel_iout_val hG hidx_a, argRel_iout_val hG hidx_b] at hf
        rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hΓ
        exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
          ih (freshIVals _ r next) (hk_a _ r) (hk_b _ r) hD (hG.freshIVals r) (hP r m' hp), hE⟩
  | callInd fn args k ih =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | callInd _ _ _ => exact False.elim hw
  | stackalloc size align body k ihb ihk =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | @stackalloc _ _ _ _ _ _ _ _ k_a hb_a hk_a =>
      cases h2 with
      | stackalloc _ _ hb_b hk_b =>
        rcases hw with ⟨hok, hw⟩
        refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
        have hdone0 : ∀ res m_out,
            (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k_a res) m') →
            done res m_out :=
          fun res m_out ⟨m', hm', hkr⟩ =>
            hdone res m_out ⟨m', hm',
              ihk (freshIVals _ res next) (hk_a _ res) (hk_b _ res) hD (hG.freshIVals res) hkr⟩
        have hD1 : RelContD [⟨_, .outer done, done⟩] [⟨_, .outer done, done⟩] := by
          refine ⟨?_, ?_, ?_⟩
          · intro _ hp; cases hp with | head => rfl | tail _ hp => nomatch hp
          · intro _ hp; cases hp with | head => rfl | tail _ hp => nomatch hp
          · intro _ _ _ _ h1 h2 _ _ hc
            cases h1 with
            | head => cases h2 with | head => exact hc | tail _ h2 => nomatch h2
            | tail _ h1 => nomatch h1
        exact ihb (.var p, .var next) (.outer done) (hb_a _ p _ done) (hb_b _ p _ done)
          hD1 (hG.freshOne (t := i64) p) (hw p bs hal hlen m_all hm done hdone0)
  | jnz c t e iht ihe =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | jnz hc_a ht_a he_a =>
      cases h2 with
      | jnz hc_b ht_b he_b =>
        dsimp only [wp] at hw ⊢
        rw [← argRel_iout_val hG hc_a, argRel_iout_val hG hc_b] at hw
        exact ⟨fun hc => iht ht_a ht_b hD hG (hw.1 hc),
               fun hc => ihe he_a he_b hD hG (hw.2 hc)⟩
  | jump j args =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | jump hj_a hargs_a =>
      cases h2 with
      | jump hj_b hargs_b =>
        dsimp only [wp] at hw ⊢
        rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hw
        exact hD.2.2 j _ _ hj_a hj_b _ m hw
  | ret vs =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 _ hG hw
    cases h1 with
    | ret hvs_a =>
      cases h2 with
      | ret hvs_b =>
        dsimp only [wp] at hw ⊢
        rw [← TRel.iout_vals hG hvs_a, TRel.iout_vals hG hvs_b] at hw
        exact hw
  | exit f args =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 _ hG hw
    cases h1 with
    | exit _ hargs_a =>
      cases h2 with
      | exit _ hargs_b =>
        dsimp only [wp] at hw ⊢
        rw [← TRel.iout_vals hG hargs_a, TRel.iout_vals hG hargs_b] at hw
        exact hw
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ _ h1 _ _ _ hw
    cases h1
    exact False.elim hw
  | group bodies k ihb ihk =>
    intro Q X G D₁ D₂ e_a e_b ρ next m h1 h2 hD hG hw
    cases h1 with
    | group hb_a hk_a =>
      cases h2 with
      | group hb_b hk_b =>
        intro Js hclosed_b
        have hD' := hD.append_outer Js
        refine ihk (Js.map fun _ l => .outer l) (hk_a _ Js) (hk_b _ Js) hD' hG (hw Js ?_)
        rw [closed_iff] at hclosed_b ⊢
        intro ts i xs m' hba
        exact hclosed_b i xs m' (ihb (Js.map fun _ l => .outer l) i (freshIVals ts xs next)
          (WfB.get (hb_a _ Js) i _ xs) (WfB.get (hb_b _ Js) i _ xs) hD' (hG.freshIVals xs) hba)

theorem wp_rel_mono {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (e₁ : Expr (IVal Val) (JLabel Cont) rs) :
    ∀ {G : Ctx (IVal Val) Val} {D₁ D₂ : Ctx (JLabel Cont) Cont}
      {e_a e_b : Expr Val Cont rs} {ρ : FEnv} {next : Nat} {m : Mem 64},
    Wf G D₁ e₁ e_a → Wf G D₂ e₁ e_b → RelContD D₁ D₂ → IGood ρ next G →
    wp Γ Q X e_a m → wp Γ Q X e_b m :=
  wp_rel_mono_aux e₁

private def dummyVals0 : (ts : List Ty) → Tup Val ts
  | [] => ()
  | _ :: ts => (default, dummyVals0 ts)

private theorem findFirstJump_mem_ne {G : Ctx (IVal Val) Val}
    {bId : Nat} {J_out c₀ : Cont []} {D₀ : Ctx (JLabel Cont) Cont} (hD₀ : TagContD bId D₀) :
    ∀ (fuel : Nat) {rs : List Ty}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G (⟨[], .tag bId J_out, c₀⟩ :: D₀) e₁ e₂ →
    ∀ {jTs jId jLbl}, jId ≠ bId → findFirstJump fuel e₁ = some ⟨jTs, jId, jLbl⟩ →
      ⟨jTs, .tag jId jLbl, jLbl⟩ ∈ D₀
  | 0, _, _, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, _, _, _, hwf, _, _, _, hne, h => by
    cases hwf with
    | let_ _ hk =>
      exact findFirstJump_mem_ne hD₀ fuel (hk (dummyIVals _ 0) (dummyVals0 _)) hne h
    | jnz _ ht _ =>
      exact findFirstJump_mem_ne hD₀ fuel ht hne h
    | @jump _ _ _ j₁ j₂ _ _ hj _ =>
      cases j₁ with
      | outer _ | loc _ => nomatch h
      | tag id l =>
        simp only [findFirstJump, Option.some.injEq, TaggedTarget.mk.injEq] at h
        rcases h with ⟨rfl, rfl, heq⟩
        have hfl := eq_of_heq heq; subst hfl
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hj' =>
          have hd := (hD₀.1 _ hj').2; subst hd; exact hj'
    | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _
    | callInd _ _ _
    | stackalloc _ _ _ _ | ret _ | exit _ _ | hlt | group _ _ => nomatch h

private theorem findFirstJumpStore_mem_ne {G : Ctx (IVal Val) Val}
    {bId : Nat} {J_out c₀ : Cont []} {D₀ : Ctx (JLabel Cont) Cont} (hD₀ : TagContD bId D₀) :
    ∀ (fuel : Nat) {rs : List Ty}
      {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs},
    Wf G (⟨[], .tag bId J_out, c₀⟩ :: D₀) e₁ e₂ →
    ∀ {jTs jId jLbl}, jId ≠ bId → findFirstJumpStore fuel e₁ = some ⟨jTs, jId, jLbl⟩ →
      ⟨jTs, .tag jId jLbl, jLbl⟩ ∈ D₀
  | 0, _, _, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, _, _, _, hwf, _, _, _, hne, h => by
    cases hwf with
    | let_ _ hk =>
      exact findFirstJumpStore_mem_ne hD₀ fuel (hk (dummyIVals _ 0) (dummyVals0 _)) hne h
    | load _ _ hk =>
      exact findFirstJumpStore_mem_ne hD₀ fuel (hk (.imm default, .var 0) default) hne h
    | store _ _ hk =>
      exact findFirstJumpStore_mem_ne hD₀ fuel hk hne h
    | @jump _ _ _ j₁ j₂ _ _ hj _ =>
      cases j₁ with
      | outer _ | loc _ => nomatch h
      | tag id l =>
        simp only [findFirstJumpStore, Option.some.injEq, TaggedTarget.mk.injEq] at h
        rcases h with ⟨rfl, rfl, heq⟩
        have hfl := eq_of_heq heq; subst hfl
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hj' =>
          have hd := (hD₀.1 _ hj').2; subst hd; exact hj'
    | roAddr _ _ | fnAddr _ _ | call _ _ _ | callTable _ _ _ _ | callInd _ _ _ | stackalloc _ _ _ _
    | jnz _ _ _ | ret _ | exit _ _ | hlt | group _ _ => nomatch h

private theorem armSpec_of_checkArm_tag_ne {rs : List Ty} (jId bId : Nat)
    {jTs : List Ty} (jLbl : Cont jTs) {J_out c₀ : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {G : Ctx (IVal Val) Val} {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G (⟨[], .tag bId J_out, c₀⟩ :: D₀) e₁ e₂) (hD₀ : TagContD bId D₀)
    (hne : jId ≠ bId) (hj₀ : ⟨jTs, .tag jId jLbl, jLbl⟩ ∈ D₀)
    {jnzFuel letFuel next rem : Nat} {p : ArmPlan}
    (hc : checkArm (.tag jId jTs) jnzFuel letFuel next e₁ = some (p, rem)) :
    ArmSpec (.jump jLbl) p e₂ :=
  checkArm_peel (.tag jId jTs) (ArmSpec (.jump jLbl))
    (fun hs h => ⟨hs, h⟩) (fun ht he => ⟨ht, he⟩)
    (fun {_ j₁ _ _} hj hcond => by
      cases j₁ with
      | outer _ | loc _ => exact False.elim hcond
      | tag id l =>
        rcases hcond with ⟨rfl, rfl⟩
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hj' =>
          rcases hD₀.2 hj' hj₀ with ⟨h, heq⟩
          exact ⟨rfl, by simpa using heq⟩)
    (fun h => by cases h) hwf hc

private theorem storeTailSpec_of_checkStoreTail_tag_ne {rs : List Ty} (jId bId : Nat)
    {jTs : List Ty} (jLbl : Cont jTs) {J_out c₀ : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {G : Ctx (IVal Val) Val} {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G (⟨[], .tag bId J_out, c₀⟩ :: D₀) e₁ e₂) (hD₀ : TagContD bId D₀)
    (hne : jId ≠ bId) (hj₀ : ⟨jTs, .tag jId jLbl, jLbl⟩ ∈ D₀)
    {letFuel : Nat} {p : StoreTail}
    (hc : checkStoreTail (.tag jId jTs) letFuel e₁ = some p) :
    StoreTailSpec (.jump jLbl) p e₂ :=
  checkStoreTail_peel (.tag jId jTs) (StoreTailSpec (.jump jLbl))
    (fun hs h => ⟨hs, h⟩)
    (fun {_ j₁ _ _} hj hcond => by
      cases j₁ with
      | outer _ | loc _ => exact False.elim hcond
      | tag id l =>
        rcases hcond with ⟨rfl, rfl⟩
        cases hj with
        | head => exact absurd rfl hne
        | tail _ hj' =>
          rcases hD₀.2 hj' hj₀ with ⟨h, heq⟩
          exact ⟨rfl, by simpa using heq⟩)
    (fun h => by cases h) hwf hc

private theorem tryJnzDiamond_short_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {bId next : Nat} {ρ : FEnv} {G : Ctx (IVal Val) Val}
    {J_out c_T c_E : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {c₁ : Arg (IVal Val) .bool} {c₂ : Arg Val .bool}
    {t₁ e₁ : Expr (IVal Val) (JLabel Cont) rs} {t₂ e₂ : Expr Val Cont rs}
    (hc : ArgRel G .bool c₁ c₂)
    (ht : Wf G (⟨[], .tag bId J_out, c_T⟩ :: D₀) t₁ t₂)
    (he : Wf G (⟨[], .tag bId J_out, c_E⟩ :: D₀) e₁ e₂)
    (hD₀ : TagContD bId D₀) (hnoT : noTagJump 32 bId t₁ = true) (hG : IGood ρ next G)
    {m : Mem 64} (hw : wp Γ Q X (.jnz c₂ t₂ e₂) m) {res : Expr Val Cont rs}
    (hd : tryJnzDiamond true next c₁ t₁ e₁ = some res) :
    wp Γ Q X res m := by
  dsimp only [tryJnzDiamond] at hd
  cases hp : tryPureJnzDiamond true next c₁ t₁ e₁ with
  | some rp =>
    rw [hp] at hd; injection hd with hd'; subst hd'
    dsimp only [tryPureJnzDiamond] at hp
    cases hff : findFirstJump 8 t₁ with
    | none =>
      rw [hff] at hp; dsimp only at hp
      cases hsel : isSelectSigWith true rs <;> rw [hsel] at hp
      · simp at hp
      · cases h1 : checkArm .ret 2 4 next t₁ with
        | none => rw [h1] at hp; simp at hp
        | some resT =>
          cases h2 : checkArm .ret 2 4 next e₁ with
          | none => rw [h1, h2] at hp; simp at hp
          | some resE =>
            rw [h1, h2] at hp; simp only [↓reduceIte, Option.some.injEq] at hp; subst hp
            exact hoistJnzArms_wp .ret (isSelectSigWith_imp true rs hsel) resT.1 resE.1 next
              hc ht he (armSpec_of_checkArm_ret ht h1) (armSpec_of_checkArm_ret he h2) hG hw
              fun sel hs => by simpa [TermTarget.wp, wp] using hs
    | some tgt =>
      rcases tgt with ⟨jTs, jId, jLbl⟩
      rw [hff] at hp; dsimp only at hp
      cases hsel : isSelectSigWith true jTs <;> rw [hsel] at hp
      · simp at hp
      · cases h1 : checkArm (.tag jId jTs) 2 4 next t₁ with
        | none => rw [h1] at hp; simp at hp
        | some resT =>
          cases h2 : checkArm (.tag jId jTs) 2 4 next e₁ with
          | none => rw [h1, h2] at hp; simp at hp
          | some resE =>
            rw [h1, h2] at hp; simp only [↓reduceIte, Option.some.injEq] at hp; subst hp
            have hne : jId ≠ bId := findFirstJump_ne_of_noTagJump (by decide) hnoT hff
            have hj₀ := findFirstJump_mem_ne hD₀ 8 ht hne hff
            exact hoistJnzArms_wp (.jump jLbl) (isSelectSigWith_imp true jTs hsel)
              resT.1 resE.1 next hc ht he
              (armSpec_of_checkArm_tag_ne jId bId jLbl ht hD₀ hne hj₀ h1)
              (armSpec_of_checkArm_tag_ne jId bId jLbl he hD₀ hne hj₀ h2) hG hw
              fun sel hs => hs
  | none =>
    rw [hp] at hd
    dsimp only [tryStoreJnzDiamond] at hd
    cases hff : findFirstJumpStore 16 t₁ with
    | none =>
      rw [hff] at hd; dsimp only at hd
      cases hsel : isSelectSigWith true rs <;> rw [hsel] at hd
      · simp at hd
      · simp only [↓reduceIte] at hd
        cases hsp : checkStoreArms true .ret next t₁ e₁ <;> rw [hsp] at hd
        · cases hd
        · rename_i sp
          simp only [Option.map_some, Option.some.injEq] at hd; subst hd
          have hspec := storeDiamondSpec_of_checkStoreArms true .ret .ret next ρ
            (fun hwf => checkStoreTail_peel .ret (StoreTailSpec (rs := rs) .ret)
              (fun hs h => ⟨hs, h⟩)
              (fun {_ j₁ _ _} _ hc' => by cases j₁ <;> exact False.elim hc')
              (fun _ => by dsimp only [StoreTailSpec]) hwf)
            (fun hwf => checkStoreTail_peel .ret (StoreTailSpec (rs := rs) .ret)
              (fun hs h => ⟨hs, h⟩)
              (fun {_ j₁ _ _} _ hc' => by cases j₁ <;> exact False.elim hc')
              (fun _ => by dsimp only [StoreTailSpec]) hwf)
            ht he (symGIn_of_iGood hG) hsp
          exact hoistStoreArms_wp .ret (isSelectSigWith_imp true rs hsel) sp next hc ht he hspec
            hG hw fun sel _ hs' => by simpa [TermTarget.wp, wp] using hs'
    | some tgt =>
      rcases tgt with ⟨jTs, jId, jLbl⟩
      rw [hff] at hd; dsimp only at hd
      cases hsel : isSelectSigWith true jTs <;> rw [hsel] at hd
      · simp at hd
      · simp only [↓reduceIte] at hd
        cases hsp : checkStoreArms true (.tag jId jTs) next t₁ e₁ <;> rw [hsp] at hd
        · cases hd
        · rename_i sp
          simp only [Option.map_some, Option.some.injEq] at hd; subst hd
          have hne : jId ≠ bId := findFirstJumpStore_ne_of_noTagJump (by decide) hnoT hff
          have hj₀ := findFirstJumpStore_mem_ne hD₀ 16 ht hne hff
          have hspec := storeDiamondSpec_of_checkStoreArms true (.tag jId jTs) (.jump jLbl) next ρ
            (fun hwf hc' => storeTailSpec_of_checkStoreTail_tag_ne jId bId jLbl hwf hD₀ hne hj₀ hc')
            (fun hwf hc' => storeTailSpec_of_checkStoreTail_tag_ne jId bId jLbl hwf hD₀ hne hj₀ hc')
            ht he (symGIn_of_iGood hG) hsp
          exact hoistStoreArms_wp (.jump jLbl) (isSelectSigWith_imp true jTs hsel) sp next
            hc ht he hspec hG hw fun sel _ hs' => hs'

private theorem wp_of_isJumpTag0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {bId : Nat} {J_out J_src : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {G : Ctx (IVal Val) Val} {e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G (⟨[], .tag bId J_out, J_src⟩ :: D₀) e₁ e₂) (hD₀ : TagContD bId D₀)
    (hj0 : isJumpTag0 bId e₁ = true) {m : Mem 64} (hw : wp Γ Q X e₂ m) :
    J_src () m := by
  cases hwf with
  | @jump _ _ ts j₁ j₂ _ args₂ hj _ =>
    cases ts with
    | cons _ _ => cases j₁ <;> cases hj0
    | nil =>
      cases j₁ with
      | outer _ | loc _ => cases hj0
      | tag id l =>
        simp only [isJumpTag0, beq_iff_eq] at hj0; subst hj0
        cases hj with
        | head => simpa [wp, vals] using hw
        | tail _ hj' => exact absurd (hD₀.1 _ hj').1 (Nat.lt_irrefl id)
  | _ => cases hj0

theorem ifOptShort_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {bId : Nat} {J_out J_src : Cont []} {D₀ : Ctx (JLabel Cont) Cont}
    {b0₁ : Expr (IVal Val) (JLabel Cont) rs} {b0_src : Expr Val Cont rs}
    (hD₀ : TagContD bId D₀) (hnoB : noTagJump 32 bId b0₁ = true)
    (hJ : ∀ u m', J_src u m' → wp Γ Q X b0_src m' ∧ J_out u m') :
    ∀ (fuel : Nat) {G G_d : Ctx (IVal Val) Val}
      {e_d e₁ : Expr (IVal Val) (JLabel Cont) rs} {e₂ : Expr Val Cont rs}
      {next : Nat} {ρ : FEnv} {m : Mem 64},
    noGroupExpr fuel e_d = true →
    Wf G_d (⟨[], .tag bId J_out, J_src⟩ :: D₀) e_d e₂ →
    Wf G (⟨[], .tag bId J_out, J_src⟩ :: D₀) e₁ e₂ →
    Wf G (⟨[], .tag bId J_out, J_out⟩ :: D₀) b0₁ b0_src →
    IGood ρ next G → wp Γ Q X e₂ m →
    wp Γ Q X (ifOptShort bId b0₁ fuel next e₁) m
  | 0, _, _, _, _, _, _, _, _, hnoG, _, _, _, _, _ => nomatch hnoG
  | fuel + 1, G, _, _, _, _, next, ρ, m, hnoG, hwf_d, hwf, hb0, hG, hw => by
    cases hwf with
    | let_ hop hk =>
      cases hwf_d with
      | let_ _ hk_d =>
        cases hop with
        | @mk _ _ code _ args₂ hargs =>
          dsimp only [ifOptShort, wp, Op.wp] at hw ⊢
          rw [TRel.iout_vals hG hargs]
          exact OpCode.wp_mono code (vals args₂) (fun r hr =>
            ifOptShort_wp hD₀ hnoB hJ fuel hnoG (hk_d (dummyIVals _ 0) r)
              (hk (freshIVals _ r next) r)
              (hb0.weaken_G fun _ h => List.mem_append_right _ h)
              (hG.freshIVals r) hr) hw
    | roAddr _ _ => exact False.elim hw
    | fnAddr _ _ => exact False.elim hw
    | load t ha hk =>
      cases hwf_d with
      | load _ _ hk_d =>
        rcases hw with ⟨v, hv, hk2⟩
        dsimp only [ifOptShort, wp]
        rw [argRel_iout_val hG ha]
        exact ⟨v, hv, ifOptShort_wp hD₀ hnoB hJ fuel hnoG (hk_d (.imm default, .var 0) v)
          (hk (.var v, .var next) v) (hb0.weaken_G fun _ h => List.mem_cons_of_mem _ h)
          (hG.freshOne v) hk2⟩
    | store hv ha hk =>
      cases hwf_d with
      | store _ _ hk_d =>
        dsimp only [ifOptShort, wp] at hw ⊢
        rw [argRel_iout_val hG hv, argRel_iout_val hG ha]
        exact ⟨hw.1, ifOptShort_wp hD₀ hnoB hJ fuel hnoG hk_d hk hb0 hG hw.2⟩
    | call f hargs hk =>
      cases hwf_d with
      | call _ _ hk_d =>
        rcases hw with ⟨P, E, hΓ, hP, hE⟩
        dsimp only [ifOptShort, wp]
        rw [TRel.iout_vals hG hargs]
        exact ⟨P, E, hΓ, fun r m' hp =>
          ifOptShort_wp hD₀ hnoB hJ fuel hnoG (hk_d (dummyIVals _ 0) r)
            (hk (freshIVals _ r next) r)
            (hb0.weaken_G fun _ h => List.mem_append_right _ h)
            (hG.freshIVals r) (hP r m' hp), hE⟩
    | callTable tbl hidx hargs hk =>
      cases hwf_d with
      | callTable _ _ _ hk_d =>
        rcases hw with ⟨f, hf, P, E, hΓ, hP, hE⟩
        dsimp only [ifOptShort, wp]
        rw [argRel_iout_val hG hidx, TRel.iout_vals hG hargs]
        exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
          ifOptShort_wp hD₀ hnoB hJ fuel hnoG (hk_d (dummyIVals _ 0) r)
            (hk (freshIVals _ r next) r)
            (hb0.weaken_G fun _ h => List.mem_append_right _ h)
            (hG.freshIVals r) (hP r m' hp), hE⟩
    | callInd _ _ _ => exact False.elim hw
    | stackalloc _ _ _ _ => cases hwf_d; nomatch hnoG
    | @jnz _ _ c₁ c₂ t₁ t₂ e₁' e₂' hc ht he =>
      cases hwf_d with
      | jnz _ ht_d he_d =>
        simp only [noGroupExpr, Bool.and_eq_true] at hnoG
        have hfb : wp Γ Q X (.jnz (iout c₁) (ifOptShort bId b0₁ fuel next t₁)
            (ifOptShort bId b0₁ fuel next e₁')) m := by
          dsimp only [wp] at hw ⊢
          rw [argRel_iout_val hG hc]
          exact ⟨fun h => ifOptShort_wp hD₀ hnoB hJ fuel hnoG.1 ht_d ht hb0 hG (hw.1 h),
                 fun h => ifOptShort_wp hD₀ hnoB hJ fuel hnoG.2 he_d he hb0 hG (hw.2 h)⟩
        dsimp only [ifOptShort, tryShortJnz]
        by_cases h1 : (noTagJump 32 bId t₁ && noTagJump 32 bId e₁') = true
        · simp only [h1, ↓reduceIte]
          cases hd : tryJnzDiamond true next c₁ t₁ e₁' with
          | some res =>
            simp only [Bool.and_eq_true] at h1
            exact tryJnzDiamond_short_wp hc ht he hD₀ h1.1 hG hw hd
          | none => exact hfb
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (isJumpTag0 bId e₁' && noTagJump 32 bId t₁) = true
          · simp only [h2, ↓reduceIte]
            cases hd : tryJnzDiamond true next c₁ t₁ b0₁ with
            | some res =>
              simp only [Bool.and_eq_true] at h2
              have hw' : wp Γ Q X (.jnz c₂ t₂ b0_src) m :=
                ⟨hw.1, fun hcf => (hJ () m (wp_of_isJumpTag0 he hD₀ h2.1 (hw.2 hcf))).1⟩
              exact tryJnzDiamond_short_wp hc ht hb0 hD₀ h2.2 hG hw' hd
            | none => exact hfb
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : (isJumpTag0 bId t₁ && noTagJump 32 bId e₁') = true
            · simp only [h3, ↓reduceIte]
              cases hd : tryJnzDiamond true next c₁ b0₁ e₁' with
              | some res =>
                simp only [Bool.and_eq_true] at h3
                have hw' : wp Γ Q X (.jnz c₂ b0_src e₂') m :=
                  ⟨fun hct => (hJ () m (wp_of_isJumpTag0 ht hD₀ h3.1 (hw.1 hct))).1, hw.2⟩
                exact tryJnzDiamond_short_wp hc hb0 he hD₀ hnoB hG hw' hd
              | none => exact hfb
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact hfb
    | @jump _ _ _ j₁ j₂ args₁ args₂ hj hargs =>
      cases hj with
      | head =>
        dsimp only [ifOptShort, unwrapJLabel, wp] at hw ⊢
        simpa [vals] using (hJ () m hw).2
      | tail _ hj' =>
        have hd := hD₀.1 _ hj'
        cases j₁ with
        | outer l =>
          dsimp only at hd; dsimp only [ifOptShort, unwrapJLabel, wp] at hw ⊢
          rw [hd, TRel.iout_vals hG hargs]; exact hw
        | tag _ l =>
          dsimp only at hd; dsimp only [ifOptShort, unwrapJLabel, wp] at hw ⊢
          rw [hd.2, TRel.iout_vals hG hargs]; exact hw
        | loc _ => exact False.elim hd
    | ret hvs =>
      dsimp only [ifOptShort, wp] at hw ⊢
      rw [TRel.iout_vals hG hvs]; exact hw
    | exit f hargs =>
      dsimp only [ifOptShort, wp] at hw ⊢
      rw [TRel.iout_vals hG hargs]; exact hw
    | hlt => exact hw
    | group _ _ => cases hwf_d with | group _ _ => nomatch hnoG

end IfOptImpl

end LeanQbe.T
