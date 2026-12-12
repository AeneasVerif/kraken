/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.OpDet
public import LeanQbe.T.FlatInterpRo
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas

/-!
# Operational Determinism for QBE IL (`T1`, `T2`, `T3`, `Env.orRun`, `Module.det`)

Proves Theorem A (operational determinism over `Mem 64` and `interpFlat`):
- **T3 (`interpFlat_mono`, `interpFlat_det_result`):** Fuel monotonicity and uniqueness of
  non-`outOfFuel` results of `interpFlat`, `interpFunc`, `interpFn`, and `interpModule`.
- **T1 (`wp_terminates`, `interpFn_terminates_of_wp`):** Total `wp` on a closed acyclic
  `ModuleOk Γ M` (`M.externs = []`) implies `interpFlat` terminates with some fuel `k` on `Mem 64`
  in a result satisfying `InterpOk Q X`.
- **T2 (`interpFlat_complete`, `runEnv_wp_of_mem`):** Port of `NvKit.InterpPin.interp_wp_complete`
  from `SlabMem` to `Mem 64` for `M.opsDet = true` modules under `runEnv M`.
- **`Env.orRun` & `Module.det`:** `ModuleOk (Γ.orRun M) M` + strengthening of any `Γ`-valid spec
  to record `∃ fuel, interpFn M fuel f xs m = .ok r m'`, uniqueness `Module.det_unique`, and
  explicit functional packaging `detOutcome` / `Module.det_exists` (`<= std3`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open LeanQbe.T.NvKit

/-! ## T3: Fuel Monotonicity and Uniqueness of `interpFlat` -/

theorem interpCore_mono {M : Module} :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
      ∀ {sp : Nat} {doneSig? : Option (List Ty)} {rs : List Ty}
        {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
        {tf : TFlat rs} {m : Mem 64},
        interpCore M sp fuel₁ doneSig? ls vs tf m ≠ .outOfFuel →
        interpCore M sp fuel₂ doneSig? ls vs tf m = interpCore M sp fuel₁ doneSig? ls vs tf m
  | 0, _, _, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | fuel₁ + 1, fuel₂, hle, sp, doneSig?, rs, ls, vs, tf, m, hne => by
    obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
    have hf : fuel₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
    cases tf with
    | let_ op k =>
      dsimp only [interpCore] at hne ⊢
      cases hop : evalOp vs op with
      | none => rfl
      | some r => rw [hop] at hne; exact interpCore_mono hf hne
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => rfl
    | load t a k =>
      dsimp only [interpCore] at hne ⊢
      cases ha : evalArg vs a with
      | none => rfl
      | some av =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : loadVal m t av with
        | none => rfl
        | some v => rw [hl] at hne; exact interpCore_mono hf hne
    | store v a k =>
      dsimp only [interpCore] at hne ⊢
      cases hv : evalArg vs v with
      | none => rfl
      | some vv =>
        cases ha : evalArg vs a with
        | none => rfl
        | some av =>
          rw [hv, ha] at hne; dsimp only at hne ⊢
          cases hl : m.loadInt av _ with
          | none => rfl
          | some _ => rw [hl] at hne; exact interpCore_mono hf hne
    | call f bs args k =>
      dsimp only [interpCore] at hne ⊢
      cases ha : evalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : lookupFn M f _ bs with
        | none => rfl
        | some calleeBody =>
          rw [hl] at hne; dsimp only at hne ⊢
          cases hc : interpCore M sp fuel₁ none [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
          | ub | done _ _ _ | exit _ _ _ =>
            rw [interpCore_mono hf (by rw [hc]; intro x; cases x), hc]
          | ok rets m1 =>
            rw [hc] at hne
            rw [interpCore_mono hf (by rw [hc]; intro x; cases x), hc]
            exact interpCore_mono hf hne
    | callTable tbl bs idx args k =>
      dsimp only [interpCore] at hne ⊢
      cases hi : evalArg vs idx with
      | none => rfl
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rfl
        | some vargs =>
          rw [hi, ha] at hne; dsimp only at hne ⊢
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f =>
            rw [htgt] at hne; dsimp only at hne ⊢
            cases hl : lookupFn M f _ bs with
            | none => rfl
            | some calleeBody =>
              rw [hl] at hne; dsimp only at hne ⊢
              cases hc :
                  interpCore M sp fuel₁ none [] (pushTup vargs []) (reifyFunc calleeBody) m with
              | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
              | ub | done _ _ _ | exit _ _ _ =>
                rw [interpCore_mono hf (by rw [hc]; intro x; cases x), hc]
              | ok rets m1 =>
                rw [hc] at hne
                rw [interpCore_mono hf (by rw [hc]; intro x; cases x), hc]
                exact interpCore_mono hf hne
    | stackalloc size align ts body k =>
      dsimp only [interpCore] at hne ⊢
      cases hchk : checkStackAllocOk size align with
      | false => rfl
      | true =>
        simp only [hchk, ↓reduceIte] at hne ⊢
        cases hsp : nextGuestSp sp size with
        | none => exact False.elim (hne (by simp [hsp]))
        | some pair =>
          rcases pair with ⟨sp', p⟩; rw [hsp] at hne; dsimp only at hne ⊢
          cases hfr : memRangeFree m p size with
          | false =>
            rw [hfr] at hne; simp only [Bool.false_eq_true, ↓reduceIte] at hne
            exact False.elim (hne rfl)
          | true =>
            simp only [hfr, ↓reduceIte] at hne ⊢
            cases hb : interpCore M sp' fuel₁ (some ts) [] (⟨i64, p⟩ :: vs) body
                (m.union ((List.replicate size (0 : UInt8)).At p)) with
            | outOfFuel => rw [hb] at hne; exact False.elim (hne rfl)
            | ub | ok _ _ | exit _ _ _ =>
              rw [interpCore_mono hf (by rw [hb]; intro x; cases x), hb]
            | done ts' vargs m_out =>
              rw [hb] at hne
              rw [interpCore_mono hf (by rw [hb]; intro x; cases x), hb]
              dsimp only at hne ⊢
              cases hd : listTyDecEq ts' ts with
              | isFalse => rfl
              | isTrue => rw [hd] at hne; exact interpCore_mono hf hne
    | jnz c t e =>
      dsimp only [interpCore] at hne ⊢
      cases hc : evalArg vs c with
      | none => rfl
      | some b => rw [hc] at hne; cases b <;> exact interpCore_mono hf hne
    | jump j args =>
      dsimp only [interpCore] at hne ⊢
      cases ha : evalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : lookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at hne; dsimp only at hne ⊢
          cases hd : listTyDecEq ts' _ with
          | isFalse => rfl
          | isTrue => rw [hd] at hne; exact interpCore_mono hf hne
    | ret _ => rfl
    | exit _ _ => rfl
    | hlt => rfl
    | group _ _ => dsimp only [interpCore] at hne ⊢; exact interpCore_mono hf hne

theorem interpFlat_mono {M : Module} :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
      ∀ {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
        {tf : TFlat rs} {m : Mem 64},
        interpFlat M fuel₁ ls vs tf m ≠ .outOfFuel →
        interpFlat M fuel₂ ls vs tf m = interpFlat M fuel₁ ls vs tf m
  | 0, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | fuel₁ + 1, fuel₂, hle, rs, ls, vs, tf, m, hne => by
    obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 :=
      ⟨fuel₂ - 1, by omega⟩
    have hf : fuel₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
    cases tf with
    | stackalloc _ _ _ _ _ =>
      dsimp only [interpFlat] at hne; exact False.elim (hne rfl)
    | fnAddr _ _ | callInd _ _ _ _ => rfl
    | _ => flat_step_mono hne (interpFlat_mono hf)

theorem interpFunc_mono {M : Module} {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    {as rs : List Ty} {f : Func as rs} {args : Tup Val as} {m : Mem 64}
    (hne : interpFunc M fuel₁ f args m ≠ .outOfFuel) :
    interpFunc M fuel₂ f args m = interpFunc M fuel₁ f args m :=
  interpFlat_mono hle hne

theorem interpFn_mono {M : Module} {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    {fn : Fn} {args : Tup Val fn.as} {m : Mem 64}
    (hne : interpFn M fuel₁ fn args m ≠ .outOfFuel) :
    interpFn M fuel₂ fn args m = interpFn M fuel₁ fn args m :=
  interpFlat_mono hle hne

theorem interpModule_mono {M : Module} {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    {entry : Sym} {as rs : List Ty} {args : Tup Val as} {m : Mem 64}
    (hne : interpModule M fuel₁ entry as rs args m ≠ .outOfFuel) :
    interpModule M fuel₂ entry as rs args m = interpModule M fuel₁ entry as rs args m := by
  dsimp only [interpModule] at hne ⊢
  cases hl : lookupFn M entry as rs with
  | none => rfl
  | some f =>
    rw [hl] at hne
    exact interpFunc_mono hle hne

theorem interpFlat_det_result {M : Module} {fuel₁ fuel₂ : Nat}
    {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {tf : TFlat rs} {m : Mem 64} {r₁ r₂ : InterpResult rs}
    (h1 : interpFlat M fuel₁ ls vs tf m = r₁) (hne1 : r₁ ≠ .outOfFuel)
    (h2 : interpFlat M fuel₂ ls vs tf m = r₂) (hne2 : r₂ ≠ .outOfFuel) :
    r₁ = r₂ := by
  rcases Nat.le_total fuel₁ fuel₂ with hle | hle
  · rw [← h2, interpFlat_mono hle (h1 ▸ hne1), h1]
  · rw [← h1, interpFlat_mono hle (h2 ▸ hne2), h2]

theorem interpFn_det_result {M : Module} {fuel₁ fuel₂ : Nat}
    {fn : Fn} {args : Tup Val fn.as} {m : Mem 64} {r₁ r₂ : InterpResult fn.rs}
    (h1 : interpFn M fuel₁ fn args m = r₁) (hne1 : r₁ ≠ .outOfFuel)
    (h2 : interpFn M fuel₂ fn args m = r₂) (hne2 : r₂ ≠ .outOfFuel) :
    r₁ = r₂ :=
  interpFlat_det_result h1 hne1 h2 hne2

theorem interpFn_ok_eq {M : Module} {fuel₁ fuel₂ : Nat}
    {fn : Fn} {args : Tup Val fn.as} {m : Mem 64}
    {r₁ r₂ : Tup Val fn.rs} {m₁' m₂' : Mem 64}
    (h1 : interpFn M fuel₁ fn args m = .ok r₁ m₁')
    (h2 : interpFn M fuel₂ fn args m = .ok r₂ m₂') :
    r₁ = r₂ ∧ m₁' = m₂' := by
  have heq := interpFn_det_result h1 (by intro h; cases h) h2 (by intro h; cases h)
  cases heq
  exact ⟨rfl, rfl⟩

/-! ## T1: Termination (`wp` on Acyclic `ModuleOk` Implies `interpFlat` Terminates) -/

/-- Termination witness for `interpFlat`: exists fuel producing a non-`outOfFuel` result
satisfying `InterpOk Q X`. -/
def TerminatesOk (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : Prop :=
  ∃ fuel res, interpFlat M fuel ls vs tf m = res ∧ res ≠ .outOfFuel ∧ InterpOk Q X res

/-- Per-frame entry relation linking join-point continuations `J` to `TerminatesOk`. -/
inductive TermEntriesRel (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : TermEntriesRel M Q X ls_tgt vs_saved [] []
  | cons {_ts : List Ty} (b : TFlat rs) (J : Cont _ts)
      {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((_ts : List Ty) × Cont _ts)} :
      (∀ xs m', J xs m' → TerminatesOk M Q X ls_tgt (pushTup xs vs_saved) b m') →
      TermEntriesRel M Q X ls_tgt vs_saved entries seg →
      TermEntriesRel M Q X ls_tgt vs_saved (⟨_ts, b⟩ :: entries) (⟨_ts, J⟩ :: seg)

private theorem termEntriesRel_append {M : Module} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : TermEntriesRel M Q X ls_tgt vs_saved e1 s1)
    (h2 : TermEntriesRel M Q X ls_tgt vs_saved e2 s2) :
    TermEntriesRel M Q X ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih =>
    simp only [List.cons_append]
    exact .cons b J hJ (ih h2)

private theorem termEntriesRel_length {M : Module} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : TermEntriesRel M Q X ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem termEntriesRel_listGet? {M : Module} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : TermEntriesRel M Q X ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts', ∀ xs m', (h ▸ J) xs m' →
          TerminatesOk M Q X ls_tgt (pushTup xs vs_saved) b m'
      | none, none => True
      | _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact termEntriesRel_listGet? hrest idx

/-- Frame-stack relation linking `GroupFrame`s to static continuation environments for `T1`. -/
inductive TermFramesRel (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost) :
    List (GroupFrame rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : TermFramesRel M Q X [] []
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg ls_d' : List ((_ts : List Ty) × Cont _ts)) :
      TermEntriesRel M Q X (frame :: rest) frame.vs frame.entries seg →
      TermFramesRel M Q X rest ls_d' →
      TermFramesRel M Q X (frame :: rest) (seg ++ ls_d')

private theorem termFramesRel_lookup {M : Module} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : TermFramesRel M Q X ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
      lookupL ls_d ts j = some j' →
      ∃ b vs_tgt ls_tgt,
        lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
        (∀ xs m', j' xs m' → TerminatesOk M Q X ls_tgt (pushTup xs vs_tgt) b m') := by
  induction hrel with
  | nil =>
    intro ts j j' hj
    dsimp only [lookupL, listGet?] at hj
    cases hj
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j j' hj
    have hlen : frame.entries.length = seg.length := termEntriesRel_length hEntries
    dsimp only [lookupLabel]
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte]
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j (hlen ▸ hj_lt)] at hj
      have hget := termEntriesRel_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; cases hj
        | some _ => rw [hg1, hg2] at hget; exact hget.elim
      | some entry =>
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hget; exact hget.elim
        | some entry' =>
          rcases entry with ⟨ts_e, b⟩
          rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2] at hget
          rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj
          dsimp only [lookupL, castListTy] at hj
          cases hdec : listTyDecEq ts_e ts with
          | isFalse _ => rw [hdec] at hj; cases hj
          | isTrue heq =>
            rw [hdec] at hj; cases hj; cases heq
            exact ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
    · simp only [hj_lt, ↓reduceIte]
      dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j (hlen ▸ Nat.le_of_not_lt hj_lt)] at hj
      rw [hlen]
      exact ih ts (j - seg.length) j' hj

def termJs (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → TBlocks rs sig →
    List (GroupFrame rs) → List ((t : Ty) × Val t) → Tup Cont sig
  | [], .nil, _, _ => ()
  | _ :: _, .cons b bs, frame_ls, vs =>
    (fun xs m' => TerminatesOk M Q X frame_ls (pushTup xs vs) b m',
     termJs M Q X bs frame_ls vs)

private theorem termEntriesRel_ofTBlocks (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    TermEntriesRel M Q X frame_ls vs
      (pushTBlocks bodies []) (pushTup (termJs M Q X bodies frame_ls vs) [])
  | [], .nil => .nil
  | ts :: _, .cons b bs => by
    change TermEntriesRel M Q X frame_ls vs
      (pushTBlocks bs [⟨ts, b⟩]) (pushTup (termJs M Q X bs frame_ls vs) [⟨ts, _⟩])
    rw [pushTBlocks_append bs [⟨ts, b⟩],
      pushTup_append (termJs M Q X bs frame_ls vs) [⟨ts, _⟩]]
    exact termEntriesRel_append
      (termEntriesRel_ofTBlocks M Q X frame_ls vs bs)
      (.cons b _ (fun _ _ h => h) .nil)

/-- Callee termination assumption on environment `Γ` for module `M`. -/
def EnvTerminates (M : Module) (Γ : Env) : Prop :=
  ∀ f as bs xs m P E, Γ f as bs xs m P E →
    ∃ fnBody, lookupFn M f as bs = some fnBody ∧
      TerminatesOk M P E [] (pushTup xs []) (reifyFunc fnBody) m

mutual
theorem wp_terminates_flat {M : Module} {Γ : Env} (hEnv : EnvTerminates M Γ)
    {rs : List Ty} (Q : Post rs) (X : XPost) :
    (tf : TFlat rs) → tf.noStackAlloc = true →
    ∀ (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (m : Mem 64),
      TermFramesRel M Q X ls_i ls_d →
      wp Γ Q X (denote Val Cont tf vs ls_d) m →
      TerminatesOk M Q X ls_i vs tf m
  | .let_ op k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    peel1 hwp => dargs hargs
    dsimp only [wp] at hwp
    rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, heval_op, hwp_k⟩
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      wp_terminates_flat hEnv Q X k hno ls_i ls_d (pushTup r vs) m hrel hwp_k
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    simp only [interpFlat, evalOp, evalArgs_of_denoteArgs hargs,
      Option.bind_eq_bind, Option.bind_some, heval_op]
    exact hrun
  | .roAddr _ _, _, _, _, _, _, _, hwp => hwp.elim
  | .fnAddr _ _, _, _, _, _, _, _, hwp => hwp.elim
  | .load t a k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    peel1 hwp => da ha
    dsimp only [wp] at hwp
    rcases hwp with ⟨v, hload, hwp_k⟩
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      wp_terminates_flat hEnv Q X k hno ls_i ls_d (⟨t, v⟩ :: vs) m hrel hwp_k
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlat]
    rw [evalArg_of_denoteArg ha]; dsimp only
    rw [hload]; exact hrun
  | .store v a k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp
    peel1 hwp => dv hv
    peel1 hwp => da ha
    dsimp only [wp] at hwp
    rcases hwp with ⟨⟨i, hload_int⟩, hwp_k⟩
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      wp_terminates_flat hEnv Q X k hno ls_i ls_d vs (storeMem m _ da.val dv.val) hrel hwp_k
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlat]
    rw [evalArg_of_denoteArg hv, evalArg_of_denoteArg ha]; dsimp only
    rw [hload_int]; exact hrun
  | .call f bs args k _, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => dargs hargs
    dsimp only [wp] at hwp; rcases hwp with ⟨P, E, hΓ, hP, hE⟩
    obtain ⟨calleeBody, hlook, f_c, res_c, hrun_c, hne_c, hok_c⟩ :=
      hEnv f _ bs (vals dargs) m P E hΓ
    cases res_c with
    | outOfFuel => exact False.elim (hne_c rfl)
    | ub => exact False.elim hok_c
    | exit sym eargs m' =>
      refine ⟨f_c + 1, .exit sym eargs m', ?_, (fun h => by cases h), hE sym _ eargs m' hok_c⟩
      dsimp only [interpFlat]; rw [evalArgs_of_denoteArgs hargs, hlook]; dsimp only; rw [hrun_c]
    | ok rets m' =>
      obtain ⟨f_k, res_k, hrun_k, hne_k, hok_k⟩ :=
        wp_terminates_flat hEnv Q X k hno ls_i ls_d (pushTup rets vs) m' hrel (hP rets m' hok_c)
      let fuel := Nat.max f_c f_k
      have hrun_c' : interpFlat M fuel [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m =
          .ok rets m' :=
        (interpFlat_mono (Nat.le_max_left f_c f_k) (hrun_c ▸ hne_c)).trans hrun_c
      have hrun_k' : interpFlat M fuel ls_i (pushTup rets vs) k m' = res_k :=
        (interpFlat_mono (Nat.le_max_right f_c f_k) (hrun_k ▸ hne_k)).trans hrun_k
      refine ⟨fuel + 1, res_k, ?_, hne_k, hok_k⟩
      dsimp only [interpFlat]; rw [evalArgs_of_denoteArgs hargs, hlook]; dsimp only
      rw [hrun_c']; exact hrun_k'
  | .callTable tbl bs idx args k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => didx hidx; peel1 hwp => dargs hargs
    dsimp only [wp] at hwp; rcases hwp with ⟨f, hf, P, E, hΓ, hP, hE⟩
    obtain ⟨calleeBody, hlook, f_c, res_c, hrun_c, hne_c, hok_c⟩ :=
      hEnv f _ bs (vals dargs) m P E hΓ
    cases res_c with
    | outOfFuel => exact False.elim (hne_c rfl)
    | ub => exact False.elim hok_c
    | exit sym eargs m' =>
      refine ⟨f_c + 1, .exit sym eargs m', ?_, (fun h => by cases h), hE sym _ eargs m' hok_c⟩
      dsimp only [interpFlat]; rw [evalArg_of_denoteArg hidx, evalArgs_of_denoteArgs hargs]
      dsimp only; rw [hf]; dsimp only; rw [hlook]; dsimp only; rw [hrun_c]
    | ok rets m' =>
      obtain ⟨f_k, res_k, hrun_k, hne_k, hok_k⟩ :=
        wp_terminates_flat hEnv Q X k hno ls_i ls_d (pushTup rets vs) m' hrel (hP rets m' hok_c)
      let fuel := Nat.max f_c f_k
      have hrun_c' : interpFlat M fuel [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m =
          .ok rets m' :=
        (interpFlat_mono (Nat.le_max_left f_c f_k) (hrun_c ▸ hne_c)).trans hrun_c
      have hrun_k' : interpFlat M fuel ls_i (pushTup rets vs) k m' = res_k :=
        (interpFlat_mono (Nat.le_max_right f_c f_k) (hrun_k ▸ hne_k)).trans hrun_k
      refine ⟨fuel + 1, res_k, ?_, hne_k, hok_k⟩
      dsimp only [interpFlat]; rw [evalArg_of_denoteArg hidx, evalArgs_of_denoteArgs hargs]
      dsimp only; rw [hf]; dsimp only; rw [hlook]; dsimp only
      rw [hrun_c']; exact hrun_k'
  | .callInd fn _ args _, _, _, _, vs, _, _, hwp => by
    dsimp only [denote] at hwp
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at hwp <;> exact hwp.elim
  | .stackalloc _ _ _ _ _, hno, _, _, _, _, _, _ => by cases hno
  | .jnz c t e, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno
    dsimp only [denote] at hwp; peel1 hwp => dc hc; dsimp only [wp] at hwp
    cases hval : dc.val
    · obtain ⟨fuel, res, hrun, hne, hok⟩ :=
        wp_terminates_flat hEnv Q X e hno.2 ls_i ls_d vs m hrel (hwp.2 hval)
      refine ⟨fuel + 1, res, ?_, hne, hok⟩
      dsimp only [interpFlat]; rw [evalArg_of_denoteArg hc, hval]; exact hrun
    · obtain ⟨fuel, res, hrun, hne, hok⟩ :=
        wp_terminates_flat hEnv Q X t hno.1 ls_i ls_d vs m hrel (hwp.1 hval)
      refine ⟨fuel + 1, res, ?_, hne, hok⟩
      dsimp only [interpFlat]; rw [evalArg_of_denoteArg hc, hval]; exact hrun
  | .jump j args, _, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => j' hj; peel1 hwp => dargs hargs
    dsimp only [wp] at hwp
    rcases termFramesRel_lookup hrel _ j j' hj with ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩
    obtain ⟨fuel, res, hrun, hne, hok⟩ := hcont (vals dargs) m hwp
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlat]; rw [evalArgs_of_denoteArgs hargs, hlook]; dsimp only
    cases listTyDecEq _ _ with
    | isFalse hne_ty => exact absurd rfl hne_ty
    | isTrue heq => cases heq; exact hrun
  | .ret vs', _, _, _, vs, m, _, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => dargs hvs'; dsimp only [wp] at hwp
    exact ⟨1, .ok (vals dargs) m, by dsimp only [interpFlat]; rw [evalArgs_of_denoteArgs hvs'],
      (fun h => by cases h), hwp⟩
  | .exit f args, _, _, _, vs, m, _, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => dargs hargs; dsimp only [wp] at hwp
    exact ⟨1, .exit f (vals dargs) m, by dsimp only [interpFlat]; rw [evalArgs_of_denoteArgs hargs],
      (fun h => by cases h), hwp⟩
  | .hlt, _, _, _, _, _, _, hwp => False.elim hwp
  | .group bodies k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno
    dsimp only [denote, wp] at hwp
    let frame := GroupFrame.ofTBlocks bodies vs
    let Js := termJs M Q X bodies (frame :: ls_i) vs
    have hrel_frame := termEntriesRel_ofTBlocks M Q X (frame :: ls_i) vs bodies
    have hrel' : TermFramesRel M Q X (frame :: ls_i) (pushTup Js ls_d) := by
      rw [pushTup_append Js ls_d]
      exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel
    have hclosed : Closed Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js :=
      wp_terminates_closed hEnv Q X (frame :: ls_i) vs (pushTup Js ls_d) hrel' bodies hno.1
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      wp_terminates_flat hEnv Q X k hno.2 (frame :: ls_i) (pushTup Js ls_d) vs m hrel'
        (hwp Js hclosed)
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlat]; exact hrun

private theorem wp_terminates_closed {M : Module} {Γ : Env} (hEnv : EnvTerminates M Γ)
    {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (ls_d_new : List ((ts : List Ty) × Cont ts))
    (hrel : TermFramesRel M Q X frame_ls ls_d_new) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → bodies.noStackAlloc = true →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d_new) (termJs M Q X bodies frame_ls vs)
  | _, .nil, _ => trivial
  | _, .cons b bs, hno => by
    simp only [TBlocks.noStackAlloc, Bool.and_eq_true] at hno
    exact ⟨fun xs m' hwp =>
        wp_terminates_flat hEnv Q X b hno.1 frame_ls ls_d_new (pushTup xs vs) m' hrel hwp,
      wp_terminates_closed hEnv Q X frame_ls vs ls_d_new hrel bs hno.2⟩
end

private theorem envTerminates_take {Γ : Env} {M : Module} [hnoM : ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = []) :
    ∀ n : Nat, EnvTerminates M (Env.restrict (Env.ofModule M Γ) ((M.fns.take n).map Fn.sig))
  | 0 => fun _ _ _ _ _ _ _ h => by simp [Env.restrict] at h
  | n + 1 => by
    by_cases hlt : n < M.fns.length
    · have ih := envTerminates_take hM hext n
      intro f as bs xs m P E ⟨hmem, hΓ⟩
      have htake : M.fns.take (n + 1) = M.fns.take n ++ [M.fns[n]] :=
        List.take_succ_eq_append_getElem hlt
      rw [htake, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hp | hcur
      · exact ih f as bs xs m P E ⟨hp, hΓ⟩
      · let fn := M.fns[n]
        have hfn_mem : fn ∈ M.fns := List.getElem_mem hlt
        have hsplit : M.fns = M.fns.take n ++ fn :: M.fns.drop (n + 1) := by
          rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
        have hf_eq : f = fn.name := congrArg (·.1) hcur
        have ha_eq : as = fn.as := congrArg (·.2.1) hcur
        have hb_eq : bs = fn.rs := congrArg (·.2.2) hcur
        subst hf_eq ha_eq hb_eq
        have hwp_r := hM.wp_restrict hsplit hΓ.2
        rw [hext, List.map_nil, List.append_nil] at hwp_r
        have hwp_mono := Func.spec_env_mono (Γ' := Env.restrict (Env.ofModule M Γ)
          ((M.fns.take n).map Fn.sig)) (fun g cs ds ys m' Q' X' ⟨hg1, hg2⟩ => by
            obtain ⟨fn', hfn', hsig⟩ := List.mem_map.mp hg1
            refine ⟨hg1, List.mem_append_left _ (List.mem_map.mpr
              ⟨fn', List.mem_of_mem_take hfn', hsig⟩), hg2⟩) hwp_r
        have hwf := (hM.fnsOk _ fn _ hsplit).1
        have hrenorm := Func.renorm_spec hwf hwp_mono
        dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
        exact ⟨fn.body, lookupFn_of_mem hM.nodup hfn_mem,
          wp_terminates_flat ih P E (reifyFunc fn.body) (hnoM.fn_noStackAlloc hfn_mem)
            [] [] (pushTup xs []) m .nil hrenorm⟩
    · have htake : M.fns.take (n + 1) = M.fns.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [htake]
      exact envTerminates_take hM hext n

/-- Closed acyclic `ModuleOk` implies `EnvTerminates` for `Env.ofModule M Γ`. -/
theorem envTerminates_of_moduleOk {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = []) :
    EnvTerminates M (Env.ofModule M Γ) := by
  have h := envTerminates_take hM hext M.fns.length
  intro f as bs xs m P E hG
  refine h f as bs xs m P E ⟨?_, hG⟩
  rw [List.take_length]
  have hsig := hG.1
  simpa [Module.sigs, hext] using hsig

/-- **T1 (`wp_terminates`):** Any `Func.wp` under `Env.ofModule M Γ` (on a closed acyclic module)
terminates under `interpFn`. -/
theorem wp_terminates {Γ : Env} {M : Module} [hnoM : ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost}
    (hwp : Func.wp (Env.ofModule M Γ) fn.body xs m Q X) :
    TerminatesOk M Q X [] (pushTup xs []) (reifyFunc fn.body) m := by
  have hwf := hM.wf_mem hfn
  have hrenorm := Func.renorm_spec hwf hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  exact wp_terminates_flat (envTerminates_of_moduleOk hM hext) Q X
    (reifyFunc fn.body) (hnoM.fn_noStackAlloc hfn) [] [] (pushTup xs []) m .nil hrenorm

theorem interpFn_terminates_of_wp {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} (hwp : Func.wp (Env.ofModule M Γ) fn.body xs m Q (fun _ _ _ _ => False)) :
    ∃ fuel res m', interpFn M fuel fn xs m = .ok res m' ∧ Q res m' := by
  obtain ⟨fuel, res, hrun, hne, hok⟩ := wp_terminates hM hext hfn hwp
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨fuel, r, m', hrun, hok⟩

/-! ## T2: Interpreter Completeness on `Mem 64` (`interpFlat_complete`) -/

/-- Operational specification environment on `Mem 64` backed by `interpFunc`. -/
def runEnv (M : Module) : Env :=
  fun f as bs xs m Q X =>
    ∃ (fnBody : Func as bs) (fuel : Nat) (res : InterpResult bs),
      lookupFn M f as bs = some fnBody ∧
      interpFunc M fuel fnBody xs m = res ∧
      res ≠ .outOfFuel ∧
      InterpOk Q X res

private theorem denoteArg_of_evalArg {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {v : Val t} (h : evalArg vs a = some v) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' ∧ a'.val = v := by
  cases a with
  | var i =>
    dsimp only [evalArg] at h
    exact ⟨.var v, by dsimp only [denoteArg]; rw [h], rfl⟩
  | imm c =>
    cases h
    exact ⟨.imm v, rfl, rfl⟩

private theorem denoteArgs_of_evalArgs {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {vargs : Tup Val ts} →
    evalArgs vs args = some vargs →
    ∃ dargs : Tup (Arg Val) ts, denoteArgs vs args = some dargs ∧ vals dargs = vargs
  | [], (), (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), _, h => by
    dsimp only [evalArgs, Option.bind_eq_bind] at h
    cases h1 : evalArg vs a with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : evalArgs vs as with
      | none => rw [h1, h2] at h; cases h
      | some vs' =>
        rw [h1, h2] at h; cases h
        obtain ⟨da, hda, hva⟩ := denoteArg_of_evalArg h1
        obtain ⟨das, hdas, hvas⟩ := denoteArgs_of_evalArgs h2
        exact ⟨(da, das), by dsimp only [denoteArgs]; rw [hda, hdas], Prod.ext hva hvas⟩

/-- Frame-entry completeness relation for `Mem 64`. -/
inductive WpEntriesRel (M : Module) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : WpEntriesRel M fuel Q X ls_tgt vs_saved [] []
  | cons {_ts : List Ty} (b : TFlat rs) (J : Cont _ts)
      {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((_ts : List Ty) × Cont _ts)} :
      b.opsDet = true →
      (∀ f < fuel, ∀ (xs : Tup Val _ts) m' (res : InterpResult rs),
        interpFlat M f ls_tgt (pushTup xs vs_saved) b m' = res →
        res ≠ .outOfFuel → InterpOk Q X res → J xs m') →
      WpEntriesRel M fuel Q X ls_tgt vs_saved entries seg →
      WpEntriesRel M fuel Q X ls_tgt vs_saved (⟨_ts, b⟩ :: entries) (⟨_ts, J⟩ :: seg)

private theorem wpEntriesRel_mono {M : Module} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)}
    {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpEntriesRel M fuel' Q X ls_tgt vs_saved entries seg) :
    WpEntriesRel M fuel Q X ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hdet hJ _ ih =>
    exact .cons b J hdet (fun f hf => hJ f (Nat.lt_of_lt_of_le hf hle)) ih

private theorem wpEntriesRel_append {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : WpEntriesRel M fuel Q X ls_tgt vs_saved e1 s1)
    (h2 : WpEntriesRel M fuel Q X ls_tgt vs_saved e2 s2) :
    WpEntriesRel M fuel Q X ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hdet hJ _ ih =>
    simp only [List.cons_append]
    exact .cons b J hdet hJ (ih h2)

private theorem wpEntriesRel_length {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : WpEntriesRel M fuel Q X ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

private theorem wpEntriesRel_listGet? {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : WpEntriesRel M fuel Q X ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ h : ts = ts', b.opsDet = true ∧
          ∀ f < fuel, ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
            interpFlat M f ls_tgt (pushTup xs vs_saved) b m' = res →
            res ≠ .outOfFuel → InterpOk Q X res → (h ▸ J) xs m'
      | none, none => True
      | _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons _ _ hdet hJ _ => exact ⟨rfl, hdet, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ _ hrest => exact wpEntriesRel_listGet? hrest idx

private theorem wpEntriesRel_of_closed {M : Module} {fuel : Nat} {rs : List Ty}
    {Γ : Env} {Q : Post rs} {X : XPost}
    {frame_ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {ls_d' : List ((_ts : List Ty) × Cont _ts)} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (Js : Tup Cont sig) →
    bodies.opsDet = true →
    Closed Γ Q X (denoteB Val Cont bodies vs ls_d') Js →
    (∀ {ts : List Ty} (b : TFlat rs), b.opsDet = true → ∀ (f : Nat), f < fuel →
      ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
        interpFlat M f frame_ls (pushTup xs vs) b m' = res →
        res ≠ .outOfFuel → InterpOk Q X res →
        wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m') →
    WpEntriesRel M fuel Q X frame_ls vs (pushTBlocks bodies []) (pushTup Js [])
  | [], .nil, (), _, _, _ => .nil
  | ts :: _, .cons b bs, (J, Js), hdet, hcl, hIH => by
    dsimp only [TBlocks.opsDet] at hdet
    simp only [Bool.and_eq_true] at hdet
    change WpEntriesRel M fuel Q X frame_ls vs
      (pushTBlocks bs [⟨ts, b⟩]) (pushTup Js [⟨ts, J⟩])
    rw [pushTBlocks_append bs [⟨ts, b⟩], pushTup_append Js [⟨ts, J⟩]]
    exact wpEntriesRel_append
      (wpEntriesRel_of_closed bs Js hdet.2 hcl.2 hIH)
      (.cons b J hdet.1 (fun f hf xs m' res hrun hne hok =>
        hcl.1 xs m' (hIH b hdet.1 f hf xs m' res hrun hne hok)) .nil)

/-- Frame-stack completeness relation for `Mem 64`. -/
inductive WpFramesRel (M : Module) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost) :
    List (GroupFrame rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : WpFramesRel M fuel Q X [] []
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg ls_d' : List ((_ts : List Ty) × Cont _ts)) :
      WpEntriesRel M fuel Q X (frame :: rest) frame.vs frame.entries seg →
      WpFramesRel M fuel Q X rest ls_d' →
      WpFramesRel M fuel Q X (frame :: rest) (seg ++ ls_d')

private theorem wpFramesRel_mono {M : Module} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : WpFramesRel M fuel' Q X ls_i ls_d) :
    WpFramesRel M fuel Q X ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hE _ ih =>
    exact .cons frame rest seg ls_d' (wpEntriesRel_mono hle hE) ih

private theorem wpFramesRel_lookup {M : Module} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : WpFramesRel M fuel Q X ls_i ls_d) :
    ∀ {ts : List Ty} {j : Nat} {b : TFlat rs} {vs_tgt : List ((t : Ty) × Val t)}
      {ls_tgt : List (GroupFrame rs)},
      lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
      ∃ J : Cont ts,
        lookupL ls_d ts j = some J ∧
        b.opsDet = true ∧
        ∀ f < fuel, ∀ (xs : Tup Val ts) m' (res : InterpResult rs),
          interpFlat M f ls_tgt (pushTup xs vs_tgt) b m' = res →
          res ≠ .outOfFuel → InterpOk Q X res → J xs m' := by
  induction hrel with
  | nil => intro ts j b vs_tgt ls_tgt hlook; cases hlook
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j b vs_tgt ls_tgt hlook
    have hlen : frame.entries.length = seg.length := wpEntriesRel_length hEntries
    dsimp only [lookupLabel] at hlook
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte] at hlook
      have hget := wpEntriesRel_listGet? hEntries j
      peel1 hlook => entry hg1; rcases entry with ⟨ts_e, b_e⟩; cases hlook; rw [hg1] at hget
      cases hg2 : listGet? seg j with
      | none => rw [hg2] at hget; exact hget.elim
      | some entry' =>
        rcases entry' with ⟨ts_s, J⟩; rw [hg2] at hget
        rcases hget with ⟨rfl, hdet, hJ⟩
        refine ⟨J, ?_, hdet, hJ⟩
        dsimp only [lookupL]; rw [listGet?_append_left seg ls_d' j (hlen ▸ hj_lt), hg2]
        dsimp only [castListTy]
        cases listTyDecEq ts_e ts_e with
        | isFalse hne => exact absurd rfl hne
        | isTrue _ => rfl
    · simp only [hj_lt, ↓reduceIte] at hlook
      obtain ⟨J, hl, hdet, hJ⟩ := ih hlook
      refine ⟨J, ?_, hdet, hJ⟩
      dsimp only [lookupL] at hl ⊢
      rw [listGet?_append_right seg ls_d' j (hlen ▸ Nat.le_of_not_lt hj_lt), ← hlen]
      exact hl

/-- Fuel-bounded operational environment `runEnvLt M bound`. -/
def runEnvLt (M : Module) (bound : Nat) : Env :=
  fun f as bs xs m Q X =>
    ∃ (fnBody : Func as bs) (fuel : Nat) (res : InterpResult bs),
      fuel < bound ∧
      lookupFn M f as bs = some fnBody ∧
      interpFunc M fuel fnBody xs m = res ∧
      res ≠ .outOfFuel ∧
      InterpOk Q X res

/-- Fuel-bounded completeness theorem `interpFlat_complete_bound`: calls made at `fuel < bound`
only need to satisfy `Γ` via `runEnvLt M bound`. -/
theorem interpFlat_complete_bound {M : Module} {Γ : Env} :
    (fuel : Nat) →
    (∀ f as bs xs m P E, runEnvLt M fuel f as bs xs m P E → Γ f as bs xs m P E) →
    ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64) (res : InterpResult rs),
      tf.opsDet = true →
      WpFramesRel M fuel Q X ls_i ls_d →
      interpFlat M fuel ls_i vs tf m = res →
      res ≠ .outOfFuel →
      InterpOk Q X res →
      wp Γ Q X (denote Val Cont tf vs ls_d) m := by
  intro fuel
  induction fuel using nat_strong_induction with
  | h fuel ih =>
    intro hΓ rs Q X ls_i ls_d vs tf m res hdetTf hFrel hrun hne hok
    have ih' : ∀ f < fuel, ∀ {rs' : List Ty} (Q' : Post rs') (X' : XPost)
        (ls_i' : List (GroupFrame rs')) (ls_d' : List ((ts : List Ty) × Cont ts))
        (vs' : List ((t : Ty) × Val t)) (tf' : TFlat rs') (m' : Mem 64)
        (res' : InterpResult rs'),
        tf'.opsDet = true → WpFramesRel M f Q' X' ls_i' ls_d' →
        interpFlat M f ls_i' vs' tf' m' = res' → res' ≠ .outOfFuel → InterpOk Q' X' res' →
        wp Γ Q' X' (denote Val Cont tf' vs' ls_d') m' := by
      intro f hf
      refine ih f hf (fun g as bs xs m' P E hlt => hΓ g as bs xs m' P E ?_)
      rcases hlt with ⟨fnBody, f', res', hf', hlook, hrun', hne', hok'⟩
      exact ⟨fnBody, f', res', Nat.lt_trans hf' hf, hlook, hrun', hne', hok'⟩
    cases fuel with
    | zero => dsimp only [interpFlat] at hrun; subst hrun; exact False.elim (hne rfl)
    | succ fuel =>
      have hle : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hlt : fuel < fuel + 1 := Nat.lt_succ_self fuel
      have hFrel' := wpFramesRel_mono hle hFrel
      cases res with
      | outOfFuel => exact False.elim (hne rfl)
      | ub => exact False.elim hok
      | ok _ _ | exit _ _ _ =>
      cases tf with
      | let_ op k =>
        dsimp only [TFlat.opsDet] at hdetTf; simp only [Bool.and_eq_true] at hdetTf
        dsimp only [interpFlat] at hrun; peel1 hrun => r hop
        dsimp only [evalOp, Option.bind_eq_bind] at hop; peel1 hop => vargs hargs
        obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs hargs
        dsimp only [denote]; rw [hdargs]; dsimp only [wp, Op.wp]; rw [hvals]
        exact opCode_wp_of_det_eval? op.code vargs _ hdetTf.1 hop
          (ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m _ hdetTf.2 hFrel' hrun hne hok)
      | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => dsimp only [interpFlat] at hrun; cases hrun
      | load t a k =>
        dsimp only [TFlat.opsDet] at hdetTf; dsimp only [interpFlat] at hrun
        peel1 hrun => av ha; peel1 hrun => v hv
        obtain ⟨da, hda, hva⟩ := denoteArg_of_evalArg ha
        dsimp only [denote]; rw [hda]; dsimp only [wp]; rw [hva]
        exact ⟨v, hv, ih' fuel hlt Q X ls_i ls_d (⟨t, v⟩ :: vs) k m _ hdetTf hFrel'
          hrun hne hok⟩
      | store v a k =>
        dsimp only [TFlat.opsDet] at hdetTf; dsimp only [interpFlat] at hrun
        peel1 hrun => vv hv; peel1 hrun => av ha; peel1 hrun => i hst
        obtain ⟨dv, hdv, hvv⟩ := denoteArg_of_evalArg hv
        obtain ⟨da, hda, hav⟩ := denoteArg_of_evalArg ha
        dsimp only [denote]; rw [hdv, hda]; dsimp only [wp]; rw [hvv, hav]
        exact ⟨⟨i, hst⟩, ih' fuel hlt Q X ls_i ls_d vs k (storeMem m _ av vv) _
          hdetTf hFrel' hrun hne hok⟩
      | call f bs args k =>
        dsimp only [TFlat.opsDet] at hdetTf; dsimp only [interpFlat] at hrun
        peel1 hrun => vargs ha; peel1 hrun => calleeBody hl
        obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs ha
        dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]
        cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
        | outOfFuel => rw [hc] at hrun; cases hrun
        | ub => rw [hc] at hrun; cases hrun
        | exit sym eargs m' =>
          rw [hc] at hrun; cases hrun
          try exact ⟨fun _ _ => False, X, hΓ _ _ _ _ _ _ _
            ⟨calleeBody, fuel, .exit _ _ _, hlt, hl, by simpa [interpFunc, hvals] using hc,
              (fun h => by cases h), hok⟩, fun _ _ hf => False.elim hf, fun _ _ _ _ hx => hx⟩
        | ok rets m1 =>
          rw [hc] at hrun; dsimp only at hrun
          refine ⟨fun r m' => r = rets ∧ m' = m1, X, hΓ _ _ _ _ _ _ _
            ⟨calleeBody, fuel, .ok rets m1, hlt, hl, by simpa [interpFunc, hvals] using hc,
              (fun h => by cases h), ⟨rfl, rfl⟩⟩, fun r m' ⟨rfl, rfl⟩ => ?_, fun _ _ _ _ hx => hx⟩
          exact ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m' _ hdetTf hFrel' hrun hne hok
      | callTable tbl bs idx args k =>
        dsimp only [TFlat.opsDet] at hdetTf; dsimp only [interpFlat] at hrun
        peel1 hrun => vidx hidx; peel1 hrun => vargs ha
        peel1 hrun => f htgt; peel1 hrun => calleeBody hl
        obtain ⟨didx, hdidx, hvidx⟩ := denoteArg_of_evalArg hidx
        obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs ha
        dsimp only [denote]; rw [hdidx, hdargs]; dsimp only [wp]; rw [hvidx, hvals]
        cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
        | outOfFuel => rw [hc] at hrun; cases hrun
        | ub => rw [hc] at hrun; cases hrun
        | exit sym eargs m' =>
          rw [hc] at hrun; cases hrun
          try exact ⟨f, htgt, fun _ _ => False, X, hΓ _ _ _ _ _ _ _
            ⟨calleeBody, fuel, .exit _ _ _, hlt, hl, by simpa [interpFunc, hvals] using hc,
              (fun h => by cases h), hok⟩, fun _ _ hf => False.elim hf, fun _ _ _ _ hx => hx⟩
        | ok rets m1 =>
          rw [hc] at hrun; dsimp only at hrun
          refine ⟨f, htgt, fun r m' => r = rets ∧ m' = m1, X, hΓ _ _ _ _ _ _ _
            ⟨calleeBody, fuel, .ok rets m1, hlt, hl, by simpa [interpFunc, hvals] using hc,
              (fun h => by cases h), ⟨rfl, rfl⟩⟩, fun r m' ⟨rfl, rfl⟩ => ?_, fun _ _ _ _ hx => hx⟩
          exact ih' fuel hlt Q X ls_i ls_d (pushTup r vs) k m' _ hdetTf hFrel' hrun hne hok
      | stackalloc _ _ _ _ _ => cases hdetTf
      | jnz c t e =>
        dsimp only [TFlat.opsDet] at hdetTf; simp only [Bool.and_eq_true] at hdetTf
        dsimp only [interpFlat] at hrun; peel1 hrun => b hc
        obtain ⟨dc, hdc, hvc⟩ := denoteArg_of_evalArg hc
        dsimp only [denote]; rw [hdc]; dsimp only [wp]; rw [hvc]
        cases b
        · exact ⟨(fun h => by cases h),
            fun _ => ih' fuel hlt Q X ls_i ls_d vs e m _ hdetTf.2 hFrel' hrun hne hok⟩
        · exact ⟨fun _ => ih' fuel hlt Q X ls_i ls_d vs t m _ hdetTf.1 hFrel' hrun hne hok,
            (fun h => by cases h)⟩
      | jump j args =>
        dsimp only [interpFlat] at hrun; peel1 hrun => vargs ha; peel1 hrun => entry hl
        rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
        cases hdec : listTyDecEq ts' _ with
        | isFalse _ => rw [hdec] at hrun; cases hrun
        | isTrue heq =>
          cases heq; rw [hdec] at hrun; dsimp only at hrun
          obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs ha
          obtain ⟨J, hJlook, _, hJ⟩ := wpFramesRel_lookup hFrel hl
          dsimp only [denote]; rw [hJlook, hdargs]; dsimp only [wp]; rw [hvals]
          exact hJ fuel hlt vargs m _ hrun hne hok
      | ret vs' =>
        dsimp only [interpFlat] at hrun; peel1 hrun => rets ha
        try (cases hrun; obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs ha
             dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]; exact hok)
      | exit f args =>
        dsimp only [interpFlat] at hrun; peel1 hrun => eargs ha
        try (cases hrun; obtain ⟨dargs, hdargs, hvals⟩ := denoteArgs_of_evalArgs ha
             dsimp only [denote]; rw [hdargs]; dsimp only [wp]; rw [hvals]; exact hok)
      | hlt => dsimp only [interpFlat] at hrun; cases hrun
      | group bodies k =>
        dsimp only [TFlat.opsDet] at hdetTf; simp only [Bool.and_eq_true] at hdetTf
        dsimp only [interpFlat] at hrun; dsimp only [denote, wp]
        intro Js hclosed
        let frame := GroupFrame.ofTBlocks bodies vs
        have hrel_frame : ∀ f ≤ fuel,
            WpFramesRel M f Q X (frame :: ls_i) (pushTup Js ls_d) := by
          intro f hf
          induction f using nat_strong_induction with
          | h f ihf =>
            have hE : WpEntriesRel M f Q X (frame :: ls_i) vs frame.entries (pushTup Js []) := by
              refine wpEntriesRel_of_closed bodies Js hdetTf.1 hclosed ?_
              intro _ b' hdetB f' hf' xs' m' res0 hrun0 hne0 hok0
              exact ih' f' (by omega) Q X (frame :: ls_i) (pushTup Js ls_d)
                (pushTup xs' vs) b' m' res0 hdetB (ihf f' hf' (by omega)) hrun0 hne0 hok0
            rw [pushTup_append Js ls_d]
            exact .cons frame ls_i (pushTup Js []) ls_d hE (wpFramesRel_mono (by omega) hFrel')
        exact ih' fuel hlt Q X (frame :: ls_i) (pushTup Js ls_d) vs k m _ hdetTf.2
          (hrel_frame fuel (Nat.le_refl _)) hrun hne hok

/-- **T2 (`interpFlat_complete`):** Any terminating non-`outOfFuel` `interpFlat` execution of a
`det`-checked module satisfies `wp Γ Q X` for any `Γ` containing `runEnv M`. -/
theorem interpFlat_complete {M : Module} {Γ : Env}
    (hΓ : ∀ f as bs xs m P E, runEnv M f as bs xs m P E → Γ f as bs xs m P E) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64) (res : InterpResult rs),
      tf.opsDet = true →
      WpFramesRel M fuel Q X ls_i ls_d →
      interpFlat M fuel ls_i vs tf m = res →
      res ≠ .outOfFuel →
      InterpOk Q X res →
      wp Γ Q X (denote Val Cont tf vs ls_d) m :=
  fun fuel => interpFlat_complete_bound fuel
    (fun f as bs xs m P E ⟨fnBody, fuel', res', _, hl, hr, hn, ho⟩ =>
      hΓ f as bs xs m P E ⟨fnBody, fuel', res', hl, hr, hn, ho⟩)

/-- Every function of a `det`-checked module implements any environment containing `runEnv M`. -/
theorem runEnv_wp_of_mem {M : Module} (hnd : M.namesNodup) (hdet : M.opsDet = true)
    {Γ : Env} (hΓ : ∀ f as bs xs m P E, runEnv M f as bs xs m P E → Γ f as bs xs m P E)
    {fn : Fn} (hfn : fn ∈ M.fns) (hwf : fn.Wf) :
    ∀ xs m Q X, runEnv M fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  intro xs m Q X ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
  have hlook_fn : lookupFn M fn.name fn.as fn.rs = some fn.body := lookupFn_of_mem hnd hfn
  rw [hlook_fn] at hlook
  cases hlook
  have hdetFn : (reifyFunc fn.body).opsDet = true := Module.opsDet_mem hdet hfn
  rw [← Func.renorm_eq_self hwf]
  exact interpFlat_complete hΓ fuel Q X [] [] (pushTup xs []) (reifyFunc fn.body) m res
    hdetFn .nil hrun hne hok

/-! ## `Env.orRun`, `noExit` Preservation, `Module.det`, and Functional Packaging -/

/-- Disjunction of a verified environment `Γ` with the operational `runEnv M` environment. -/
def Env.orRun (Γ : Env) (M : Module) : Env :=
  fun f as bs xs m Q X => Γ f as bs xs m Q X ∨ runEnv M f as bs xs m Q X

/-- Extending a closed deterministic `ModuleOk Γ M` with `runEnv M` preserves `ModuleOk`. -/
theorem ModuleOk.orRun {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hdet : M.opsDet = true) :
    ModuleOk (Γ.orRun M) M := by
  refine ⟨hM.nodup, fun pre fn post hsplit => ?_⟩
  have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, fun xs m Q X h => ?_⟩
  rcases h with hΓ | hRun
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hwp xs m Q X hΓ)
  · have hmem : fn ∈ M.fns := hsplit ▸ List.mem_append_right _ List.mem_cons_self
    exact runEnv_wp_of_mem hM.nodup hdet (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf
      xs m Q X hRun

mutual
theorem TFlat.noStackAlloc_of_opsDet {rs : List Ty} :
    (tf : TFlat rs) → tf.opsDet = true → tf.noStackAlloc = true
  | .let_ op k, h => by
    simp only [TFlat.opsDet, Bool.and_eq_true] at h
    exact TFlat.noStackAlloc_of_opsDet k h.2
  | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k _, h
  | .callTable _ _ _ _ k, h | .callInd _ _ _ k, h =>
    TFlat.noStackAlloc_of_opsDet k h
  | .stackalloc _ _ _ _ _, h => by cases h
  | .jnz _ t e, h => by
    simp only [TFlat.opsDet, TFlat.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨TFlat.noStackAlloc_of_opsDet t h.1, TFlat.noStackAlloc_of_opsDet e h.2⟩
  | .jump _ _, _ | .ret _, _ | .exit _ _, _ | .hlt, _ => rfl
  | .group bodies k, h => by
    simp only [TFlat.opsDet, TFlat.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨TBlocks.noStackAlloc_of_opsDet bodies h.1, TFlat.noStackAlloc_of_opsDet k h.2⟩

theorem TBlocks.noStackAlloc_of_opsDet {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → bs.opsDet = true → bs.noStackAlloc = true
  | _, .nil, _ => rfl
  | _, .cons b bs, h => by
    simp only [TBlocks.opsDet, TBlocks.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨TFlat.noStackAlloc_of_opsDet b h.1, TBlocks.noStackAlloc_of_opsDet bs h.2⟩
end

theorem ModuleNoStackAlloc.of_opsDet {M : Module} (hdet : M.opsDet = true) :
    ModuleNoStackAlloc M :=
  ⟨List.all_eq_true.mpr fun fn hfn =>
    TFlat.noStackAlloc_of_opsDet (reifyFunc fn.body) (List.all_eq_true.mp hdet fn hfn)⟩

/-- **Theorem A (`Module.det`, IR level):** For any closed acyclic `opsDet` module `M` satisfying
`ModuleOk Γ M`, `Γ.orRun M` is still `ModuleOk` and refines every `Γ`-valid contract with the
exact terminating interpreter witness `∃ fuel, interpFn M fuel f xs m = .ok r m'`. -/
theorem Module.det {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hdet : M.opsDet = true) :
    ModuleOk (Γ.orRun M) M ∧
    ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X →
      (Γ.orRun M) f.name f.as f.rs xs m
        (fun r m' => Q r m' ∧ ∃ fuel, interpFn M fuel f xs m = .ok r m') X := by
  haveI : ModuleNoStackAlloc M := ModuleNoStackAlloc.of_opsDet hdet
  refine ⟨hM.orRun hdet, fun f hf xs m Q X hspec => Or.inr ?_⟩
  have hspec_mod : Env.ofModule M Γ f.name f.as f.rs xs m Q X :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem hf), hspec⟩
  have hwp : Func.wp (Env.ofModule M Γ) f.body xs m Q X :=
    hM.ofModule.wp_mem hf hspec_mod
  obtain ⟨fuel, res, hrun, hne, hok⟩ := wp_terminates hM hext hf hwp
  refine ⟨f.body, fuel, res, lookupFn_of_mem hM.nodup hf, hrun, hne, ?_⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit g eargs m' => exact hok
  | ok r m' => exact ⟨hok, fuel, hrun⟩

/-! ### `noExit` Preservation for Modules with `M.exits = []` -/

mutual
/-- True iff `tf : TFlat rs` contains no `.exit` node. -/
def TFlat.noExit {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .call _ _ _ k _ | .callTable _ _ _ _ k | .callInd _ _ _ k => k.noExit
  | .stackalloc _ _ _ body k => body.noExit && k.noExit
  | .jnz _ t e => t.noExit && e.noExit
  | .jump _ _ | .ret _ | .hlt => true
  | .exit _ _ => false
  | .group bodies k => bodies.noExit && k.noExit

/-- True iff `bs : TBlocks rs sig` contains no `.exit` node. -/
def TBlocks.noExit {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => b.noExit && bs.noExit
end

mutual
private theorem toTFlat_noExit_of_callsOk {allowed : List SigEntry} {rs : List Ty}
    {G : Ctx K (fun _ => Unit)} {D : Ctx KL (fun _ => Unit)}
    {e₁ : Expr K KL rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) (hcalls : e₂.callsOk allowed []) :
    ∀ nv nl, (toTFlat e₁ nv nl).noExit = true := by
  cases hwf with
  | let_ _ hk =>
    intro nv nl
    exact toTFlat_noExit_of_callsOk (hk (Tup.levels _ nv) (Tup.units _)) hcalls (nv + _) nl
  | roAddr _ hk =>
    intro nv nl
    exact toTFlat_noExit_of_callsOk (hk nv ()) hcalls (nv + 1) nl
  | fnAddr _ hk =>
    intro nv nl
    exact toTFlat_noExit_of_callsOk (hk nv ()) hcalls (nv + 1) nl
  | load _ _ hk =>
    intro nv nl
    exact toTFlat_noExit_of_callsOk (hk nv ()) hcalls (nv + 1) nl
  | store _ _ hk =>
    intro nv nl
    exact toTFlat_noExit_of_callsOk hk hcalls nv nl
  | call _ _ hk =>
    intro nv nl
    exact toTFlat_noExit_of_callsOk (hk (Tup.levels _ nv) (Tup.units _)) hcalls.2 (nv + _) nl
  | callTable _ _ _ hk =>
    intro nv nl
    exact toTFlat_noExit_of_callsOk (hk (Tup.levels _ nv) (Tup.units _)) hcalls.2 (nv + _) nl
  | callInd _ _ hk =>
    intro nv nl
    exact toTFlat_noExit_of_callsOk (hk (Tup.levels _ nv) (Tup.units _)) hcalls (nv + _) nl
  | stackalloc _ _ hbody hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.noExit]
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_noExit_of_callsOk (hbody nv () 0 ()) hcalls.1 (nv + 1) 1,
      toTFlat_noExit_of_callsOk (hk (Tup.levels _ nv) (Tup.units _)) hcalls.2 (nv + _) nl⟩
  | jnz _ ht he =>
    intro nv nl
    dsimp only [toTFlat, TFlat.noExit]
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_noExit_of_callsOk ht hcalls.1 nv nl,
      toTFlat_noExit_of_callsOk he hcalls.2 nv nl⟩
  | jump _ _ | ret _ | hlt => intro _ _; rfl
  | exit _ _ => exact False.elim (nomatch hcalls)
  | @group _ _ sig b₁ b₂ k₁ k₂ hb hk =>
    intro nv nl
    dsimp only [toTFlat, TFlat.noExit]
    simp only [Bool.and_eq_true]
    exact ⟨toTBlocks_noExit_of_callsOk (hb (Tup.levels sig nl) (Tup.units sig))
        hcalls.1 nv (nl + sig.length),
      toTFlat_noExit_of_callsOk (hk (Tup.levels sig nl) (Tup.units sig))
        hcalls.2 nv (nl + sig.length)⟩

private theorem toTBlocks_noExit_of_callsOk {allowed : List SigEntry} {rs : List Ty}
    {G : Ctx K (fun _ => Unit)} {D : Ctx KL (fun _ => Unit)} {sig : List (List Ty)}
    {bs₁ : Blocks K KL rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
    (hwfb : WfB G D bs₁ bs₂) (hcalls : bs₂.callsOk allowed []) :
    ∀ nv nl, (toTBlocks bs₁ nv nl).noExit = true := by
  cases hwfb with
  | nil => intro _ _; rfl
  | cons hb hbs =>
    intro nv nl
    dsimp only [toTBlocks, TBlocks.noExit]
    simp only [Bool.and_eq_true]
    exact ⟨toTFlat_noExit_of_callsOk (hb (Tup.levels _ nv) (Tup.units _)) hcalls.1 (nv + _) nl,
      toTBlocks_noExit_of_callsOk hbs hcalls.2 nv nl⟩
end

theorem ModuleOk.fns_noExit {Γ : Env} {M : Module} (hM : ModuleOk Γ M) (hex : M.exits = []) :
    ∀ fn ∈ M.fns, (reifyFunc fn.body).noExit = true := by
  intro fn hfn
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  have ⟨hwf, hcalls, _⟩ := hM.fnsOk pre fn post hsplit
  rw [hex] at hcalls
  exact toTFlat_noExit_of_callsOk
    (hwf K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels fn.as 0) (Tup.units fn.as))
    hcalls fn.as.length 0

private theorem noExit_pushTBlocks {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    bodies.noExit = true → ∀ acc, (∀ p ∈ acc, p.2.noExit = true) →
    ∀ p ∈ pushTBlocks bodies acc, p.2.noExit = true
  | [], .nil, _, acc, hacc, p, hp => hacc p hp
  | _ :: _, .cons b bs, h, acc, hacc, p, hp => by
    dsimp only [TBlocks.noExit] at h
    simp only [Bool.and_eq_true] at h
    refine noExit_pushTBlocks bs h.2 _ (fun q hq => ?_) p hp
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact h.1
    · exact hacc q hq'

private theorem listGet?_mem {α : Type} : ∀ {xs : List α} {idx : Nat} {x : α},
    listGet? xs idx = some x → x ∈ xs
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: xs, idx + 1, _, h => List.mem_cons_of_mem _ (listGet?_mem (xs := xs) h)

private theorem noExit_lookupLabel {rs : List Ty} :
    {ls : List (GroupFrame rs)} →
    (∀ fr ∈ ls, ∀ p ∈ fr.entries, p.2.noExit = true) →
    ∀ {j ts b vs_tgt ls_tgt},
    lookupLabel ls j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
    b.noExit = true ∧ ∀ fr ∈ ls_tgt, ∀ p ∈ fr.entries, p.2.noExit = true
  | [], _, j, _, _, _, _, hl => by cases hl
  | fr :: rest, hls, j, ts, b, vs_tgt, ls_tgt, hl => by
    dsimp only [lookupLabel] at hl
    split at hl
    · cases hget : listGet? fr.entries j with
      | none => rw [hget] at hl; cases hl
      | some entry =>
        rw [hget] at hl; cases hl
        have hmem := listGet?_mem hget
        exact ⟨hls fr List.mem_cons_self _ hmem, hls⟩
    · exact noExit_lookupLabel (fun f hf => hls f (List.mem_cons_of_mem _ hf)) hl

theorem interpCore_ne_exit {M : Module}
    (hno : ∀ fn ∈ M.fns, (reifyFunc fn.body).noExit = true) :
    ∀ (fuel sp : Nat) (doneSig? : Option (List Ty)) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      tf.noExit = true → (∀ fr ∈ ls, ∀ p ∈ fr.entries, p.2.noExit = true) →
      ∀ sym {cs : List Ty} (eargs : Tup Val cs) (m' : Mem 64),
        interpCore M sp fuel doneSig? ls vs tf m ≠ .exit sym eargs m'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, sp, doneSig?, rs, ls, vs, tf, m, htf, hls, sym, cs, eargs, m', h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpCore] at h
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some r =>
        rw [hop] at h
        exact interpCore_ne_exit hno fuel sp doneSig? ls (pushTup r vs) k m htf hls sym eargs m' h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => cases h
    | load t a k =>
      dsimp only [interpCore] at h
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h
        cases hl : loadVal m t av with
        | none => rw [hl] at h; cases h
        | some v =>
          rw [hl] at h
          exact interpCore_ne_exit hno fuel sp doneSig? ls (⟨t, v⟩ :: vs) k m htf hls sym eargs m' h
    | store v a k =>
      dsimp only [interpCore] at h
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h
          cases hl : m.loadInt av _ with
          | none => rw [hl] at h; cases h
          | some _ =>
            rw [hl] at h
            exact interpCore_ne_exit hno fuel sp doneSig? ls vs k _ htf hls sym eargs m' h
    | call f bs args k =>
      dsimp only [interpCore] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hlk : lookupFn M f _ bs with
        | none => rw [hlk] at h; cases h
        | some calleeBody =>
          rw [hlk] at h; dsimp only at h
          obtain ⟨fn, hfn_mem, _, rfl, rfl, rfl⟩ := lookupFn_some hlk
          have hcallee_no : (reifyFunc fn.body).noExit = true := hno fn hfn_mem
          cases hc : interpCore M sp fuel none [] (pushTup vargs []) (reifyFunc fn.body) m with
          | outOfFuel | ub | done _ _ _ => rw [hc] at h; cases h
          | exit sym' eargs' m'' =>
            exact interpCore_ne_exit hno fuel sp none [] (pushTup vargs []) (reifyFunc fn.body) m
              hcallee_no (fun _ hp => nomatch hp) sym' eargs' m'' hc
          | ok rets m1 =>
            rw [hc] at h
            exact interpCore_ne_exit hno fuel sp doneSig? ls (pushTup rets vs) k m1 htf hls
              sym eargs m' h
    | callTable tbl bs idx args k =>
      dsimp only [interpCore] at h
      cases hi : evalArg vs idx with
      | none => rw [hi] at h; cases h
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rw [hi, ha] at h; cases h
        | some vargs =>
          rw [hi, ha] at h; dsimp only at h
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => rw [htgt] at h; cases h
          | some f =>
            rw [htgt] at h; dsimp only at h
            cases hlk : lookupFn M f _ bs with
            | none => rw [hlk] at h; cases h
            | some calleeBody =>
              rw [hlk] at h; dsimp only at h
              obtain ⟨fn, hfn_mem, _, rfl, rfl, rfl⟩ := lookupFn_some hlk
              have hcallee_no : (reifyFunc fn.body).noExit = true := hno fn hfn_mem
              cases hc : interpCore M sp fuel none [] (pushTup vargs []) (reifyFunc fn.body) m with
              | outOfFuel | ub | done _ _ _ => rw [hc] at h; cases h
              | exit sym' eargs' m'' =>
                exact interpCore_ne_exit hno fuel sp none [] (pushTup vargs []) (reifyFunc fn.body)
                  m hcallee_no (fun _ hp => nomatch hp) sym' eargs' m'' hc
              | ok rets m1 =>
                rw [hc] at h
                exact interpCore_ne_exit hno fuel sp doneSig? ls (pushTup rets vs) k m1 htf hls
                  sym eargs m' h
    | stackalloc size align ts body k =>
      dsimp only [TFlat.noExit] at htf; simp only [Bool.and_eq_true] at htf
      dsimp only [interpCore] at h
      cases hchk : checkStackAllocOk size align with
      | false => rw [hchk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hchk, ↓reduceIte] at h
        cases hsp : nextGuestSp sp size with
        | none => rw [hsp] at h; cases h
        | some pair =>
          rcases pair with ⟨sp', p⟩; rw [hsp] at h; dsimp only at h
          cases hfr : memRangeFree m p size with
          | false => rw [hfr] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hfr, ↓reduceIte] at h
            cases hb : interpCore M sp' fuel (some ts) [] (⟨i64, p⟩ :: vs) body
                (m.union ((List.replicate size (0 : UInt8)).At p)) with
            | outOfFuel | ub | ok _ _ => rw [hb] at h; cases h
            | exit sym' eargs' m_out =>
              exact interpCore_ne_exit hno fuel sp' (some ts) [] (⟨i64, p⟩ :: vs) body _ htf.1
                (fun _ hp => nomatch hp) sym' eargs' m_out hb
            | done ts' vargs m_out =>
              rw [hb] at h; dsimp only at h
              cases hd : listTyDecEq ts' ts with
              | isFalse => rw [hd] at h; cases h
              | isTrue heq =>
                rw [hd] at h
                exact interpCore_ne_exit hno fuel sp doneSig? ls (pushTup (heq ▸ vargs) vs) k _
                  htf.2 hls sym eargs m' h
    | jnz c t e =>
      dsimp only [TFlat.noExit] at htf; simp only [Bool.and_eq_true] at htf
      dsimp only [interpCore] at h
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b with
        | true => exact interpCore_ne_exit hno fuel sp doneSig? ls vs t m htf.1 hls sym eargs m' h
        | false => exact interpCore_ne_exit hno fuel sp doneSig? ls vs e m htf.2 hls sym eargs m' h
    | jump j args =>
      dsimp only [interpCore] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hlk : lookupLabel ls j with
        | none =>
          rw [hlk] at h; dsimp only at h
          cases doneSig? with
          | none => cases h
          | some ts_done =>
            dsimp only at h
            split at h
            · cases hdec : listTyDecEq ts_done _ <;> rw [hdec] at h <;> cases h
            · cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hlk] at h; dsimp only at h
          cases hdec : listTyDecEq ts' _ with
          | isFalse => rw [hdec] at h; cases h
          | isTrue heq =>
            cases heq; rw [hdec] at h; dsimp only at h
            obtain ⟨hb_no, hls_tgt⟩ := noExit_lookupLabel hls hlk
            exact interpCore_ne_exit hno fuel sp doneSig? ls_tgt (pushTup vargs vs_tgt) b m
              hb_no hls_tgt sym eargs m' h
    | ret vs' =>
      dsimp only [interpCore] at h; cases ha : evalArgs vs vs' <;> rw [ha] at h <;> cases h
    | exit _ _ => cases htf
    | hlt => dsimp only [interpCore] at h; cases h
    | group bodies k =>
      dsimp only [TFlat.noExit] at htf; simp only [Bool.and_eq_true] at htf
      dsimp only [interpCore] at h
      refine interpCore_ne_exit hno fuel sp doneSig? (GroupFrame.ofTBlocks bodies vs :: ls) vs k m
        htf.2 (fun fr hfr p hp => ?_) sym eargs m' h
      rcases List.mem_cons.mp hfr with rfl | hrest
      · exact noExit_pushTBlocks bodies htf.1 [] (fun _ hq => nomatch hq) p hp
      · exact hls fr hrest p hp

theorem interpFlat_ne_exit {M : Module}
    (hno : ∀ fn ∈ M.fns, (reifyFunc fn.body).noExit = true) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      tf.noExit = true → (∀ fr ∈ ls, ∀ p ∈ fr.entries, p.2.noExit = true) →
      ∀ sym {cs : List Ty} (eargs : Tup Val cs) (m' : Mem 64),
        interpFlat M fuel ls vs tf m ≠ .exit sym eargs m'
  | 0, _, _, _, _, _, _, _, sym, _, _, _, h => by cases h
  | fuel + 1, rs, ls, vs, tf, m, htf, hls, sym, cs, eargs, m', h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlat] at h
      peel_det h
      exact interpFlat_ne_exit hno fuel ls (pushTup _ vs) k m htf hls sym eargs m' h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ => dsimp only [interpFlat] at h; cases h
    | load t a k =>
      dsimp only [interpFlat] at h
      peel_det h
      exact interpFlat_ne_exit hno fuel ls (⟨t, _⟩ :: vs) k m htf hls sym eargs m' h
    | store v a k =>
      dsimp only [interpFlat] at h
      peel_det h
      exact interpFlat_ne_exit hno fuel ls vs k (storeMem m _ _ _) htf hls sym eargs m' h
    | call f bs args k =>
      dsimp only [interpFlat] at h
      peel1 h => vargs ha
      peel1 h => calleeBody hlk
      cases hfind : M.fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as _ &&
          Ty.listBeq fn.rs bs) with
      | none =>
        dsimp only [lookupFn] at hlk
        rw [hfind] at hlk; cases hlk
      | some fn =>
        have hfn_mem : fn ∈ M.fns := List.mem_of_find?_eq_some hfind
        have hcallee_no : (reifyFunc calleeBody).noExit = true := by
          dsimp only [lookupFn] at hlk
          rw [hfind] at hlk; dsimp only at hlk
          peel1 hlk => heq1 _h1
          peel1 hlk => heq2 _h2
          cases hlk; subst heq1; subst heq2
          exact hno fn hfn_mem
        cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
        | outOfFuel => rw [hc] at h; cases h
        | ub => rw [hc] at h; cases h
        | exit sym' eargs' m'' =>
          exact interpFlat_ne_exit hno fuel [] (pushTup vargs [])
            (reifyFunc calleeBody) m hcallee_no (fun _ hp => nomatch hp) sym' eargs' m'' hc
        | ok rets m1 =>
          rw [hc] at h
          exact interpFlat_ne_exit hno fuel ls (pushTup rets vs) k m1 htf hls sym eargs m' h
    | callTable tbl bs idx args k =>
      dsimp only [interpFlat] at h
      peel1 h => vidx hidx
      peel1 h => vargs ha
      peel1 h => f htgt
      peel1 h => calleeBody hlk
      cases hfind : M.fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as _ &&
          Ty.listBeq fn.rs bs) with
      | none =>
        dsimp only [lookupFn] at hlk
        rw [hfind] at hlk; cases hlk
      | some fn =>
        have hfn_mem : fn ∈ M.fns := List.mem_of_find?_eq_some hfind
        have hcallee_no : (reifyFunc calleeBody).noExit = true := by
          dsimp only [lookupFn] at hlk
          rw [hfind] at hlk; dsimp only at hlk
          peel1 hlk => heq1 _h1
          peel1 hlk => heq2 _h2
          cases hlk; subst heq1; subst heq2
          exact hno fn hfn_mem
        cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
        | outOfFuel => rw [hc] at h; cases h
        | ub => rw [hc] at h; cases h
        | exit sym' eargs' m'' =>
          exact interpFlat_ne_exit hno fuel [] (pushTup vargs [])
            (reifyFunc calleeBody) m hcallee_no (fun _ hp => nomatch hp) sym' eargs' m'' hc
        | ok rets m1 =>
          rw [hc] at h
          exact interpFlat_ne_exit hno fuel ls (pushTup rets vs) k m1 htf hls sym eargs m' h
    | stackalloc _ _ _ _ _ => dsimp only [interpFlat] at h; cases h
    | jnz c t e =>
      dsimp only [TFlat.noExit] at htf
      simp only [Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h
      peel_det h
      · exact interpFlat_ne_exit hno fuel ls vs e m htf.2 hls sym eargs m' h
      · exact interpFlat_ne_exit hno fuel ls vs t m htf.1 hls sym eargs m' h
    | jump j args =>
      dsimp only [interpFlat] at h
      peel1 h => vargs ha
      peel1 h => entry hlk
      rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
      cases hdec : listTyDecEq ts' _ with
      | isFalse _ => rw [hdec] at h; cases h
      | isTrue heq =>
        cases heq
        rw [hdec] at h; dsimp only at h
        obtain ⟨hb_no, hls_tgt⟩ := noExit_lookupLabel hls hlk
        exact interpFlat_ne_exit hno fuel ls_tgt (pushTup vargs vs_tgt) b m hb_no hls_tgt
          sym eargs m' h
    | ret vs' =>
      dsimp only [interpFlat] at h
      peel_det h
    | exit _ _ => cases htf
    | hlt => dsimp only [interpFlat] at h; cases h
    | group bodies k =>
      dsimp only [TFlat.noExit] at htf
      simp only [Bool.and_eq_true] at htf
      dsimp only [interpFlat] at h
      refine interpFlat_ne_exit hno fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k m
        htf.2 (fun fr hfr p hp => ?_) sym eargs m' h
      rcases List.mem_cons.mp hfr with rfl | hrest
      · exact noExit_pushTBlocks bodies htf.1 [] (fun _ hq => nomatch hq) p hp
      · exact hls fr hrest p hp

theorem runEnv_noExit {M : Module}
    (hno : ∀ fn ∈ M.fns, (reifyFunc fn.body).noExit = true)
    {fn : Fn} (hfn : fn ∈ M.fns) (hnd : M.namesNodup) :
    ∀ args m Q X X',
      runEnv M fn.name fn.as fn.rs args m Q X →
      runEnv M fn.name fn.as fn.rs args m Q X' := by
  intro args m Q X X' ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
  have hlook' : lookupFn M fn.name fn.as fn.rs = some fn.body := lookupFn_of_mem hnd hfn
  rw [hlook'] at hlook; cases hlook
  refine ⟨fn.body, fuel, res, hlook', hrun, hne, ?_⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | ok r m' => exact hok
  | exit sym eargs m' =>
    exact False.elim (interpFlat_ne_exit hno fuel [] (pushTup args []) (reifyFunc fn.body) m
      (hno fn hfn) (fun _ hp => nomatch hp) sym eargs m' hrun)

theorem orRun_noExit {Γ : Env} {M : Module} (hM : ModuleOk Γ M) (hex : M.exits = [])
    {fn : Fn} (hfn : fn ∈ M.fns)
    (hnoex : ∀ args m Q X X',
      Γ fn.name fn.as fn.rs args m Q X → Γ fn.name fn.as fn.rs args m Q X') :
    ∀ args m Q X X',
      (Γ.orRun M) fn.name fn.as fn.rs args m Q X →
      (Γ.orRun M) fn.name fn.as fn.rs args m Q X' := by
  intro args m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (hnoex args m Q X X' h1)
  · exact Or.inr (runEnv_noExit (hM.fns_noExit hex) hfn hM.nodup args m Q X X' h2)

/-! ### Uniqueness and Explicit Functional Packaging (`detOutcome`, `Module.det_exists`) -/

def defaultVal : (t : Ty) → Val t
  | .bool => false
  | .bits n => 0#n
  | .float f => 0#f.width
  | .pair a b => (defaultVal a, defaultVal b)

def defaultTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | t :: ts => (defaultVal t, defaultTup ts)

/-- Deterministic canonical `(result, postMemory)` function `F(args, m)` of function `fn` in `M`,
defined as the unique `.ok` outcome of `interpFn M fuel fn args m` when one exists. -/
noncomputable def detOutcome (M : Module) (fn : Fn) (args : Tup Val fn.as) (m : Mem 64) :
    Tup Val fn.rs × Mem 64 :=
  @dite _ (∃ fuel res m', interpFn M fuel fn args m = .ok res m') (Classical.propDecidable _)
    (fun h =>
      let h1 := Classical.choose_spec h
      let res := Classical.choose h1
      let m' := Classical.choose (Classical.choose_spec h1)
      (res, m'))
    (fun _ => (defaultTup fn.rs, m))

theorem detOutcome_eq_of_interpFn {M : Module} {fn : Fn} {args : Tup Val fn.as} {m : Mem 64}
    {fuel : Nat} {res : Tup Val fn.rs} {m' : Mem 64}
    (hrun : interpFn M fuel fn args m = .ok res m') :
    detOutcome M fn args m = (res, m') := by
  have hex : ∃ fuel res m', interpFn M fuel fn args m = .ok res m' := ⟨fuel, res, m', hrun⟩
  dsimp only [detOutcome]
  split
  · next h' =>
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h'))
    obtain ⟨rfl, rfl⟩ := interpFn_ok_eq hspec hrun
    rfl
  · next h' => exact absurd hex h'

/-- Any two `Func.wp` specs on the same closed acyclic module agree on the unique outcome. -/
theorem Func.wp_det_unique {Γ₁ Γ₂ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM₁ : ModuleOk Γ₁ M) (hext₁ : M.externs = [])
    (hM₂ : ModuleOk Γ₂ M) (hext₂ : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) (args : Tup Val fn.as) (m : Mem 64)
    {Q₁ Q₂ : Post fn.rs}
    (h1 : Func.wp (Env.ofModule M Γ₁) fn.body args m Q₁ (fun _ _ _ _ => False))
    (h2 : Func.wp (Env.ofModule M Γ₂) fn.body args m Q₂ (fun _ _ _ _ => False)) :
    ∃ res m', Q₁ res m' ∧ Q₂ res m' := by
  obtain ⟨f₁, r₁, m₁', hr₁, hq₁⟩ := interpFn_terminates_of_wp hM₁ hext₁ hfn h1
  obtain ⟨f₂, r₂, m₂', hr₂, hq₂⟩ := interpFn_terminates_of_wp hM₂ hext₂ hfn h2
  obtain ⟨rfl, rfl⟩ := interpFn_ok_eq hr₁ hr₂
  exact ⟨r₁, m₁', hq₁, hq₂⟩

/-- Uniqueness of postconditions under `ModuleOk Γ M` (`M.externs = []`). -/
theorem Module.det_unique {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) (args : Tup Val fn.as) (m : Mem 64)
    {Q₁ Q₂ : Post fn.rs}
    (h1 : Γ fn.name fn.as fn.rs args m Q₁ (fun _ _ _ _ => False))
    (h2 : Γ fn.name fn.as fn.rs args m Q₂ (fun _ _ _ _ => False)) :
    ∃ res m', Q₁ res m' ∧ Q₂ res m' :=
  Func.wp_det_unique hM hext hM hext hfn args m
    (hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h1⟩)
    (hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h2⟩)

theorem detOutcome_spec {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} (h : Γ fn.name fn.as fn.rs args m Q (fun _ _ _ _ => False)) :
    Q (detOutcome M fn args m).1 (detOutcome M fn args m).2 ∧
      ∃ fuel, interpFn M fuel fn args m =
        .ok (detOutcome M fn args m).1 (detOutcome M fn args m).2 := by
  have hwp := hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h⟩
  obtain ⟨fuel, res, m', hrun, hq⟩ := interpFn_terminates_of_wp hM hext hfn hwp
  have heq := detOutcome_eq_of_interpFn hrun
  rw [heq]
  exact ⟨hq, fuel, hrun⟩

/-- Existential functional packaging `∃ F` for any closed acyclic `ModuleOk` function
(`<= std3`). -/
theorem Module.det_exists {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) :
    ∃ F : Tup Val fn.as → Mem 64 → Tup Val fn.rs × Mem 64,
      ∀ args m Q,
        Γ fn.name fn.as fn.rs args m Q (fun _ _ _ _ => False) →
        Q (F args m).1 (F args m).2 :=
  ⟨detOutcome M fn, fun _ _ _ h => (detOutcome_spec hM hext hfn h).1⟩

/-! ## Unified `FlatInterpRo` Fuel Monotonicity & Determinism (`detOutcomeRo`) -/

/-- Fuel monotonicity for `interpCoreRo` supporting `.roAddr`, `.fnAddr`, `.callInd`, and
`.stackalloc` with zero `ModuleNoStackAlloc` restriction. -/
theorem interpCoreRo_mono {M : Module} {ro : RoState} {cm : RoCodeMap} :
    ∀ {fuel₁ fuel₂ : Nat}, fuel₁ ≤ fuel₂ →
      ∀ {sp : Nat} {doneSig? : Option (List Ty)} {rs : List Ty}
        {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
        {tf : TFlat rs} {m : Mem 64},
        interpCoreRo M ro cm sp fuel₁ doneSig? ls vs tf m ≠ .outOfFuel →
        interpCoreRo M ro cm sp fuel₂ doneSig? ls vs tf m =
          interpCoreRo M ro cm sp fuel₁ doneSig? ls vs tf m
  | 0, _, _, _, _, _, _, _, _, _, hne => False.elim (hne rfl)
  | fuel₁ + 1, fuel₂, hle, sp, doneSig?, rs, ls, vs, tf, m, hne => by
    obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
    have hf : fuel₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
    cases tf with
    | let_ op k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases hop : evalOp vs op with
      | none => rfl
      | some r => rw [hop] at hne; exact interpCoreRo_mono hf hne
    | roAddr sym k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases hra : ro.addr sym with
      | none => rfl
      | some p => rw [hra] at hne; exact interpCoreRo_mono hf hne
    | fnAddr sym k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases hfa : cm.addrOfSym sym with
      | none => rfl
      | some p => rw [hfa] at hne; exact interpCoreRo_mono hf hne
    | load t a k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases ha : evalArg vs a with
      | none => rfl
      | some av =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : loadVal (roLoadMem ro.mem m) t av with
        | none => rfl
        | some v => rw [hl] at hne; exact interpCoreRo_mono hf hne
    | store v a k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases hv : evalArg vs v with
      | none => rfl
      | some vv =>
        cases ha : evalArg vs a with
        | none => rfl
        | some av =>
          rw [hv, ha] at hne; dsimp only at hne ⊢
          cases hl : m.loadInt av _ with
          | none => rfl
          | some _ => rw [hl] at hne; exact interpCoreRo_mono hf hne
    | call f bs args k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases ha : evalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : lookupFn M f _ bs with
        | none => rfl
        | some calleeBody =>
          rw [hl] at hne; dsimp only at hne ⊢
          cases hc :
              interpCoreRo M ro cm sp fuel₁ none [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
          | ub | done _ _ _ | exit _ _ _ =>
            rw [interpCoreRo_mono hf (by rw [hc]; intro x; cases x), hc]
          | ok rets m1 =>
            rw [hc] at hne
            rw [interpCoreRo_mono hf (by rw [hc]; intro x; cases x), hc]
            exact interpCoreRo_mono hf hne
    | callTable tbl bs idx args k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases hi : evalArg vs idx with
      | none => rfl
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rfl
        | some vargs =>
          rw [hi, ha] at hne; dsimp only at hne ⊢
          cases htgt : tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f =>
            rw [htgt] at hne; dsimp only at hne ⊢
            cases hl : lookupFn M f _ bs with
            | none => rfl
            | some calleeBody =>
              rw [hl] at hne; dsimp only at hne ⊢
              cases hc :
                  interpCoreRo M ro cm sp fuel₁ none [] (pushTup vargs [])
                    (reifyFunc calleeBody) m with
              | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
              | ub | done _ _ _ | exit _ _ _ =>
                rw [interpCoreRo_mono hf (by rw [hc]; intro x; cases x), hc]
              | ok rets m1 =>
                rw [hc] at hne
                rw [interpCoreRo_mono hf (by rw [hc]; intro x; cases x), hc]
                exact interpCoreRo_mono hf hne
    | callInd fn bs args k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases hfn : evalArg vs fn with
      | none => rfl
      | some pc =>
        cases ha : evalArgs vs args with
        | none => rfl
        | some vargs =>
          rw [hfn, ha] at hne; dsimp only at hne ⊢
          cases hsym : cm.symOfAddr pc with
          | some f =>
            rw [hsym] at hne; dsimp only at hne ⊢
            cases hl : lookupFn M f _ bs with
            | none => rfl
            | some calleeBody =>
              rw [hl] at hne; dsimp only at hne ⊢
              cases hc :
                  interpCoreRo M ro cm sp fuel₁ none [] (pushTup vargs [])
                    (reifyFunc calleeBody) m with
              | outOfFuel => rw [hc] at hne; exact False.elim (hne rfl)
              | ub | done _ _ _ | exit _ _ _ =>
                rw [interpCoreRo_mono hf (by rw [hc]; intro x; cases x), hc]
              | ok rets m1 =>
                rw [hc] at hne
                rw [interpCoreRo_mono hf (by rw [hc]; intro x; cases x), hc]
                exact interpCoreRo_mono hf hne
          | none =>
            rw [hsym] at hne; dsimp only at hne ⊢
            cases hnat : cm.nativeAt pc with
            | none => rfl
            | some extFn =>
              rw [hnat] at hne; dsimp only at hne ⊢
              cases hext : extFn _ bs vargs m with
              | none => rfl
              | some res =>
                rw [hext] at hne
                cases res with
                | outOfFuel => exact False.elim (hne rfl)
                | ub | exit _ _ _ => rfl
                | ok rets m1 => exact interpCoreRo_mono hf hne
    | stackalloc size align ts body k =>
      dsimp only [interpCoreRo] at hne ⊢
      cases hchk : checkStackAllocOk size align with
      | false => rfl
      | true =>
        simp only [hchk, ↓reduceIte] at hne ⊢
        cases hsp : nextGuestSp sp size with
        | none => exact False.elim (hne (by simp [hsp]))
        | some pair =>
          rcases pair with ⟨sp', p⟩; rw [hsp] at hne; dsimp only at hne ⊢
          cases hfr : (memRangeFree m p size && memRangeFree ro.mem p size) with
          | false =>
            rw [hfr] at hne; simp only [Bool.false_eq_true, ↓reduceIte] at hne
            exact False.elim (hne rfl)
          | true =>
            simp only [hfr, ↓reduceIte] at hne ⊢
            cases hb : interpCoreRo M ro cm sp' fuel₁ (some ts) [] (⟨i64, p⟩ :: vs) body
                (m.union ((List.replicate size (0 : UInt8)).At p)) with
            | outOfFuel => rw [hb] at hne; exact False.elim (hne rfl)
            | ub | ok _ _ | exit _ _ _ =>
              rw [interpCoreRo_mono hf (by rw [hb]; intro x; cases x), hb]
            | done ts' vargs m_out =>
              rw [hb] at hne
              rw [interpCoreRo_mono hf (by rw [hb]; intro x; cases x), hb]
              dsimp only at hne ⊢
              cases hd : listTyDecEq ts' ts with
              | isFalse => rfl
              | isTrue => rw [hd] at hne; exact interpCoreRo_mono hf hne
    | jnz c t e =>
      dsimp only [interpCoreRo] at hne ⊢
      cases hc : evalArg vs c with
      | none => rfl
      | some b => rw [hc] at hne; cases b <;> exact interpCoreRo_mono hf hne
    | jump j args =>
      dsimp only [interpCoreRo] at hne ⊢
      cases ha : evalArgs vs args with
      | none => rfl
      | some vargs =>
        rw [ha] at hne; dsimp only at hne ⊢
        cases hl : lookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at hne; dsimp only at hne ⊢
          cases hd : listTyDecEq ts' _ with
          | isFalse => rfl
          | isTrue => rw [hd] at hne; exact interpCoreRo_mono hf hne
    | ret _ => rfl
    | exit _ _ => rfl
    | hlt => rfl
    | group _ _ => dsimp only [interpCoreRo] at hne ⊢; exact interpCoreRo_mono hf hne

/-- Uniqueness of non-`outOfFuel` results of `interpCoreRo` across arbitrary fuels. -/
theorem interpCoreRo_det {M : Module} {ro : RoState} {cm : RoCodeMap}
    {sp fuel₁ fuel₂ : Nat} {doneSig? : Option (List Ty)} {rs : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {tf : TFlat rs} {m : Mem 64} {r₁ r₂ : CoreResult rs}
    (h1 : interpCoreRo M ro cm sp fuel₁ doneSig? ls vs tf m = r₁) (hne1 : r₁ ≠ .outOfFuel)
    (h2 : interpCoreRo M ro cm sp fuel₂ doneSig? ls vs tf m = r₂) (hne2 : r₂ ≠ .outOfFuel) :
    r₁ = r₂ := by
  rcases Nat.le_total fuel₁ fuel₂ with hle | hle
  · rw [← h2, interpCoreRo_mono hle (h1 ▸ hne1), h1]
  · rw [← h1, interpCoreRo_mono hle (h2 ▸ hne2), h2]

theorem interpFlatRoFull_mono {M : Module} {ro : RoState} {cm : RoCodeMap}
    {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {tf : TFlat rs} {m : Mem 64} {sp : Nat}
    (hne : interpFlatRoFull M ro cm fuel₁ ls vs tf m sp ≠ .outOfFuel) :
    interpFlatRoFull M ro cm fuel₂ ls vs tf m sp =
      interpFlatRoFull M ro cm fuel₁ ls vs tf m sp := by
  dsimp only [interpFlatRoFull] at hne ⊢
  have hne' : interpCoreRo M ro cm sp fuel₁ none ls vs tf m ≠ .outOfFuel := by
    intro h; rw [h] at hne; exact hne rfl
  rw [interpCoreRo_mono hle hne']

theorem interpFuncRoFull_mono {M : Module} {ro : RoState} {cm : RoCodeMap}
    {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    {as rs : List Ty} {f : Func as rs} {args : Tup Val as} {m : Mem 64} {sp : Nat}
    (hne : interpFuncRoFull M ro cm fuel₁ f args m sp ≠ .outOfFuel) :
    interpFuncRoFull M ro cm fuel₂ f args m sp =
      interpFuncRoFull M ro cm fuel₁ f args m sp :=
  interpFlatRoFull_mono hle hne

theorem interpFuncRoFull_det_result {M : Module} {ro : RoState} {cm : RoCodeMap}
    {fuel₁ fuel₂ : Nat} {as rs : List Ty} {f : Func as rs} {args : Tup Val as}
    {m : Mem 64} {sp : Nat} {r₁ r₂ : InterpResult rs}
    (h1 : interpFuncRoFull M ro cm fuel₁ f args m sp = r₁) (hne1 : r₁ ≠ .outOfFuel)
    (h2 : interpFuncRoFull M ro cm fuel₂ f args m sp = r₂) (hne2 : r₂ ≠ .outOfFuel) :
    r₁ = r₂ := by
  rcases Nat.le_total fuel₁ fuel₂ with hle | hle
  · rw [← h2, interpFuncRoFull_mono hle (h1 ▸ hne1), h1]
  · rw [← h1, interpFuncRoFull_mono hle (h2 ▸ hne2), h2]

theorem interpFuncRoFull_ok_eq {M : Module} {ro : RoState} {cm : RoCodeMap}
    {fuel₁ fuel₂ : Nat} {as rs : List Ty} {f : Func as rs} {args : Tup Val as}
    {m : Mem 64} {sp : Nat} {r₁ r₂ : Tup Val rs} {m₁' m₂' : Mem 64}
    (h1 : interpFuncRoFull M ro cm fuel₁ f args m sp = .ok r₁ m₁')
    (h2 : interpFuncRoFull M ro cm fuel₂ f args m sp = .ok r₂ m₂') :
    r₁ = r₂ ∧ m₁' = m₂' := by
  have heq := interpFuncRoFull_det_result h1 (by intro h; cases h) h2 (by intro h; cases h)
  cases heq
  exact ⟨rfl, rfl⟩

/-- Canonical deterministic `(result, postMemory)` outcome function over `interpFuncRoFull`
(supports `.roAddr`, `.fnAddr`, `.callInd`, and `.stackalloc` with no `ModuleNoStackAlloc` gate). -/
noncomputable def detOutcomeRo (M : Module) (ro : RoState) (cm : RoCodeMap) (fn : Fn)
    (args : Tup Val fn.as) (m : Mem 64) (sp : Nat := defaultGuestSp) :
    Tup Val fn.rs × Mem 64 :=
  @dite _ (∃ fuel res m', interpFuncRoFull M ro cm fuel fn.body args m sp = .ok res m')
    (Classical.propDecidable _)
    (fun h =>
      let h1 := Classical.choose_spec h
      let res := Classical.choose h1
      let m' := Classical.choose (Classical.choose_spec h1)
      (res, m'))
    (fun _ => (defaultTup fn.rs, m))

theorem detOutcomeRo_eq_of_interpFuncRoFull {M : Module} {ro : RoState} {cm : RoCodeMap}
    {fn : Fn} {args : Tup Val fn.as} {m : Mem 64} {sp : Nat}
    {fuel : Nat} {res : Tup Val fn.rs} {m' : Mem 64}
    (hrun : interpFuncRoFull M ro cm fuel fn.body args m sp = .ok res m') :
    detOutcomeRo M ro cm fn args m sp = (res, m') := by
  have hex : ∃ fuel res m', interpFuncRoFull M ro cm fuel fn.body args m sp = .ok res m' :=
    ⟨fuel, res, m', hrun⟩
  dsimp only [detOutcomeRo]
  split
  · next h' =>
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h'))
    obtain ⟨rfl, rfl⟩ := interpFuncRoFull_ok_eq hspec hrun
    rfl
  · next h' => exact absurd hex h'

end LeanQbe.T
