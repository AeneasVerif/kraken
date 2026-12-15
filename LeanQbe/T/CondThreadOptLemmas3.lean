module

public import LeanQbe.T.CondThreadOptLemmas1
import LeanQbe.T.PassEnvKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas

/-!
# Soundness Proofs for `CondThreadOpt` — Part 3 (`CrossPathCond` & Updated `Func.pathCondOpt`)

Proves syntactic `BoolFact` implication soundness, `PValShapeEq` / `CrossLabelSim` validator
simulation (`validateCrossPlan_eq`), shared `CrossPlan` step equations, and relational
well-formedness (`*_wf`) for `CrossPathCond` and two-sweep `Func.pathCondOpt`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open CondThreadOpt

namespace CondThreadOptImpl

/-! ### Part 3a: Syntactic `BoolFact` implication and `FactsOk` lemmas -/

private theorem oRel_elim3 {α β : Type} {R : α → β → Prop} {o₁ : Option α} {o₂ : Option β}
    (ho : ORel R o₁ o₂) {P : Prop}
    (hnone : o₁ = none → o₂ = none → P)
    (hsome : ∀ a b, o₁ = some a → o₂ = some b → R a b → P) : P := by
  cases o₁ <;> cases o₂ <;>
    first | exact hnone rfl rfl | exact False.elim ho | exact hsome _ _ rfl rfl ho

private theorem symBitsConst?_sound {ρ : PEnv} {b w : Nat} {s : SymBits w} {c : BitVec w}
    (h : symBitsConst? s = some c) : SymBits.InScope b s ∧ SymBits.eval ρ s = some c := by
  cases s with
  | fkey k => cases k with | imm _ => cases h; exact ⟨trivial, rfl⟩ | var _ => cases h
  | ext kind _ _ _ src =>
    cases src with
    | imm _ => cases kind <;> cases h <;> exact ⟨trivial, rfl⟩
    | var _ => cases kind <;> cases h

private theorem factImpliesCmpBits_inScope_eval {ρ : PEnv} {b w : Nat}
    {o₁ o₂ : CmpOp} {x₁ y₁ x y : SymBits w} {res : Bool}
    (himpl : factImpliesCmpBits o₁ x₁ y₁ o₂ x y = some res)
    (hx₁s : SymBits.InScope b x₁) (hy₁s : SymBits.InScope b y₁)
    {vx₁ vy₁ : BitVec w} (hx₁ : SymBits.eval ρ x₁ = some vx₁)
    (hy₁ : SymBits.eval ρ y₁ = some vy₁) :
    SymBits.InScope b x ∧ SymBits.InScope b y ∧
      ∃ vx vy : BitVec w, SymBits.eval ρ x = some vx ∧ SymBits.eval ρ y = some vy := by
  dsimp only [factImpliesCmpBits] at himpl
  by_cases h1 : (symBitsBeq x x₁ && symBitsBeq y y₁) = true
  · rw [Bool.and_eq_true] at h1; rw [symBitsBeq_eq h1.1, symBitsBeq_eq h1.2]
    exact ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁⟩
  · rw [ite_eq_right h1] at himpl
    by_cases h2 : (symBitsBeq x y₁ && symBitsBeq y x₁) = true
    · rw [Bool.and_eq_true] at h2; rw [symBitsBeq_eq h2.1, symBitsBeq_eq h2.2]
      exact ⟨hy₁s, hx₁s, vy₁, vx₁, hy₁, hx₁⟩
    · rw [ite_eq_right h2] at himpl
      have hConst : ∀ (c₂ : BitVec w), (symBitsBeq x x₁ = true ∨ symBitsBeq x y₁ = true) →
          SymBits.InScope b x ∧ SymBits.InScope b (.fkey (.imm c₂)) ∧
            ∃ vx vy : BitVec w, SymBits.eval ρ x = some vx ∧
              SymBits.eval ρ (.fkey (.imm c₂)) = some vy := by
        intro c₂ hxm
        rcases hxm with hx1 | hy1
        · rw [symBitsBeq_eq hx1]; exact ⟨hx₁s, trivial, vx₁, c₂, hx₁, rfl⟩
        · rw [symBitsBeq_eq hy1]; exact ⟨hy₁s, trivial, vy₁, c₂, hy₁, rfl⟩
      have hNonImmY1 : ∀ (c₂ : BitVec w) (k : Option Bool),
          (if ((o₁ == .ult && symBitsBeq x y₁) || (o₁ == .ugt && symBitsBeq x x₁)) = true then
            k else none) = some res →
          SymBits.InScope b x ∧ SymBits.InScope b (.fkey (.imm c₂)) ∧
            ∃ vx vy : BitVec w, SymBits.eval ρ x = some vx ∧
              SymBits.eval ρ (.fkey (.imm c₂)) = some vy := by
        intro c₂ _ hif
        by_cases hm : ((o₁ == .ult && symBitsBeq x y₁) || (o₁ == .ugt && symBitsBeq x x₁)) = true
        · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
          exact hConst c₂ (hm.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
        · rw [ite_eq_right hm] at hif; cases hif
      cases y with
      | ext => cases y₁ with | ext => cases himpl | fkey ky => cases ky <;> cases himpl
      | fkey k => cases k with
        | var _ => cases y₁ with | ext => cases himpl | fkey ky => cases ky <;> cases himpl
        | imm c₂ => cases y₁ with
          | ext _ _ _ _ _ => exact hNonImmY1 c₂ _ himpl
          | fkey ky => cases ky with
            | var _ => exact hNonImmY1 c₂ _ himpl
            | imm _ =>
              dsimp only at himpl
              by_cases hxmatch : symBitsBeq x x₁ = true
              · exact hConst c₂ (Or.inl hxmatch)
              · rw [ite_eq_right hxmatch] at himpl; cases himpl

private theorem singleFactImpliesCmpBits_sound {ρ : PEnv} {b : Nat} {f : BoolFact}
    (hf : BoolFact.Holds ρ b f) {o : CmpOp} {w : Nat} {l r : SymBits w}
    (h : singleFactImpliesCmpBits f o w l r = true) :
    BoolFact.Holds ρ b (.cmpBits o w l r) := by
  cases f with
  | varEq _ _ | cmpBool _ _ _ => cases h
  | cmpBits o₁ w₁ x₁ y₁ =>
    dsimp only [singleFactImpliesCmpBits] at h
    by_cases hw : w₁ = w
    · subst w₁; rw [dite_eq_left rfl] at h
      rcases hf with ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁, hrel⟩
      have hfall : ∀ {y₁' r' : SymBits w} {vy₁' : BitVec w},
          SymBits.eval ρ y₁' = some vy₁' → CmpOp.evalBits o₁ vx₁ vy₁' = true →
          (match y₁', r' with
          | .fkey (.imm c₁), .fkey (.imm c₂) =>
            symBitsBeq l x₁ && (cmpConstImplies o₁ c₁ o c₂ == some true)
          | _, _ => false) = true → BoolFact.Holds ρ b (.cmpBits o w l r') := by
        intro y₁' r' vy₁' hy₁' hrel' hnc
        cases y₁' with
        | ext => cases hnc
        | fkey ky => cases ky with
          | var _ => cases hnc
          | imm c₁ => cases r' with
            | ext => cases hnc
            | fkey kr => cases kr with
              | var _ => cases hnc
              | imm c₂ =>
                rw [Bool.and_eq_true, beq_iff_eq] at hnc; rw [symBitsBeq_eq hnc.1]; cases hy₁'
                exact ⟨hx₁s, trivial, vx₁, c₂, hx₁, rfl,
                  cmpConstImplies_sound o₁ vy₁' o c₂ true hnc.2 hrel'⟩
      cases hi : factImpliesCmpBits o₁ x₁ y₁ o l r with
      | some bv => cases bv with
        | true =>
          obtain ⟨hls, hrs, vl, vr, hl, hr⟩ :=
            factImpliesCmpBits_inScope_eval hi hx₁s hy₁s hx₁ hy₁
          exact ⟨hls, hrs, vl, vr, hl, hr, factImpliesCmpBits_sound hi hx₁ hy₁ hl hr hrel⟩
        | false => rw [hi] at h; exact hfall hy₁ hrel h
      | none => rw [hi] at h; exact hfall hy₁ hrel h
    · rw [dite_eq_right hw] at h; cases h

public theorem cmpBitsImplied_sound {ρ : PEnv} {b : Nat} {F : List BoolFact}
    (hF : FactsOk ρ b F) {o : CmpOp} {w : Nat} {l r : SymBits w}
    (h : cmpBitsImplied F o w l r = true) :
    BoolFact.Holds ρ b (.cmpBits o w l r) := by
  dsimp only [cmpBitsImplied] at h
  cases hl : symBitsConst? l <;> cases hr : symBitsConst? r <;> rw [hl, hr] at h
  · rcases List.any_eq_true.1 h with ⟨f, hf, himp⟩
    exact singleFactImpliesCmpBits_sound (hF f hf) himp
  · rename_i cr
    rcases List.any_eq_true.1 h with ⟨f, hf, himp⟩
    obtain ⟨hls, _, vl, _, hlv, hrv, hrel⟩ := singleFactImpliesCmpBits_sound (hF f hf) himp
    obtain ⟨hrs, hre⟩ := symBitsConst?_sound (ρ := ρ) (b := b) hr
    cases hrv; exact ⟨hls, hrs, vl, cr, hlv, hre, hrel⟩
  · rename_i cl
    rcases List.any_eq_true.1 h with ⟨f, hf, himp⟩
    obtain ⟨hrs, _, vr, _, hrv, hlv, hrel⟩ := singleFactImpliesCmpBits_sound (hF f hf) himp
    obtain ⟨hls, hle⟩ := symBitsConst?_sound (ρ := ρ) (b := b) hl
    cases hlv; rw [CmpOp.swap_evalBits] at hrel; exact ⟨hls, hrs, cl, vr, hle, hrv, hrel⟩
  · rename_i cl cr
    obtain ⟨hls, hle⟩ := symBitsConst?_sound (ρ := ρ) (b := b) hl
    obtain ⟨hrs, hre⟩ := symBitsConst?_sound (ρ := ρ) (b := b) hr
    exact ⟨hls, hrs, cl, cr, hle, hre, h⟩

private theorem fKeyBoolVal?_sound {ρ : PEnv} {b : Nat} {F : List BoolFact} (hF : FactsOk ρ b F)
    {k : FKey .bool} {v : Bool} (h : fKeyBoolVal? F k = some v) :
    FKey.InScope b k ∧ FKey.eval ρ k = some v := by
  cases k with
  | imm _ => cases h; exact ⟨trivial, rfl⟩
  | var _ =>
    obtain ⟨hlt, hρ⟩ := lookupVarFact_sound hF h
    exact ⟨hlt, by dsimp only [FKey.eval]; rw [hρ]; exact castTy_self (V := Val) .bool v⟩

private theorem queryCmpBool_holds {ρ : PEnv} {b : Nat} {F : List BoolFact} (hF : FactsOk ρ b F)
    {o : CmpOp} {l r : FKey .bool} (hq : queryCmpBool F o l r = some true) :
    BoolFact.Holds ρ b (.cmpBool o l r) := by
  induction F with
  | nil => cases hq
  | cons f rest ih =>
    have hf := hF f List.mem_cons_self
    have hrest : FactsOk ρ b rest := fun g hg => hF g (List.mem_cons_of_mem _ hg)
    cases f with
    | varEq _ _ | cmpBits _ _ _ _ => exact ih hrest hq
    | cmpBool o₁ x₁ y₁ =>
      dsimp only [queryCmpBool] at hq
      by_cases h1 : (fKeyBeq l x₁ && fKeyBeq r y₁) = true
      · rw [ite_eq_left h1] at hq
        cases hi : cmpImplies o₁ o with
        | some _ =>
          rw [hi] at hq; cases hq
          rw [Bool.and_eq_true, fKeyBeq_iff_eq, fKeyBeq_iff_eq] at h1
          rcases h1 with ⟨rfl, rfl⟩; rcases hf with ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁, hrel⟩
          exact ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁, cmpImplies_bool_sound o₁ o true hi _ _ hrel⟩
        | none => rw [hi] at hq; exact ih hrest hq
      · rw [ite_eq_right h1] at hq
        by_cases h2 : (fKeyBeq l y₁ && fKeyBeq r x₁) = true
        · rw [ite_eq_left h2] at hq
          cases hi : cmpImplies o₁ o.swap with
          | some _ =>
            rw [hi] at hq; cases hq
            rw [Bool.and_eq_true, fKeyBeq_iff_eq, fKeyBeq_iff_eq] at h2
            rcases h2 with ⟨rfl, rfl⟩; rcases hf with ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁, hrel⟩
            have hsw := cmpImplies_bool_sound o₁ o.swap true hi _ _ hrel
            rw [CmpOp.swap_evalBool] at hsw; exact ⟨hy₁s, hx₁s, vy₁, vx₁, hy₁, hx₁, hsw⟩
          | none => rw [hi] at hq; exact ih hrest hq
        · rw [ite_eq_right h2] at hq; exact ih hrest hq

public theorem cmpBoolImplied_sound {ρ : PEnv} {b : Nat} {F : List BoolFact} (hF : FactsOk ρ b F)
    {o : CmpOp} {l r : FKey .bool} (h : cmpBoolImplied F o l r = true) :
    BoolFact.Holds ρ b (.cmpBool o l r) := by
  dsimp only [cmpBoolImplied] at h
  cases hl : fKeyBoolVal? F l <;> cases hr : fKeyBoolVal? F r <;> rw [hl, hr] at h
  · exact queryCmpBool_holds hF (beq_iff_eq.mp h)
  · exact queryCmpBool_holds hF (beq_iff_eq.mp h)
  · exact queryCmpBool_holds hF (beq_iff_eq.mp h)
  · obtain ⟨hls, hle⟩ := fKeyBoolVal?_sound hF hl; obtain ⟨hrs, hre⟩ := fKeyBoolVal?_sound hF hr
    exact ⟨hls, hrs, _, _, hle, hre, h⟩

public theorem PEnv.updTup_agree_lt {ρ₁ ρ₂ : PEnv} {b : Nat}
    (hag : ∀ k, k < b → ρ₁ k = ρ₂ k) {ts : List Ty} (xs : Tup Val ts) :
    ∀ k, k < b + ts.length → PEnv.updTup ρ₁ b xs k = PEnv.updTup ρ₂ b xs k := by
  induction ts generalizing ρ₁ ρ₂ b with
  | nil => cases xs; exact hag
  | cons _ ts ih =>
    rcases xs with ⟨x, xs⟩; intro k hk
    refine ih (b := b + 1) (fun j hj => ?_) xs k (by rw [List.length_cons] at hk; omega)
    dsimp only [PEnv.upd]
    by_cases hjb : j = b
    · rw [ite_eq_left hjb, ite_eq_left hjb]
    · rw [ite_eq_right hjb, ite_eq_right hjb]; exact hag j (by omega)

/-- Pointwise `PGoodArg` invariant over a jump-argument tuple. -/
@[expose] public def PGoodArgs (ρ : PEnv) (b : Nat) :
    {ts : List Ty} → Tup (Arg (PVal Val)) ts → Tup Val ts → Prop
  | [], (), () => True
  | _ :: _, (a, as), (v, vs) => PGoodArg ρ b a v ∧ PGoodArgs ρ b as vs

private theorem getPArgAt_pGoodArgs {ρ : PEnv} {next : Nat} {ts : List Ty} :
    ∀ {args : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts}, PGoodArgs ρ next args xs →
    ∀ (ρ_tgt : PEnv) (baseD m : Nat) {t : Ty} {a : Arg (PVal Val) t},
      getPArgAt args m = some ⟨t, a⟩ →
      m < ts.length ∧ ∃ v : Val t,
        PGoodArg ρ next a v ∧ PEnv.updTup ρ_tgt baseD xs (baseD + m) = some ⟨t, v⟩ := by
  induction ts with
  | nil => intro () () _ _ _ _ _ _ h; nomatch h
  | cons _ _ ih =>
    intro (a₀, as) (x, xs) ⟨ha₀, has⟩ ρ_tgt baseD m t a h
    cases m with
    | zero =>
      cases h; refine ⟨Nat.zero_lt_succ _, x, ha₀, ?_⟩
      dsimp only [PEnv.updTup]
      rw [Nat.add_zero baseD, PEnv.updTup_lt (PEnv.upd ρ_tgt baseD x) xs (Nat.lt_add_one baseD),
        PEnv.upd_eq]
    | succ m =>
      obtain ⟨hlt, v, hv, hupd⟩ := ih has (PEnv.upd ρ_tgt baseD x) (baseD + 1) m h
      refine ⟨Nat.succ_lt_succ hlt, v, hv, ?_⟩
      dsimp only [PEnv.updTup]; rwa [Nat.add_comm m 1, ← Nat.add_assoc]

private theorem substFKey_eval {ρ : PEnv} {baseD next : Nat} {ts : List Ty}
    {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts}
    (hArgs : PGoodArgs ρ next rargs xs) {t : Ty} {k k' : FKey t}
    (hsub : substFKey baseD rargs k = some k') {v : Val t} (hev : FKey.eval ρ k' = some v) :
    FKey.InScope (baseD + ts.length) k ∧ FKey.eval (PEnv.updTup ρ baseD xs) k = some v := by
  cases k with
  | imm _ => cases hsub; exact ⟨trivial, hev⟩
  | var i =>
    dsimp only [substFKey] at hsub
    by_cases hlt : i < baseD
    · rw [ite_eq_left hlt] at hsub; cases hsub
      refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_⟩
      dsimp only [FKey.eval] at hev ⊢; rwa [PEnv.updTup_lt ρ xs hlt]
    · rw [ite_eq_right hlt] at hsub
      cases hg : getPArgAt rargs (i - baseD) with
      | none => rw [hg] at hsub; cases hsub
      | some p =>
        rcases p with ⟨t', a⟩; rw [hg] at hsub; dsimp only at hsub
        cases hd : tyDecEq t' t with
        | isFalse _ => rw [hd] at hsub; cases hsub
        | isTrue heqt =>
          subst heqt; rw [hd] at hsub
          obtain ⟨hltm, _, hga, hupd⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
          obtain ⟨_, hev'⟩ := hga.pFKey_eval hsub; rw [hev] at hev'; cases hev'
          have hi : baseD + (i - baseD) = i := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
          rw [hi] at hupd
          exact ⟨by dsimp only [FKey.InScope]; rw [← hi]; exact Nat.add_lt_add_left hltm baseD,
            by dsimp only [FKey.eval]; rw [hupd]; exact castTy_self _ _⟩

private theorem substFKey_param_eval {ρ : PEnv} {baseD next : Nat} {ts : List Ty}
    {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts} (hArgs : PGoodArgs ρ next rargs xs)
    {t : Ty} {k k' : FKey t} (hp : isParamFKey baseD k = true)
    (hsub : substFKey baseD rargs k = some k') : ∃ v : Val t, FKey.eval ρ k' = some v := by
  cases k with
  | imm _ => cases hp
  | var i =>
    have hge : ¬ (i < baseD) := by
      dsimp only [isParamFKey] at hp; rwa [Bool.not_eq_true', decide_eq_false_iff_not] at hp
    dsimp only [substFKey] at hsub; rw [ite_eq_right hge] at hsub
    cases hg : getPArgAt rargs (i - baseD) with
    | none => rw [hg] at hsub; cases hsub
    | some p =>
      rcases p with ⟨t', a⟩; rw [hg] at hsub; dsimp only at hsub
      cases hd : tyDecEq t' t with
      | isFalse _ => rw [hd] at hsub; cases hsub
      | isTrue heqt =>
        subst heqt; rw [hd] at hsub
        obtain ⟨_, v, hga, _⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
        exact ⟨v, (hga.pFKey_eval hsub).2⟩

private theorem substSymBits_eval {ρ : PEnv} {baseD next : Nat} {ts : List Ty}
    {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts} (hArgs : PGoodArgs ρ next rargs xs)
    {w : Nat} {s s' : SymBits w} (hsub : substSymBits baseD rargs s = some s') {v : BitVec w}
    (hev : SymBits.eval ρ s' = some v) :
    SymBits.InScope (baseD + ts.length) s ∧ SymBits.eval (PEnv.updTup ρ baseD xs) s = some v := by
  cases s with
  | fkey k => cases k with
    | imm _ => cases hsub; exact ⟨trivial, hev⟩
    | var i =>
      dsimp only [substSymBits] at hsub
      by_cases hlt : i < baseD
      · rw [ite_eq_left hlt] at hsub; cases hsub
        refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_⟩
        dsimp only [SymBits.eval, FKey.eval] at hev ⊢; rwa [PEnv.updTup_lt ρ xs hlt]
      · rw [ite_eq_right hlt] at hsub
        cases hg : getPArgAt rargs (i - baseD) with
        | none => rw [hg] at hsub; cases hsub
        | some p => rcases p with ⟨t', a⟩; rw [hg] at hsub; cases t' with
          | bits w' =>
            dsimp only at hsub
            by_cases hw : w' = w
            · subst hw; rw [dite_eq_left rfl] at hsub
              obtain ⟨hltm, _, hga, hupd⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
              obtain ⟨_, hev'⟩ := hga.symBits_eval hsub; rw [hev] at hev'; cases hev'
              have hi : baseD + (i - baseD) = i := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
              rw [hi] at hupd
              exact ⟨by dsimp only [SymBits.InScope, FKey.InScope]; rw [← hi]
                        exact Nat.add_lt_add_left hltm baseD,
                by dsimp only [SymBits.eval, FKey.eval]; rw [hupd]; exact castTy_self _ _⟩
            · rw [dite_eq_right hw] at hsub; cases hsub
          | _ => cases hsub
  | ext kind _ _ _ src =>
    dsimp only [substSymBits] at hsub
    cases hs : substFKey baseD rargs src with
    | none => rw [hs] at hsub; cases hsub
    | some src' =>
      rw [hs] at hsub; cases hsub
      cases kind <;> (
        dsimp only [SymBits.eval] at hev ⊢
        cases hfe : FKey.eval ρ src' with
        | none => rw [hfe] at hev; cases hev
        | some _ =>
          rw [hfe] at hev; cases hev
          obtain ⟨hsc, hfe'⟩ := substFKey_eval hArgs hs hfe; exact ⟨hsc, by rw [hfe']; rfl⟩)

private theorem substSymBits_param_eval {ρ : PEnv} {baseD next : Nat} {ts : List Ty}
    {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts} (hArgs : PGoodArgs ρ next rargs xs)
    {w : Nat} {s s' : SymBits w} (hp : isParamSym baseD s = true)
    (hsub : substSymBits baseD rargs s = some s') : ∃ v : BitVec w, SymBits.eval ρ s' = some v := by
  cases s with
  | fkey k => cases k with
    | imm _ => cases hp
    | var i =>
      have hge : ¬ (i < baseD) := by
        dsimp only [isParamSym, isParamFKey] at hp
        rwa [Bool.not_eq_true', decide_eq_false_iff_not] at hp
      dsimp only [substSymBits] at hsub; rw [ite_eq_right hge] at hsub
      cases hg : getPArgAt rargs (i - baseD) with
      | none => rw [hg] at hsub; cases hsub
      | some p => rcases p with ⟨t', a⟩; rw [hg] at hsub; cases t' with
        | bits w' =>
          dsimp only at hsub
          by_cases hw : w' = w
          · subst hw; rw [dite_eq_left rfl] at hsub
            obtain ⟨_, v, hga, _⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
            exact ⟨v, (hga.symBits_eval hsub).2⟩
          · rw [dite_eq_right hw] at hsub; cases hsub
        | _ => cases hsub
  | ext kind _ _ _ src =>
    dsimp only [substSymBits] at hsub
    cases hs : substFKey baseD rargs src with
    | none => rw [hs] at hsub; cases hsub
    | some _ =>
      rw [hs] at hsub; cases hsub; obtain ⟨sv, hsv⟩ := substFKey_param_eval hArgs hp hs
      cases kind
      · exact ⟨sv.setWidth w, by dsimp only [SymBits.eval]; rw [hsv]; rfl⟩
      · exact ⟨sv.signExtend w, by dsimp only [SymBits.eval]; rw [hsv]; rfl⟩

private theorem cmpOp_isRefl_bits (o : CmpOp) (hr : o.isRefl = true) {w : Nat} (v : BitVec w) :
    CmpOp.evalBits o v v = true := by rw [cmpOp_evalBits_self]; exact hr

private theorem cmpOp_isRefl_bool (o : CmpOp) (hr : o.isRefl = true) (v : Bool) :
    CmpOp.evalBool o v v = true := by cases o <;> cases v <;> first | rfl | cases hr

private theorem factImpliedAtJump_sound {ρ : PEnv} {baseD next : Nat}
    {F : List BoolFact} (hF : FactsOk ρ next F)
    {ts : List Ty} {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts}
    (hArgs : PGoodArgs ρ next rargs xs) {f : BoolFact}
    (himp : factImpliedAtJump baseD F rargs f = true) :
    BoolFact.Holds (PEnv.updTup ρ baseD xs) (baseD + ts.length) f := by
  cases f with
  | varEq i c =>
    dsimp only [factImpliedAtJump] at himp
    by_cases hlt : i < baseD
    · rw [ite_eq_left hlt] at himp
      obtain ⟨_, hρ⟩ := lookupVarFact_sound hF (beq_iff_eq.mp himp)
      exact ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), (PEnv.updTup_lt ρ xs hlt).trans hρ⟩
    · rw [ite_eq_right hlt] at himp
      cases hg : getPArgAt rargs (i - baseD) with
      | none => rw [hg] at himp; cases himp
      | some p =>
        rcases p with ⟨t', a⟩; rw [hg] at himp
        cases t' with
        | bool =>
          obtain ⟨hltm, v, hga, hupd⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
          cases resolveBool?_sound hF hga (beq_iff_eq.mp himp)
          have hi : baseD + (i - baseD) = i := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
          rw [hi] at hupd; exact ⟨hi ▸ Nat.add_lt_add_left hltm baseD, hupd⟩
        | _ => cases himp
  | cmpBits o w l r =>
    dsimp only [factImpliedAtJump] at himp
    cases hl : substSymBits baseD rargs l with
    | none => rw [hl] at himp; cases himp
    | some l' => cases hr : substSymBits baseD rargs r with
      | none => rw [hl, hr] at himp; cases himp
      | some r' =>
        rw [hl, hr] at himp; dsimp only at himp
        by_cases hrefl :
            (o.isRefl && symBitsBeq l' r' && (isParamSym baseD l || isParamSym baseD r)) = true
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hrefl
          rcases hrefl with ⟨⟨hor, heq⟩, hp⟩; cases symBitsBeq_eq heq
          obtain ⟨v, hv⟩ := hp.elim (fun h => substSymBits_param_eval hArgs h hl)
            (fun h => substSymBits_param_eval hArgs h hr)
          obtain ⟨hls, hle⟩ := substSymBits_eval hArgs hl hv
          obtain ⟨hrs, hre⟩ := substSymBits_eval hArgs hr hv
          exact ⟨hls, hrs, v, v, hle, hre, cmpOp_isRefl_bits o hor v⟩
        · rw [ite_eq_right hrefl] at himp
          obtain ⟨_, _, vl, vr, hlv, hrv, hrel⟩ := cmpBitsImplied_sound hF himp
          obtain ⟨hls, hle⟩ := substSymBits_eval hArgs hl hlv
          obtain ⟨hrs, hre⟩ := substSymBits_eval hArgs hr hrv
          exact ⟨hls, hrs, vl, vr, hle, hre, hrel⟩
  | cmpBool o l r =>
    dsimp only [factImpliedAtJump] at himp
    cases hl : substFKey baseD rargs l with
    | none => rw [hl] at himp; cases himp
    | some l' => cases hr : substFKey baseD rargs r with
      | none => rw [hl, hr] at himp; cases himp
      | some r' =>
        rw [hl, hr] at himp; dsimp only at himp
        by_cases hrefl :
            (o.isRefl && fKeyBeq l' r' && (isParamFKey baseD l || isParamFKey baseD r)) = true
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hrefl
          rcases hrefl with ⟨⟨hor, heq⟩, hp⟩; cases fKeyBeq_iff_eq.mp heq
          obtain ⟨v, hv⟩ := hp.elim (fun h => substFKey_param_eval hArgs h hl)
            (fun h => substFKey_param_eval hArgs h hr)
          obtain ⟨hls, hle⟩ := substFKey_eval hArgs hl hv
          obtain ⟨hrs, hre⟩ := substFKey_eval hArgs hr hv
          exact ⟨hls, hrs, v, v, hle, hre, cmpOp_isRefl_bool o hor v⟩
        · rw [ite_eq_right hrefl] at himp
          obtain ⟨_, _, vl, vr, hlv, hrv, hrel⟩ := cmpBoolImplied_sound hF himp
          obtain ⟨hls, hle⟩ := substFKey_eval hArgs hl hlv
          obtain ⟨hrs, hre⟩ := substFKey_eval hArgs hr hrv
          exact ⟨hls, hrs, vl, vr, hle, hre, hrel⟩

public theorem factsImpliedAtJump_sound {ρ : PEnv} {baseD next : Nat}
    {F : List BoolFact} (hF : FactsOk ρ next F)
    {ts : List Ty} {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts}
    (hArgs : PGoodArgs ρ next rargs xs) {reqFacts : List BoolFact}
    (himp : factsImpliedAtJump baseD F rargs reqFacts = true) :
    FactsOk (PEnv.updTup ρ baseD xs) (baseD + ts.length) reqFacts := fun f hf =>
  factImpliedAtJump_sound hF hArgs (List.all_eq_true.1 himp f hf)

public theorem FactsOk.filter {ρ : PEnv} {b : Nat} {F : List BoolFact} (p : BoolFact → Bool)
    (hF : FactsOk ρ b F) : FactsOk ρ b (F.filter p) := fun f hf =>
  hF f (List.mem_filter.1 hf).1

/-! ### Part 3b: Shape equivalence (`PValShapeEq`), shared step equations, & validator simulation -/

/-- Type-independent shape equivalence of `PVal`s (`info` equal and `.imm c`/`.var _` match). -/
@[expose] public def PValShapeEq {V₁ V₂ : Ty → Type} {t : Ty}
    (p₁ : PVal V₁ t) (p₂ : PVal V₂ t) : Prop :=
  p₁.info = p₂.info ∧
  match p₁.out, p₂.out with
  | .imm c₁, .imm c₂ => c₁ = c₂
  | .var _, .var _ => True
  | _, _ => False

/-- Context induced by shape-equivalent `PVal` bindings, yielding `PRelG` directly. -/
public noncomputable def shapeCtx {V₁ V₂ : Ty → Type} (G : Ctx (PVal V₁) (PVal V₂)) : Ctx V₁ V₂ :=
  G.filterMap fun ⟨t, p₁, p₂⟩ =>
    match p₁.out, p₂.out with
    | .var v₁, .var v₂ => some ⟨t, v₁, v₂⟩
    | _, _ => none

public theorem pRelG_of_shape {V₁ V₂ : Ty → Type} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) : PRelG (shapeCtx G) G := by
  intro ⟨t, p₁, p₂⟩ hp; obtain ⟨hi, ho⟩ := hG _ hp; refine ⟨?_, hi⟩
  cases h₁ : p₁.out <;> cases h₂ : p₂.out <;> rw [h₁, h₂] at ho
  · refine .var (List.mem_filterMap.2 ⟨⟨t, p₁, p₂⟩, hp, ?_⟩); dsimp only; rw [h₁, h₂]
  · contradiction
  · contradiction
  · subst ho; exact .imm _

public theorem PValShapeEq.cons_of {V₁ V₂ : Ty → Type} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) {t : Ty} {p₁ : PVal V₁ t} {p₂ : PVal V₂ t}
    (hp : PValShapeEq p₁ p₂) : ∀ q ∈ (⟨t, p₁, p₂⟩ :: G), PValShapeEq q.2.1 q.2.2 :=
  CtxPred.cons (P := fun _ => PValShapeEq) hp hG

public theorem PValShapeEq.append_tup {V₁ V₂ : Ty → Type} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) {ts : List Ty}
    {r₁ : Tup (PVal V₁) ts} {r₂ : Tup (PVal V₂) ts}
    (hT : TRel (fun _ => PValShapeEq) r₁ r₂) :
    ∀ q ∈ (Tup.zip r₁ r₂ ++ G), PValShapeEq q.2.1 q.2.2 :=
  CtxPred.append_zip (P := fun _ => PValShapeEq) hT hG

private theorem PRelVal.shape {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {p₁ : PVal V₁ t} {p₂ : PVal V₂ t} (h : PRelVal G' p₁ p₂) : PValShapeEq p₁ p₂ := by
  refine ⟨h.2, ?_⟩
  rcases argRel_cases h.1 with ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]; trivial

private theorem fresh_out {V : Ty → Type} (t : Ty) (v : V t) (k : Nat) :
    (PVal.fresh t v k).out = .var v := by cases t <;> rfl

public theorem pValShapeEq_freshOne {V₁ V₂ : Ty → Type} (t : Ty) (v₁ : V₁ t) (v₂ : V₂ t)
    (next : Nat) : PValShapeEq (PVal.fresh t v₁ next) (PVal.fresh t v₂ next) :=
  ⟨by cases t <;> rfl, by rw [fresh_out, fresh_out]; trivial⟩

public theorem freshPVals_shape {V₁ V₂ : Ty → Type} {ts : List Ty}
    (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (next : Nat) :
    TRel (fun _ => PValShapeEq) (freshPVals ts xs₁ next) (freshPVals ts xs₂ next) := by
  induction ts generalizing next with
  | nil => cases xs₁; cases xs₂; exact .nil
  | cons t _ ih =>
    rcases xs₁ with ⟨x₁, xs₁⟩; rcases xs₂ with ⟨x₂, xs₂⟩
    exact .cons (pValShapeEq_freshOne t x₁ x₂ next) (ih xs₁ xs₂ (next + 1))

public theorem pRelG_shape_trel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {ts : List Ty}
    {r₁ : Tup (PVal V₁) ts} {r₂ : Tup (PVal V₂) ts}
    (h : TRel (fun _ => PRelVal G') r₁ r₂) : TRel (fun _ => PValShapeEq) r₁ r₂ :=
  TRel.mono (fun _ _ _ hp => hp.shape) h

public theorem pValShapeEq_refl {V : Ty → Type} {t : Ty} (p : PVal V t) : PValShapeEq p p :=
  ⟨rfl, by cases p.out <;> first | exact trivial | exact rfl⟩

private theorem pValShapeEq_of_toPVal {V₁ V₂ : Ty → Type} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) {t : Ty}
    {a₁ : Arg (PVal V₁) t} {a₂ : Arg (PVal V₂) t} (ha : ArgRel G t a₁ a₂) :
    PValShapeEq (toPVal a₁) (toPVal a₂) := by
  cases ha with | var hm => exact hG _ hm | imm _ => exact ⟨rfl, rfl⟩

public theorem trel_toPVals_resolveBoolArgs_shape {V₁ V₂ : Ty → Type}
    {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) (F : List BoolFact) {ts : List Ty}
    {a₁ : Tup (Arg (PVal V₁)) ts} {a₂ : Tup (Arg (PVal V₂)) ts}
    (has : TRel (ArgRel G) a₁ a₂) :
    TRel (fun _ => PValShapeEq)
      (toPVals (resolveBoolArgs F a₁)) (toPVals (resolveBoolArgs F a₂)) := by
  induction has with
  | nil => exact .nil
  | @cons t _ _ _ _ _ ha _ ih =>
    cases t
    · exact .cons (argRel_resolveBoolArg_rel (pRelG_of_shape hG) F ha).shape ih
    all_goals exact .cons (pValShapeEq_of_toPVal hG ha) ih

private theorem pValShapeEq_pFKey_eq {V₁ V₂ : Ty → Type} {t : Ty}
    {a₁ : Arg (PVal V₁) t} {a₂ : Arg (PVal V₂) t}
    (h : PValShapeEq (toPVal a₁) (toPVal a₂)) : pFKey a₁ = pFKey a₂ := by
  rw [← (by cases a₁ <;> rfl : pFKey (.var (toPVal a₁)) = pFKey a₁),
      ← (by cases a₂ <;> rfl : pFKey (.var (toPVal a₂)) = pFKey a₂)]
  exact pRelArg_pFKey_eq (G := [⟨t, toPVal a₁, toPVal a₂⟩])
    (pRelG_of_shape fun _ hq => by rcases List.mem_singleton.1 hq with rfl; exact h)
    (.var List.mem_cons_self)

private theorem pValShapeEq_symBits_eq {V₁ V₂ : Ty → Type} {w : Nat}
    {a₁ : Arg (PVal V₁) (.bits w)} {a₂ : Arg (PVal V₂) (.bits w)}
    (h : PValShapeEq (toPVal a₁) (toPVal a₂)) : symBits? a₁ = symBits? a₂ := by
  rw [← (by cases a₁ <;> rfl : symBits? (.var (toPVal a₁)) = symBits? a₁),
      ← (by cases a₂ <;> rfl : symBits? (.var (toPVal a₂)) = symBits? a₂)]
  exact pRelArg_symBits_eq (G := [⟨.bits w, toPVal a₁, toPVal a₂⟩])
    (pRelG_of_shape fun _ hq => by rcases List.mem_singleton.1 hq with rfl; exact h)
    (.var List.mem_cons_self)

private theorem pValShapeEq_resolveBool?_eq {V₁ V₂ : Ty → Type} (F : List BoolFact)
    {a₁ : Arg (PVal V₁) .bool} {a₂ : Arg (PVal V₂) .bool}
    (h : PValShapeEq (toPVal a₁) (toPVal a₂)) : resolveBool? F a₁ = resolveBool? F a₂ := by
  rw [← (by cases a₁ <;> rfl : resolveBool? F (.var (toPVal a₁)) = resolveBool? F a₁),
      ← (by cases a₂ <;> rfl : resolveBool? F (.var (toPVal a₂)) = resolveBool? F a₂)]
  exact pRelArg_resolveBool?_eq (G := [⟨.bool, toPVal a₁, toPVal a₂⟩])
    (pRelG_of_shape fun _ hq => by rcases List.mem_singleton.1 hq with rfl; exact h)
    F (.var List.mem_cons_self)

private theorem getPArgAt_shape_eq {V₁ V₂ : Ty → Type} {ts : List Ty} :
    ∀ {a₁ : Tup (Arg (PVal V₁)) ts} {a₂ : Tup (Arg (PVal V₂)) ts},
    TRel (fun _ => PValShapeEq) (toPVals a₁) (toPVals a₂) → (m : Nat) →
    ORel (fun p q => ∃ (h : p.1 = q.1), PValShapeEq (toPVal (h ▸ p.2)) (toPVal q.2))
      (getPArgAt a₁ m) (getPArgAt a₂ m) := by
  induction ts with
  | nil => intro () () _ _; trivial
  | cons _ _ ih =>
    intro (_, _) (_, _) (.cons h hs) m
    cases m with | zero => exact ⟨rfl, h⟩ | succ m => exact ih hs m

private theorem substFKey_shape_eq {V₁ V₂ : Ty → Type} (baseD : Nat)
    {ts : List Ty} {a₁ : Tup (Arg (PVal V₁)) ts} {a₂ : Tup (Arg (PVal V₂)) ts}
    (ha : TRel (fun _ => PValShapeEq) (toPVals a₁) (toPVals a₂)) {t : Ty} (k : FKey t) :
    substFKey baseD a₁ k = substFKey baseD a₂ k := by
  cases k with
  | imm _ => rfl
  | var i =>
    dsimp only [substFKey]
    by_cases hlt : i < baseD
    · rw [ite_eq_left hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      refine oRel_elim3 (getPArgAt_shape_eq ha (i - baseD)) (fun h1 h2 => by rw [h1, h2]) ?_
      rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ h1 h2 ⟨ht, hsh⟩
      dsimp only at ht hsh; subst ht; rw [h1, h2]; dsimp only
      cases tyDecEq t₁ t with
      | isFalse _ => rfl
      | isTrue heqt => subst heqt; exact pValShapeEq_pFKey_eq hsh

private theorem substSymBits_shape_eq {V₁ V₂ : Ty → Type} (baseD : Nat)
    {ts : List Ty} {a₁ : Tup (Arg (PVal V₁)) ts} {a₂ : Tup (Arg (PVal V₂)) ts}
    (ha : TRel (fun _ => PValShapeEq) (toPVals a₁) (toPVals a₂)) {w : Nat} (s : SymBits w) :
    substSymBits baseD a₁ s = substSymBits baseD a₂ s := by
  cases s with
  | fkey k =>
    cases k with
    | imm _ => rfl
    | var i =>
      dsimp only [substSymBits]
      by_cases hlt : i < baseD
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        refine oRel_elim3 (getPArgAt_shape_eq ha (i - baseD)) (fun h1 h2 => by rw [h1, h2]) ?_
        rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ h1 h2 ⟨ht, hsh⟩
        dsimp only at ht hsh; subst ht; rw [h1, h2]
        cases t₁ with
        | bits w' =>
          dsimp only
          by_cases hw : w' = w
          · subst hw; rw [dite_eq_left rfl, dite_eq_left rfl]; exact pValShapeEq_symBits_eq hsh
          · rw [dite_eq_right hw, dite_eq_right hw]
        | _ => rfl
  | ext _ _ _ _ src => dsimp only [substSymBits]; rw [substFKey_shape_eq baseD ha src]

private theorem factImpliedAtJump_shape_eq {V₁ V₂ : Ty → Type} (baseD : Nat) (F : List BoolFact)
    {ts : List Ty} {a₁ : Tup (Arg (PVal V₁)) ts} {a₂ : Tup (Arg (PVal V₂)) ts}
    (ha : TRel (fun _ => PValShapeEq) (toPVals a₁) (toPVals a₂)) (f : BoolFact) :
    factImpliedAtJump baseD F a₁ f = factImpliedAtJump baseD F a₂ f := by
  cases f with
  | varEq i c =>
    dsimp only [factImpliedAtJump]
    by_cases hlt : i < baseD
    · rw [ite_eq_left hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      refine oRel_elim3 (getPArgAt_shape_eq ha (i - baseD)) (fun h1 h2 => by rw [h1, h2]) ?_
      rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ h1 h2 ⟨ht, hsh⟩
      dsimp only at ht hsh; subst ht; rw [h1, h2]
      cases t₁ with | bool => dsimp only; rw [pValShapeEq_resolveBool?_eq F hsh] | _ => rfl
  | cmpBits _ _ l r =>
    dsimp only [factImpliedAtJump]
    rw [substSymBits_shape_eq baseD ha l, substSymBits_shape_eq baseD ha r]
  | cmpBool _ l r =>
    dsimp only [factImpliedAtJump]
    rw [substFKey_shape_eq baseD ha l, substFKey_shape_eq baseD ha r]

public theorem factsImpliedAtJump_shape_eq {V₁ V₂ : Ty → Type} (baseD : Nat) (F : List BoolFact)
    {ts : List Ty} {a₁ : Tup (Arg (PVal V₁)) ts} {a₂ : Tup (Arg (PVal V₂)) ts}
    (ha : TRel (fun _ => PValShapeEq) (toPVals a₁) (toPVals a₂)) (reqFacts : List BoolFact) :
    factsImpliedAtJump baseD F a₁ reqFacts = factsImpliedAtJump baseD F a₂ reqFacts := by
  dsimp only [factsImpliedAtJump]
  induction reqFacts with
  | nil => rfl
  | cons f _ ih => rw [List.all_cons, List.all_cons, factImpliedAtJump_shape_eq baseD F ha f, ih]

/-- Label target compatibility for `validateCrossTail` / `validateCrossInlineHead` equivalence. -/
@[expose] public def CrossLabelShape {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)) : Prop :=
  ∀ q ∈ D, q.2.1.target.baseD = q.2.2.target.baseD ∧
    q.2.1.target.reqFacts = q.2.2.target.reqFacts

private theorem CrossLabelShape.plainNone {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (next : Nat) (sig : List (List Ty)) :
    CrossLabelShape (Tup.zip (plainCrossLabelsNone (V := V₁) (L := L₁) (rs := rs) next sig)
      (plainCrossLabelsNone (V := V₂) (L := L₂) (rs := rs) next sig)) := by
  induction sig with
  | nil => intro _ hq; nomatch hq
  | cons _ _ ih =>
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨rfl, rfl⟩; exact ih q hq'

public theorem CrossLabelShape.plainNoneSome {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (next : Nat) {sig : List (List Ty)} (Js : Tup L₂ sig) :
    CrossLabelShape (Tup.zip (plainCrossLabelsNone (V := V₁) (L := L₁) (rs := rs) next sig)
      (plainCrossLabelsSome (V := V₂) (rs := rs) next Js)) := by
  induction sig with
  | nil => intro _ hq; nomatch hq
  | cons _ _ ih => rcases Js with ⟨_, Js⟩; intro q hq
                   rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨rfl, rfl⟩; exact ih Js q hq'

public theorem CrossLabelShape.append {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {D₁ D₂ : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (h₁ : CrossLabelShape D₁) (h₂ : CrossLabelShape D₂) : CrossLabelShape (D₁ ++ D₂) :=
  fun q hq => (List.mem_append.1 hq).elim (h₁ q) (h₂ q)

/-! ### Shared `validateCross*` and `rewriteCross*` step equations (used across Parts 3–5) -/

public theorem validateCrossTail_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => validateCrossTail next F (k res))
        (fun _ wrap => validateCrossTail (next + ts.length) F (k (wrap (noneOptTup ts)))) := by
  refine Eq.trans (b := match pcStep op F next with
    | .elim res => validateCrossTail next F (k res)
    | .emit _ wrap => validateCrossTail (next + ts.length) F (k (wrap (noneOptTup ts))))
    (by delta validateCrossTail; rfl) (by cases pcStep op F next <;> rfl)

public theorem validateCrossTail_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (t : Ty) (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.load t a k) =
      validateCrossTail (next + 1) F (k (PVal.fresh t none next)) := rfl

public theorem validateCrossTail_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.store v a k) = validateCrossTail next F k := rfl

public theorem validateCrossTail_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.call f (hint := hint) args k) =
      validateCrossTail (next + bs.length) F (k (freshPVals bs (noneOptTup bs) next)) := rfl

public theorem validateCrossTail_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.callTable tbl idx args k) =
      validateCrossTail (next + bs.length) F (k (freshPVals bs (noneOptTup bs) next)) := rfl

public theorem validateCrossTail_callInd {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact)
    (fn : Arg (PVal (CTOptV V)) i64) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.callInd fn args k) =
      validateCrossTail (next + bs.length) F (k (freshPVals bs (noneOptTup bs) next)) := rfl

public theorem validateCrossTail_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (validateCrossTail next (pushFacts (pInfo c).tf F) t &&
          validateCrossTail next (pushFacts (pInfo c).ff F) e)
        (fun bv => Bool.casesOn bv (validateCrossTail next F e) (validateCrossTail next F t)) := by
  refine Eq.trans (b := match resolveBool? F c with
    | some true => validateCrossTail next F t | some false => validateCrossTail next F e
    | none => validateCrossTail next (pushFacts (pInfo c).tf F) t &&
        validateCrossTail next (pushFacts (pInfo c).ff F) e) (by delta validateCrossTail; rfl)
    (by cases resolveBool? F c with | none => rfl | some bv => cases bv <;> rfl)

public theorem validateCrossTail_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (j : CrossLabel V L rs ts)
    (args : Tup (Arg (PVal (CTOptV V))) ts) :
    validateCrossTail next F (.jump j args) =
      (j.target.baseD ≤ next &&
        factsImpliedAtJump j.target.baseD F (resolveBoolArgs F args) j.target.reqFacts) := rfl

public theorem rewriteCrossTail_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => rewriteCrossTail next F (k res))
        (fun op' wrap =>
          Option.casesOn (toRealOp? op') .hlt fun rop' =>
            .let_ rop' fun xs =>
              rewriteCrossTail (next + ts.length) F (k (wrap (toOptTup xs)))) := by
  refine Eq.trans (b := match pcStep op F next with
    | .elim res => rewriteCrossTail next F (k res)
    | .emit op' wrap => match toRealOp? op' with
      | some rop' =>
        .let_ rop' fun xs => rewriteCrossTail (next + ts.length) F (k (wrap (toOptTup xs)))
      | none => .hlt) (by delta rewriteCrossTail; rfl) ?_
  cases pcStep op F next with
  | elim _ => rfl | emit op' _ => dsimp only; cases toRealOp? op' <;> rfl

public theorem rewriteCrossTail_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (t : Ty) (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.load t a k) =
      Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
        .load t ra fun v => rewriteCrossTail (next + 1) F (k (PVal.fresh t (some v) next)) := by
  refine Eq.trans (b := match toRealArg? (pOut a) with
    | some ra => Expr.load t ra fun v =>
        rewriteCrossTail (next + 1) F (k (PVal.fresh t (some v) next))
    | none => Expr.hlt) (by delta rewriteCrossTail; rfl) (by cases toRealArg? (pOut a) <;> rfl)

public theorem rewriteCrossTail_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.store v a k) =
      Option.casesOn (toRealArg? (pOut v)) .hlt fun rv =>
        Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
          .store rv ra (rewriteCrossTail next F k) := by
  refine Eq.trans (b := match toRealArg? (pOut v), toRealArg? (pOut a) with
    | some rv, some ra => Expr.store rv ra (rewriteCrossTail next F k) | _, _ => Expr.hlt)
    (by delta rewriteCrossTail; rfl)
    (by cases toRealArg? (pOut v) <;> cases toRealArg? (pOut a) <;> rfl)

public theorem rewriteCrossTail_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.call f (hint := hint) args k) =
      Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
        .call f (hint := hint) rargs fun xs =>
          rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next)) := by
  refine Eq.trans (b := match toRealArgs? (tupPOut args) with
    | some rargs => Expr.call f (hint := hint) rargs fun xs =>
        rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next))
    | none => Expr.hlt) (by delta rewriteCrossTail; rfl)
    (by cases toRealArgs? (tupPOut args) <;> rfl)

public theorem rewriteCrossTail_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.callTable tbl idx args k) =
      Option.casesOn (toRealArg? (pOut idx)) .hlt fun ridx =>
        Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
          .callTable tbl ridx rargs fun xs =>
            rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next)) := by
  refine Eq.trans (b := match toRealArg? (pOut idx), toRealArgs? (tupPOut args) with
    | some ridx, some rargs => Expr.callTable tbl ridx rargs fun xs =>
        rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next))
    | _, _ => Expr.hlt) (by delta rewriteCrossTail; rfl)
    (by cases toRealArg? (pOut idx) <;> cases toRealArgs? (tupPOut args) <;> rfl)

public theorem rewriteCrossTail_callInd {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact)
    (fn : Arg (PVal (CTOptV V)) i64) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.callInd fn args k) =
      Option.casesOn (toRealArg? (pOut fn)) .hlt fun rfn =>
        Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
          .callInd rfn rargs fun xs =>
            rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next)) := by
  refine Eq.trans (b := match toRealArg? (pOut fn), toRealArgs? (tupPOut args) with
    | some rfn, some rargs => Expr.callInd rfn rargs fun xs =>
        rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next))
    | _, _ => Expr.hlt) (by delta rewriteCrossTail; rfl)
    (by cases toRealArg? (pOut fn) <;> cases toRealArgs? (tupPOut args) <;> rfl)

public theorem rewriteCrossTail_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (Option.casesOn (toRealArg? (pOut c)) .hlt fun rc =>
          .jnz rc (rewriteCrossTail next (pushFacts (pInfo c).tf F) t)
            (rewriteCrossTail next (pushFacts (pInfo c).ff F) e))
        (fun bv => Bool.casesOn bv (rewriteCrossTail next F e) (rewriteCrossTail next F t)) := by
  refine Eq.trans (b := match resolveBool? F c with
    | some true => rewriteCrossTail next F t | some false => rewriteCrossTail next F e
    | none => match toRealArg? (pOut c) with
      | some rc => Expr.jnz rc (rewriteCrossTail next (pushFacts (pInfo c).tf F) t)
          (rewriteCrossTail next (pushFacts (pInfo c).ff F) e)
      | none => Expr.hlt) (by delta rewriteCrossTail; rfl) ?_
  cases resolveBool? F c with
  | none => cases toRealArg? (pOut c) <;> rfl | some bv => cases bv <;> rfl

public theorem validateCrossPlanB_cons {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {sig : List (List Ty)} (next : Nat) (bfs : List (List BoolFact))
    (pb : CrossPlan) (pbs : CrossPlanB)
    (b : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) :
    validateCrossPlanB next bfs (.cons pb pbs) (.cons b bs) =
      (validateCrossPlan (next + ts.length) (bfs.headD []) pb
          (b (freshPVals ts (noneOptTup ts) next)) &&
        validateCrossPlanB next bfs.tail pbs bs) := rfl

public theorem validateCrossPlan_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => validateCrossPlan next F pk (k res))
        (fun _ wrap => validateCrossPlan (next + ts.length) F pk (k (wrap (noneOptTup ts)))) := by
  refine Eq.trans (b := match pcStep op F next with
    | .elim res => validateCrossPlan next F pk (k res)
    | .emit _ wrap => validateCrossPlan (next + ts.length) F pk (k (wrap (noneOptTup ts))))
    (by delta validateCrossPlan; rfl) (by cases pcStep op F next <;> rfl)

public theorem validateCrossPlan_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (t : Ty)
    (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.load t a k) =
      validateCrossPlan (next + 1) F pk (k (PVal.fresh t none next)) := rfl

public theorem validateCrossPlan_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.store v a k) = validateCrossPlan next F pk k := rfl

public theorem validateCrossPlan_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.call f (hint := hint) args k) =
      validateCrossPlan (next + bs.length) F pk (k (freshPVals bs (noneOptTup bs) next)) := rfl

public theorem validateCrossPlan_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.callTable tbl idx args k) =
      validateCrossPlan (next + bs.length) F pk (k (freshPVals bs (noneOptTup bs) next)) := rfl

public theorem validateCrossPlan_callInd {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (pk : CrossPlan)
    (fn : Arg (PVal (CTOptV V)) i64) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.callInd fn args k) =
      validateCrossPlan (next + bs.length) F pk (k (freshPVals bs (noneOptTup bs) next)) := rfl

public theorem validateCrossPlan_stackalloc {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pb pk : CrossPlan) (size align : Nat) {ts : List Ty}
    (body : PVal (CTOptV V) i64 → CrossLabel V L rs ts →
      Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node2 pb pk) (.stackalloc size align body k) =
      (validateCrossPlan (next + 1) F pb
          (body (PVal.fresh i64 none next) ⟨⟨none, next, []⟩, fun _ _ _ => none⟩) &&
        validateCrossPlan (next + ts.length) F pk (k (freshPVals ts (noneOptTup ts) next))) := rfl

public theorem validateCrossPlan_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pt pe : CrossPlan) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node2 pt pe) (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (validateCrossPlan next (pushFacts (pInfo c).tf F) pt t &&
          validateCrossPlan next (pushFacts (pInfo c).ff F) pe e)
        (fun bv => Bool.casesOn bv
          (validateCrossPlan next F pe e) (validateCrossPlan next F pt t)) := by
  refine Eq.trans (b := match resolveBool? F c with
    | some true => validateCrossPlan next F pt t | some false => validateCrossPlan next F pe e
    | none => validateCrossPlan next (pushFacts (pInfo c).tf F) pt t &&
        validateCrossPlan next (pushFacts (pInfo c).ff F) pe e) (by delta validateCrossPlan; rfl)
    (by cases resolveBool? F c with | none => rfl | some bv => cases bv <;> rfl)

public theorem validateCrossPlan_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (tryInl : Bool) (j : CrossLabel V L rs ts)
    (args : Tup (Arg (PVal (CTOptV V))) ts) :
    validateCrossPlan next F (.jump tryInl) (.jump j args) =
      let rargs := resolveBoolArgs F args
      Bool.casesOn tryInl
        (j.target.baseD ≤ next && factsImpliedAtJump j.target.baseD F rargs j.target.reqFacts)
        (Option.casesOn (j.inline? F next (toPVals rargs))
          (j.target.baseD ≤ next && factsImpliedAtJump j.target.baseD F rargs j.target.reqFacts)
          (fun _ => true)) := by
  cases tryInl with
  | false => rfl
  | true =>
    refine Eq.trans (b := let rargs := resolveBoolArgs F args
      match j.inline? F next (toPVals rargs) with
      | some _ => true
      | none => j.target.baseD ≤ next &&
          factsImpliedAtJump j.target.baseD F rargs j.target.reqFacts)
      (by delta validateCrossPlan; rfl) ?_
    dsimp only; cases j.inline? F next (toPVals (resolveBoolArgs F args)) <;> rfl

public theorem validateCrossPlan_group {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} (next : Nat) (F : List BoolFact)
    (blkFacts : List (List BoolFact)) (blkInl : List Bool) (pbs : CrossPlanB) (pk : CrossPlan)
    (b : Tup (CrossLabel V L rs) sig → Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig)
    (k : Tup (CrossLabel V L rs) sig → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.group blkFacts blkInl pbs pk) (.group b k) =
      ((blkFacts.length == sig.length) &&
        (blkInl.length == sig.length) &&
        blkFactsScoped next sig blkFacts &&
        (let lsNo := buildCrossValidTargets next blkFacts sig
         let lsBody := attachCrossInlines blkInl (b lsNo) lsNo
         validateCrossPlanB next blkFacts pbs (b lsBody) &&
         validateCrossPlan next F pk (k lsBody))) := rfl

public theorem rewriteCrossPlan_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => rewriteCrossPlan next F pk (k res))
        (fun op' wrap =>
          Option.casesOn (toRealOp? op') .hlt fun rop' =>
            .let_ rop' fun xs =>
              rewriteCrossPlan (next + ts.length) F pk (k (wrap (toOptTup xs)))) := by
  refine Eq.trans (b := match pcStep op F next with
    | .elim res => rewriteCrossPlan next F pk (k res)
    | .emit op' wrap => match toRealOp? op' with
      | some rop' => .let_ rop' fun xs =>
          rewriteCrossPlan (next + ts.length) F pk (k (wrap (toOptTup xs)))
      | none => .hlt) (by delta rewriteCrossPlan; rfl) ?_
  cases pcStep op F next with
  | elim _ => rfl | emit op' _ => dsimp only; cases toRealOp? op' <;> rfl

public theorem rewriteCrossPlan_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (t : Ty)
    (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.load t a k) =
      Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
        .load t ra fun v => rewriteCrossPlan (next + 1) F pk (k (PVal.fresh t (some v) next)) := by
  refine Eq.trans (b := match toRealArg? (pOut a) with
    | some ra => Expr.load t ra fun v =>
        rewriteCrossPlan (next + 1) F pk (k (PVal.fresh t (some v) next))
    | none => Expr.hlt) (by delta rewriteCrossPlan; rfl) (by cases toRealArg? (pOut a) <;> rfl)

public theorem rewriteCrossPlan_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.store v a k) =
      Option.casesOn (toRealArg? (pOut v)) .hlt fun rv =>
        Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
          .store rv ra (rewriteCrossPlan next F pk k) := by
  refine Eq.trans (b := match toRealArg? (pOut v), toRealArg? (pOut a) with
    | some rv, some ra => Expr.store rv ra (rewriteCrossPlan next F pk k) | _, _ => Expr.hlt)
    (by delta rewriteCrossPlan; rfl)
    (by cases toRealArg? (pOut v) <;> cases toRealArg? (pOut a) <;> rfl)

public theorem rewriteCrossPlan_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.call f (hint := hint) args k) =
      Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
        .call f (hint := hint) rargs fun xs =>
          rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next)) := by
  refine Eq.trans (b := match toRealArgs? (tupPOut args) with
    | some rargs => Expr.call f (hint := hint) rargs fun xs =>
        rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next))
    | none => Expr.hlt) (by delta rewriteCrossPlan; rfl)
    (by cases toRealArgs? (tupPOut args) <;> rfl)

public theorem rewriteCrossPlan_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.callTable tbl idx args k) =
      Option.casesOn (toRealArg? (pOut idx)) .hlt fun ridx =>
        Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
          .callTable tbl ridx rargs fun xs =>
            rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next)) := by
  refine Eq.trans (b := match toRealArg? (pOut idx), toRealArgs? (tupPOut args) with
    | some ridx, some rargs => Expr.callTable tbl ridx rargs fun xs =>
        rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next))
    | _, _ => Expr.hlt) (by delta rewriteCrossPlan; rfl)
    (by cases toRealArg? (pOut idx) <;> cases toRealArgs? (tupPOut args) <;> rfl)

public theorem rewriteCrossPlan_callInd {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (pk : CrossPlan)
    (fn : Arg (PVal (CTOptV V)) i64) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.callInd fn args k) =
      Option.casesOn (toRealArg? (pOut fn)) .hlt fun rfn =>
        Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
          .callInd rfn rargs fun xs =>
            rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next)) := by
  refine Eq.trans (b := match toRealArg? (pOut fn), toRealArgs? (tupPOut args) with
    | some rfn, some rargs => Expr.callInd rfn rargs fun xs =>
        rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next))
    | _, _ => Expr.hlt) (by delta rewriteCrossPlan; rfl)
    (by cases toRealArg? (pOut fn) <;> cases toRealArgs? (tupPOut args) <;> rfl)

public theorem rewriteCrossPlan_stackalloc {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pb pk : CrossPlan) (size align : Nat) {ts : List Ty}
    (body : PVal (CTOptV V) i64 → CrossLabel V L rs ts →
      Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node2 pb pk) (.stackalloc size align body k) =
      .stackalloc size align
        (fun p ret =>
          rewriteCrossPlan (next + 1) F pb
            (body (PVal.fresh i64 (some p) next) ⟨⟨some ret, next, []⟩, fun _ _ _ => none⟩))
        (fun xs => rewriteCrossPlan (next + ts.length) F pk (k (freshOptPVals ts xs next))) := rfl

public theorem rewriteCrossPlan_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pt pe : CrossPlan) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node2 pt pe) (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (Option.casesOn (toRealArg? (pOut c)) .hlt fun rc =>
          .jnz rc
            (rewriteCrossPlan next (pushFacts (pInfo c).tf F) pt t)
            (rewriteCrossPlan next (pushFacts (pInfo c).ff F) pe e))
        (fun bv => Bool.casesOn bv
          (rewriteCrossPlan next F pe e) (rewriteCrossPlan next F pt t)) := by
  refine Eq.trans (b := match resolveBool? F c with
    | some true => rewriteCrossPlan next F pt t | some false => rewriteCrossPlan next F pe e
    | none => match toRealArg? (pOut c) with
      | some rc => Expr.jnz rc (rewriteCrossPlan next (pushFacts (pInfo c).tf F) pt t)
          (rewriteCrossPlan next (pushFacts (pInfo c).ff F) pe e)
      | none => Expr.hlt) (by delta rewriteCrossPlan; rfl) ?_
  cases resolveBool? F c with
  | none => cases toRealArg? (pOut c) <;> rfl | some bv => cases bv <;> rfl

public theorem rewriteCrossPlan_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (tryInl : Bool) (j : CrossLabel V L rs ts)
    (args : Tup (Arg (PVal (CTOptV V))) ts) :
    rewriteCrossPlan next F (.jump tryInl) (.jump j args) =
      let rargs := resolveBoolArgs F args
      let fb : Expr V L rs :=
        Option.casesOn j.target.out .hlt fun jl =>
          Option.casesOn (tupPOutReal? rargs) .hlt fun ra => .jump jl ra
      Bool.casesOn tryInl fb
        (Option.casesOn (j.inline? F next (toPVals rargs)) fb fun e => e) := by
  cases tryInl with
  | false =>
    refine Eq.trans (b := let rargs := resolveBoolArgs F args
      match j.target.out, tupPOutReal? rargs with
      | some jl, some ra => Expr.jump jl ra | _, _ => Expr.hlt) (by delta rewriteCrossPlan; rfl) ?_
    dsimp only; cases j.target.out <;> cases tupPOutReal? (resolveBoolArgs F args) <;> rfl
  | true =>
    refine Eq.trans (b := let rargs := resolveBoolArgs F args
      match j.inline? F next (toPVals rargs) with
      | some e => e
      | none => match j.target.out, tupPOutReal? rargs with
        | some jl, some ra => Expr.jump jl ra | _, _ => Expr.hlt)
      (by delta rewriteCrossPlan; rfl) ?_
    dsimp only; cases j.inline? F next (toPVals (resolveBoolArgs F args)) with
    | some _ => rfl
    | none => cases j.target.out <;> cases tupPOutReal? (resolveBoolArgs F args) <;> rfl

public theorem rewriteCrossPlan_ret {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (vs : Tup (Arg (PVal (CTOptV V))) rs) :
    rewriteCrossPlan (L := L) next F .leaf (.ret vs) =
      Option.casesOn (tupPOutReal? (resolveBoolArgs F vs)) .hlt fun rvs => .ret rvs := by
  refine Eq.trans (b := match tupPOutReal? (resolveBoolArgs F vs) with
    | some rvs => Expr.ret rvs | none => Expr.hlt) (by delta rewriteCrossPlan; rfl)
    (by cases tupPOutReal? (resolveBoolArgs F vs) <;> rfl)

public theorem rewriteCrossPlan_exit {V : Ty → Type} {L : List Ty → Type} {rs as : List Ty}
    (next : Nat) (F : List BoolFact) (f : Sym) (args : Tup (Arg (PVal (CTOptV V))) as) :
    rewriteCrossPlan (L := L) (rs := rs) next F .leaf (.exit f args) =
      Option.casesOn (tupPOutReal? (resolveBoolArgs F args)) .hlt fun rargs => .exit f rargs := by
  refine Eq.trans (b := match tupPOutReal? (resolveBoolArgs F args) with
    | some rargs => Expr.exit f rargs | none => Expr.hlt) (by delta rewriteCrossPlan; rfl)
    (by cases tupPOutReal? (resolveBoolArgs F args) <;> rfl)

public theorem rewriteCrossPlan_group {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} {sig : List (List Ty)}
    (next : Nat) (F : List BoolFact) (blkFacts : List (List BoolFact))
    (blkInl : List Bool) (pbs : CrossPlanB) (pk : CrossPlan)
    (b : Tup (CrossLabel V L rs) sig → Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig)
    (k : Tup (CrossLabel V L rs) sig → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.group blkFacts blkInl pbs pk) (.group b k) =
      .group (fun Js =>
        let lsNo := buildCrossTargets next blkFacts Js
        let lsBody := attachCrossInlines blkInl (b lsNo) lsNo
        rewriteCrossPlanB next blkFacts pbs (b lsBody))
      (fun Js =>
        let lsNo := buildCrossTargets next blkFacts Js
        let lsBody := attachCrossInlines blkInl (b lsNo) lsNo
        rewriteCrossPlan next F pk (k lsBody)) := rfl

/-! ### Validator simulation (`validateCrossTail_eq`, `validateCrossPlan_eq`) -/

private theorem crossValidateLet_step {V₁ V₂ : Ty → Type} {ts : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {op₁ : Op (PVal (CTOptV V₁)) ts} {op₂ : Op (PVal (CTOptV V₂)) ts}
    (hop : OpRel G op₁ op₂) (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2)
    (next : Nat) (F : List BoolFact)
    {f₁ : Nat → Tup (PVal (CTOptV V₁)) ts → Bool}
    {f₂ : Nat → Tup (PVal (CTOptV V₂)) ts → Bool}
    (ih : ∀ r₁ r₂ n, (∀ p ∈ Tup.zip r₁ r₂ ++ G, PValShapeEq p.2.1 p.2.2) → f₁ n r₁ = f₂ n r₂) :
    (PCStep.casesOn (motive := fun _ => Bool) (pcStep op₁ F next) (fun res => f₁ next res)
        (fun _ wrap => f₁ (next + ts.length) (wrap (noneOptTup ts)))) =
      (PCStep.casesOn (motive := fun _ => Bool) (pcStep op₂ F next) (fun res => f₂ next res)
        (fun _ wrap => f₂ (next + ts.length) (wrap (noneOptTup ts)))) := by
  rcases hop with ⟨code, hargs⟩
  have hrel := pcStep_rel (pRelG_of_shape hG) F next code hargs
  dsimp only [pcStep]
  generalize pcStepAux code _ F next = st₁ at hrel ⊢
  generalize pcStepAux code _ F next = st₂ at hrel ⊢
  cases hrel with
  | elim hr => exact ih _ _ next (PValShapeEq.append_tup hG (pRelG_shape_trel hr))
  | emit _ hw =>
    exact ih _ _ (next + ts.length) (PValShapeEq.append_tup hG (pRelG_shape_trel (hw _ _)))

private theorem crossValidateJnz_step {V₁ V₂ : Ty → Type}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {c₁ : Arg (PVal (CTOptV V₁)) .bool} {c₂ : Arg (PVal (CTOptV V₂)) .bool}
    (hc : ArgRel G .bool c₁ c₂) (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) (F : List BoolFact)
    {ft₁ fe₁ ft₂ fe₂ : List BoolFact → Bool}
    (ht : ∀ F', ft₁ F' = ft₂ F') (he : ∀ F', fe₁ F' = fe₂ F') :
    (Option.casesOn (motive := fun _ => Bool) (resolveBool? F c₁)
        (ft₁ (pushFacts (pInfo c₁).tf F) && fe₁ (pushFacts (pInfo c₁).ff F))
        (fun bv => Bool.casesOn (motive := fun _ => Bool) bv (fe₁ F) (ft₁ F))) =
      (Option.casesOn (motive := fun _ => Bool) (resolveBool? F c₂)
        (ft₂ (pushFacts (pInfo c₂).tf F) && fe₂ (pushFacts (pInfo c₂).ff F))
        (fun bv => Bool.casesOn (motive := fun _ => Bool) bv (fe₂ F) (ft₂ F))) := by
  have hpr := pRelG_of_shape hG
  rw [pRelArg_resolveBool?_eq hpr F hc]
  cases resolveBool? F c₂ with
  | none => dsimp only; rw [(argRel_pRel hpr hc).2, ht _, he _]
  | some bv => cases bv with | false => exact he F | true => exact ht F

private theorem validateCrossTail_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs} (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ G, PValShapeEq p.2.1 p.2.2) → CrossLabelShape D →
    ∀ next F, validateCrossTail next F e₁ = validateCrossTail next F e₂ := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro hG hD next F; rw [validateCrossTail_let, validateCrossTail_let]
    exact crossValidateLet_step hop hG next F fun _ _ n hG' => ih _ _ hG' hD n F
  | roAddr _ _ ih | fnAddr _ _ ih =>
    intro hG hD next F
    exact ih _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne i64 _ _ next)) hD (next + 1) F
  | load t _ _ ih =>
    intro hG hD next F
    exact ih _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne t _ _ next)) hD (next + 1) F
  | store _ _ _ ih => intro hG hD next F; exact ih hG hD next F
  | call _ _ _ ih | callTable _ _ _ _ ih | callInd _ _ _ ih =>
    intro hG hD next F
    exact ih _ _ (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup _) (noneOptTup _) next))
      hD (next + _) F
  | stackalloc _ _ _ _ _ _ | ret _ | exit _ _ | hlt | group _ _ _ _ => intro _ _ _ _; rfl
  | jnz hc _ _ iht ihe =>
    intro hG hD next F; rw [validateCrossTail_jnz, validateCrossTail_jnz]
    exact crossValidateJnz_step hc hG F (fun F' => iht hG hD next F') (fun F' => ihe hG hD next F')
  | jump hj hargs =>
    intro hG hD next F; obtain ⟨hb, hr⟩ := hD _ hj; dsimp only at hb hr
    rw [validateCrossTail_jump, validateCrossTail_jump, hb, hr,
      factsImpliedAtJump_shape_eq _ F (trel_toPVals_resolveBoolArgs_shape hG F hargs)]

private theorem validateCrossTailB_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} {sig : List (List Ty)}
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig}
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig}
    (hwfB : WfB G D bs₁ bs₂) (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) (hD : CrossLabelShape D)
    (next : Nat) (F : List BoolFact) :
    validateCrossTailB next F bs₁ = validateCrossTailB next F bs₂ := by
  induction sig with
  | nil => cases bs₁; cases bs₂; rfl
  | cons ts _ ih =>
    cases bs₁; cases bs₂; obtain ⟨hb, hbs⟩ := hwfB.cons_inv; dsimp only [validateCrossTailB]
    rw [validateCrossTail_eq (hb (freshPVals ts (noneOptTup ts) next)
        (freshPVals ts (noneOptTup ts) next))
        (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup ts) (noneOptTup ts) next))
        hD (next + ts.length) F, ih hbs]

private theorem validateCrossInlineHead_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (fuel next : Nat) (F : List BoolFact) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossInlineHead (fuel + 1) next F (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => validateCrossInlineHead fuel next F (k res))
        (fun _ wrap => validateCrossInlineHead fuel (next + ts.length) F
          (k (wrap (noneOptTup ts)))) := by
  refine Eq.trans (b := match pcStep op F next with
    | .elim res => validateCrossInlineHead fuel next F (k res)
    | .emit _ wrap => validateCrossInlineHead fuel (next + ts.length) F (k (wrap (noneOptTup ts))))
    (by delta validateCrossInlineHead; rfl) (by cases pcStep op F next <;> rfl)

public theorem validateCrossInlineHead_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (fuel : Nat) :
    ∀ {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
      {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
      {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
      {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs},
    Wf G D e₁ e₂ → (∀ p ∈ G, PValShapeEq p.2.1 p.2.2) → CrossLabelShape D →
    ∀ next F, validateCrossInlineHead fuel next F e₁ = validateCrossInlineHead fuel next F e₂ := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro G D _ _ hwf hG hD next F
    cases hwf with
    | let_ hop hk =>
      rw [validateCrossInlineHead_let, validateCrossInlineHead_let]
      exact crossValidateLet_step hop hG next F fun _ _ n hG' => ih (hk _ _) hG' hD n F
    | @group _ _ innerSig _ _ _ _ hb hk =>
      have hD' : CrossLabelShape
          (Tup.zip (plainCrossLabelsNone (V := V₁) (L := L₁) (rs := rs) next innerSig)
            (plainCrossLabelsNone (V := V₂) (L := L₂) (rs := rs) next innerSig) ++ D) :=
        (CrossLabelShape.plainNone next innerSig).append hD
      exact congr (congrArg (· && ·) (validateCrossTailB_eq (hb _ _) hG hD' next F))
        (ih (hk _ _) hG hD' next F)
    | jnz hc ht he =>
      show (match resolveBool? F _ with
        | some true => validateCrossTail next F _ | some false => validateCrossTail next F _
        | none => false) = (match resolveBool? F _ with
        | some true => validateCrossTail next F _ | some false => validateCrossTail next F _
        | none => false)
      rw [pRelArg_resolveBool?_eq (pRelG_of_shape hG) F hc]
      cases resolveBool? F _ with
      | none => rfl
      | some b => cases b with
        | true => exact validateCrossTail_eq ht hG hD next F
        | false => exact validateCrossTail_eq he hG hD next F
    | _ => rfl

/-- Label relation sufficient for `validateCrossPlan` equivalence. -/
@[expose] public def CrossLabelSim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)) : Prop :=
  CrossLabelShape D ∧
  ∀ q ∈ D, ∀ F next (a₁ : Tup (PVal (CTOptV V₁)) q.1) (a₂ : Tup (PVal (CTOptV V₂)) q.1),
    TRel (fun _ => PValShapeEq) a₁ a₂ →
    (q.2.1.inline? F next a₁).isSome = (q.2.2.inline? F next a₂).isSome

public theorem CrossLabelSim.append {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {D₁ D₂ : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (h₁ : CrossLabelSim D₁) (h₂ : CrossLabelSim D₂) : CrossLabelSim (D₁ ++ D₂) :=
  ⟨h₁.1.append h₂.1, fun q hq => (List.mem_append.1 hq).elim (h₁.2 q) (h₂.2 q)⟩

private theorem buildCrossValidTargets_sim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (next : Nat) (bfs : List (List BoolFact)) (sig : List (List Ty)) :
    CrossLabelSim (Tup.zip (buildCrossValidTargets (V := V₁) (L := L₁) (rs := rs) next bfs sig)
      (buildCrossValidTargets (V := V₂) (L := L₂) (rs := rs) next bfs sig)) := by
  induction sig generalizing bfs with
  | nil => exact And.intro (fun _ hq => by cases hq) (fun _ hq => by cases hq)
  | cons _ sig ih =>
    have hrec := ih bfs.tail
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨rfl, rfl⟩; exact hrec.1 q hq'
    · rcases List.mem_cons.mp hq with rfl | hq'; exact fun _ _ _ _ _ => rfl; exact hrec.2 q hq'

public theorem buildCrossValidTargets_targets_sim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (next : Nat) (bfs : List (List BoolFact))
    {sig : List (List Ty)} (Js : Tup L₂ sig) :
    CrossLabelSim (Tup.zip (buildCrossValidTargets (V := V₁) (L := L₁) (rs := rs) next bfs sig)
      (buildCrossTargets (V := V₂) (rs := rs) next bfs Js)) := by
  induction sig generalizing bfs with
  | nil => cases Js; exact And.intro (fun _ hq => by cases hq) (fun _ hq => by cases hq)
  | cons _ _ ih =>
    rcases Js with ⟨_, Js⟩; have hrec := ih bfs.tail Js
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨rfl, rfl⟩; exact hrec.1 q hq'
    · rcases List.mem_cons.mp hq with rfl | hq'; exact fun _ _ _ _ _ => rfl; exact hrec.2 q hq'

public theorem attachCrossInlines_sim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) (hD : CrossLabelShape D)
    (blkInl : List Bool) {sig : List (List Ty)}
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig}
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig}
    (hwfB : WfB G D bs₁ bs₂)
    (ls₁ : Tup (CrossLabel V₁ L₁ rs) sig) (ls₂ : Tup (CrossLabel V₂ L₂ rs) sig)
    (hls : CrossLabelSim (Tup.zip ls₁ ls₂)) :
    CrossLabelSim (Tup.zip (attachCrossInlines blkInl bs₁ ls₁)
      (attachCrossInlines blkInl bs₂ ls₂)) := by
  induction sig generalizing blkInl with
  | nil =>
    cases bs₁; cases bs₂; cases ls₁; cases ls₂
    exact And.intro (fun _ hq => by cases hq) (fun _ hq => by cases hq)
  | cons _ _ ih =>
    cases bs₁ with | cons b₁ bs₁ =>
    cases bs₂ with | cons b₂ bs₂ =>
    obtain ⟨hb, hbs⟩ := hwfB.cons_inv
    rcases ls₁ with ⟨l₁, ls₁⟩; rcases ls₂ with ⟨l₂, ls₂⟩
    have hls' : CrossLabelSim (Tup.zip ls₁ ls₂) :=
      ⟨fun q hq => hls.1 q (.tail _ hq), fun q hq => hls.2 q (.tail _ hq)⟩
    cases blkInl with
    | nil =>
      have hrec := ih [] hbs ls₁ ls₂ hls'
      exact ⟨fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hls.1 _ List.mem_cons_self)
          (hrec.1 q),
        fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hls.2 _ List.mem_cons_self)
          (hrec.2 q)⟩
    | cons inl inls =>
      have hrec := ih inls hbs ls₁ ls₂ hls'
      refine ⟨fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ by
            cases inl <;> dsimp only [attachCrossInlines, tryMakeCrossInline] <;>
              exact hls.1 _ List.mem_cons_self) (hrec.1 q),
        fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ ?_) (hrec.2 q)⟩
      intro F next a₁ a₂ ha
      cases inl with
      | false => exact hls.2 _ List.mem_cons_self F next a₁ a₂ ha
      | true =>
        have heq := validateCrossInlineHead_eq 16 (hb a₁ a₂)
          (PValShapeEq.append_tup hG ha) hD next (F.filter (boolFactScoped next))
        change ((tryMakeCrossInline true b₁ l₁).inline? F next a₁).isSome =
          ((tryMakeCrossInline true b₂ l₂).inline? F next a₂).isSome
        dsimp only [tryMakeCrossInline]
        rw [Bool.not_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        dsimp only; rw [heq]
        cases validateCrossInlineHead 16 next (F.filter (boolFactScoped next)) (b₂ a₂) <;> rfl

private theorem validateCrossPlanB_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) (pbs : CrossPlanB) {sig : List (List Ty)}
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig}
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig}
    (h : ∀ {ts} (i : Member ts sig) pb fs (a₁ : Tup (PVal (CTOptV V₁)) ts)
        (a₂ : Tup (PVal (CTOptV V₂)) ts),
      TRel (fun _ => PValShapeEq) a₁ a₂ →
      validateCrossPlan (next + ts.length) fs pb (bs₁.get i a₁) =
        validateCrossPlan (next + ts.length) fs pb (bs₂.get i a₂)) :
    validateCrossPlanB next bfs pbs bs₁ = validateCrossPlanB next bfs pbs bs₂ := by
  induction sig generalizing bfs pbs with
  | nil => cases bs₁; cases bs₂; cases pbs <;> rfl
  | cons _ _ ih =>
    cases bs₁ with | cons b₁ bs₁ =>
    cases bs₂ with | cons b₂ bs₂ =>
    cases pbs with
    | nil => rfl
    | cons pb pbs =>
      rw [validateCrossPlanB_cons, validateCrossPlanB_cons]
      have h1 : validateCrossPlan _ (bfs.headD []) pb (b₁ (freshPVals _ (noneOptTup _) next)) =
          validateCrossPlan _ (bfs.headD []) pb (b₂ (freshPVals _ (noneOptTup _) next)) :=
        h .here pb (bfs.headD []) _ _ (freshPVals_shape (noneOptTup _) (noneOptTup _) next)
      rw [h1, ih bfs.tail pbs fun i => h (.there i)]

public theorem validateCrossPlan_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs} (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ G, PValShapeEq p.2.1 p.2.2) → CrossLabelSim D →
    ∀ next F plan, validateCrossPlan next F plan e₁ = validateCrossPlan next F plan e₂ := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro hG hD next F plan; cases plan with
    | node1 pk =>
      rw [validateCrossPlan_let, validateCrossPlan_let]
      exact crossValidateLet_step hop hG next F fun _ _ n hG' => ih _ _ hG' hD n F pk
    | _ => rfl
  | roAddr _ _ ih | fnAddr _ _ ih =>
    intro hG hD next F plan; cases plan with
    | node1 pk =>
      exact ih _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne i64 _ _ next)) hD (next + 1) F pk
    | _ => rfl
  | load t _ _ ih =>
    intro hG hD next F plan; cases plan with
    | node1 pk =>
      exact ih _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne t _ _ next)) hD (next + 1) F pk
    | _ => rfl
  | store _ _ _ ih =>
    intro hG hD next F plan; cases plan with | node1 pk => exact ih hG hD next F pk | _ => rfl
  | call _ _ _ ih | callTable _ _ _ _ ih | callInd _ _ _ ih =>
    intro hG hD next F plan; cases plan with
    | node1 pk =>
      exact ih _ _ (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup _) (noneOptTup _) next))
        hD (next + _) F pk
    | _ => rfl
  | @stackalloc _ _ _ _ ts _ _ _ _ _ _ ihb ihk =>
    intro hG hD next F plan; cases plan with
    | node2 pb pk =>
      have hDb : CrossLabelSim
          ([⟨ts, (⟨⟨none, next, []⟩, fun _ _ _ => none⟩ : CrossLabel V₁ L₁ rs ts),
            (⟨⟨none, next, []⟩, fun _ _ _ => none⟩ : CrossLabel V₂ L₂ rs ts)⟩] :
            Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)) :=
        ⟨(fun q hq => by rcases List.mem_singleton.1 hq with rfl; exact ⟨rfl, rfl⟩),
         (fun q hq _ _ _ _ _ => by rcases List.mem_singleton.1 hq with rfl; rfl)⟩
      rw [validateCrossPlan_stackalloc, validateCrossPlan_stackalloc,
        ihb _ _ _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne i64 _ _ next)) hDb (next + 1)
          F pb,
        ihk _ _ (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup _) (noneOptTup _) next))
          hD (next + _) F pk]
    | _ => rfl
  | jnz hc _ _ iht ihe =>
    intro hG hD next F plan; cases plan with
    | node2 pt pe =>
      rw [validateCrossPlan_jnz, validateCrossPlan_jnz]
      exact crossValidateJnz_step hc hG F
        (fun F' => iht hG hD next F' pt) (fun F' => ihe hG hD next F' pe)
    | _ => rfl
  | jump hj hargs =>
    intro hG hD next F plan; cases plan with
    | jump tryInl =>
      obtain ⟨hb, hr⟩ := hD.1 _ hj; have hsh := trel_toPVals_resolveBoolArgs_shape hG F hargs
      rw [validateCrossPlan_jump, validateCrossPlan_jump]; dsimp only
      rw [hb, hr, factsImpliedAtJump_shape_eq _ F hsh]
      cases tryInl with
      | false => rfl
      | true =>
        dsimp only; have his := hD.2 _ hj F next _ _ hsh
        cases h1 : (_ : CrossLabel V₁ L₁ rs _).inline? _ _ _ <;>
          cases h2 : (_ : CrossLabel V₂ L₂ rs _).inline? _ _ _ <;>
          rw [h1] at his <;> rw [h2] at his <;> first | rfl | exact False.elim (by cases his)
    | _ => rfl
  | ret _ | exit _ _ | hlt => intro _ _ _ _ plan; cases plan <;> rfl
  | @group G D sig b₁ b₂ k₁ k₂ hb _ ihb ihk =>
    intro hG hD next F plan; cases plan with
    | group blkFacts blkInl pbs pk =>
      rw [validateCrossPlan_group, validateCrossPlan_group]; dsimp only
      have hNoSim := buildCrossValidTargets_sim (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂)
        (rs := rs) next blkFacts sig
      have hD' :=
        (attachCrossInlines_sim hG (hNoSim.1.append hD.1) blkInl (hb _ _) _ _ hNoSim).append hD
      rw [validateCrossPlanB_eq next blkFacts pbs (fun i pb fs a₁ a₂ ha =>
          ihb _ _ i a₁ a₂ (PValShapeEq.append_tup hG ha) hD' (next + _) fs pb),
        ihk _ _ hG hD' next F pk]
    | _ => rfl

public theorem freshOptPVals_shape {V₁ V₂ : Ty → Type} {ts : List Ty}
    (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (next : Nat) :
    ∀ p ∈ Tup.zip (freshOptPVals ts xs₁ next) (freshOptPVals ts xs₂ next),
      PValShapeEq p.2.1 p.2.2 := by
  have h0 := PValShapeEq.append_tup (G := []) (CtxPred.nil _)
    (freshPVals_shape (toOptTup xs₁) (toOptTup xs₂) next)
  rwa [List.append_nil] at h0

/-! ### Part 3c: Relational well-formedness (`*_wf`) -/

public theorem tupPOutReal?_eq_toRealArgs?_tupPOut {V : Ty → Type} {ts : List Ty}
    (a : Tup (Arg (PVal (CTOptV V))) ts) :
    tupPOutReal? a = toRealArgs? (tupPOut a) := by
  induction ts with
  | nil => cases a; rfl
  | cons _ _ ih =>
    rcases a with ⟨x, xs⟩
    dsimp only [tupPOutReal?, tupPOut, tupMapArg, toRealArgs?]; rw [ih xs]

section PrivateCrossWf
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}

/-- Value relation on `PVal (CTOptV V)` disallowing `.var none`. -/
private def OptPRelVal (G' : Ctx V₁ V₂) {t : Ty}
    (a₁ : PVal (CTOptV V₁) t) (a₂ : PVal (CTOptV V₂) t) : Prop :=
  OptArgRel G' t a₁.out a₂.out ∧ a₁.info = a₂.info

/-- Context invariant for `OptPRelVal`. -/
private def OptPRelG (G' : Ctx V₁ V₂) (G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))) : Prop :=
  ∀ p ∈ G, OptPRelVal G' p.2.1 p.2.2

/-- Lift a real context `G' : Ctx V₁ V₂` to `Ctx (CTOptV V₁) (CTOptV V₂)`. -/
private noncomputable def liftOptCtx (G' : Ctx V₁ V₂) : Ctx (CTOptV V₁) (CTOptV V₂) :=
  G'.map fun p => ⟨p.1, some p.2.1, some p.2.2⟩

private theorem argRel_liftOptCtx_iff {G' : Ctx V₁ V₂} {t : Ty}
    {a₁ : Arg (CTOptV V₁) t} {a₂ : Arg (CTOptV V₂) t} :
    ArgRel (liftOptCtx G') t a₁ a₂ ↔ OptArgRel G' t a₁ a₂ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | var hm => rcases List.mem_map.1 hm with ⟨⟨_, _, _⟩, hm', heq⟩; cases heq; exact .var hm'
    | imm c => exact .imm c
  · cases h with
    | var hm => exact .var (List.mem_map.2 ⟨⟨_, _, _⟩, hm, rfl⟩)
    | imm c => exact .imm c

private theorem pRelG_of_opt {G' : Ctx V₁ V₂} {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    (hG : OptPRelG G' G) : PRelG (liftOptCtx G') G := fun p hp =>
  ⟨argRel_liftOptCtx_iff.2 (hG p hp).1, (hG p hp).2⟩

private theorem liftOptCtx_append_tup (G' : Ctx V₁ V₂) {ts : List Ty}
    (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) :
    liftOptCtx (Tup.zip xs₁ xs₂ ++ G') =
      Tup.zip (toOptTup xs₁) (toOptTup xs₂) ++ liftOptCtx G' := by
  induction ts with
  | nil => cases xs₁; cases xs₂; rfl
  | cons _ _ ih =>
    rcases xs₁ with ⟨_, xs₁⟩; rcases xs₂ with ⟨_, xs₂⟩; exact congrArg (_ :: ·) (ih xs₁ xs₂)

private theorem optPRelVal_of_lift {G' : Ctx V₁ V₂} {t : Ty}
    {a₁ : PVal (CTOptV V₁) t} {a₂ : PVal (CTOptV V₂) t} (h : PRelVal (liftOptCtx G') a₁ a₂) :
    OptPRelVal G' a₁ a₂ := ⟨argRel_liftOptCtx_iff.1 h.1, h.2⟩

private theorem optPRelG_of_trel_lift {G' : Ctx V₁ V₂} {ts : List Ty}
    {r₁ : Tup (PVal (CTOptV V₁)) ts} {r₂ : Tup (PVal (CTOptV V₂)) ts}
    (h : TRel (fun _ => PRelVal (liftOptCtx G')) r₁ r₂) : TRel (fun _ => OptPRelVal G') r₁ r₂ :=
  TRel.mono (fun _ _ _ hp => optPRelVal_of_lift hp) h

private theorem OptPRelG.weaken {G₁ G₂ : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G₁ G)
    (hsub : ∀ p ∈ G₁, p ∈ G₂) : OptPRelG G₂ G :=
  fun p hp => ⟨(hG p hp).1.weaken hsub, (hG p hp).2⟩

private theorem OptPRelG.cons {G' : Ctx V₁ V₂} {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    (hG : OptPRelG G' G) {t : Ty} {a₁ : PVal (CTOptV V₁) t} {a₂ : PVal (CTOptV V₂) t}
    (ha : OptPRelVal G' a₁ a₂) : OptPRelG G' (⟨t, a₁, a₂⟩ :: G) :=
  CtxPred.cons (P := fun _ => OptPRelVal G') ha hG

private theorem OptPRelG.append_tup {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G) {ts : List Ty}
    {r₁ : Tup (PVal (CTOptV V₁)) ts} {r₂ : Tup (PVal (CTOptV V₂)) ts}
    (hT : TRel (fun _ => OptPRelVal G') r₁ r₂) : OptPRelG G' (Tup.zip r₁ r₂ ++ G) :=
  CtxPred.append_zip (P := fun _ => OptPRelVal G') hT hG

private theorem optPRelG_freshOne {G' : Ctx V₁ V₂} {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    (hG : OptPRelG G' G) (t : Ty) (v₁ : V₁ t) (v₂ : V₂ t) (next : Nat) :
    OptPRelG (⟨t, v₁, v₂⟩ :: G')
      (⟨t, PVal.fresh t (some v₁) next, PVal.fresh t (some v₂) next⟩ :: G) :=
  (hG.weaken (fun _ hq => List.mem_cons_of_mem _ hq)).cons
    ⟨by rw [fresh_out, fresh_out]; exact .var List.mem_cons_self, by cases t <;> rfl⟩

private theorem optPRelG_shape {G' : Ctx V₁ V₂} {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    (hG : OptPRelG G' G) : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2 := fun p hp =>
  PRelVal.shape ⟨argRel_liftOptCtx_iff.2 (hG p hp).1, (hG p hp).2⟩

private theorem trel_toRealArgs?_of_lift {G' : Ctx V₁ V₂} {ts : List Ty}
    {a₁ : Tup (Arg (CTOptV V₁)) ts} {a₂ : Tup (Arg (CTOptV V₂)) ts}
    (ha : TRel (ArgRel (liftOptCtx G')) a₁ a₂) :
    ∃ r₁ r₂, toRealArgs? a₁ = some r₁ ∧ toRealArgs? a₂ = some r₂ ∧ TRel (ArgRel G') r₁ r₂ :=
  trel_toRealArgs?_rel (TRel.mono (fun _ _ _ h => argRel_liftOptCtx_iff.1 h) ha)

private theorem toRealOp?_rel {G' : Ctx V₁ V₂} {ts : List Ty}
    {op₁ : Op (CTOptV V₁) ts} {op₂ : Op (CTOptV V₂) ts} (hop : OpRel (liftOptCtx G') op₁ op₂) :
    ∃ r₁ r₂, toRealOp? op₁ = some r₁ ∧ toRealOp? op₂ = some r₂ ∧ OpRel G' r₁ r₂ := by
  cases hop with
  | mk code hargs =>
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift hargs
    exact ⟨⟨code, r₁⟩, ⟨code, r₂⟩, by dsimp only [toRealOp?]; rw [hr₁]; rfl,
      by dsimp only [toRealOp?]; rw [hr₂]; rfl, .mk code hr⟩

private theorem trel_toPVals_resolveBoolArgs_opt {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G) (F : List BoolFact)
    {ts : List Ty} {a₁ : Tup (Arg (PVal (CTOptV V₁))) ts}
    {a₂ : Tup (Arg (PVal (CTOptV V₂))) ts} (has : TRel (ArgRel G) a₁ a₂) :
    TRel (fun _ => OptPRelVal G')
      (toPVals (resolveBoolArgs F a₁)) (toPVals (resolveBoolArgs F a₂)) := by
  induction has with
  | nil => exact .nil
  | @cons t _ _ _ _ _ ha _ ih =>
    cases t
    · exact .cons (optPRelVal_of_lift (argRel_resolveBoolArg_rel (pRelG_of_opt hG) F ha)) ih
    all_goals exact .cons (optPRelVal_of_lift (argRel_toPVal_rel (pRelG_of_opt hG) ha)) ih

private theorem optPRelG_freshOptPVals {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G)
    {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (next : Nat) :
    OptPRelG (Tup.zip xs₁ xs₂ ++ G')
      (Tup.zip (freshOptPVals ts xs₁ next) (freshOptPVals ts xs₂ next) ++ G) := by
  intro p hp
  have hp' := PRelG.freshPVals (pRelG_of_opt hG) (toOptTup xs₁) (toOptTup xs₂) next p hp
  rw [← liftOptCtx_append_tup G' xs₁ xs₂] at hp'
  exact optPRelVal_of_lift hp'

/-- Full relational invariant on `CrossLabel` for `Wf` preservation in `rewriteCross*`. -/
private def CrossLabelRel (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂) {ts : List Ty}
    (l₁ : CrossLabel V₁ L₁ rs ts) (l₂ : CrossLabel V₂ L₂ rs ts) : Prop :=
  l₁.target.baseD = l₂.target.baseD ∧ l₁.target.reqFacts = l₂.target.reqFacts ∧
  ORel (fun x₁ x₂ => ⟨ts, x₁, x₂⟩ ∈ D') l₁.target.out l₂.target.out ∧
  ∀ {G'' : Ctx V₁ V₂} {D'' : Ctx L₁ L₂},
    (∀ p ∈ G', p ∈ G'') → (∀ q ∈ D', q ∈ D'') →
    ∀ (F₀ : List BoolFact) (next₀ : Nat)
      (a₁ : Tup (PVal (CTOptV V₁)) ts) (a₂ : Tup (PVal (CTOptV V₂)) ts),
      TRel (fun _ => OptPRelVal G'') a₁ a₂ →
      ORel (Wf G'' D'') (l₁.inline? F₀ next₀ a₁) (l₂.inline? F₀ next₀ a₂)

private theorem CrossLabelRel.weaken {G₁ G₂ : Ctx V₁ V₂} {D₁ D₂ : Ctx L₁ L₂}
    (hG : ∀ p ∈ G₁, p ∈ G₂) (hD : ∀ q ∈ D₁, q ∈ D₂) {ts : List Ty}
    {l₁ : CrossLabel V₁ L₁ rs ts} {l₂ : CrossLabel V₂ L₂ rs ts}
    (h : CrossLabelRel G₁ D₁ l₁ l₂) : CrossLabelRel G₂ D₂ l₁ l₂ :=
  ⟨h.1, h.2.1,
    oRel_elim3 h.2.2.1 (fun h1 h2 => by rw [h1, h2]; trivial)
      (fun _ _ h1 h2 hm => by rw [h1, h2]; exact hD _ hm),
    fun hG' hD' => h.2.2.2 (fun _ hp => hG' _ (hG _ hp)) (fun _ hq => hD' _ (hD _ hq))⟩

private def CrossDRel (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂)
    (D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)) : Prop :=
  ∀ q ∈ D, CrossLabelRel G' D' q.2.1 q.2.2

private theorem CrossDRel.weaken {G₁ G₂ : Ctx V₁ V₂} {D₁ D₂ : Ctx L₁ L₂}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (hG : ∀ p ∈ G₁, p ∈ G₂) (hD : ∀ q ∈ D₁, q ∈ D₂) (h : CrossDRel G₁ D₁ D) :
    CrossDRel G₂ D₂ D := fun q hq => (h q hq).weaken hG hD

private theorem CrossDRel.append {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {H D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (hH : CrossDRel G' D' H) (hD : CrossDRel G' D' D) : CrossDRel G' D' (H ++ D) :=
  CtxPred.append (P := fun _ => CrossLabelRel G' D') hH hD

private theorem CrossDRel.shape {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (hD : CrossDRel G' D' D) : CrossLabelShape D := fun q hq => ⟨(hD q hq).1, (hD q hq).2.1⟩

private theorem plainCrossLabelsSome_rel {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (next : Nat)
    {sig : List (List Ty)} (Js₁ : Tup L₁ sig) (Js₂ : Tup L₂ sig)
    (hJs : ∀ q ∈ Tup.zip Js₁ Js₂, q ∈ D') :
    CrossDRel G' D' (Tup.zip (plainCrossLabelsSome (V := V₁) (rs := rs) next Js₁)
      (plainCrossLabelsSome (V := V₂) (rs := rs) next Js₂)) := by
  induction sig with
  | nil => cases Js₁; cases Js₂; intro _ hq; nomatch hq
  | cons _ _ ih =>
    rcases Js₁ with ⟨_, Js₁⟩; rcases Js₂ with ⟨_, Js₂⟩
    exact CtxPred.cons (P := fun _ => CrossLabelRel G' D')
      ⟨rfl, rfl, hJs _ List.mem_cons_self, fun _ _ _ _ _ _ _ => trivial⟩
      (ih Js₁ Js₂ fun _ hm => hJs _ (.tail _ hm))

private theorem buildCrossTargets_rel {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (next : Nat)
    (bfs : List (List BoolFact)) {sig : List (List Ty)} (Js₁ : Tup L₁ sig) (Js₂ : Tup L₂ sig)
    (hJs : ∀ q ∈ Tup.zip Js₁ Js₂, q ∈ D') :
    CrossDRel G' D' (Tup.zip (buildCrossTargets (V := V₁) (rs := rs) next bfs Js₁)
      (buildCrossTargets (V := V₂) (rs := rs) next bfs Js₂)) := by
  induction sig generalizing bfs with
  | nil => cases Js₁; cases Js₂; intro _ hq; nomatch hq
  | cons _ _ ih =>
    rcases Js₁ with ⟨_, Js₁⟩; rcases Js₂ with ⟨_, Js₂⟩
    exact CtxPred.cons (P := fun _ => CrossLabelRel G' D')
      ⟨rfl, rfl, hJs _ List.mem_cons_self, fun _ _ _ _ _ _ _ => trivial⟩
      (ih bfs.tail Js₁ Js₂ fun _ hm => hJs _ (.tail _ hm))

/-! #### Shared `rewriteCross*` WF step helpers -/

private theorem crossLet_wf_step {ts : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {op₁ : Op (PVal (CTOptV V₁)) ts} {op₂ : Op (PVal (CTOptV V₂)) ts}
    (hop : OpRel G op₁ op₂) (hG : OptPRelG G' G) (hD : CrossDRel G' D' D)
    (next : Nat) (F : List BoolFact)
    {f₁ : Nat → Tup (PVal (CTOptV V₁)) ts → Expr V₁ L₁ rs}
    {f₂ : Nat → Tup (PVal (CTOptV V₂)) ts → Expr V₂ L₂ rs}
    (ih : ∀ r₁ r₂ {G'' D''}, OptPRelG G'' (Tup.zip r₁ r₂ ++ G) → CrossDRel G'' D'' D →
      ∀ n, Wf G'' D'' (f₁ n r₁) (f₂ n r₂)) :
    Wf G' D'
      (PCStep.casesOn (pcStep op₁ F next) (fun res => f₁ next res)
        (fun op' wrap => Option.casesOn (toRealOp? op') .hlt fun rop' =>
          .let_ rop' fun xs => f₁ (next + ts.length) (wrap (toOptTup xs))))
      (PCStep.casesOn (pcStep op₂ F next) (fun res => f₂ next res)
        (fun op' wrap => Option.casesOn (toRealOp? op') .hlt fun rop' =>
          .let_ rop' fun xs => f₂ (next + ts.length) (wrap (toOptTup xs)))) := by
  rcases hop with ⟨code, hargs⟩
  have hrel := pcStep_rel (pRelG_of_opt hG) F next code hargs
  dsimp only [pcStep]
  generalize pcStepAux code _ F next = st₁ at hrel ⊢
  generalize pcStepAux code _ F next = st₂ at hrel ⊢
  cases hrel with
  | elim hr => exact ih _ _ (hG.append_tup (optPRelG_of_trel_lift hr)) hD next
  | emit hop' hw =>
    obtain ⟨ro₁, ro₂, hro₁, hro₂, hrop⟩ := toRealOp?_rel hop'
    dsimp only; rw [hro₁, hro₂]
    refine .let_ hrop fun xs₁ xs₂ => ?_
    have hw' := hw (toOptTup xs₁) (toOptTup xs₂); rw [← liftOptCtx_append_tup G' xs₁ xs₂] at hw'
    exact ih _ _
      ((hG.weaken fun _ hq => List.mem_append_right _ hq).append_tup (optPRelG_of_trel_lift hw'))
      (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq)) (next + ts.length)

private theorem crossLoad_wf_step {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (t : Ty) {a₁ : Arg (PVal (CTOptV V₁)) i64} {a₂ : Arg (PVal (CTOptV V₂)) i64}
    (ha : ArgRel G i64 a₁ a₂) (hG : OptPRelG G' G) (hD : CrossDRel G' D' D) (next : Nat)
    {f₁ : V₁ t → Expr V₁ L₁ rs} {f₂ : V₂ t → Expr V₂ L₂ rs}
    (ih : ∀ v₁ v₂, OptPRelG (⟨t, v₁, v₂⟩ :: G')
        (⟨t, PVal.fresh t (some v₁) next, PVal.fresh t (some v₂) next⟩ :: G) →
      CrossDRel (⟨t, v₁, v₂⟩ :: G') D' D → Wf (⟨t, v₁, v₂⟩ :: G') D' (f₁ v₁) (f₂ v₂)) :
    Wf G' D'
      (Option.casesOn (toRealArg? (pOut a₁)) .hlt fun ra => .load t ra f₁)
      (Option.casesOn (toRealArg? (pOut a₂)) .hlt fun ra => .load t ra f₂) := by
  obtain ⟨_, _, hr₁, hr₂, hr⟩ :=
    (argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) ha).1).toRealArg?
  rw [hr₁, hr₂]
  exact .load t hr fun v₁ v₂ => ih v₁ v₂ (optPRelG_freshOne hG t v₁ v₂ next)
    (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq))

private theorem crossStore_wf_step {t : Ty} {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {v₁ : Arg (PVal (CTOptV V₁)) t} {v₂ : Arg (PVal (CTOptV V₂)) t}
    {a₁ : Arg (PVal (CTOptV V₁)) i64} {a₂ : Arg (PVal (CTOptV V₂)) i64}
    (hv : ArgRel G t v₁ v₂) (ha : ArgRel G i64 a₁ a₂) (hG : OptPRelG G' G)
    {k₁ : Expr V₁ L₁ rs} {k₂ : Expr V₂ L₂ rs} (hk : Wf G' D' k₁ k₂) :
    Wf G' D'
      (Option.casesOn (toRealArg? (pOut v₁)) .hlt fun rv =>
        Option.casesOn (toRealArg? (pOut a₁)) .hlt fun ra => .store rv ra k₁)
      (Option.casesOn (toRealArg? (pOut v₂)) .hlt fun rv =>
        Option.casesOn (toRealArg? (pOut a₂)) .hlt fun ra => .store rv ra k₂) := by
  obtain ⟨_, _, hrv₁, hrv₂, hrv⟩ :=
    (argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) hv).1).toRealArg?
  obtain ⟨_, _, hra₁, hra₂, hra⟩ :=
    (argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) ha).1).toRealArg?
  rw [hrv₁, hrv₂, hra₁, hra₂]; exact .store hrv hra hk

private theorem crossCall_wf_step {as bs : List Ty} {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (f : Sym) (hint : InlineHint)
    {a₁ : Tup (Arg (PVal (CTOptV V₁))) as} {a₂ : Tup (Arg (PVal (CTOptV V₂))) as}
    (hargs : TRel (ArgRel G) a₁ a₂) (hG : OptPRelG G' G) (hD : CrossDRel G' D' D) (next : Nat)
    {k₁ : Tup V₁ bs → Expr V₁ L₁ rs} {k₂ : Tup V₂ bs → Expr V₂ L₂ rs}
    (ih : ∀ xs₁ xs₂,
      OptPRelG (Tup.zip xs₁ xs₂ ++ G')
        (Tup.zip (freshOptPVals bs xs₁ next) (freshOptPVals bs xs₂ next) ++ G) →
      CrossDRel (Tup.zip xs₁ xs₂ ++ G') D' D → Wf (Tup.zip xs₁ xs₂ ++ G') D' (k₁ xs₁) (k₂ xs₂)) :
    Wf G' D'
      (Option.casesOn (toRealArgs? (tupPOut a₁)) .hlt fun ra => .call f (hint := hint) ra k₁)
      (Option.casesOn (toRealArgs? (tupPOut a₂)) .hlt fun ra => .call f (hint := hint) ra k₂) := by
  obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift (trel_pOut_rel (pRelG_of_opt hG) hargs)
  rw [hr₁, hr₂]
  exact .call f hr fun xs₁ xs₂ => ih xs₁ xs₂ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
    (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))

private theorem crossCallTable_wf_step {as bs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (tbl : CallTable) {i₁ : Arg (PVal (CTOptV V₁)) i32} {i₂ : Arg (PVal (CTOptV V₂)) i32}
    {a₁ : Tup (Arg (PVal (CTOptV V₁))) as} {a₂ : Tup (Arg (PVal (CTOptV V₂))) as}
    (hidx : ArgRel G i32 i₁ i₂) (hargs : TRel (ArgRel G) a₁ a₂)
    (hG : OptPRelG G' G) (hD : CrossDRel G' D' D) (next : Nat)
    {k₁ : Tup V₁ bs → Expr V₁ L₁ rs} {k₂ : Tup V₂ bs → Expr V₂ L₂ rs}
    (ih : ∀ xs₁ xs₂,
      OptPRelG (Tup.zip xs₁ xs₂ ++ G')
        (Tup.zip (freshOptPVals bs xs₁ next) (freshOptPVals bs xs₂ next) ++ G) →
      CrossDRel (Tup.zip xs₁ xs₂ ++ G') D' D → Wf (Tup.zip xs₁ xs₂ ++ G') D' (k₁ xs₁) (k₂ xs₂)) :
    Wf G' D'
      (Option.casesOn (toRealArg? (pOut i₁)) .hlt fun ri =>
        Option.casesOn (toRealArgs? (tupPOut a₁)) .hlt fun ra => .callTable tbl ri ra k₁)
      (Option.casesOn (toRealArg? (pOut i₂)) .hlt fun ri =>
        Option.casesOn (toRealArgs? (tupPOut a₂)) .hlt fun ra => .callTable tbl ri ra k₂) := by
  have hpr := pRelG_of_opt hG
  obtain ⟨_, _, hi₁, hi₂, hi⟩ := (argRel_liftOptCtx_iff.1 (argRel_pRel hpr hidx).1).toRealArg?
  obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift (trel_pOut_rel hpr hargs)
  rw [hi₁, hi₂, hr₁, hr₂]
  exact .callTable tbl hi hr fun xs₁ xs₂ => ih xs₁ xs₂ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
    (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))

private theorem crossCallInd_wf_step {as bs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {fn₁ : Arg (PVal (CTOptV V₁)) i64} {fn₂ : Arg (PVal (CTOptV V₂)) i64}
    {a₁ : Tup (Arg (PVal (CTOptV V₁))) as} {a₂ : Tup (Arg (PVal (CTOptV V₂))) as}
    (hfn : ArgRel G i64 fn₁ fn₂) (hargs : TRel (ArgRel G) a₁ a₂)
    (hG : OptPRelG G' G) (hD : CrossDRel G' D' D) (next : Nat)
    {k₁ : Tup V₁ bs → Expr V₁ L₁ rs} {k₂ : Tup V₂ bs → Expr V₂ L₂ rs}
    (ih : ∀ xs₁ xs₂,
      OptPRelG (Tup.zip xs₁ xs₂ ++ G')
        (Tup.zip (freshOptPVals bs xs₁ next) (freshOptPVals bs xs₂ next) ++ G) →
      CrossDRel (Tup.zip xs₁ xs₂ ++ G') D' D → Wf (Tup.zip xs₁ xs₂ ++ G') D' (k₁ xs₁) (k₂ xs₂)) :
    Wf G' D'
      (Option.casesOn (toRealArg? (pOut fn₁)) .hlt fun rf =>
        Option.casesOn (toRealArgs? (tupPOut a₁)) .hlt fun ra => .callInd rf ra k₁)
      (Option.casesOn (toRealArg? (pOut fn₂)) .hlt fun rf =>
        Option.casesOn (toRealArgs? (tupPOut a₂)) .hlt fun ra => .callInd rf ra k₂) := by
  have hpr := pRelG_of_opt hG
  obtain ⟨_, _, hf₁, hf₂, hf⟩ := (argRel_liftOptCtx_iff.1 (argRel_pRel hpr hfn).1).toRealArg?
  obtain ⟨_, _, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift (trel_pOut_rel hpr hargs)
  rw [hf₁, hf₂, hr₁, hr₂]
  exact .callInd hf hr fun xs₁ xs₂ => ih xs₁ xs₂ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
    (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))

private theorem crossJnz_wf_step {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {c₁ : Arg (PVal (CTOptV V₁)) .bool} {c₂ : Arg (PVal (CTOptV V₂)) .bool}
    (hc : ArgRel G .bool c₁ c₂) (hG : OptPRelG G' G) (F : List BoolFact)
    {ft₁ fe₁ : List BoolFact → Expr V₁ L₁ rs} {ft₂ fe₂ : List BoolFact → Expr V₂ L₂ rs}
    (ht : ∀ F', Wf G' D' (ft₁ F') (ft₂ F')) (he : ∀ F', Wf G' D' (fe₁ F') (fe₂ F')) :
    Wf G' D'
      (Option.casesOn (resolveBool? F c₁)
        (Option.casesOn (toRealArg? (pOut c₁)) .hlt fun rc =>
          .jnz rc (ft₁ (pushFacts (pInfo c₁).tf F)) (fe₁ (pushFacts (pInfo c₁).ff F)))
        (fun bv => Bool.casesOn bv (fe₁ F) (ft₁ F)))
      (Option.casesOn (resolveBool? F c₂)
        (Option.casesOn (toRealArg? (pOut c₂)) .hlt fun rc =>
          .jnz rc (ft₂ (pushFacts (pInfo c₂).tf F)) (fe₂ (pushFacts (pInfo c₂).ff F)))
        (fun bv => Bool.casesOn bv (fe₂ F) (ft₂ F))) := by
  have hpr := pRelG_of_opt hG
  rw [pRelArg_resolveBool?_eq hpr F hc]
  cases resolveBool? F c₂ with
  | some bv => cases bv with | false => exact he F | true => exact ht F
  | none =>
    obtain ⟨_, _, hr₁, hr₂, hr⟩ := (argRel_liftOptCtx_iff.1 (argRel_pRel hpr hc).1).toRealArg?
    dsimp only; rw [hr₁, hr₂, (argRel_pRel hpr hc).2]
    exact .jnz hr (ht _) (he _)

private theorem crossJumpFb_wf_step {ts : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {o₁ : Option (L₁ ts)} {o₂ : Option (L₂ ts)} (hout : ORel (fun x₁ x₂ => ⟨ts, x₁, x₂⟩ ∈ D') o₁ o₂)
    {a₁ : Tup (Arg (PVal (CTOptV V₁))) ts} {a₂ : Tup (Arg (PVal (CTOptV V₂))) ts}
    (hargs : TRel (ArgRel G) a₁ a₂) (hG : OptPRelG G' G) (F : List BoolFact) :
    Wf G' D'
      (Option.casesOn o₁ (.hlt : Expr V₁ L₁ rs) fun jl =>
        Option.casesOn (tupPOutReal? (resolveBoolArgs F a₁)) .hlt fun ra => .jump jl ra)
      (Option.casesOn o₂ (.hlt : Expr V₂ L₂ rs) fun jl =>
        Option.casesOn (tupPOutReal? (resolveBoolArgs F a₂)) .hlt fun ra => .jump jl ra) := by
  obtain ⟨_, _, hr₁, hr₂, hr⟩ :=
    trel_toRealArgs?_of_lift (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hargs)
  rw [tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
  exact oRel_elim3 hout (fun h1 h2 => by rw [h1, h2]; exact .hlt)
    (fun _ _ h1 h2 hm => by rw [h1, h2]; exact .jump hm hr)

private theorem rewriteCrossTail_wf {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}, OptPRelG G' G → CrossDRel G' D' D →
    ∀ next F, Wf G' D' (rewriteCrossTail next F e₁) (rewriteCrossTail next F e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro G' D' hG hD next F; rw [rewriteCrossTail_let, rewriteCrossTail_let]
    exact crossLet_wf_step hop hG hD next F fun _ _ {_ _} hG' hD' n => ih _ _ hG' hD' n F
  | roAddr sym _ ih =>
    intro G' D' hG hD next F; exact .roAddr sym fun v₁ v₂ => ih _ _
      (optPRelG_freshOne hG i64 v₁ v₂ next)
      (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq)) (next + 1) F
  | fnAddr sym _ ih =>
    intro G' D' hG hD next F; exact .fnAddr sym fun v₁ v₂ => ih _ _
      (optPRelG_freshOne hG i64 v₁ v₂ next)
      (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq)) (next + 1) F
  | load t ha _ ih =>
    intro G' D' hG hD next F; rw [rewriteCrossTail_load, rewriteCrossTail_load]
    exact crossLoad_wf_step t ha hG hD next fun v₁ v₂ hG' hD' => ih (PVal.fresh t (some v₁) next)
      (PVal.fresh t (some v₂) next) hG' hD' (next + 1) F
  | store hv ha _ ih =>
    intro G' D' hG hD next F; rw [rewriteCrossTail_store, rewriteCrossTail_store]
    exact crossStore_wf_step hv ha hG (ih hG hD next F)
  | call f hargs _ ih =>
    intro G' D' hG hD next F; rw [rewriteCrossTail_call, rewriteCrossTail_call]
    exact crossCall_wf_step f _ hargs hG hD next fun xs₁ xs₂ hG' hD' =>
      ih (freshOptPVals _ xs₁ next) (freshOptPVals _ xs₂ next) hG' hD' (next + _) F
  | callTable tbl hidx hargs _ ih =>
    intro G' D' hG hD next F; rw [rewriteCrossTail_callTable, rewriteCrossTail_callTable]
    exact crossCallTable_wf_step tbl hidx hargs hG hD next fun xs₁ xs₂ hG' hD' =>
      ih (freshOptPVals _ xs₁ next) (freshOptPVals _ xs₂ next) hG' hD' (next + _) F
  | callInd hfn hargs _ ih =>
    intro G' D' hG hD next F; rw [rewriteCrossTail_callInd, rewriteCrossTail_callInd]
    exact crossCallInd_wf_step hfn hargs hG hD next fun xs₁ xs₂ hG' hD' =>
      ih (freshOptPVals _ xs₁ next) (freshOptPVals _ xs₂ next) hG' hD' (next + _) F
  | stackalloc _ _ _ _ _ _ | hlt | group _ _ _ _ => intro _ _ _ _ _ _; exact .hlt
  | jnz hc _ _ iht ihe =>
    intro G' D' hG hD next F; rw [rewriteCrossTail_jnz, rewriteCrossTail_jnz]
    exact crossJnz_wf_step hc hG F (fun F' => iht hG hD next F') (fun F' => ihe hG hD next F')
  | @jump _ _ ts j₁ j₂ args₁ args₂ hj hargs =>
    intro G' D' hG hD _ F
    obtain ⟨_, _, hr₁, hr₂, hr⟩ :=
      trel_toRealArgs?_of_lift (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hargs)
    show Wf G' D'
      (match j₁.target.out, tupPOutReal? (resolveBoolArgs F args₁) with
        | some jl, some ra => Expr.jump jl ra | _, _ => Expr.hlt)
      (match j₂.target.out, tupPOutReal? (resolveBoolArgs F args₂) with
        | some jl, some ra => Expr.jump jl ra | _, _ => Expr.hlt)
    rw [tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
    exact oRel_elim3 (hD _ hj).2.2.1 (fun h1 h2 => by rw [h1, h2]; exact .hlt)
      (fun _ _ h1 h2 hm => by rw [h1, h2]; exact .jump hm hr)
  | @ret _ _ vs₁ vs₂ hvs =>
    intro G' _ hG _ _ F
    obtain ⟨_, _, hr₁, hr₂, hr⟩ :=
      trel_toRealArgs?_of_lift (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hvs)
    show Wf G' _ (match tupPOutReal? (resolveBoolArgs F vs₁) with | some r => .ret r | none => .hlt)
      (match tupPOutReal? (resolveBoolArgs F vs₂) with | some r => .ret r | none => .hlt)
    rw [tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
    exact .ret hr
  | @exit _ _ f as args₁ args₂ hargs =>
    intro G' _ hG _ _ F
    obtain ⟨_, _, hr₁, hr₂, hr⟩ :=
      trel_toRealArgs?_of_lift (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hargs)
    show Wf G' _
      (match tupPOutReal? (resolveBoolArgs F args₁) with | some r => .exit f r | none => .hlt)
      (match tupPOutReal? (resolveBoolArgs F args₂) with | some r => .exit f r | none => .hlt)
    rw [tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
    exact .exit f hr

private theorem rewriteCrossTailB_wf {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (hG : OptPRelG G' G) (hD : CrossDRel G' D' D) (next : Nat) (F : List BoolFact)
    {sig : List (List Ty)}
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig}
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig} (hwfB : WfB G D bs₁ bs₂) :
    WfB G' D' (rewriteCrossTailB next F bs₁) (rewriteCrossTailB next F bs₂) := by
  induction sig with
  | nil => cases bs₁; cases bs₂; exact .nil
  | cons _ _ ih =>
    cases bs₁; cases bs₂; obtain ⟨hb, hbs⟩ := hwfB.cons_inv
    exact .cons (fun xs₁ xs₂ =>
      rewriteCrossTail_wf (hb _ _) (optPRelG_freshOptPVals hG xs₁ xs₂ next)
        (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq)) (next + _) F)
      (ih hbs)

private theorem rewriteCrossInlineHead_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (fuel next : Nat) (F : List BoolFact) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossInlineHead (fuel + 1) next F (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => rewriteCrossInlineHead fuel next F (k res))
        (fun op' wrap =>
          Option.casesOn (toRealOp? op') .hlt fun rop' =>
            .let_ rop' fun xs =>
              rewriteCrossInlineHead fuel (next + ts.length) F (k (wrap (toOptTup xs)))) := by
  refine Eq.trans (b := match pcStep op F next with
    | .elim res => rewriteCrossInlineHead fuel next F (k res)
    | .emit op' wrap => match toRealOp? op' with
      | some rop' => .let_ rop' fun xs =>
          rewriteCrossInlineHead fuel (next + ts.length) F (k (wrap (toOptTup xs)))
      | none => .hlt) (by delta rewriteCrossInlineHead; rfl) ?_
  cases pcStep op F next with
  | elim _ => rfl | emit op' _ => dsimp only; cases toRealOp? op' <;> rfl

private theorem rewriteCrossInlineHead_wf (fuel : Nat) :
    ∀ {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
      {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
      {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
      {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs}, Wf G D e₁ e₂ →
    ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}, OptPRelG G' G → CrossDRel G' D' D → ∀ next F,
      Wf G' D' (rewriteCrossInlineHead fuel next F e₁) (rewriteCrossInlineHead fuel next F e₂) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; exact .hlt
  | succ fuel ih =>
    intro _ D _ _ hwf G' D' hG hD next F
    cases hwf with
    | let_ hop hk =>
      rw [rewriteCrossInlineHead_let, rewriteCrossInlineHead_let]
      exact crossLet_wf_step hop hG hD next F fun _ _ {_ _} hG' hD' n => ih (hk _ _) hG' hD' n F
    | @group _ _ innerSig _ _ _ _ hb hk =>
      have hSub : ∀ (Js₁ : Tup L₁ innerSig) (Js₂ : Tup L₂ innerSig),
          CrossDRel G' (Tup.zip Js₁ Js₂ ++ D')
            (Tup.zip (plainCrossLabelsSome (V := V₁) (rs := rs) next Js₁)
              (plainCrossLabelsSome (V := V₂) (rs := rs) next Js₂) ++ D) := fun Js₁ Js₂ =>
        (plainCrossLabelsSome_rel next Js₁ Js₂ (fun _ h => List.mem_append_left _ h)).append
          (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h))
      exact .group
        (fun Js₁ Js₂ => rewriteCrossTailB_wf hG (hSub Js₁ Js₂) next F (hb _ _))
        (fun Js₁ Js₂ => ih (hk _ _) hG (hSub Js₁ Js₂) next F)
    | jnz hc ht he =>
      show Wf G' D' (match resolveBool? F _ with
        | some true => rewriteCrossTail next F _ | some false => rewriteCrossTail next F _
        | none => .hlt) (match resolveBool? F _ with
        | some true => rewriteCrossTail next F _ | some false => rewriteCrossTail next F _
        | none => .hlt)
      rw [pRelArg_resolveBool?_eq (pRelG_of_opt hG) F hc]
      cases resolveBool? F _ with
      | none => exact .hlt
      | some b => cases b with
        | true => exact rewriteCrossTail_wf ht hG hD next F
        | false => exact rewriteCrossTail_wf he hG hD next F
    | _ => exact .hlt

private theorem attachCrossInlines_rel {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (hG : OptPRelG G' G) (hD : CrossDRel G' D' D) (blkInl : List Bool) {sig : List (List Ty)}
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig}
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig} (hwfB : WfB G D bs₁ bs₂)
    (ls₁ : Tup (CrossLabel V₁ L₁ rs) sig) (ls₂ : Tup (CrossLabel V₂ L₂ rs) sig)
    (hls : CrossDRel G' D' (Tup.zip ls₁ ls₂)) :
    CrossDRel G' D'
      (Tup.zip (attachCrossInlines blkInl bs₁ ls₁) (attachCrossInlines blkInl bs₂ ls₂)) := by
  induction sig generalizing blkInl with
  | nil => cases bs₁; cases bs₂; cases ls₁; cases ls₂; intro _ hq; nomatch hq
  | cons _ _ ih =>
    cases bs₁ with | cons b₁ bs₁ =>
    cases bs₂ with | cons b₂ bs₂ =>
    obtain ⟨hb, hbs⟩ := hwfB.cons_inv
    rcases ls₁ with ⟨l₁, ls₁⟩; rcases ls₂ with ⟨l₂, ls₂⟩
    have hl := hls _ List.mem_cons_self
    have hls' : CrossDRel G' D' (Tup.zip ls₁ ls₂) := fun _ hm => hls _ (.tail _ hm)
    cases blkInl with
    | nil => exact CtxPred.cons (P := fun _ => CrossLabelRel G' D') hl (ih [] hbs ls₁ ls₂ hls')
    | cons inl inls =>
      refine CtxPred.cons (P := fun _ => CrossLabelRel G' D') ?_ (ih inls hbs ls₁ ls₂ hls')
      cases inl with
      | false => exact hl
      | true =>
        refine ⟨hl.1, hl.2.1, hl.2.2.1, fun hG'' hD'' F₀ next₀ a₁ a₂ ha => ?_⟩
        have hG''_c := (hG.weaken hG'').append_tup ha; have hD''_c := hD.weaken hG'' hD''
        have hval := validateCrossInlineHead_eq 16 (hb a₁ a₂)
          (optPRelG_shape hG''_c) hD''_c.shape next₀ (F₀.filter (boolFactScoped next₀))
        change ORel (Wf _ _) ((tryMakeCrossInline true b₁ l₁).inline? F₀ next₀ a₁)
          ((tryMakeCrossInline true b₂ l₂).inline? F₀ next₀ a₂)
        dsimp only [tryMakeCrossInline]
        rw [Bool.not_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        dsimp only; rw [hval]
        cases validateCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (b₂ a₂) with
        | false => trivial
        | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact rewriteCrossInlineHead_wf 16 (hb a₁ a₂) hG''_c hD''_c next₀
            (F₀.filter (boolFactScoped next₀))

private theorem mkCrossHltBlocks_wf {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (sig : List (List Ty)) :
    WfB G' D' (mkCrossHltBlocks (V := V₁) (L := L₁) (rs := rs) sig)
      (mkCrossHltBlocks (V := V₂) (L := L₂) (rs := rs) sig) := by
  induction sig with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fun _ _ => .hlt) ih

private theorem rewriteCrossPlanB_wf (next : Nat) (bfs : List (List BoolFact)) (pbs : CrossPlanB)
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {sig : List (List Ty)}
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig}
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig}
    (h : ∀ {ts} (i : Member ts sig) pb fs (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts),
      Wf (Tup.zip xs₁ xs₂ ++ G') D'
        (rewriteCrossPlan (next + ts.length) fs pb (bs₁.get i (freshOptPVals ts xs₁ next)))
        (rewriteCrossPlan (next + ts.length) fs pb (bs₂.get i (freshOptPVals ts xs₂ next)))) :
    WfB G' D' (rewriteCrossPlanB next bfs pbs bs₁) (rewriteCrossPlanB next bfs pbs bs₂) := by
  induction sig generalizing bfs pbs with
  | nil => cases bs₁; cases bs₂; cases pbs <;> exact .nil
  | cons ts sig ih =>
    cases bs₁; cases bs₂
    cases pbs with
    | nil => exact mkCrossHltBlocks_wf (ts :: sig)
    | cons pb pbs =>
      exact .cons (fun xs₁ xs₂ => h .here pb (bfs.headD []) xs₁ xs₂)
        (ih bfs.tail pbs fun i => h (.there i))

private theorem rewriteCrossPlan_wf {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}, OptPRelG G' G → CrossDRel G' D' D →
    ∀ next F plan,
      Wf G' D' (rewriteCrossPlan next F plan e₁) (rewriteCrossPlan next F plan e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro G' D' hG hD next F plan; cases plan with
    | node1 pk =>
      rw [rewriteCrossPlan_let, rewriteCrossPlan_let]
      exact crossLet_wf_step hop hG hD next F fun _ _ {_ _} hG' hD' n => ih _ _ hG' hD' n F pk
    | _ => exact .hlt
  | roAddr sym _ ih =>
    intro G' D' hG hD next F plan; cases plan with
    | node1 pk =>
      exact .roAddr sym fun v₁ v₂ => ih _ _ (optPRelG_freshOne hG i64 v₁ v₂ next)
        (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq)) (next + 1) F pk
    | _ => exact .hlt
  | fnAddr sym _ ih =>
    intro G' D' hG hD next F plan; cases plan with
    | node1 pk =>
      exact .fnAddr sym fun v₁ v₂ => ih _ _ (optPRelG_freshOne hG i64 v₁ v₂ next)
        (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq)) (next + 1) F pk
    | _ => exact .hlt
  | load t ha _ ih =>
    intro G' D' hG hD next F plan; cases plan with
    | node1 pk =>
      rw [rewriteCrossPlan_load, rewriteCrossPlan_load]
      exact crossLoad_wf_step t ha hG hD next fun v₁ v₂ hG' hD' => ih (PVal.fresh t (some v₁) next)
        (PVal.fresh t (some v₂) next) hG' hD' (next + 1) F pk
    | _ => exact .hlt
  | store hv ha _ ih =>
    intro G' D' hG hD next F plan; cases plan with
    | node1 pk =>
      rw [rewriteCrossPlan_store, rewriteCrossPlan_store]
      exact crossStore_wf_step hv ha hG (ih hG hD next F pk)
    | _ => exact .hlt
  | call f hargs _ ih =>
    intro G' D' hG hD next F plan; cases plan with
    | node1 pk =>
      rw [rewriteCrossPlan_call, rewriteCrossPlan_call]
      exact crossCall_wf_step f _ hargs hG hD next fun xs₁ xs₂ hG' hD' =>
        ih (freshOptPVals _ xs₁ next) (freshOptPVals _ xs₂ next) hG' hD' (next + _) F pk
    | _ => exact .hlt
  | callTable tbl hidx hargs _ ih =>
    intro G' D' hG hD next F plan; cases plan with
    | node1 pk =>
      rw [rewriteCrossPlan_callTable, rewriteCrossPlan_callTable]
      exact crossCallTable_wf_step tbl hidx hargs hG hD next fun xs₁ xs₂ hG' hD' =>
        ih (freshOptPVals _ xs₁ next) (freshOptPVals _ xs₂ next) hG' hD' (next + _) F pk
    | _ => exact .hlt
  | callInd hfn hargs _ ih =>
    intro G' D' hG hD next F plan; cases plan with
    | node1 pk =>
      rw [rewriteCrossPlan_callInd, rewriteCrossPlan_callInd]
      exact crossCallInd_wf_step hfn hargs hG hD next fun xs₁ xs₂ hG' hD' =>
        ih (freshOptPVals _ xs₁ next) (freshOptPVals _ xs₂ next) hG' hD' (next + _) F pk
    | _ => exact .hlt
  | stackalloc size align _ _ ihb ihk =>
    intro G' D' hG hD next F plan; cases plan with
    | node2 pb pk =>
      exact .stackalloc size align
        (fun p₁ p₂ d₁ d₂ => ihb _ _ _ _ (optPRelG_freshOne hG i64 p₁ p₂ next) (fun q hq => by
          rcases List.mem_singleton.mp hq with rfl
          exact ⟨rfl, rfl, List.mem_cons_self, fun _ _ _ _ _ _ _ => trivial⟩) (next + 1) F pb)
        (fun xs₁ xs₂ => ihk _ _ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
          (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq)) (next + _) F pk)
    | _ => exact .hlt
  | jnz hc _ _ iht ihe =>
    intro G' D' hG hD next F plan; cases plan with
    | node2 pt pe =>
      rw [rewriteCrossPlan_jnz, rewriteCrossPlan_jnz]
      exact crossJnz_wf_step hc hG F
        (fun F' => iht hG hD next F' pt) (fun F' => ihe hG hD next F' pe)
    | _ => exact .hlt
  | jump hj hargs =>
    intro G' D' hG hD next F plan; cases plan with
    | jump tryInl =>
      have hfb := crossJumpFb_wf_step (rs := rs) (hD _ hj).2.2.1 hargs hG F
      rw [rewriteCrossPlan_jump, rewriteCrossPlan_jump]
      cases tryInl with
      | false => exact hfb
      | true =>
        exact oRel_elim3 ((hD _ hj).2.2.2 (fun _ h => h) (fun _ h => h) F next _ _
          (trel_toPVals_resolveBoolArgs_opt hG F hargs))
          (fun h1 h2 => by dsimp only; rw [h1, h2]; exact hfb)
          (fun _ _ h1 h2 h => by dsimp only; rw [h1, h2]; exact h)
    | _ => exact .hlt
  | ret hvs =>
    intro G' _ hG _ _ F plan; cases plan with
    | leaf =>
      obtain ⟨_, _, hr₁, hr₂, hr⟩ :=
        trel_toRealArgs?_of_lift (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hvs)
      rw [rewriteCrossPlan_ret, rewriteCrossPlan_ret, tupPOutReal?_eq_toRealArgs?_tupPOut,
        tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]; exact .ret hr
    | _ => exact .hlt
  | exit f hargs =>
    intro G' _ hG _ _ F plan; cases plan with
    | leaf =>
      obtain ⟨_, _, hr₁, hr₂, hr⟩ :=
        trel_toRealArgs?_of_lift (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hargs)
      rw [rewriteCrossPlan_exit, rewriteCrossPlan_exit, tupPOutReal?_eq_toRealArgs?_tupPOut,
        tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]; exact .exit f hr
    | _ => exact .hlt
  | hlt => intro _ _ _ _ _ _ plan; cases plan <;> exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ hb _ ihb ihk =>
    intro G' D' hG hD next F plan; cases plan with
    | group blkFacts blkInl pbs pk =>
      have hGroupRel : ∀ (Js₁ : Tup L₁ sig) (Js₂ : Tup L₂ sig),
          let lsNo₁ := buildCrossTargets (V := V₁) (rs := rs) next blkFacts Js₁
          let lsNo₂ := buildCrossTargets (V := V₂) (rs := rs) next blkFacts Js₂
          CrossDRel G' (Tup.zip Js₁ Js₂ ++ D')
            (Tup.zip (attachCrossInlines blkInl (b₁ lsNo₁) lsNo₁)
              (attachCrossInlines blkInl (b₂ lsNo₂) lsNo₂) ++ D) := by
        intro Js₁ Js₂
        have hNo := buildCrossTargets_rel (V₁ := V₁) (V₂ := V₂) (rs := rs)
          (G' := G') (D' := Tup.zip Js₁ Js₂ ++ D') next blkFacts Js₁ Js₂
          (fun _ h => List.mem_append_left _ h)
        have hD_sub :=
          hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right (Tup.zip Js₁ Js₂) h)
        exact (attachCrossInlines_rel hG (hNo.append hD_sub) blkInl (hb _ _) _ _ hNo).append hD_sub
      exact .group
        (fun Js₁ Js₂ => rewriteCrossPlanB_wf next blkFacts pbs fun i pb fs xs₁ xs₂ =>
          ihb _ _ i _ _ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
            ((hGroupRel Js₁ Js₂).weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))
            (next + _) fs pb)
        (fun Js₁ Js₂ => ihk _ _ hG (hGroupRel Js₁ Js₂) next F pk)
    | _ => exact .hlt

end PrivateCrossWf

end CondThreadOptImpl

open CondThreadOpt CondThreadOptImpl

/-- `Func.crossWithPlan` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.crossWithPlan_wf {as rs : List Ty} (plan : CrossPlan) {f : Func as rs}
    (hf : f.Wf) : (Func.crossWithPlan plan f).Wf := by
  dsimp only [Func.crossWithPlan]
  cases validateCrossPlan as.length [] plan
      (f (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs)
        (freshOptPVals as (Tup.units as) 0)) with
  | false => rw [ite_eq_right Bool.false_ne_true]; exact hf
  | true =>
    rw [ite_eq_left rfl]; intro V₁ V₂ L₁ L₂ xs₁ xs₂
    have hopt := optPRelG_freshOptPVals (G' := []) (G := []) (fun _ hp => nomatch hp) xs₁ xs₂ 0
    rw [List.append_nil, List.append_nil] at hopt
    exact rewriteCrossPlan_wf
      (hf (PVal (CTOptV V₁)) (PVal (CTOptV V₂)) (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)
        (freshOptPVals as xs₁ 0) (freshOptPVals as xs₂ 0))
      hopt (fun _ hp => nomatch hp) as.length [] plan

/-- `Func.crossOptOnce` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.crossOptOnce_wf {as rs : List Ty} (f : Func as rs) :
    (Func.crossOptOnce f).Wf :=
  Func.crossWithPlan_wf _ (Func.wf_of_denote (reifyFunc f) rfl)

/-- `Func.pathCondOpt` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.pathCondOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.pathCondOpt f).Wf := by
  delta Func.pathCondOpt; dsimp only
  cases tflatHasGroup (reifyFunc f) with
  | true => rw [ite_eq_left rfl]; exact Func.crossOptOnce_wf _
  | false => rw [ite_eq_right Bool.false_ne_true]; exact Func.pathCondOptCore_wf hf

/-- `Func.pathCondOptWith` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.pathCondOptWith_wf (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.pathCondOptWith plans? f).Wf := by
  delta Func.pathCondOptWith
  cases plans? with
  | none => exact Func.pathCondOpt_wf hf
  | some ps => dsimp only; cases tflatHasGroup (reifyFunc f) with
    | true => rw [ite_eq_left rfl]; exact Func.crossWithPlan_wf ps.2 (Func.wf_of_denote _ rfl)
    | false => rw [ite_eq_right Bool.false_ne_true]; exact Func.pathCondOptCore_wf hf

end LeanQbe.T
