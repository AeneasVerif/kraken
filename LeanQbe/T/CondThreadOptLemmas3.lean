module

public import LeanQbe.T.CondThreadOptLemmas1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FoldLemmas

/-!
# Soundness Proofs for `CondThreadOpt` — Part 3 (`CrossPathCond` & Updated `Func.pathCondOpt`)

Proves relational well-formedness (`*_wf`), weakest-precondition semantics preservation (`*_wp` /
`*_spec`), and call/exit well-scopedness (`*_callsOk`) for `CrossPathCond` (`validateCrossPlan`,
`rewriteCrossPlan`, `Func.crossWithPlan`, `Func.crossOptOnce`) and the two-sweep cross-block
`Func.pathCondOpt`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open CondThreadOpt

namespace CondThreadOptImpl

/-! ### Part 3a: Syntactic `BoolFact` equality, scoping, and `FactsOk` lemmas -/

private theorem boolFactEq_eq {f₁ f₂ : BoolFact} (h : boolFactEq f₁ f₂ = true) : f₁ = f₂ := by
  cases f₁ <;> cases f₂ <;> dsimp only [boolFactEq] at h
  · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; rw [h.1, h.2]
  · cases h
  · cases h
  · cases h
  · rename_i o1 w1 l1 r1 o2 w2 l2 r2
    by_cases hw : w1 = w2
    · subst hw; rw [dite_eq_left rfl] at h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, h1⟩, h2⟩
      dsimp only at h1 h2
      rw [symBitsBeq_eq h1, symBitsBeq_eq h2]
    · rw [dite_eq_right hw] at h; cases h
  · cases h
  · cases h
  · cases h
  · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, h1⟩, h2⟩
    rw [fKeyBeq_iff_eq.mp h1, fKeyBeq_iff_eq.mp h2]

private theorem factsSubset_sound {ρ : PEnv} {b : Nat} {F₁ F₂ : List BoolFact}
    (hsub : factsSubset F₁ F₂ = true) (hF : FactsOk ρ b F₂) : FactsOk ρ b F₁ := by
  intro f hf
  dsimp only [factsSubset] at hsub
  have hany := List.all_eq_true.1 hsub f hf
  rcases List.any_eq_true.1 hany with ⟨g, hg, hbeq⟩
  rw [boolFactEq_eq hbeq]
  exact hF g hg

private theorem symBitsConst?_sound {ρ : PEnv} {b w : Nat} {s : SymBits w} {c : BitVec w}
    (h : symBitsConst? s = some c) : SymBits.InScope b s ∧ SymBits.eval ρ s = some c := by
  cases s with
  | fkey k =>
    cases k with
    | imm v => cases h; exact ⟨trivial, rfl⟩
    | var _ => cases h
  | ext kind m _ hle src =>
    cases src with
    | imm v =>
      cases kind <;> cases h <;> exact ⟨trivial, rfl⟩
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
  · rw [Bool.and_eq_true] at h1
    rw [symBitsBeq_eq h1.1, symBitsBeq_eq h1.2]
    exact ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁⟩
  · rw [ite_eq_right h1] at himpl
    by_cases h2 : (symBitsBeq x y₁ && symBitsBeq y x₁) = true
    · rw [Bool.and_eq_true] at h2
      rw [symBitsBeq_eq h2.1, symBitsBeq_eq h2.2]
      exact ⟨hy₁s, hx₁s, vy₁, vx₁, hy₁, hx₁⟩
    · rw [ite_eq_right h2] at himpl
      have hConstMatch : ∀ (c₂ : BitVec w),
          (symBitsBeq x x₁ = true ∨ symBitsBeq x y₁ = true) →
          SymBits.InScope b x ∧ SymBits.InScope b (.fkey (.imm c₂)) ∧
            ∃ vx vy : BitVec w, SymBits.eval ρ x = some vx ∧
              SymBits.eval ρ (.fkey (.imm c₂)) = some vy := by
        intro c₂ hxm
        rcases hxm with hx1 | hy1
        · rw [symBitsBeq_eq hx1]; exact ⟨hx₁s, trivial, vx₁, c₂, hx₁, rfl⟩
        · rw [symBitsBeq_eq hy1]; exact ⟨hy₁s, trivial, vy₁, c₂, hy₁, rfl⟩
      cases hy₁c : y₁ with
      | fkey ky =>
        cases ky with
        | imm c₁ =>
          rw [hy₁c] at himpl
          cases hyc : y with
          | ext => rw [hyc] at himpl; cases himpl
          | fkey k =>
            cases k with
            | var _ => rw [hyc] at himpl; cases himpl
            | imm c₂ =>
              rw [hyc] at himpl; dsimp only at himpl
              by_cases hxmatch : symBitsBeq x x₁ = true
              · exact hConstMatch c₂ (Or.inl hxmatch)
              · rw [ite_eq_right hxmatch] at himpl; cases himpl
        | var v =>
          rw [hy₁c] at himpl
          cases hyc : y with
          | ext => rw [hyc] at himpl; cases himpl
          | fkey k =>
            cases k with
            | var _ => rw [hyc] at himpl; cases himpl
            | imm c₂ =>
              rw [hyc] at himpl; dsimp only at himpl
              by_cases hm : ((o₁ == .ult && symBitsBeq x (.fkey (.var v))) ||
                  (o₁ == .ugt && symBitsBeq x x₁)) = true
              · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
                rcases hm with ⟨_, hxy⟩ | ⟨_, hxx⟩
                · exact hConstMatch c₂ (Or.inr (hy₁c ▸ hxy))
                · exact hConstMatch c₂ (Or.inl hxx)
              · rw [ite_eq_right hm] at himpl; cases himpl
      | ext kind m _ hle src =>
        rw [hy₁c] at himpl
        cases hyc : y with
        | ext => rw [hyc] at himpl; cases himpl
        | fkey k =>
          cases k with
          | var _ => rw [hyc] at himpl; cases himpl
          | imm c₂ =>
            rw [hyc] at himpl; dsimp only at himpl
            by_cases hm : ((o₁ == .ult && symBitsBeq x (.ext kind m w hle src)) ||
                (o₁ == .ugt && symBitsBeq x x₁)) = true
            · rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hm
              rcases hm with ⟨_, hxy⟩ | ⟨_, hxx⟩
              · exact hConstMatch c₂ (Or.inr (hy₁c ▸ hxy))
              · exact hConstMatch c₂ (Or.inl hxx)
            · rw [ite_eq_right hm] at himpl; cases himpl

private theorem singleFactImpliesCmpBits_sound {ρ : PEnv} {b : Nat} {f : BoolFact}
    (hf : BoolFact.Holds ρ b f) {o : CmpOp} {w : Nat} {l r : SymBits w}
    (h : singleFactImpliesCmpBits f o w l r = true) :
    BoolFact.Holds ρ b (.cmpBits o w l r) := by
  cases f with
  | varEq _ _ | cmpBool _ _ _ => cases h
  | cmpBits o₁ w₁ x₁ y₁ =>
    dsimp only [singleFactImpliesCmpBits] at h
    by_cases hw : w₁ = w
    · subst hw; rw [dite_eq_left rfl] at h
      rcases hf with ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁, hrel⟩
      cases hi : factImpliesCmpBits o₁ x₁ y₁ o l r with
      | some res =>
        rw [hi] at h
        cases res with
        | true =>
          obtain ⟨hls, hrs, vl, vr, hl, hr⟩ :=
            factImpliesCmpBits_inScope_eval hi hx₁s hy₁s hx₁ hy₁
          exact ⟨hls, hrs, vl, vr, hl, hr, factImpliesCmpBits_sound hi hx₁ hy₁ hl hr hrel⟩
        | false =>
          dsimp only at h
          cases y₁ with
          | ext => cases h
          | fkey ky =>
            cases ky with
            | var _ => cases h
            | imm c₁ =>
              cases r with
              | ext => cases h
              | fkey kr =>
                cases kr with
                | var _ => cases h
                | imm c₂ =>
                  rw [Bool.and_eq_true, beq_iff_eq] at h
                  rw [symBitsBeq_eq h.1]
                  cases hy₁
                  exact ⟨hx₁s, trivial, vx₁, c₂, hx₁, rfl,
                    cmpConstImplies_sound o₁ vy₁ o c₂ true h.2 hrel⟩
      | none =>
        rw [hi] at h; dsimp only at h
        cases y₁ with
        | ext => cases h
        | fkey ky =>
          cases ky with
          | var _ => cases h
          | imm c₁ =>
            cases r with
            | ext => cases h
            | fkey kr =>
              cases kr with
              | var _ => cases h
              | imm c₂ =>
                rw [Bool.and_eq_true, beq_iff_eq] at h
                rw [symBitsBeq_eq h.1]
                cases hy₁
                exact ⟨hx₁s, trivial, vx₁, c₂, hx₁, rfl,
                  cmpConstImplies_sound o₁ vy₁ o c₂ true h.2 hrel⟩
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
    obtain ⟨hls, _, vl, vr, hlv, hrv, hrel⟩ := singleFactImpliesCmpBits_sound (hF f hf) himp
    obtain ⟨hrs, hre⟩ := symBitsConst?_sound (ρ := ρ) (b := b) hr
    cases hrv
    exact ⟨hls, hrs, vl, cr, hlv, hre, hrel⟩
  · rename_i cl
    rcases List.any_eq_true.1 h with ⟨f, hf, himp⟩
    obtain ⟨hrs, _, vr, vl, hrv, hlv, hrel⟩ := singleFactImpliesCmpBits_sound (hF f hf) himp
    obtain ⟨hls, hle⟩ := symBitsConst?_sound (ρ := ρ) (b := b) hl
    cases hlv
    rw [CmpOp.swap_evalBits] at hrel
    exact ⟨hls, hrs, cl, vr, hle, hrv, hrel⟩
  · rename_i cl cr
    obtain ⟨hls, hle⟩ := symBitsConst?_sound (ρ := ρ) (b := b) hl
    obtain ⟨hrs, hre⟩ := symBitsConst?_sound (ρ := ρ) (b := b) hr
    exact ⟨hls, hrs, cl, cr, hle, hre, h⟩

private theorem fKeyBoolVal?_sound {ρ : PEnv} {b : Nat} {F : List BoolFact} (hF : FactsOk ρ b F)
    {k : FKey .bool} {v : Bool} (h : fKeyBoolVal? F k = some v) :
    FKey.InScope b k ∧ FKey.eval ρ k = some v := by
  cases k with
  | imm c => cases h; exact ⟨trivial, rfl⟩
  | var i =>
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
        | some bv =>
          rw [hi] at hq; cases hq
          rw [Bool.and_eq_true, fKeyBeq_iff_eq, fKeyBeq_iff_eq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          rcases hf with ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁, hrel⟩
          exact ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁, cmpImplies_bool_sound o₁ o true hi _ _ hrel⟩
        | none => rw [hi] at hq; exact ih hrest hq
      · rw [ite_eq_right h1] at hq
        by_cases h2 : (fKeyBeq l y₁ && fKeyBeq r x₁) = true
        · rw [ite_eq_left h2] at hq
          cases hi : cmpImplies o₁ o.swap with
          | some bv =>
            rw [hi] at hq; cases hq
            rw [Bool.and_eq_true, fKeyBeq_iff_eq, fKeyBeq_iff_eq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            rcases hf with ⟨hx₁s, hy₁s, vx₁, vy₁, hx₁, hy₁, hrel⟩
            have hsw := cmpImplies_bool_sound o₁ o.swap true hi _ _ hrel
            rw [CmpOp.swap_evalBool] at hsw
            exact ⟨hy₁s, hx₁s, vy₁, vx₁, hy₁, hx₁, hsw⟩
          | none => rw [hi] at hq; exact ih hrest hq
        · rw [ite_eq_right h2] at hq
          exact ih hrest hq

public theorem cmpBoolImplied_sound {ρ : PEnv} {b : Nat} {F : List BoolFact} (hF : FactsOk ρ b F)
    {o : CmpOp} {l r : FKey .bool} (h : cmpBoolImplied F o l r = true) :
    BoolFact.Holds ρ b (.cmpBool o l r) := by
  dsimp only [cmpBoolImplied] at h
  cases hl : fKeyBoolVal? F l <;> cases hr : fKeyBoolVal? F r <;> rw [hl, hr] at h
  · exact queryCmpBool_holds hF (beq_iff_eq.mp h)
  · exact queryCmpBool_holds hF (beq_iff_eq.mp h)
  · exact queryCmpBool_holds hF (beq_iff_eq.mp h)
  · rename_i vl vr
    obtain ⟨hls, hle⟩ := fKeyBoolVal?_sound hF hl
    obtain ⟨hrs, hre⟩ := fKeyBoolVal?_sound hF hr
    exact ⟨hls, hrs, vl, vr, hle, hre, h⟩

public theorem PEnv.updTup_agree_lt {ρ₁ ρ₂ : PEnv} {b : Nat}
    (hag : ∀ k, k < b → ρ₁ k = ρ₂ k) :
    {ts : List Ty} → (xs : Tup Val ts) →
    ∀ k, k < b + ts.length → PEnv.updTup ρ₁ b xs k = PEnv.updTup ρ₂ b xs k
  | [], (), k, hk => hag k hk
  | _ :: ts, (x, xs), k, hk => by
    dsimp only [PEnv.updTup]
    refine PEnv.updTup_agree_lt (b := b + 1) (fun j hj => ?_) xs k
      (by rw [List.length_cons] at hk; omega)
    dsimp only [PEnv.upd]
    by_cases hjb : j = b
    · rw [ite_eq_left hjb, ite_eq_left hjb]
    · rw [ite_eq_right hjb, ite_eq_right hjb]; exact hag j (by omega)

/-- Pointwise `PGoodArg` invariant over a jump-argument tuple. -/
@[expose] public def PGoodArgs (ρ : PEnv) (b : Nat) :
    {ts : List Ty} → Tup (Arg (PVal Val)) ts → Tup Val ts → Prop
  | [], (), () => True
  | _ :: _, (a, as), (v, vs) => PGoodArg ρ b a v ∧ PGoodArgs ρ b as vs

private theorem getPArgAt_pGoodArgs {ρ : PEnv} {next : Nat} :
    {ts : List Ty} → {args : Tup (Arg (PVal Val)) ts} → {xs : Tup Val ts} →
    PGoodArgs ρ next args xs →
    ∀ (ρ_tgt : PEnv) (baseD m : Nat) {t : Ty} {a : Arg (PVal Val) t},
      getPArgAt args m = some ⟨t, a⟩ →
      m < ts.length ∧ ∃ v : Val t,
        PGoodArg ρ next a v ∧
        PEnv.updTup ρ_tgt baseD xs (baseD + m) = some ⟨t, v⟩
  | [], (), (), _, _, _, _, _, _, h => nomatch h
  | t₀ :: ts, (a₀, as), (x, xs), ⟨ha₀, has⟩, ρ_tgt, baseD, 0, t, a, h => by
    cases h
    refine ⟨Nat.zero_lt_succ _, x, ha₀, ?_⟩
    dsimp only [PEnv.updTup]
    rw [PEnv.updTup_lt (PEnv.upd ρ_tgt baseD x) xs (by omega), Nat.add_zero, PEnv.upd_eq]
  | _ :: ts, (_, as), (x, xs), ⟨_, has⟩, ρ_tgt, baseD, m + 1, t, a, h => by
    obtain ⟨hlt, v, hv, hupd⟩ := getPArgAt_pGoodArgs has (PEnv.upd ρ_tgt baseD x) (baseD + 1) m h
    refine ⟨Nat.succ_lt_succ hlt, v, hv, ?_⟩
    dsimp only [PEnv.updTup]
    rwa [show baseD + (m + 1) = baseD + 1 + m by omega]

private theorem substFKey_eval {ρ : PEnv} {baseD next : Nat} {ts : List Ty}
    {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts}
    (hArgs : PGoodArgs ρ next rargs xs) {t : Ty} {k k' : FKey t}
    (hsub : substFKey baseD rargs k = some k') {v : Val t}
    (hev : FKey.eval ρ k' = some v) :
    FKey.InScope (baseD + ts.length) k ∧ FKey.eval (PEnv.updTup ρ baseD xs) k = some v := by
  cases k with
  | imm c => cases hsub; exact ⟨trivial, hev⟩
  | var i =>
    dsimp only [substFKey] at hsub
    by_cases hlt : i < baseD
    · rw [ite_eq_left hlt] at hsub
      cases hsub
      refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_⟩
      dsimp only [FKey.eval] at hev ⊢
      rw [PEnv.updTup_lt ρ xs hlt]; exact hev
    · rw [ite_eq_right hlt] at hsub
      cases hg : getPArgAt rargs (i - baseD) with
      | none => rw [hg] at hsub; cases hsub
      | some p =>
        rcases p with ⟨t', a⟩
        rw [hg] at hsub
        dsimp only at hsub
        cases hd : tyDecEq t' t with
        | isFalse _ => rw [hd] at hsub; cases hsub
        | isTrue heqt =>
          subst heqt; rw [hd] at hsub
          obtain ⟨hltm, v', hga, hupd⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
          obtain ⟨_, hev'⟩ := hga.pFKey_eval hsub
          rw [hev] at hev'; cases hev'
          have hge : baseD ≤ i := Nat.le_of_not_lt hlt
          have hi : baseD + (i - baseD) = i := Nat.add_sub_of_le hge
          rw [hi] at hupd
          refine ⟨by dsimp only [FKey.InScope]; rw [← hi]; exact Nat.add_lt_add_left hltm baseD, ?_⟩
          dsimp only [FKey.eval]; rw [hupd]; exact castTy_self _ _

private theorem substFKey_param_eval {ρ : PEnv} {baseD next : Nat} {ts : List Ty}
    {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts}
    (hArgs : PGoodArgs ρ next rargs xs) {t : Ty} {k k' : FKey t}
    (hp : isParamFKey baseD k = true) (hsub : substFKey baseD rargs k = some k') :
    ∃ v : Val t, FKey.eval ρ k' = some v := by
  cases k with
  | imm _ => cases hp
  | var i =>
    have hge : ¬ (i < baseD) := by
      dsimp only [isParamFKey] at hp
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at hp; exact hp
    dsimp only [substFKey] at hsub
    rw [ite_eq_right hge] at hsub
    cases hg : getPArgAt rargs (i - baseD) with
    | none => rw [hg] at hsub; cases hsub
    | some p =>
      rcases p with ⟨t', a⟩
      rw [hg] at hsub; dsimp only at hsub
      cases hd : tyDecEq t' t with
      | isFalse _ => rw [hd] at hsub; cases hsub
      | isTrue heqt =>
        subst heqt; rw [hd] at hsub
        obtain ⟨_, v, hga, _⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
        exact ⟨v, (hga.pFKey_eval hsub).2⟩

private theorem substSymBits_eval {ρ : PEnv} {baseD next : Nat} {ts : List Ty}
    {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts}
    (hArgs : PGoodArgs ρ next rargs xs) {w : Nat} {s s' : SymBits w}
    (hsub : substSymBits baseD rargs s = some s') {v : BitVec w}
    (hev : SymBits.eval ρ s' = some v) :
    SymBits.InScope (baseD + ts.length) s ∧ SymBits.eval (PEnv.updTup ρ baseD xs) s = some v := by
  cases s with
  | fkey k =>
    cases k with
    | imm c => cases hsub; exact ⟨trivial, hev⟩
    | var i =>
      dsimp only [substSymBits] at hsub
      by_cases hlt : i < baseD
      · rw [ite_eq_left hlt] at hsub
        cases hsub
        refine ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), ?_⟩
        dsimp only [SymBits.eval, FKey.eval] at hev ⊢
        rw [PEnv.updTup_lt ρ xs hlt]; exact hev
      · rw [ite_eq_right hlt] at hsub
        cases hg : getPArgAt rargs (i - baseD) with
        | none => rw [hg] at hsub; cases hsub
        | some p =>
          rcases p with ⟨t', a⟩
          rw [hg] at hsub
          cases t' with
          | bits w' =>
            dsimp only at hsub
            by_cases hw : w' = w
            · subst hw; rw [dite_eq_left rfl] at hsub
              obtain ⟨hltm, v', hga, hupd⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
              obtain ⟨_, hev'⟩ := hga.symBits_eval hsub
              rw [hev] at hev'; cases hev'
              have hge : baseD ≤ i := Nat.le_of_not_lt hlt
              have hi : baseD + (i - baseD) = i := Nat.add_sub_of_le hge
              rw [hi] at hupd
              refine ⟨by
                dsimp only [SymBits.InScope, FKey.InScope]
                rw [← hi]; exact Nat.add_lt_add_left hltm baseD, ?_⟩
              dsimp only [SymBits.eval, FKey.eval]; rw [hupd]; exact castTy_self _ _
            · rw [dite_eq_right hw] at hsub; cases hsub
          | bool | float _ | pair _ _ => cases hsub
  | ext kind m _ hle src =>
    dsimp only [substSymBits] at hsub
    cases hs : substFKey baseD rargs src with
    | none => rw [hs] at hsub; cases hsub
    | some src' =>
      rw [hs] at hsub; cases hsub
      cases kind with
      | zext =>
        dsimp only [SymBits.eval] at hev ⊢
        cases hfe : FKey.eval ρ src' with
        | none => rw [hfe] at hev; cases hev
        | some sv =>
          rw [hfe] at hev; cases hev
          obtain ⟨hsc, hfe'⟩ := substFKey_eval hArgs hs hfe
          exact ⟨hsc, by rw [hfe']; rfl⟩
      | sext =>
        dsimp only [SymBits.eval] at hev ⊢
        cases hfe : FKey.eval ρ src' with
        | none => rw [hfe] at hev; cases hev
        | some sv =>
          rw [hfe] at hev; cases hev
          obtain ⟨hsc, hfe'⟩ := substFKey_eval hArgs hs hfe
          exact ⟨hsc, by rw [hfe']; rfl⟩

private theorem substSymBits_param_eval {ρ : PEnv} {baseD next : Nat} {ts : List Ty}
    {rargs : Tup (Arg (PVal Val)) ts} {xs : Tup Val ts}
    (hArgs : PGoodArgs ρ next rargs xs) {w : Nat} {s s' : SymBits w}
    (hp : isParamSym baseD s = true) (hsub : substSymBits baseD rargs s = some s') :
    ∃ v : BitVec w, SymBits.eval ρ s' = some v := by
  cases s with
  | fkey k =>
    cases k with
    | imm _ => cases hp
    | var i =>
      have hge : ¬ (i < baseD) := by
        dsimp only [isParamSym, isParamFKey] at hp
        rw [Bool.not_eq_true', decide_eq_false_iff_not] at hp; exact hp
      dsimp only [substSymBits] at hsub
      rw [ite_eq_right hge] at hsub
      cases hg : getPArgAt rargs (i - baseD) with
      | none => rw [hg] at hsub; cases hsub
      | some p =>
        rcases p with ⟨t', a⟩
        rw [hg] at hsub
        cases t' with
        | bits w' =>
          dsimp only at hsub
          by_cases hw : w' = w
          · subst hw; rw [dite_eq_left rfl] at hsub
            obtain ⟨_, v, hga, _⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
            exact ⟨v, (hga.symBits_eval hsub).2⟩
          · rw [dite_eq_right hw] at hsub; cases hsub
        | bool | float _ | pair _ _ => cases hsub
  | ext kind m _ hle src =>
    dsimp only [substSymBits] at hsub
    cases hs : substFKey baseD rargs src with
    | none => rw [hs] at hsub; cases hsub
    | some src' =>
      rw [hs] at hsub; cases hsub
      obtain ⟨sv, hsv⟩ := substFKey_param_eval hArgs hp hs
      cases kind with
      | zext => exact ⟨sv.setWidth w, by dsimp only [SymBits.eval]; rw [hsv]; rfl⟩
      | sext => exact ⟨sv.signExtend w, by dsimp only [SymBits.eval]; rw [hsv]; rfl⟩

private theorem cmpOp_isRefl_bits (o : CmpOp) (hr : o.isRefl = true) {w : Nat} (v : BitVec w) :
    CmpOp.evalBits o v v = true := by
  cases o with
  | eq => exact beq_self_eq_true v
  | ule => dsimp only [CmpOp.evalBits, BitVec.ule]; exact decide_eq_true (Nat.le_refl _)
  | uge => dsimp only [CmpOp.evalBits, BitVec.ule]; exact decide_eq_true (Nat.le_refl _)
  | sle => dsimp only [CmpOp.evalBits, BitVec.sle]; exact decide_eq_true (Int.le_refl _)
  | sge => dsimp only [CmpOp.evalBits, BitVec.sle]; exact decide_eq_true (Int.le_refl _)
  | _ => cases hr

private theorem cmpOp_isRefl_bool (o : CmpOp) (hr : o.isRefl = true) (v : Bool) :
    CmpOp.evalBool o v v = true := by
  cases o <;> cases v <;> first | rfl | cases hr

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
      exact ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _),
        (PEnv.updTup_lt ρ xs hlt).trans hρ⟩
    · rw [ite_eq_right hlt] at himp
      cases hg : getPArgAt rargs (i - baseD) with
      | none => rw [hg] at himp; cases himp
      | some p =>
        rcases p with ⟨t', a⟩
        rw [hg] at himp
        cases t' with
        | bool =>
          obtain ⟨hltm, v, hga, hupd⟩ := getPArgAt_pGoodArgs hArgs ρ baseD (i - baseD) hg
          have hvc := resolveBool?_sound hF hga (beq_iff_eq.mp himp)
          subst hvc
          have hi : baseD + (i - baseD) = i := by omega
          rw [hi] at hupd
          exact ⟨by omega, hupd⟩
        | bits _ | float _ | pair _ _ => cases himp
  | cmpBits o w l r =>
    dsimp only [factImpliedAtJump] at himp
    cases hl : substSymBits baseD rargs l with
    | none => rw [hl] at himp; cases himp
    | some l' =>
      cases hr : substSymBits baseD rargs r with
      | none => rw [hl, hr] at himp; cases himp
      | some r' =>
        rw [hl, hr] at himp; dsimp only at himp
        by_cases hrefl :
            (o.isRefl && symBitsBeq l' r' && (isParamSym baseD l || isParamSym baseD r)) = true
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hrefl
          rcases hrefl with ⟨⟨hor, heq⟩, hpl | hpr⟩
          · have hlreq := symBitsBeq_eq heq; subst hlreq
            obtain ⟨v, hv⟩ := substSymBits_param_eval hArgs hpl hl
            obtain ⟨hls, hle⟩ := substSymBits_eval hArgs hl hv
            obtain ⟨hrs, hre⟩ := substSymBits_eval hArgs hr hv
            exact ⟨hls, hrs, v, v, hle, hre, cmpOp_isRefl_bits o hor v⟩
          · have hlreq := symBitsBeq_eq heq; subst hlreq
            obtain ⟨v, hv⟩ := substSymBits_param_eval hArgs hpr hr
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
    | some l' =>
      cases hr : substFKey baseD rargs r with
      | none => rw [hl, hr] at himp; cases himp
      | some r' =>
        rw [hl, hr] at himp; dsimp only at himp
        by_cases hrefl :
            (o.isRefl && fKeyBeq l' r' && (isParamFKey baseD l || isParamFKey baseD r)) = true
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hrefl
          rcases hrefl with ⟨⟨hor, heq⟩, hpl | hpr⟩
          · have hlreq := fKeyBeq_iff_eq.mp heq; subst hlreq
            obtain ⟨v, hv⟩ := substFKey_param_eval hArgs hpl hl
            obtain ⟨hls, hle⟩ := substFKey_eval hArgs hl hv
            obtain ⟨hrs, hre⟩ := substFKey_eval hArgs hr hv
            exact ⟨hls, hrs, v, v, hle, hre, cmpOp_isRefl_bool o hor v⟩
          · have hlreq := fKeyBeq_iff_eq.mp heq; subst hlreq
            obtain ⟨v, hv⟩ := substFKey_param_eval hArgs hpr hr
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

private theorem fKeyScoped_sound {b : Nat} : {t : Ty} → {k : FKey t} →
    fKeyScoped b k = true → FKey.InScope b k
  | _, .imm _, _ => trivial
  | _, .var _, h => by dsimp only [FKey.InScope]; exact decide_eq_true_iff.1 h

private theorem symBitsScoped_sound {b : Nat} : {w : Nat} → {s : SymBits w} →
    symBitsScoped b s = true → SymBits.InScope b s
  | _, .fkey _, h => fKeyScoped_sound h
  | _, .ext _ _ _ _ _, h => fKeyScoped_sound h

private theorem BoolFact.Holds.of_agree {ρ₁ ρ₂ : PEnv} {b₀ b₁ b₂ : Nat} (_hle₁ : b₀ ≤ b₁)
    (hle₂ : b₀ ≤ b₂) (hagree : ∀ k, k < b₀ → ρ₂ k = ρ₁ k) :
    {f : BoolFact} → boolFactScoped b₀ f = true →
    BoolFact.Holds ρ₁ b₁ f → BoolFact.Holds ρ₂ b₂ f
  | .varEq i c, hsc, ⟨_, hρ⟩ => by
    have hi : i < b₀ := decide_eq_true_iff.1 hsc
    exact ⟨Nat.lt_of_lt_of_le hi hle₂, (hagree i hi).trans hρ⟩
  | .cmpBits o w l r, hsc, ⟨_, _, xl, xr, hxl, hxr, hc⟩ => by
    dsimp only [boolFactScoped] at hsc; rw [Bool.and_eq_true] at hsc
    have hl := symBitsScoped_sound hsc.1
    have hr := symBitsScoped_sound hsc.2
    exact ⟨SymBits.InScope.mono hle₂ hl, SymBits.InScope.mono hle₂ hr, xl, xr,
      (SymBits.eval_mono hagree hl).trans hxl,
      (SymBits.eval_mono hagree hr).trans hxr, hc⟩
  | .cmpBool o l r, hsc, ⟨_, _, xl, xr, hxl, hxr, hc⟩ => by
    dsimp only [boolFactScoped] at hsc; rw [Bool.and_eq_true] at hsc
    have hl := fKeyScoped_sound hsc.1
    have hr := fKeyScoped_sound hsc.2
    exact ⟨FKey.InScope.mono hle₂ hl, FKey.InScope.mono hle₂ hr, xl, xr,
      (FKey.eval_mono hagree hl).trans hxl,
      (FKey.eval_mono hagree hr).trans hxr, hc⟩

private theorem FactsOk.of_agree {ρ₁ ρ₂ : PEnv} {b₀ b₁ b₂ : Nat} (hle₁ : b₀ ≤ b₁) (hle₂ : b₀ ≤ b₂)
    (hagree : ∀ k, k < b₀ → ρ₂ k = ρ₁ k) {F : List BoolFact}
    (hsc : ∀ f ∈ F, boolFactScoped b₀ f = true) (hF : FactsOk ρ₁ b₁ F) :
    FactsOk ρ₂ b₂ F := fun f hf =>
  BoolFact.Holds.of_agree hle₁ hle₂ hagree (hsc f hf) (hF f hf)

private theorem FactsOk.of_updTup_scoped {ρ : PEnv} {b₀ b : Nat} (hb : b₀ ≤ b)
    {ts : List Ty} (xs : Tup Val ts) {F : List BoolFact}
    (hsc : ∀ f ∈ F, boolFactScoped b₀ f = true)
    (hF : FactsOk (PEnv.updTup ρ b xs) (b + ts.length) F) : FactsOk ρ b F :=
  hF.of_agree (Nat.le_trans hb (Nat.le_add_right b ts.length)) hb
    (fun _ hk => (PEnv.updTup_lt ρ xs (Nat.lt_of_lt_of_le hk hb)).symm) hsc

private theorem FactsOk.of_upd_scoped {ρ : PEnv} {b₀ b : Nat} (hb : b₀ ≤ b)
    {t : Ty} (v : Val t) {F : List BoolFact}
    (hsc : ∀ f ∈ F, boolFactScoped b₀ f = true)
    (hF : FactsOk (PEnv.upd ρ b v) (b + 1) F) : FactsOk ρ b F :=
  FactsOk.of_updTup_scoped (ts := [t]) hb (v, ()) hsc hF

/-! ### Part 3b: Shape equivalence (`PValShapeEq`) & validator simulation -/

/-- Type-independent shape equivalence of `PVal`s (`info` equal and `.imm c`/`.var _` match). -/
@[expose] public def PValShapeEq {V₁ V₂ : Ty → Type} {t : Ty}
    (p₁ : PVal V₁ t) (p₂ : PVal V₂ t) : Prop :=
  p₁.info = p₂.info ∧
  match p₁.out, p₂.out with
  | .imm c₁, .imm c₂ => c₁ = c₂
  | .var _, .var _ => True
  | _, _ => False

/-- Context induced by shape-equivalent `PVal` bindings, yielding `PRelG` directly. -/
public def shapeCtx {V₁ V₂ : Ty → Type} (G : Ctx (PVal V₁) (PVal V₂)) : Ctx V₁ V₂ :=
  G.filterMap fun ⟨t, p₁, p₂⟩ =>
    match p₁.out, p₂.out with
    | .var v₁, .var v₂ => some ⟨t, v₁, v₂⟩
    | _, _ => none

public theorem pRelG_of_shape {V₁ V₂ : Ty → Type} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) : PRelG (shapeCtx G) G := by
  intro ⟨t, p₁, p₂⟩ hp
  obtain ⟨hi, ho⟩ := hG _ hp
  refine ⟨?_, hi⟩
  cases h₁ : p₁.out <;> cases h₂ : p₂.out <;> rw [h₁, h₂] at ho
  · refine .var (List.mem_filterMap.2 ⟨⟨t, p₁, p₂⟩, hp, ?_⟩)
    dsimp only; rw [h₁, h₂]
  · contradiction
  · contradiction
  · subst ho; exact .imm _

public theorem PValShapeEq.cons_of {V₁ V₂ : Ty → Type} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) {t : Ty} {p₁ : PVal V₁ t} {p₂ : PVal V₂ t}
    (hp : PValShapeEq p₁ p₂) : ∀ q ∈ (⟨t, p₁, p₂⟩ :: G), PValShapeEq q.2.1 q.2.2
  | _, .head _ => hp
  | _, .tail _ hq => hG _ hq

public theorem PValShapeEq.append_tup {V₁ V₂ : Ty → Type} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) :
    {ts : List Ty} → {r₁ : Tup (PVal V₁) ts} → {r₂ : Tup (PVal V₂) ts} →
    TRel (fun _ => PValShapeEq) r₁ r₂ →
    ∀ q ∈ (Tup.zip r₁ r₂ ++ G), PValShapeEq q.2.1 q.2.2
  | [], (), (), .nil, _, hq => hG _ hq
  | _ :: _, (_, _), (_, _), .cons hr hs, q, hq =>
    PValShapeEq.cons_of (PValShapeEq.append_tup hG hs) hr q hq

private theorem PRelVal.shape {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {p₁ : PVal V₁ t} {p₂ : PVal V₂ t} (h : PRelVal G' p₁ p₂) : PValShapeEq p₁ p₂ := by
  refine ⟨h.2, ?_⟩
  rcases argRel_cases h.1 with ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]
  trivial

private theorem fresh_out {V : Ty → Type} (t : Ty) (v : V t) (k : Nat) :
    (PVal.fresh t v k).out = .var v := by cases t <;> rfl

public theorem freshPVals_shape {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → (xs₁ : Tup V₁ ts) → (xs₂ : Tup V₂ ts) → (next : Nat) →
    TRel (fun _ => PValShapeEq) (freshPVals ts xs₁ next) (freshPVals ts xs₂ next)
  | [], (), (), _ => .nil
  | t :: _, (_, _), (_, _), next =>
    .cons ⟨by cases t <;> rfl, by rw [fresh_out, fresh_out]; trivial⟩
      (freshPVals_shape _ _ (next + 1))

public theorem pRelG_shape_trel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} :
    {ts : List Ty} → {r₁ : Tup (PVal V₁) ts} → {r₂ : Tup (PVal V₂) ts} →
    TRel (fun _ => PRelVal G') r₁ r₂ → TRel (fun _ => PValShapeEq) r₁ r₂
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => .cons h.shape (pRelG_shape_trel hs)

public theorem pValShapeEq_freshOne {V₁ V₂ : Ty → Type} (t : Ty) (v₁ : V₁ t) (v₂ : V₂ t)
    (next : Nat) : PValShapeEq (PVal.fresh t v₁ next) (PVal.fresh t v₂ next) :=
  ⟨by cases t <;> rfl, by rw [fresh_out, fresh_out]; trivial⟩

public theorem pValShapeEq_refl {V : Ty → Type} {t : Ty} (p : PVal V t) : PValShapeEq p p :=
  ⟨rfl, by cases p.out <;> first | exact trivial | exact rfl⟩

private theorem pValShapeEq_of_toPVal {V₁ V₂ : Ty → Type} {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) {t : Ty} :
    {a₁ : Arg (PVal V₁) t} → {a₂ : Arg (PVal V₂) t} → ArgRel G t a₁ a₂ →
    PValShapeEq (toPVal a₁) (toPVal a₂)
  | .var _, .var _, .var hm => hG _ hm
  | .imm _, .imm _, .imm _ => ⟨rfl, rfl⟩

public theorem trel_toPVals_resolveBoolArgs_shape {V₁ V₂ : Ty → Type}
    {G : Ctx (PVal V₁) (PVal V₂)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) (F : List BoolFact) :
    {ts : List Ty} → {a₁ : Tup (Arg (PVal V₁)) ts} → {a₂ : Tup (Arg (PVal V₂)) ts} →
    TRel (ArgRel G) a₁ a₂ →
    TRel (fun _ => PValShapeEq) (toPVals (resolveBoolArgs F a₁)) (toPVals (resolveBoolArgs F a₂))
  | [], (), (), .nil => .nil
  | .bool :: _, (x₁, _), (x₂, _), .cons ha has => by
    dsimp only [resolveBoolArgs, toPVals]
    have hpr := pRelG_of_shape hG
    have hrb := argRel_resolveBoolArg_rel hpr F ha
    exact .cons hrb.shape (trel_toPVals_resolveBoolArgs_shape hG F has)
  | .bits _ :: _, (_, _), (_, _), .cons ha has =>
    .cons (pValShapeEq_of_toPVal hG ha) (trel_toPVals_resolveBoolArgs_shape hG F has)
  | .float _ :: _, (_, _), (_, _), .cons ha has =>
    .cons (pValShapeEq_of_toPVal hG ha) (trel_toPVals_resolveBoolArgs_shape hG F has)
  | .pair _ _ :: _, (_, _), (_, _), .cons ha has =>
    .cons (pValShapeEq_of_toPVal hG ha) (trel_toPVals_resolveBoolArgs_shape hG F has)

private theorem pValShapeEq_pFKey_eq {V₁ V₂ : Ty → Type} {t : Ty}
    {a₁ : Arg (PVal V₁) t} {a₂ : Arg (PVal V₂) t}
    (h : PValShapeEq (toPVal a₁) (toPVal a₂)) : pFKey a₁ = pFKey a₂ := by
  have hi : pInfo a₁ = pInfo a₂ := by cases a₁ <;> cases a₂ <;> exact h.1
  have ho := h.2
  dsimp only [pFKey]
  rw [hi]
  cases a₁ with
  | var p₁ =>
    cases a₂ with
    | var p₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₁ : p₁.out <;> cases h₂ : p₂.out <;> rw [h₁, h₂] at ho <;> dsimp only at ho <;>
        first | contradiction | rfl | (subst ho; rfl)
    | imm c₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₁ : p₁.out <;> rw [h₁] at ho <;> dsimp only at ho <;>
        first | contradiction | (subst ho; rfl)
  | imm c₁ =>
    cases a₂ with
    | var p₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₂ : p₂.out <;> rw [h₂] at ho <;> dsimp only at ho <;>
        first | contradiction | (subst ho; rfl)
    | imm c₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      subst ho; rfl

private theorem pValShapeEq_symBits_eq {V₁ V₂ : Ty → Type} {w : Nat}
    {a₁ : Arg (PVal V₁) (.bits w)} {a₂ : Arg (PVal V₂) (.bits w)}
    (h : PValShapeEq (toPVal a₁) (toPVal a₂)) : symBits? a₁ = symBits? a₂ := by
  have hi : pInfo a₁ = pInfo a₂ := by cases a₁ <;> cases a₂ <;> exact h.1
  have ho := h.2
  dsimp only [symBits?]
  rw [hi]
  cases a₁ with
  | var p₁ =>
    cases a₂ with
    | var p₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₁ : p₁.out <;> cases h₂ : p₂.out <;> rw [h₁, h₂] at ho <;> dsimp only at ho <;>
        first | contradiction | rfl | (subst ho; rfl)
    | imm c₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₁ : p₁.out <;> rw [h₁] at ho <;> dsimp only at ho <;>
        first | contradiction | (subst ho; rfl)
  | imm c₁ =>
    cases a₂ with
    | var p₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₂ : p₂.out <;> rw [h₂] at ho <;> dsimp only at ho <;>
        first | contradiction | (subst ho; rfl)
    | imm c₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      subst ho; rfl

private theorem pValShapeEq_resolveBool?_eq {V₁ V₂ : Ty → Type} (F : List BoolFact)
    {a₁ : Arg (PVal V₁) .bool} {a₂ : Arg (PVal V₂) .bool}
    (h : PValShapeEq (toPVal a₁) (toPVal a₂)) : resolveBool? F a₁ = resolveBool? F a₂ := by
  have hi : pInfo a₁ = pInfo a₂ := by cases a₁ <;> cases a₂ <;> exact h.1
  have ho := h.2
  dsimp only [resolveBool?]
  rw [hi]
  cases a₁ with
  | var p₁ =>
    cases a₂ with
    | var p₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₁ : p₁.out <;> cases h₂ : p₂.out <;> rw [h₁, h₂] at ho <;> dsimp only at ho <;>
        first | contradiction | rfl | (subst ho; rfl)
    | imm c₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₁ : p₁.out <;> rw [h₁] at ho <;> dsimp only at ho <;>
        first | contradiction | (subst ho; rfl)
  | imm c₁ =>
    cases a₂ with
    | var p₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      cases h₂ : p₂.out <;> rw [h₂] at ho <;> dsimp only at ho <;>
        first | contradiction | (subst ho; rfl)
    | imm c₂ =>
      dsimp only [toPVal, pOut] at ho ⊢
      subst ho; rfl

private theorem getPArgAt_shape_eq {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → {a₁ : Tup (Arg (PVal V₁)) ts} → {a₂ : Tup (Arg (PVal V₂)) ts} →
    TRel (fun _ => PValShapeEq) (toPVals a₁) (toPVals a₂) → (m : Nat) →
    ORel (fun p q => ∃ (h : p.1 = q.1), PValShapeEq (toPVal (h ▸ p.2)) (toPVal q.2))
      (getPArgAt a₁ m) (getPArgAt a₂ m)
  | [], (), (), .nil, _ => trivial
  | _ :: _, (_, _), (_, _), .cons h _, 0 => ⟨rfl, h⟩
  | _ :: _, (_, _), (_, _), .cons _ hs, m + 1 => getPArgAt_shape_eq hs m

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
      have hg := getPArgAt_shape_eq ha (i - baseD)
      cases h1 : getPArgAt a₁ (i - baseD) <;> cases h2 : getPArgAt a₂ (i - baseD) <;>
        rw [h1, h2] at hg <;> dsimp only [ORel] at hg
      rename_i p₁ p₂
      rcases p₁ with ⟨t₁, x₁⟩; rcases p₂ with ⟨t₂, x₂⟩
      rcases hg with ⟨ht, hsh⟩
      dsimp only at ht hsh
      subst ht
      dsimp only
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
        have hg := getPArgAt_shape_eq ha (i - baseD)
        cases h1 : getPArgAt a₁ (i - baseD) <;> cases h2 : getPArgAt a₂ (i - baseD) <;>
          rw [h1, h2] at hg <;> dsimp only [ORel] at hg
        rename_i p₁ p₂
        rcases p₁ with ⟨t₁, x₁⟩; rcases p₂ with ⟨t₂, x₂⟩
        rcases hg with ⟨ht, hsh⟩
        dsimp only at ht hsh
        subst ht
        cases t₁ with
        | bits w' =>
          dsimp only
          by_cases hw : w' = w
          · subst hw; rw [dite_eq_left rfl, dite_eq_left rfl]; exact pValShapeEq_symBits_eq hsh
          · rw [dite_eq_right hw, dite_eq_right hw]
        | bool | float _ | pair _ _ => rfl
  | ext kind m _ hle src =>
    dsimp only [substSymBits]
    rw [substFKey_shape_eq baseD ha src]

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
      have hg := getPArgAt_shape_eq ha (i - baseD)
      cases h1 : getPArgAt a₁ (i - baseD) <;> cases h2 : getPArgAt a₂ (i - baseD) <;>
        rw [h1, h2] at hg <;> dsimp only [ORel] at hg
      rename_i p₁ p₂
      rcases p₁ with ⟨t₁, x₁⟩; rcases p₂ with ⟨t₂, x₂⟩
      rcases hg with ⟨ht, hsh⟩
      dsimp only at ht hsh
      subst ht
      cases t₁ with
      | bool => dsimp only; rw [pValShapeEq_resolveBool?_eq F hsh]
      | bits _ | float _ | pair _ _ => rfl
  | cmpBits o w l r =>
    dsimp only [factImpliedAtJump]
    rw [substSymBits_shape_eq baseD ha l, substSymBits_shape_eq baseD ha r]
  | cmpBool o l r =>
    dsimp only [factImpliedAtJump]
    rw [substFKey_shape_eq baseD ha l, substFKey_shape_eq baseD ha r]

public theorem factsImpliedAtJump_shape_eq {V₁ V₂ : Ty → Type} (baseD : Nat) (F : List BoolFact)
    {ts : List Ty} {a₁ : Tup (Arg (PVal V₁)) ts} {a₂ : Tup (Arg (PVal V₂)) ts}
    (ha : TRel (fun _ => PValShapeEq) (toPVals a₁) (toPVals a₂)) (reqFacts : List BoolFact) :
    factsImpliedAtJump baseD F a₁ reqFacts = factsImpliedAtJump baseD F a₂ reqFacts := by
  dsimp only [factsImpliedAtJump]
  induction reqFacts with
  | nil => rfl
  | cons f rest ih =>
    rw [List.all_cons, List.all_cons, factImpliedAtJump_shape_eq baseD F ha f, ih]

/-- Label target compatibility for `validateCrossTail` / `validateCrossInlineHead` equivalence. -/
@[expose] public def CrossLabelShape {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)) : Prop :=
  ∀ q ∈ D, q.2.1.target.baseD = q.2.2.target.baseD ∧
    q.2.1.target.reqFacts = q.2.2.target.reqFacts

private theorem CrossLabelShape.plainNone {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (next : Nat) : (sig : List (List Ty)) →
    CrossLabelShape (Tup.zip (plainCrossLabelsNone (V := V₁) (L := L₁) (rs := rs) next sig)
      (plainCrossLabelsNone (V := V₂) (L := L₂) (rs := rs) next sig))
  | [], _, hq => nomatch hq
  | _ :: sig, _, hq => by
    cases hq with
    | head => exact ⟨rfl, rfl⟩
    | tail _ hq' => exact CrossLabelShape.plainNone next sig _ hq'

public theorem CrossLabelShape.plainNoneSome {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (next : Nat) : {sig : List (List Ty)} → (Js : Tup L₂ sig) →
    CrossLabelShape (Tup.zip (plainCrossLabelsNone (V := V₁) (L := L₁) (rs := rs) next sig)
      (plainCrossLabelsSome (V := V₂) (rs := rs) next Js))
  | [], (), _, hq => nomatch hq
  | _ :: _, (_, Js), _, hq => by
    cases hq with
    | head => exact ⟨rfl, rfl⟩
    | tail _ hq' => exact CrossLabelShape.plainNoneSome next Js _ hq'

private theorem CrossLabelShape.plainSome {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) : {sig : List (List Ty)} → (Js : Tup L sig) →
    CrossLabelShape (Tup.zip (plainCrossLabelsSome (V := V) (rs := rs) next Js)
      (plainCrossLabelsSome (V := V) (rs := rs) next Js))
  | [], (), _, hq => nomatch hq
  | _ :: _, (_, Js), _, hq => by
    cases hq with
    | head => exact ⟨rfl, rfl⟩
    | tail _ hq' => exact CrossLabelShape.plainSome next Js _ hq'

public theorem CrossLabelShape.append {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {D₁ D₂ : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (h₁ : CrossLabelShape D₁) (h₂ : CrossLabelShape D₂) : CrossLabelShape (D₁ ++ D₂) :=
  fun q hq => (List.mem_append.1 hq).elim (h₁ q) (h₂ q)

private theorem validateCrossTail_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => validateCrossTail next F (k res))
        (fun _ wrap => validateCrossTail (next + ts.length) F (k (wrap (noneOptTup ts)))) := by
  cases h : pcStep op F next <;>
    (delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]; rw [h])

private theorem validateCrossTail_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossTail next F (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (validateCrossTail next (pushFacts (pInfo c).tf F) t &&
          validateCrossTail next (pushFacts (pInfo c).ff F) e)
        (fun bv => Bool.casesOn bv (validateCrossTail next F e) (validateCrossTail next F t)) := by
  cases h : resolveBool? F c with
  | none => delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]; rw [h]
  | some bv =>
    cases bv <;> (delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]; rw [h])

private theorem validateCrossTail_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (j : CrossLabel V L rs ts)
    (args : Tup (Arg (PVal (CTOptV V))) ts) :
    validateCrossTail next F (.jump j args) =
      (j.target.baseD ≤ next &&
        factsImpliedAtJump j.target.baseD F (resolveBoolArgs F args) j.target.reqFacts) := rfl

private theorem validateCrossTail_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs}
    (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ G, PValShapeEq p.2.1 p.2.2) → CrossLabelShape D →
    ∀ next F, validateCrossTail next F e₁ = validateCrossTail next F e₂ := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro hG hD next F
    cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      have hrel := pcStep_rel (pRelG_of_shape hG) F next code hargs
      rw [validateCrossTail_let, validateCrossTail_let]
      dsimp only [pcStep]
      generalize pcStepAux code args₁ F next = st₁ at hrel ⊢
      generalize pcStepAux code args₂ F next = st₂ at hrel ⊢
      cases hrel with
      | elim hr =>
        exact ih _ _ (PValShapeEq.append_tup hG (pRelG_shape_trel hr)) hD next F
      | emit _ hw =>
        exact ih _ _ (PValShapeEq.append_tup hG (pRelG_shape_trel (hw _ _))) hD
          (next + ts.length) F
  | roAddr _ _ ih =>
    intro hG hD next F
    exact ih _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne i64 _ _ next)) hD (next + 1) F
  | load t _ _ ih =>
    intro hG hD next F
    exact ih _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne t _ _ next)) hD (next + 1) F
  | store _ _ _ ih => intro hG hD next F; exact ih hG hD next F
  | call _ _ _ ih =>
    intro hG hD next F
    exact ih _ _ (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup _) (noneOptTup _) next))
      hD (next + _) F
  | callTable _ _ _ _ ih =>
    intro hG hD next F
    exact ih _ _ (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup _) (noneOptTup _) next))
      hD (next + _) F
  | stackalloc _ _ _ _ _ _ => intro _ _ _ _; rfl
  | @jnz _ _ c₁ c₂ _ _ _ _ hc _ _ iht ihe =>
    intro hG hD next F
    have hpr := pRelG_of_shape hG
    rw [validateCrossTail_jnz, validateCrossTail_jnz]
    rw [pRelArg_resolveBool?_eq hpr F hc]
    cases resolveBool? F c₂ with
    | none =>
      dsimp only
      rw [(argRel_pRel hpr hc).2, iht hG hD next _, ihe hG hD next _]
    | some bv =>
      cases bv with | false => exact ihe hG hD next F | true => exact iht hG hD next F
  | jump hj hargs =>
    intro hG hD next F
    obtain ⟨hb, hr⟩ := hD _ hj
    dsimp only at hb hr
    rw [validateCrossTail_jump, validateCrossTail_jump]
    rw [hb, hr, factsImpliedAtJump_shape_eq _ F (trel_toPVals_resolveBoolArgs_shape hG F hargs)]
  | ret _ | exit _ _ | hlt => intro _ _ _ _; rfl
  | group _ _ _ _ => intro _ _ _ _; rfl

private theorem validateCrossTailB_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} :
    {sig : List (List Ty)} →
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig} →
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig} →
    WfB G D bs₁ bs₂ →
    (∀ p ∈ G, PValShapeEq p.2.1 p.2.2) → CrossLabelShape D →
    ∀ next F, validateCrossTailB next F bs₁ = validateCrossTailB next F bs₂
  | [], .nil, .nil, .nil, _, _, _, _ => rfl
  | ts :: _, .cons _ _, .cons _ _, .cons hb hbs, hG, hD, next, F => by
    dsimp only [validateCrossTailB]
    have h1 := validateCrossTail_eq (hb (freshPVals ts (noneOptTup ts) next)
      (freshPVals ts (noneOptTup ts) next))
      (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup ts) (noneOptTup ts) next))
      hD (next + ts.length) F
    rw [h1, validateCrossTailB_eq hbs hG hD next F]

public theorem validateCrossInlineHead_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} :
    (fuel : Nat) →
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} →
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} →
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs} →
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs} →
    Wf G D e₁ e₂ → (∀ p ∈ G, PValShapeEq p.2.1 p.2.2) → CrossLabelShape D →
    ∀ next F, validateCrossInlineHead fuel next F e₁ = validateCrossInlineHead fuel next F e₂
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, G, D, _, _, hwf, hG, hD, next, F => by
    cases hwf with
    | @let_ _ _ ts _ _ k₁ k₂ hop hk =>
      cases hop with
      | mk code hargs =>
        have hrel := pcStep_rel (pRelG_of_shape hG) F next code hargs
        dsimp only [validateCrossInlineHead, pcStep]
        generalize pcStepAux code _ F next = st₁ at hrel ⊢
        generalize pcStepAux code _ F next = st₂ at hrel ⊢
        cases hrel with
        | elim hr =>
          exact validateCrossInlineHead_eq fuel (hk _ _)
            (PValShapeEq.append_tup hG (pRelG_shape_trel hr)) hD next F
        | emit _ hw =>
          exact validateCrossInlineHead_eq fuel (hk _ _)
            (PValShapeEq.append_tup hG (pRelG_shape_trel (hw _ _))) hD (next + ts.length) F
    | @group _ _ innerSig b₁ b₂ k₁ k₂ hb hk =>
      dsimp only [validateCrossInlineHead]
      have hD' : CrossLabelShape
          (Tup.zip (plainCrossLabelsNone (V := V₁) (L := L₁) (rs := rs) next innerSig)
            (plainCrossLabelsNone (V := V₂) (L := L₂) (rs := rs) next innerSig) ++ D) :=
        (CrossLabelShape.plainNone next innerSig).append hD
      rw [validateCrossTailB_eq (hb _ _) hG hD' next F,
        validateCrossInlineHead_eq fuel (hk _ _) hG hD' next F]
    | jnz hc ht he =>
      have hpr := pRelG_of_shape hG
      dsimp only [validateCrossInlineHead]
      rw [pRelArg_resolveBool?_eq hpr F hc]
      cases resolveBool? F _ with
      | none => rfl
      | some b =>
        cases b with
        | true => exact validateCrossTail_eq ht hG hD next F
        | false => exact validateCrossTail_eq he hG hD next F
    | roAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _ | stackalloc _ _ _ _
    | jump _ _ | ret _ | exit _ _ | hlt => rfl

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
    {rs : List Ty} (next : Nat) (bfs : List (List BoolFact)) : (sig : List (List Ty)) →
    CrossLabelSim (Tup.zip (buildCrossValidTargets (V := V₁) (L := L₁) (rs := rs) next bfs sig)
      (buildCrossValidTargets (V := V₂) (L := L₂) (rs := rs) next bfs sig))
  | [] => by constructor <;> intro _ hq <;> exact nomatch hq
  | _ :: sig => by
    have ih := buildCrossValidTargets_sim (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂) (rs := rs)
      next bfs.tail sig
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · cases hq with | head => exact ⟨rfl, rfl⟩ | tail _ hq' => exact ih.1 _ hq'
    · cases hq with | head => intro _ _ _ _ _; rfl | tail _ hq' => exact ih.2 _ hq'

public theorem buildCrossValidTargets_targets_sim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} (next : Nat) (bfs : List (List BoolFact)) :
    {sig : List (List Ty)} → (Js : Tup L₂ sig) →
    CrossLabelSim (Tup.zip (buildCrossValidTargets (V := V₁) (L := L₁) (rs := rs) next bfs sig)
      (buildCrossTargets (V := V₂) (rs := rs) next bfs Js))
  | [], () => by constructor <;> intro _ hq <;> exact nomatch hq
  | _ :: _, (_, Js) => by
    have ih := buildCrossValidTargets_targets_sim (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂)
      (rs := rs) next bfs.tail Js
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · cases hq with | head => exact ⟨rfl, rfl⟩ | tail _ hq' => exact ih.1 _ hq'
    · cases hq with | head => intro _ _ _ _ _; rfl | tail _ hq' => exact ih.2 _ hq'

public theorem attachCrossInlines_sim {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (hG : ∀ p ∈ G, PValShapeEq p.2.1 p.2.2) (hD : CrossLabelShape D) :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig} →
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig} →
    WfB G D bs₁ bs₂ →
    (ls₁ : Tup (CrossLabel V₁ L₁ rs) sig) → (ls₂ : Tup (CrossLabel V₂ L₂ rs) sig) →
    CrossLabelSim (Tup.zip ls₁ ls₂) →
    CrossLabelSim (Tup.zip (attachCrossInlines blkInl bs₁ ls₁) (attachCrossInlines blkInl bs₂ ls₂))
  | _, [], .nil, .nil, _, (), (), _ => by constructor <;> intro _ hq <;> exact nomatch hq
  | [], _ :: _, .cons _ bs₁, .cons _ bs₂, .cons _ hbs, (l₁, ls₁), (l₂, ls₂), hls => by
    have ih := attachCrossInlines_sim hG hD [] hbs ls₁ ls₂
      ⟨fun q hq => hls.1 q (.tail _ hq), fun q hq => hls.2 q (.tail _ hq)⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · cases hq with | head => exact hls.1 _ List.mem_cons_self | tail _ hq' => exact ih.1 _ hq'
    · cases hq with | head => exact hls.2 _ List.mem_cons_self | tail _ hq' => exact ih.2 _ hq'
  | inl :: inls, _ :: _, .cons b₁ bs₁, .cons b₂ bs₂, .cons hb hbs, (l₁, ls₁), (l₂, ls₂), hls => by
    have ih := attachCrossInlines_sim hG hD inls hbs ls₁ ls₂
      ⟨fun q hq => hls.1 q (.tail _ hq), fun q hq => hls.2 q (.tail _ hq)⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · cases hq with
      | head =>
        cases inl <;> dsimp only [tryMakeCrossInline] <;> exact hls.1 _ List.mem_cons_self
      | tail _ hq' => exact ih.1 _ hq'
    · cases hq with
      | head =>
        intro F next a₁ a₂ ha
        cases inl
        · exact hls.2 _ List.mem_cons_self F next a₁ a₂ ha
        · have heq := validateCrossInlineHead_eq 16 (hb a₁ a₂)
            (PValShapeEq.append_tup hG ha) hD next (F.filter (boolFactScoped next))
          change ((tryMakeCrossInline true b₁ l₁).inline? F next a₁).isSome =
            ((tryMakeCrossInline true b₂ l₂).inline? F next a₂).isSome
          dsimp only [tryMakeCrossInline]
          rw [Bool.not_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
          dsimp only
          cases h1 : validateCrossInlineHead 16 next (F.filter (boolFactScoped next)) (b₁ a₁) <;>
            cases h2 : validateCrossInlineHead 16 next (F.filter (boolFactScoped next)) (b₂ a₂) <;>
            rw [h1, h2] at heq
          · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; rfl
          · cases heq
          · cases heq
          · rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      | tail _ hq' => exact ih.2 _ hq'

private theorem blocks_get_here {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {sig : List (List Ty)} (b : Tup V ts → Expr V L rs) (bs : Blocks V L rs sig) :
    (Blocks.cons b bs).get Member.here = b := rfl

private theorem validateCrossPlanB_cons {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {sig : List (List Ty)} (next : Nat) (bfs : List (List BoolFact))
    (pb : CrossPlan) (pbs : CrossPlanB)
    (b : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) :
    validateCrossPlanB next bfs (.cons pb pbs) (.cons b bs) =
      (validateCrossPlan (next + ts.length) (bfs.headD []) pb
          (b (freshPVals ts (noneOptTup ts) next)) &&
        validateCrossPlanB next bfs.tail pbs bs) := rfl

private theorem validateCrossPlan_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node1 pk) (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => validateCrossPlan next F pk (k res))
        (fun _ wrap => validateCrossPlan (next + ts.length) F pk (k (wrap (noneOptTup ts)))) := by
  cases h : pcStep op F next <;>
    (delta validateCrossPlan; dsimp only [CrossPlan.brecOn, validateCrossPlan._f]; rw [h])

private theorem validateCrossPlan_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pt pe : CrossPlan) (c : Arg (PVal (CTOptV V)) .bool)
    (t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    validateCrossPlan next F (.node2 pt pe) (.jnz c t e) =
      Option.casesOn (resolveBool? F c)
        (validateCrossPlan next (pushFacts (pInfo c).tf F) pt t &&
          validateCrossPlan next (pushFacts (pInfo c).ff F) pe e)
        (fun bv => Bool.casesOn bv
          (validateCrossPlan next F pe e) (validateCrossPlan next F pt t)) := by
  cases h : resolveBool? F c with
  | none =>
    delta validateCrossPlan; dsimp only [CrossPlan.brecOn, validateCrossPlan._f]; rw [h]
  | some bv =>
    cases bv <;>
      (delta validateCrossPlan; dsimp only [CrossPlan.brecOn, validateCrossPlan._f]; rw [h])

private theorem validateCrossPlan_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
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
    cases h : j.inline? F next (toPVals (resolveBoolArgs F args)) <;>
      (delta validateCrossPlan; dsimp only [CrossPlan.brecOn, validateCrossPlan._f];
        rw [h, ite_eq_left rfl])

private theorem validateCrossPlan_group {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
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

private theorem validateCrossPlanB_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) (pbs : CrossPlanB) :
    {sig : List (List Ty)} →
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig} →
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig} →
    (∀ {ts} (i : Member ts sig) pb fs (a₁ : Tup (PVal (CTOptV V₁)) ts)
        (a₂ : Tup (PVal (CTOptV V₂)) ts),
      TRel (fun _ => PValShapeEq) a₁ a₂ →
      validateCrossPlan (next + ts.length) fs pb (bs₁.get i a₁) =
        validateCrossPlan (next + ts.length) fs pb (bs₂.get i a₂)) →
    validateCrossPlanB next bfs pbs bs₁ = validateCrossPlanB next bfs pbs bs₂
  | [], .nil, .nil, _ => by cases pbs <;> rfl
  | _ :: _, .cons _ _, .cons _ _, h => by
    cases pbs with
    | nil => rfl
    | cons pb pbs =>
      rw [validateCrossPlanB_cons, validateCrossPlanB_cons]
      have h1 := h .here pb (bfs.headD []) _ _ (freshPVals_shape (noneOptTup _) (noneOptTup _) next)
      rw [blocks_get_here, blocks_get_here] at h1
      rw [h1, validateCrossPlanB_eq next bfs.tail pbs (fun i => h (.there i))]

private theorem validateCrossPlan_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs}
    (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ G, PValShapeEq p.2.1 p.2.2) → CrossLabelSim D →
    ∀ next F plan, validateCrossPlan next F plan e₁ = validateCrossPlan next F plan e₂ := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro hG hD next F plan
    cases plan with
    | node1 pk =>
      cases hop with
      | @mk sig _ code args₁ args₂ hargs =>
        have hrel := pcStep_rel (pRelG_of_shape hG) F next code hargs
        rw [validateCrossPlan_let, validateCrossPlan_let]; dsimp only [pcStep]
        generalize pcStepAux code args₁ F next = st₁ at hrel ⊢
        generalize pcStepAux code args₂ F next = st₂ at hrel ⊢
        cases hrel with
        | elim hr => exact ih _ _ (PValShapeEq.append_tup hG (pRelG_shape_trel hr)) hD next F pk
        | emit _ hw =>
          exact ih _ _ (PValShapeEq.append_tup hG (pRelG_shape_trel (hw _ _))) hD
            (next + ts.length) F pk
    | _ => rfl
  | roAddr _ _ ih =>
    intro hG hD next F plan
    cases plan with
    | node1 pk =>
      exact ih _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne i64 _ _ next)) hD (next + 1) F pk
    | _ => rfl
  | load t _ _ ih =>
    intro hG hD next F plan
    cases plan with
    | node1 pk =>
      exact ih _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne t _ _ next)) hD (next + 1) F pk
    | _ => rfl
  | store _ _ _ ih =>
    intro hG hD next F plan
    cases plan with | node1 pk => exact ih hG hD next F pk | _ => rfl
  | call _ _ _ ih =>
    intro hG hD next F plan
    cases plan with
    | node1 pk =>
      exact ih _ _ (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup _) (noneOptTup _) next))
        hD (next + _) F pk
    | _ => rfl
  | callTable _ _ _ _ ih =>
    intro hG hD next F plan
    cases plan with
    | node1 pk =>
      exact ih _ _ (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup _) (noneOptTup _) next))
        hD (next + _) F pk
    | _ => rfl
  | @stackalloc _ _ _ _ ts _ _ _ _ _ _ ihb ihk =>
    intro hG hD next F plan
    cases plan with
    | node2 pb pk =>
      have hDb : CrossLabelSim
          ([⟨ts, (⟨⟨none, next, []⟩, fun _ _ _ => none⟩ : CrossLabel V₁ L₁ rs ts),
            (⟨⟨none, next, []⟩, fun _ _ _ => none⟩ : CrossLabel V₂ L₂ rs ts)⟩] :
            Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)) :=
        ⟨(fun q hq => by rcases List.mem_singleton.1 hq with rfl; exact ⟨rfl, rfl⟩),
         (fun q hq _ _ _ _ _ => by rcases List.mem_singleton.1 hq with rfl; rfl)⟩
      dsimp only [validateCrossPlan]
      rw [ihb _ _ _ _ (PValShapeEq.cons_of hG (pValShapeEq_freshOne i64 _ _ next)) hDb (next + 1)
          F pb,
        ihk _ _ (PValShapeEq.append_tup hG (freshPVals_shape (noneOptTup _) (noneOptTup _) next))
          hD (next + _) F pk]
    | _ => rfl
  | jnz hc _ _ iht ihe =>
    intro hG hD next F plan
    cases plan with
    | node2 pt pe =>
      have hpr := pRelG_of_shape hG
      rw [validateCrossPlan_jnz, validateCrossPlan_jnz]
      rw [pRelArg_resolveBool?_eq hpr F hc]
      cases resolveBool? F _ <;> dsimp only
      · rw [(argRel_pRel hpr hc).2, iht hG hD next _ pt, ihe hG hD next _ pe]
      · next bv =>
        cases bv with | false => exact ihe hG hD next F pe | true => exact iht hG hD next F pt
    | _ => rfl
  | jump hj hargs =>
    intro hG hD next F plan
    cases plan with
    | jump tryInl =>
      obtain ⟨hb, hr⟩ := hD.1 _ hj
      have hsh := trel_toPVals_resolveBoolArgs_shape hG F hargs
      rw [validateCrossPlan_jump, validateCrossPlan_jump]
      dsimp only
      rw [hb, hr, factsImpliedAtJump_shape_eq _ F hsh]
      cases tryInl
      · rfl
      · dsimp only
        have his := hD.2 _ hj F next _ _ hsh
        cases h1 : (_ : CrossLabel V₁ L₁ rs _).inline? _ _ _ <;>
          cases h2 : (_ : CrossLabel V₂ L₂ rs _).inline? _ _ _ <;>
          rw [h1] at his <;> rw [h2] at his <;> first | rfl | exact False.elim (by cases his)
    | _ => rfl
  | ret _ | exit _ _ | hlt =>
    intro _ _ _ _ plan; cases plan <;> rfl
  | @group G D sig b₁ b₂ k₁ k₂ hb _ ihb ihk =>
    intro hG hD next F plan
    cases plan with
    | group blkFacts blkInl pbs pk =>
      rw [validateCrossPlan_group, validateCrossPlan_group]
      dsimp only
      have hNoSim : CrossLabelSim (Tup.zip
          (buildCrossValidTargets (V := V₁) (L := L₁) (rs := rs) next blkFacts sig)
          (buildCrossValidTargets (V := V₂) (L := L₂) (rs := rs) next blkFacts sig)) :=
        buildCrossValidTargets_sim next blkFacts sig
      have hBodySim := attachCrossInlines_sim hG (hNoSim.1.append hD.1) blkInl (hb _ _) _ _ hNoSim
      have hD' := hBodySim.append hD
      rw [validateCrossPlanB_eq next blkFacts pbs (fun i pb fs a₁ a₂ ha =>
          ihb _ _ i a₁ a₂ (PValShapeEq.append_tup hG ha) hD' (next + _) fs pb),
        ihk _ _ hG hD' next F pk]
    | _ => rfl

public theorem freshOptPVals_shape {V₁ V₂ : Ty → Type} :
    {ts : List Ty} → (xs₁ : Tup V₁ ts) → (xs₂ : Tup V₂ ts) → (next : Nat) →
    ∀ p ∈ Tup.zip (freshOptPVals ts xs₁ next) (freshOptPVals ts xs₂ next), PValShapeEq p.2.1 p.2.2
  | [], (), (), _, _, hp => nomatch hp
  | _ :: _, (_, _), (_, _), next, _, hp => by
    cases hp with
    | head => exact pValShapeEq_freshOne _ _ _ next
    | tail _ hp' => exact freshOptPVals_shape _ _ (next + 1) _ hp'

/-! ### Part 3c: Relational well-formedness (`*_wf`) -/

/-- Value relation on `PVal (CTOptV V)` disallowing `.var none`. -/
private def OptPRelVal {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂) {t : Ty}
    (a₁ : PVal (CTOptV V₁) t) (a₂ : PVal (CTOptV V₂) t) : Prop :=
  OptArgRel G' t a₁.out a₂.out ∧ a₁.info = a₂.info

/-- Context invariant for `OptPRelVal`. -/
private def OptPRelG {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂)
    (G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))) : Prop :=
  ∀ p ∈ G, OptPRelVal G' p.2.1 p.2.2

/-- Lift a real context `G' : Ctx V₁ V₂` to `Ctx (CTOptV V₁) (CTOptV V₂)`. -/
private def liftOptCtx {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂) : Ctx (CTOptV V₁) (CTOptV V₂) :=
  G'.map fun p => ⟨p.1, some p.2.1, some p.2.2⟩

private theorem argRel_liftOptCtx_iff {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {a₁ : Arg (CTOptV V₁) t} {a₂ : Arg (CTOptV V₂) t} :
    ArgRel (liftOptCtx G') t a₁ a₂ ↔ OptArgRel G' t a₁ a₂ := by
  constructor
  · intro h
    cases h with
    | var hm =>
      rcases List.mem_map.1 hm with ⟨⟨t', x₁, x₂⟩, hm', heq⟩
      cases heq
      exact .var hm'
    | imm c => exact .imm c
  · intro h
    cases h with
    | var hm => exact .var (List.mem_map.2 ⟨⟨_, _, _⟩, hm, rfl⟩)
    | imm c => exact .imm c

private theorem pRelG_of_opt {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G) :
    PRelG (liftOptCtx G') G := fun p hp =>
  ⟨argRel_liftOptCtx_iff.2 (hG p hp).1, (hG p hp).2⟩

private theorem liftOptCtx_append_tup {V₁ V₂ : Ty → Type} (G' : Ctx V₁ V₂) :
    {ts : List Ty} → (xs₁ : Tup V₁ ts) → (xs₂ : Tup V₂ ts) →
    liftOptCtx (Tup.zip xs₁ xs₂ ++ G') =
      Tup.zip (toOptTup xs₁) (toOptTup xs₂) ++ liftOptCtx G'
  | [], (), () => rfl
  | _ :: _, (_, xs₁), (_, xs₂) => congrArg (_ :: ·) (liftOptCtx_append_tup G' xs₁ xs₂)

private theorem optPRelVal_of_lift {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {a₁ : PVal (CTOptV V₁) t} {a₂ : PVal (CTOptV V₂) t} (h : PRelVal (liftOptCtx G') a₁ a₂) :
    OptPRelVal G' a₁ a₂ :=
  ⟨argRel_liftOptCtx_iff.1 h.1, h.2⟩

private theorem optPRelG_of_trel_lift {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} :
    {ts : List Ty} → {r₁ : Tup (PVal (CTOptV V₁)) ts} → {r₂ : Tup (PVal (CTOptV V₂)) ts} →
    TRel (fun _ => PRelVal (liftOptCtx G')) r₁ r₂ → TRel (fun _ => OptPRelVal G') r₁ r₂
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => .cons (optPRelVal_of_lift h) (optPRelG_of_trel_lift hs)

private theorem OptPRelVal.weaken {V₁ V₂ : Ty → Type} {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {a₁ : PVal (CTOptV V₁) t} {a₂ : PVal (CTOptV V₂) t} (h : OptPRelVal G₁ a₁ a₂) :
    OptPRelVal G₂ a₁ a₂ :=
  ⟨h.1.weaken hsub, h.2⟩

private theorem OptPRelG.weaken {V₁ V₂ : Ty → Type} {G₁ G₂ : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G₁ G)
    (hsub : ∀ p ∈ G₁, p ∈ G₂) : OptPRelG G₂ G :=
  fun p hp => (hG p hp).weaken hsub

private theorem OptPRelG.cons {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G)
    {t : Ty} {a₁ : PVal (CTOptV V₁) t} {a₂ : PVal (CTOptV V₂) t} (ha : OptPRelVal G' a₁ a₂) :
    OptPRelG G' (⟨t, a₁, a₂⟩ :: G)
  | _, .head _ => ha
  | _, .tail _ hp => hG _ hp

private theorem OptPRelG.append_tup {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G) :
    {ts : List Ty} → {r₁ : Tup (PVal (CTOptV V₁)) ts} → {r₂ : Tup (PVal (CTOptV V₂)) ts} →
    TRel (fun _ => OptPRelVal G') r₁ r₂ → OptPRelG G' (Tup.zip r₁ r₂ ++ G)
  | [], (), (), .nil => hG
  | _ :: _, (_, _), (_, _), .cons hr hs => (OptPRelG.append_tup hG hs).cons hr

private theorem OptPRelVal.shape {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {t : Ty}
    {a₁ : PVal (CTOptV V₁) t} {a₂ : PVal (CTOptV V₂) t} (h : OptPRelVal G' a₁ a₂) :
    PValShapeEq a₁ a₂ := by
  refine ⟨h.2, ?_⟩
  rcases argRel_cases (argRel_liftOptCtx_iff.2 h.1) with ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
    rw [h1, h2]
  trivial

private theorem optPRelVal_trel_shape {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} :
    {ts : List Ty} → {r₁ : Tup (PVal (CTOptV V₁)) ts} → {r₂ : Tup (PVal (CTOptV V₂)) ts} →
    TRel (fun _ => OptPRelVal G') r₁ r₂ → TRel (fun _ => PValShapeEq) r₁ r₂
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => .cons h.shape (optPRelVal_trel_shape hs)

private theorem optPRelG_shape {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G) :
    ∀ p ∈ G, PValShapeEq p.2.1 p.2.2 := fun p hp => (hG p hp).shape

private theorem trel_toRealArgs?_of_lift {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {ts : List Ty}
    {a₁ : Tup (Arg (CTOptV V₁)) ts} {a₂ : Tup (Arg (CTOptV V₂)) ts}
    (ha : TRel (ArgRel (liftOptCtx G')) a₁ a₂) :
    ∃ r₁ r₂, toRealArgs? a₁ = some r₁ ∧ toRealArgs? a₂ = some r₂ ∧ TRel (ArgRel G') r₁ r₂ :=
  trel_toRealArgs?_rel (TRel.mono (fun _ _ _ h => argRel_liftOptCtx_iff.1 h) ha)

private theorem toRealOp?_rel {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂} {ts : List Ty}
    {op₁ : Op (CTOptV V₁) ts} {op₂ : Op (CTOptV V₂) ts} (hop : OpRel (liftOptCtx G') op₁ op₂) :
    ∃ r₁ r₂, toRealOp? op₁ = some r₁ ∧ toRealOp? op₂ = some r₂ ∧ OpRel G' r₁ r₂ := by
  cases hop with
  | mk code hargs =>
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift hargs
    exact ⟨⟨code, r₁⟩, ⟨code, r₂⟩,
      by dsimp only [toRealOp?]; rw [hr₁]; rfl,
      by dsimp only [toRealOp?]; rw [hr₂]; rfl, .mk code hr⟩

public theorem tupPOutReal?_eq_toRealArgs?_tupPOut {V : Ty → Type} :
    {ts : List Ty} → (a : Tup (Arg (PVal (CTOptV V))) ts) →
    tupPOutReal? a = toRealArgs? (tupPOut a)
  | [], () => rfl
  | _ :: _, (x, xs) => by
    dsimp only [tupPOutReal?, tupPOut, tupMapArg, toRealArgs?]
    rw [tupPOutReal?_eq_toRealArgs?_tupPOut xs]

private theorem trel_toPVals_resolveBoolArgs_opt {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G) (F : List BoolFact) :
    {ts : List Ty} → {a₁ : Tup (Arg (PVal (CTOptV V₁))) ts} →
    {a₂ : Tup (Arg (PVal (CTOptV V₂))) ts} → TRel (ArgRel G) a₁ a₂ →
    TRel (fun _ => OptPRelVal G')
      (toPVals (resolveBoolArgs F a₁)) (toPVals (resolveBoolArgs F a₂))
  | [], (), (), .nil => .nil
  | .bool :: _, (x₁, _), (x₂, _), .cons ha has => by
    dsimp only [resolveBoolArgs, toPVals]
    have hrb := argRel_resolveBoolArg_rel (pRelG_of_opt hG) F ha
    exact .cons (optPRelVal_of_lift hrb) (trel_toPVals_resolveBoolArgs_opt hG F has)
  | .bits _ :: _, (x₁, _), (x₂, _), .cons ha has =>
    .cons (optPRelVal_of_lift (argRel_toPVal_rel (pRelG_of_opt hG) ha))
      (trel_toPVals_resolveBoolArgs_opt hG F has)
  | .float _ :: _, (x₁, _), (x₂, _), .cons ha has =>
    .cons (optPRelVal_of_lift (argRel_toPVal_rel (pRelG_of_opt hG) ha))
      (trel_toPVals_resolveBoolArgs_opt hG F has)
  | .pair _ _ :: _, (x₁, _), (x₂, _), .cons ha has =>
    .cons (optPRelVal_of_lift (argRel_toPVal_rel (pRelG_of_opt hG) ha))
      (trel_toPVals_resolveBoolArgs_opt hG F has)

private theorem optPRelG_freshOptPVals {V₁ V₂ : Ty → Type} {G' : Ctx V₁ V₂}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} (hG : OptPRelG G' G)
    {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (next : Nat) :
    OptPRelG (Tup.zip xs₁ xs₂ ++ G')
      (Tup.zip (freshOptPVals ts xs₁ next) (freshOptPVals ts xs₂ next) ++ G) := by
  intro p hp
  have hp' := PRelG.freshPVals (pRelG_of_opt hG) (toOptTup xs₁) (toOptTup xs₂) next p hp
  rw [← liftOptCtx_append_tup G' xs₁ xs₂] at hp'
  exact optPRelVal_of_lift hp'

/-- Full relational invariant on `CrossLabel` for `Wf` preservation in `rewriteCross*`. -/
private def CrossLabelRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂) {ts : List Ty}
    (l₁ : CrossLabel V₁ L₁ rs ts) (l₂ : CrossLabel V₂ L₂ rs ts) : Prop :=
  l₁.target.baseD = l₂.target.baseD ∧ l₁.target.reqFacts = l₂.target.reqFacts ∧
  ORel (fun x₁ x₂ => ⟨ts, x₁, x₂⟩ ∈ D') l₁.target.out l₂.target.out ∧
  ∀ {G'' : Ctx V₁ V₂} {D'' : Ctx L₁ L₂},
    (∀ p ∈ G', p ∈ G'') → (∀ q ∈ D', q ∈ D'') →
    ∀ (F₀ : List BoolFact) (next₀ : Nat)
      (a₁ : Tup (PVal (CTOptV V₁)) ts) (a₂ : Tup (PVal (CTOptV V₂)) ts),
      TRel (fun _ => OptPRelVal G'') a₁ a₂ →
      ORel (Wf G'' D'') (l₁.inline? F₀ next₀ a₁) (l₂.inline? F₀ next₀ a₂)

private theorem CrossLabelRel.weaken {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G₁ G₂ : Ctx V₁ V₂} {D₁ D₂ : Ctx L₁ L₂}
    (hG : ∀ p ∈ G₁, p ∈ G₂) (hD : ∀ q ∈ D₁, q ∈ D₂) {ts : List Ty}
    {l₁ : CrossLabel V₁ L₁ rs ts} {l₂ : CrossLabel V₂ L₂ rs ts}
    (h : CrossLabelRel G₁ D₁ l₁ l₂) : CrossLabelRel G₂ D₂ l₁ l₂ :=
  ⟨h.1, h.2.1,
    by
      have ho := h.2.2.1
      cases h₁ : l₁.target.out <;> cases h₂ : l₂.target.out <;>
        rw [h₁, h₂] at ho <;> dsimp only [ORel] at ho ⊢
      · exact hD _ ho,
    fun hG' hD' => h.2.2.2 (fun _ hp => hG' _ (hG _ hp)) (fun _ hq => hD' _ (hD _ hq))⟩

private def CrossDRel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G' : Ctx V₁ V₂) (D' : Ctx L₁ L₂)
    (D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)) : Prop :=
  ∀ q ∈ D, CrossLabelRel G' D' q.2.1 q.2.2

private theorem CrossDRel.weaken {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G₁ G₂ : Ctx V₁ V₂} {D₁ D₂ : Ctx L₁ L₂}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (hG : ∀ p ∈ G₁, p ∈ G₂) (hD : ∀ q ∈ D₁, q ∈ D₂) (h : CrossDRel G₁ D₁ D) :
    CrossDRel G₂ D₂ D := fun q hq => (h q hq).weaken hG hD

private theorem CrossDRel.append {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {H D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (hH : CrossDRel G' D' H) (hD : CrossDRel G' D' D) : CrossDRel G' D' (H ++ D) := fun q hq =>
  (List.mem_append.1 hq).elim (hH q) (hD q)

private theorem CrossDRel.shape {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    (hD : CrossDRel G' D' D) : CrossLabelShape D := fun q hq =>
  ⟨(hD q hq).1, (hD q hq).2.1⟩

private theorem plainCrossLabelsSome_rel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (next : Nat) :
    {sig : List (List Ty)} → (Js₁ : Tup L₁ sig) → (Js₂ : Tup L₂ sig) →
    (∀ q ∈ Tup.zip Js₁ Js₂, q ∈ D') →
    CrossDRel G' D' (Tup.zip (plainCrossLabelsSome (V := V₁) (rs := rs) next Js₁)
      (plainCrossLabelsSome (V := V₂) (rs := rs) next Js₂))
  | [], (), (), _, _, hq => nomatch hq
  | _ :: _, (_, Js₁), (_, Js₂), hJs, _, hq => by
    cases hq with
    | head =>
      exact ⟨rfl, rfl, hJs _ List.mem_cons_self,
        fun _ _ _ _ _ _ _ => by dsimp only [ORel]; trivial⟩
    | tail _ hq' =>
      exact plainCrossLabelsSome_rel next Js₁ Js₂ (fun _ hm => hJs _ (.tail _ hm)) _ hq'

private theorem buildCrossTargets_rel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (next : Nat) (bfs : List (List BoolFact)) :
    {sig : List (List Ty)} → (Js₁ : Tup L₁ sig) → (Js₂ : Tup L₂ sig) →
    (∀ q ∈ Tup.zip Js₁ Js₂, q ∈ D') →
    CrossDRel G' D' (Tup.zip (buildCrossTargets (V := V₁) (rs := rs) next bfs Js₁)
      (buildCrossTargets (V := V₂) (rs := rs) next bfs Js₂))
  | [], (), (), _, _, hq => nomatch hq
  | _ :: _, (_, Js₁), (_, Js₂), hJs, _, hq => by
    cases hq with
    | head =>
      exact ⟨rfl, rfl, hJs _ List.mem_cons_self,
        fun _ _ _ _ _ _ _ => by dsimp only [ORel]; trivial⟩
    | tail _ hq' =>
      exact buildCrossTargets_rel next bfs.tail Js₁ Js₂ (fun _ hm => hJs _ (.tail _ hm)) _ hq'

private theorem rewriteCrossTail_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => rewriteCrossTail next F (k res))
        (fun op' wrap =>
          Option.casesOn (toRealOp? op') .hlt fun rop' =>
            .let_ rop' fun xs =>
              rewriteCrossTail (next + ts.length) F (k (wrap (toOptTup xs)))) := by
  cases h : pcStep op F next with
  | elim res => delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]
  | emit op' wrap =>
    cases hro : toRealOp? op' <;>
      (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]; dsimp only;
       rw [hro])

private theorem rewriteCrossTail_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (t : Ty) (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.load t a k) =
      Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
        .load t ra fun v => rewriteCrossTail (next + 1) F (k (PVal.fresh t (some v) next)) := by
  cases hr : toRealArg? (pOut a) <;>
    (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hr])

private theorem rewriteCrossTail_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.store v a k) =
      Option.casesOn (toRealArg? (pOut v)) .hlt fun rv =>
        Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
          .store rv ra (rewriteCrossTail next F k) := by
  cases hrv : toRealArg? (pOut v) <;> cases hra : toRealArg? (pOut a) <;>
    (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hrv, hra])

private theorem rewriteCrossTail_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.call f (hint := hint) args k) =
      Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
        .call f (hint := hint) rargs fun xs =>
          rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next)) := by
  cases hr : toRealArgs? (tupPOut args) <;>
    (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hr])

private theorem rewriteCrossTail_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossTail next F (.callTable tbl idx args k) =
      Option.casesOn (toRealArg? (pOut idx)) .hlt fun ridx =>
        Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
          .callTable tbl ridx rargs fun xs =>
            rewriteCrossTail (next + bs.length) F (k (freshOptPVals bs xs next)) := by
  cases hi : toRealArg? (pOut idx) <;> cases hr : toRealArgs? (tupPOut args) <;>
    (delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hi, hr])

private theorem rewriteCrossTail_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}, OptPRelG G' G → CrossDRel G' D' D →
    ∀ next F, Wf G' D' (rewriteCrossTail next F e₁) (rewriteCrossTail next F e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro G' D' hG hD next F
    cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      have hrel := pcStep_rel (pRelG_of_opt hG) F next code hargs
      rw [rewriteCrossTail_let, rewriteCrossTail_let]; dsimp only [pcStep]
      generalize pcStepAux code args₁ F next = st₁ at hrel ⊢
      generalize pcStepAux code args₂ F next = st₂ at hrel ⊢
      cases hrel with
      | elim hr => exact ih _ _ (hG.append_tup (optPRelG_of_trel_lift hr)) hD next F
      | emit hop' hw =>
        obtain ⟨ro₁, ro₂, hro₁, hro₂, hrop⟩ := toRealOp?_rel hop'
        dsimp only
        rw [hro₁, hro₂]
        refine .let_ hrop fun xs₁ xs₂ => ?_
        have hG' : OptPRelG (Tup.zip xs₁ xs₂ ++ G') G :=
          hG.weaken fun _ hq => List.mem_append_right _ hq
        have hw' := hw (toOptTup xs₁) (toOptTup xs₂)
        rw [← liftOptCtx_append_tup G' xs₁ xs₂] at hw'
        exact ih _ _ (hG'.append_tup (optPRelG_of_trel_lift hw'))
          (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))
          (next + ts.length) F
  | roAddr sym _ ih =>
    intro G' D' hG hD next F
    exact .roAddr sym fun v₁ v₂ =>
      ih _ _ ((hG.weaken (fun _ hq => List.mem_cons_of_mem _ hq)).cons
          ⟨by rw [fresh_out, fresh_out]; exact .var List.mem_cons_self, rfl⟩)
        (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq)) (next + 1) F
  | load t ha _ ih =>
    intro G' D' hG hD next F
    have hra := argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) ha).1
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := hra.toRealArg?
    rw [rewriteCrossTail_load, rewriteCrossTail_load, hr₁, hr₂]
    exact .load t hr fun v₁ v₂ =>
      ih _ _ ((hG.weaken (fun _ hq => List.mem_cons_of_mem _ hq)).cons
          ⟨by rw [fresh_out, fresh_out]; exact .var List.mem_cons_self,
            by cases t <;> rfl⟩)
        (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq)) (next + 1) F
  | store hv ha _ ih =>
    intro G' D' hG hD next F
    have hrv := argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) hv).1
    have hra := argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) ha).1
    obtain ⟨rv₁, rv₂, hrv₁, hrv₂, hrvr⟩ := hrv.toRealArg?
    obtain ⟨ra₁, ra₂, hra₁, hra₂, hrar⟩ := hra.toRealArg?
    rw [rewriteCrossTail_store, rewriteCrossTail_store, hrv₁, hrv₂, hra₁, hra₂]
    exact .store hrvr hrar (ih hG hD next F)
  | call f hargs _ ih =>
    intro G' D' hG hD next F
    have hpr := pRelG_of_opt hG
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift (trel_pOut_rel hpr hargs)
    rw [rewriteCrossTail_call, rewriteCrossTail_call, hr₁, hr₂]
    exact .call f hr fun xs₁ xs₂ =>
      ih _ _ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
        (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))
        (next + _) F
  | callTable tbl hidx hargs _ ih =>
    intro G' D' hG hD next F
    have hpr := pRelG_of_opt hG
    have hri := argRel_liftOptCtx_iff.1 (argRel_pRel hpr hidx).1
    obtain ⟨i₁, i₂, hi₁, hi₂, hi⟩ := hri.toRealArg?
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift (trel_pOut_rel hpr hargs)
    rw [rewriteCrossTail_callTable, rewriteCrossTail_callTable, hi₁, hi₂, hr₁, hr₂]
    exact .callTable tbl hi hr fun xs₁ xs₂ =>
      ih _ _ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
        (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))
        (next + _) F
  | stackalloc _ _ _ _ _ _ => intro _ _ _ _ _ _; exact .hlt
  | jnz hc _ _ iht ihe =>
    intro G' D' hG hD next F
    have hpr := pRelG_of_opt hG
    dsimp only [rewriteCrossTail]
    rw [pRelArg_resolveBool?_eq hpr F hc]
    cases resolveBool? F _ with
    | some bv => cases bv with | false => exact ihe hG hD next F | true => exact iht hG hD next F
    | none =>
      have hrc := argRel_liftOptCtx_iff.1 (argRel_pRel hpr hc).1
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := hrc.toRealArg?
      rw [hr₁, hr₂, (argRel_pRel hpr hc).2]
      exact .jnz hr (iht hG hD next _) (ihe hG hD next _)
  | jump hj hargs =>
    intro G' D' hG hD _ F
    have hpr := pRelG_of_opt hG
    have htr := trel_resolveBoolArgs_rel hpr F hargs
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift htr
    dsimp only [rewriteCrossTail]
    rw [tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
    have hout := (hD _ hj).2.2.1
    cases e₁ : (_ : CrossLabel V₁ L₁ rs _).target.out <;>
      cases e₂ : (_ : CrossLabel V₂ L₂ rs _).target.out <;>
      rw [e₁, e₂] at hout <;> dsimp only [ORel] at hout
    · exact .hlt
    · exact .jump hout hr
  | ret hvs =>
    intro G' _ hG _ _ F
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift
      (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hvs)
    dsimp only [rewriteCrossTail]
    rw [tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
    exact .ret hr
  | exit f hargs =>
    intro G' _ hG _ _ F
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift
      (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hargs)
    dsimp only [rewriteCrossTail]
    rw [tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
    exact .exit f hr
  | hlt | group _ _ _ _ => intro _ _ _ _ _ _; exact .hlt

private theorem rewriteCrossTailB_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} (hG : OptPRelG G' G) (hD : CrossDRel G' D' D)
    (next : Nat) (F : List BoolFact) :
    {sig : List (List Ty)} →
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig} →
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig} →
    WfB G D bs₁ bs₂ → WfB G' D' (rewriteCrossTailB next F bs₁) (rewriteCrossTailB next F bs₂)
  | [], .nil, .nil, .nil => .nil
  | _ :: _, .cons _ _, .cons _ _, .cons hb hbs =>
    .cons (fun xs₁ xs₂ => rewriteCrossTail_wf (hb _ _) (optPRelG_freshOptPVals hG xs₁ xs₂ next)
      (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq)) (next + _) F)
      (rewriteCrossTailB_wf hG hD next F hbs)

private theorem rewriteCrossInlineHead_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} :
    (fuel : Nat) →
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))} →
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)} →
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs} →
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs} →
    Wf G D e₁ e₂ → ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂},
    OptPRelG G' G → CrossDRel G' D' D → ∀ next F,
    Wf G' D' (rewriteCrossInlineHead fuel next F e₁) (rewriteCrossInlineHead fuel next F e₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => .hlt
  | fuel + 1, _, D, _, _, hwf, G', D', hG, hD, next, F => by
    cases hwf with
    | @let_ _ _ ts _ _ k₁ k₂ hop hk =>
      cases hop with
      | mk code hargs =>
        have hrel := pcStep_rel (pRelG_of_opt hG) F next code hargs
        dsimp only [rewriteCrossInlineHead, pcStep]
        generalize pcStepAux code _ F next = st₁ at hrel ⊢
        generalize pcStepAux code _ F next = st₂ at hrel ⊢
        cases hrel with
        | elim hr =>
          exact rewriteCrossInlineHead_wf fuel (hk _ _) (hG.append_tup (optPRelG_of_trel_lift hr))
            hD next F
        | emit hop' hw =>
          obtain ⟨ro₁, ro₂, hro₁, hro₂, hrop⟩ := toRealOp?_rel hop'
          dsimp only
          rw [hro₁, hro₂]
          refine .let_ hrop fun xs₁ xs₂ => ?_
          have hG' : OptPRelG (Tup.zip xs₁ xs₂ ++ G') _ :=
            hG.weaken fun _ hq => List.mem_append_right _ hq
          have hw' := hw (toOptTup xs₁) (toOptTup xs₂)
          rw [← liftOptCtx_append_tup G' xs₁ xs₂] at hw'
          exact rewriteCrossInlineHead_wf fuel (hk _ _) (hG'.append_tup (optPRelG_of_trel_lift hw'))
            (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))
            (next + ts.length) F
    | @group _ _ innerSig b₁ b₂ k₁ k₂ hb hk =>
      refine .group (fun Js₁ Js₂ => ?_) (fun Js₁ Js₂ => ?_)
      · let ls₁ := plainCrossLabelsSome (V := V₁) (rs := rs) next Js₁
        let ls₂ := plainCrossLabelsSome (V := V₂) (rs := rs) next Js₂
        have hD' : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip ls₁ ls₂ ++ D) :=
          (plainCrossLabelsSome_rel next Js₁ Js₂ (fun _ h => List.mem_append_left _ h)).append
            (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h))
        exact rewriteCrossTailB_wf hG hD' next F (hb ls₁ ls₂)
      · let ls₁ := plainCrossLabelsSome (V := V₁) (rs := rs) next Js₁
        let ls₂ := plainCrossLabelsSome (V := V₂) (rs := rs) next Js₂
        have hD' : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip ls₁ ls₂ ++ D) :=
          (plainCrossLabelsSome_rel next Js₁ Js₂ (fun _ h => List.mem_append_left _ h)).append
            (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h))
        exact rewriteCrossInlineHead_wf fuel (hk ls₁ ls₂) hG hD' next F
    | jnz hc ht he =>
      dsimp only [rewriteCrossInlineHead]
      rw [pRelArg_resolveBool?_eq (pRelG_of_opt hG) F hc]
      cases resolveBool? F _ with
      | none => exact .hlt
      | some b =>
        cases b with
        | true => exact rewriteCrossTail_wf ht hG hD next F
        | false => exact rewriteCrossTail_wf he hG hD next F
    | roAddr _ _ | load _ _ _ | store _ _ _ | call _ _ _ | callTable _ _ _ _ | stackalloc _ _ _ _
    | jump _ _ | ret _ | exit _ _ | hlt => exact .hlt

private theorem attachCrossInlines_rel {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    (hG : OptPRelG G' G) (hD : CrossDRel G' D' D) :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig} →
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig} →
    WfB G D bs₁ bs₂ →
    (ls₁ : Tup (CrossLabel V₁ L₁ rs) sig) → (ls₂ : Tup (CrossLabel V₂ L₂ rs) sig) →
    CrossDRel G' D' (Tup.zip ls₁ ls₂) →
    CrossDRel G' D'
      (Tup.zip (attachCrossInlines blkInl bs₁ ls₁) (attachCrossInlines blkInl bs₂ ls₂))
  | _, [], .nil, .nil, _, (), (), _ => fun _ hq => nomatch hq
  | [], _ :: _, .cons _ _, .cons _ _, .cons _ hbs, (l₁, ls₁), (l₂, ls₂), hls => fun q hq => by
    cases hq with
    | head => exact hls _ List.mem_cons_self
    | tail _ hq' =>
      exact attachCrossInlines_rel hG hD [] hbs ls₁ ls₂
        (fun _ hm => hls _ (.tail _ hm)) q hq'
  | inl :: inls, _ :: _, .cons b₁ _, .cons b₂ _, .cons hb hbs, (l₁, ls₁), (l₂, ls₂), hls =>
      fun q hq => by
    cases hq with
    | head =>
      have hl := hls _ List.mem_cons_self
      cases inl
      · exact hl
      · refine ⟨hl.1, hl.2.1, hl.2.2.1, fun hG'' hD'' F₀ next₀ a₁ a₂ ha => ?_⟩
        have hG''_c := (hG.weaken hG'').append_tup ha
        have hD''_c := hD.weaken hG'' hD''
        have hval := validateCrossInlineHead_eq 16 (hb a₁ a₂)
          (optPRelG_shape hG''_c) hD''_c.shape next₀ (F₀.filter (boolFactScoped next₀))
        change ORel (Wf _ _) ((tryMakeCrossInline true b₁ l₁).inline? F₀ next₀ a₁)
          ((tryMakeCrossInline true b₂ l₂).inline? F₀ next₀ a₂)
        dsimp only [tryMakeCrossInline]
        rw [Bool.not_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        dsimp only
        cases h1 : validateCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (b₁ a₁) <;>
          cases h2 : validateCrossInlineHead 16 next₀ (F₀.filter (boolFactScoped next₀)) (b₂ a₂) <;>
          rw [h1, h2] at hval
        · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; trivial
        · cases hval
        · cases hval
        · rw [ite_eq_left rfl, ite_eq_left rfl]
          dsimp only [ORel]
          exact rewriteCrossInlineHead_wf 16 (hb a₁ a₂) hG''_c hD''_c next₀
            (F₀.filter (boolFactScoped next₀))
    | tail _ hq' =>
      exact attachCrossInlines_rel hG hD inls hbs ls₁ ls₂
        (fun _ hm => hls _ (.tail _ hm)) q hq'

private theorem mkCrossHltBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} : (sig : List (List Ty)) →
    WfB G' D' (mkCrossHltBlocks (V := V₁) (L := L₁) (rs := rs) sig)
      (mkCrossHltBlocks (V := V₂) (L := L₂) (rs := rs) sig)
  | [] => .nil
  | _ :: sig => .cons (fun _ _ => .hlt) (mkCrossHltBlocks_wf sig)

private theorem rewriteCrossPlanB_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) (pbs : CrossPlanB)
    {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} :
    {sig : List (List Ty)} →
    {bs₁ : Blocks (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs sig} →
    {bs₂ : Blocks (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs sig} →
    (∀ {ts} (i : Member ts sig) pb fs (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts),
      Wf (Tup.zip xs₁ xs₂ ++ G') D'
        (rewriteCrossPlan (next + ts.length) fs pb (bs₁.get i (freshOptPVals ts xs₁ next)))
        (rewriteCrossPlan (next + ts.length) fs pb (bs₂.get i (freshOptPVals ts xs₂ next)))) →
    WfB G' D' (rewriteCrossPlanB next bfs pbs bs₁) (rewriteCrossPlanB next bfs pbs bs₂)
  | [], .nil, .nil, _ => by cases pbs <;> exact .nil
  | ts :: sig, .cons _ _, .cons _ _, h => by
    cases pbs with
    | nil => exact mkCrossHltBlocks_wf (ts :: sig)
    | cons pb pbs =>
      exact .cons (fun xs₁ xs₂ => h .here pb (bfs.headD []) xs₁ xs₂)
        (rewriteCrossPlanB_wf next bfs.tail pbs (fun i => h (.there i)))

private theorem rewriteCrossPlan_let {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (op : Op (PVal (CTOptV V)) ts)
    (k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.let_ op k) =
      PCStep.casesOn (pcStep op F next)
        (fun res => rewriteCrossPlan next F pk (k res))
        (fun op' wrap =>
          Option.casesOn (toRealOp? op') .hlt fun rop' =>
            .let_ rop' fun xs =>
              rewriteCrossPlan (next + ts.length) F pk (k (wrap (toOptTup xs)))) := by
  cases h1 : pcStep op F next with
  | elim _ =>
    delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1]
  | emit op' _ =>
    cases h2 : toRealOp? op' <;>
      (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f];
        rw [h1]; dsimp only; rw [h2])

private theorem rewriteCrossPlan_load {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (t : Ty)
    (a : Arg (PVal (CTOptV V)) (.bits 64))
    (k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.load t a k) =
      Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
        .load t ra fun v => rewriteCrossPlan (next + 1) F pk (k (PVal.fresh t (some v) next)) := by
  cases h : toRealArg? (pOut a) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h])

private theorem rewriteCrossPlan_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    (next : Nat) (F : List BoolFact) (pk : CrossPlan) (v : Arg (PVal (CTOptV V)) t)
    (a : Arg (PVal (CTOptV V)) (.bits 64)) (k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.store v a k) =
      Option.casesOn (toRealArg? (pOut v)) .hlt fun rv =>
        Option.casesOn (toRealArg? (pOut a)) .hlt fun ra =>
          .store rv ra (rewriteCrossPlan next F pk k) := by
  cases h1 : toRealArg? (pOut v) <;> cases h2 : toRealArg? (pOut a) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1, h2])

private theorem rewriteCrossPlan_call {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {hint : InlineHint} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (f : Sym)
    (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.call f (hint := hint) args k) =
      Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
        .call f (hint := hint) rargs fun xs =>
          rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next)) := by
  cases h : toRealArgs? (tupPOut args) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h])

private theorem rewriteCrossPlan_callTable {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} (next : Nat) (F : List BoolFact) (pk : CrossPlan) (tbl : CallTable)
    (idx : Arg (PVal (CTOptV V)) i32) (args : Tup (Arg (PVal (CTOptV V))) as)
    (k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) :
    rewriteCrossPlan next F (.node1 pk) (.callTable tbl idx args k) =
      Option.casesOn (toRealArg? (pOut idx)) .hlt fun ridx =>
        Option.casesOn (toRealArgs? (tupPOut args)) .hlt fun rargs =>
          .callTable tbl ridx rargs fun xs =>
            rewriteCrossPlan (next + bs.length) F pk (k (freshOptPVals bs xs next)) := by
  cases h1 : toRealArg? (pOut idx) <;> cases h2 : toRealArgs? (tupPOut args) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1, h2])

private theorem rewriteCrossPlan_jnz {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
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
  cases h1 : resolveBool? F c with
  | none =>
    cases h2 : toRealArg? (pOut c) <;>
      (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1, h2])
  | some bv =>
    cases bv <;>
      (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h1])

private theorem rewriteCrossPlan_jump {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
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
    cases h1 : j.target.out <;> cases h2 : tupPOutReal? (resolveBoolArgs F args) <;>
      (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f];
        rw [h1, h2, ite_eq_right Bool.false_ne_true])
  | true =>
    cases h0 : j.inline? F next (toPVals (resolveBoolArgs F args)) with
    | some _ =>
      delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]
      rw [h0, ite_eq_left rfl]
    | none =>
      cases h1 : j.target.out <;> cases h2 : tupPOutReal? (resolveBoolArgs F args) <;>
        (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f];
          rw [h0, h1, h2, ite_eq_left rfl])

private theorem rewriteCrossPlan_ret {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (F : List BoolFact) (vs : Tup (Arg (PVal (CTOptV V))) rs) :
    rewriteCrossPlan (L := L) next F .leaf (.ret vs) =
      Option.casesOn (tupPOutReal? (resolveBoolArgs F vs)) .hlt fun rvs => .ret rvs := by
  cases h : tupPOutReal? (resolveBoolArgs F vs) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h])

private theorem rewriteCrossPlan_exit {V : Ty → Type} {L : List Ty → Type} {rs as : List Ty}
    (next : Nat) (F : List BoolFact) (f : Sym) (args : Tup (Arg (PVal (CTOptV V))) as) :
    rewriteCrossPlan (L := L) (rs := rs) next F .leaf (.exit f args) =
      Option.casesOn (tupPOutReal? (resolveBoolArgs F args)) .hlt fun rargs => .exit f rargs := by
  cases h : tupPOutReal? (resolveBoolArgs F args) <;>
    (delta rewriteCrossPlan; dsimp only [CrossPlan.brecOn, rewriteCrossPlan._f]; rw [h])

private theorem rewriteCrossPlan_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (PVal (CTOptV V₁)) (PVal (CTOptV V₂))}
    {D : Ctx (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)}
    {e₁ : Expr (PVal (CTOptV V₁)) (CrossLabel V₁ L₁ rs) rs}
    {e₂ : Expr (PVal (CTOptV V₂)) (CrossLabel V₂ L₂ rs) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}, OptPRelG G' G → CrossDRel G' D' D →
    ∀ next F plan,
      Wf G' D' (rewriteCrossPlan next F plan e₁) (rewriteCrossPlan next F plan e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro G' D' hG hD next F plan
    cases plan with
    | node1 pk =>
      cases hop with
      | @mk sig _ code args₁ args₂ hargs =>
        have hrel := pcStep_rel (pRelG_of_opt hG) F next code hargs
        rw [rewriteCrossPlan_let, rewriteCrossPlan_let]; dsimp only [pcStep]
        generalize pcStepAux code args₁ F next = st₁ at hrel ⊢
        generalize pcStepAux code args₂ F next = st₂ at hrel ⊢
        cases hrel with
        | elim hr => exact ih _ _ (hG.append_tup (optPRelG_of_trel_lift hr)) hD next F pk
        | emit hop' hw =>
          obtain ⟨ro₁, ro₂, hro₁, hro₂, hrop⟩ := toRealOp?_rel hop'
          dsimp only
          rw [hro₁, hro₂]
          refine .let_ hrop fun xs₁ xs₂ => ?_
          have hG' : OptPRelG (Tup.zip xs₁ xs₂ ++ G') G :=
            hG.weaken fun _ hq => List.mem_append_right _ hq
          have hw' := hw (toOptTup xs₁) (toOptTup xs₂)
          rw [← liftOptCtx_append_tup G' xs₁ xs₂] at hw'
          exact ih _ _ (hG'.append_tup (optPRelG_of_trel_lift hw'))
            (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))
            (next + ts.length) F pk
    | _ => exact .hlt
  | roAddr sym _ ih =>
    intro G' D' hG hD next F plan
    cases plan with
    | node1 pk =>
      exact .roAddr sym fun v₁ v₂ =>
        ih _ _ ((hG.weaken (fun _ hq => List.mem_cons_of_mem _ hq)).cons
            ⟨by rw [fresh_out, fresh_out]; exact .var List.mem_cons_self, rfl⟩)
          (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq)) (next + 1) F pk
    | _ => exact .hlt
  | load t ha _ ih =>
    intro G' D' hG hD next F plan
    cases plan with
    | node1 pk =>
      have hra := argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) ha).1
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := hra.toRealArg?
      rw [rewriteCrossPlan_load, rewriteCrossPlan_load, hr₁, hr₂]
      exact .load t hr fun v₁ v₂ =>
        ih _ _ ((hG.weaken (fun _ hq => List.mem_cons_of_mem _ hq)).cons
            ⟨by rw [fresh_out, fresh_out]; exact .var List.mem_cons_self,
              by cases t <;> rfl⟩)
          (hD.weaken (fun _ hq => List.mem_cons_of_mem _ hq) (fun _ hq => hq)) (next + 1) F pk
    | _ => exact .hlt
  | store hv ha _ ih =>
    intro G' D' hG hD next F plan
    cases plan with
    | node1 pk =>
      have hrv := argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) hv).1
      have hra := argRel_liftOptCtx_iff.1 (argRel_pRel (pRelG_of_opt hG) ha).1
      obtain ⟨rv₁, rv₂, hrv₁, hrv₂, hrvr⟩ := hrv.toRealArg?
      obtain ⟨ra₁, ra₂, hra₁, hra₂, hrar⟩ := hra.toRealArg?
      rw [rewriteCrossPlan_store, rewriteCrossPlan_store, hrv₁, hrv₂, hra₁, hra₂]
      exact .store hrvr hrar (ih hG hD next F pk)
    | _ => exact .hlt
  | call f hargs _ ih =>
    intro G' D' hG hD next F plan
    cases plan with
    | node1 pk =>
      have hpr := pRelG_of_opt hG
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift (trel_pOut_rel hpr hargs)
      rw [rewriteCrossPlan_call, rewriteCrossPlan_call, hr₁, hr₂]
      exact .call f hr fun xs₁ xs₂ =>
        ih _ _ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
          (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))
          (next + _) F pk
    | _ => exact .hlt
  | callTable tbl hidx hargs _ ih =>
    intro G' D' hG hD next F plan
    cases plan with
    | node1 pk =>
      have hpr := pRelG_of_opt hG
      have hri := argRel_liftOptCtx_iff.1 (argRel_pRel hpr hidx).1
      obtain ⟨i₁, i₂, hi₁, hi₂, hi⟩ := hri.toRealArg?
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift (trel_pOut_rel hpr hargs)
      rw [rewriteCrossPlan_callTable, rewriteCrossPlan_callTable, hi₁, hi₂, hr₁, hr₂]
      exact .callTable tbl hi hr fun xs₁ xs₂ =>
        ih _ _ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
          (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))
          (next + _) F pk
    | _ => exact .hlt
  | stackalloc size align _ _ ihb ihk =>
    intro G' D' hG hD next F plan
    cases plan with
    | node2 pb pk =>
      refine .stackalloc size align (fun p₁ p₂ d₁ d₂ => ?_) (fun xs₁ xs₂ => ?_)
      · exact ihb _ _ _ _
          ((hG.weaken (fun _ hq => List.mem_cons_of_mem _ hq)).cons
            ⟨by rw [fresh_out, fresh_out]; exact .var List.mem_cons_self, rfl⟩)
          (fun q hq => by
            cases hq with
            | head => exact ⟨rfl, rfl, List.mem_cons_self, fun _ _ _ _ _ _ _ => trivial⟩
            | tail _ h' => exact nomatch h')
          (next + 1) F pb
      · exact ihk _ _ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
          (hD.weaken (fun _ hq => List.mem_append_right _ hq) (fun _ hq => hq))
          (next + _) F pk
    | _ => exact .hlt
  | jnz hc _ _ iht ihe =>
    intro G' D' hG hD next F plan
    cases plan with
    | node2 pt pe =>
      have hpr := pRelG_of_opt hG
      rw [rewriteCrossPlan_jnz, rewriteCrossPlan_jnz]
      rw [pRelArg_resolveBool?_eq hpr F hc]
      cases resolveBool? F _ with
      | some bv =>
        cases bv with
        | false => exact ihe hG hD next F pe
        | true => exact iht hG hD next F pt
      | none =>
        have hrc := argRel_liftOptCtx_iff.1 (argRel_pRel hpr hc).1
        obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := hrc.toRealArg?
        rw [hr₁, hr₂, (argRel_pRel hpr hc).2]
        exact .jnz hr (iht hG hD next _ pt) (ihe hG hD next _ pe)
    | _ => exact .hlt
  | @jump _ _ ts j₁ j₂ args₁ args₂ hj hargs =>
    intro G' D' hG hD next F plan
    cases plan with
    | jump tryInl =>
      have hpr := pRelG_of_opt hG
      have htr := trel_resolveBoolArgs_rel hpr F hargs
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift htr
      have hout := (hD _ hj).2.2.1
      have hfb : Wf G' D'
          ((Option.casesOn j₁.target.out .hlt fun jl =>
            Option.casesOn (tupPOutReal? (resolveBoolArgs F args₁)) .hlt fun ra =>
              Expr.jump jl ra) : Expr V₁ L₁ rs)
          ((Option.casesOn j₂.target.out .hlt fun jl =>
            Option.casesOn (tupPOutReal? (resolveBoolArgs F args₂)) .hlt fun ra =>
              Expr.jump jl ra) : Expr V₂ L₂ rs) := by
        rw [tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
        cases e₁ : j₁.target.out <;> cases e₂ : j₂.target.out <;>
          rw [e₁, e₂] at hout <;> dsimp only [ORel] at hout
        · exact .hlt
        · exact .jump hout hr
      rw [rewriteCrossPlan_jump, rewriteCrossPlan_jump]
      cases tryInl
      · exact hfb
      · have hinl := (hD _ hj).2.2.2 (fun _ h => h) (fun _ h => h) F next _ _
          (trel_toPVals_resolveBoolArgs_opt hG F hargs)
        dsimp only
        cases e₁ : j₁.inline? F next _ <;> cases e₂ : j₂.inline? F next _ <;>
          rw [e₁, e₂] at hinl <;> dsimp only [ORel] at hinl
        · exact hfb
        · exact hinl
    | _ => exact .hlt
  | ret hvs =>
    intro G' _ hG _ _ F plan
    cases plan with
    | leaf =>
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift
        (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hvs)
      rw [rewriteCrossPlan_ret, rewriteCrossPlan_ret,
        tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
      exact .ret hr
    | _ => exact .hlt
  | exit f hargs =>
    intro G' _ hG _ _ F plan
    cases plan with
    | leaf =>
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := trel_toRealArgs?_of_lift
        (trel_resolveBoolArgs_rel (pRelG_of_opt hG) F hargs)
      rw [rewriteCrossPlan_exit, rewriteCrossPlan_exit,
        tupPOutReal?_eq_toRealArgs?_tupPOut, tupPOutReal?_eq_toRealArgs?_tupPOut, hr₁, hr₂]
      exact .exit f hr
    | _ => exact .hlt
  | hlt => intro _ _ _ _ _ _ plan; cases plan <;> exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ hb _ ihb ihk =>
    intro G' D' hG hD next F plan
    cases plan with
    | group blkFacts blkInl pbs pk =>
      refine .group (fun Js₁ Js₂ => ?_) (fun Js₁ Js₂ => ?_)
      · let lsNo₁ := buildCrossTargets (V := V₁) (rs := rs) next blkFacts Js₁
        let lsNo₂ := buildCrossTargets (V := V₂) (rs := rs) next blkFacts Js₂
        have hNo : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsNo₁ lsNo₂) :=
          buildCrossTargets_rel next blkFacts Js₁ Js₂ (fun _ h => List.mem_append_left _ h)
        have hD_no : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsNo₁ lsNo₂ ++ D) :=
          hNo.append (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h))
        let lsBody₁ := attachCrossInlines blkInl (b₁ lsNo₁) lsNo₁
        let lsBody₂ := attachCrossInlines blkInl (b₂ lsNo₂) lsNo₂
        have hBody : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsBody₁ lsBody₂) :=
          attachCrossInlines_rel hG hD_no blkInl (hb lsNo₁ lsNo₂) lsNo₁ lsNo₂ hNo
        have hD_body : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsBody₁ lsBody₂ ++ D) :=
          hBody.append (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h))
        exact rewriteCrossPlanB_wf next blkFacts pbs (fun i pb fs xs₁ xs₂ =>
          ihb lsBody₁ lsBody₂ i _ _ (optPRelG_freshOptPVals hG xs₁ xs₂ next)
            (hD_body.weaken (fun _ h => List.mem_append_right _ h) (fun _ h => h))
            (next + _) fs pb)
      · let lsNo₁ := buildCrossTargets (V := V₁) (rs := rs) next blkFacts Js₁
        let lsNo₂ := buildCrossTargets (V := V₂) (rs := rs) next blkFacts Js₂
        have hNo : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsNo₁ lsNo₂) :=
          buildCrossTargets_rel next blkFacts Js₁ Js₂ (fun _ h => List.mem_append_left _ h)
        have hD_no : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsNo₁ lsNo₂ ++ D) :=
          hNo.append (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h))
        let lsBody₁ := attachCrossInlines blkInl (b₁ lsNo₁) lsNo₁
        let lsBody₂ := attachCrossInlines blkInl (b₂ lsNo₂) lsNo₂
        have hBody : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsBody₁ lsBody₂) :=
          attachCrossInlines_rel hG hD_no blkInl (hb lsNo₁ lsNo₂) lsNo₁ lsNo₂ hNo
        have hD_body : CrossDRel G' (Tup.zip Js₁ Js₂ ++ D') (Tup.zip lsBody₁ lsBody₂ ++ D) :=
          hBody.append (hD.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h))
        exact ihk lsBody₁ lsBody₂ hG hD_body next F pk
    | _ => exact .hlt

end CondThreadOptImpl

open CondThreadOpt CondThreadOptImpl

/-- `Func.crossWithPlan` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.crossWithPlan_wf {as rs : List Ty} (plan : CrossPlan) {f : Func as rs}
    (hf : f.Wf) : (Func.crossWithPlan plan f).Wf := by
  dsimp only [Func.crossWithPlan]
  cases validateCrossPlan as.length [] plan
      (f (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs)
        (freshOptPVals as (Tup.units as) 0)) with
  | true =>
    rw [ite_eq_left rfl]
    intro V₁ V₂ L₁ L₂ xs₁ xs₂
    have hopt := optPRelG_freshOptPVals (G' := []) (G := []) (fun _ hp => nomatch hp) xs₁ xs₂ 0
    rw [List.append_nil, List.append_nil] at hopt
    exact rewriteCrossPlan_wf
      (hf (PVal (CTOptV V₁)) (PVal (CTOptV V₂)) (CrossLabel V₁ L₁ rs) (CrossLabel V₂ L₂ rs)
        (freshOptPVals as xs₁ 0) (freshOptPVals as xs₂ 0))
      hopt (fun _ hp => nomatch hp) as.length [] plan
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact hf

/-- `Func.crossOptOnce` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.crossOptOnce_wf {as rs : List Ty} (f : Func as rs) :
    (Func.crossOptOnce f).Wf :=
  Func.crossWithPlan_wf _ (Func.wf_of_denote (reifyFunc f) rfl)

/-- `Func.pathCondOpt` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.pathCondOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.pathCondOpt f).Wf := by
  delta Func.pathCondOpt
  dsimp only
  cases tflatHasGroup (reifyFunc f) with
  | true => rw [ite_eq_left rfl]; exact Func.crossOptOnce_wf _
  | false => rw [ite_eq_right Bool.false_ne_true]; exact Func.pathCondOptCore_wf hf

/-- `Func.pathCondOptWith` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.pathCondOptWith_wf (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.pathCondOptWith plans? f).Wf := by
  delta Func.pathCondOptWith
  cases plans? with
  | none => exact Func.pathCondOpt_wf hf
  | some ps =>
    dsimp only
    cases tflatHasGroup (reifyFunc f) with
    | true =>
      rw [ite_eq_left rfl]
      exact Func.crossWithPlan_wf ps.2 (Func.wf_of_denote (reifyFunc _) rfl)
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      exact Func.pathCondOptCore_wf hf

end LeanQbe.T
