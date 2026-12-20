module

public import KrakenASL.Proofs.Wp
public meta import Lean

/-! # Faults that do not end the instruction as retired

`step` (`KrakenASL/Step.lean`) takes an end of the instruction with reason `Retired` as normal
completion, so a fault that a proof relies on (`Outcome.Bad`) must be another exception. The spec's
faults end in `AArch64_TakeException`, after reads of system registers and configuration queries;
`NR x` (`Proofs/Wp.lean`) says that none of the behaviours of `x` ends the instruction with reason
`Retired`. This file proves `NR` of the replacement's memory check (`KrakenMemCheck`) and of the
stack alignment fault (`AArch64_SPAlignmentFault`), the faults that completeness uses, and of every
function they call: one lemma per function, callees first, each proved by unfolding the function
and running `nr` with its callees' lemmas in the context. The list of functions comes from the
generated spec's call graph (`translate/gen-noretired.py`); every lemma is proved here. -/

@[expose] public section

namespace KrakenASL.Asl.NR

open KrakenASL.Spec (St Exn)

theorem pure' {α} (a : α) : NR (pure a : Spec.M α) := ⟨fun _ => trivial⟩

theorem bind' {α β} {x : Spec.M α} {f : α → Spec.M β} (hx : NR x) (hf : ∀ a, NR (f a)) :
    NR (x >>= f) := by
  refine ⟨fun s => ?_⟩
  rw [bind_run]
  have h := hx.run s
  generalize x.run s = o at h
  induction o with
  | ok p => exact (hf p.1).run p.2
  | exc e => exact h
  | fail m => trivial
  | chooseBits w k ih => exact fun v => ih v (h v)
  | chooseInt k ih => exact fun v => ih v (h v)

theorem getThe' : NR (getThe St : Spec.M St) := ⟨fun _ => trivial⟩
theorem get' : NR (MonadStateOf.get : Spec.M St) := ⟨fun _ => trivial⟩
theorem modifyThe' (f : St → St) : NR (modifyThe St f : Spec.M Unit) := ⟨fun _ => trivial⟩
theorem set' (s : St) : NR (MonadStateOf.set s : Spec.M PUnit) := ⟨fun _ => trivial⟩
theorem fail' {α} (m : String) : NR (Asl.fail m : Spec.M α) := ⟨fun _ => trivial⟩
theorem monadFail' {α} (m : String) : NR (Asl.MonadAsl.fail m : Spec.M α) := ⟨fun _ => trivial⟩
theorem liftFail' {α} (m : String) :
    NR (StateT.lift (Asl.fail m : Outcome (Exn × St) α) : Spec.M α) := ⟨fun _ => trivial⟩
theorem arbBitVec' (w : Nat) : NR (Asl.MonadAsl.arbBitVec w : Spec.M (BitVec w)) := ⟨fun _ _ => trivial⟩
theorem arbInteger' : NR (Asl.MonadAsl.arbInteger : Spec.M Int) := ⟨fun _ _ => trivial⟩

/-- A `throw` of an exception other than an end of the instruction with reason `Retired`. -/
theorem throw' {α} (e : Exn) (h : e.retired = false) : NR (Spec.throwExn e : Spec.M α) := ⟨fun _ => h⟩

theorem ite' {α} (c : Prop) [Decidable c] {x y : Spec.M α} (hx : NR x) (hy : NR y) :
    NR (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem dite' {α} (c : Prop) [Decidable c] {x : c → Spec.M α} {y : ¬c → Spec.M α}
    (hx : ∀ h, NR (x h)) (hy : ∀ h, NR (y h)) : NR (if h : c then x h else y h) := by
  split
  · exact hx _
  · exact hy _

/-- A join point `j := v` of the continuation `b`, with `P` the property of `j` that `b` needs. -/
theorem have' {α δ} (P : δ → Prop) {v : δ} {b : δ → Spec.M α} (hv : P v)
    (hb : ∀ j, P j → NR (b j)) : NR (b v) :=
  hb v hv

theorem assert' (c : Bool) (m : String) : NR (Asl.assert c m : Spec.M Unit) :=
  ite' _ (pure' _) (fail' _)
theorem unreachable' {α} (m : String) : NR (Asl.unreachable m : Spec.M α) := fail' _
theorem div' (x y : Int) : NR (Asl.div x y : Spec.M Int) := ite' _ (pure' _) (fail' _)
theorem divrm' (x y : Int) : NR (Asl.divrm x y : Spec.M Int) := ite' _ (pure' _) (fail' _)
theorem mod' (x y : Int) : NR (Asl.mod x y : Spec.M Int) := ite' _ (pure' _) (fail' _)
theorem pow' (x y : Int) : NR (Asl.pow x y : Spec.M Int) := ite' _ (pure' _) (fail' _)
theorem shl' (x y : Int) : NR (Asl.shl x y : Spec.M Int) := ite' _ (pure' _) (fail' _)
theorem shr' (x y : Int) : NR (Asl.shr x y : Spec.M Int) := ite' _ (pure' _) (fail' _)
theorem floorLog2' (x : Int) : NR (Asl.FloorLog2 x : Spec.M Int) := ite' _ (pure' _) (fail' _)
theorem intSlice' (x lo n : Int) : NR (Asl.Int.slice x lo n : Spec.M Bits) :=
  ite' _ (pure' _) (fail' _)
theorem checkInt' (x : Int) (ok : Bool) : NR (Asl.checkInt x ok : Spec.M Int) :=
  ite' _ (pure' _) (fail' _)
theorem zeros' (n : Int) : NR (Asl.Bits.zeros n : Spec.M Bits) := ite' _ (pure' _) (fail' _)
theorem sInt' (x : Bits) : NR (Asl.Bits.SInt x : Spec.M Int) := ite' _ (pure' _) (fail' _)
theorem slice' (x : Bits) (lo n : Int) : NR (Asl.Bits.slice x lo n : Spec.M Bits) :=
  ite' _ (pure' _) (fail' _)
theorem setSlice' (x : Bits) (lo n : Int) (y : Bits) : NR (Asl.Bits.setSlice x lo n y : Spec.M Bits) :=
  ite' _ (pure' _) (fail' _)
theorem arrGet' {α} (a : Arr α) (n i : Int) : NR (Asl.Arr.get a n i : Spec.M α) :=
  ite' _ (pure' _) (fail' _)
theorem arrSet' {α} (a : Arr α) (n i : Int) (v : α) : NR (Asl.Arr.set a n i v : Spec.M (Arr α)) :=
  ite' _ (pure' _) (fail' _)
theorem arbBits' (n : Int) : NR (Asl.arbBits n : Spec.M Bits) :=
  ite' _ (bind' (arbBitVec' _) fun _ => pure' _) (fail' _)
theorem arbInt' (ok : Int → Bool) (dflt : Int) : NR (Asl.arbInt ok dflt : Spec.M Int) :=
  bind' arbInteger' fun _ => pure' _
theorem arbBool' : NR (Asl.arbBool : Spec.M Bool) := bind' (arbBitVec' _) fun _ => pure' _
theorem arbEnum' {α} [Inhabited α] (ls : List α) : NR (Asl.arbEnum ls : Spec.M α) :=
  bind' arbInteger' fun _ => pure' _
theorem memMapped' (get : St → Asl.Mem) (a : Bits) (n : Int) :
    NR (Asl.memMapped get a n : Spec.M Bool) := bind' get' fun _ => pure' _

end KrakenASL.Asl.NR

namespace KrakenASL.Spec

open KrakenASL.Asl (NR)

open Lean Meta Elab Tactic in
/-- On `NR (have j := v; b j)`, the do-notation's join point: prove `NR (v xs)` for all arguments
`xs` once, and `NR (b j)` from that for a fresh `j`, instead of inlining `v` into each use. -/
elab "nr_have" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (σ, α, m) := t.app3? ``Asl.NR | throwError "nr_have: not an NR goal"
    let .letE n ty v b _ := m.headBeta | throwError "nr_have: not a join point"
    let nr := t.appFn!.appFn!.appFn!
    let P? ← try
        some <$> withLocalDeclD n ty fun j => do
          let body ← forallTelescope ty fun xs _ => do
            mkForallFVars xs (← mkAppM ``Asl.NR #[mkAppN j xs])
          mkLambdaFVars #[j] body
      catch _ => pure none
    let some P := P? | do
      -- not code: substitute the value
      replaceMainGoal [← g.replaceTargetDefEq (mkApp3 nr σ α (b.instantiate1 v))]
    let hv ← mkFreshExprSyntheticOpaqueMVar (mkApp P v).headBeta
    let hbTy ← withLocalDeclD n ty fun j => do
      mkForallFVars #[j] (← mkArrow (mkApp P j).headBeta (mkApp3 nr σ α (b.instantiate1 j)))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    let u ← getLevel ty
    g.assign (mkAppN (mkConst ``Asl.NR.have' [u]) #[α, ty, P, v, .lam n ty b .default, hv, hb])
    replaceMainGoal [hv.mvarId!, hb.mvarId!]

open Lean Meta Elab Tactic in
/-- The lemma for a runtime primitive or a monad operation at the head of an `NR` goal. -/
meta def nrPrim : Name → Option Name
  | ``Bind.bind => some ``Asl.NR.bind'
  | ``Pure.pure => some ``Asl.NR.pure'
  | ``ite => some ``Asl.NR.ite'
  | ``dite => some ``Asl.NR.dite'
  | ``getThe => some ``Asl.NR.getThe'
  | ``MonadStateOf.get => some ``Asl.NR.get'
  | ``modifyThe => some ``Asl.NR.modifyThe'
  | ``MonadStateOf.set => some ``Asl.NR.set'
  | ``Asl.fail => some ``Asl.NR.fail'
  | ``Asl.MonadAsl.fail => some ``Asl.NR.monadFail'
  | ``StateT.lift => some ``Asl.NR.liftFail'
  | ``Asl.MonadAsl.arbBitVec => some ``Asl.NR.arbBitVec'
  | ``Asl.MonadAsl.arbInteger => some ``Asl.NR.arbInteger'
  | ``Spec.throwExn => some ``Asl.NR.throw'
  | ``Asl.assert => some ``Asl.NR.assert'
  | ``Asl.unreachable => some ``Asl.NR.unreachable'
  | ``Asl.div => some ``Asl.NR.div'
  | ``Asl.divrm => some ``Asl.NR.divrm'
  | ``Asl.mod => some ``Asl.NR.mod'
  | ``Asl.pow => some ``Asl.NR.pow'
  | ``Asl.shl => some ``Asl.NR.shl'
  | ``Asl.shr => some ``Asl.NR.shr'
  | ``Asl.FloorLog2 => some ``Asl.NR.floorLog2'
  | ``Asl.Int.slice => some ``Asl.NR.intSlice'
  | ``Asl.checkInt => some ``Asl.NR.checkInt'
  | ``Asl.Bits.zeros => some ``Asl.NR.zeros'
  | ``Asl.Bits.SInt => some ``Asl.NR.sInt'
  | ``Asl.Bits.slice => some ``Asl.NR.slice'
  | ``Asl.Bits.setSlice => some ``Asl.NR.setSlice'
  | ``Asl.Arr.get => some ``Asl.NR.arrGet'
  | ``Asl.Arr.set => some ``Asl.NR.arrSet'
  | ``Asl.arbBits => some ``Asl.NR.arbBits'
  | ``Asl.arbInt => some ``Asl.NR.arbInt'
  | ``Asl.arbBool => some ``Asl.NR.arbBool'
  | ``Asl.arbEnum => some ``Asl.NR.arbEnum'
  | ``Asl.memMapped => some ``Asl.NR.memMapped'
  | _ => none

open Lean Meta Elab Tactic in
/-- Prove `NR` of an unfolded definition, directed by the head of the code: a monad operation or
runtime primitive by its lemma above; a call of a function of the spec by its lemma `nr_f`
(proved earlier in this file) or a hypothesis (the induction hypotheses of a recursive group); a
join point of `do` notation by `nr_have`; a `match` by `split`. Hypotheses `∀ a, NR (f a)` are
introduced, and `e.retired = false` for a thrown `e` is decided. -/
elab "nr" : tactic => do
  let rec go (fuel : Nat) : TacticM Unit := do
    let some g := (← getUnsolvedGoals).head? | return
    match fuel with
    | 0 => throwError "nr: out of fuel"
    | fuel + 1 =>
    let t ← whnfR (← instantiateMVars (← g.getType))
    if t.isForall then
      let (_, g') ← g.intro1
      replaceMainGoal [g']
      return ← go fuel
    if t.isAppOfArity ``Eq 3 then
      evalTactic (← `(tactic| rfl))
      return ← go fuel
    let some (_, _, m) := t.app3? ``Asl.NR | throwError "nr: not an NR goal{indentExpr t}"
    let m := m.headBeta
    if m.isLet then
      evalTactic (← `(tactic| nr_have))
      return ← go fuel
    let hd := m.getAppFn
    let apply (n : Name) : TacticM Unit := do
      let gs ← g.apply (← mkConstWithFreshMVarLevels n)
      replaceMainGoal gs
    if let .const c _ := hd then
      if let some n := nrPrim c then
        apply n
        return ← go fuel
      let lemma := match c with
        | .str p s => Name.str p ("nr_" ++ s)
        | _ => c
      if (← getEnv).contains lemma then
        apply lemma
        return ← go fuel
      if (← isMatcher c) then
        evalTactic (← `(tactic| split))
        return ← go fuel
    evalTactic (← `(tactic| first | with_reducible apply_assumption | split | (dsimp -zeta only; done)))
    go fuel
  go 100000

/-! ## The generated spec's functions -/

theorem nr_krakenMemMapped : ∀ a0 a1, NR (krakenMemMapped a0 a1) := by
  intro a0 a1
  unfold krakenMemMapped
  nr

theorem nr_AArch64_EncodeSyncErrorSyndrome : ∀ a0, NR (AArch64_EncodeSyncErrorSyndrome a0) := by
  intro a0
  unfold AArch64_EncodeSyncErrorSyndrome
  nr

theorem nr_ImpDefBool : ∀ a0, NR (ImpDefBool a0) := by
  intro a0
  unfold ImpDefBool
  nr

theorem nr_IsExternalAbortOnWalk : ∀ a0, NR (IsExternalAbortOnWalk a0) := by
  intro a0
  unfold IsExternalAbortOnWalk
  nr

theorem nr_IsFeatureImplemented : ∀ a0, NR (IsFeatureImplemented a0) := by
  intro a0
  unfold IsFeatureImplemented
  nr

theorem nr_IsExternalSyncAbort : ∀ a0, NR (IsExternalSyncAbort a0) := by
  intro a0
  unfold IsExternalSyncAbort
  nr

theorem «nr_IsExternalSyncAbort-1» : ∀ a0, NR («IsExternalSyncAbort-1» a0) := by
  intro a0
  unfold «IsExternalSyncAbort-1»
  nr

theorem nr_IsSecondStage : ∀ a0, NR (IsSecondStage a0) := by
  intro a0
  unfold IsSecondStage
  nr

theorem nr_AArch64_InstructionSyndromeValid : ∀ a0, NR (AArch64_InstructionSyndromeValid a0) := by
  intro a0
  unfold AArch64_InstructionSyndromeValid
  nr

theorem nr_HCR_EL2 : NR HCR_EL2 := by
  unfold HCR_EL2
  nr

theorem nr_EffectiveHCR_EL2_E2H : NR EffectiveHCR_EL2_E2H := by
  unfold EffectiveHCR_EL2_E2H
  nr

theorem nr_HaveEL : ∀ a0, NR (HaveEL a0) := by
  intro a0
  unfold HaveEL
  nr

theorem nr_HaveSecureState : NR HaveSecureState := by
  unfold HaveSecureState
  nr

theorem nr_SCR : NR SCR := by
  unfold SCR
  nr

theorem nr_SCR_EL3 : NR SCR_EL3 := by
  unfold SCR_EL3
  nr

theorem nr_HaveAArch32EL : ∀ a0, NR (HaveAArch32EL a0) := by
  intro a0
  unfold HaveAArch32EL
  nr

theorem nr_HaveAArch64 : NR HaveAArch64 := by
  unfold HaveAArch64
  nr

theorem nr_SecureOnlyImplementation : NR SecureOnlyImplementation := by
  unfold SecureOnlyImplementation
  nr

theorem nr_IsSecureBelowEL3 : NR IsSecureBelowEL3 := by
  unfold IsSecureBelowEL3
  nr

theorem nr_EL2Enabled_rec_zero : NR (EL2Enabled_rec 0) := by
  simp -zeta only [EL2Enabled_rec]
  nr

theorem nr_EL2Enabled_rec_succ (fuel : Nat) (_ih0 : NR (EL2Enabled_rec fuel)) (_ih1 : (∀ a0, NR (ELUsingAArch32_rec fuel a0))) (_ih2 : (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1))) (_ih3 : (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1))) (_ih4 : (∀ a0, NR (ELIsInHost_rec fuel a0))) (_ih5 : NR (EffectiveSCR_EL3_RW_rec fuel)) (_ih6 : NR (EffectiveSCR_EL3_NS_rec fuel)) (_ih7 : NR (IsSecureEL2Enabled_rec fuel)) :
    NR (EL2Enabled_rec (fuel + 1)) := by
  simp -zeta only [EL2Enabled_rec]
  nr

theorem nr_ELUsingAArch32_rec_zero : ∀ a0, NR (ELUsingAArch32_rec 0 a0) := by
  intro a0
  simp -zeta only [ELUsingAArch32_rec]
  nr

theorem nr_ELUsingAArch32_rec_succ (fuel : Nat) (_ih0 : NR (EL2Enabled_rec fuel)) (_ih1 : (∀ a0, NR (ELUsingAArch32_rec fuel a0))) (_ih2 : (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1))) (_ih3 : (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1))) (_ih4 : (∀ a0, NR (ELIsInHost_rec fuel a0))) (_ih5 : NR (EffectiveSCR_EL3_RW_rec fuel)) (_ih6 : NR (EffectiveSCR_EL3_NS_rec fuel)) (_ih7 : NR (IsSecureEL2Enabled_rec fuel)) :
    ∀ a0, NR (ELUsingAArch32_rec (fuel + 1) a0) := by
  intro a0
  simp -zeta only [ELUsingAArch32_rec]
  nr

theorem nr_ELStateUsingAArch32_rec_zero : ∀ a0 a1, NR (ELStateUsingAArch32_rec 0 a0 a1) := by
  intro a0 a1
  simp -zeta only [ELStateUsingAArch32_rec]
  nr

theorem nr_ELStateUsingAArch32_rec_succ (fuel : Nat) (_ih0 : NR (EL2Enabled_rec fuel)) (_ih1 : (∀ a0, NR (ELUsingAArch32_rec fuel a0))) (_ih2 : (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1))) (_ih3 : (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1))) (_ih4 : (∀ a0, NR (ELIsInHost_rec fuel a0))) (_ih5 : NR (EffectiveSCR_EL3_RW_rec fuel)) (_ih6 : NR (EffectiveSCR_EL3_NS_rec fuel)) (_ih7 : NR (IsSecureEL2Enabled_rec fuel)) :
    ∀ a0 a1, NR (ELStateUsingAArch32_rec (fuel + 1) a0 a1) := by
  intro a0 a1
  simp -zeta only [ELStateUsingAArch32_rec]
  nr

theorem nr_ELStateUsingAArch32K_rec_zero : ∀ a0 a1, NR (ELStateUsingAArch32K_rec 0 a0 a1) := by
  intro a0 a1
  simp -zeta only [ELStateUsingAArch32K_rec]
  nr

theorem nr_ELStateUsingAArch32K_rec_succ (fuel : Nat) (_ih0 : NR (EL2Enabled_rec fuel)) (_ih1 : (∀ a0, NR (ELUsingAArch32_rec fuel a0))) (_ih2 : (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1))) (_ih3 : (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1))) (_ih4 : (∀ a0, NR (ELIsInHost_rec fuel a0))) (_ih5 : NR (EffectiveSCR_EL3_RW_rec fuel)) (_ih6 : NR (EffectiveSCR_EL3_NS_rec fuel)) (_ih7 : NR (IsSecureEL2Enabled_rec fuel)) :
    ∀ a0 a1, NR (ELStateUsingAArch32K_rec (fuel + 1) a0 a1) := by
  intro a0 a1
  simp -zeta only [ELStateUsingAArch32K_rec]
  nr

theorem nr_ELIsInHost_rec_zero : ∀ a0, NR (ELIsInHost_rec 0 a0) := by
  intro a0
  simp -zeta only [ELIsInHost_rec]
  nr

theorem nr_ELIsInHost_rec_succ (fuel : Nat) (_ih0 : NR (EL2Enabled_rec fuel)) (_ih1 : (∀ a0, NR (ELUsingAArch32_rec fuel a0))) (_ih2 : (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1))) (_ih3 : (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1))) (_ih4 : (∀ a0, NR (ELIsInHost_rec fuel a0))) (_ih5 : NR (EffectiveSCR_EL3_RW_rec fuel)) (_ih6 : NR (EffectiveSCR_EL3_NS_rec fuel)) (_ih7 : NR (IsSecureEL2Enabled_rec fuel)) :
    ∀ a0, NR (ELIsInHost_rec (fuel + 1) a0) := by
  intro a0
  simp -zeta only [ELIsInHost_rec]
  nr

theorem nr_EffectiveSCR_EL3_RW_rec_zero : NR (EffectiveSCR_EL3_RW_rec 0) := by
  simp -zeta only [EffectiveSCR_EL3_RW_rec]
  nr

theorem nr_EffectiveSCR_EL3_RW_rec_succ (fuel : Nat) (_ih0 : NR (EL2Enabled_rec fuel)) (_ih1 : (∀ a0, NR (ELUsingAArch32_rec fuel a0))) (_ih2 : (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1))) (_ih3 : (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1))) (_ih4 : (∀ a0, NR (ELIsInHost_rec fuel a0))) (_ih5 : NR (EffectiveSCR_EL3_RW_rec fuel)) (_ih6 : NR (EffectiveSCR_EL3_NS_rec fuel)) (_ih7 : NR (IsSecureEL2Enabled_rec fuel)) :
    NR (EffectiveSCR_EL3_RW_rec (fuel + 1)) := by
  simp -zeta only [EffectiveSCR_EL3_RW_rec]
  nr

theorem nr_EffectiveSCR_EL3_NS_rec_zero : NR (EffectiveSCR_EL3_NS_rec 0) := by
  simp -zeta only [EffectiveSCR_EL3_NS_rec]
  nr

theorem nr_EffectiveSCR_EL3_NS_rec_succ (fuel : Nat) (_ih0 : NR (EL2Enabled_rec fuel)) (_ih1 : (∀ a0, NR (ELUsingAArch32_rec fuel a0))) (_ih2 : (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1))) (_ih3 : (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1))) (_ih4 : (∀ a0, NR (ELIsInHost_rec fuel a0))) (_ih5 : NR (EffectiveSCR_EL3_RW_rec fuel)) (_ih6 : NR (EffectiveSCR_EL3_NS_rec fuel)) (_ih7 : NR (IsSecureEL2Enabled_rec fuel)) :
    NR (EffectiveSCR_EL3_NS_rec (fuel + 1)) := by
  simp -zeta only [EffectiveSCR_EL3_NS_rec]
  nr

theorem nr_IsSecureEL2Enabled_rec_zero : NR (IsSecureEL2Enabled_rec 0) := by
  simp -zeta only [IsSecureEL2Enabled_rec]
  nr

theorem nr_IsSecureEL2Enabled_rec_succ (fuel : Nat) (_ih0 : NR (EL2Enabled_rec fuel)) (_ih1 : (∀ a0, NR (ELUsingAArch32_rec fuel a0))) (_ih2 : (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1))) (_ih3 : (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1))) (_ih4 : (∀ a0, NR (ELIsInHost_rec fuel a0))) (_ih5 : NR (EffectiveSCR_EL3_RW_rec fuel)) (_ih6 : NR (EffectiveSCR_EL3_NS_rec fuel)) (_ih7 : NR (IsSecureEL2Enabled_rec fuel)) :
    NR (IsSecureEL2Enabled_rec (fuel + 1)) := by
  simp -zeta only [IsSecureEL2Enabled_rec]
  nr

theorem nr_EL2Enabled_rec_group (fuel : Nat) :
    NR (EL2Enabled_rec fuel) ∧
    (∀ a0, NR (ELUsingAArch32_rec fuel a0)) ∧
    (∀ a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1)) ∧
    (∀ a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1)) ∧
    (∀ a0, NR (ELIsInHost_rec fuel a0)) ∧
    NR (EffectiveSCR_EL3_RW_rec fuel) ∧
    NR (EffectiveSCR_EL3_NS_rec fuel) ∧
    NR (IsSecureEL2Enabled_rec fuel) := by
  induction fuel with
  | zero => exact ⟨nr_EL2Enabled_rec_zero, nr_ELUsingAArch32_rec_zero, nr_ELStateUsingAArch32_rec_zero, nr_ELStateUsingAArch32K_rec_zero, nr_ELIsInHost_rec_zero, nr_EffectiveSCR_EL3_RW_rec_zero, nr_EffectiveSCR_EL3_NS_rec_zero, nr_IsSecureEL2Enabled_rec_zero⟩
  | succ fuel ih =>
    obtain ⟨ih0, ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩ := ih
    exact ⟨nr_EL2Enabled_rec_succ fuel ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7,
      nr_ELUsingAArch32_rec_succ fuel ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7,
      nr_ELStateUsingAArch32_rec_succ fuel ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7,
      nr_ELStateUsingAArch32K_rec_succ fuel ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7,
      nr_ELIsInHost_rec_succ fuel ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7,
      nr_EffectiveSCR_EL3_RW_rec_succ fuel ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7,
      nr_EffectiveSCR_EL3_NS_rec_succ fuel ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7,
      nr_IsSecureEL2Enabled_rec_succ fuel ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7⟩
theorem nr_EL2Enabled_rec : ∀ fuel , NR (EL2Enabled_rec fuel) :=
  fun fuel => (nr_EL2Enabled_rec_group fuel).1
theorem nr_ELUsingAArch32_rec : ∀ fuel a0, NR (ELUsingAArch32_rec fuel a0) :=
  fun fuel => (nr_EL2Enabled_rec_group fuel).2.1
theorem nr_ELStateUsingAArch32_rec : ∀ fuel a0 a1, NR (ELStateUsingAArch32_rec fuel a0 a1) :=
  fun fuel => (nr_EL2Enabled_rec_group fuel).2.2.1
theorem nr_ELStateUsingAArch32K_rec : ∀ fuel a0 a1, NR (ELStateUsingAArch32K_rec fuel a0 a1) :=
  fun fuel => (nr_EL2Enabled_rec_group fuel).2.2.2.1
theorem nr_ELIsInHost_rec : ∀ fuel a0, NR (ELIsInHost_rec fuel a0) :=
  fun fuel => (nr_EL2Enabled_rec_group fuel).2.2.2.2.1
theorem nr_EffectiveSCR_EL3_RW_rec : ∀ fuel , NR (EffectiveSCR_EL3_RW_rec fuel) :=
  fun fuel => (nr_EL2Enabled_rec_group fuel).2.2.2.2.2.1
theorem nr_EffectiveSCR_EL3_NS_rec : ∀ fuel , NR (EffectiveSCR_EL3_NS_rec fuel) :=
  fun fuel => (nr_EL2Enabled_rec_group fuel).2.2.2.2.2.2.1
theorem nr_IsSecureEL2Enabled_rec : ∀ fuel , NR (IsSecureEL2Enabled_rec fuel) :=
  fun fuel => (nr_EL2Enabled_rec_group fuel).2.2.2.2.2.2.2

theorem nr_EL2Enabled : NR EL2Enabled := by
  unfold EL2Enabled
  nr

theorem nr_ELUsingAArch32 : ∀ a0, NR (ELUsingAArch32 a0) := by
  intro a0
  unfold ELUsingAArch32
  nr

theorem nr_EffectiveSCR_EL3_NS : NR EffectiveSCR_EL3_NS := by
  unfold EffectiveSCR_EL3_NS
  nr

theorem nr_EffectiveHCR_EL2_DC : NR EffectiveHCR_EL2_DC := by
  unfold EffectiveHCR_EL2_DC
  nr

theorem nr_HaveAArch32 : NR HaveAArch32 := by
  unfold HaveAArch32
  nr

theorem nr_UsingAArch32 : NR UsingAArch32 := by
  unfold UsingAArch32
  nr

theorem nr_EncodeLDFSC : ∀ a0 a1, NR (EncodeLDFSC a0 a1) := by
  intro a0 a1
  unfold EncodeLDFSC
  nr

theorem nr_GetLoadStoreType : NR GetLoadStoreType := by
  unfold GetLoadStoreType
  nr

theorem nr_IsExternalAbort : ∀ a0, NR (IsExternalAbort a0) := by
  intro a0
  unfold IsExternalAbort
  nr

theorem «nr_IsExternalAbort-1» : ∀ a0, NR («IsExternalAbort-1» a0) := by
  intro a0
  unfold «IsExternalAbort-1»
  nr

theorem nr_IsPFARValid : ∀ a0, NR (IsPFARValid a0) := by
  intro a0
  unfold IsPFARValid
  nr

theorem nr_LSInstructionSyndrome : NR LSInstructionSyndrome := by
  unfold LSInstructionSyndrome
  nr

theorem «nr_Zeros-1» : ∀ a0, NR («Zeros-1» a0) := by
  intro a0
  unfold «Zeros-1»
  nr

theorem nr_LS64InstructionSyndrome : NR LS64InstructionSyndrome := by
  unfold LS64InstructionSyndrome
  nr

theorem nr_ActionRequired : NR ActionRequired := by
  unfold ActionRequired
  nr

theorem nr_ErrorIsContained : NR ErrorIsContained := by
  unfold ErrorIsContained
  nr

theorem nr_ErrorIsSynchronized : NR ErrorIsSynchronized := by
  unfold ErrorIsSynchronized
  nr

theorem nr_FaultIsCorrected : NR FaultIsCorrected := by
  unfold FaultIsCorrected
  nr

theorem nr_ReportErrorAsUC : NR ReportErrorAsUC := by
  unfold ReportErrorAsUC
  nr

theorem nr_ReportErrorAsUER : NR ReportErrorAsUER := by
  unfold ReportErrorAsUER
  nr

theorem nr_ReportErrorAsUEU : NR ReportErrorAsUEU := by
  unfold ReportErrorAsUEU
  nr

theorem nr_StateIsRecoverable : NR StateIsRecoverable := by
  unfold StateIsRecoverable
  nr

theorem nr_PEErrorState : ∀ a0, NR (PEErrorState a0) := by
  intro a0
  unfold PEErrorState
  nr

theorem nr_AddressInNaturallyAlignedBlock : ∀ a0 a1, NR (AddressInNaturallyAlignedBlock a0 a1) := by
  intro a0 a1
  unfold AddressInNaturallyAlignedBlock
  nr

theorem nr_EDSCR : NR EDSCR := by
  unfold EDSCR
  nr

theorem nr_EffectiveSCR_EL3_NSE : NR EffectiveSCR_EL3_NSE := by
  unfold EffectiveSCR_EL3_NSE
  nr

theorem nr_SecurityStateAtEL : ∀ a0, NR (SecurityStateAtEL a0) := by
  intro a0
  unfold SecurityStateAtEL
  nr

theorem nr_CurrentSecurityState : NR CurrentSecurityState := by
  unfold CurrentSecurityState
  nr

theorem nr_DBGOSDLR : NR DBGOSDLR := by
  unfold DBGOSDLR
  nr

theorem nr_DBGPRCR : NR DBGPRCR := by
  unfold DBGPRCR
  nr

theorem nr_DBGPRCR_EL1 : NR DBGPRCR_EL1 := by
  unfold DBGPRCR_EL1
  nr

theorem nr_Halted : NR Halted := by
  unfold Halted
  nr

theorem nr_OSDLR_EL1 : NR OSDLR_EL1 := by
  unfold OSDLR_EL1
  nr

theorem nr_DoubleLockStatus : NR DoubleLockStatus := by
  unfold DoubleLockStatus
  nr

theorem nr_ExternalInvasiveDebugEnabled : NR ExternalInvasiveDebugEnabled := by
  unfold ExternalInvasiveDebugEnabled
  nr

theorem nr_ExternalRealmInvasiveDebugEnabled : NR ExternalRealmInvasiveDebugEnabled := by
  unfold ExternalRealmInvasiveDebugEnabled
  nr

theorem nr_ExternalSecureInvasiveDebugEnabled : NR ExternalSecureInvasiveDebugEnabled := by
  unfold ExternalSecureInvasiveDebugEnabled
  nr

theorem nr_ExternalRootInvasiveDebugEnabled : NR ExternalRootInvasiveDebugEnabled := by
  unfold ExternalRootInvasiveDebugEnabled
  nr

theorem nr_HaltingAllowed : NR HaltingAllowed := by
  unfold HaltingAllowed
  nr

theorem nr_OSLSR_EL1 : NR OSLSR_EL1 := by
  unfold OSLSR_EL1
  nr

theorem nr_HaltOnBreakpointOrWatchpoint : NR HaltOnBreakpointOrWatchpoint := by
  unfold HaltOnBreakpointOrWatchpoint
  nr

theorem nr_ImpDefBit : ∀ a0, NR (ImpDefBit a0) := by
  intro a0
  unfold ImpDefBit
  nr

theorem nr_InStreamingMode : NR InStreamingMode := by
  unfold InStreamingMode
  nr

theorem nr_IsContiguousSVEAccess : ∀ a0, NR (IsContiguousSVEAccess a0) := by
  intro a0
  unfold IsContiguousSVEAccess
  nr

theorem nr_IsSIMDFPAccess : ∀ a0, NR (IsSIMDFPAccess a0) := by
  intro a0
  unfold IsSIMDFPAccess
  nr

theorem nr_IsSMEAccess : ∀ a0, NR (IsSMEAccess a0) := by
  intro a0
  unfold IsSMEAccess
  nr

theorem nr_IsRelaxedWatchpointAccess : ∀ a0, NR (IsRelaxedWatchpointAccess a0) := by
  intro a0
  unfold IsRelaxedWatchpointAccess
  nr

theorem nr_WatchpointFARNotPrecise : ∀ a0, NR (WatchpointFARNotPrecise a0) := by
  intro a0
  unfold WatchpointFARNotPrecise
  nr

theorem nr_WatchpointRelatedSyndrome : ∀ a0, NR (WatchpointRelatedSyndrome a0) := by
  intro a0
  unfold WatchpointRelatedSyndrome
  nr

theorem nr_AArch64_FaultSyndrome : ∀ a0 a1 a2, NR (AArch64_FaultSyndrome a0 a1 a2) := by
  intro a0 a1 a2
  unfold AArch64_FaultSyndrome
  nr

theorem nr_ExceptionSyndrome : ∀ a0, NR (ExceptionSyndrome a0) := by
  intro a0
  unfold ExceptionSyndrome
  nr

theorem nr_IPAValid : ∀ a0, NR (IPAValid a0) := by
  intro a0
  unfold IPAValid
  nr

theorem «nr_ZeroExtend-1» : ∀ a0 a1 a2, NR («ZeroExtend-1» a0 a1 a2) := by
  intro a0 a1 a2
  unfold «ZeroExtend-1»
  nr

theorem nr_AArch64_AbortSyndrome : ∀ a0 a1 a2, NR (AArch64_AbortSyndrome a0 a1 a2) := by
  intro a0 a1 a2
  unfold AArch64_AbortSyndrome
  nr

theorem nr_AArch64_TakeException : ∀ a0 a1 a2 a3, NR (AArch64_TakeException a0 a1 a2 a3) := by
  intro a0 a1 a2 a3
  unfold AArch64_TakeException
  nr

theorem nr_MDCR_EL2 : NR MDCR_EL2 := by
  unfold MDCR_EL2
  nr

theorem nr_ThisInstrAddr : ∀ a0, NR (ThisInstrAddr a0) := by
  intro a0
  unfold ThisInstrAddr
  nr

theorem nr_AArch64_BreakpointException : ∀ a0, NR (AArch64_BreakpointException a0) := by
  intro a0
  unfold AArch64_BreakpointException
  nr

theorem nr_HCRX_EL2 : NR HCRX_EL2 := by
  unfold HCRX_EL2
  nr

theorem nr_IsHCRXEL2Enabled : NR IsHCRXEL2Enabled := by
  unfold IsHCRXEL2Enabled
  nr

theorem nr_IsSCTLR2EL1Enabled : NR IsSCTLR2EL1Enabled := by
  unfold IsSCTLR2EL1Enabled
  nr

theorem nr_IsSCTLR2EL2Enabled : NR IsSCTLR2EL2Enabled := by
  unfold IsSCTLR2EL2Enabled
  nr

theorem nr_SCTLR2_EL1 : NR SCTLR2_EL1 := by
  unfold SCTLR2_EL1
  nr

theorem nr_SCTLR2_EL2 : NR SCTLR2_EL2 := by
  unfold SCTLR2_EL2
  nr

theorem nr_AArch64_RouteToSErrorOffset : ∀ a0, NR (AArch64_RouteToSErrorOffset a0) := by
  intro a0
  unfold AArch64_RouteToSErrorOffset
  nr

theorem nr_EffectiveEA : NR EffectiveEA := by
  unfold EffectiveEA
  nr

theorem nr_EffectiveHCRX_EL2_TMEA : NR EffectiveHCRX_EL2_TMEA := by
  unfold EffectiveHCRX_EL2_TMEA
  nr

theorem nr_HCR2 : NR HCR2 := by
  unfold HCR2
  nr

theorem nr_EffectiveHCR_TEA : NR EffectiveHCR_TEA := by
  unfold EffectiveHCR_TEA
  nr

theorem nr_EffectiveSCR_EL3_TMEA : NR EffectiveSCR_EL3_TMEA := by
  unfold EffectiveSCR_EL3_TMEA
  nr

theorem nr_HCR : NR HCR := by
  unfold HCR
  nr

theorem nr_EffectiveTGE : NR EffectiveTGE := by
  unfold EffectiveTGE
  nr

theorem nr_SyncExternalAbortTarget : ∀ a0, NR (SyncExternalAbortTarget a0) := by
  intro a0
  unfold SyncExternalAbortTarget
  nr

theorem nr_AArch64_DataAbort : ∀ a0, NR (AArch64_DataAbort a0) := by
  intro a0
  unfold AArch64_DataAbort
  nr

theorem nr_AArch64_InstructionAbort : ∀ a0, NR (AArch64_InstructionAbort a0) := by
  intro a0
  unfold AArch64_InstructionAbort
  nr

theorem nr_AArch64_RaiseTagCheckFault : ∀ a0, NR (AArch64_RaiseTagCheckFault a0) := by
  intro a0
  unfold AArch64_RaiseTagCheckFault
  nr

theorem nr_AArch64_VectorCatchException : ∀ a0, NR (AArch64_VectorCatchException a0) := by
  intro a0
  unfold AArch64_VectorCatchException
  nr

theorem nr_AArch64_WatchpointException : ∀ a0, NR (AArch64_WatchpointException a0) := by
  intro a0
  unfold AArch64_WatchpointException
  nr

theorem nr_IsDebugException : ∀ a0, NR (IsDebugException a0) := by
  intro a0
  unfold IsDebugException
  nr

theorem nr_PendSErrorException : ∀ a0, NR (PendSErrorException a0) := by
  intro a0
  unfold PendSErrorException
  nr

theorem nr_ReportAsGPCException : ∀ a0, NR (ReportAsGPCException a0) := by
  intro a0
  unfold ReportAsGPCException
  nr

theorem nr_EncodeGPCSC : ∀ a0, NR (EncodeGPCSC a0) := by
  intro a0
  unfold EncodeGPCSC
  nr

theorem nr_TakeGPCException : ∀ a0, NR (TakeGPCException a0) := by
  intro a0
  unfold TakeGPCException
  nr

theorem nr_AArch64_Abort : ∀ a0, NR (AArch64_Abort a0) := by
  intro a0
  unfold AArch64_Abort
  nr

theorem nr_GPCNoFault : NR GPCNoFault := by
  unfold GPCNoFault
  nr

theorem nr_NoFault : NR NoFault := by
  unfold NoFault
  nr

theorem «nr_NoFault-2» : ∀ a0 a1, NR («NoFault-2» a0 a1) := by
  intro a0 a1
  unfold «NoFault-2»
  nr

theorem nr_KrakenMemCheck : ∀ a0 a1 a2, NR (KrakenMemCheck a0 a1 a2) := by
  intro a0 a1 a2
  unfold KrakenMemCheck
  nr

theorem nr_AArch64_SPAlignmentFault : NR AArch64_SPAlignmentFault := by
  unfold AArch64_SPAlignmentFault
  nr


end KrakenASL.Spec
