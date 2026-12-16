module

public import LeanQbe.T.CT.PublicFlowBase
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKitLemmas

/-!
# Static Forward Public-Flow Analysis & Soundness (`CT/PublicFlow`)

Continuation of `CT.PublicFlowBase` (re-exported via `public import`): unconditional validator
soundness (`inferPublicPlan_valid`), trace-reconstruction uniqueness, and the main
constant-time soundness theorems (`PublicFlow.sound`, `PublicFlow.sound_two_runs`).
-/
set_option autoImplicit false

public section

namespace LeanQbe.T.CT

/-! ## Unconditional Validator Soundness of `inferPublicPlan` (`inferPublicPlan_valid`) -/

theorem checkJumpArgsPub_nil (pubEnv : List Bool) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → checkJumpArgsPub pubEnv args [] = true
  | [], () => rfl
  | _ :: _, (_, as) => checkJumpArgsPub_nil pubEnv as

theorem listGet?_pushTypes_allNil :
    (sig : List (List Ty)) → (blkPub : List (List Bool)) →
    (∀ j, (listGet? blkPub j).getD [] = []) →
    ∀ j, (listGet? (pushTypes (sig.map fun _ => ([] : List Bool)) blkPub) j).getD [] = []
  | [], blkPub, hall, j => hall j
  | _ :: sig, blkPub, hall, j => by
    dsimp only [List.map, pushTypes]
    refine listGet?_pushTypes_allNil sig ([] :: blkPub) (fun i => ?_) j
    cases i with
    | zero => rfl
    | succ i => exact hall i

mutual
theorem pushMask_nil : (ts : List Ty) → (env : List Bool) →
    pushMask ts [] env = pushRepeatedBool ts false env
  | [], _ => rfl
  | _ :: ts, env => pushMask_nil ts (false :: env)
theorem checkPubTFlat_leaf_of_allNil {rs : List Ty} (pubEnv : List Bool)
    (blkPub : List (List Bool)) (hblk : ∀ j, (listGet? blkPub j).getD [] = []) :
    (tf : TFlat rs) → checkPubTFlat pubEnv blkPub tf .leaf = true
  | .let_ op k => checkPubTFlat_leaf_of_allNil (stepLetPub pubEnv op) blkPub hblk k
  | .roAddr _ k | .fnAddr _ k => checkPubTFlat_leaf_of_allNil (true :: pubEnv) blkPub hblk k
  | .load _ a k => checkPubTFlat_leaf_of_allNil (false :: markArgPublic pubEnv a) blkPub hblk k
  | .store _ a k => checkPubTFlat_leaf_of_allNil (markArgPublic pubEnv a) blkPub hblk k
  | .call _ bs _ k _ | .callTable _ bs _ _ k =>
    checkPubTFlat_leaf_of_allNil (pushRepeatedBool bs false pubEnv) blkPub hblk k
  | .callInd fn bs _ k =>
    checkPubTFlat_leaf_of_allNil (pushRepeatedBool bs false (markArgPublic pubEnv fn))
      blkPub hblk k
  | .stackalloc _ _ ts body k => by
    dsimp only [checkPubTFlat, PubPlan.branchT, PubPlan.branchE]
    have hnil : ∀ j, (listGet? ([[]] : List (List Bool)) j).getD [] = [] := by
      intro j; cases j <;> rfl
    rw [checkPubTFlat_leaf_of_allNil _ [[]] hnil body,
      checkPubTFlat_leaf_of_allNil _ blkPub hblk k]
    rfl
  | .jnz c t e => by
    dsimp only [checkPubTFlat, PubPlan.branchT, PubPlan.branchE]
    rw [checkPubTFlat_leaf_of_allNil _ blkPub hblk t,
      checkPubTFlat_leaf_of_allNil _ blkPub hblk e]
    rfl
  | .jump j args => by
    dsimp only [checkPubTFlat]
    rw [hblk j]
    exact checkJumpArgsPub_nil pubEnv args
  | .ret _ | .exit _ _ | .hlt => rfl
  | .group (sig := sig) bodies k => by
    dsimp only [checkPubTFlat]
    have hblk' := listGet?_pushTypes_allNil sig blkPub hblk
    rw [checkPubTBlocks_leaf_of_allNil pubEnv _ hblk' bodies,
      checkPubTFlat_leaf_of_allNil pubEnv _ hblk' k]
    rfl

theorem checkPubTBlocks_leaf_of_allNil {rs : List Ty} (pubEnv : List Bool)
    (blkPub : List (List Bool)) (hblk : ∀ j, (listGet? blkPub j).getD [] = []) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    checkPubTBlocks pubEnv blkPub (sig.map fun _ => ([] : List Bool)) bs (leafPlanB sig) = true
  | [], .nil => rfl
  | ts :: _, .cons b bs => by
    unfold checkPubTBlocks
    dsimp only [List.map, leafPlanB]
    rw [checkPubTFlat_leaf_of_allNil (pushMask ts [] pubEnv) blkPub hblk b,
      checkPubTBlocks_leaf_of_allNil pubEnv blkPub hblk bs]
    rfl
end

/-- `inferPublicPlanAux` always produces a plan accepted by `checkPubTFlat` whenever all outer
in-scope blocks in `blkPub` have already been validated (in particular when `blkPub = []` or
fallbacks use `[]`). -/
theorem inferPublicPlanAux_valid_of_allNil {rs : List Ty} (pubEnv : List Bool)
    (blkPub : List (List Bool)) (hblk : ∀ j, (listGet? blkPub j).getD [] = []) :
    (tf : TFlat rs) → checkPubTFlat pubEnv blkPub tf (inferPublicPlanAux pubEnv blkPub tf) = true
  | .let_ op k => inferPublicPlanAux_valid_of_allNil (stepLetPub pubEnv op) blkPub hblk k
  | .roAddr _ k | .fnAddr _ k => inferPublicPlanAux_valid_of_allNil (true :: pubEnv) blkPub hblk k
  | .load _ a k =>
    inferPublicPlanAux_valid_of_allNil (false :: markArgPublic pubEnv a) blkPub hblk k
  | .store _ a k =>
    inferPublicPlanAux_valid_of_allNil (markArgPublic pubEnv a) blkPub hblk k
  | .call _ bs _ k _ | .callTable _ bs _ _ k =>
    inferPublicPlanAux_valid_of_allNil (pushRepeatedBool bs false pubEnv) blkPub hblk k
  | .callInd fn bs _ k =>
    inferPublicPlanAux_valid_of_allNil (pushRepeatedBool bs false (markArgPublic pubEnv fn))
      blkPub hblk k
  | .stackalloc _ _ ts body k => by
    dsimp only [inferPublicPlanAux, checkPubTFlat, PubPlan.branchT, PubPlan.branchE]
    have hnil : ∀ j, (listGet? ([[]] : List (List Bool)) j).getD [] = [] := by
      intro j; cases j <;> rfl
    rw [inferPublicPlanAux_valid_of_allNil _ [[]] hnil body,
      inferPublicPlanAux_valid_of_allNil _ blkPub hblk k]
    rfl
  | .jnz c t e => by
    dsimp only [inferPublicPlanAux, checkPubTFlat, PubPlan.branchT, PubPlan.branchE]
    rw [inferPublicPlanAux_valid_of_allNil _ blkPub hblk t,
      inferPublicPlanAux_valid_of_allNil _ blkPub hblk e]
    rfl
  | .jump j args => by
    dsimp only [inferPublicPlanAux, checkPubTFlat]
    rw [hblk j]
    exact checkJumpArgsPub_nil pubEnv args
  | .ret _ | .exit _ _ | .hlt => rfl
  | .group (sig := sig) bodies k => by
    dsimp only [inferPublicPlanAux]
    split <;> rename_i hlen
    · split <;> rename_i hok
      · dsimp only [checkPubTFlat]
        rw [hlen]
        simp only [↓reduceIte, hok]
      · exact checkPubTFlat_leaf_of_allNil pubEnv blkPub hblk (.group bodies k)
    · exact checkPubTFlat_leaf_of_allNil pubEnv blkPub hblk (.group bodies k)

/-- Every plan produced by `inferPublicPlan as tf` passes the total kernel validator
`checkPubTFlat`. -/
theorem inferPublicPlan_valid (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    checkPubTFlat (initPubEnv as) [] tf (inferPublicPlan as tf) = true :=
  inferPublicPlanAux_valid_of_allNil (initPubEnv as) [] (fun _ => rfl) tf

/-! ## `EnvMatchesPub` Lookup & Step-Preservation Lemmas -/

theorem castTy_eq_some {V : Ty → Type} {t₁ t₂ : Ty} {v₁ : V t₁} {v₂ : V t₂}
    (h : castTy t₁ t₂ v₁ = some v₂) : ∃ heq : t₁ = t₂, heq ▸ v₁ = v₂ := by
  cases t₁ with
  | bool => cases t₂ with | bool => cases h; exact ⟨rfl, rfl⟩ | _ => nomatch h
  | bits m =>
    cases t₂ with
    | bits n =>
      dsimp only [castTy] at h
      split at h <;> rename_i hmn
      · subst hmn; cases h; exact ⟨rfl, rfl⟩
      · nomatch h
    | _ => nomatch h
  | float f =>
    cases t₂ with
    | float g =>
      dsimp only [castTy] at h
      split at h <;> rename_i hfg
      · subst hfg; cases h; exact ⟨rfl, rfl⟩
      · nomatch h
    | _ => nomatch h
  | pair a₁ b₁ =>
    cases t₂ with
    | pair a₂ b₂ =>
      dsimp only [castTy] at h
      cases h1 : tyDecEq a₁ a₂ <;> rw [h1] at h
      · nomatch h
      · rename_i ha
        cases h2 : tyDecEq b₁ b₂ <;> rw [h2] at h
        · nomatch h
        · rename_i hb; subst ha; subst hb; cases h; exact ⟨rfl, rfl⟩
    | _ => nomatch h

theorem EnvMatchesPub.lookup_eq {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs)
    {idx : Nat} (hpub : listGet? pubEnv idx = some true) :
    ∃ e, listGet? pv idx = some (some e) ∧ listGet? vs idx = some e := by
  induction hm generalizing idx with
  | nil => nomatch hpub
  | consTrue _ ih => cases idx with | zero => exact ⟨_, rfl, rfl⟩ | succ idx => exact ih hpub
  | consFalse _ ih => cases idx with | zero => nomatch hpub | succ idx => exact ih hpub

/-- **Operand-level public evaluation soundness**: whenever `EnvMatchesPub pubEnv pv vs` holds and
`isPublicArg pubEnv a = true`, `evalPubArg pv a` recovers the exact runtime value `a'.val` from
`pv` alone (`0` dependence on secret slots of `vs`). -/
theorem PublicFlow_evalPubArg_sound {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs)
    {t : Ty} {a : Arg K t} {a' : Arg Val t}
    (hpub : isPublicArg pubEnv a = true)
    (hda : denoteArg vs a = some a') :
    evalPubArg pv a = some a'.val := by
  cases a with
  | imm c =>
    cases hda
    rfl
  | var idx =>
    dsimp only [isPublicArg] at hpub
    cases hg : listGet? pubEnv idx with
    | none => rw [hg] at hpub; nomatch hpub
    | some b =>
      rw [hg] at hpub
      cases b with
      | false => nomatch hpub
      | true =>
        obtain ⟨⟨t', v'⟩, hpv, hvs⟩ := hm.lookup_eq hg
        dsimp only [denoteArg, lookupV] at hda
        rw [hvs] at hda
        dsimp only at hda
        dsimp only [evalPubArg, lookupPubV]
        rw [hpv]
        dsimp only
        cases hcast : castTy t' t v' with
        | none => rw [hcast] at hda; nomatch hda
        | some v =>
          rw [hcast] at hda
          cases hda
          rfl

theorem PublicFlow_evalPubArgs_sound {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    arePublicArgs pubEnv args = true →
    denoteArgs vs args = some args' →
    evalPubArgs pv args = some (vals args')
  | [], (), (), _, _ => rfl
  | _ :: _, (a, as), (a', as'), hpub, hda => by
    simp only [arePublicArgs, Bool.and_eq_true] at hpub
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vs a with
    | none => rw [e₁] at hda; nomatch hda
    | some x =>
      rw [e₁] at hda
      cases e₂ : denoteArgs vs as with
      | none => rw [e₂] at hda; nomatch hda
      | some xs =>
        rw [e₂] at hda
        cases hda
        dsimp only [evalPubArgs, vals]
        rw [PublicFlow_evalPubArg_sound hm hpub.1 e₁,
          PublicFlow_evalPubArgs_sound hm hpub.2 e₂]

theorem EnvMatchesPub.listSet_true {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs) :
    ∀ (idx : Nat) {t : Ty} (v : Val t),
      listGet? vs idx = some ⟨t, v⟩ →
      EnvMatchesPub (listSetBool pubEnv idx true) (listSetPubVal pv idx (some ⟨t, v⟩)) vs := by
  induction hm with
  | nil => intro _ _ _ h; nomatch h
  | consTrue hrest ih =>
    intro idx t v h
    cases idx with
    | zero =>
      cases h
      exact .consTrue hrest
    | succ idx =>
      exact .consTrue (ih idx v h)
  | consFalse hrest ih =>
    intro idx t v h
    cases idx with
    | zero =>
      cases h
      exact .consTrue hrest
    | succ idx =>
      exact .consFalse (ih idx v h)

theorem EnvMatchesPub.markArg {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs)
    {t : Ty} {a : Arg K t} {a' : Arg Val t} (hda : denoteArg vs a = some a') :
    EnvMatchesPub (markArgPublic pubEnv a) (markArgPubVal pv a a'.val) vs := by
  cases a with
  | imm _ => exact hm
  | var idx =>
    dsimp only [denoteArg, lookupV] at hda
    cases hvs : listGet? vs idx with
    | none => rw [hvs] at hda; nomatch hda
    | some e =>
      rw [hvs] at hda
      rcases e with ⟨t', v'⟩
      dsimp only at hda
      cases hc : castTy t' t v' with
      | none => rw [hc] at hda; nomatch hda
      | some v =>
        rw [hc] at hda
        cases hda
        obtain ⟨rfl, rfl⟩ := castTy_eq_some hc
        exact hm.listSet_true idx v' hvs

theorem EnvMatchesPub.pushNone :
    (ts : List Ty) → (xs : Tup Val ts) →
    {pubEnv : List Bool} → {pv : PubValEnv} → {vs : List ((t : Ty) × Val t)} →
    EnvMatchesPub pubEnv pv vs →
    EnvMatchesPub (pushRepeatedBool ts false pubEnv) (pushNonePubVals ts pv) (pushTup xs vs)
  | [], (), _, _, _, hm => hm
  | _ :: ts, (_, xs), _, _, _, hm => EnvMatchesPub.pushNone ts xs (.consFalse hm)

theorem EnvMatchesPub.pushSome :
    {ts : List Ty} → (xs : Tup Val ts) →
    {pubEnv : List Bool} → {pv : PubValEnv} → {vs : List ((t : Ty) × Val t)} →
    EnvMatchesPub pubEnv pv vs →
    EnvMatchesPub (pushRepeatedBool ts true pubEnv) (pushSomePubVals xs pv) (pushTup xs vs)
  | [], (), _, _, _, hm => hm
  | _ :: _, (_, xs), _, _, _, hm => EnvMatchesPub.pushSome xs (.consTrue hm)

theorem EnvMatchesPub.init (as : List Ty) (xs : Tup Val as) :
    EnvMatchesPub (initPubEnv as) (initPubValEnv as) (pushTup xs []) :=
  EnvMatchesPub.pushNone as xs .nil

theorem EnvMatchesPub.pushJump {pubJump : List Bool} {pvJump : PubValEnv}
    {vsJump : List ((t : Ty) × Val t)} (hmJump : EnvMatchesPub pubJump pvJump vsJump) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    (mask : List Bool) →
    {pubAmb : List Bool} → {pvAmb : PubValEnv} → {vsAmb : List ((t : Ty) × Val t)} →
    EnvMatchesPub pubAmb pvAmb vsAmb →
    checkJumpArgsPub pubJump args mask = true →
    denoteArgs vsJump args = some args' →
    EnvMatchesPub (pushMask ts mask pubAmb)
      (pushJumpPubVals pvJump args mask pvAmb) (pushTup (vals args') vsAmb)
  | [], (), (), _, _, _, _, hmAmb, _, _ => hmAmb
  | t :: ts, (a, as), (a', as'), b :: bs, _, _, _, hmAmb, hchk, hda => by
    simp only [checkJumpArgsPub, Bool.and_eq_true] at hchk
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vsJump a with
    | none => rw [e₁] at hda; nomatch hda
    | some x =>
      rw [e₁] at hda
      cases e₂ : denoteArgs vsJump as with
      | none => rw [e₂] at hda; nomatch hda
      | some xs =>
        rw [e₂] at hda
        cases hda
        cases b with
        | false =>
          exact EnvMatchesPub.pushJump hmJump bs (.consFalse hmAmb) hchk.2 e₂
        | true =>
          simp only [Bool.not_true, Bool.false_or] at hchk
          have hev := PublicFlow_evalPubArg_sound hmJump hchk.1 e₁
          dsimp only [pushMask, pushJumpPubVals, vals, pushTup]
          rw [hev]
          exact EnvMatchesPub.pushJump hmJump bs (.consTrue hmAmb) hchk.2 e₂
  | _ :: ts, (a, as), (a', as'), [], _, _, _, hmAmb, hchk, hda => by
    dsimp only [checkJumpArgsPub] at hchk
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vsJump a with
    | none => rw [e₁] at hda; nomatch hda
    | some x =>
      rw [e₁] at hda
      cases e₂ : denoteArgs vsJump as with
      | none => rw [e₂] at hda; nomatch hda
      | some xs =>
        rw [e₂] at hda
        cases hda
        dsimp only [pushMask, pushJumpPubVals, vals, pushTup]
        exact EnvMatchesPub.pushJump hmJump [] (.consFalse hmAmb) hchk e₂

theorem evalPublicRetArgs_eq_maskRuntimeRets {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs) :
    {rs : List Ty} → {vsRet : Tup (Arg K) rs} → {vsRet' : Tup (Arg Val) rs} →
    denoteArgs vs vsRet = some vsRet' →
    evalPublicRetArgs pubEnv pv vsRet = maskRuntimeRets pubEnv vsRet (vals vsRet')
  | [], (), (), _ => rfl
  | t :: _, (a, as), (a', as'), hda => by
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vs a with
    | none => rw [e₁] at hda; nomatch hda
    | some x =>
      rw [e₁] at hda
      cases e₂ : denoteArgs vs as with
      | none => rw [e₂] at hda; nomatch hda
      | some xs =>
        rw [e₂] at hda
        cases hda
        dsimp only [evalPublicRetArgs, maskRuntimeRets, vals]
        by_cases hp : isPublicArg pubEnv a = true
        · simp only [hp, ↓reduceIte, PublicFlow_evalPubArg_sound hm hp e₁, Option.map]
          exact congrArg _ (evalPublicRetArgs_eq_maskRuntimeRets hm e₂)
        · have hpf : isPublicArg pubEnv a = false := Bool.eq_false_iff.mpr hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          exact congrArg _ (evalPublicRetArgs_eq_maskRuntimeRets hm e₂)

theorem asDeclassifyOp?_eq_some {ts : List Ty} {op : Op K ts}
    {t : Ty} {a : Arg K t} {pl : PLift (ts = [t])}
    (h : asDeclassifyOp? op = some ⟨t, a, pl⟩) :
    ∃ hts : ts = [t], hts ▸ op = (⟨.declassify t, (a, ())⟩ : Op K [t]) := by
  rcases op with ⟨code, args⟩
  dsimp only [asDeclassifyOp?] at h
  cases code with
  | declassify td =>
    rcases args with ⟨a₀, ⟨⟩⟩
    dsimp only [matchDeclassifyCode] at h
    cases h
    exact ⟨rfl, rfl⟩
  | _ => simp [matchDeclassifyCode] at h

theorem asPrefetchOp?_eq_some {ts : List Ty} {op : Op K ts}
    {a : Arg K i64} {pl : PLift (ts = [])}
    (h : asPrefetchOp? op = some (a, pl)) :
    ∃ (hts : ts = []) (hint : PrefetchHint),
      hts ▸ op = (⟨.prefetch hint, (a, ())⟩ : Op K []) := by
  rcases op with ⟨code, args⟩
  dsimp only [asPrefetchOp?] at h
  cases code with
  | prefetch hint =>
    rcases args with ⟨a', ⟨⟩⟩
    dsimp only [matchPrefetchCode] at h
    injection h with hpair
    injection hpair with ha _
    subst ha
    exact ⟨rfl, hint, rfl⟩
  | _ => simp [matchPrefetchCode] at h

/-- Forward step soundness for `.let_`: executing `op` in `(ObsSem.ctDefault prof)` produces events
that `stepLetRecon` deterministically consumes while preserving `EnvMatchesPub`. -/
theorem stepLetRecon_sound (prof : DoitProfile) {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs)
    {ts : List Ty} (op : Op K ts) {args' : Tup (Arg Val) op.sig}
    (hda : denoteArgs vs op.args = some args')
    (xs : Tup Val ts)
    (hdet_eq : op.code.isDeterministic = true → xs = op.code.evalDet (vals args')) :
    ∃ (pv' : PubValEnv) (bound : List ((t : Ty) × Val t)),
      EnvMatchesPub (stepLetPub pubEnv op) pv' (pushTup xs vs) ∧
      ∀ (rest : LeakTrace),
        stepLetRecon prof pubEnv pv op (op.code.leakEvents prof (vals args') ++ rest) =
          some (pv', bound, op.code.leakEvents prof (vals args'), rest) := by
  cases hdec : asDeclassifyOp? op with
  | some p =>
    rcases p with ⟨t, a, pl⟩
    have hm_pub : stepLetPub pubEnv op = true :: markArgPublic pubEnv a := by
      dsimp only [stepLetPub]; rw [hdec]
    obtain ⟨rfl, hop⟩ := asDeclassifyOp?_eq_some hdec
    dsimp only at hop
    subst hop
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vs a with
    | none => rw [e₁] at hda; nomatch hda
    | some va =>
      rw [e₁] at hda
      dsimp only at hda
      cases hda
      have hxs : xs = (va.val, ()) := hdet_eq rfl
      subst hxs
      refine ⟨some ⟨t, va.val⟩ :: markArgPubVal pv a va.val, [⟨t, va.val⟩], ?_, fun rest => ?_⟩
      · rw [hm_pub]; exact .consTrue (hm.markArg e₁)
      · dsimp only [stepLetRecon, asDeclassifyOp?, matchDeclassifyCode, vals, OpCode.leakEvents,
          List.singleton_append]
        rw [LeakEvent.decodePublicVal?_publicVal]
  | none =>
    cases hpre : asPrefetchOp? op with
    | some p =>
      rcases p with ⟨a, pl⟩
      have hm_pub : stepLetPub pubEnv op = markArgPublic pubEnv a := by
        dsimp only [stepLetPub]; rw [hdec, hpre]
      obtain ⟨rfl, hint, hop⟩ := asPrefetchOp?_eq_some hpre
      dsimp only at hop
      subst hop
      dsimp only [denoteArgs] at hda
      cases e₁ : denoteArg vs a with
      | none => rw [e₁] at hda; nomatch hda
      | some va =>
        rw [e₁] at hda
        dsimp only at hda
        cases hda
        cases xs
        refine ⟨markArgPubVal pv a va.val, [], ?_, fun _ => rfl⟩
        rw [hm_pub]; exact hm.markArg e₁
    | none =>
      by_cases hcond : (op.code.isDeterministic && arePublicArgs pubEnv op.args) = true
      · have hc' := hcond
        simp only [Bool.and_eq_true] at hcond
        have hm_pub : stepLetPub pubEnv op = pushRepeatedBool ts true pubEnv := by
          dsimp only [stepLetPub]; rw [hdec, hpre]; simp only [hc', ↓reduceIte]
        refine ⟨pushSomePubVals xs pv, tupToSigmaList xs, hm_pub ▸ hm.pushSome xs, fun rest => ?_⟩
        dsimp only [stepLetRecon]
        rw [hdec, hpre]
        cases hz : op.code.isZeroLeak prof with
        | true =>
          rw [OpCode.leakEvents_eq_nil_of_isZeroLeak hz (vals args')]
          simp only [↓reduceIte, hc', PublicFlow_evalPubArgs_sound hm hcond.2 hda,
            ← hdet_eq hcond.1]
          rfl
        | false =>
          obtain ⟨ev, hev⟩ := OpCode.leakEvents_singleton_of_not_isZeroLeak hz (vals args')
          rw [hev]
          simp only [Bool.false_eq_true, ↓reduceIte, hc',
            PublicFlow_evalPubArgs_sound hm hcond.2 hda, ← hdet_eq hcond.1]
          rfl
      · have hcf : (op.code.isDeterministic && arePublicArgs pubEnv op.args) = false :=
          Bool.eq_false_iff.mpr hcond
        have hm_pub : stepLetPub pubEnv op = pushRepeatedBool ts false pubEnv := by
          dsimp only [stepLetPub]; rw [hdec, hpre]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨pushNonePubVals ts pv, [], hm_pub ▸ hm.pushNone ts xs, fun rest => ?_⟩
        dsimp only [stepLetRecon]
        rw [hdec, hpre]
        cases hz : op.code.isZeroLeak prof with
        | true =>
          rw [OpCode.leakEvents_eq_nil_of_isZeroLeak hz (vals args')]
          simp only [↓reduceIte, hcf, Bool.false_eq_true]
          rfl
        | false =>
          obtain ⟨ev, hev⟩ := OpCode.leakEvents_singleton_of_not_isZeroLeak hz (vals args')
          rw [hev]
          simp only [Bool.false_eq_true, ↓reduceIte, hcf]
          rfl

/-! ## Uniqueness of `TraceRecon` (`TraceRecon.unique`) -/

/-- `TraceRecon` is deterministic (single-valued): for any AST `(tf, plan)`, initial `PubValEnv`
`pv`, enclosing `benv`, and emitted `LeakTrace` `Δ_src`, at most one `ReconOut` can be derived. -/
theorem TraceRecon.unique {prof : DoitProfile} {rs : List Ty}
    {pubEnv : List Bool} {blkPub : List (List Bool)}
    {tf : TFlat rs} {plan : PubPlan} {pv : PubValEnv} {benv : BlockSyntaxEnv rs}
    {Δ_src : LeakTrace} {out₁ out₂ : ReconOut}
    (h₁ : TraceRecon prof pubEnv blkPub tf plan pv benv Δ_src out₁)
    (h₂ : TraceRecon prof pubEnv blkPub tf plan pv benv Δ_src out₂) :
    out₁ = out₂ := by
  induction h₁ generalizing out₂ with
  | let_ hstep₁ _ ih =>
    cases h₂ with
    | let_ hstep₂ hsub₂ =>
      cases hstep₁.symm.trans hstep₂
      cases ih hsub₂
      rfl
  | load _ ih => cases h₂ with | load hsub₂ => exact ih hsub₂
  | store _ ih => cases h₂ with | store hsub₂ => exact ih hsub₂
  | callRet hsp₁ _ ih =>
    cases h₂ with
    | callRet hsp₂ hsub₂ => cases hsp₁.symm.trans hsp₂; exact ih hsub₂
    | callExit hsp₂ => rw [hsp₁] at hsp₂; nomatch hsp₂
  | callExit hsp₁ =>
    cases h₂ with
    | callRet hsp₂ _ => rw [hsp₁] at hsp₂; nomatch hsp₂
    | callExit _ => rfl
  | callTableRet hsp₁ _ ih =>
    cases h₂ with
    | callTableRet hsp₂ hsub₂ => cases hsp₁.symm.trans hsp₂; exact ih hsub₂
    | callTableExit hsp₂ => rw [hsp₁] at hsp₂; nomatch hsp₂
  | callTableExit hsp₁ =>
    cases h₂ with
    | callTableRet hsp₂ _ => rw [hsp₁] at hsp₂; nomatch hsp₂
    | callTableExit _ => rfl
  | stackalloc _ ih => cases h₂ with | stackalloc hsub₂ => exact ih hsub₂
  | jnzTrue _ ih => cases h₂ with | jnzTrue hsub₂ => exact ih hsub₂
  | jnzFalse _ ih => cases h₂ with | jnzFalse hsub₂ => exact ih hsub₂
  | jump hres₁ _ ih =>
    cases h₂ with
    | jump hres₂ hsub₂ => cases hres₁.symm.trans hres₂; cases ih hsub₂; rfl
  | ret => cases h₂ with | ret => rfl
  | exit => cases h₂ with | exit => rfl
  | group _ ih => cases h₂ with | group hsub₂ => exact ih hsub₂

theorem reconstructPublic_spec {prof : DoitProfile} {as rs : List Ty}
    (f : Func as rs) {Δ_src : LeakTrace} {out : ReconOut}
    (hr : TraceRecon prof (initPubEnv as) [] (reifyFunc f)
      (inferPublicPlan as (reifyFunc f)) (initPubValEnv as) .nil Δ_src out) :
    reconstructPublic prof f Δ_src = out := by
  dsimp only [reconstructPublic]
  have hex : ∃ o, TraceRecon prof (initPubEnv as) [] (reifyFunc f)
      (inferPublicPlan as (reifyFunc f)) (initPubValEnv as) .nil Δ_src o := ⟨out, hr⟩
  simp only [hex, ↓reduceDIte]
  exact TraceRecon.unique (Classical.choose_spec hex) hr

/-! ## `.group` / `resolveJumpLabel` Indexing Lemmas -/

theorem tupToListL_length {L : List Ty → Type} :
    {sig : List (List Ty)} → (Js : Tup L sig) → (tupToListL Js).length = sig.length
  | [], () => rfl
  | _ :: _, (_, Js) => congrArg (· + 1) (tupToListL_length Js)

theorem pushTup_eq_reverse_append_L {L : List Ty → Type} :
    {sig : List (List Ty)} → (Js : Tup L sig) → (acc : List ((ts : List Ty) × L ts)) →
    pushTup Js acc = (tupToListL Js).reverse ++ acc
  | [], (), acc => rfl
  | ts :: _, (J, Js), acc => by
    dsimp only [pushTup, tupToListL]
    rw [pushTup_eq_reverse_append_L Js (⟨ts, J⟩ :: acc), List.reverse_cons, List.append_assoc]
    rfl

theorem pushTypes_eq_reverse_append {α : Type} :
    (xs acc : List α) → pushTypes xs acc = xs.reverse ++ acc
  | [], acc => rfl
  | x :: xs, acc => by
    dsimp only [pushTypes]
    rw [pushTypes_eq_reverse_append xs (x :: acc), List.reverse_cons, List.append_assoc]
    rfl

theorem listGet?_eq_getElem? {α : Type} :
    (xs : List α) → (i : Nat) → listGet? xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGet?_eq_getElem? xs i

theorem listGet?_reverse_append_lt {α : Type} (xs acc : List α) {j : Nat} (hj : j < xs.length) :
    listGet? (xs.reverse ++ acc) j = listGet? xs (xs.length - 1 - j) := by
  rw [listGet?_eq_getElem?, listGet?_eq_getElem?,
    List.getElem?_append_left (by rw [List.length_reverse]; exact hj),
    List.getElem?_reverse hj]

theorem listGet?_reverse_append_ge {α : Type} (xs acc : List α) {j : Nat} (hj : ¬ j < xs.length) :
    listGet? (xs.reverse ++ acc) j = listGet? acc (j - xs.length) := by
  have hle : xs.length ≤ j := Nat.le_of_not_lt hj
  rw [listGet?_eq_getElem?, listGet?_eq_getElem?,
    List.getElem?_append_right (by rw [List.length_reverse]; exact hle), List.length_reverse]

theorem unpackGroupPlan_valid {rs : List Ty} {pubEnv : List Bool} {blkPub : List (List Bool)}
    {sig : List (List Ty)} {bodies : TBlocks rs sig} {k : TFlat rs} {plan : PubPlan}
    (hchk : checkPubTFlat pubEnv blkPub (.group bodies k) plan = true) :
    let (masks, bsPlan, kPlan) := unpackGroupPlan sig plan
    masks.length = sig.length ∧
      checkPubTBlocks pubEnv (pushTypes masks blkPub) masks bodies bsPlan = true ∧
      checkPubTFlat pubEnv (pushTypes masks blkPub) k kPlan = true := by
  cases plan with
  | seq _ | branch _ _ => nomatch hchk
  | group masks bsPlan kPlan =>
    dsimp only [checkPubTFlat, unpackGroupPlan] at hchk ⊢
    by_cases hlen : (masks.length == sig.length) = true
    · simp only [hlen, ↓reduceIte, Bool.and_eq_true] at hchk
      exact ⟨eq_of_beq hlen, hchk.1, hchk.2⟩
    · have hlf : (masks.length == sig.length) = false := Bool.eq_false_iff.mpr hlen
      simp only [hlf, Bool.false_eq_true, ↓reduceIte] at hchk
  | leaf =>
    dsimp only [checkPubTFlat, unpackGroupPlan] at hchk ⊢
    simp only [Bool.and_eq_true] at hchk
    exact ⟨List.length_map _, hchk.1, hchk.2⟩

/-! ## Mask Ordering Helpers for `publicReturnMask` -/

private def maskLe : List Bool → List Bool → Prop
  | true :: bs₁, b₂ :: bs₂ => b₂ = true ∧ maskLe bs₁ bs₂
  | false :: bs₁, _ :: bs₂ => maskLe bs₁ bs₂
  | [], _ => True
  | true :: _, [] => False
  | false :: bs₁, [] => maskLe bs₁ []

private theorem maskLe_refl : (m : List Bool) → maskLe m m
  | [] => trivial
  | true :: bs => ⟨rfl, maskLe_refl bs⟩
  | false :: bs => maskLe_refl bs

private theorem maskLe_nil_imp : (m₁ : List Bool) → maskLe m₁ [] → ∀ m₃, maskLe m₁ m₃
  | [], _, _ => trivial
  | true :: _, h, _ => False.elim h
  | false :: bs₁, h, [] => maskLe_nil_imp bs₁ h []
  | false :: bs₁, h, _ :: bs₃ => maskLe_nil_imp bs₁ h bs₃

private theorem maskLe_trans : (m₁ m₂ m₃ : List Bool) → maskLe m₁ m₂ → maskLe m₂ m₃ → maskLe m₁ m₃
  | [], _, _, _, _ => trivial
  | bs₁, [], m₃, h₁, _ => maskLe_nil_imp bs₁ h₁ m₃
  | true :: _, false :: _, _, ⟨hb, _⟩, _ => nomatch hb
  | true :: _, true :: _, [], ⟨_, _⟩, h₂ => False.elim h₂
  | true :: bs₁, true :: bs₂, _ :: bs₃, ⟨_, h₁⟩, ⟨hb₃, h₂⟩ =>
    ⟨hb₃, maskLe_trans bs₁ bs₂ bs₃ h₁ h₂⟩
  | false :: _, true :: _, [], _, h₂ => False.elim h₂
  | false :: bs₁, false :: bs₂, [], h₁, h₂ => maskLe_trans bs₁ bs₂ [] h₁ h₂
  | false :: bs₁, true :: bs₂, _ :: bs₃, h₁, ⟨_, h₂⟩ => maskLe_trans bs₁ bs₂ bs₃ h₁ h₂
  | false :: bs₁, false :: bs₂, _ :: bs₃, h₁, h₂ => maskLe_trans bs₁ bs₂ bs₃ h₁ h₂

private theorem maskLe_meet_left : (m₁ m₂ : List Bool) → maskLe (meetMask m₁ m₂) m₁
  | true :: bs₁, true :: bs₂ => ⟨rfl, maskLe_meet_left bs₁ bs₂⟩
  | true :: bs₁, false :: bs₂ => maskLe_meet_left bs₁ bs₂
  | false :: bs₁, _ :: bs₂ => maskLe_meet_left bs₁ bs₂
  | [], _ | _ :: _, [] => trivial

private theorem maskLe_meet_right : (m₁ m₂ : List Bool) → maskLe (meetMask m₁ m₂) m₂
  | true :: bs₁, true :: bs₂ => ⟨rfl, maskLe_meet_right bs₁ bs₂⟩
  | true :: bs₁, false :: bs₂ => maskLe_meet_right bs₁ bs₂
  | false :: bs₁, _ :: bs₂ => maskLe_meet_right bs₁ bs₂
  | [], _ | _ :: _, [] => trivial

private theorem projectRetList_maskRuntimeRets :
    {m : List Bool} → {pubEnv : List Bool} → {rs : List Ty} →
    (vsRet : Tup (Arg K) rs) → (r : Tup Val rs) →
    maskLe m (argsPubList pubEnv vsRet) →
    projectRetList m (maskRuntimeRets pubEnv vsRet r) = maskReturnTuple m r
  | b :: bs, pubEnv, _ :: _, (a, as), (v, vs), hle => by
    cases b with
    | false =>
      dsimp only [projectRetList, maskRuntimeRets, maskReturnTuple]
      exact congrArg (none :: ·) (projectRetList_maskRuntimeRets as vs hle)
    | true =>
      rcases hle with ⟨ha, hle'⟩
      dsimp only [projectRetList, maskRuntimeRets, maskReturnTuple]
      simp only [ha, ↓reduceIte]
      exact congrArg (some _ :: ·) (projectRetList_maskRuntimeRets as vs hle')
  | [], _, _ :: _, (_, as), (_, vs), _ => by
    dsimp only [projectRetList, maskRuntimeRets, maskReturnTuple]
    exact congrArg (none :: ·) (projectRetList_maskRuntimeRets as vs trivial)
  | m, _, [], (), (), _ => by cases m <;> rfl

private def optMaskLe (retMask : List Bool) : Option (List Bool) → Prop
  | some m => maskLe retMask m
  | none => True

private theorem optMaskLe_merge {retMask : List Bool} {o₁ o₂ : Option (List Bool)}
    (h : optMaskLe retMask
      (match o₁, o₂ with
       | some m₁, some m₂ => some (meetMask m₁ m₂)
       | some m₁, none => some m₁
       | none, some m₂ => some m₂
       | none, none => none)) :
    optMaskLe retMask o₁ ∧ optMaskLe retMask o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact ⟨trivial, trivial⟩
    | some m₂ => exact ⟨trivial, h⟩
  | some m₁ =>
    cases o₂ with
    | none => exact ⟨h, trivial⟩
    | some m₂ =>
      exact ⟨maskLe_trans _ _ _ h (maskLe_meet_left m₁ m₂),
             maskLe_trans _ _ _ h (maskLe_meet_right m₁ m₂)⟩

/-! ## Main Theorem: `PublicFlow.sound` (`wpCt` Prefix/Trace Reconstruction Soundness) -/

theorem tupToListL_same_sig {L₁ L₂ : List Ty → Type} :
    {sig : List (List Ty)} → (Js₁ : Tup L₁ sig) → (Js₂ : Tup L₂ sig) →
    (pos : Nat) → {ts : List Ty} → {J₁ : L₁ ts} →
    lookupTupListL Js₁ pos ts = some J₁ →
    ∃ J₂ : L₂ ts, lookupTupListL Js₂ pos ts = some J₂
  | [], (), (), _, _, _, h => nomatch h
  | ts₀ :: _, (_, _), (J₂₀, _), 0, ts, _, h => by
    dsimp only [lookupTupListL, tupToListL, listGet?, castListTy] at h ⊢
    cases hdec : listTyDecEq ts₀ ts <;> rw [hdec] at h
    · nomatch h
    · rename_i heq; subst heq; exact ⟨J₂₀, rfl⟩
  | _ :: _, (_, Js₁), (_, Js₂), pos + 1, _, _, h =>
    tupToListL_same_sig Js₁ Js₂ pos h

theorem getBlockAtPos?_some_of_lookupL {rs : List Ty} {L : List Ty → Type}
    {pubAmb : List Bool} {blkPubGrp : List (List Bool)} :
    {sig : List (List Ty)} → (pos : Nat) → (Js : Tup L sig) →
    (bodies : TBlocks rs sig) → (bsPlan : PubPlanB) → (masks : List (List Bool)) →
    masks.length = sig.length →
    checkPubTBlocks pubAmb blkPubGrp masks bodies bsPlan = true →
    ∀ {ts : List Ty} {J : L ts},
      lookupTupListL Js pos ts = some J →
      ∃ (body : TFlat rs) (bPlan : PubPlan) (bMask : List Bool),
        getBlockAtPos? ts pos bodies bsPlan masks = some (body, bPlan, bMask) ∧
        bMask = (listGet? masks pos).getD []
  | [], _, (), .nil, _, _, _, _, _, _, hl => nomatch hl
  | ts₀ :: _, 0, (_, _), .cons b _, bp, ms, hlen, hchkB, ts, _, hl => by
    cases ms with
    | nil => cases hlen
    | cons m₀ _ =>
      cases bp with
      | nil => nomatch hchkB
      | cons bp₀ _ =>
        dsimp only [lookupTupListL, tupToListL, listGet?, castListTy] at hl
        cases hdec : listTyDecEq ts₀ ts <;> rw [hdec] at hl
        · nomatch hl
        · rename_i heq; subst heq
          refine ⟨b, bp₀, m₀, ?_, rfl⟩
          unfold getBlockAtPos?
          cases hself : listTyDecEq ts₀ ts₀ with
          | isFalse hne => exact absurd rfl hne
          | isTrue _ => rfl
  | _ :: _, pos + 1, (_, Js), .cons _ bs, bp, ms, hlen, hchkB, _, _, hl => by
    cases ms with
    | nil => cases hlen
    | cons _ msTail =>
      cases bp with
      | nil => nomatch hchkB
      | cons _ bpTail =>
        unfold checkPubTBlocks at hchkB
        simp only [Bool.and_eq_true] at hchkB
        exact getBlockAtPos?_some_of_lookupL pos Js bs bpTail msTail
          (Nat.succ.inj hlen) hchkB.2 hl

theorem GroupLabelInv.resolve {rs : List Ty}
    {BlockOblig : List Bool → List (List Bool) → TFlat rs → PubPlan → PubValEnv →
      BlockSyntaxEnv rs → LeakTrace → (LeakTrace → Prop) → Prop}
    {benv : BlockSyntaxEnv rs} {blkPub : List (List Bool)}
    {ls₁ ls₂ : List ((ts : List Ty) × ContG LeakTrace ts)}
    (hinv : GroupLabelInv BlockOblig benv blkPub ls₁ ls₂) :
    ∀ (j : Nat) {ts : List Ty} {J₁ : ContG LeakTrace ts},
      lookupL ls₁ ts j = some J₁ →
      ∃ (J₂ : ContG LeakTrace ts) (body : TFlat rs) (bPlan : PubPlan)
        (bMask pubAmb : List Bool) (blkPubGrp : List (List Bool))
        (pvAmb : PubValEnv) (vsAmb : List ((t : Ty) × Val t))
        (benvGrp : BlockSyntaxEnv rs),
        lookupL ls₂ ts j = some J₂ ∧
        resolveJumpLabel ts benv j =
          some (body, bPlan, bMask, pubAmb, blkPubGrp, pvAmb, benvGrp) ∧
        bMask = (listGet? blkPub j).getD [] ∧
        EnvMatchesPub pubAmb pvAmb vsAmb ∧
        (∀ (xs : Tup Val ts) (m' : Mem 64) (tr_src : LeakTrace),
          J₁ xs m' tr_src →
          ∀ (pvIn : PubValEnv),
            EnvMatchesPub (pushMask ts bMask pubAmb) pvIn (pushTup xs vsAmb) →
            BlockOblig (pushMask ts bMask pubAmb) blkPubGrp body bPlan pvIn benvGrp tr_src
              (J₂ xs m')) := by
  induction hinv with
  | nil => intro _ _ _ h; nomatch h
  | @layer sig bodies bsPlan masks pubAmb blkPubAmb pvAmb vsAmb benvRest ls₁Rest ls₂Rest Js₁ Js₂
      hlen hchkB hmAmb hJ _ ih =>
    intro j ts J₁ hl₁
    by_cases hj : j < sig.length
    · have hl₁' : lookupTupListL Js₁ (sig.length - 1 - j) ts = some J₁ := by
        dsimp only [lookupL, lookupTupListL] at hl₁ ⊢
        rw [pushTup_eq_reverse_append_L,
          listGet?_reverse_append_lt _ _ (by rw [tupToListL_length]; exact hj),
          tupToListL_length] at hl₁
        exact hl₁
      obtain ⟨J₂, hl₂'⟩ := tupToListL_same_sig Js₁ Js₂ (sig.length - 1 - j) hl₁'
      obtain ⟨body, bPlan, bMask, hget, hmask⟩ :=
        getBlockAtPos?_some_of_lookupL (sig.length - 1 - j) Js₁ bodies bsPlan masks hlen hchkB hl₁'
      have hl₂ : lookupL (pushTup Js₂ ls₂Rest) ts j = some J₂ := by
        dsimp only [lookupL]
        rw [pushTup_eq_reverse_append_L,
          listGet?_reverse_append_lt _ _ (by rw [tupToListL_length]; exact hj),
          tupToListL_length]
        exact hl₂'
      have hblk_j :
          listGet? (pushTypes masks blkPubAmb) j = listGet? masks (sig.length - 1 - j) := by
        rw [pushTypes_eq_reverse_append,
          listGet?_reverse_append_lt _ _ (by rw [hlen]; exact hj), hlen]
      have hres : resolveJumpLabel ts
          (.cons ⟨sig, bodies, bsPlan, masks, pubAmb, blkPubAmb, pvAmb⟩ benvRest) j =
          some (body, bPlan, bMask, pubAmb, pushTypes masks blkPubAmb, pvAmb,
            .cons ⟨sig, bodies, bsPlan, masks, pubAmb, blkPubAmb, pvAmb⟩ benvRest) := by
        dsimp only [resolveJumpLabel]; simp only [hj, ↓reduceIte]; rw [hget]
      exact ⟨J₂, body, bPlan, bMask, pubAmb, pushTypes masks blkPubAmb, pvAmb, vsAmb, _,
        hl₂, hres, hmask.trans (congrArg (Option.getD · []) hblk_j.symm), hmAmb,
        hJ (sig.length - 1 - j) hl₁' hl₂' hget⟩
    · have hl₁' : lookupL ls₁Rest ts (j - sig.length) = some J₁ := by
        dsimp only [lookupL] at hl₁ ⊢
        rw [pushTup_eq_reverse_append_L,
          listGet?_reverse_append_ge _ _ (by rw [tupToListL_length]; exact hj),
          tupToListL_length] at hl₁
        exact hl₁
      obtain ⟨J₂, body, bPlan, bMask, pAmb, bpGrp, pvA, vsA, benvG,
          hl₂', hres', hmask', hmA, hstep⟩ := ih (j - sig.length) hl₁'
      have hl₂ : lookupL (pushTup Js₂ ls₂Rest) ts j = some J₂ := by
        dsimp only [lookupL] at hl₂' ⊢
        rw [pushTup_eq_reverse_append_L,
          listGet?_reverse_append_ge _ _ (by rw [tupToListL_length]; exact hj),
          tupToListL_length]
        exact hl₂'
      have hblk_j :
          listGet? (pushTypes masks blkPubAmb) j = listGet? blkPubAmb (j - sig.length) := by
        rw [pushTypes_eq_reverse_append,
          listGet?_reverse_append_ge _ _ (by rw [hlen]; exact hj), hlen]
      have hres : resolveJumpLabel ts
          (.cons ⟨sig, bodies, bsPlan, masks, pubAmb, blkPubAmb, pvAmb⟩ benvRest) j =
          some (body, bPlan, bMask, pAmb, bpGrp, pvA, benvG) := by
        dsimp only [resolveJumpLabel]; simp only [hj, ↓reduceIte]; exact hres'
      exact ⟨J₂, body, bPlan, bMask, pAmb, bpGrp, pvA, vsA, benvG,
        hl₂, hres, hmask'.trans (congrArg (Option.getD · []) hblk_j.symm), hmA, hstep⟩
  | @done ts₀ k kPlan pubAmb blkPubAmb pvAmb vsAmb benvAmb done₁ done₂ hmAmb hdone =>
    intro j ts J₁ hl₁
    cases j with
    | succ _ => dsimp only [lookupL, listGet?] at hl₁; nomatch hl₁
    | zero =>
      dsimp only [lookupL, listGet?, castListTy] at hl₁
      cases hdec : listTyDecEq ts₀ ts with
      | isFalse _ => rw [hdec] at hl₁; nomatch hl₁
      | isTrue heq =>
        subst heq; rw [hdec] at hl₁; cases hl₁
        refine ⟨done₂, k, kPlan, [], pubAmb, blkPubAmb, pvAmb, vsAmb, benvAmb,
          ?_, ?_, rfl, hmAmb, hdone⟩
        · dsimp only [lookupL, listGet?, castListTy]; rw [hdec]
        · dsimp only [resolveJumpLabel]; rw [hdec]
theorem buildGroupJs₁_lookup {rs : List Ty}
    (BlockOblig : List Bool → List (List Bool) → TFlat rs → PubPlan → PubValEnv →
      BlockSyntaxEnv rs → LeakTrace → (LeakTrace → Prop) → Prop)
    (pubAmb : List Bool) (blkPubGrp : List (List Bool))
    (vsAmb : List ((t : Ty) × Val t)) (benvGrp : BlockSyntaxEnv rs) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (bp : PubPlanB) →
    (ms : List (List Bool)) → (Js₂ : Tup (ContG LeakTrace) sig) →
    (pos : Nat) → {ts : List Ty} → {J₁ J₂ : ContG LeakTrace ts} →
    {body : TFlat rs} → {bPlan : PubPlan} → {bMask : List Bool} →
    lookupTupListL (buildGroupJs₁ BlockOblig pubAmb blkPubGrp vsAmb benvGrp bodies bp ms Js₂)
      pos ts = some J₁ →
    lookupTupListL Js₂ pos ts = some J₂ →
    getBlockAtPos? ts pos bodies bp ms = some (body, bPlan, bMask) →
    ∀ (xs : Tup Val ts) (m' : Mem 64) (tr_src : LeakTrace),
      J₁ xs m' tr_src →
      ∀ (pvIn : PubValEnv),
        EnvMatchesPub (pushMask ts bMask pubAmb) pvIn (pushTup xs vsAmb) →
        BlockOblig (pushMask ts bMask pubAmb) blkPubGrp body bPlan pvIn benvGrp tr_src
          (J₂ xs m')
  | _, .nil, _, _, () => fun _ _ _ _ _ _ _ _ _ hg => by
    unfold getBlockAtPos? at hg; nomatch hg
  | _, .cons (ts := ts₀) _ bs, bp, ms, (_, Js₂) => by
    intro pos ts J₁ J₂ body bPlan bMask h₁ h₂ hg
    cases pos with
    | zero =>
      dsimp only [lookupTupListL, buildGroupJs₁, tupToListL, listGet?, castListTy,
        getBlockAtPos?] at h₁ h₂ hg
      cases hdec : listTyDecEq ts₀ ts with
      | isFalse _ => rw [hdec] at hg; nomatch hg
      | isTrue heq =>
        subst heq; rw [hdec] at h₁ h₂ hg
        cases h₁; cases h₂; cases hg
        intro xs m' tr_src hj; exact hj
    | succ pos =>
      dsimp only [lookupTupListL, buildGroupJs₁, tupToListL, listGet?, getBlockAtPos?] at h₁ h₂ hg
      exact buildGroupJs₁_lookup BlockOblig pubAmb blkPubGrp vsAmb benvGrp
        bs _ ms.tail Js₂ pos h₁ h₂ hg

private abbrev ReconOblig (prof : DoitProfile) {rs : List Ty} (retMask : List Bool)
    (P_ret : Tup Val rs → LeakTrace → Prop)
    (P_exit : Sym → (cs : List Ty) → Tup Val cs → LeakTrace → Prop)
    (pubIn : List Bool) (blkPubGrp : List (List Bool)) (body : TFlat rs) (bPlan : PubPlan)
    (pvIn : PubValEnv) (benvGrp : BlockSyntaxEnv rs) (tr_src : LeakTrace)
    (kJ₂ : LeakTrace → Prop) : Prop :=
  (∀ r Δ_rem out,
    TraceRecon prof pubIn blkPubGrp body bPlan pvIn benvGrp Δ_rem out →
    projectRetList retMask out.retVals = maskReturnTuple retMask r →
    P_ret r (tr_src ++ Δ_rem)) →
  (∀ g cs ys Δ_rem out,
    TraceRecon prof pubIn blkPubGrp body bPlan pvIn benvGrp Δ_rem out →
    P_exit g cs ys (tr_src ++ Δ_rem)) →
  kJ₂ tr_src

private abbrev ReconLabelInv (prof : DoitProfile) {rs : List Ty} (retMask : List Bool)
    (P_ret : Tup Val rs → LeakTrace → Prop)
    (P_exit : Sym → (cs : List Ty) → Tup Val cs → LeakTrace → Prop) :=
  GroupLabelInv (ReconOblig prof retMask P_ret P_exit)

private theorem ctWf_call_balanced_post {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    (f : Sym) {as_cal bs : List Ty} (vargs : Tup Val as_cal) (m : Mem 64) (tr_src : LeakTrace)
    {P : PostG LeakTrace bs} {E : XPostG LeakTrace}
    (hsp : Γ.call f as_cal bs vargs m (tr_src ++ [.call f]) P E) :
    ∃ (P' : PostG LeakTrace bs) (E' : XPostG LeakTrace),
      Γ.call f as_cal bs vargs m (tr_src ++ [.call f]) P' E' ∧
      (∀ r m' w, P' r m' w → ∃ Δ, w = (tr_src ++ [.call f]) ++ Δ ∧ IsRetTrace Δ ∧ P r m' w) ∧
      (∀ g cs ys m' w, E' g cs ys m' w →
        ∃ Δ, w = (tr_src ++ [.call f]) ++ Δ ∧ IsExitTrace Δ ∧ E g cs ys m' w) := by
  let tr_c := tr_src ++ [.call f]
  have hspB := hΓ.balanced f as_cal bs vargs m _ _
    ((hΓ.shiftInv f as_cal bs vargs m tr_c [] P E).mp (by simpa [tr_c] using hsp))
  let P' : PostG LeakTrace bs := fun r m' w => ∃ Δ, w = tr_c ++ Δ ∧ IsRetTrace Δ ∧ P r m' w
  let E' : XPostG LeakTrace :=
    fun g cs ys m' w => ∃ Δ, w = tr_c ++ Δ ∧ IsExitTrace Δ ∧ E g cs ys m' w
  have hP : (fun r m' Δ => P' r m' (tr_c ++ Δ)) =
      fun r m' Δ => IsRetTrace Δ ∧ P r m' (tr_c ++ Δ) :=
    funext fun _ => funext fun _ => funext fun Δ => propext
      ⟨fun ⟨_, heq, hr, hp⟩ => ⟨List.append_cancel_left heq ▸ hr, hp⟩,
       fun ⟨hr, hp⟩ => ⟨Δ, rfl, hr, hp⟩⟩
  have hE : (fun g cs ys m' Δ => E' g cs ys m' (tr_c ++ Δ)) =
      fun g cs ys m' Δ => IsExitTrace Δ ∧ E g cs ys m' (tr_c ++ Δ) :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun Δ => propext
      ⟨fun ⟨_, heq, hr, he⟩ => ⟨List.append_cancel_left heq ▸ hr, he⟩,
       fun ⟨hr, he⟩ => ⟨Δ, rfl, hr, he⟩⟩
  exact ⟨P', E', by simpa [tr_c] using
    (hΓ.shiftInv f as_cal bs vargs m tr_c [] P' E').mpr (by rwa [hP, hE]),
    fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩
mutual
private theorem wpCt_traceRecon_of_denote (prof : DoitProfile)
    {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf) {rs : List Ty}
    (retMask : List Bool)
    (P_ret : Tup Val rs → LeakTrace → Prop)
    (P_exit : Sym → (cs : List Ty) → Tup Val cs → LeakTrace → Prop) :
    (tf : TFlat rs) → (plan : PubPlan) →
    (pubEnv : List Bool) → (blkPub : List (List Bool)) →
    checkPubTFlat pubEnv blkPub tf plan = true →
    optMaskLe retMask (publicReturnMaskAux pubEnv blkPub tf plan) →
    (vs : List ((t : Ty) × Val t)) → (pv : PubValEnv) →
    EnvMatchesPub pubEnv pv vs →
    (benv : BlockSyntaxEnv rs) →
    (ls₁ ls₂ : List ((ts : List Ty) × ContG LeakTrace ts)) →
    ReconLabelInv prof retMask P_ret P_exit benv blkPub ls₁ ls₂ →
    ∀ (Q₀ : PostG LeakTrace rs) (X₀ : XPostG LeakTrace) (m : Mem 64) (tr_src : LeakTrace),
      (∀ r Δ_rem out,
        TraceRecon prof pubEnv blkPub tf plan pv benv Δ_rem out →
        projectRetList retMask out.retVals = maskReturnTuple retMask r →
        P_ret r (tr_src ++ Δ_rem)) →
      (∀ g cs ys Δ_rem out,
        TraceRecon prof pubEnv blkPub tf plan pv benv Δ_rem out →
        P_exit g cs ys (tr_src ++ Δ_rem)) →
      wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
        (denote Val (ContG LeakTrace) tf vs ls₁) m tr_src →
      wpGen (ObsSem.ctDefault prof) Γ
        (fun r m' w => P_ret r w ∧ Q₀ r m' w)
        (fun g cs ys m' w => P_exit g cs ys w ∧ X₀ g cs ys m' w)
        (denote Val (ContG LeakTrace) tf vs ls₂) m tr_src
  | .let_ op k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv, ls₁, ls₂, hls,
      Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at hw; exact False.elim hw
    | some args' =>
      rw [hda] at hw
      dsimp only [wpGen, Op.wp, ObsSem.ctDefault] at hw ⊢
      by_cases hdet : op.code.isDeterministic = true
      · refine OpCode.wp_mono op.code _ (fun xs ⟨heq, hrest⟩ => ?_)
          (OpCode.wp_evalDet_of_isDeterministic op.code hdet (vals args') hw)
        obtain ⟨pv', bound, hm', hstep⟩ := stepLetRecon_sound prof hm op hda xs (fun _ => heq)
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.seqK (stepLetPub pubEnv op) blkPub hchk hopt (pushTup xs vs) pv' hm' benv
          ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ op.code.leakEvents prof (vals args')) ?_ ?_ hrest
        · intro r Δ_rem out htr hret
          rw [List.append_assoc]
          exact hQ r _ ⟨bound ++ out.ssaLog, out.retVals⟩ (.let_ (hstep Δ_rem) htr) hret
        · intro g cs ys Δ_rem out htr
          rw [List.append_assoc]
          exact hX g cs ys _ ⟨bound ++ out.ssaLog, out.retVals⟩ (.let_ (hstep Δ_rem) htr)
      · refine OpCode.wp_mono op.code _ (fun xs hrest => ?_) hw
        obtain ⟨pv', bound, hm', hstep⟩ :=
          stepLetRecon_sound prof hm op hda xs (fun hd => absurd hd hdet)
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.seqK (stepLetPub pubEnv op) blkPub hchk hopt (pushTup xs vs) pv' hm' benv
          ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ op.code.leakEvents prof (vals args')) ?_ ?_ hrest
        · intro r Δ_rem out htr hret
          rw [List.append_assoc]
          exact hQ r _ ⟨bound ++ out.ssaLog, out.retVals⟩ (.let_ (hstep Δ_rem) htr) hret
        · intro g cs ys Δ_rem out htr
          rw [List.append_assoc]
          exact hX g cs ys _ ⟨bound ++ out.ssaLog, out.retVals⟩ (.let_ (hstep Δ_rem) htr)
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw => hw
  | .callInd fn _ args _, _, _, _, _, _, vs, _, _, _, _, _, _, _, _, _, _, _, _, hw => by
    dsimp only [denote] at hw
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at hw <;> exact False.elim hw
  | .load t a k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv, ls₁, ls₂, hls,
      Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at hw; exact False.elim hw
    | some a' =>
      rw [hda] at hw; rcases hw with ⟨v, hv, hk⟩; refine ⟨v, hv, ?_⟩
      change wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀ _ m (tr_src ++ [.load t a'.val]) at hk
      change wpGen (ObsSem.ctDefault prof) Γ _ _ _ m (tr_src ++ [.load t a'.val])
      refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
        k plan.seqK (false :: markArgPublic pubEnv a) blkPub hchk hopt
        (⟨t, v⟩ :: vs) (none :: markArgPubVal pv a a'.val) (.consFalse (hm.markArg hda))
        benv ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ [.load t a'.val]) ?_ ?_ hk
      · intro r Δ_rem out htr hret
        rw [List.append_assoc, List.singleton_append]; exact hQ r _ out (.load htr) hret
      · intro g cs ys Δ_rem out htr
        rw [List.append_assoc, List.singleton_append]; exact hX g cs ys _ out (.load htr)
  | .store v a k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv, ls₁, ls₂, hls,
      Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at hw; exact False.elim hw
    | some v' =>
      rw [hdv] at hw
      cases hda : denoteArg vs a with
      | none => rw [hda] at hw; exact False.elim hw
      | some a' =>
        rw [hda] at hw; rcases hw with ⟨hok, hk⟩; refine ⟨hok, ?_⟩
        change wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀ _ _ (tr_src ++ [.store _ a'.val]) at hk
        change wpGen (ObsSem.ctDefault prof) Γ _ _ _ _ (tr_src ++ [.store _ a'.val])
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.seqK (markArgPublic pubEnv a) blkPub hchk hopt
          vs (markArgPubVal pv a a'.val) (hm.markArg hda)
          benv ls₁ ls₂ hls Q₀ X₀ _ (tr_src ++ [.store _ a'.val]) ?_ ?_ hk
        · intro r Δ_rem out htr hret
          rw [List.append_assoc, List.singleton_append]; exact hQ r _ out (.store htr) hret
        · intro g cs ys Δ_rem out htr
          rw [List.append_assoc, List.singleton_append]; exact hX g cs ys _ out (.store htr)
  | .call f (as := as_cal) bs args k _, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv,
      ls₁, ls₂, hls, Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at hw; exact False.elim hw
    | some args' =>
      rw [hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
      rcases hw with ⟨P, E, hsp, hk, hex⟩
      obtain ⟨P', E', hsp', hP', hE'⟩ := ctWf_call_balanced_post hΓ f (vals args') m tr_src hsp
      refine ⟨P', E', hsp', fun r_cal m₁ w hp' => ?_, fun g cs ys m₁ w he' => ?_⟩
      · obtain ⟨Δ_cal, rfl, hretCal, hp⟩ := hP' r_cal m₁ w hp'
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.seqK (pushRepeatedBool bs false pubEnv) blkPub hchk hopt
          (pushTup r_cal vs) (pushNonePubVals bs pv) (hm.pushNone bs r_cal)
          benv ls₁ ls₂ hls Q₀ X₀ m₁ ((tr_src ++ [.call f]) ++ Δ_cal) ?_ ?_ (hk r_cal m₁ _ hp)
        · intro r Δ_rem out htr hret
          simp only [List.append_assoc, List.singleton_append]
          exact hQ r _ out (.callRet (splitAtMatchingRet_retTrace hretCal Δ_rem) htr) hret
        · intro g cs ys Δ_rem out htr
          simp only [List.append_assoc, List.singleton_append]
          exact hX g cs ys _ out (.callRet (splitAtMatchingRet_retTrace hretCal Δ_rem) htr)
      · obtain ⟨Δ_cal, rfl, hexCal, he⟩ := hE' g cs ys m₁ w he'
        refine ⟨?_, hex g cs ys m₁ _ he⟩
        simp only [List.append_assoc, List.singleton_append]
        exact hX g cs ys _ ⟨[], []⟩ (.callExit (splitAtMatchingRet_exitTrace hexCal))
  | .callTable tbl (as := as_cal) bs idx args k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm,
      benv, ls₁, ls₂, hls, Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    rcases hdi : denoteArg vs idx with _ | idx'
    · rw [hdi] at hw; exact False.elim hw
    · rcases hda : denoteArgs vs args with _ | args'
      · rw [hdi, hda] at hw; exact False.elim hw
      · rw [hdi, hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
        rcases hw with ⟨f, hf, P, E, hsp, hk, hex⟩
        let tr_p := tr_src ++ [.callTable tbl.name idx'.val]
        obtain ⟨P', E', hsp', hP', hE'⟩ := ctWf_call_balanced_post hΓ f (vals args') m tr_p
          (by simpa [tr_p, List.append_assoc] using hsp)
        refine ⟨f, hf, P', E', by simpa [tr_p, List.append_assoc] using hsp',
          fun r_cal m₁ w hp' => ?_, fun g cs ys m₁ w he' => ?_⟩
        · obtain ⟨Δ_cal, rfl, hretCal, hp⟩ := hP' r_cal m₁ w hp'
          refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit k plan.seqK
            (pushRepeatedBool bs false pubEnv) blkPub hchk hopt (pushTup r_cal vs)
            (pushNonePubVals bs pv) (hm.pushNone bs r_cal) benv ls₁ ls₂ hls Q₀ X₀ m₁
            ((tr_p ++ [.call f]) ++ Δ_cal) ?_ ?_ (hk r_cal m₁ _ hp)
          · intro r Δ_rem out htr hret
            simp only [tr_p, List.append_assoc, List.cons_append, List.nil_append]
            exact hQ r _ out (.callTableRet (splitAtMatchingRet_retTrace hretCal Δ_rem) htr) hret
          · intro g cs ys Δ_rem out htr
            simp only [tr_p, List.append_assoc, List.cons_append, List.nil_append]
            exact hX g cs ys _ out (.callTableRet (splitAtMatchingRet_retTrace hretCal Δ_rem) htr)
        · obtain ⟨Δ_cal, rfl, hexCal, he⟩ := hE' g cs ys m₁ w he'
          refine ⟨?_, hex g cs ys m₁ _ he⟩
          simp only [tr_p, List.append_assoc, List.cons_append, List.nil_append]
          exact hX g cs ys _ ⟨[], []⟩ (.callTableExit (splitAtMatchingRet_exitTrace hexCal))
  | .stackalloc size align ts body k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv,
      ls₁, ls₂, hls, Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote, wpGen, ObsSem.ctDefault] at hw ⊢
    dsimp only [checkPubTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
    dsimp only [publicReturnMaskAux] at hopt
    obtain ⟨hoptB, hoptK⟩ := optMaskLe_merge hopt
    refine ⟨hw.1, fun p bs hal hlen m_all hm_all done₂ hdone₂ => ?_⟩
    let benvB : BlockSyntaxEnv rs := .done ts k plan.branchE pubEnv blkPub pv benv
    let done₁ : ContG LeakTrace ts := fun res m_out tr_b =>
      ∀ (pvIn : PubValEnv),
        EnvMatchesPub (pushMask ts [] pubEnv) pvIn (pushTup res vs) →
        ReconOblig prof retMask P_ret P_exit (pushMask ts [] pubEnv) blkPub k plan.branchE
          pvIn benv tr_b (done₂ res m_out)
    have hlsB : ReconLabelInv prof retMask P_ret P_exit benvB [[]] [⟨ts, done₁⟩] [⟨ts, done₂⟩] :=
      .done hm fun _ _ _ hd pvIn hmIn => hd pvIn hmIn
    have hdone₁ : ∀ res m_out tr_b,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
            (denote Val (ContG LeakTrace) k (pushTup res vs) ls₁) m' tr_b) →
        done₁ res m_out tr_b := by
      intro res m_out tr_b ⟨m', hm', hwk⟩ pvIn hmIn hQk hXk
      rw [pushMask_nil] at hQk hXk hmIn
      exact hdone₂ res m_out tr_b ⟨m', hm',
        wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.branchE (pushRepeatedBool ts false pubEnv) blkPub hchk.2 hoptK
          (pushTup res vs) pvIn hmIn benv ls₁ ls₂ hls Q₀ X₀ m' tr_b hQk hXk hwk⟩
    have hb := wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
      body plan.branchT (false :: pubEnv) [[]] hchk.1 hoptB
      (⟨i64, p⟩ :: vs) (none :: pv) (.consFalse hm) benvB [⟨ts, done₁⟩] [⟨ts, done₂⟩] hlsB
      (fun r m_out w => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q₀ r m' w)
      (fun g cs ys m_out w =>
        (Std.ExtHashMap.sep (fun m' => X₀ g cs ys m' w) (region p size)) m_out)
      m_all tr_src
      (fun r Δ_rem out htr hret => hQ r Δ_rem out (.stackalloc htr) hret)
      (fun g cs ys Δ_rem out htr => hX g cs ys Δ_rem out (.stackalloc htr))
      (hw.2 p bs hal hlen m_all hm_all done₁ hdone₁)
    exact wpGen_mono (ObsSem.ctDefault_mono prof) Γ
      (fun _ _ _ ⟨hp, m', hm', hq⟩ => ⟨m', hm', hp, hq⟩)
      (fun _ _ _ _ _ ⟨hp, hsep⟩ =>
        Std.ExtHashMap.sep_mono (fun _ hx => ⟨hp, hx⟩) (fun _ hr => hr) hsep)
      _ m_all tr_src hb
  | .jnz c t e, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv, ls₁, ls₂, hls,
      Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at hw; exact False.elim hw
    | some c' =>
      rw [hdc] at hw; dsimp only [checkPubTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
      dsimp only [publicReturnMaskAux] at hopt
      obtain ⟨hoptT, hoptE⟩ := optMaskLe_merge hopt
      refine ⟨fun hc1 => ?_, fun hc0 => ?_⟩
      · have hmc : EnvMatchesPub (markArgPublic pubEnv c) (markArgPubVal pv c true) vs := by
          simpa [hc1] using hm.markArg hdc
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          t plan.branchT (markArgPublic pubEnv c) blkPub hchk.1 hoptT vs _ hmc
          benv ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ [.branch c'.val]) ?_ ?_ (hw.1 hc1)
        · intro r Δ_rem out htr hret
          rw [hc1, List.append_assoc, List.singleton_append]; exact hQ r _ out (.jnzTrue htr) hret
        · intro g cs ys Δ_rem out htr
          rw [hc1, List.append_assoc, List.singleton_append]; exact hX g cs ys _ out (.jnzTrue htr)
      · have hmc : EnvMatchesPub (markArgPublic pubEnv c) (markArgPubVal pv c false) vs := by
          simpa [hc0] using hm.markArg hdc
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          e plan.branchE (markArgPublic pubEnv c) blkPub hchk.2 hoptE vs _ hmc
          benv ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ [.branch c'.val]) ?_ ?_ (hw.2 hc0)
        · intro r Δ_rem out htr hret
          rw [hc0, List.append_assoc, List.singleton_append]; exact hQ r _ out (.jnzFalse htr) hret
        · intro g cs ys Δ_rem out htr
          rw [hc0, List.append_assoc, List.singleton_append]; exact hX g cs ys _ out (.jnzFalse htr)
  | .jump (ts := ts) j args, _, pubEnv, blkPub, hchk, _, vs, pv, hm, benv, ls₁, ls₂, hls,
      _, _, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hl₁ : lookupL ls₁ ts j with
    | none => rw [hl₁] at hw; exact False.elim hw
    | some J₁ =>
      rw [hl₁] at hw
      cases hda : denoteArgs vs args with
      | none => rw [hda] at hw; exact False.elim hw
      | some args' =>
        rw [hda] at hw
        obtain ⟨J₂, body, bPlan, bMask, pAmb, bpGrp, pvA, vsA, benvG,
            hl₂, hres, hmask, hmA, hstep⟩ := hls.resolve j hl₁
        rw [hl₂]; dsimp only [checkPubTFlat] at hchk; rw [← hmask] at hchk
        dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
        refine hstep (vals args') m tr_src hw (pushJumpPubVals pv args bMask pvA)
          (hm.pushJump bMask hmA hchk hda) ?_ ?_
        · intro r Δ_rem out htr hret
          exact hQ r Δ_rem ⟨collectMaskedJumpVals pv args bMask ++ out.ssaLog, out.retVals⟩
            (.jump hres htr) hret
        · intro g cs ys Δ_rem out htr
          exact hX g cs ys Δ_rem ⟨collectMaskedJumpVals pv args bMask ++ out.ssaLog, out.retVals⟩
            (.jump hres htr)
  | .ret vsRet, _, pubEnv, _, _, hopt, vs, pv, hm, benv, _, _, _,
      _, _, m, tr_src, hQ, _, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArgs vs vsRet with
    | none => rw [hda] at hw; exact False.elim hw
    | some vsRet' =>
      rw [hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
      dsimp only [publicReturnMaskAux, optMaskLe] at hopt
      have hproj : projectRetList retMask (evalPublicRetArgs pubEnv pv vsRet) =
            maskReturnTuple retMask (vals vsRet') := by
        rw [evalPublicRetArgs_eq_maskRuntimeRets hm hda]
        exact projectRetList_maskRuntimeRets vsRet (vals vsRet') hopt
      exact ⟨hQ (vals vsRet') [.retFn] ⟨[], evalPublicRetArgs pubEnv pv vsRet⟩ .ret hproj, hw⟩
  | .exit f args, _, _, _, _, _, vs, _, _, _, _, _, _,
      _, _, m, tr_src, _, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at hw; exact False.elim hw
    | some args' =>
      rw [hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
      exact ⟨hX f _ (vals args') [.exitFn f] ⟨[], []⟩ .exit, hw⟩
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw => hw
  | .group (sig := sig) bodies k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv,
      ls₁, ls₂, hls, Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote, wpGen] at hw ⊢
    intro Js₂ hcl₂
    have hv := unpackGroupPlan_valid hchk
    let masks := (unpackGroupPlan sig plan).1
    let bsPlan := (unpackGroupPlan sig plan).2.1
    let kPlan := (unpackGroupPlan sig plan).2.2
    have hopt_pair :
        optMaskLe retMask
          (publicReturnMaskAux.publicReturnMaskBlocks pubEnv (pushTypes masks blkPub)
            masks bodies bsPlan) ∧
        optMaskLe retMask (publicReturnMaskAux pubEnv (pushTypes masks blkPub) k kPlan) :=
      optMaskLe_merge (by dsimp only [publicReturnMaskAux] at hopt; exact hopt)
    let grpLayer : GroupLayer rs := ⟨sig, bodies, bsPlan, masks, pubEnv, blkPub, pv⟩
    let Js₁ := buildGroupJs₁ (ReconOblig prof retMask P_ret P_exit)
      pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv) bodies bsPlan masks Js₂
    have hls' : ReconLabelInv prof retMask P_ret P_exit (.cons grpLayer benv)
        (pushTypes masks blkPub) (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) :=
      .layer hv.1 hv.2.1 hm
        (buildGroupJs₁_lookup (ReconOblig prof retMask P_ret P_exit)
          pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv) bodies bsPlan masks Js₂) hls
    have hcl₁ : ClosedG (ObsSem.ctDefault prof) Γ Q₀ X₀
        (denoteB Val (ContG LeakTrace) bodies vs (pushTup Js₁ ls₁)) Js₁ :=
      wpCt_traceRecon_of_denoteB prof hΓ retMask P_ret P_exit Q₀ X₀
        pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv)
        (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) hls' bodies bsPlan masks Js₂
        hv.1 hv.2.1 hopt_pair.1 hcl₂
    exact wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
      k kPlan pubEnv (pushTypes masks blkPub) hv.2.2 hopt_pair.2 vs pv hm
      (.cons grpLayer benv) (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) hls' Q₀ X₀ m tr_src
      (fun r Δ_rem out htr hret => hQ r Δ_rem out (.group htr) hret)
      (fun g cs ys Δ_rem out htr => hX g cs ys Δ_rem out (.group htr)) (hw Js₁ hcl₁)
private theorem wpCt_traceRecon_of_denoteB (prof : DoitProfile)
    {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf) {rs : List Ty}
    (retMask : List Bool)
    (P_ret : Tup Val rs → LeakTrace → Prop)
    (P_exit : Sym → (cs : List Ty) → Tup Val cs → LeakTrace → Prop)
    (Q₀ : PostG LeakTrace rs) (X₀ : XPostG LeakTrace)
    (pubAmb : List Bool) (blkPubGrp : List (List Bool))
    (vsAmb : List ((t : Ty) × Val t)) (benvGrp : BlockSyntaxEnv rs)
    (ls₁Grp ls₂Grp : List ((ts : List Ty) × ContG LeakTrace ts))
    (hlsGrp : ReconLabelInv prof retMask P_ret P_exit benvGrp blkPubGrp ls₁Grp ls₂Grp) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (bp : PubPlanB) →
    (ms : List (List Bool)) → (Js₂ : Tup (ContG LeakTrace) sig) →
    ms.length = sig.length →
    checkPubTBlocks pubAmb blkPubGrp ms bodies bp = true →
    optMaskLe retMask
      (publicReturnMaskAux.publicReturnMaskBlocks pubAmb blkPubGrp ms bodies bp) →
    ClosedG (ObsSem.ctDefault prof) Γ
      (fun r m' w => P_ret r w ∧ Q₀ r m' w)
      (fun g cs ys m' w => P_exit g cs ys w ∧ X₀ g cs ys m' w)
      (denoteB Val (ContG LeakTrace) bodies vsAmb ls₂Grp) Js₂ →
    ClosedG (ObsSem.ctDefault prof) Γ Q₀ X₀
      (denoteB Val (ContG LeakTrace) bodies vsAmb ls₁Grp)
      (buildGroupJs₁ (ReconOblig prof retMask P_ret P_exit)
        pubAmb blkPubGrp vsAmb benvGrp bodies bp ms Js₂)
  | [], .nil, _, _, (), _, _, _, _ => trivial
  | ts :: sig, .cons body bs, bp, ms, (J₂, Js₂), hlen, hchkB, hoptB, ⟨hhead₂, htail₂⟩ => by
    cases ms with
    | nil => cases hlen
    | cons m₀ msTail =>
      cases bp with
      | nil => nomatch hchkB
      | cons bp₀ bpTail =>
        unfold checkPubTBlocks at hchkB; simp only [Bool.and_eq_true] at hchkB
        dsimp only [publicReturnMaskAux.publicReturnMaskBlocks] at hoptB
        obtain ⟨hoptHead, hoptTail⟩ := optMaskLe_merge hoptB
        refine ⟨?_, wpCt_traceRecon_of_denoteB prof hΓ retMask P_ret P_exit Q₀ X₀
          pubAmb blkPubGrp vsAmb benvGrp ls₁Grp ls₂Grp hlsGrp bs bpTail msTail Js₂
          (Nat.succ.inj hlen) hchkB.2 hoptTail htail₂⟩
        intro xs m' tr_src hw_b pvIn hmIn hQb hXb
        exact hhead₂ xs m' tr_src
          (wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
            body bp₀ (pushMask ts m₀ pubAmb) blkPubGrp hchkB.1 hoptHead
            (pushTup xs vsAmb) pvIn hmIn benvGrp ls₁Grp ls₂Grp hlsGrp Q₀ X₀ m' tr_src
            hQb hXb hw_b)
end

/-- **Core Soundness of Static `PublicFlow` Analysis (`PublicFlow.sound`)**:
For every well-formed `f : Func as rs` and `CtWf` environment `Γ`, executing `f` under `Func.wpCt`
from `[]` guarantees that the emitted `LeakTrace` `Δ_src` uniquely determines:
1. the full chronological sequence `(reconstructPublic prof f Δ_src).ssaLog` of statically-public
   SSA values bound anywhere along the execution (`TraceRecon`), and
2. every return value marked public by `publicReturnMask f`:
   `projectRetList (publicReturnMask f) (reconstructPublic prof f Δ_src).retVals =
      maskReturnTuple (publicReturnMask f) r`. -/
theorem PublicFlow.sound (prof : DoitProfile) {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs : Tup Val as} {m : Mem 64}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (hwp : f.wpCt prof Γ xs m [] Q X) :
    f.wpCt prof Γ xs m []
      (fun r m' Δ_src =>
        (∃ out, TraceRecon prof (initPubEnv as) [] (reifyFunc f)
          (inferPublicPlan as (reifyFunc f)) (initPubValEnv as) .nil Δ_src out ∧
          reconstructPublic prof f Δ_src = out) ∧
        projectRetList (publicReturnMask f) (reconstructPublic prof f Δ_src).retVals =
          maskReturnTuple (publicReturnMask f) r ∧
        Q r m' Δ_src)
      (fun g cs ys m' Δ_src =>
        (∃ out, TraceRecon prof (initPubEnv as) [] (reifyFunc f)
          (inferPublicPlan as (reifyFunc f)) (initPubValEnv as) .nil Δ_src out ∧
          reconstructPublic prof f Δ_src = out) ∧
        X g cs ys m' Δ_src) := by
  rw [← Func.renorm_wpCt_iff prof hf] at hwp ⊢
  let tf := reifyFunc f
  let plan := inferPublicPlan as tf
  let retMask := publicReturnMask f
  have hchk : checkPubTFlat (initPubEnv as) [] tf plan = true := inferPublicPlan_valid as tf
  have hopt : optMaskLe retMask (publicReturnMaskAux (initPubEnv as) [] tf plan) := by
    dsimp only [retMask, publicReturnMask, tf, plan]
    cases publicReturnMaskAux (initPubEnv as) [] (reifyFunc f) (inferPublicPlan as (reifyFunc f))
    · trivial
    · exact maskLe_refl _
  have h := wpCt_traceRecon_of_denote prof hΓ retMask
    (fun r Δ_src =>
      (∃ out, TraceRecon prof (initPubEnv as) [] tf plan (initPubValEnv as) .nil Δ_src out ∧
        reconstructPublic prof f Δ_src = out) ∧
      projectRetList retMask (reconstructPublic prof f Δ_src).retVals = maskReturnTuple retMask r)
    (fun _ _ _ Δ_src =>
      ∃ out, TraceRecon prof (initPubEnv as) [] tf plan (initPubValEnv as) .nil Δ_src out ∧
        reconstructPublic prof f Δ_src = out)
    tf plan (initPubEnv as) [] hchk hopt (pushTup xs []) (initPubValEnv as)
    (EnvMatchesPub.init as xs) .nil [] [] .nil Q X m []
    (fun r Δ_rem out htr hproj => by
      simp only [List.nil_append]
      have hspec := reconstructPublic_spec f htr
      exact ⟨⟨out, htr, hspec⟩, hspec.symm ▸ hproj⟩)
    (fun _ _ _ Δ_rem out htr => by
      simp only [List.nil_append]
      exact ⟨out, htr, reconstructPublic_spec f htr⟩)
    hwp
  exact wpGen_mono (ObsSem.ctDefault_mono prof) Γ
    (fun _ _ _ ⟨⟨h1, h2⟩, hq⟩ => ⟨h1, h2, hq⟩)
    (fun _ _ _ _ _ ⟨h1, hx⟩ => ⟨h1, hx⟩) _ m [] h
/-- **Two-Run Uniqueness Corollary (`PublicFlow.sound_two_runs`)**:
If two executions of `f` (under arbitrary secret inputs `(xs₁, m₁)` and `(xs₂, m₂)`) emit the same
`LeakTrace` `Δ`, then both executions agree on every statically-public return value
(`maskReturnTuple (publicReturnMask f) r₁ = maskReturnTuple (publicReturnMask f) r₂`) and share the
exact same trace-reconstructed public SSA binding log `(reconstructPublic prof f Δ).ssaLog`. -/
theorem PublicFlow.sound_two_runs (prof : DoitProfile) {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs₁ xs₂ : Tup Val as} {m₁ m₂ : Mem 64}
    {Q₁ Q₂ : PostG LeakTrace rs} {X₁ X₂ : XPostG LeakTrace}
    (hwp₁ : f.wpCt prof Γ xs₁ m₁ [] Q₁ X₁)
    (hwp₂ : f.wpCt prof Γ xs₂ m₂ [] Q₂ X₂) :
    f.wpCt prof Γ xs₁ m₁ []
      (fun r₁ m₁' Δ₁ =>
        Q₁ r₁ m₁' Δ₁ ∧
        f.wpCt prof Γ xs₂ m₂ []
          (fun r₂ m₂' Δ₂ =>
            Q₂ r₂ m₂' Δ₂ ∧
            (Δ₁ = Δ₂ →
              maskReturnTuple (publicReturnMask f) r₁ =
              maskReturnTuple (publicReturnMask f) r₂))
          X₂)
      X₁ := by
  have hs₁ := PublicFlow.sound prof hΓ hf hwp₁
  have hs₂ := PublicFlow.sound prof hΓ hf hwp₂
  refine Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
    (fun _ _ _ _ _ _ _ _ h => h) hf ?_ (fun _ _ _ _ _ h => h.2) hs₁
  rintro r₁ m₁' Δ₁ ⟨_, hret₁, hq₁⟩
  refine ⟨hq₁, Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
    (fun _ _ _ _ _ _ _ _ h => h) hf ?_ (fun _ _ _ _ _ h => h.2) hs₂⟩
  rintro r₂ m₂' Δ₂ ⟨_, hret₂, hq₂⟩
  refine ⟨hq₂, fun heq => ?_⟩
  subst heq
  exact hret₁.symm.trans hret₂
end LeanQbe.T.CT
end
