module

public import LeanQbe.T.Wasm.SafetyCalls

/-!
# Syntactic Acyclicity & `take_eq` Proofs (`LeanQbe.T.Wasm.SafetyAcyclic`)

Defines `wasmInstrCallsBelow`, `wasmSeqCallsBelow`, `wasmAcyclicAux`, and `wasmAcyclic`, and
proves `lowerFuncBody_take_eq`, `wasmAcyclicAux_drop`, and `lowerModule_checkAcyclic`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T LeanQbe.T.LinkScc

mutual
/-- Check that all `.call` targets inside `i` have function index `< bound`. -/
@[expose] def wasmInstrCallsBelow (bound : Nat) : WInstr → Bool
  | .block _ body => wasmSeqCallsBelow bound body
  | .loop _ body => wasmSeqCallsBelow bound body
  | .if_ _ t e => wasmSeqCallsBelow bound t && wasmSeqCallsBelow bound e
  | .call fnIdx => decide (fnIdx < bound)
  | _ => true

/-- Check that all `.call` targets in an instruction sequence have function index `< bound`. -/
@[expose] def wasmSeqCallsBelow (bound : Nat) : List WInstr → Bool
  | [] => true
  | i :: rest => wasmInstrCallsBelow bound i && wasmSeqCallsBelow bound rest
end

/-- Check that every function in `fs` (starting at index `idx`) only calls earlier functions. -/
@[expose] def wasmAcyclicAux (idx : Nat) : List WFunc → Bool
  | [] => true
  | f :: fs => wasmSeqCallsBelow idx f.body && wasmAcyclicAux (idx + 1) fs

/-- Decidable syntactic callee-first acyclicity check on a `WModule`. -/
@[expose] def wasmAcyclic (m : WModule) : Bool := wasmAcyclicAux 0 m.funcs

private theorem lowerSimpleInstr_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (fs : List WFunc) (bound : Nat) (hfs : ctx.funcs = fs)
    (vc mb ml0 ab f : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
    (rest : List WInstr) (instr : WInstr)
    (hb : wasmInstrCallsBelow bound instr = true) (k : WCont V L ctx.locTys ctx.retTys) :
    lowerSimpleInstr { ctx with funcs := fs.take bound } vc mb ml0 ab f locs stk labs checked
        rest instr k =
      lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest instr k := by
  subst hfs; cases instr with
  | call fnIdx =>
    simp only [wasmInstrCallsBelow, decide_eq_true_eq] at hb
    simp only [lowerSimpleInstr, List.getElem?_take_of_lt hb]
  | br_if depth =>
    simp only [lowerSimpleInstr, emitBrIfBranch]; cases pop32 stk <;> cases labs[depth]? <;>
    first | rfl | (dsimp only; cases popArgsAux _ _ <;> rfl)
  | local_set idx | local_tee idx =>
    simp only [lowerSimpleInstr]; cases stk <;>
    first | rfl | (dsimp only; cases setLocal ctx.locTys locs idx _ <;> rfl)
  | load _ _ _ _ =>
    simp only [lowerSimpleInstr]; split
    · cases pop32WithOrigin stk with | none => rfl | some p =>
      rcases p with ⟨idx32, orig, _⟩; dsimp only
      cases idx32 <;> cases orig <;> simp only [emitMemAccess] <;> try (split <;> rfl)
    · rfl
  | store _ _ _ =>
    simp only [lowerSimpleInstr]; split
    · cases popExpectS _ stk with | none => rfl | some p1 =>
      dsimp only; cases pop32WithOrigin p1.2 with | none => rfl | some p2 =>
      rcases p2 with ⟨idx32, orig, _⟩; dsimp only
      cases idx32 <;> cases orig <;> simp only [emitMemAccess] <;> try (split <;> rfl)
    · rfl
  | aux_load _ _ | aux_store _ _ => simp only [lowerSimpleInstr] <;> try rfl
  | _ => simp only [lowerSimpleInstr] <;> try rfl

private theorem lowerGroupJoin_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (funcs' : List WFunc) (ft : WFuncTy) (modMask : List Bool)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy)) (sa : List (SVal V)) (checked : CheckedBnd)
    (body₁ body₂ : WLabel V L ctx.locTys → WCont V L ctx.locTys ctx.retTys →
      Expr V L (wasmRetSig ctx.retTys))
    (after₁ after₂ : WCont V L ctx.locTys ctx.retTys)
    (hbody : ∀ lbl fall, body₁ lbl fall = body₂ lbl fall)
    (hafter : ∀ f' l' s' c', after₁ f' l' s' c' = after₂ f' l' s' c') :
    lowerGroupJoin { ctx with funcs := funcs' } ft modMask locs sa checked body₁ after₁ =
      lowerGroupJoin ctx ft modMask locs sa checked body₂ after₂ := by
  simp only [lowerGroupJoin]
  exact congr (congrArg Expr.group (funext fun ⟨_, ()⟩ =>
    congrArg (Blocks.cons · Blocks.nil) (funext fun ⟨_, _⟩ => hafter _ _ _ _)))
    (funext fun ⟨_, ()⟩ => hbody _ _)

private theorem orCmpFlag_congr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (stk : List (SVal V)) (instr : WInstr)
    {k₁ k₂ : Arg V .bool → List (SVal V) → Expr V L rs} (hk : ∀ b s, k₁ b s = k₂ b s)
    {fb₁ fb₂ : Unit → Expr V L rs} (hfb : fb₁ () = fb₂ ()) :
    orCmpFlag trap stk k₁ fb₁ instr = orCmpFlag trap stk k₂ fb₂ instr := by
  cases instr with
  | eqz w =>
    cases w <;> cases stk with | nil => rfl | cons x r =>
    cases x <;> simp only [orCmpFlag, emitEqzFlag] <;>
      first | rfl | exact congrArg (Expr.let_ _) (funext fun b => hk (.var b.1) r)
  | relop w op =>
    simp only [orCmpFlag]
    cases popExpectS w stk with | none => rfl | some p1 =>
    dsimp only; cases popExpectS w p1.2 with | none => rfl | some p2 =>
    cases w <;> simp only [emitRelOpFlag] <;>
      exact congrArg (Expr.let_ _) (funext fun cb => hk (.var cb.1) p2.2)
  | _ => exact hfb

private theorem emitBrIfBranch_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (funcs' : List WFunc) (f : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal V))
    (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd) (depth : Nat)
    {mc : (Arg V .bool → Expr V L (wasmRetSig ctx.retTys)) →
      Expr V L (wasmRetSig ctx.retTys)}
    (hmc : ∀ k₁ k₂ : Arg V .bool → Expr V L (wasmRetSig ctx.retTys),
      (∀ b, k₁ b = k₂ b) → mc k₁ = mc k₂)
    {k₁ k₂ : WCont V L ctx.locTys ctx.retTys}
    (hk : ∀ f' l' s' c', k₁ f' l' s' c' = k₂ f' l' s' c') :
    emitBrIfBranch { ctx with funcs := funcs' } f locs stk1 labs checked depth mc k₁ =
      emitBrIfBranch ctx f locs stk1 labs checked depth mc k₂ := by
  simp only [emitBrIfBranch]; cases labs[depth]? with | none => rfl | some lbl =>
  dsimp only; cases popArgsAux lbl.argTys stk1 with | none => rfl | some _ =>
  exact hmc _ _ fun taken => congrArg (Expr.jnz taken _) (hk f locs stk1 checked)

private theorem lowerResolvedIf_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (funcs' : List WFunc) (f : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal V))
    (checked : CheckedBnd) (ft : WFuncTy) (thenBody elseBody : List WInstr)
    {mc : (Arg V .bool → Expr V L (wasmRetSig ctx.retTys)) →
      Expr V L (wasmRetSig ctx.retTys)}
    (hmc : ∀ k₁ k₂ : Arg V .bool → Expr V L (wasmRetSig ctx.retTys),
      (∀ b, k₁ b = k₂ b) → mc k₁ = mc k₂)
    {bt₁ bt₂ be₁ be₂ : WLabel V L ctx.locTys → List (SVal V) →
      WCont V L ctx.locTys ctx.retTys → Expr V L (wasmRetSig ctx.retTys)}
    (hbt : ∀ lbl initStk fall, bt₁ lbl initStk fall = bt₂ lbl initStk fall)
    (hbe : ∀ lbl initStk fall, be₁ lbl initStk fall = be₂ lbl initStk fall)
    {after₁ after₂ : WCont V L ctx.locTys ctx.retTys}
    (hafter : ∀ f' l' s' c', after₁ f' l' s' c' = after₂ f' l' s' c') :
    lowerResolvedIf { ctx with funcs := funcs' } f locs stk1 checked ft thenBody elseBody
        mc bt₁ be₁ after₁ =
      lowerResolvedIf ctx f locs stk1 checked ft thenBody elseBody mc bt₂ be₂ after₂ := by
  simp only [lowerResolvedIf]; cases popArgsAux ft.params stk1 with | none => rfl | some _ =>
  exact lowerGroupJoin_take_eq ctx funcs' ft _ locs _ checked _ _ _ _
    (fun _ _ => hmc _ _ fun isTrue =>
      congr (congrArg (Expr.jnz isTrue) (hbt _ _ _)) (hbe _ _ _))
    hafter

private theorem lowerSeq_take_eq_aux {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (fs : List WFunc) (bound : Nat) (hfs : ctx.funcs = fs) (sz : Nat) :
    ∀ (vc mb ml0 ab f : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
      (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
      (instrs : List WInstr), sizeOf instrs ≤ sz → wasmSeqCallsBelow bound instrs = true →
      ∀ (k₁ k₂ : WCont V L ctx.locTys ctx.retTys),
        (∀ f' l' s' c', k₁ f' l' s' c' = k₂ f' l' s' c') →
        lowerSeq { ctx with funcs := fs.take bound } vc mb ml0 ab f locs stk labs checked instrs
            k₁ =
          lowerSeq ctx vc mb ml0 ab f locs stk labs checked instrs k₂ := by
  induction sz with
  | zero => intro _ _ _ _ _ _ _ _ _ instrs hsz _ _ _ hk; cases instrs with
    | nil => simp only [lowerSeq]; exact hk _ _ _ _
    | cons _ _ => simp +arith at hsz
  | succ sz ih =>
    intro vc mb ml0 ab f locs stk labs checked instrs hsz hb k₁ k₂ hk
    cases instrs with
    | nil => simp only [lowerSeq]; exact hk f locs stk checked
    | cons instr rest =>
      have hsle {b : List WInstr} (h : sizeOf b < sizeOf (instr :: rest)) : sizeOf b ≤ sz :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hsz)
      simp only [wasmSeqCallsBelow, Bool.and_eq_true] at hb; rcases hb with ⟨hi, hrest⟩
      have hsr : sizeOf rest ≤ sz := hsle (by simp +arith)
      cases hc : isCtrlInstr instr
      case false =>
        rw [lowerSeq_simple_step (hi := hc), lowerSeq_simple_step (hi := hc)]; dsimp only
        have hfb (j : WInstr) (hj : wasmInstrCallsBelow bound j = true) :
            lowerSimpleInstr { ctx with funcs := fs.take bound } vc mb ml0 ab f locs stk labs
                checked rest j
              (fun f' l' s' c' =>
                lowerSeq { ctx with funcs := fs.take bound } vc mb ml0 ab f' l' s' labs c' rest
                  k₁) =
            lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest j
              (fun f' l' s' c' => lowerSeq ctx vc mb ml0 ab f' l' s' labs c' rest k₂) := by
          rw [lowerSimpleInstr_take_eq ctx fs bound hfs vc mb ml0 ab f locs stk labs checked rest j
            hj]
          exact congrArg (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest j)
            (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
              ih _ _ _ _ _ _ _ _ _ rest hsr hrest k₁ k₂ hk)
        split
        · cases rest with
          | nil => exact hfb _ hi
          | cons next rest' =>
            simp only [wasmSeqCallsBelow, Bool.and_eq_true] at hrest
            rcases hrest with ⟨hnext, hrest'⟩
            have hsr' : sizeOf rest' ≤ sz := hsle (by simp +arith)
            cases next with
            | br_if depth =>
              dsimp only
              exact orCmpFlag_congr _ stk _ (fun b s1 =>
                emitBrIfBranch_take_eq ctx (fs.take bound) f locs s1 labs checked depth
                  (fun _ _ hk' => hk' b) fun _ _ _ _ =>
                    ih _ _ _ _ _ _ _ _ _ rest' hsr' hrest' k₁ k₂ hk) (hfb _ hi)
            | select =>
              dsimp only
              refine orCmpFlag_congr _ stk _ (fun b s1 => ?_) (hfb _ hi)
              cases s1 with | nil => rfl | cons v₂ r2 =>
              cases r2 with | nil => rfl | cons v₁ r3 =>
              cases v₁ <;> cases v₂ <;> simp only [emitSelectFlag] <;>
                first | rfl | exact congrArg (Expr.let_ _) (funext fun res =>
                  ih _ _ _ _ _ _ _ _ _ rest' hsr' hrest' k₁ k₂ hk)
            | if_ bt thenBody elseBody =>
              dsimp only
              simp only [wasmInstrCallsBelow, Bool.and_eq_true] at hnext
              refine orCmpFlag_congr _ stk _ (fun b s1 => ?_) (hfb _ hi)
              cases bt.resolve ctx.types with | none => rfl | some ft =>
              exact lowerResolvedIf_take_eq ctx (fs.take bound) f locs s1 checked ft thenBody
                elseBody (fun _ _ hk' => hk' b)
                (fun _ _ _ => ih _ _ _ _ _ _ _ _ _ thenBody (hsle (by simp +arith)) hnext.1 _ _
                  fun _ _ _ _ => rfl)
                (fun _ _ _ => ih _ _ _ _ _ _ _ _ _ elseBody (hsle (by simp +arith)) hnext.2 _ _
                  fun _ _ _ _ => rfl)
                fun _ _ _ _ => ih _ _ _ _ _ _ _ _ _ rest' hsr' hrest' k₁ k₂ hk
            | _ => exact hfb _ hi
        · exact hfb _ hi
      cases instr with
      | block bt body =>
        simp only [wasmInstrCallsBelow] at hi; simp only [lowerSeq]
        cases bt.resolve ctx.types with | none => rfl | some ft =>
        dsimp only; cases popArgsAux ft.params stk with | none => rfl | some _ =>
        exact lowerGroupJoin_take_eq ctx (fs.take bound) ft
          (writtenLocals ctx.locTys.length body) locs _ checked _ _ _ _
          (fun _ _ => ih _ _ _ _ _ _ _ _ _ body (hsle (by simp +arith)) hi _ _
            fun _ _ _ _ => rfl)
          (fun _ _ _ _ => ih _ _ _ _ _ _ _ _ _ rest hsr hrest _ _ hk)
      | loop bt body =>
        simp only [wasmInstrCallsBelow] at hi; simp only [lowerSeq]
        cases bt.resolve ctx.types with | none => rfl | some ft =>
        dsimp only; cases popArgsAux ft.params stk with | none => rfl | some _ =>
        refine lowerGroupJoin_take_eq ctx (fs.take bound) ft
          (writtenLocals ctx.locTys.length body) locs _ checked _ _ _ _
          (fun _ _ => congrArg (Expr.group · _) (funext fun _ =>
            congrArg (Blocks.cons · Blocks.nil) (funext fun _ =>
              congrArg (Expr.let_ _) (funext fun _ => congrArg (Expr.jnz _ _)
                (congrArg (Expr.let_ _) (funext fun _ =>
                  ih _ _ _ _ _ _ _ _ _ body (hsle (by simp +arith)) hi _ _
                    fun _ _ _ _ => rfl))))))
          (fun _ _ _ _ => ih _ _ _ _ _ _ _ _ _ rest hsr hrest _ _ hk)
      | if_ bt thenBody elseBody =>
        simp only [wasmInstrCallsBelow, Bool.and_eq_true] at hi; simp only [lowerSeq]
        cases bt.resolve ctx.types with | none => rfl | some ft =>
        dsimp only; cases pop32 stk with | none => rfl | some _ =>
        exact lowerResolvedIf_take_eq ctx (fs.take bound) f locs _ checked ft thenBody elseBody
          (fun _ _ hk' => congrArg (Expr.let_ _)
            (funext fun isTrue : Tup V [.bool] => hk' (.var isTrue.1)))
          (fun _ _ _ => ih _ _ _ _ _ _ _ _ _ thenBody (hsle (by simp +arith)) hi.1 _ _
            fun _ _ _ _ => rfl)
          (fun _ _ _ => ih _ _ _ _ _ _ _ _ _ elseBody (hsle (by simp +arith)) hi.2 _ _
            fun _ _ _ _ => rfl)
          fun _ _ _ _ => ih _ _ _ _ _ _ _ _ _ rest hsr hrest _ _ hk
      | unreachable => simp only [lowerSeq]
      | br depth =>
        simp only [lowerSeq]; cases labs[depth]? <;>
        first | rfl | (dsimp only; cases popArgsAux _ _ <;> rfl)
      | br_table _ defT =>
        simp only [lowerSeq]; cases pop32 stk <;> cases labs[defT]? <;>
        first | rfl | (dsimp only; cases popArgsAux _ _ <;> rfl)
      | return_ => simp only [lowerSeq]; cases popArgsAux ctx.retTys stk <;> rfl
      | _ => contradiction

private theorem lowerFuncBodyCore_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (fs : List WFunc) (bound : Nat) (hfs : ctx.funcs = fs)
    (vc mb ml0 ab f : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (body : List WInstr) (hb : wasmSeqCallsBelow bound body = true) :
    lowerFuncBodyCore (L := L) { ctx with funcs := fs.take bound } vc mb ml0 ab f locs body =
      lowerFuncBodyCore (L := L) ctx vc mb ml0 ab f locs body :=
  congrArg (Expr.group _) (funext fun _ =>
    lowerSeq_take_eq_aux ctx fs bound hfs (sizeOf body) vc mb ml0 ab f locs [] _ CheckedBnd.empty
      body (Nat.le_refl _) hb _ _
      (fun _ _ s _ => by dsimp only; cases popArgsAux ctx.retTys s <;> rfl))

theorem lowerFuncBody_take_eq (m : WModule) (bound : Nat) (f : WFunc) (ft : WFuncTy)
    (hb : wasmSeqCallsBelow bound f.body = true) :
    lowerFuncBody { m with funcs := m.funcs.take bound } f ft = lowerFuncBody m f ft := by
  funext V L xs
  simp only [lowerFuncBody]
  let ctx : WLowerCtx :=
    { types := m.types, funcs := m.funcs, hasMem := m.memory.isSome,
      memMaxBytes := (m.memory.map WMemSpec.maxBytes).getD 0#64, globals := m.globals,
      locTys := ft.params ++ f.locals, retTys := ft.results, auxBytes := m.auxBytes }
  by_cases h0 : m.auxBytes == 0
  · simp only [withAuxBase, h0, ↓reduceIte]
    split
    · exact congrArg (Expr.load T.i64 _) (funext fun _ =>
        congrArg (Expr.let_ _) (funext fun _ => congrArg (Expr.load T.i64 _) (funext fun _ =>
          lowerFuncBodyCore_take_eq ctx m.funcs bound rfl _ _ _ _ _ _ f.body hb)))
    · exact lowerFuncBodyCore_take_eq ctx m.funcs bound rfl _ _ _ _ _ _ f.body hb
  · simp only [withAuxBase, h0, Bool.false_eq_true, ↓reduceIte, emitLoadAuxBase]
    refine congrArg (Expr.let_ _)
      (funext fun _ => congrArg (Expr.load T.i64 _) (funext fun _ => ?_))
    split
    · exact congrArg (Expr.load T.i64 _) (funext fun _ =>
        congrArg (Expr.let_ _) (funext fun _ => congrArg (Expr.load T.i64 _) (funext fun _ =>
          lowerFuncBodyCore_take_eq ctx m.funcs bound rfl _ _ _ _ _ _ f.body hb)))
    · exact lowerFuncBodyCore_take_eq ctx m.funcs bound rfl _ _ _ _ _ _ f.body hb

private theorem lowerFn_callsOk_take (m : WModule) (bound : Nat) (f : WFunc)
    (hb : wasmSeqCallsBelow bound f.body = true) :
    (lowerFn m f).callsOk ((m.funcs.take bound).map (fun c => (lowerFn m c).sig)) [] := by
  have h1 := lowerFn_callsOk { m with funcs := m.funcs.take bound } f
  have hmodEq : (lowerModule { m with funcs := m.funcs.take bound }).sigs =
      (m.funcs.take bound).map (fun c => (lowerFn m c).sig) := by
    simp only [Module.sigs, lowerModule, List.map_map, List.map_nil, List.append_nil]; try rfl
  have hbodyEq :
      ((lowerFn { m with funcs := m.funcs.take bound } f).body (fun _ => Unit) (fun _ => Unit)
        (Tup.units (lowerFn { m with funcs := m.funcs.take bound } f).as)) =
      ((lowerFn m f).body (fun _ => Unit) (fun _ => Unit) (Tup.units (lowerFn m f).as)) := by
    simp only [lowerFn, lowerFuncBody_take_eq m bound f _ hb]
  rw [hmodEq] at h1
  change Expr.callsOk ((m.funcs.take bound).map (fun c => (lowerFn m c).sig)) []
      ((lowerFn { m with funcs := m.funcs.take bound } f).body (fun _ => Unit) (fun _ => Unit)
        (Tup.units (lowerFn { m with funcs := m.funcs.take bound } f).as)) at h1
  rwa [hbodyEq] at h1

theorem wasmAcyclicAux_drop :
    ∀ (fs : List WFunc) (idx : Nat), wasmAcyclicAux idx fs = true →
      ∀ (k : Nat) (f : WFunc), fs[k]? = some f → wasmSeqCallsBelow (idx + k) f.body = true
  | [], _, _, _, _, hk => by cases hk
  | _ :: _, idx, ha, 0, _, hk => by
    cases hk; simp only [wasmAcyclicAux, Bool.and_eq_true] at ha; simpa using ha.1
  | _ :: rest, idx, ha, k + 1, f, hk => by
    simp only [wasmAcyclicAux, Bool.and_eq_true] at ha
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      wasmAcyclicAux_drop rest (idx + 1) ha.2 k f hk

/-- Universal acyclicity theorem: ANY validated callee-first Wasm module (`validateModule m = true`
and `wasmAcyclic m = true`) lowers to a QBE module satisfying `(lowerModule m).checkAcyclic = true`
without requiring kernel reduction of `lowerSeq`. -/
theorem lowerModule_checkAcyclic {m : WModule} (hv : validateModule m = true)
    (hacyc : wasmAcyclic m = true) : (lowerModule m).checkAcyclic = true := by
  have hnd : (lowerModule m).checkNamesNodup = true := by
    rw [Module.checkNamesNodup, listNodup_iff]; exact lowerModule_namesNodup hv
  have hcalls : Module.checkFnsCallsOk [] [] [] (m.funcs.map (lowerFn m)) = true := by
    refine checkFnsCallsOk_of_forall [] [] [] (m.funcs.map (lowerFn m)) fun pre fn post hsp => ?_
    have hfnEq : (m.funcs.map (lowerFn m))[pre.length]? = some fn := by
      rw [hsp, List.getElem?_append_right (Nat.le_refl _)]; simp
    rw [List.getElem?_map] at hfnEq
    cases hw : m.funcs[pre.length]? with
    | none => simp [hw] at hfnEq
    | some f =>
      simp only [hw, Option.map_some, Option.some.injEq] at hfnEq; subst hfnEq
      have htake : pre = (m.funcs.take pre.length).map (lowerFn m) := by
        have h1 : (m.funcs.map (lowerFn m)).take pre.length = pre := by rw [hsp, List.take_left]
        rw [← List.map_take] at h1; exact h1.symm
      have hsig :
          pre.map Fn.sig = (m.funcs.take pre.length).map (fun c => (lowerFn m c).sig) := by
        conv => lhs; rw [htake]
        rw [List.map_map]; rfl
      simpa [List.append_nil, hsig] using lowerFn_callsOk_take m pre.length f
        (by simpa using wasmAcyclicAux_drop m.funcs 0 hacyc pre.length f hw)
  simp only [Module.checkAcyclic, Bool.and_eq_true, lowerModule] at hnd ⊢; exact ⟨hnd, hcalls⟩

end LeanQbe.T.Wasm
