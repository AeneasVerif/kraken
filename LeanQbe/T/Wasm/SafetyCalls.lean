module

public import LeanQbe.T.Wasm.BulkSafety
import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Wasm.WasmTactics

/-!
# Call-Target Well-Scopedness (`callsOk`) Proofs (`LeanQbe.T.Wasm.SafetyCalls`)

Defines `wasmInstrCallsPred` / `wasmSeqCallsPred` and proves `lowerFn_callsOk_pred` and
`lowerFn_callsOk` for arbitrary lowered WebAssembly functions.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T LeanQbe.T.LinkScc

/-- `callsOk` preservation for lowered Wasm instruction helpers and sequences. -/
private theorem emitBrTable_callsOk (allowed : List SigEntry) (exits : List Sym)
    (locTys retTys : List WValTy) (labs : List (WLabel (fun _ => Unit) (fun _ => Unit) locTys))
    (locs : Tup (Arg (fun _ => Unit)) (locTys.map WValTy.toTy)) (f : Arg (fun _ => Unit) T.i64)
    (idx : Arg (fun _ => Unit) T.i32) (defLbl : WLabel (fun _ => Unit) (fun _ => Unit) locTys)
    (ba : Tup (Arg (fun _ => Unit)) (defLbl.argTys.map WValTy.toTy)) (i : Nat) (ts : List Nat) :
    (emitBrTable locTys retTys labs locs f idx defLbl ba i ts).callsOk allowed exits := by
  induction ts generalizing i with
  | nil => simp only [emitBrTable, Expr.callsOk]
  | cons t _ ih =>
    simp only [emitBrTable]; cases labs[t]? with | none => exact trivial | some l =>
    by_cases hlt : l.argTys = defLbl.argTys
    · simp only [hlt, ↓reduceDIte, Expr.callsOk]; exact ⟨trivial, ih (i + 1)⟩
    · simp only [hlt, ↓reduceDIte]; exact trivial

private theorem emitMemAccess_callsOk (allowed : List SigEntry) (exits : List Sym)
    (ctx : WLowerCtx) (vc mb ml0 f : Arg (fun _ => Unit) T.i64) (idx : Arg (fun _ => Unit) T.i32)
    (orig : Option Nat) (stkAfter : List (SVal (fun _ => Unit))) (checked : CheckedBnd)
    (rest : List WInstr) (arg : WMemArg) (bytes : Nat) (isLoad : Bool)
    (k : Arg (fun _ => Unit) T.i64 → CheckedBnd →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys))
    (hk : ∀ p cb, (k p cb).callsOk allowed exits) :
    (emitMemAccess ctx vc mb ml0 f idx orig stkAfter checked rest arg bytes isLoad k).callsOk
      allowed exits := by
  cases idx with
  | imm c =>
    simp only [emitMemAccess]; split
    · exact emitMemAddrUnchecked_callsOk allowed exits mb (.imm c) arg _ fun p => hk p _
    · exact emitMemBounds_callsOk allowed exits ctx.retTys vc mb ml0 f (.imm c) arg _ _
        fun p => hk p _
  | var v =>
    cases orig with
    | none =>
      simp only [emitMemAccess]
      exact emitMemBounds_callsOk allowed exits ctx.retTys vc mb ml0 f (.var v) arg _ _
        fun p => hk p _
    | some _ =>
      simp only [emitMemAccess]; split
      · exact emitMemAddrUnchecked_callsOk allowed exits mb (.var v) arg _ fun p => hk p _
      · exact emitMemBounds_callsOk allowed exits ctx.retTys vc mb ml0 f (.var v) arg _ _
          fun p => hk p _

mutual
/-- Check that all `.call` targets inside `i` satisfy predicate `p`. -/
@[expose] def wasmInstrCallsPred (p : Nat → Bool) : WInstr → Bool
  | .block _ body => wasmSeqCallsPred p body
  | .loop _ body => wasmSeqCallsPred p body
  | .if_ _ t e => wasmSeqCallsPred p t && wasmSeqCallsPred p e
  | .call fnIdx => p fnIdx
  | _ => true

/-- Check that all `.call` targets in an instruction sequence satisfy predicate `p`. -/
@[expose] def wasmSeqCallsPred (p : Nat → Bool) : List WInstr → Bool
  | [] => true
  | i :: rest => wasmInstrCallsPred p i && wasmSeqCallsPred p rest
end

mutual
private theorem wasmInstrCallsPred_true (i : WInstr) :
    wasmInstrCallsPred (fun _ => true) i = true := by
  cases i with
  | block _ body => exact wasmSeqCallsPred_true body
  | loop _ body => exact wasmSeqCallsPred_true body
  | if_ _ t e => simp [wasmInstrCallsPred, wasmSeqCallsPred_true t, wasmSeqCallsPred_true e]
  | _ => rfl

private theorem wasmSeqCallsPred_true :
    ∀ is : List WInstr, wasmSeqCallsPred (fun _ => true) is = true
  | [] => rfl
  | i :: rest => by simp [wasmSeqCallsPred, wasmInstrCallsPred_true i, wasmSeqCallsPred_true rest]
end

private theorem lowerSimpleInstr_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (p : Nat → Bool)
    (hcal : ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy), p fnIdx = true →
      ctx.funcs[fnIdx]? = some callee → ctx.types[callee.typeIdx]? = some ft →
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ allowed)
    (vc mb ml0 ab f : Arg (fun _ => Unit) T.i64)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal (fun _ => Unit)))
    (labs : List (WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys)) (checked : CheckedBnd)
    (rest : List WInstr) (instr : WInstr) (hp : wasmInstrCallsPred p instr = true)
    (k : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys)
    (hk : ∀ f' l' s' c', (k f' l' s' c').callsOk allowed exits) :
    (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest instr k).callsOk
      allowed exits := by
  wasm_dispatch! instr, (first
    | (with_reducible apply emitMemSize_callsOk; exact fun _ => hk f locs _ _)
    | (with_reducible apply emitMemGrow_callsOk; exact fun f' r => hk f' locs (.i32 r none :: _) _)
    | (with_reducible apply emitMemFill_callsOk; exact fun f' => hk f' locs _ _)
    | (with_reducible apply emitMemCopy_callsOk; exact fun f' => hk f' locs _ _)
    | (with_reducible apply emitMemAccess_callsOk; intro _ cb; first
        | (cases ‹WValTy› <;> cases ‹WMemWidth› <;> cases ‹Bool› <;>
            simp only [emitLoadCast, Expr.callsOk] <;> first | exact trivial | exact hk _ _ _ _)
        | (cases ‹WValTy› <;> cases ‹WMemWidth› <;>
            simp only [emitStoreCast, Expr.callsOk] <;> first | exact trivial | exact hk _ _ _ _))
    | exact trivial
    | exact hk f locs _ _
    | exact hk f _ _ _)
  case aux_load resTy arg =>
    by_cases hpos : 0 < ctx.auxBytes
    · simp only [hpos, ↓reduceIte]; wasm_pop_all
      exact emitAuxBounds_callsOk _ _ _ _ _ _ _ _ _ _ fun _ => hk f locs _ _
    · simp only [hpos, ↓reduceIte]; exact trivial
  case aux_store srcTy arg =>
    by_cases hpos : 0 < ctx.auxBytes
    · simp only [hpos, ↓reduceIte]; wasm_pop_all
      exact emitAuxBounds_callsOk _ _ _ _ _ _ _ _ _ _ fun _ => hk f locs _ _
    · simp only [hpos, ↓reduceIte]; exact trivial
  case br_if depth =>
    simp only [emitBrIfBranch]; wasm_pop_all; exact ⟨trivial, hk f locs _ _⟩
  case call fnIdx =>
    wasm_pop_all
    exact ⟨trivial, hcal _ _ _ hp (by with_reducible assumption) (by with_reducible assumption),
      hk _ locs _ _, trivial⟩
  case select =>
    wasm_pop_all
    cases ‹SVal (fun _ => Unit)› <;> cases ‹SVal (fun _ => Unit)› <;> simp only [Expr.callsOk] <;>
      first | exact trivial | exact hk f locs _ _
  case eqz w =>
    cases w <;> cases stk with | nil => exact trivial | cons x _ =>
    cases x <;> first | exact trivial | exact hk f locs _ _
  case unop w op =>
    wasm_pop_all
    cases w <;> cases op <;> simp only [emitUnOp, emitPopcnt, emitPopcntCore, Expr.callsOk] <;>
      first | exact trivial | exact hk f locs _ _
  case binop w op =>
    wasm_pop_all
    cases op <;> cases w <;> simp only [emitBinOp, emitDivRemCore, Expr.callsOk] <;>
      repeat first | exact trivial | apply And.intro | exact hk f locs _ _
  case relop w op =>
    wasm_pop_all
    cases w <;> simp only [Expr.callsOk] <;> exact hk f locs _ _

private theorem lowerGroupJoin_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (ft : WFuncTy) (modMask : List Bool)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
    (sa : List (SVal (fun _ => Unit))) (checked : CheckedBnd)
    (body : WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys →
      WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys))
    (after : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys)
    (hbody : ∀ lbl fall, (∀ f' l' s' c', (fall f' l' s' c').callsOk allowed exits) →
      (body lbl fall).callsOk allowed exits)
    (hafter : ∀ f' l' s' c', (after f' l' s' c').callsOk allowed exits) :
    (lowerGroupJoin ctx ft modMask locs sa checked body after).callsOk allowed exits :=
  ⟨⟨hafter _ _ _ _, trivial⟩,
    hbody _ _ fun _ _ s' _ => by wasm_pop_all; exact trivial⟩

private theorem orCmpFlag_callsOk (allowed : List SigEntry) (exits : List Sym)
    {rs : List Ty} {trap : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (stk : List (SVal (fun _ => Unit))) (instr : WInstr)
    {k : Arg (fun _ => Unit) .bool → List (SVal (fun _ => Unit)) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ b s, (k b s).callsOk allowed exits)
    {fb : Unit → Expr (fun _ => Unit) (fun _ => Unit) rs} (hfb : (fb ()).callsOk allowed exits)
    (htrap : trap.callsOk allowed exits) :
    (orCmpFlag trap stk k fb instr).callsOk allowed exits := by
  cases instr with
  | eqz w =>
    cases w <;> cases stk with | nil => exact htrap | cons x r =>
    cases x <;> simp only [orCmpFlag, Expr.callsOk] <;>
      first | exact htrap | exact hk _ _
  | relop w op =>
    simp only [orCmpFlag]
    cases popExpectS w stk with | none => exact htrap | some p1 =>
    dsimp only; cases popExpectS w p1.2 with | none => exact htrap | some p2 =>
    cases w <;> simp only [Expr.callsOk] <;> exact hk _ _
  | _ => exact hfb

private theorem emitBrIfBranch_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (f : Arg (fun _ => Unit) T.i64)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
    (stk1 : List (SVal (fun _ => Unit)))
    (labs : List (WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys)) (checked : CheckedBnd)
    (depth : Nat)
    {mc : (Arg (fun _ => Unit) .bool →
        Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)) →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)}
    (hmc : ∀ k, (∀ b, (k b).callsOk allowed exits) → (mc k).callsOk allowed exits)
    {k : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys}
    (hk : (k f locs stk1 checked).callsOk allowed exits) :
    (emitBrIfBranch ctx f locs stk1 labs checked depth mc k).callsOk allowed exits := by
  simp only [emitBrIfBranch]; wasm_pop_all
  exact hmc _ fun _ => ⟨trivial, hk⟩

private theorem lowerResolvedIf_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (f : Arg (fun _ => Unit) T.i64)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
    (stk1 : List (SVal (fun _ => Unit))) (checked : CheckedBnd) (ft : WFuncTy)
    (thenBody elseBody : List WInstr)
    {mc : (Arg (fun _ => Unit) .bool →
        Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)) →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)}
    (hmc : ∀ k, (∀ b, (k b).callsOk allowed exits) → (mc k).callsOk allowed exits)
    {bt be : WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys → List (SVal (fun _ => Unit)) →
      WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)}
    (hbt : ∀ lbl initStk fall, (∀ f' l' s' c', (fall f' l' s' c').callsOk allowed exits) →
      (bt lbl initStk fall).callsOk allowed exits)
    (hbe : ∀ lbl initStk fall, (∀ f' l' s' c', (fall f' l' s' c').callsOk allowed exits) →
      (be lbl initStk fall).callsOk allowed exits)
    {after : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys}
    (hafter : ∀ f' l' s' c', (after f' l' s' c').callsOk allowed exits) :
    (lowerResolvedIf ctx f locs stk1 checked ft thenBody elseBody mc bt be after).callsOk allowed
      exits := by
  simp only [lowerResolvedIf]; wasm_pop_all
  refine lowerGroupJoin_callsOk ctx allowed exits ft _ locs _ checked _ _ (fun _ fall hfall =>
    hmc _ fun _ => ⟨hbt _ _ fall hfall, hbe _ _ fall hfall⟩) hafter

private theorem lowerSeq_callsOk_aux (ctx : WLowerCtx) (allowed : List SigEntry) (exits : List Sym)
    (p : Nat → Bool)
    (hcal : ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy), p fnIdx = true →
      ctx.funcs[fnIdx]? = some callee → ctx.types[callee.typeIdx]? = some ft →
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ allowed) :
    ∀ (sz : Nat) (vc mb ml0 ab f : Arg (fun _ => Unit) T.i64)
      (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
      (stk : List (SVal (fun _ => Unit)))
      (labs : List (WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys)) (checked : CheckedBnd)
      (instrs : List WInstr) (_hsz : sizeOf instrs ≤ sz)
      (_hp : wasmSeqCallsPred p instrs = true)
      (k : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys),
      (∀ f' l' s' c', (k f' l' s' c').callsOk allowed exits) →
      (lowerSeq ctx vc mb ml0 ab f locs stk labs checked instrs k).callsOk allowed exits := by
  intro sz; induction sz using Nat.strongRecOn with | _ sz ih =>
  intro vc mb ml0 ab f locs stk labs checked instrs hsz hp k hk
  cases instrs with
  | nil => simp only [lowerSeq]; exact hk f locs stk checked
  | cons i rest =>
    simp only [wasmSeqCallsPred, Bool.and_eq_true] at hp
    rcases hp with ⟨hi, hrest⟩
    have hlt {b : List WInstr} (h : sizeOf b < sizeOf (i :: rest)) : sizeOf b < sz :=
      Nat.lt_of_lt_of_le h hsz
    let hafter := fun (f' : Arg (fun _ => Unit) T.i64) l' s' c' =>
      ih _ (hlt (by simp +arith)) vc mb ml0 ab f' l' s' labs c' rest (Nat.le_refl _) hrest k hk
    cases hc : isCtrlInstr i
    case false =>
      rw [lowerSeq_simple_step (hi := hc)]; dsimp only
      have hfb (f0 : Arg (fun _ => Unit) T.i64) :=
        lowerSimpleInstr_callsOk ctx allowed exits p hcal vc mb ml0 ab f0 locs stk labs checked
          rest i hi _ hafter
      wasm_seq_fused! hfb, rest, rest', (
        simp only [wasmSeqCallsPred, Bool.and_eq_true] at hrest
        rcases hrest with ⟨hnext, hrest'⟩
        let hafter' := fun (f' : Arg (fun _ => Unit) T.i64) l' s' c' =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f' l' s' labs c' rest' (Nat.le_refl _) hrest'
            k hk
        refine orCmpFlag_callsOk allowed exits stk _ ?_ (hfb _) trivial
        intro b s1
        first
        | exact emitBrIfBranch_callsOk ctx allowed exits f locs s1 labs checked _
            (fun _ hk' => hk' b) (hafter' f locs s1 checked)
        | (wasm_pop_all
           cases ‹SVal (fun _ => Unit)› <;> cases ‹SVal (fun _ => Unit)› <;>
             simp only [Expr.callsOk] <;> first | exact trivial | exact hafter' f locs _ checked)
        | (wasm_pop_all
           simp only [wasmInstrCallsPred, Bool.and_eq_true] at hnext
           refine lowerResolvedIf_callsOk ctx allowed exits f locs s1 checked ‹_› _ _
             (fun _ hk' => hk' b) ?_ ?_ hafter'
           · exact fun _ _ fall hfall =>
               ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked _ (Nat.le_refl _)
                 hnext.1 fall hfall
           · exact fun _ _ fall hfall =>
               ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked _ (Nat.le_refl _)
                 hnext.2 fall hfall))
    cases i with
    | unreachable => simp only [lowerSeq]; exact trivial
    | br depth => simp only [lowerSeq]; wasm_pop_all; exact trivial
    | br_table targets defTarget =>
      simp only [lowerSeq]; wasm_pop_all
      exact emitBrTable_callsOk allowed exits ctx.locTys ctx.retTys labs locs f _ _ _ 0 targets
    | return_ => simp only [lowerSeq]; wasm_pop_all; exact trivial
    | block bt body =>
      simp only [lowerSeq]; wasm_pop_all
      exact lowerGroupJoin_callsOk ctx allowed exits ‹_› (writtenLocals ctx.locTys.length body)
        locs _ checked _ _
        (fun _ fall hfall => ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked body
          (Nat.le_refl _) hi fall hfall)
        hafter
    | loop bt body =>
      simp only [lowerSeq]; wasm_pop_all
      refine lowerGroupJoin_callsOk ctx allowed exits ‹_› (writtenLocals ctx.locTys.length body)
        locs _ checked _ _ (fun _ fall hfall => ?_) hafter
      exact ⟨⟨⟨trivial, ih _ (hlt (by simp +arith)) vc mb ml0 ab _ _ _ _ _ body (Nat.le_refl _)
        hi fall hfall⟩, trivial⟩, trivial⟩
    | if_ bt thenBody elseBody =>
      simp only [wasmInstrCallsPred, Bool.and_eq_true] at hi
      simp only [lowerSeq]; wasm_pop_all
      refine lowerResolvedIf_callsOk ctx allowed exits f locs _ checked ‹_› thenBody elseBody
        ?_ ?_ ?_ hafter
      · exact fun _ hk' => by simp only [Expr.callsOk]; exact hk' _
      · exact fun _ _ fall hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked thenBody (Nat.le_refl _)
            hi.1 fall hfall
      · exact fun _ _ fall hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked elseBody (Nat.le_refl _)
            hi.2 fall hfall
    | _ => contradiction

private theorem lowerFuncBodyCore_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (p : Nat → Bool)
    (hcal : ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy), p fnIdx = true →
      ctx.funcs[fnIdx]? = some callee → ctx.types[callee.typeIdx]? = some ft →
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ allowed)
    (vc mb ml0 ab f : Arg (fun _ => Unit) T.i64)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy)) (body : List WInstr)
    (hp : wasmSeqCallsPred p body = true) :
    (lowerFuncBodyCore (L := fun _ => Unit) ctx vc mb ml0 ab f locs body).callsOk allowed
      exits := by
  simp only [Expr.callsOk, Blocks.callsOk]; refine ⟨⟨trivial, trivial⟩, ?_⟩
  refine lowerSeq_callsOk_aux ctx allowed exits p hcal (sizeOf body) vc mb ml0 ab f locs [] _
    CheckedBnd.empty body (Nat.le_refl _) hp _ fun _ _ s' _ => by
      cases popArgsAux ctx.retTys s' with | none => exact trivial | some _ => exact trivial

/-- Every lowered function whose syntactic `.call` targets satisfy `p` only invokes callees
matching `p` at their lowered ABI signatures. -/
theorem lowerFn_callsOk_pred (m : WModule) (f : WFunc) (p : Nat → Bool)
    (allowed : List SigEntry) (exits : List Sym) (hp : wasmSeqCallsPred p f.body = true)
    (hcal : ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy), p fnIdx = true →
      m.funcs[fnIdx]? = some callee → m.types[callee.typeIdx]? = some ft →
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ allowed) :
    (lowerFn m f).callsOk allowed exits := by
  simp only [Fn.callsOk, lowerFn, lowerFuncBody]
  let ft := (m.types[f.typeIdx]?).getD {}
  let ctx : WLowerCtx :=
    { types := m.types, funcs := m.funcs, hasMem := m.memory.isSome,
      memMaxBytes := (m.memory.map WMemSpec.maxBytes).getD 0#64,
      globals := m.globals, locTys := ft.params ++ f.locals, retTys := ft.results,
      auxBytes := m.auxBytes }
  refine withAuxBase_callsOk _ _ _ _ _ fun ab => ?_
  split
  · exact emitLoadMemLen_callsOk _ _ (.var ()) _ fun _ =>
      lowerFuncBodyCore_callsOk ctx _ _ p hcal _ _ _ ab _ _ f.body hp
  · exact lowerFuncBodyCore_callsOk ctx _ _ p hcal _ _ _ ab _ _ f.body hp

/-- Every lowered function only invokes intra-module functions at their lowered ABI signatures. -/
theorem lowerFn_callsOk (m : WModule) (f : WFunc) :
    (lowerFn m f).callsOk (lowerModule m).sigs (lowerModule m).exits := by
  refine lowerFn_callsOk_pred m f (fun _ => true) _ _ (wasmSeqCallsPred_true f.body) ?_
  intro _ callee cft _ hc hft
  have hsig : (lowerFn m callee).sig ∈ (lowerModule m).fns.map Fn.sig :=
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_of_getElem? hc, rfl⟩, rfl⟩
  have hceq : (m.types[callee.typeIdx]?).getD {} = cft := by simp [hft]
  simp only [Fn.sig, lowerFn] at hsig; rw [hceq] at hsig; exact List.mem_append_left _ hsig

end LeanQbe.T.Wasm
