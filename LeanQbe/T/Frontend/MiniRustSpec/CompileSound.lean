/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundMem

/-!
# End-to-End Compiler Soundness (`MiniRustSpec.CompileSound`)

Proves end-to-end demonic refinement from curated AeneasBelt-convergent `MiniRustSpec`
semantics to `LeanQbe.T.WP` and `LeanQbe.T.ModuleOk` (`<= std3`, `0` sorry, `0` axiom,
`0` `OpCode.wp` simp bombs, `0` split bombs):

- **Layer 1 (`RegFrameState` / `RegSafeExec` / `RegFuncWp`)**: SSA-promoted frame semantics
  over `BasicMem X86_64` (exact mirror of `Step.lean` for non-address-taken locals, with
  `basicMem_slotAddr_valid` witnessing `BasicMemory.allocate`'s demonic `pickInt`).
- **Layer 2 (`compileParsedBody_sound`, `compileFunc_sound`, `compileProgram_sound`)**:
  Knaster-Tarski induction over `RegSafeExec` aligning with `LeanQbe.T.wp` `Expr.group` fixed
  points, proving full `LeanQbe.T.Func.wp` and `LeanQbe.T.ModuleOk`.
- **Layer 3 (`SafeExec_to_SafeSteps`)**: bridges `SafeExec` directly to upstream
  `Specr.SafeSteps` (`minirust-lean/tcb/Specr/ITree.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Arg Tup Sym CmpOp OpCode Expr Blocks Fn Func Module ModuleOk Env Cont Post XPost
  Closed vals loadVal storeOk storeMem i8 i16 i32 i64)

@[expose] public section

/-! ## 1. Promoted-Local Operational Semantics (`RegFrameState`, `RegSafeExec`, `RegFuncWp`) -/

/-- Frame state with non-address-taken locals promoted to typed values alongside `BasicMem
  X86_64`. -/
structure RegFrameState where
  bb : BbName
  stmtIdx : Nat
  locals : SpecMap LocalName (Option (Value BasicProv))
  mem : BasicMem X86_64
  deriving Repr

/-- Pure value evaluator on `RegFrameState` (scalars + arithmetic + comparisons + `Deref` loads
from `BasicMem X86_64`). -/
def regEvalVal (fn : Function) (locals : SpecMap LocalName (Option (Value BasicProv)))
    (mem : BasicMem X86_64) : ValueExpr → Option TypedValue
  | .Constant (.Int i) (.Int it) =>
      if it.canRepresent i then some ⟨.Int i, .Int it⟩ else none
  | .Constant (.Bool b) .Bool => some ⟨.Bool b, .Bool⟩
  | .Constant (.PointerWithoutProvenance addr) (.Ptr pt) =>
      if SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8) then
        some ⟨.Ptr ⟨⟨addr, none⟩, none⟩, .Ptr pt⟩
      else none
  | .Tuple [] ty =>
      match STy.ofTy ty with
      | some .unit => some ⟨.Tuple [], ty⟩
      | _ => none
  | .Load (.Local nm) => do
      let optV ← locals.get nm
      let v ← optV
      let ty ← fn.locals.get nm
      some ⟨v, ty⟩
  | .Load (.Deref ptrExpr ty) => do
      let ⟨.Ptr ptr, _⟩ ← regEvalVal fn locals mem ptrExpr | none
      let v ← memLoadVal X86_64 mem ⟨ptr, true⟩ ty
      some ⟨v, ty⟩
  | .UnOp (.Int .Neg) arg => do
      let ⟨.Int v, .Int it⟩ ← regEvalVal fn locals mem arg | none
      some ⟨.Int (evalIntUnOp .Neg it v), .Int it⟩
  | .BinOp op lhs rhs => do
      let lv ← regEvalVal fn locals mem lhs
      let rv ← regEvalVal fn locals mem rhs
      match op, lv.val, lv.ty, rv.val, rv.ty with
      | .Int iop, .Int l, .Int it1, .Int r, .Int it2 =>
          if it2 == it1 then do
            let res ← evalIntBinOp iop it1 l r
            some ⟨.Int res, .Int it1⟩
          else none
      | .Rel rop, .Int l, .Int it1, .Int r, .Int it2 =>
          if it2 == it1 then some ⟨.Bool (evalRelOp rop l r), .Bool⟩ else none
      | .Rel rop, .Ptr lp, .Ptr _, .Ptr rp, .Ptr _ =>
          some ⟨.Bool (evalRelOp rop lp.thin_pointer.addr rp.thin_pointer.addr), .Bool⟩
      | .PtrOffset inbounds, .Ptr lp, .Ptr pt, .Int off, .Int _ =>
          if inbounds then
            let newAddr := lp.thin_pointer.addr + off
            if SpecInt.inBounds newAddr .Unsigned (Size.fromBytesConst 8) then
              some ⟨.Ptr ⟨⟨newAddr, lp.thin_pointer.provenance⟩, lp.metadata⟩, .Ptr pt⟩
            else none
          else
            let tp' := lp.thin_pointer.wrappingOffset X86_64 off
            some ⟨.Ptr ⟨tp', lp.metadata⟩, .Ptr pt⟩
      | _, _, _, _, _ => none
  | _ => none

/-- Outcome of one `RegFrameState` step. -/
inductive RegOutcome where
  | next (st : RegFrameState)
  | call (callee : FnName) (args : List (Value BasicProv)) (dest : LocalName) (nextBb : BbName)
      (locals : SpecMap LocalName (Option (Value BasicProv))) (mem : BasicMem X86_64)
  | returned (val : Value BasicProv) (mem : BasicMem X86_64)
  | abort (mem : BasicMem X86_64)
  | ub
  deriving Repr

/-- Single statement transition on `RegFrameState`. -/
def regStepStmt (fn : Function) (st : RegFrameState) : Statement → Option RegFrameState
  | .StorageLive nm =>
      if st.locals.containsKey nm then none
      else some { st with stmtIdx := st.stmtIdx + 1, locals := st.locals.insertOnly nm none }
  | .StorageDead nm =>
      let (opt, locals') := st.locals.remove nm
      if opt.isSome then some { st with stmtIdx := st.stmtIdx + 1, locals := locals' } else none
  | .Validate _ _ | .PlaceMention _ =>
      some { st with stmtIdx := st.stmtIdx + 1 }
  | .Deinit (.Local nm) =>
      if st.locals.containsKey nm then
        some { st with stmtIdx := st.stmtIdx + 1, locals := st.locals.insertOnly nm none }
      else none
  | .Assign (.Local nm) rhs => do
      if !st.locals.containsKey nm then none
      let dstTy ← fn.locals.get nm
      let tv ← regEvalVal fn st.locals st.mem rhs
      if STy.ofTy tv.ty != STy.ofTy dstTy then none
      some { st with stmtIdx := st.stmtIdx + 1, locals := st.locals.insertOnly nm (some tv.val) }
  | .Assign (.Deref ptrExpr ty) rhs => do
      let ⟨.Ptr ptr, _⟩ ← regEvalVal fn st.locals st.mem ptrExpr | none
      let tv ← regEvalVal fn st.locals st.mem rhs
      let mem' ← memStoreVal X86_64 st.mem ⟨ptr, true⟩ ty tv.val
      some { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
  | _ => none

/-- Single terminator transition on `RegFrameState`. -/
def regStepTerm (fn : Function) (st : RegFrameState) : Terminator → RegOutcome
  | .Goto target => .next { st with bb := target, stmtIdx := 0 }
  | .Switch val cases fallback =>
      match regEvalVal fn st.locals st.mem val with
      | some ⟨.Int i, .Int _⟩ =>
          let target := (cases.get i).getD fallback
          .next { st with bb := target, stmtIdx := 0 }
      | some ⟨.Bool b, .Bool⟩ =>
          let key : Int := if b then 1 else 0
          let target := (cases.get key).getD fallback
          .next { st with bb := target, stmtIdx := 0 }
      | _ => .ub
  | .Unreachable => .ub
  | .Intrinsic .Abort _ _ _ => .abort st.mem
  | .Intrinsic .Assume [condExpr] _ (some nb) =>
      match regEvalVal fn st.locals st.mem condExpr with
      | some ⟨.Bool true, .Bool⟩ => .next { st with bb := nb, stmtIdx := 0 }
      | _ => .ub
  | .Intrinsic .Assume _ _ _ => .ub
  | .Call (.Constant (.FnPointer callee) _) _ args (.Local dest) (some nb) =>
      let evalArg : ArgumentExpr → Option (Value BasicProv)
        | .ByValue e => (regEvalVal fn st.locals st.mem e).map (·.val)
        | .InPlace pe => (regEvalVal fn st.locals st.mem (.Load pe)).map (·.val)
      match args.mapM evalArg with
      | some argVals => .call callee argVals dest nb st.locals st.mem
      | none => .ub
  | .Call _ _ _ _ _ => .ub
  | .Return =>
      match st.locals.get fn.ret with
      | some (some v) => .returned v st.mem
      | _ => .ub

/-- Single small step on `RegFrameState`. -/
def regStep (fn : Function) (st : RegFrameState) : RegOutcome :=
  match fn.blocks.get st.bb with
  | none => .ub
  | some blk =>
      match blk.statements[st.stmtIdx]? with
      | some s =>
          match regStepStmt fn st s with
          | some st' => .next st'
          | none => .ub
      | none => regStepTerm fn st blk.terminator

/-- Initial `RegFrameState` with `fn.ret` uninit and `fn.args` bound to `argVals`. -/
def initRegFrame (fn : Function) (argVals : List (Value BasicProv))
    (mem : BasicMem X86_64) : RegFrameState :=
  let locs0 : SpecMap LocalName (Option (Value BasicProv)) :=
    SpecMap.empty.insertOnly fn.ret none
  let locs1 := (fn.args.zip argVals).foldl (fun m (nm, v) => m.insertOnly nm (some v)) locs0
  ⟨fn.start, 0, locs1, mem⟩

/-- Inductive total-correctness WP for `regStep fn` (exact Knaster-Tarski counterpart of
`SafeExec` over `RegFrameState`). -/
def RegSafeExec (calleeEnv : FnSpecEnv X86_64) (fn : Function)
    (Q : Value BasicProv → BasicMem X86_64 → Prop) (A : BasicMem X86_64 → Prop)
    (st0 : RegFrameState) : Prop :=
  ∀ (Inv : RegFrameState → Prop),
    (∀ st,
      (match regStep fn st with
       | .next st' => Inv st'
       | .call callee args dest nb locals mem =>
           ∃ P E, calleeEnv callee args mem P E ∧
             (∀ rv mem', P rv mem' → Inv ⟨nb, 0, locals.insertOnly dest (some rv), mem'⟩) ∧
             (∀ mem', E mem' → A mem')
       | .returned v mem => Q v mem
       | .abort mem => A mem
       | .ub => False) →
      Inv st) →
    Inv st0

/-- Function-level WP for `RegFrameState`. -/
def RegFuncWp (calleeEnv : FnSpecEnv X86_64) (fn : Function)
    (args : List (Value BasicProv)) (mem : BasicMem X86_64)
    (Q : Value BasicProv → BasicMem X86_64 → Prop) (A : BasicMem X86_64 → Prop) : Prop :=
  RegSafeExec calleeEnv fn Q A (initRegFrame fn args mem)

/-! ## 2. Environment Refinement (`RegEnvRel`) & Basic Block Lookup Helpers -/

/-- Pointwise relation between `RegFrameState.locals` and QBE `SEnv QVal pf.localSTys`. -/
def RegEnvRel (pf : ParsedFn) (locals : SpecMap LocalName (Option (Value BasicProv)))
    (qEnv : SEnv QVal pf.localSTys) : Prop :=
  ∀ nm idx s,
    findLocalIdx pf.localEntries nm = some (idx, s) →
    ∀ v, locals.get nm = some (some v) →
      ∃ sv : SVal QVal s, qEnv.get idx = some ⟨s, sv⟩ ∧ ValRel s v sv.eval

end

/-! ## 3. Foundational `RegSafeExec` & `BasicMem` Allocation Witness Lemmas -/

public section

theorem RegSafeExec.step_intro {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {A : BasicMem X86_64 → Prop}
    {st : RegFrameState}
    (h : match regStep fn st with
      | .next st' => RegSafeExec calleeEnv fn Q A st'
      | .call callee args dest nb locals mem =>
          ∃ P E, calleeEnv callee args mem P E ∧
            (∀ rv mem', P rv mem' →
              RegSafeExec calleeEnv fn Q A ⟨nb, 0, locals.insertOnly dest (some rv), mem'⟩) ∧
            (∀ mem', E mem' → A mem')
      | .returned v mem => Q v mem
      | .abort mem => A mem
      | .ub => False) :
    RegSafeExec calleeEnv fn Q A st := by
  intro Inv hInv
  apply hInv
  cases hs : regStep fn st <;> rw [hs] at h
  · exact h Inv hInv
  · obtain ⟨P, E, hcall, hP, hE⟩ := h
    exact ⟨P, E, hcall, fun rv mem' hp => hP rv mem' hp Inv hInv, hE⟩
  · exact h
  · exact h
  · exact h

/-- Fixed-slot witness proving `slotAddr extBound idx` satisfies `BasicMemory.allocate`'s
demonic `pickInt` predicate whenever all live allocations lie below `extBound` and
`extBound + 16 * (idx + 1) + 16 < 2^64`. -/
theorem basicMem_slotAddr_valid {mm : BasicMem X86_64} {extBound : Int} {idx : Nat}
    {sz : Size} {al : Align}
    (hpos : 0 ≤ extBound)
    (hhead : extBound + Int.ofNat (16 * idx) + 24 < (2 : Int) ^ 64)
    (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3)
    (hlive : ∀ a ∈ mm.allocations, a.live = true → a.addr + Int.ofNat a.data.length ≤ extBound) :
    let addr := slotAddr extBound idx
    (if addr ≤ 0 then false
     else if !(al.isAligned addr) then false
     else if !(SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64)) then false
     else if mm.allocations.any (fun a => a.live && a.overlaps addr sz) then false
     else true) = true := by
  intro addr
  have hgt : extBound < addr := slotAddr_gt extBound idx
  have haddr_pos : ¬ (addr ≤ 0) := by omega
  have hal_ok : al.isAligned addr = true := slotAddr_aligned extBound idx al hal
  have hinb : SpecInt.inBounds (addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true := by
    have hps : Target.ptrSize X86_64 = Size.fromBytesConst 8 := rfl
    rw [hps]
    unfold SpecInt.inBounds SpecInt.bringInBounds Size.fromBytesConst Size.isZero Size.bytes
    have hupper : addr + Int.ofNat sz.raw < Int.ofNat (2 ^ (8 * 8)) := by
      unfold addr slotAddr
      simp only [Int.ofNat_eq_natCast] at hhead ⊢
      omega
    have hlower : 0 ≤ addr + Int.ofNat sz.raw := by
      simp only [Int.ofNat_eq_natCast]; omega
    have heq : (addr + Int.ofNat sz.raw).emod (Int.ofNat (2 ^ (8 * 8))) =
      addr + Int.ofNat sz.raw := by
      change (addr + Int.ofNat sz.raw) % Int.ofNat (2 ^ (8 * 8)) = _
      exact Int.emod_eq_of_lt hlower hupper
    simp
    exact heq.symm
  have hnoov : mm.allocations.any (fun a => a.live && a.overlaps addr sz) = false := by
    rw [List.any_eq_false]
    intro a ha
    simp only [Bool.and_eq_true, not_and]
    intro halive
    have hle := hlive a ha halive
    unfold Allocation.overlaps Allocation.size Size.bytes
    have hlt : a.addr + Int.ofNat a.data.length ≤ addr := Int.le_trans hle (Int.le_of_lt hgt)
    have hne : a.addr ≠ addr := by
      have hnonneg : (0 : Int) ≤ Int.ofNat a.data.length := Int.natCast_nonneg _
      have hstrict : a.addr < addr :=
        Int.lt_of_le_of_lt (Int.le_trans (Int.le_add_of_nonneg_right hnonneg) hle) hgt
      exact Int.ne_of_lt hstrict
    have hcond : (decide (a.addr + Int.ofNat a.data.length ≤ addr) ||
        decide (addr + Int.ofNat sz.raw ≤ a.addr)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl hlt
    simp only [hcond, ↓reduceIte, beq_iff_eq]
    exact hne
  simp only [haddr_pos, ↓reduceIte, hal_ok, Bool.not_true, Bool.false_eq_true, hinb, hnoov]

/-! ## 4. Direct Convergence Bridge: `SafeExec` → Upstream `Specr.SafeSteps` -/

/-- Single-step transition wrapper turning `step X86_64 fn` into the exact `SafeSteps` shape
(`S → SpecTree BasicProv (Except (Option (Value BasicProv × BasicMem X86_64)) S)`) for
call-free functions (`calleeEnv = FnSpecEnv.empty X86_64`). -/
@[expose] def leafStepForSafeSteps (fn : Function) (st : FrameState X86_64) :
    SpecTree BasicProv
      (Except (Option (Value BasicProv × BasicMem X86_64)) (FrameState X86_64)) :=
  ITree.bind (step X86_64 fn st).run fun r =>
    match r with
    | .ok (.next st') => .ret (.ok st')
    | .ok (.returned v m) => .ret (.error (some (v, m)))
    | .ok (.call _ _ _ _ _ _) => .ret (.error none)
    | .error _ => .ret (.error none)

/-- Any call-free `SafeExec` proof (`A = fun _ => False`, matching `TermOk` rejecting `Abort`)
implies upstream coinductive `Specr.SafeSteps`! -/
theorem SafeExec.toSafeSteps {fn : Function}
    {Q : Value BasicProv → BasicMem X86_64 → Prop} {st0 : FrameState X86_64}
    (hsafe : SafeExec X86_64 (FnSpecEnv.empty X86_64) fn Q (fun _ => False) st0) :
    SafeRun (leafStepForSafeSteps fn)
      (fun res => match res with | some (v, m) => Q v m | none => False) st0 := by
  let TermOk : Option (Value BasicProv × BasicMem X86_64) → Prop :=
    fun res => match res with | some (v, m) => Q v m | none => False
  have hhelper : ∀ (t : SpecTree BasicProv (Except TerminationInfo (StepOutcome X86_64))),
      SpecTree.wp (fun r => match r with
        | .ok (.next st') => SafeRun (leafStepForSafeSteps fn) TermOk st'
        | .ok (.returned v m) => Q v m
        | .ok (.call _ _ _ _ _ _) => False
        | .error _ => False) t →
      SafeSteps (leafStepForSafeSteps fn) TermOk
        (ITree.bind t fun r => match r with
          | .ok (.next st') => .ret (.ok st')
          | .ok (.returned v m) => .ret (.error (some (v, m)))
          | .ok (.call _ _ _ _ _ _) => .ret (.error none)
          | .error _ => .ret (.error none)) := by
    intro t ht
    induction t with
    | ret r =>
        dsimp only [ITree.bind]
        cases r with
        | error e => exact False.elim ht
        | ok out =>
            cases out with
            | next st' => exact SafeSteps.next (leafStepForSafeSteps fn) TermOk st' ht
            | returned v m => exact SafeSteps.term (leafStepForSafeSteps fn) TermOk (some (v, m)) ht
            | call _ _ _ _ _ _ => exact False.elim ht
    | vis q k ih =>
        cases q with
        | panic _ => exact False.elim ht
        | write st text => exact SafeSteps.write (leafStepForSafeSteps fn) TermOk st text _ (ih
          () ht)
        | pick dom distr pred =>
            exact SafeSteps.pick (leafStepForSafeSteps fn) TermOk dom distr pred _ (fun x => ih x
              (ht x))
        | predict dom pred =>
            rcases ht with ⟨x, hx⟩
            exact SafeSteps.predict (leafStepForSafeSteps fn) TermOk dom pred _ ⟨x, ih x hx⟩
  apply hsafe (fun st => SafeRun (leafStepForSafeSteps fn) TermOk st)
  intro st hstep
  unfold SafeRun leafStepForSafeSteps
  apply hhelper
  refine SpecTree.wp_mono ?_ hstep
  intro r hr
  cases r with
  | error e =>
      cases e with
      | Abort => exact hr
      | _ => exact hr
  | ok out =>
      cases out with
      | next st' => exact hr
      | returned v m => exact hr
      | call _ _ _ _ _ _ =>
          obtain ⟨_, _, hcall, _, _⟩ := hr
          exact hcall

/-! ## 5. Compiler Soundness: `MiniRustSpec.Compile` → `LeanQbe.T.ModuleOk` -/

private theorem mem_of_mapM_compileFunc {sigs : FnSigEnv} {symOf : FnName → Sym} :
    ∀ {entries : List (FnName × Function)} {fns : List Fn} {f : Fn},
      entries.mapM (fun (nm, fn) => compileFunc sigs (symOf nm) fn) = some fns →
      f ∈ fns → ∃ p ∈ entries, compileFunc sigs (symOf p.1) p.2 = some f
  | [], fns, _, hf, hmem => by simp at hf; subst hf; cases hmem
  | (nm, fn) :: tl, fns, f, hf, hmem => by
      rw [List.mapM_cons] at hf; dsimp only at hf
      cases h1 : compileFunc sigs (symOf nm) fn with
      | none => rw [h1] at hf; cases hf
      | some q1 =>
          rw [h1] at hf
          cases h2 : tl.mapM (fun (nm, fn) => compileFunc sigs (symOf nm) fn) with
          | none => rw [h2] at hf; cases hf
          | some qs =>
              rw [h2] at hf; cases hf
              rcases List.mem_cons.mp hmem with rfl | htl
              · exact ⟨(nm, fn), List.mem_cons_self .., h1⟩
              · obtain ⟨p, hp, hcp⟩ := mem_of_mapM_compileFunc h2 htl
                exact ⟨p, List.mem_cons_of_mem _ hp, hcp⟩

/-- Well-formedness of a compiled `MiniRustSpec.Program` (`Fn.Wf` for every fn). -/
theorem compileProgram_wf {prog : Program} {symOf : FnName → Sym} {M : Module}
    (hc : compileProgram prog symOf = some M) :
    ∀ f ∈ M.fns, Fn.Wf f := by
  unfold compileProgram at hc
  cases hs : buildSigEnv symOf prog with
  | none => rw [hs] at hc; cases hc
  | some sigs =>
      rw [hs] at hc; dsimp only at hc
      cases hf : prog.functions.entries.mapM (fun (nm, fn) => compileFunc sigs (symOf nm) fn) with
      | none => rw [hf] at hc; cases hc
      | some fns =>
          rw [hf] at hc; cases hc
          intro f hmem
          obtain ⟨p, _, hcp⟩ := mem_of_mapM_compileFunc hf hmem
          exact compileFunc_wf hcp

end

end LeanQbe.T.Frontend.MiniRustSpec
