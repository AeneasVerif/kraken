/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRust.CompileSoundOps

/-!
# End-to-End Demonic Refinement & Verified Examples (`MiniRust.CompileSound`)

Proves end-to-end demonic refinement from AeneasBelt-compatible MiniRust (`MrWp`) to
`LeanQbe.T.WP` and `LeanQbe.T.ModuleOk` (`<= std3`, `0` sorry, `0` warnings):

- **`compileFunc_sound` & `compileProgram_sound`**: if a MiniRust function (or acyclic
  callees-first program) is UB-free under `MrWp` with postcondition `Q` and abort
  postcondition `A`, then the compiled `LeanQbe.T.Fn` / `LeanQbe.T.Module` satisfies
  `LeanQbe.T.Func.wp` / `LeanQbe.T.ModuleOk` with `Q` and `X` at `"mr_abort"`.
- **Verified End-to-End Examples**: `mrCheckedAdd` (checked `u64` addition with `abort` on
  overflow) and `mrSumArray` (basic-block loop summing `n` `u64` words via pointer `deref`
  loads and `ptrAdd`), with `#guard_msgs in #print axioms` strictly `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRust

open LeanQbe.T (Ty Arg Tup TRel Sym CmpOp OpCode Expr Blocks Fn Func Module ModuleOk Env
  Cont Post XPost Closed vals loadVal storeOk storeMem toBits ofBits i8 i16 i32 i64)

public section

/-! ## 5. Statement, Terminator, Function & Program Refinement (`compileFunc_sound`) -/

private theorem hasType_implies_sty {mv : MrVal} {ty : MrType} {s1 s2 : STy}
    {q : Tup QVal s1.flatTys}
    (ht : mv.hasType ty = true) (hs : STy.ofMrType ty = some s2) (hv : ValRel s1 mv q) :
    s1 = s2 := by
  cases mv <;> cases ty <;> simp only [MrVal.hasType, STy.ofMrType] at ht hs
  all_goals try cases ht
  all_goals try cases hs
  · rename_i it1 _ it2
    have heq : it1 = it2 := beq_iff_eq.mp ht
    subst heq
    cases s1 <;> try exact hv.elim
    obtain ⟨rfl, _⟩ := hv; rfl
  · cases s1 <;> simp only [ValRel] at hv <;> first | rfl | exact hv.elim
  · cases s1 <;> simp only [ValRel] at hv <;> first | rfl | exact hv.elim
  · rename_i fs
    cases fs with
    | nil => cases hs; cases s1 <;> simp only [ValRel] at hv <;> first | rfl | exact hv.elim
    | cons _ _ => cases ht

private theorem parseScalarTys_getElem? :
    ∀ {mrTys : List MrType} {sTys : List STy},
      parseScalarTys mrTys = some sTys →
      ∀ (i : Nat) {ty : MrType}, mrTys[i]? = some ty →
      ∃ s, sTys[i]? = some s ∧ STy.ofMrType ty = some s
  | [], _, hp, _, _, hget => by simp at hget
  | t :: ts, sTys, hp, i, ty, hget => by
      unfold parseScalarTys at hp
      cases h1 : STy.ofMrType t with
      | none => rw [h1] at hp; cases hp
      | some s =>
          rw [h1] at hp; dsimp only [Option.bind] at hp
          cases h2 : parseScalarTys ts with
          | none => rw [h2] at hp; cases hp
          | some rs =>
              rw [h2] at hp; cases hp
              cases i with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                  subst hget
                  exact ⟨s, rfl, h1⟩
              | succ k => exact parseScalarTys_getElem? h2 k hget

private theorem compileStmt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mrTys : List MrType} {locals : List STy}
    {st st' : MrFrameState} {qEnv : SEnv QVal locals} {km : Mem 64}
    (hp : parseScalarTys mrTys = some locals)
    (henv : EnvRel locals st.locals qEnv) (hmem : MemRel st.mem km)
    (s : Stmt) (hstep : stepStmt TargetSpec.x64 mrTys st s = .ret st')
    {k : SEnv QVal locals → Expr QVal Cont rs}
    (hk : ∀ qEnv' km', EnvRel locals st'.locals qEnv' → MemRel st'.mem km' →
      LeanQbe.T.wp Γ Q X (k qEnv') km') :
    LeanQbe.T.wp Γ Q X (compileStmt qEnv s k) km := by
  cases s with
  | nop =>
      cases hstep
      exact hk qEnv km henv hmem
  | storageLive id =>
      dsimp only [stepStmt] at hstep
      split at hstep
      · cases hstep
        exact hk qEnv km (envRel_set_nonval id .uninit (Or.inr rfl) henv) hmem
      · cases hstep
  | storageDead id =>
      dsimp only [stepStmt] at hstep
      split at hstep
      · cases hstep
        exact hk qEnv km (envRel_set_nonval id .dead (Or.inl rfl) henv) hmem
      · cases hstep
  | deinit dst =>
      cases dst with
      | «local» id =>
          dsimp only [stepStmt] at hstep
          split at hstep
          · cases hstep
            exact hk qEnv km (envRel_set_nonval id .uninit (Or.inr rfl) henv) hmem
          · cases hstep
      | _ => cases hstep
  | assign dst rhs =>
      dsimp only [stepStmt] at hstep
      cases hrhs : evalValue TargetSpec.x64 st.locals st.mem rhs with
      | none => rw [hrhs] at hstep; cases hstep
      | some v =>
          rw [hrhs] at hstep; dsimp only at hstep
          cases dst with
          | «local» id =>
              dsimp only at hstep
              cases hg : getLocal st.locals id with
              | none => rw [hg] at hstep; cases hstep
              | some sl =>
                  rw [hg] at hstep
                  cases sl with
                  | dead => cases hstep
                  | uninit | val _ =>
                      cases hty : mrTys[id]? with
                      | none => rw [hty] at hstep; cases hstep
                      | some ty =>
                          rw [hty] at hstep; dsimp only at hstep
                          split at hstep
                          · next hht =>
                              cases hstep
                              obtain ⟨sLoc, hloc, hsty⟩ := parseScalarTys_getElem? hp id hty
                              have hnt : ∀ xs, v ≠ .tuple xs := fun xs heq => by
                                subst heq; cases ty <;> cases hht
                              exact compileValue_wp henv hmem rhs hrhs hnt fun sVal sv hv => by
                                have hseq : sVal = sLoc := hasType_implies_sty hht hsty hv
                                subst hseq
                                exact hk (SEnv.set qEnv id sVal sv) km
                                  (envRel_set_val id henv hloc hv) hmem
                          · cases hstep
          | deref ptrExpr ty =>
              dsimp only at hstep
              cases hptr : evalValue TargetSpec.x64 st.locals st.mem ptrExpr with
              | none => rw [hptr] at hstep; cases hstep
              | some pv =>
                  rw [hptr] at hstep
                  cases pv with
                  | ptr a =>
                      dsimp only at hstep
                      cases hst : storeMrVal TargetSpec.x64 st.mem ty a v with
                      | none => rw [hst] at hstep; cases hstep
                      | some mem' =>
                          rw [hst] at hstep; dsimp only at hstep; cases hstep
                          dsimp only [compileStmt]
                          cases hs : STy.ofMrType ty with
                          | none =>
                              cases ty with
                              | tuple fs =>
                                  cases fs <;> cases v <;> simp [STy.ofMrType, storeMrVal] at hs hst
                              | _ => cases v <;> simp [STy.ofMrType, storeMrVal] at hs hst
                          | some expected =>
                              have hnt : ∀ xs, v ≠ .tuple xs := fun xs heq => by
                                subst heq; cases ty with
                                | tuple fs => cases fs <;> cases hst
                                | _ => cases hst
                              exact compileValue_wp henv hmem rhs hrhs hnt fun actual sv hv => by
                                have heq : actual = expected := valRel_of_evalValue_scalar hv hs hst
                                subst heq
                                simp only [↓reduceDIte]
                                exact compileValue_wp henv hmem ptrExpr hptr (fun _ h => by cases h)
                                  fun _ psv hpv => by
                                    cases psv <;> try exact hpv.elim
                                    rename_i qa
                                    have hqa : qa.val = a := hpv
                                    exact emitStoreScalar_wp hmem hs hv (hqa.symm ▸ hst)
                                      (fun km' hmem' => hk qEnv km' henv hmem')
                  | _ => cases hstep
          | field base idx ty =>
              dsimp only at hstep
              cases ha : evalPlaceAddr TargetSpec.x64 st.locals st.mem (.field base idx ty) with
              | none => rw [ha] at hstep; cases hstep
              | some a =>
                  rw [ha] at hstep; dsimp only at hstep
                  cases hst : storeMrVal TargetSpec.x64 st.mem ty a v with
                  | none => rw [hst] at hstep; cases hstep
                  | some mem' =>
                      rw [hst] at hstep; dsimp only at hstep; cases hstep
                      dsimp only [compileStmt]
                      cases hs : STy.ofMrType ty with
                      | none =>
                          cases ty with
                          | tuple fs =>
                                  cases fs <;> cases v <;> simp [STy.ofMrType, storeMrVal] at hs hst
                          | _ => cases v <;> simp [STy.ofMrType, storeMrVal] at hs hst
                      | some expected =>
                          have hnt : ∀ xs, v ≠ .tuple xs := fun xs heq => by
                            subst heq; cases ty with
                            | tuple fs => cases fs <;> cases hst
                            | _ => cases hst
                          exact compileValue_wp henv hmem rhs hrhs hnt fun actual sv hv => by
                            have heq : actual = expected := valRel_of_evalValue_scalar hv hs hst
                            subst heq
                            simp only [↓reduceDIte]
                            exact compilePlaceAddr_wp henv hmem (.field base idx ty) ha
                              fun qa hqa =>
                                emitStoreScalar_wp hmem hs hv (hqa.symm ▸ hst)
                                  (fun km' hmem' => hk qEnv km' henv hmem')
          | index base idxExpr elemTy =>
              dsimp only at hstep
              cases ha : evalPlaceAddr TargetSpec.x64 st.locals st.mem
                  (.index base idxExpr elemTy) with
              | none => rw [ha] at hstep; cases hstep
              | some a =>
                  rw [ha] at hstep; dsimp only at hstep
                  cases hst : storeMrVal TargetSpec.x64 st.mem elemTy a v with
                  | none => rw [hst] at hstep; cases hstep
                  | some mem' =>
                      rw [hst] at hstep; dsimp only at hstep; cases hstep
                      dsimp only [compileStmt]
                      cases hs : STy.ofMrType elemTy with
                      | none =>
                          cases elemTy with
                          | tuple fs =>
                                  cases fs <;> cases v <;> simp [STy.ofMrType, storeMrVal] at hs hst
                          | _ => cases v <;> simp [STy.ofMrType, storeMrVal] at hs hst
                      | some expected =>
                          have hnt : ∀ xs, v ≠ .tuple xs := fun xs heq => by
                            subst heq; cases elemTy with
                            | tuple fs => cases fs <;> cases hst
                            | _ => cases hst
                          exact compileValue_wp henv hmem rhs hrhs hnt fun actual sv hv => by
                            have heq : actual = expected := valRel_of_evalValue_scalar hv hs hst
                            subst heq
                            simp only [↓reduceDIte]
                            exact compilePlaceAddr_wp henv hmem (.index base idxExpr elemTy) ha
                              fun qa hqa =>
                                emitStoreScalar_wp hmem hs hv (hqa.symm ▸ hst)
                                  (fun km' hmem' => hk qEnv km' henv hmem')

private theorem compileSwitchTargets_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {numBlocks : Nat}
    {Js : Tup Cont (List.replicate numBlocks (flatTysList locals))}
    {qEnv : SEnv QVal locals} {km : Mem 64}
    {it : IntType} {v : BitVec it.bits} {d : Arg QVal it.toQbeTy} (hd : d.val = v) :
    ∀ (targets : List (BitVec it.bits × BbId)) (otherwise : BbId),
      LeanQbe.T.wp Γ Q X (jumpBlock Js (lookupSwitchTarget v targets otherwise) qEnv) km →
      LeanQbe.T.wp Γ Q X (compileSwitchTargets Js qEnv it d targets otherwise) km
  | [], otherwise, h => h
  | (pat, tgt) :: rest, otherwise, h => by
      dsimp only [compileSwitchTargets, lookupSwitchTarget] at h ⊢
      simp only [letOp2, LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.op2, LeanQbe.T.vals,
        LeanQbe.T.OpCode.wp, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits]
      constructor
      · intro heq
        have hvb : (v == pat) = true := by
          have : d.val = pat := of_decide_eq_true heq
          exact beq_iff_eq.mpr (hd.symm.trans this)
        simp only [hvb, ↓reduceIte] at h
        exact h
      · intro hne
        have hvb : (v == pat) = false := by
          have : d.val ≠ pat := of_decide_eq_false hne
          exact beq_false_of_ne (fun e => this (hd.trans e))
        simp only [hvb, Bool.false_eq_true, ↓reduceIte] at h
        exact compileSwitchTargets_wp hd rest otherwise h

private theorem compileArgList_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
    {mm : MrMem} {km : Mem 64}
    (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km) :
    ∀ (paramTys : List STy) (argExprs : List ValueExpr) {mrArgs : List MrVal}
      {k : Tup (Arg QVal) (flatTysList paramTys) → Expr QVal Cont rs},
      evalValueList TargetSpec.x64 mrEnv mm argExprs = some mrArgs →
      (mrArgs.length = paramTys.length ∧
        ∀ i (h1 : i < mrArgs.length) (h2 : i < paramTys.length),
          mrArgs[i].hasType paramTys[i].toMrType = true) →
      (∀ argTup, ValsRel paramTys mrArgs (vals argTup) → LeanQbe.T.wp Γ Q X (k argTup) km) →
      LeanQbe.T.wp Γ Q X (compileArgList qEnv paramTys argExprs k) km
  | [], [], _, _, heval, _, hk => by
      rw [evalValueList] at heval; cases heval
      exact hk () trivial
  | [], _ :: _, _, _, heval, ⟨hlen, _⟩, _ => by
      rw [evalValueList] at heval
      cases h1 : evalValue TargetSpec.x64 mrEnv mm _ <;> rw [h1] at heval
      · cases heval
      · cases h2 : evalValueList TargetSpec.x64 mrEnv mm _ <;> rw [h2] at heval
        · cases heval
        · cases heval; simp at hlen
  | _ :: _, [], _, _, heval, ⟨hlen, _⟩, _ => by
      rw [evalValueList] at heval; cases heval; simp at hlen
  | s :: rest, e :: es, _, k, heval, ⟨hlen, hall⟩, hk => by
      rw [evalValueList] at heval
      cases h1 : evalValue TargetSpec.x64 mrEnv mm e with
      | none => rw [h1] at heval; cases heval
      | some v =>
          rw [h1] at heval; dsimp only [Option.bind] at heval
          cases h2 : evalValueList TargetSpec.x64 mrEnv mm es with
          | none => rw [h2] at heval; cases heval
          | some vs =>
              rw [h2] at heval; cases heval
              have h0 : v.hasType s.toMrType = true := hall 0 (by simp) (by simp)
              have hnt : ∀ xs, v ≠ .tuple xs := fun xs heq => by
                subst heq; cases s <;> cases h0
              have hsOf : STy.ofMrType s.toMrType = some s := by cases s <;> rfl
              dsimp only [compileArgList]
              exact compileValue_wp henv hmem e h1 hnt fun s' sv hv => by
                have hseq : s' = s := hasType_implies_sty h0 hsOf hv
                subst hseq
                simp only [↓reduceDIte]
                exact compileArgList_wp henv hmem rest es h2
                  ⟨by simpa using hlen,
                    fun i h1' h2' => hall (i + 1) (by simpa using h1') (by simpa using h2')⟩
                  fun tl htl => by
                    apply hk (tupAppend sv.toTup tl)
                    dsimp only [ValsRel]
                    rw [tupAppend_vals, tupSplit_tupAppend]
                    exact ⟨hv, htl⟩

/-- Contract refinement connecting MiniRust callee environment `calleeEnv` to `LeanQbe.T.Env` `Γ`
for every signature in `sigs`. -/
@[expose] def EnvCalleeOk (sigs : List CompiledSig) (calleeEnv : MrFnEnv) (Γ : Env) : Prop :=
  ∀ (name : FnName) (args : List MrVal) (mm : MrMem)
    (P : MrVal → MrMem → Prop) (E : MrMem → Prop),
    calleeEnv name args mm P E →
    ∃ (paramTys : List STy) (retTy : STy),
      lookupSig sigs name = some (paramTys, retTy) ∧
      args.length = paramTys.length ∧
      (∀ i (h1 : i < args.length) (h2 : i < paramTys.length),
        args[i].hasType paramTys[i].toMrType = true) ∧
      (∀ (qArgs : Tup QVal (flatTysList paramTys)) (km : Mem 64),
        ValsRel paramTys args qArgs →
        MemRel mm km →
        Γ name (flatTysList paramTys) retTy.flatTys qArgs km
          (fun rv km' => ∃ mv mm', ValRel retTy mv rv ∧ MemRel mm' km' ∧ P mv mm')
          (fun sym cs _ km' => sym = mrAbortSym ∧ cs = [] ∧ ∃ mm', MemRel mm' km' ∧ E mm'))

/-- Helper: extract the `k`-th block continuation from `Closed` on `compileBlocks`. -/
private theorem closed_compileBlocks_get {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {numBlocks : Nat}
    {sigs : List CompiledSig} {retTy : STy} {hret : retTy.flatTys = rs} {retLocal : LocalId}
    {JsAll : Tup Cont (List.replicate numBlocks (flatTysList locals))} :
    ∀ (blks : List BasicBlock) (Js : Tup Cont (List.replicate blks.length (flatTysList locals))),
      Closed Γ Q X (compileBlocks sigs retTy hret retLocal JsAll blks) Js →
      ∀ (idx : BbId) (blk : BasicBlock),
        blks[idx]? = some blk →
        ∃ (j : Cont (flatTysList locals)),
          lookupRepLabel blks.length Js idx = some j ∧
          ∀ (xs : Tup QVal (flatTysList locals)) (km : Mem 64),
            LeanQbe.T.wp Γ Q X
              (compileBlockFrom sigs retTy hret retLocal JsAll (SEnv.unpack locals xs)
                blk.stmts blk.term) km →
            j xs km
  | [], (), _, _, _, h => by simp at h
  | blk0 :: rest, (j0, js), hc, 0, blk, h => by
      dsimp only [compileBlocks, Closed] at hc
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨j0, rfl, hc.1⟩
  | _ :: rest, (_, js), hc, idx + 1, blk, h => by
      dsimp only [compileBlocks, Closed] at hc
      exact closed_compileBlocks_get rest js hc.2 idx blk h

/-- **Core End-to-End Demonic Refinement Theorem (`compileParsedBody_sound`, `<= std3`).**
If `pf.func` is UB-free under `MrWp TargetSpec.x64 calleeEnv` with return postcondition `Q`
and abort postcondition `A`, and `calleeEnv` refines `Γ` on `sigs`, then the compiled
`LeanQbe.T.Func` satisfies `LeanQbe.T.Func.wp Γ` with `Q'` and `X`! -/
theorem compileParsedBody_sound {sigs : List CompiledSig} {calleeEnv : MrFnEnv} {Γ : Env}
    {pf : ParsedFunc}
    (hparse : parseFunc pf.func = some pf)
    (hcallees : EnvCalleeOk sigs calleeEnv Γ)
    {args : List MrVal} {xs : Tup QVal (flatTysList pf.argTys)}
    {mm : MrMem} {km : Mem 64}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {Q' : Post pf.retTy.flatTys} {X : XPost}
    (hargs : ValsRel pf.argTys args xs)
    (hmem : MemRel mm km)
    (hwp : MrWp TargetSpec.x64 calleeEnv pf.func args mm Q A)
    (hQ : ∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' rv km')
    (hX : ∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km') :
    LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf) xs km Q' X := by
  have hpScalars : parseScalarTys pf.func.locals = some pf.localTys ∧
      pf.localTys[pf.func.retLocal]? = some pf.retTy := by
    have hp := hparse
    rcases pf with ⟨f, localTys, argTys, retTy⟩
    dsimp only at hp ⊢
    unfold parseFunc at hp
    cases h1 : parseScalarTys f.locals with
    | none => rw [h1] at hp; cases hp
    | some lt =>
        rw [h1] at hp; dsimp only [Option.bind] at hp
        cases h2 : lt[f.retLocal]? with
        | none => rw [h2] at hp; cases hp
        | some rt =>
            rw [h2] at hp; dsimp only [Option.bind] at hp
            cases h3 : lookupArgTys lt f.args with
            | none => rw [h3] at hp; cases hp
            | some atys =>
                rw [h3] at hp; dsimp only [Option.bind] at hp
                split at hp
                · simp only [Option.some.injEq, ParsedFunc.mk.injEq] at hp
                  obtain ⟨_, rfl, rfl, rfl⟩ := hp
                  exact ⟨rfl, h2⟩
                · cases hp
  unfold LeanQbe.T.Func.wp compileParsedBody
  dsimp only [LeanQbe.T.wp]
  intro Js hClosed
  -- Define the block-suffix WP invariant on MiniRust frame states
  let Inv (st : MrFrameState) : Prop :=
    ∃ (blk : BasicBlock),
      pf.func.blocks[st.bb]? = some blk ∧
      st.stmtIdx ≤ blk.stmts.length ∧
      ∀ (qEnv : SEnv QVal pf.localTys) (km' : Mem 64),
        EnvRel pf.localTys st.locals qEnv →
        MemRel st.mem km' →
        LeanQbe.T.wp Γ Q' X
          (compileBlockFrom sigs pf.retTy rfl pf.func.retLocal Js qEnv
            (blk.stmts.drop st.stmtIdx) blk.term) km'
  have hJumpInv : ∀ (target : BbId) (mrLocs : MrLocalEnv) (mm' : MrMem)
      (qEnv : SEnv QVal pf.localTys) (km' : Mem 64),
      Inv ⟨target, 0, mrLocs, mm'⟩ →
      EnvRel pf.localTys mrLocs qEnv →
      MemRel mm' km' →
      LeanQbe.T.wp Γ Q' X (jumpBlock Js target qEnv) km' := by
    intro target mrLocs mm' qEnv km' ⟨tblk, htb, _, hwpBlk⟩ henv hmem'
    dsimp only [jumpBlock]
    obtain ⟨j, hj, hcl⟩ := closed_compileBlocks_get pf.func.blocks Js hClosed target tblk htb
    rw [hj]
    dsimp only [LeanQbe.T.wp]
    apply hcl (vals (SEnv.pack qEnv)) km'
    have henv2 : EnvRel pf.localTys mrLocs (SEnv.unpack pf.localTys (vals (SEnv.pack qEnv))) :=
      envRel_of_pack_eq (sEnv_pack_unpack pf.localTys _).symm henv
    exact hwpBlk _ km' henv2 hmem'
  have hInv : Inv (initFrame pf.func args mm) := by
    apply hwp Inv
    intro st hstep
    unfold step at hstep
    cases hblk : pf.func.blocks[st.bb]? with
    | none => rw [hblk] at hstep; exact False.elim hstep
    | some blk =>
        rw [hblk] at hstep
        dsimp only at hstep
        cases hs : blk.stmts[st.stmtIdx]? with
        | some stmt =>
            rw [hs] at hstep
            dsimp only at hstep
            have hlt : st.stmtIdx < blk.stmts.length := (List.getElem?_eq_some_iff.mp hs).1
            refine ⟨blk, hblk, Nat.le_of_lt hlt, fun qEnv km' henv hmem' => ?_⟩
            have hdrop : blk.stmts.drop st.stmtIdx = stmt :: blk.stmts.drop (st.stmtIdx + 1) := by
              rw [List.drop_eq_getElem_cons hlt]
              congr 1
              exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hs)
            rw [hdrop]
            dsimp only [compileBlockFrom]
            cases hst : stepStmt TargetSpec.x64 pf.func.locals st stmt with
            | ret st' =>
                rw [hst] at hstep
                dsimp only [MrITree.bind, MrITree.wp] at hstep
                have hbb' : st'.bb = st.bb ∧ st'.stmtIdx = st.stmtIdx + 1 := by
                  cases stmt with
                  | nop => cases hst; exact ⟨rfl, rfl⟩
                  | storageLive _ =>
                      dsimp only [stepStmt] at hst
                      split at hst <;> (try cases hst); exact ⟨rfl, rfl⟩
                  | storageDead _ =>
                      dsimp only [stepStmt] at hst
                      split at hst <;> (try cases hst); exact ⟨rfl, rfl⟩
                  | deinit d =>
                      cases d <;> (try cases hst)
                      dsimp only [stepStmt] at hst
                      split at hst <;> (try cases hst); exact ⟨rfl, rfl⟩
                  | assign d rhs =>
                      dsimp only [stepStmt] at hst
                      cases h1 : evalValue TargetSpec.x64 st.locals st.mem rhs <;>
                        (rw [h1] at hst; dsimp only at hst)
                      · cases hst
                      · cases d with
                        | «local» id =>
                            dsimp only at hst
                            cases h2 : getLocal st.locals id <;> rw [h2] at hst
                            · cases hst
                            · rename_i sl; cases sl <;> try cases hst
                              all_goals
                                cases h3 : pf.func.locals[id]? <;>
                                  (rw [h3] at hst; dsimp only at hst)
                                · cases hst
                                · split at hst <;> (try cases hst); exact ⟨rfl, rfl⟩
                        | deref ptrExpr ty =>
                            dsimp only at hst
                            cases h2 : evalValue TargetSpec.x64 st.locals st.mem ptrExpr <;>
                              rw [h2] at hst
                            · cases hst
                            · rename_i pv; cases pv <;> try cases hst
                              dsimp only at hst
                              cases h3 : storeMrVal TargetSpec.x64 st.mem ty _ _ <;>
                                (rw [h3] at hst; dsimp only at hst)
                              · cases hst
                              · cases hst; exact ⟨rfl, rfl⟩
                        | field base idx ty =>
                            dsimp only at hst
                            cases h2 : evalPlaceAddr TargetSpec.x64 st.locals st.mem
                                (.field base idx ty) <;> (rw [h2] at hst; dsimp only at hst)
                            · cases hst
                            · cases h3 : storeMrVal TargetSpec.x64 st.mem ty _ _ <;>
                                (rw [h3] at hst; dsimp only at hst)
                              · cases hst
                              · cases hst; exact ⟨rfl, rfl⟩
                        | index base idxExpr elemTy =>
                            dsimp only at hst
                            cases h2 : evalPlaceAddr TargetSpec.x64 st.locals st.mem
                                (.index base idxExpr elemTy) <;> (rw [h2] at hst; dsimp only at hst)
                            · cases hst
                            · cases h3 : storeMrVal TargetSpec.x64 st.mem elemTy _ _ <;>
                                (rw [h3] at hst; dsimp only at hst)
                              · cases hst
                              · cases hst; exact ⟨rfl, rfl⟩
                obtain ⟨blk', hblk', _, hwp'⟩ := hstep
                have hblkEq : blk' = blk := by
                  rw [hbb'.1, hblk] at hblk'; exact Option.some.inj hblk'.symm
                subst hblkEq
                exact compileStmt_wp hpScalars.1 henv hmem' stmt hst fun qEnv' km'' henv' hmem'' =>
                  hbb'.2 ▸ hwp' qEnv' km'' henv' hmem''
            | tau _ =>
                cases stmt <;> (try cases hst)
                all_goals (unfold stepStmt at hst; repeat (first | split at hst | cases hst))
            | vis e _ =>
                rw [hst] at hstep
                cases e with
                | ub => exact False.elim hstep
                | abort | demonic _ | angelic _ =>
                    cases stmt <;> (try cases hst)
                    all_goals (unfold stepStmt at hst; repeat (first | split at hst | cases hst))
        | none =>
            rw [hs] at hstep
            dsimp only at hstep
            split at hstep
            · next hlenBeq =>
                have hlenEq : st.stmtIdx = blk.stmts.length := beq_iff_eq.mp hlenBeq
                refine ⟨blk, hblk, Nat.le_of_eq hlenEq, fun qEnv km' henv hmem' => ?_⟩
                rw [hlenEq, List.drop_length]
                dsimp only [compileBlockFrom]
                cases hterm : blk.term with
                | goto target =>
                    rw [hterm] at hstep
                    dsimp only [stepTerm, MrITree.wp] at hstep
                    exact hJumpInv target st.locals st.mem qEnv km' hstep henv hmem'
                | switchInt discr it targets otherwise =>
                    rw [hterm] at hstep
                    dsimp only [stepTerm] at hstep
                    cases hd : evalValue TargetSpec.x64 st.locals st.mem discr with
                    | none => rw [hd] at hstep; exact False.elim hstep
                    | some dv =>
                        rw [hd] at hstep
                        cases dv <;> try exact False.elim hstep
                        rename_i it' v
                        dsimp only at hstep
                        split at hstep
                        · next heq =>
                            subst heq
                            dsimp only [MrITree.wp] at hstep
                            dsimp only [compileTerm]
                            exact compileValue_wp henv hmem' discr hd (fun _ h => by cases h)
                              fun s sv hv => by
                                cases sv <;> try exact hv.elim
                                obtain ⟨rfl, hqv⟩ := hv
                                dsimp only [SVal.eval, SVal.toTup, vals] at hqv
                                simp only [↓reduceDIte]
                                apply compileSwitchTargets_wp hqv targets otherwise
                                exact hJumpInv _ st.locals st.mem qEnv km' hstep henv hmem'
                        · exact False.elim hstep
                | call callee argExprs dest nextBb =>
                    rw [hterm] at hstep
                    dsimp only [stepTerm] at hstep
                    split at hstep
                    · next hdestLt =>
                        cases hargsEval :
                            evalValueList TargetSpec.x64 st.locals st.mem argExprs with
                        | none => rw [hargsEval] at hstep; exact False.elim hstep
                        | some mrArgs =>
                            rw [hargsEval] at hstep
                            dsimp only [MrITree.wp] at hstep
                            obtain ⟨P, E, hcall, hP, hE⟩ := hstep
                            obtain ⟨paramTys, calleeRetTy, hlook, hlenA, htyA, hΓ⟩ :=
                              hcallees callee mrArgs st.mem P E hcall
                            dsimp only [compileTerm]
                            rw [hlook]
                            exact compileArgList_wp henv hmem' paramTys argExprs hargsEval
                              ⟨hlenA, htyA⟩ fun argTup hvalArgs => by
                                dsimp only [LeanQbe.T.wp]
                                refine ⟨
                                  fun rv km'' =>
                                    ∃ mv mm'',
                                      ValRel calleeRetTy mv rv ∧ MemRel mm'' km'' ∧ P mv mm'',
                                  fun sym cs _ km'' =>
                                    sym = mrAbortSym ∧ cs = [] ∧ ∃ mm'', MemRel mm'' km'' ∧ E mm'',
                                  hΓ (vals argTup) km' hvalArgs hmem',
                                  fun rv km'' ⟨mv, mm'', hrv, hmem'', hp⟩ => ?_,
                                  fun sym cs ys km'' ⟨hsym, hcs, mm'', hmem'', he⟩ => ?_⟩
                                · obtain ⟨ty, hty, hht, hnext⟩ := hP mv mm'' hp
                                  obtain ⟨sDest, hsDest, hsty⟩ :=
                                    parseScalarTys_getElem? hpScalars.1 dest hty
                                  have hsEq : calleeRetTy = sDest :=
                                    hasType_implies_sty hht hsty hrv
                                  have hlocDest : pf.localTys[dest]? = some calleeRetTy :=
                                    hsEq ▸ hsDest
                                  exact hJumpInv nextBb (setLocal st.locals dest (.val mv)) mm''
                                    (SEnv.set qEnv dest calleeRetTy
                                      (SVal.ofTup calleeRetTy rv)) km''
                                    hnext
                                    (envRel_set_val dest henv hlocDest (by rwa [sVal_ofTup_eval]))
                                    hmem''
                                · subst hsym; cases hcs
                                  exact hX mm'' km'' hmem'' (hE mm'' he)
                    · exact False.elim hstep
                | ret =>
                    rw [hterm] at hstep
                    dsimp only [stepTerm] at hstep
                    cases hg : getLocal st.locals pf.func.retLocal with
                    | none => rw [hg] at hstep; exact False.elim hstep
                    | some sl =>
                        rw [hg] at hstep
                        cases sl <;> try exact False.elim hstep
                        rename_i rv
                        cases hrt : pf.func.locals[pf.func.retLocal]? with
                        | none => rw [hrt] at hstep; exact False.elim hstep
                        | some ty =>
                            rw [hrt] at hstep; dsimp only at hstep
                            split at hstep
                            · next hht =>
                                dsimp only [MrITree.wp] at hstep
                                obtain ⟨sRet, sv, hqget, hrel⟩ :=
                                  envRel_get? pf.func.retLocal henv hg
                                obtain ⟨sDecl, hsDecl, hsty⟩ :=
                                  parseScalarTys_getElem? hpScalars.1 pf.func.retLocal hrt
                                have hsEq1 : sRet = sDecl := hasType_implies_sty hht hsty hrel
                                have hsEq2 : sDecl = pf.retTy :=
                                  Option.some.inj (hsDecl.symm.trans hpScalars.2)
                                have hsEq : sRet = pf.retTy := hsEq1.trans hsEq2
                                subst hsEq
                                dsimp only [compileTerm]
                                rw [hqget]
                                simp only [↓reduceDIte, LeanQbe.T.wp]
                                exact hQ rv sv.eval st.mem km' hrel hmem' hstep
                            · exact False.elim hstep
                | abort =>
                    rw [hterm] at hstep
                    dsimp only [stepTerm, MrITree.abort, MrITree.wp] at hstep
                    dsimp only [compileTerm, LeanQbe.T.wp]
                    exact hX st.mem km' hmem' hstep
                | unreachable =>
                    rw [hterm] at hstep; exact False.elim hstep
            · exact False.elim hstep
  exact hJumpInv pf.func.start (initLocals pf.func args) mm _ km hInv
    (envRel_initFromArgs hparse hargs) hmem

/-- **Headline Single-Function Refinement (`compileFunc_sound`, `<= std3`).**
If `compileFunc sigs f = some fn`, then `fn.Wf` holds and any `MrWp` proof for `f`
transfers to `LeanQbe.T.Func.wp Γ fn.body` preserving return value, memory, and abort exit. -/
theorem compileFunc_sound {sigs : List CompiledSig} {calleeEnv : MrFnEnv} {Γ : Env}
    {f : MrFunc} {fn : Fn}
    (hcomp : compileFunc sigs f = some fn)
    (hcallees : EnvCalleeOk sigs calleeEnv Γ) :
    fn.Wf ∧
    ∃ pf : ParsedFunc,
      parseFunc f = some pf ∧
      fn = compileParsedFn sigs pf ∧
      ∀ {args : List MrVal} {xs : Tup QVal (flatTysList pf.argTys)}
        {mm : MrMem} {km : Mem 64}
        {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
        {Q' : Post pf.retTy.flatTys} {X : XPost},
        ValsRel pf.argTys args xs →
        MemRel mm km →
        MrWp TargetSpec.x64 calleeEnv f args mm Q A →
        (∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' rv km') →
        (∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km') →
        LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf) xs km Q' X := by
  unfold compileFunc at hcomp
  simp only [Option.map_eq_some_iff] at hcomp
  obtain ⟨pf, hparse, rfl⟩ := hcomp
  have hfuncEq : pf.func = f := by
    unfold parseFunc at hparse
    cases h1 : parseScalarTys f.locals with
    | none => rw [h1] at hparse; cases hparse
    | some lt =>
        rw [h1] at hparse; dsimp only [Option.bind] at hparse
        cases h2 : lt[f.retLocal]? with
        | none => rw [h2] at hparse; cases hparse
        | some rt =>
            rw [h2] at hparse; dsimp only [Option.bind] at hparse
            cases h3 : lookupArgTys lt f.args with
            | none => rw [h3] at hparse; cases hparse
            | some atys =>
                rw [h3] at hparse; dsimp only [Option.bind] at hparse
                split at hparse
                · cases hparse; rfl
                · cases hparse
  refine ⟨compileParsedFn_wf sigs pf, pf, hparse, rfl, fun hargs hmem hwp hQ hX =>
    compileParsedBody_sound (hfuncEq.symm ▸ hparse) hcallees hargs hmem (hfuncEq.symm ▸ hwp) hQ hX⟩

/-! ## 6. Acyclic Multi-Function Program Refinement (`compileProgram_sound`) -/

/-- Arguments match the declared parameter types of `f`. -/
@[expose] def argsMatchFunc (f : MrFunc) (args : List MrVal) : Prop :=
  args.length = f.args.length ∧
  ∀ i (h1 : i < args.length) (h2 : i < f.args.length),
    ∃ ty, f.locals[f.args[i]]? = some ty ∧ args[i].hasType ty = true

/-- Callees-first MiniRust environment accumulated across a list of functions. -/
@[expose] def mrFuncsEnv : List MrFunc → MrFnEnv
  | [] => MrFnEnv.empty
  | f :: rest =>
      fun name args mm Q A =>
        if name = f.name then
          argsMatchFunc f args ∧ MrWp TargetSpec.x64 (mrFuncsEnv rest) f args mm Q A
        else
          mrFuncsEnv rest name args mm Q A

/-- Induced `LeanQbe.T.Env` for an acyclic callees-first `MrProgram`. -/
@[expose] def mrProgramEnv (p : MrProgram) : Env :=
  fun name as bs xs km Q' X =>
    ∃ (pre post : List MrFunc) (f : MrFunc) (pf : ParsedFunc),
      p.funcs = pre ++ f :: post ∧
      f.name = name ∧
      parseFunc f = some pf ∧
      ∃ (ha : flatTysList pf.argTys = as) (hr : pf.retTy.flatTys = bs),
        ∃ (args : List MrVal) (mm : MrMem) (Q : MrVal → MrMem → Prop) (A : MrMem → Prop),
          ValsRel pf.argTys args (ha ▸ xs) ∧
          MemRel mm km ∧
          MrWp TargetSpec.x64 (mrFuncsEnv pre.reverse) f args mm Q A ∧
          (∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' (hr ▸ rv) km') ∧
          (∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km')

private theorem lookupSig_of_nodup :
    ∀ {sigs : List CompiledSig} (_hnd : (sigs.map Prod.fst).Nodup)
      {nm : FnName} {ps : List STy} {rt : STy},
      (nm, ps, rt) ∈ sigs → lookupSig sigs nm = some (ps, rt)
  | [], _, _, _, _, h => nomatch h
  | (n0, p0, r0) :: rest, hnd, nm, ps, rt, hmem => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with heq | htail
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        simp [lookupSig]
      · have hne : n0 ≠ nm := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(nm, ps, rt), htail, rfl⟩)
        have hbeq : (n0 == nm) = false := beq_false_of_ne hne
        simp only [lookupSig, List.find?_cons, hbeq]
        exact lookupSig_of_nodup hnd.2 htail

private theorem parseFunc_func_eq {f : MrFunc} {pf : ParsedFunc} (hp : parseFunc f = some pf) :
    pf.func = f := by
  unfold parseFunc at hp
  cases h1 : parseScalarTys f.locals with
  | none => rw [h1] at hp; cases hp
  | some lt =>
      rw [h1] at hp; dsimp only [Option.bind] at hp
      cases h2 : lt[f.retLocal]? with
      | none => rw [h2] at hp; cases hp
      | some rt =>
          rw [h2] at hp; dsimp only [Option.bind] at hp
          cases h3 : lookupArgTys lt f.args with
          | none => rw [h3] at hp; cases hp
          | some atys =>
              rw [h3] at hp; dsimp only [Option.bind] at hp
              split at hp <;> (try cases hp); rfl

private theorem mrSafeExec_env_mono {calleeEnv₁ calleeEnv₂ : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    (hsub : ∀ n a m p e, calleeEnv₁ n a m p e → calleeEnv₂ n a m p e) :
    ∀ st, MrSafeExec TargetSpec.x64 calleeEnv₁ f Q A st →
      MrSafeExec TargetSpec.x64 calleeEnv₂ f Q A st := by
  intro st hse Inv hInv
  apply hse Inv
  intro st' hstep
  apply hInv
  refine MrITree.wp_mono ?_ id hstep
  intro out hout
  cases out with
  | next _ | returned _ _ => exact hout
  | call c a d nb l m =>
      obtain ⟨P0, E0, hc, hP0, hE0⟩ := hout
      exact ⟨P0, E0, hsub c a m P0 E0 hc, hP0, hE0⟩

private theorem mrFuncsEnv_split :
    ∀ (xs : List MrFunc) {nm : FnName} {args : List MrVal} {mm : MrMem}
      {P : MrVal → MrMem → Prop} {E : MrMem → Prop},
      mrFuncsEnv xs nm args mm P E →
      ∃ r1 r2 g,
        xs = r1 ++ g :: r2 ∧
        g.name = nm ∧
        argsMatchFunc g args ∧
        MrWp TargetSpec.x64 (mrFuncsEnv r2) g args mm P E
  | [], _, _, _, _, _, h => False.elim h
  | x :: xs, _, _, _, _, _, h => by
      dsimp only [mrFuncsEnv] at h
      split at h
      · next heq => exact ⟨[], xs, x, rfl, heq.symm, h.1, h.2⟩
      · obtain ⟨r1, r2, g, hxs, hnm, hmatch, hwp⟩ := mrFuncsEnv_split xs h
        exact ⟨x :: r1, r2, g, by rw [hxs]; rfl, hnm, hmatch, hwp⟩

private theorem compileFuncsGo_meta :
    ∀ (sigs : List CompiledSig) (fs : List MrFunc) (fns : List Fn),
      compileFuncsGo sigs fs = some fns →
      (fs.map MrFunc.name ++ sigs.map Prod.fst).Nodup →
      fns.map Fn.name = fs.map MrFunc.name ∧
      ∀ preF fn postF, fns = preF ++ fn :: postF →
        ∃ (preM postM : List MrFunc) (f : MrFunc) (pf : ParsedFunc) (sigsPre : List CompiledSig),
          fs = preM ++ f :: postM ∧
          parseFunc f = some pf ∧
          fn = compileParsedFn sigsPre pf ∧
          (sigsPre.map Prod.fst).Nodup ∧
          (∀ x ∈ sigs, x ∈ sigsPre) ∧
          (∀ nm ps rt, (nm, ps, rt) ∈ sigsPre →
            (nm, flatTysList ps, rt.flatTys) ∈ preF.map Fn.sig ∨ (nm, ps, rt) ∈ sigs) ∧
          (∀ g ∈ preM, ∃ pg, parseFunc g = some pg ∧ (g.name, pg.argTys, pg.retTy) ∈ sigsPre)
  | _, [], fns, h, _ => by
      cases h
      exact ⟨rfl, fun pre _ _ hsp => by cases pre <;> cases hsp⟩
  | sigs, f :: rest, fns, h, hnd => by
      unfold compileFuncsGo at h
      cases hp : parseFunc f with
      | none => rw [hp] at h; cases h
      | some pf =>
          rw [hp] at h; dsimp only [Option.bind] at h
          cases hr : compileFuncsGo ((f.name, pf.argTys, pf.retTy) :: sigs) rest with
          | none => rw [hr] at h; cases h
          | some restFns =>
              rw [hr] at h; cases h
              have hnd' : (rest.map MrFunc.name ++
                  ((f.name, pf.argTys, pf.retTy) :: sigs).map Prod.fst).Nodup := by
                rw [List.map_cons, List.cons_append, List.nodup_cons] at hnd
                rw [List.map_cons]
                exact List.nodup_append.mpr
                  ⟨(List.nodup_append.mp hnd.2).1,
                   List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_append_right _ hm),
                     (List.nodup_append.mp hnd.2).2.1⟩,
                   fun x hx y hy heq => by
                     subst heq
                     rcases List.mem_cons.mp hy with rfl | hys
                     · exact hnd.1 (List.mem_append_left _ hx)
                     · exact (List.nodup_append.mp hnd.2).2.2 x hx x hys rfl⟩
              obtain ⟨hnames, hsplit⟩ := compileFuncsGo_meta _ rest restFns hr hnd'
              have hpfFunc := parseFunc_func_eq hp
              constructor
              · simp [compileParsedFn, hpfFunc, hnames]
              · intro preF fn postF hsp
                cases preF with
                | nil =>
                    simp only [List.nil_append, List.cons.injEq] at hsp
                    rcases hsp with ⟨rfl, rfl⟩
                    have hndSigs : (sigs.map Prod.fst).Nodup := by
                      rw [List.map_cons, List.cons_append, List.nodup_cons] at hnd
                      exact (List.nodup_append.mp hnd.2).2.1
                    refine ⟨[], rest, f, pf, sigs, rfl, hp, rfl, hndSigs,
                      fun _ hm => hm,
                      fun _ _ _ hm => Or.inr hm,
                      fun _ hm => nomatch hm⟩
                | cons hd tl =>
                    simp only [List.cons_append, List.cons.injEq] at hsp
                    rcases hsp with ⟨rfl, hrestEq⟩
                    obtain ⟨preM, postM, g, pg, sigsPre, hfsEq, hpg, hfnEq, hndPre, hsigsExt,
                      hsigsSub, hpreMem⟩ := hsplit tl fn postF hrestEq
                    refine ⟨f :: preM, postM, g, pg, sigsPre, by rw [hfsEq]; rfl, hpg, hfnEq,
                      hndPre, fun x hx => hsigsExt x (List.mem_cons_of_mem _ hx), ?_, ?_⟩
                    · intro nm ps rt hm
                      rcases hsigsSub nm ps rt hm with htl | hcons
                      · exact Or.inl (by simp [List.mem_cons, htl])
                      · rcases List.mem_cons.mp hcons with heq | htail
                        · simp only [Prod.mk.injEq] at heq
                          rcases heq with ⟨rfl, rfl, rfl⟩
                          exact Or.inl (by simp [Fn.sig, compileParsedFn, hpfFunc])
                        · exact Or.inr htail
                    · intro g0 hg0
                      rcases List.mem_cons.mp hg0 with rfl | htl
                      · exact ⟨pf, hp, hsigsExt _ (List.mem_cons_self ..)⟩
                      · exact hpreMem g0 htl

private theorem nodup_split_unique {α : Type} :
    ∀ {xs pre1 post1 pre2 post2 : List α} {a1 a2 : α} {f : α → String},
      (xs.map f).Nodup →
      xs = pre1 ++ a1 :: post1 →
      xs = pre2 ++ a2 :: post2 →
      f a1 = f a2 →
      pre1 = pre2 ∧ a1 = a2 ∧ post1 = post2 := by
  intro xs pre1
  induction pre1 generalizing xs with
  | nil =>
      intro post1 pre2 post2 a1 a2 f hnd h1 h2 hfeq
      cases pre2 with
      | nil =>
          rw [List.nil_append] at h1 h2
          have heq := h1.symm.trans h2
          cases heq
          exact ⟨rfl, rfl, rfl⟩
      | cons b bs =>
          rw [List.nil_append] at h1
          rw [List.cons_append] at h2
          have heq := h1.symm.trans h2
          cases heq
          rw [h1, List.map_cons, List.nodup_cons] at hnd
          exfalso
          apply hnd.1
          rw [hfeq]
          exact List.mem_map.mpr ⟨a2, by simp, rfl⟩
  | cons x xs1 ih =>
      intro post1 pre2 post2 a1 a2 f hnd h1 h2 hfeq
      cases pre2 with
      | nil =>
          rw [List.nil_append] at h2
          rw [List.cons_append] at h1
          have heq := h2.symm.trans h1
          cases heq
          rw [h2, List.map_cons, List.nodup_cons] at hnd
          exfalso
          apply hnd.1
          rw [← hfeq]
          exact List.mem_map.mpr ⟨a1, by simp, rfl⟩
      | cons y ys2 =>
          rw [List.cons_append] at h1 h2
          have heq := h1.symm.trans h2
          injection heq with hxy htl
          subst hxy
          rw [h1, List.map_cons, List.nodup_cons] at hnd
          obtain ⟨hp, ha, hpo⟩ := ih hnd.2 rfl htl hfeq
          exact ⟨congrArg (x :: ·) hp, ha, hpo⟩

private theorem valsRel_hasType :
    ∀ {tys : List STy} {args : List MrVal} {xs : Tup QVal (flatTysList tys)},
      ValsRel tys args xs →
      args.length = tys.length ∧
      ∀ i (h1 : i < args.length) (h2 : i < tys.length),
        args[i].hasType tys[i].toMrType = true
  | [], [], (), _ => ⟨rfl, fun _ h1 _ => nomatch h1⟩
  | [], _ :: _, (), h => h.elim
  | _ :: _, [], _, h => h.elim
  | s :: rest, v :: vs, xs, ⟨hv, hvs⟩ => by
      obtain ⟨hlen, hall⟩ := valsRel_hasType hvs
      refine ⟨congrArg Nat.succ hlen, fun i h1 h2 => ?_⟩
      cases i with
      | zero =>
          cases s <;> cases v <;> simp only [ValRel, STy.toMrType, MrVal.hasType] at hv ⊢
          all_goals try exact hv.elim
          all_goals try rfl
          obtain ⟨rfl, _⟩ := hv; exact beq_self_eq_true _
      | succ k => exact hall k (by simpa using h1) (by simpa using h2)

private theorem lookupArgTys_spec {locals : List STy} :
    ∀ {argIds : List LocalId} {argTys : List STy},
      lookupArgTys locals argIds = some argTys →
      argTys.length = argIds.length ∧
      ∀ i (h1 : i < argTys.length) (h2 : i < argIds.length),
        locals[argIds[i]]? = some argTys[i]
  | [], _, h => by cases h; exact ⟨rfl, fun _ h1 _ => nomatch h1⟩
  | id :: ids, argTys, h => by
      unfold lookupArgTys at h
      cases h1 : locals[id]? with
      | none => rw [h1] at h; cases h
      | some s =>
          rw [h1] at h; dsimp only [Option.bind] at h
          cases h2 : lookupArgTys locals ids with
          | none => rw [h2] at h; cases h
          | some rest =>
              rw [h2] at h; cases h
              obtain ⟨hlen, hall⟩ := lookupArgTys_spec h2
              refine ⟨congrArg Nat.succ hlen, fun i hi1 hi2 => ?_⟩
              cases i with
              | zero => exact h1
              | succ k => exact hall k (by simpa using hi1) (by simpa using hi2)

private theorem sty_ofMrType_toMrType {ty : MrType} {s : STy} (h : STy.ofMrType ty = some s) :
    s.toMrType = ty := by
  cases ty with
  | int _ => cases h; rfl
  | bool => cases h; rfl
  | ptr => cases h; rfl
  | tuple fs => cases fs with | nil => cases h; rfl | cons _ _ => cases h
  | array _ _ => cases h
  | enum _ _ => cases h

private theorem argsMatchFunc_to_sty {g : MrFunc} {pg : ParsedFunc} {args : List MrVal}
    (hpg : parseFunc g = some pg) (hmatch : argsMatchFunc g args) :
    args.length = pg.argTys.length ∧
    ∀ i (h1 : i < args.length) (h2 : i < pg.argTys.length),
      args[i].hasType pg.argTys[i].toMrType = true := by
  have hp : parseScalarTys g.locals = some pg.localTys ∧
      lookupArgTys pg.localTys g.args = some pg.argTys := by
    rcases pg with ⟨gf, glt, gat, grt⟩
    dsimp only at hpg ⊢
    unfold parseFunc at hpg
    cases h1 : parseScalarTys g.locals with
    | none => rw [h1] at hpg; cases hpg
    | some lt =>
        rw [h1] at hpg; dsimp only [Option.bind] at hpg
        cases h2 : lt[g.retLocal]? with
        | none => rw [h2] at hpg; cases hpg
        | some rt =>
            rw [h2] at hpg; dsimp only [Option.bind] at hpg
            cases h3 : lookupArgTys lt g.args with
            | none => rw [h3] at hpg; cases hpg
            | some atys =>
                rw [h3] at hpg; dsimp only [Option.bind] at hpg
                split at hpg
                · simp only [Option.some.injEq, ParsedFunc.mk.injEq] at hpg
                  obtain ⟨_, rfl, rfl, rfl⟩ := hpg
                  exact ⟨rfl, h3⟩
                · cases hpg
  obtain ⟨hlenA, hallA⟩ := lookupArgTys_spec hp.2
  refine ⟨hmatch.1.trans hlenA.symm, fun i hi1 hi2 => ?_⟩
  obtain ⟨ty, hty, hht⟩ := hmatch.2 i hi1 (by omega)
  obtain ⟨s, hsLoc, hsOf⟩ := parseScalarTys_getElem? hp.1 g.args[i] hty
  have hsArg := hallA i hi2 (by omega)
  have hsEq : pg.argTys[i] = s := Option.some.inj (hsArg.symm.trans hsLoc)
  rw [hsEq, sty_ofMrType_toMrType hsOf]
  exact hht

/-- **Headline Acyclic Program Compiler Correctness Theorem (`compileProgram_sound`, `<= std3`).**
Every acyclic callees-first `MrProgram` accepted by `compileProgram` produces a verified
`LeanQbe.T.ModuleOk (mrProgramEnv p) M`! -/
theorem compileProgram_sound {p : MrProgram} {M : Module}
    (hcomp : compileProgram p = some M) :
    ModuleOk (mrProgramEnv p) M := by
  unfold compileProgram at hcomp
  split at hcomp
  · next hndBool =>
      simp only [Option.map_eq_some_iff] at hcomp
      obtain ⟨fns, hgo, rfl⟩ := hcomp
      have hndNames : (p.funcs.map MrFunc.name).Nodup := LeanQbe.T.listNodup_nodup hndBool
      obtain ⟨hnamesEq, hsplit⟩ :=
        compileFuncsGo_meta [] p.funcs fns hgo (by simpa using hndNames)
      refine ⟨?_, ?_⟩
      · unfold Module.namesNodup Module.names
        simp only [List.map_nil, List.append_nil, hnamesEq]
        exact hndNames
      · intro preF fn postF hsp
        obtain ⟨preM, postM, f, pf, sigsPre, hfsEq, hpf, rfl, hndPre, _, hsigsSub, hpreEnv⟩ :=
          hsplit preF fn postF hsp
        refine ⟨compileParsedFn_wf sigsPre pf, ?_, ?_⟩
        · apply compileParsedFn_callsOk pf
          · intro nm ps rt hm
            rcases hsigsSub nm ps rt hm with h1 | h2
            · exact List.mem_append_left _ h1
            · exact nomatch h2
          · simp
        · intro xs km Q' X hΓ
          obtain ⟨pre1, post1, f1, pf1, hfs1, hnm1, hpf1, ha, hr, args, mm, Q, A,
            hargs, hmem, hwp, hQ, hX⟩ := hΓ
          have hpfFunc := parseFunc_func_eq hpf
          have hfnName : (compileParsedFn sigsPre pf).name = f.name := congrArg MrFunc.name hpfFunc
          rw [hfnName] at hnm1
          obtain ⟨rfl, rfl, rfl⟩ := nodup_split_unique hndNames hfsEq hfs1 hnm1.symm
          have hpfEq : pf1 = pf := Option.some.inj (hpf1.symm.trans hpf)
          subst hpfEq
          cases ha; cases hr
          have hcallees : EnvCalleeOk sigsPre (mrFuncsEnv preM.reverse) (mrProgramEnv p) := by
            intro nm cargs cmm P E hcall
            obtain ⟨r1, r2, g, hrevEq, hgnm, hmatchG, hwpG⟩ := mrFuncsEnv_split preM.reverse hcall
            have hpreEq : preM = r2.reverse ++ g :: r1.reverse := by
              have hr := congrArg List.reverse hrevEq
              simpa [List.reverse_append, List.reverse_cons] using hr
            have hgMem : g ∈ preM := hpreEq ▸ by simp
            obtain ⟨pg, hpg, hmemS⟩ := hpreEnv g hgMem
            obtain ⟨hlenC, htyC⟩ := argsMatchFunc_to_sty hpg hmatchG
            refine ⟨pg.argTys, pg.retTy, lookupSig_of_nodup hndPre (hgnm ▸ hmemS), hlenC, htyC, ?_⟩
            intro qArgs ckm hqArgs hcmem
            exact ⟨r2.reverse, r1.reverse ++ f :: postM, g, pg,
              by rw [hfsEq, hpreEq, List.append_assoc, List.cons_append],
              hgnm, hpg, rfl, rfl, cargs, cmm, P, E, hqArgs, hcmem,
              by simpa using hwpG,
              fun mv rv mm' km' hr hm hp => ⟨mv, mm', hr, hm, hp⟩,
              fun mm' km' hm he => ⟨rfl, rfl, mm', hm, he⟩⟩
          exact compileParsedBody_sound (hpfFunc.symm ▸ hpf) hcallees hargs hmem
            (hpfFunc.symm ▸ hwp) hQ hX
  · cases hcomp

/-! ## 7. Concrete End-to-End Verified MiniRust Examples & Axiom Guard -/

private theorem evalValue_constInt (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (it : IntType) (v : BitVec it.bits) :
    evalValue tgt env mem (.constInt it v) = some (.int it v) := by rw [evalValue]

private theorem evalValue_load (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (p : PlaceExpr) :
    evalValue tgt env mem (.load p) = evalPlaceLoad tgt env mem p := by rw [evalValue]

private theorem evalValue_binOp (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (op : BinOp) (e1 e2 : ValueExpr) :
    evalValue tgt env mem (.binOp op e1 e2) =
      (evalValue tgt env mem e1).bind fun v1 =>
        (evalValue tgt env mem e2).bind fun v2 => evalBinOp op v1 v2 := by rw [evalValue]

private theorem evalValue_cast (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (op : CastOp) (e : ValueExpr) :
    evalValue tgt env mem (.cast op e) = (evalValue tgt env mem e).bind (evalCast op) := by
  rw [evalValue]

private theorem evalPlaceLoad_local (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (id : LocalId) :
    evalPlaceLoad tgt env mem (.local id) =
      match getLocal env id with | some (.val v) => some v | _ => none := by
  rw [evalPlaceLoad]; rfl

private theorem evalPlaceLoad_deref (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (ptrExpr : ValueExpr) (ty : MrType) :
    evalPlaceLoad tgt env mem (.deref ptrExpr ty) =
      match evalValue tgt env mem ptrExpr with
      | some (.ptr a) => loadMrVal tgt mem ty a
      | _ => none := by
  rw [evalPlaceLoad]; rfl

/-- Checked `u64` addition in MiniRust (`mr_checked_add(a, b)`):
- local 0: return value (`u64`)
- local 1: `a` (`u64`)
- local 2: `b` (`u64`)
- local 3: `ov_u8` (`u8`: `1` if `a + b < a`, else `0`)
- bb0: `_0 = _1 + _2; _3 = (_0 < _1) as u8; switchInt(_3) { 0 => bb1, _ => bb2 }`
- bb1: `ret`
- bb2: `abort` (`panic=abort` on overflow!) -/
@[expose] def mrCheckedAdd : MrFunc where
  name := "mr_checked_add"
  locals := [.int .u64, .int .u64, .int .u64, .int .u8]
  args := [1, 2]
  retLocal := 0
  start := 0
  blocks := [
    { stmts := [
        .assign (.local 0) (.binOp (.add .u64) (.load (.local 1)) (.load (.local 2))),
        .assign (.local 3)
          (.cast (.boolToInt .u8) (.binOp (.lt .u64) (.load (.local 0)) (.load (.local 1))))
      ],
      term := .switchInt (.load (.local 3)) .u8 [(0#8, 1)] 2 },
    { stmts := [], term := .ret },
    { stmts := [], term := .abort }
  ]

/-- Parsed metadata for `mrCheckedAdd`. -/
@[expose] def mrCheckedAddParsed : ParsedFunc :=
  ⟨mrCheckedAdd, [.int .u64, .int .u64, .int .u64, .int .u8],
    [.int .u64, .int .u64], .int .u64⟩

theorem mrCheckedAdd_parse : parseFunc mrCheckedAdd = some mrCheckedAddParsed := rfl

/-- Compiled `LeanQbe.T.Fn` for `mrCheckedAdd`. -/
@[expose] def mrCheckedAddFn : Fn := compileParsedFn [] mrCheckedAddParsed

theorem mrCheckedAdd_wf : mrCheckedAddFn.Wf :=
  compileParsedFn_wf [] mrCheckedAddParsed

/-- Source-level MiniRust proof: `mrCheckedAdd(a, b)` returns `a + b` when `a + b ≥ a`
(no overflow) and aborts when `a + b < a`, never hitting UB. -/
theorem mrCheckedAdd_mrWp (a b : BitVec 64) (mm : MrMem) :
    MrWp TargetSpec.x64 MrFnEnv.empty mrCheckedAdd [.int .u64 a, .int .u64 b] mm
      (fun rv mm' => mm' = mm ∧ ¬ (a + b).ult a = true ∧ rv = .int .u64 (a + b))
      (fun mm' => mm' = mm ∧ (a + b).ult a = true) := by
  unfold MrWp
  have hinit : initFrame mrCheckedAdd [.int .u64 a, .int .u64 b] mm =
      ⟨0, 0, [.uninit, .val (.int .u64 a), .val (.int .u64 b), .uninit], mm⟩ := rfl
  rw [hinit]
  apply MrSafeExec.step_intro
  simp only [step, mrCheckedAdd, stepStmt, List.getElem?_cons_zero]
  rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local, evalValue_load, evalPlaceLoad_local]
  simp [getLocal, evalBinOp, MrVal.hasType, MrITree.bind, MrITree.wp, setLocal]
  apply MrSafeExec.step_intro
  simp only [step, stepStmt, List.getElem?_cons_zero, List.getElem?_cons_succ]
  rw [evalValue_cast, evalValue_binOp, evalValue_load, evalPlaceLoad_local,
    evalValue_load, evalPlaceLoad_local]
  simp [getLocal, evalBinOp, evalCast, IntType.isSigned, MrVal.hasType, MrITree.bind,
    MrITree.wp, setLocal]
  apply MrSafeExec.step_intro
  simp only [step, stepTerm, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, List.length, Nat.reduceAdd, beq_self_eq_true, ↓reduceIte]
  rw [evalValue_load, evalPlaceLoad_local]
  simp [getLocal, lookupSwitchTarget, MrITree.wp]
  cases hov : (a + b).ult a with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply MrSafeExec.step_intro
      simp [step, stepTerm, getLocal, MrVal.hasType, MrITree.wp]
  | true =>
      simp only [↓reduceIte]
      apply MrSafeExec.step_intro
      simp [step, stepTerm, MrITree.abort, MrITree.wp]

/-- End-to-end verified lowering of `mrCheckedAdd` preserving `MemRel mm km'` (`<= std3`). -/
theorem mrCheckedAdd_compiled_wp (Γ : Env) (a b : BitVec 64) (mm : MrMem) (km : Mem 64)
    (hmem : MemRel mm km) :
    LeanQbe.T.Func.wp Γ mrCheckedAddFn.body (a, b, ()) km
      (fun (r, ()) km' => MemRel mm km' ∧ ¬ (a + b).ult a = true ∧ r = a + b)
      (fun sym cs _ km' => sym = mrAbortSym ∧ cs = [] ∧ MemRel mm km' ∧ (a + b).ult a = true) := by
  have hcallees : EnvCalleeOk [] MrFnEnv.empty Γ := fun _ _ _ _ _ h => False.elim h
  have hargs : ValsRel mrCheckedAddParsed.argTys [.int .u64 a, .int .u64 b] (a, b, ()) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
  exact compileParsedBody_sound mrCheckedAdd_parse hcallees hargs hmem
    (mrCheckedAdd_mrWp a b mm)
    (fun mv (rv, ()) mm' km' hrv hm' ⟨hmm, hno, hmv⟩ => by
      subst hmm; subst hmv
      obtain ⟨_, hEq⟩ := hrv
      exact ⟨hm', hno, hEq⟩)
    (fun mm' km' hm' ⟨hmm, hov⟩ => by subst hmm; exact ⟨rfl, rfl, hm', hov⟩)

/-- Loop-based MiniRust sum of `n` `u64` words starting at pointer `ptr` (`mr_sum_array(ptr, n)`):
- local 0: `acc` / return (`u64`)
- local 1: `ptr` (`*const u64`)
- local 2: `n` (remaining count, `u64`)
- local 3: `elem` (`u64`)
- bb0: `_0 = 0; goto bb1`
- bb1: `switchInt(_2) { 0 => bb3, _ => bb2 }`
- bb2: `_3 = *_1; _0 = _0 + _3; _1 = ptrAdd(_1, 8); _2 = _2 - 1; goto bb1`
- bb3: `ret` -/
@[expose] def mrSumArray : MrFunc where
  name := "mr_sum_array"
  locals := [.int .u64, .ptr, .int .u64, .int .u64]
  args := [1, 2]
  retLocal := 0
  start := 0
  blocks := [
    { stmts := [.assign (.local 0) (.constInt .u64 0#64)],
      term := .goto 1 },
    { stmts := [],
      term := .switchInt (.load (.local 2)) .u64 [(0#64, 3)] 2 },
    { stmts := [
        .assign (.local 3) (.load (.deref (.load (.local 1)) (.int .u64))),
        .assign (.local 0) (.binOp (.add .u64) (.load (.local 0)) (.load (.local 3))),
        .assign (.local 1) (.binOp .ptrAdd (.load (.local 1)) (.constInt .u64 8#64)),
        .assign (.local 2) (.binOp (.sub .u64) (.load (.local 2)) (.constInt .u64 1#64))
      ],
      term := .goto 1 },
    { stmts := [], term := .ret }
  ]

/-- Parsed metadata for `mrSumArray`. -/
@[expose] def mrSumArrayParsed : ParsedFunc :=
  ⟨mrSumArray, [.int .u64, .ptr, .int .u64, .int .u64],
    [.ptr, .int .u64], .int .u64⟩

theorem mrSumArray_parse : parseFunc mrSumArray = some mrSumArrayParsed := rfl

/-- Compiled `LeanQbe.T.Fn` for `mrSumArray`. -/
@[expose] def mrSumArrayFn : Fn := compileParsedFn [] mrSumArrayParsed

theorem mrSumArray_wf : mrSumArrayFn.Wf :=
  compileParsedFn_wf [] mrSumArrayParsed

/-- Pure mathematical sum of a list of 64-bit words. -/
@[expose] def sumU64 : List (BitVec 64) → BitVec 64
  | [] => 0#64
  | w :: ws => w + sumU64 ws

/-- Memory predicate: `words` are stored contiguously as little-endian `u64`s at `ptr` in `mm`. -/
@[expose] def arrayInMrMem (mm : MrMem) : BitVec 64 → List (BitVec 64) → Prop
  | _, [] => True
  | p, w :: ws =>
      loadMrVal TargetSpec.x64 mm (.int .u64) p = some (.int .u64 w) ∧
      arrayInMrMem mm (p + 8#64) ws

private theorem mrSumArray_loop_mrWp (mm : MrMem) :
    ∀ (words : List (BitVec 64)) (ptr acc : BitVec 64) (elemSlot : MrSlot),
      elemSlot ≠ .dead →
      words.length < 2 ^ 64 →
      arrayInMrMem mm ptr words →
      MrSafeExec TargetSpec.x64 MrFnEnv.empty mrSumArray
        (fun rv mm' => mm' = mm ∧ rv = .int .u64 (acc + sumU64 words))
        (fun _ => False)
        ⟨1, 0, [.val (.int .u64 acc), .val (.ptr ptr),
          .val (.int .u64 (BitVec.ofNat 64 words.length)), elemSlot], mm⟩
  | [], ptr, acc, elemSlot, _, _, _ => by
      apply MrSafeExec.step_intro
      simp only [step, mrSumArray, stepTerm, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil, List.length, beq_self_eq_true, ↓reduceIte]
      rw [evalValue_load, evalPlaceLoad_local]
      simp only [getLocal, List.getElem?_cons_zero, List.getElem?_cons_succ, ↓reduceDIte,
        lookupSwitchTarget, beq_self_eq_true, ↓reduceIte, MrITree.wp]
      apply MrSafeExec.step_intro
      simp only [step, stepTerm, getLocal, MrVal.hasType, MrITree.wp,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, List.length,
        beq_self_eq_true, ↓reduceIte]
      exact ⟨trivial, by simp [sumU64]⟩
  | w :: ws, ptr, acc, elemSlot, hElem, hlen, ⟨hw, hws⟩ => by
      have hne : (BitVec.ofNat 64 (ws.length + 1) == 0#64) = false := by
        apply beq_false_of_ne
        intro h0
        have htn := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt (by simpa using hlen)] at htn
        omega
      apply MrSafeExec.step_intro
      simp only [step, mrSumArray, stepTerm, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil, List.length, beq_self_eq_true, ↓reduceIte]
      rw [evalValue_load, evalPlaceLoad_local]
      simp [getLocal, lookupSwitchTarget, hne, MrITree.wp]
      -- Step 1: `_3 = *_1`
      apply MrSafeExec.step_intro
      simp only [step, stepStmt, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [evalValue_load, evalPlaceLoad_deref, evalValue_load, evalPlaceLoad_local]
      cases elemSlot with
      | dead => exact absurd rfl hElem
      | uninit | val _ =>
          simp [getLocal, hw, MrVal.hasType, MrITree.bind, MrITree.wp, setLocal]
          -- Step 2: `_0 = _0 + _3`
          apply MrSafeExec.step_intro
          simp only [step, stepStmt, List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local,
            evalValue_load, evalPlaceLoad_local]
          simp only [getLocal, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind,
            evalBinOp, and_self, ↓reduceDIte, MrVal.hasType, beq_self_eq_true, ↓reduceIte,
            MrITree.bind, MrITree.wp, setLocal, List.set]
          -- Step 3: `_1 = ptrAdd(_1, 8)`
          apply MrSafeExec.step_intro
          simp only [step, stepStmt, List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local, evalValue_constInt]
          simp only [getLocal, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind,
            evalBinOp, true_or, ↓reduceDIte, MrVal.hasType, ↓reduceIte,
            MrITree.bind, MrITree.wp, setLocal, List.set]
          -- Step 4: `_2 = _2 - 1`
          apply MrSafeExec.step_intro
          simp only [step, stepStmt, List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local, evalValue_constInt]
          simp only [getLocal, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind,
            evalBinOp, and_self, ↓reduceDIte, MrVal.hasType, beq_self_eq_true, ↓reduceIte,
            MrITree.bind, MrITree.wp, setLocal, List.set]
          -- Step 5: `goto bb1`
          apply MrSafeExec.step_intro
          simp only [step, stepTerm, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_nil, List.length, Nat.reduceAdd, beq_self_eq_true, ↓reduceIte, MrITree.wp]
          have hsub : BitVec.ofNat 64 (ws.length + 1) - 1#64 = BitVec.ofNat 64 ws.length := by
            rw [BitVec.ofNat_add]
            exact BitVec.add_sub_cancel _ _
          rw [hsub]
          have hih := mrSumArray_loop_mrWp mm ws (ptr + 8#64) (acc + w) (.val (.int .u64 w))
            (by intro h; cases h) (by simp at hlen; omega) hws
          have hsum : acc + w + sumU64 ws = acc + sumU64 (w :: ws) := by
            simp [sumU64, BitVec.add_assoc]
          rw [hsum] at hih
          simpa [mrSumArray] using hih

/-- Source-level MiniRust proof: `mrSumArray(ptr, words.length)` safely sums `words` without UB
or abort. -/
theorem mrSumArray_mrWp (mm : MrMem) (ptr : BitVec 64) (words : List (BitVec 64))
    (hlen : words.length < 2 ^ 64) (harr : arrayInMrMem mm ptr words) :
    MrWp TargetSpec.x64 MrFnEnv.empty mrSumArray
      [.ptr ptr, .int .u64 (BitVec.ofNat 64 words.length)] mm
      (fun rv mm' => mm' = mm ∧ rv = .int .u64 (sumU64 words))
      (fun _ => False) := by
  unfold MrWp
  have hinit : initFrame mrSumArray [.ptr ptr, .int .u64 (BitVec.ofNat 64 words.length)] mm =
      ⟨0, 0, [.uninit, .val (.ptr ptr),
        .val (.int .u64 (BitVec.ofNat 64 words.length)), .uninit], mm⟩ := rfl
  rw [hinit]
  apply MrSafeExec.step_intro
  simp only [step, mrSumArray, stepStmt, List.getElem?_cons_zero]
  rw [evalValue_constInt]
  simp only [getLocal, List.getElem?_cons_zero, MrVal.hasType, beq_self_eq_true, ↓reduceIte,
    MrITree.bind, MrITree.wp, setLocal, List.set]
  apply MrSafeExec.step_intro
  simp only [step, stepTerm, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, List.length, Nat.reduceAdd, beq_self_eq_true, ↓reduceIte, MrITree.wp]
  have hloop := mrSumArray_loop_mrWp mm words ptr 0#64 .uninit (by intro h; cases h) hlen harr
  simpa [mrSumArray, BitVec.zero_add] using hloop

/-- End-to-end verified lowering of `mrSumArray` to `LeanQbe.T.Func.wp` (`<= std3`). -/
theorem mrSumArray_compiled_wp (Γ : Env) (mm : MrMem) (km : Mem 64) (ptr : BitVec 64)
    (words : List (BitVec 64)) (hmem : MemRel mm km) (hlen : words.length < 2 ^ 64)
    (harr : arrayInMrMem mm ptr words) :
    LeanQbe.T.Func.wp Γ mrSumArrayFn.body (ptr, BitVec.ofNat 64 words.length, ()) km
      (fun (r, ()) km' => MemRel mm km' ∧ r = sumU64 words)
      (fun _ _ _ _ => False) := by
  have hcallees : EnvCalleeOk [] MrFnEnv.empty Γ := fun _ _ _ _ _ h => False.elim h
  have hargs : ValsRel mrSumArrayParsed.argTys
      [.ptr ptr, .int .u64 (BitVec.ofNat 64 words.length)]
      (ptr, BitVec.ofNat 64 words.length, ()) :=
    ⟨rfl, ⟨rfl, rfl⟩, trivial⟩
  exact compileParsedBody_sound mrSumArray_parse hcallees hargs hmem
    (mrSumArray_mrWp mm ptr words hlen harr)
    (fun mv (rv, ()) mm' km' hrv hm' ⟨hmm, hmv⟩ => by
      subst hmm; subst hmv
      obtain ⟨_, hEq⟩ := hrv
      exact ⟨hm', hEq⟩)
    (fun _ _ _ hf => False.elim hf)

end

/-! ## 8. Strict `<= std3` Axiom Verification -/

/--
info: 'LeanQbe.T.Frontend.MiniRust.compileFunc_wf' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compileFunc_wf

/--
info: 'LeanQbe.T.Frontend.MiniRust.compileFunc_sound' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compileFunc_sound

/--
info: 'LeanQbe.T.Frontend.MiniRust.compileProgram_sound' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compileProgram_sound

/--
info: 'LeanQbe.T.Frontend.MiniRust.mrCheckedAdd_compiled_wp' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrCheckedAdd_compiled_wp

/--
info: 'LeanQbe.T.Frontend.MiniRust.mrSumArray_compiled_wp' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSumArray_compiled_wp

end LeanQbe.T.Frontend.MiniRust
