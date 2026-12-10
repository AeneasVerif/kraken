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
  cases ty with
  | int it2 =>
      cases hs
      cases mv with
      | int it1 _ =>
          have heq : it1 = it2 := beq_iff_eq.mp ht
          subst heq
          cases s1 <;> try exact hv.elim
          obtain ⟨rfl, _⟩ := hv; rfl
      | _ => cases ht
  | bool =>
      cases hs
      cases mv <;> try cases ht
      cases s1 <;> first | rfl | exact hv.elim
  | ptr =>
      cases hs
      cases mv <;> try cases ht
      cases s1 <;> first | rfl | exact hv.elim
  | tuple fs =>
      cases fs with
      | nil =>
          cases hs
          cases mv <;> try cases ht
          cases s1 <;> first | rfl | exact hv.elim
      | cons _ _ => cases hs
  | array _ _ | enum _ _ => cases hs

private theorem parseLocalTysGo_getElem? (stackIds : List LocalId) (mrTys : List MrType) :
    ∀ (idx : Nat) {sTys : List STy},
      parseLocalTysGo stackIds idx mrTys = some sTys →
      ∀ (i : Nat) {ty : MrType}, mrTys[i]? = some ty →
      ¬ stackIds.contains (idx + i) = true →
      ∃ s, sTys[i]? = some s ∧ STy.ofMrType ty = some s := by
  induction mrTys with
  | nil => intro _ _ _ _ _ hget _; simp at hget
  | cons t ts ih =>
      intro idx sTys hp i ty hget hnot
      unfold parseLocalTysGo at hp
      by_cases hct : stackIds.contains idx = true
      · rw [ite_eq_left hct] at hp
        cases h2 : parseLocalTysGo stackIds (idx + 1) ts with
        | none => rw [h2] at hp; cases hp
        | some rs =>
            rw [h2] at hp; cases hp
            cases i with
            | zero => rw [Nat.add_zero] at hnot; exact absurd hct hnot
            | succ k =>
                have hnot' : ¬ stackIds.contains (idx + 1 + k) = true := by
                  rwa [show idx + 1 + k = idx + (k + 1) by omega]
                exact ih (idx + 1) h2 k hget hnot'
      · rw [ite_eq_right hct] at hp
        cases h1 : STy.ofMrType t with
        | none => rw [h1] at hp; cases hp
        | some s =>
            rw [h1] at hp; dsimp only [Option.bind] at hp
            cases h2 : parseLocalTysGo stackIds (idx + 1) ts with
            | none => rw [h2] at hp; cases hp
            | some rs =>
                rw [h2] at hp; cases hp
                cases i with
                | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                    subst hget
                    exact ⟨s, rfl, h1⟩
                | succ k =>
                    have hnot' : ¬ stackIds.contains (idx + 1 + k) = true := by
                      rwa [show idx + 1 + k = idx + (k + 1) by omega]
                    exact ih (idx + 1) h2 k hget hnot'

private theorem frameRel_set_nonInMem {frame : FrameCtx QVal} {mrEnv : MrLocalEnv}
    (id : LocalId) (sl : MrSlot)
    (hnon : ∀ a t, sl ≠ .inMem a t)
    (hnoStack : ∀ fp slots off ty, frame = some (fp, slots) →
      lookupStackSlot slots id = some (off, ty) → sl ≠ .uninit ∧ ∀ v, sl ≠ .val v)
    (hfr : FrameRel frame mrEnv) :
    FrameRel frame (setLocal mrEnv id sl) := by
  constructor
  · intro id' a t hg
    by_cases heq : id = id'
    · subst heq
      by_cases hlt : id < mrEnv.length
      · simp only [getLocal, setLocal, List.getElem?_set_self hlt, Option.some.injEq] at hg
        exact absurd hg (hnon a t)
      · unfold getLocal setLocal at hg
        have hge : (mrEnv.set id sl).length ≤ id := by
          rw [List.length_set]; exact Nat.le_of_not_lt hlt
        rw [List.getElem?_eq_none hge] at hg; cases hg
    · simp only [getLocal, setLocal, List.getElem?_set_ne heq] at hg
      exact hfr.1 id' a t hg
  · intro fp slots id' off ty hfeq hlook
    by_cases heq : id = id'
    · subst heq
      by_cases hlt : id < mrEnv.length
      · simp only [getLocal, setLocal, List.getElem?_set_self hlt]
        have hns := hnoStack fp slots off ty hfeq hlook
        exact ⟨fun h => hns.1 (Option.some.inj h), fun v h => hns.2 v (Option.some.inj h)⟩
      · have hnone : getLocal (setLocal mrEnv id sl) id = none := by
          unfold getLocal setLocal
          exact List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)
        rw [hnone]
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
    · simp only [getLocal, setLocal, List.getElem?_set_ne heq]
      exact hfr.2 fp slots id' off ty hfeq hlook

private theorem frameRel_set_same_inMem {frame : FrameCtx QVal} {mrEnv : MrLocalEnv}
    {id : LocalId} {addr : BitVec 64} {ty : MrType}
    (hget : getLocal mrEnv id = some (.inMem addr ty))
    (hfr : FrameRel frame mrEnv) :
    FrameRel frame (setLocal mrEnv id (.inMem addr ty)) := by
  constructor
  · intro id' a t hg
    by_cases heq : id = id'
    · subst heq
      by_cases hlt : id < mrEnv.length
      · simp only [getLocal, setLocal, List.getElem?_set_self hlt, Option.some.injEq] at hg
        cases hg
        exact hfr.1 id addr ty hget
      · unfold getLocal setLocal at hg
        have hge : (mrEnv.set id (.inMem addr ty)).length ≤ id := by
          rw [List.length_set]; exact Nat.le_of_not_lt hlt
        rw [List.getElem?_eq_none hge] at hg; cases hg
    · simp only [getLocal, setLocal, List.getElem?_set_ne heq] at hg
      exact hfr.1 id' a t hg
  · intro fp slots id' off t' hfeq hlook
    by_cases heq : id = id'
    · subst heq
      by_cases hlt : id < mrEnv.length
      · simp only [getLocal, setLocal, List.getElem?_set_self hlt]
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
      · have hnone : getLocal (setLocal mrEnv id (.inMem addr ty)) id = none := by
          unfold getLocal setLocal
          exact List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)
        rw [hnone]
        exact ⟨(fun h => by cases h), (fun _ h => by cases h)⟩
    · simp only [getLocal, setLocal, List.getElem?_set_ne heq]
      exact hfr.2 fp slots id' off t' hfeq hlook

private theorem sty_ofMrType_of_storeMrVal {mm mm' : MrMem} {ty : MrType}
    {a : BitVec 64} {v : MrVal}
    (hst : storeMrVal TargetSpec.x64 mm ty a v = some mm') :
    (∃ s, STy.ofMrType ty = some s) ∧ (∀ xs, v ≠ .tuple xs) := by
  cases ty with
  | int _ | bool | ptr =>
      refine ⟨⟨_, rfl⟩, fun _ h => by subst h; cases hst⟩
  | tuple fs =>
      cases fs with
      | nil => refine ⟨⟨.unit, rfl⟩, fun _ h => by subst h; cases hst⟩
      | cons _ _ => cases v <;> cases hst
  | array _ _ | enum _ _ => cases v <;> cases hst

private theorem stepLiveOrDeinit_rel {locals : List STy} {frame : FrameCtx QVal}
    {st st' : MrFrameState} {qEnv : SEnv QVal locals} {id : LocalId}
    (hframe : FrameRel frame st.locals) (henv : EnvRel locals st.locals qEnv)
    (hstep : (match getLocal st.locals id with
      | none | some .dead => MrITree.ub
      | some (.inMem addr ty) =>
          .ret { st with stmtIdx := st.stmtIdx + 1,
                         locals := setLocal st.locals id (.inMem addr ty) }
      | some _ =>
          .ret { st with stmtIdx := st.stmtIdx + 1,
                         locals := setLocal st.locals id .uninit }) = .ret st') :
    st'.mem = st.mem ∧ FrameRel frame st'.locals ∧ EnvRel locals st'.locals qEnv := by
  cases hg : getLocal st.locals id with
  | none => rw [hg] at hstep; cases hstep
  | some sl =>
      rw [hg] at hstep
      cases sl with
      | dead => cases hstep
      | inMem addr ty =>
          cases hstep
          exact ⟨rfl, frameRel_set_same_inMem hg hframe, envRel_set_inMem id addr ty henv⟩
      | uninit =>
          cases hstep
          exact ⟨rfl,
            frameRel_set_nonInMem id .uninit (fun _ _ h => by cases h)
              (fun fp slots off ty hfr hlook =>
                absurd hg (hframe.2 fp slots id off ty hfr hlook).1) hframe,
            envRel_set_nonval id .uninit (Or.inr rfl) henv⟩
      | val v =>
          cases hstep
          exact ⟨rfl,
            frameRel_set_nonInMem id .uninit (fun _ _ h => by cases h)
              (fun fp slots off ty hfr hlook =>
                absurd hg ((hframe.2 fp slots id off ty hfr hlook).2 v)) hframe,
            envRel_set_nonval id .uninit (Or.inr rfl) henv⟩

private theorem compileAssignPlace_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {frame : FrameCtx QVal}
    {st st' : MrFrameState} {qEnv : SEnv QVal locals} {km : Mem 64}
    (hframe : FrameRel frame st.locals) (henv : EnvRel locals st.locals qEnv)
    (hmem : MemRel st.mem km)
    {ty : MrType} {dst : PlaceExpr} {rhs : ValueExpr} {v : MrVal}
    (hrhs : evalValue TargetSpec.x64 st.locals st.mem rhs = some v)
    (hstep : (match evalPlaceAddr TargetSpec.x64 st.locals st.mem dst with
      | some a =>
          match storeMrVal TargetSpec.x64 st.mem ty a v with
          | some mem' => MrITree.ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
          | none => .ub
      | none => .ub) = .ret st')
    {k : SEnv QVal locals → Expr QVal Cont rs}
    (hk : ∀ qEnv' km', FrameRel frame st'.locals → EnvRel locals st'.locals qEnv' →
      MemRel st'.mem km' → LeanQbe.T.wp Γ Q X (k qEnv') km') :
    LeanQbe.T.wp Γ Q X
      (match STy.ofMrType ty with
       | none => .hlt
       | some expected =>
           compileValue frame qEnv rhs fun ⟨actual, sv⟩ =>
             if h : actual = expected then
               compilePlaceAddr frame qEnv dst fun a => emitStoreScalar (h ▸ sv) a (k qEnv)
             else .hlt) km := by
  cases ha : evalPlaceAddr TargetSpec.x64 st.locals st.mem dst with
  | none => rw [ha] at hstep; cases hstep
  | some a =>
      rw [ha] at hstep; dsimp only at hstep
      cases hst : storeMrVal TargetSpec.x64 st.mem ty a v with
      | none => rw [hst] at hstep; cases hstep
      | some mem' =>
          rw [hst] at hstep; cases hstep
          obtain ⟨⟨expected, hs⟩, hnt⟩ := sty_ofMrType_of_storeMrVal hst
          rw [hs]
          exact compileValue_wp hframe henv hmem rhs hrhs hnt fun actual sv hv => by
            dsimp only
            have heq : actual = expected := valRel_of_evalValue_scalar hv hs hst
            subst heq
            rw [dite_eq_left rfl]
            exact compilePlaceAddr_wp hframe henv hmem dst ha fun qa hqa =>
              emitStoreScalar_wp hmem hs hv (hqa.symm ▸ hst)
                (fun km' hmem' => hk qEnv km' hframe henv hmem')

private theorem compileStmt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {stackIds : List LocalId} {mrTys : List MrType} {locals : List STy}
    {frame : FrameCtx QVal}
    {st st' : MrFrameState} {qEnv : SEnv QVal locals} {km : Mem 64}
    (hp : parseLocalTysGo stackIds 0 mrTys = some locals)
    (hslots : ∀ id, stackIds.contains id = true ↔
      ∃ fp slots off ty, frame = some (fp, slots) ∧ lookupStackSlot slots id = some (off, ty))
    (hslotTy : ∀ fp slots id off ty, frame = some (fp, slots) →
      lookupStackSlot slots id = some (off, ty) → mrTys[id]? = some ty)
    (hframe : FrameRel frame st.locals)
    (henv : EnvRel locals st.locals qEnv) (hmem : MemRel st.mem km)
    (s : Stmt) (hstep : stepStmt TargetSpec.x64 mrTys st s = .ret st')
    {k : SEnv QVal locals → Expr QVal Cont rs}
    (hk : ∀ qEnv' km', FrameRel frame st'.locals → EnvRel locals st'.locals qEnv' →
      MemRel st'.mem km' → LeanQbe.T.wp Γ Q X (k qEnv') km') :
    LeanQbe.T.wp Γ Q X (compileStmt frame qEnv s k) km := by
  cases s with
  | nop =>
      cases hstep
      exact hk qEnv km hframe henv hmem
  | storageLive id =>
      obtain ⟨hmemEq, hfr', henv'⟩ := stepLiveOrDeinit_rel hframe henv hstep
      exact hk qEnv km hfr' henv' (hmemEq.symm ▸ hmem)
  | storageDead id =>
      dsimp only [stepStmt] at hstep
      by_cases hlt : id < st.locals.length
      · rw [ite_eq_left hlt] at hstep; cases hstep
        exact hk qEnv km
          (frameRel_set_nonInMem id .dead (fun _ _ h => by cases h)
            (fun _ _ _ _ _ _ => ⟨(fun h => by cases h), (fun _ h => by cases h)⟩) hframe)
          (envRel_set_nonval id .dead (Or.inl rfl) henv) hmem
      · rw [ite_eq_right hlt] at hstep; cases hstep
  | deinit dst =>
      cases dst with
      | «local» id =>
          obtain ⟨hmemEq, hfr', henv'⟩ := stepLiveOrDeinit_rel hframe henv hstep
          exact hk qEnv km hfr' henv' (hmemEq.symm ▸ hmem)
      | _ => cases hstep
  | setDiscriminant dst tagTy tagVal =>
      dsimp only [stepStmt] at hstep
      cases ha : evalPlaceAddr TargetSpec.x64 st.locals st.mem dst with
      | none => rw [ha] at hstep; cases hstep
      | some a =>
          rw [ha] at hstep; dsimp only at hstep
          cases hst : storeMrVal TargetSpec.x64 st.mem (.int tagTy) a (.int tagTy tagVal) with
          | none => rw [hst] at hstep; cases hstep
          | some mem' =>
              rw [hst] at hstep; cases hstep
              dsimp only [compileStmt]
              exact compilePlaceAddr_wp hframe henv hmem dst ha fun qa hqa =>
                emitStoreScalar_wp (s := .int tagTy) (mv := .int tagTy tagVal)
                  (sv := .int (.imm tagVal))
                  hmem rfl ⟨rfl, rfl⟩ (hqa.symm ▸ hst)
                  (fun km' hmem' => hk qEnv km' hframe henv hmem')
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
                  | inMem addr tyMem =>
                      cases hty : mrTys[id]? with
                      | none => rw [hty] at hstep; cases hstep
                      | some ty =>
                          rw [hty] at hstep; dsimp only at hstep
                          cases hst : storeMrVal TargetSpec.x64 st.mem ty addr v with
                          | none => rw [hst] at hstep; cases hstep
                          | some mem' =>
                              rw [hst] at hstep; cases hstep
                              obtain ⟨fp, slots, off, hfr, hlook, haddr⟩ :=
                                hframe.1 id addr tyMem hg
                              have htyEq : tyMem = ty :=
                                Option.some.inj
                                  ((hslotTy fp slots id off tyMem hfr hlook).symm.trans hty)
                              subst htyEq; subst hfr
                              dsimp only [compileStmt]
                              rw [hlook]; dsimp only
                              obtain ⟨⟨expected, hs⟩, hnt⟩ := sty_ofMrType_of_storeMrVal hst
                              rw [hs]; dsimp only
                              exact compileValue_wp hframe henv hmem rhs hrhs hnt
                                fun actual sv hv => by
                                  dsimp only
                                  have heq : actual = expected :=
                                    valRel_of_evalValue_scalar hv hs hst
                                  subst heq
                                  rw [dite_eq_left rfl]
                                  by_cases hoff0 : (off == 0) = true
                                  · rw [ite_eq_left hoff0]
                                    have h0 : off = 0 := beq_iff_eq.mp hoff0
                                    subst h0
                                    have hfp : fp.val = addr := by rw [haddr]; simp
                                    exact emitStoreScalar_wp hmem hs hv (hfp.symm ▸ hst)
                                      (fun km' hmem' => hk qEnv km' hframe henv hmem')
                                  · rw [ite_eq_right hoff0]
                                    exact emitStoreScalar_wp
                                      (addr := .var (fp.val + BitVec.ofNat 64 off))
                                      hmem hs hv (haddr.symm ▸ hst)
                                      (fun km' hmem' => hk qEnv km' hframe henv hmem')
                  | uninit | val _ =>
                      cases hty : mrTys[id]? with
                      | none => rw [hty] at hstep; cases hstep
                      | some ty =>
                          rw [hty] at hstep; dsimp only at hstep
                          by_cases hht : v.hasType ty = true
                          · rw [ite_eq_left hht] at hstep; cases hstep
                            have hnotStack : ¬ stackIds.contains id = true := by
                              intro hct
                              obtain ⟨fp, slots, off, ty', hfr, hlook⟩ := (hslots id).mp hct
                              first
                              | exact absurd hg (hframe.2 fp slots id off ty' hfr hlook).1
                              | exact absurd hg ((hframe.2 fp slots id off ty' hfr hlook).2 _)
                            obtain ⟨sLoc, hloc, hsty⟩ :=
                              parseLocalTysGo_getElem? stackIds mrTys 0 hp id hty
                                (by simpa using hnotStack)
                            have hnt : ∀ xs, v ≠ .tuple xs := fun xs heq => by
                              subst heq; cases ty <;> cases hht
                            have hcompileReg : ∀ (k0 : SEnv QVal locals → Expr QVal Cont rs),
                                (∀ qEnv', FrameRel frame (setLocal st.locals id (.val v)) →
                                  EnvRel locals (setLocal st.locals id (.val v)) qEnv' →
                                  LeanQbe.T.wp Γ Q X (k0 qEnv') km) →
                                LeanQbe.T.wp Γ Q X
                                  (compileValue frame qEnv rhs fun ⟨ty', sv⟩ =>
                                    k0 (SEnv.set qEnv id ty' sv)) km := by
                              intro k0 hk0
                              exact compileValue_wp hframe henv hmem rhs hrhs hnt
                                fun sVal sv hv => by
                                  have hseq : sVal = sLoc := hasType_implies_sty hht hsty hv
                                  subst hseq
                                  refine hk0 (SEnv.set qEnv id sVal sv) ?_
                                    (envRel_set_val id henv hloc hv)
                                  exact frameRel_set_nonInMem id (.val v)
                                    (fun _ _ h => by cases h)
                                    (fun fp slots off ty' hfr hlook =>
                                      absurd ((hslots id).mpr ⟨fp, slots, off, ty', hfr, hlook⟩)
                                        hnotStack) hframe
                            cases hfr : frame with
                            | none =>
                                subst hfr; dsimp only [compileStmt]
                                exact hcompileReg k (fun qEnv' hf' he' => hk qEnv' km hf' he' hmem)
                            | some pair =>
                                rcases pair with ⟨fp, slots⟩
                                subst hfr; dsimp only [compileStmt]
                                have hnone : lookupStackSlot slots id = none := by
                                  cases hl : lookupStackSlot slots id with
                                  | none => rfl
                                  | some entry =>
                                      rcases entry with ⟨off, ty'⟩
                                      exact absurd
                                        ((hslots id).mpr ⟨fp, slots, off, ty', rfl, hl⟩)
                                        hnotStack
                                rw [hnone]
                                exact hcompileReg k (fun qEnv' hf' he' => hk qEnv' km hf' he' hmem)
                          · rw [ite_eq_right hht] at hstep; cases hstep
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
                          rw [hst] at hstep; cases hstep
                          dsimp only [compileStmt]
                          obtain ⟨⟨expected, hs⟩, hnt⟩ := sty_ofMrType_of_storeMrVal hst
                          rw [hs]; dsimp only
                          exact compileValue_wp hframe henv hmem rhs hrhs hnt
                            fun actual sv hv => by
                              dsimp only
                              have heq : actual = expected :=
                                valRel_of_evalValue_scalar hv hs hst
                              subst heq
                              rw [dite_eq_left rfl]
                              exact compileValue_wp hframe henv hmem ptrExpr hptr
                                (fun _ h => by cases h) fun _ psv hpv => by
                                  cases psv <;> try exact hpv.elim
                                  rename_i qa
                                  have hqa : qa.val = a := hpv
                                  exact emitStoreScalar_wp hmem hs hv (hqa.symm ▸ hst)
                                    (fun km' hmem' => hk qEnv km' hframe henv hmem')
                  | _ => cases hstep
          | field base idx ty =>
              exact compileAssignPlace_wp hframe henv hmem hrhs hstep hk
          | index base idxExpr elemTy bound =>
              exact compileAssignPlace_wp hframe henv hmem hrhs hstep hk
          | downcast base tagTy variant payloadTy =>
              exact compileAssignPlace_wp hframe henv hmem hrhs hstep hk

private theorem stepStmt_trichotomy (tgt : TargetSpec) (localTys : List MrType)
    (st : MrFrameState) (s : Stmt) :
    stepStmt tgt localTys st s = .ub ∨
    ∃ st', stepStmt tgt localTys st s = .ret st' ∧
      st'.bb = st.bb ∧ st'.stmtIdx = st.stmtIdx + 1 := by
  have hplace : ∀ (dst : PlaceExpr) (ty : MrType) (v : MrVal),
      (match evalPlaceAddr tgt st.locals st.mem dst with
       | some a =>
           match storeMrVal tgt st.mem ty a v with
           | some mem' => MrITree.ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
           | none => .ub
       | none => .ub) = .ub ∨
      ∃ st', (match evalPlaceAddr tgt st.locals st.mem dst with
       | some a =>
           match storeMrVal tgt st.mem ty a v with
           | some mem' => MrITree.ret { st with stmtIdx := st.stmtIdx + 1, mem := mem' }
           | none => .ub
       | none => .ub) = .ret st' ∧ st'.bb = st.bb ∧ st'.stmtIdx = st.stmtIdx + 1 := by
    intro dst ty v
    cases evalPlaceAddr tgt st.locals st.mem dst with
    | none => exact Or.inl rfl
    | some a =>
        dsimp only
        cases storeMrVal tgt st.mem ty a v with
        | none => exact Or.inl rfl
        | some _ => exact Or.inr ⟨_, rfl, rfl, rfl⟩
  cases s with
  | nop => exact Or.inr ⟨_, rfl, rfl, rfl⟩
  | storageLive id =>
      dsimp only [stepStmt]
      cases getLocal st.locals id with
      | none => exact Or.inl rfl
      | some sl =>
          cases sl with
          | dead => exact Or.inl rfl
          | inMem _ _ | uninit | val _ => exact Or.inr ⟨_, rfl, rfl, rfl⟩
  | storageDead id =>
      dsimp only [stepStmt]
      by_cases hlt : id < st.locals.length
      · rw [ite_eq_left hlt]; exact Or.inr ⟨_, rfl, rfl, rfl⟩
      · rw [ite_eq_right hlt]; exact Or.inl rfl
  | deinit dst =>
      cases dst with
      | «local» id =>
          dsimp only [stepStmt]
          cases getLocal st.locals id with
          | none => exact Or.inl rfl
          | some sl =>
              cases sl with
              | dead => exact Or.inl rfl
              | inMem _ _ | uninit | val _ => exact Or.inr ⟨_, rfl, rfl, rfl⟩
      | _ => exact Or.inl rfl
  | setDiscriminant dst tagTy tagVal =>
      exact hplace dst (.int tagTy) (.int tagTy tagVal)
  | assign dst rhs =>
      dsimp only [stepStmt]
      cases evalValue tgt st.locals st.mem rhs with
      | none => exact Or.inl rfl
      | some v =>
          dsimp only
          cases dst with
          | «local» id =>
              dsimp only
              cases getLocal st.locals id with
              | none => exact Or.inl rfl
              | some sl =>
                  cases sl with
                  | dead => exact Or.inl rfl
                  | inMem addr _ =>
                      cases localTys[id]? with
                      | none => exact Or.inl rfl
                      | some ty =>
                          dsimp only
                          cases storeMrVal tgt st.mem ty addr v with
                          | none => exact Or.inl rfl
                          | some _ => exact Or.inr ⟨_, rfl, rfl, rfl⟩
                  | uninit | val _ =>
                      cases localTys[id]? with
                      | none => exact Or.inl rfl
                      | some ty =>
                          dsimp only
                          by_cases hht : v.hasType ty = true
                          · rw [ite_eq_left hht]; exact Or.inr ⟨_, rfl, rfl, rfl⟩
                          · rw [ite_eq_right hht]; exact Or.inl rfl
          | deref ptrExpr ty =>
              dsimp only
              cases evalValue tgt st.locals st.mem ptrExpr with
              | none => exact Or.inl rfl
              | some pv =>
                  cases pv with
                  | ptr a =>
                      dsimp only
                      cases storeMrVal tgt st.mem ty a v with
                      | none => exact Or.inl rfl
                      | some _ => exact Or.inr ⟨_, rfl, rfl, rfl⟩
                  | _ => exact Or.inl rfl
          | field base idx ty => exact hplace (.field base idx ty) ty v
          | index base idxExpr elemTy bound =>
              exact hplace (.index base idxExpr elemTy bound) elemTy v
          | downcast base tagTy variant payloadTy =>
              exact hplace (.downcast base tagTy variant payloadTy) payloadTy v

private theorem compileSwitchTargets_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {numBlocks : Nat}
    {Js : Tup Cont (List.replicate numBlocks (flatTysList locals))}
    {qEnv : SEnv QVal locals} {km : Mem 64}
    {it : IntType} {v : BitVec it.bits} {d : Arg QVal it.toQbeTy} (hd : d.val = v)
    (targets : List (BitVec it.bits × BbId)) (otherwise : BbId) :
    LeanQbe.T.wp Γ Q X (jumpBlock Js (lookupSwitchTarget v targets otherwise) qEnv) km →
    LeanQbe.T.wp Γ Q X (compileSwitchTargets Js qEnv it d targets otherwise) km := by
  induction targets with
  | nil => intro h; exact h
  | cons hdTgt rest ih =>
      rcases hdTgt with ⟨pat, tgt⟩
      intro h
      dsimp only [compileSwitchTargets, lookupSwitchTarget] at h ⊢
      constructor
      · intro heq
        have hvb : (v == pat) = true := by
          dsimp only [LeanQbe.T.liftCmp, CmpOp.evalBits] at heq
          rw [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm] at heq
          exact beq_iff_eq.mpr (hd.symm.trans (of_decide_eq_true heq))
        rw [ite_eq_left hvb] at h
        exact h
      · intro hne
        have hvb : ¬ (v == pat) = true := by
          dsimp only [LeanQbe.T.liftCmp, CmpOp.evalBits] at hne
          rw [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm] at hne
          intro hvEq
          exact of_decide_eq_false hne (hd.trans (beq_iff_eq.mp hvEq))
        rw [ite_eq_right hvb] at h
        exact ih h

private theorem compileArgList_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {locals : List STy} {frame : FrameCtx QVal} {mrEnv : MrLocalEnv} {qEnv : SEnv QVal locals}
    {mm : MrMem} {km : Mem 64}
    (hframe : FrameRel frame mrEnv)
    (henv : EnvRel locals mrEnv qEnv) (hmem : MemRel mm km) (paramTys : List STy) :
    ∀ (argExprs : List ValueExpr) {mrArgs : List MrVal}
      {k : Tup (Arg QVal) (flatTysList paramTys) → Expr QVal Cont rs},
      evalValueList TargetSpec.x64 mrEnv mm argExprs = some mrArgs →
      (mrArgs.length = paramTys.length ∧
        ∀ i (h1 : i < mrArgs.length) (h2 : i < paramTys.length),
          mrArgs[i].hasType paramTys[i].toMrType = true) →
      (∀ argTup, ValsRel paramTys mrArgs (vals argTup) → LeanQbe.T.wp Γ Q X (k argTup) km) →
      LeanQbe.T.wp Γ Q X (compileArgList frame qEnv paramTys argExprs k) km := by
  induction paramTys with
  | nil =>
      intro argExprs mrArgs k heval ⟨hlen, _⟩ hk
      cases argExprs with
      | nil =>
          rw [evalValueList] at heval; cases heval
          exact hk () trivial
      | cons _ _ =>
          rw [evalValueList] at heval
          cases h1 : evalValue TargetSpec.x64 mrEnv mm _ <;> rw [h1] at heval
          · cases heval
          · cases h2 : evalValueList TargetSpec.x64 mrEnv mm _ <;> rw [h2] at heval
            · cases heval
            · cases heval; simp at hlen
  | cons s rest ih =>
      intro argExprs mrArgs k heval ⟨hlen, hall⟩ hk
      cases argExprs with
      | nil => rw [evalValueList] at heval; cases heval; simp at hlen
      | cons e es =>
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
                  exact compileValue_wp hframe henv hmem e h1 hnt fun s' sv hv => by
                    dsimp only
                    have hseq : s' = s := hasType_implies_sty h0 hsOf hv
                    subst hseq
                    rw [dite_eq_left rfl]
                    exact ih es h2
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
    {sigs : List CompiledSig} {retTy : STy} {hret : retTy.flatTys = rs}
    {retLocal : LocalId} {frame : FrameCtx QVal}
    {JsAll : Tup Cont (List.replicate numBlocks (flatTysList locals))}
    (blks : List BasicBlock) :
    ∀ (Js : Tup Cont (List.replicate blks.length (flatTysList locals))),
      Closed Γ Q X (compileBlocks sigs retTy hret retLocal frame JsAll blks) Js →
      ∀ (idx : BbId) (blk : BasicBlock),
        blks[idx]? = some blk →
        ∃ (j : Cont (flatTysList locals)),
          lookupRepLabel blks.length Js idx = some j ∧
          ∀ (xs : Tup QVal (flatTysList locals)) (km : Mem 64),
            LeanQbe.T.wp Γ Q X
              (compileBlockFrom sigs retTy hret retLocal frame JsAll (SEnv.unpack locals xs)
                blk.stmts blk.term) km →
            j xs km := by
  induction blks with
  | nil => intro _ _ _ _ h; simp at h
  | cons blk0 rest ih =>
      intro (j0, js) hc idx blk h
      dsimp only [compileBlocks, Closed] at hc
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨j0, rfl, hc.1⟩
      | succ k => exact ih js hc.2 k blk h

private theorem computeFrameSlotsGo_meta (tgt : TargetSpec) (localTys : List MrType)
    (ids : List LocalId) :
    ∀ (cursor : Nat) (slots : List StackSlot) (tot : Nat),
      computeFrameSlotsGo tgt localTys cursor ids = some (slots, tot) →
      slots.map Prod.fst = ids ∧
      ∀ s ∈ slots, localTys[s.1]? = some s.2.2 := by
  induction ids with
  | nil => intro _ _ _ h; cases h; exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons id rest ih =>
      intro cursor slots tot h
      unfold computeFrameSlotsGo at h
      cases ht : localTys[id]? with
      | none => rw [ht] at h; cases h
      | some ty =>
          rw [ht] at h; dsimp only [Option.bind] at h
          cases hr : computeFrameSlotsGo tgt localTys _ rest with
          | none => rw [hr] at h; cases h
          | some p =>
              rcases p with ⟨sl, tot0⟩
              rw [hr] at h; cases h
              obtain ⟨hmap, hall⟩ := ih _ sl tot0 hr
              refine ⟨by simp [hmap], fun s hs => ?_⟩
              rcases List.mem_cons.mp hs with rfl | htl
              · exact ht
              · exact hall s htl

private theorem lookupStackSlot_mem_iff {slots : List StackSlot} {id : LocalId} :
    (∃ off ty, lookupStackSlot slots id = some (off, ty)) ↔ id ∈ slots.map Prod.fst := by
  constructor
  · intro ⟨off, ty, hl⟩
    unfold lookupStackSlot at hl
    cases hf : slots.find? (fun s => s.1 == id) with
    | none => rw [hf] at hl; cases hl
    | some s =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpred : (s.1 == id) = true :=
          List.find?_some (p := fun (x : StackSlot) => x.1 == id) hf
        exact List.mem_map.mpr ⟨s, hmem, beq_iff_eq.mp hpred⟩
  · intro hmem
    obtain ⟨s, hs, hfst⟩ := List.mem_map.mp hmem
    have hne : (slots.find? (fun x => x.1 == id)).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨s, hs, beq_iff_eq.mpr hfst⟩
    cases hf : slots.find? (fun x => x.1 == id) with
    | none => rw [hf] at hne; cases hne
    | some entry => exact ⟨entry.2.1, entry.2.2, by simp [lookupStackSlot, hf]⟩

private theorem lookupStackSlot_in_slots {slots : List StackSlot} {id : LocalId}
    {off : Nat} {ty : MrType} (hl : lookupStackSlot slots id = some (off, ty)) :
    (id, off, ty) ∈ slots := by
  unfold lookupStackSlot at hl
  cases hf : slots.find? (fun s => s.1 == id) with
  | none => rw [hf] at hl; cases hl
  | some s =>
      rw [hf] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      have hpred : s.1 = id :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : StackSlot) => x.1 == id) hf)
      have hmem := List.mem_of_find?_eq_some hf
      rcases s with ⟨s1, s2, s3⟩
      dsimp only at hpred hl
      cases hl; subst hpred
      exact hmem

private theorem parseFunc_meta {f : MrFunc} {pf : ParsedFunc} (hp : parseFunc f = some pf) :
    pf.func = f ∧
    parseLocalTysGo f.stackLocals 0 f.locals = some pf.localTys ∧
    lookupArgTys pf.localTys f.args = some pf.argTys ∧
    (∃ retMrTy, f.locals[f.retLocal]? = some retMrTy ∧ STy.ofMrType retMrTy = some pf.retTy) ∧
    (∀ id, f.stackLocals.contains id = true ↔
      ∃ off ty, lookupStackSlot pf.frameSlots id = some (off, ty)) ∧
    (∀ id off ty, lookupStackSlot pf.frameSlots id = some (off, ty) →
      f.locals[id]? = some ty) ∧
    (∀ id ∈ f.args, ¬ f.stackLocals.contains id = true) := by
  rcases pf with ⟨gf, lt, atys, rt, fslots, fsize⟩
  dsimp only at hp ⊢
  unfold parseFunc at hp
  cases hfl : computeFrameLayout TargetSpec.x64 f with
  | none => rw [hfl] at hp; cases hp
  | some fl =>
      rw [hfl] at hp; dsimp only [Option.bind] at hp
      cases hlt : parseLocalTysGo f.stackLocals 0 f.locals with
      | none => rw [hlt] at hp; cases hp
      | some lt0 =>
          rw [hlt] at hp; dsimp only [Option.bind] at hp
          cases hrm : f.locals[f.retLocal]? with
          | none => rw [hrm] at hp; cases hp
          | some rmty =>
              rw [hrm] at hp; dsimp only [Option.bind] at hp
              cases hrt : STy.ofMrType rmty with
              | none => rw [hrt] at hp; cases hp
              | some rt0 =>
                  rw [hrt] at hp; dsimp only [Option.bind] at hp
                  cases ha : lookupArgTys lt0 f.args with
                  | none => rw [ha] at hp; cases hp
                  | some at0 =>
                      rw [ha] at hp; dsimp only [Option.bind] at hp
                      by_cases hcond : (f.start < f.blocks.length &&
                          LeanQbe.T.listNodup f.stackLocals &&
                          f.args.all (fun id => !f.stackLocals.contains id)) = true
                      · rw [ite_eq_left hcond] at hp
                        simp only [Option.some.injEq, ParsedFunc.mk.injEq] at hp
                        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hp
                        unfold computeFrameLayout at hfl
                        cases hgo :
                            computeFrameSlotsGo TargetSpec.x64 f.locals 0 f.stackLocals with
                        | none => rw [hgo] at hfl; cases hfl
                        | some pair =>
                            rcases pair with ⟨sl, tot⟩
                            rw [hgo] at hfl
                            simp only [Option.map_some, Option.some.injEq] at hfl
                            subst hfl
                            obtain ⟨hmap, hall⟩ :=
                              computeFrameSlotsGo_meta TargetSpec.x64 f.locals f.stackLocals
                                0 sl tot hgo
                            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                              Bool.not_eq_true'] at hcond
                            refine ⟨rfl, rfl, ha, ⟨rmty, rfl, hrt⟩, ?_, ?_, ?_⟩
                            · intro id
                              rw [lookupStackSlot_mem_iff, hmap]
                              simp
                            · intro id off ty hl
                              exact hall (id, off, ty) (lookupStackSlot_in_slots hl)
                            · intro id hid hct
                              have := hcond.2 id hid
                              rw [hct] at this; cases this
                      · rw [ite_eq_right hcond] at hp; cases hp

private theorem compileTerm_wp {sigs : List CompiledSig} {calleeEnv : MrFnEnv}
    {Γ : Env} {pf : ParsedFunc} {frame : FrameCtx QVal} {numBlocks : Nat}
    {Js : Tup Cont (List.replicate numBlocks (flatTysList pf.localTys))}
    {Inv : MrFrameState → Prop}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {Q' : Post pf.retTy.flatTys} {X : XPost}
    {retMrTy : MrType}
    (hpLocs : parseLocalTysGo pf.func.stackLocals 0 pf.func.locals = some pf.localTys)
    (hretMr : pf.func.locals[pf.func.retLocal]? = some retMrTy)
    (hretSty : STy.ofMrType retMrTy = some pf.retTy)
    (hslots : ∀ id, pf.func.stackLocals.contains id = true ↔
      ∃ fp slots off ty, frame = some (fp, slots) ∧ lookupStackSlot slots id = some (off, ty))
    (hslotTy : ∀ fp slots id off ty, frame = some (fp, slots) →
      lookupStackSlot slots id = some (off, ty) → pf.func.locals[id]? = some ty)
    (hcallees : EnvCalleeOk sigs calleeEnv Γ)
    (hJumpInv : ∀ (target : BbId) (mrLocs' : MrLocalEnv) (mm' : MrMem)
      (qEnv : SEnv QVal pf.localTys) (km' : Mem 64),
      Inv ⟨target, 0, mrLocs', mm'⟩ → FrameRel frame mrLocs' →
      EnvRel pf.localTys mrLocs' qEnv → MemRel mm' km' →
      LeanQbe.T.wp Γ Q' X (jumpBlock Js target qEnv) km')
    (hQ : ∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' rv km')
    (hX : ∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km')
    {st : MrFrameState} {term : Terminator}
    (hstep : (stepTerm TargetSpec.x64 pf.func st term).wp
      (fun out =>
        match out with
        | .next st' => Inv st'
        | .call callee args dest nextBb locals mem =>
            ∃ P E, calleeEnv callee args mem P E ∧
              (∀ rv mem', P rv mem' →
                ∃ ty, pf.func.locals[dest]? = some ty ∧ rv.hasType ty = true ∧
                  Inv ⟨nextBb, 0, setLocal locals dest (.val rv), mem'⟩) ∧
              (∀ mem', E mem' → A mem')
        | .returned v mem => Q v mem)
      (A st.mem))
    {qEnv : SEnv QVal pf.localTys} {km' : Mem 64}
    (hfr' : FrameRel frame st.locals)
    (henv : EnvRel pf.localTys st.locals qEnv)
    (hmem' : MemRel st.mem km') :
    LeanQbe.T.wp Γ Q' X
      (compileTerm sigs pf.retTy rfl pf.func.retLocal frame Js qEnv term) km' := by
  cases term with
  | goto target =>
      exact hJumpInv target st.locals st.mem qEnv km' hstep hfr' henv hmem'
  | switchInt discr it targets otherwise =>
      dsimp only [stepTerm] at hstep
      cases hd : evalValue TargetSpec.x64 st.locals st.mem discr with
      | none => rw [hd] at hstep; exact False.elim hstep
      | some dv =>
          rw [hd] at hstep
          cases dv with
          | int it' v =>
              dsimp only at hstep
              by_cases heq : it' = it
              · subst it'
                rw [dite_eq_left rfl] at hstep
                dsimp only [MrITree.wp] at hstep
                dsimp only [compileTerm]
                exact compileValue_wp hfr' henv hmem' discr hd (fun _ h => by cases h)
                  fun _ sv hv => by
                    cases sv with
                    | int d =>
                        obtain ⟨rfl, hqv⟩ := hv
                        dsimp only [SVal.eval, SVal.toTup, vals] at hqv
                        change LeanQbe.T.wp Γ Q' X
                          (if h : it = it then
                            compileSwitchTargets Js qEnv it (h ▸ d) targets otherwise
                           else .hlt) km'
                        rw [dite_eq_left rfl]
                        apply compileSwitchTargets_wp hqv targets otherwise
                        exact hJumpInv _ st.locals st.mem qEnv km' hstep hfr' henv hmem'
                    | _ => exact hv.elim
              · rw [dite_eq_right heq] at hstep; exact False.elim hstep
          | _ => exact False.elim hstep
  | call callee argExprs dest nextBb =>
      dsimp only [stepTerm] at hstep
      by_cases hdestCond :
          (dest < st.locals.length && !pf.func.stackLocals.contains dest) = true
      · rw [ite_eq_left hdestCond] at hstep
        have hnotStack : ¬ pf.func.stackLocals.contains dest = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdestCond
          rw [hdestCond.2]; simp
        cases hargsEval : evalValueList TargetSpec.x64 st.locals st.mem argExprs with
        | none => rw [hargsEval] at hstep; exact False.elim hstep
        | some mrArgs =>
            rw [hargsEval] at hstep
            dsimp only [MrITree.wp] at hstep
            obtain ⟨P, E, hcall, hP, hE⟩ := hstep
            obtain ⟨paramTys, calleeRetTy, hlook, hlenA, htyA, hΓ⟩ :=
              hcallees callee mrArgs st.mem P E hcall
            dsimp only [compileTerm]
            rw [hlook]
            exact compileArgList_wp hfr' henv hmem' paramTys argExprs hargsEval
              ⟨hlenA, htyA⟩ fun argTup hvalArgs => by
                refine ⟨
                  fun rv km'' =>
                    ∃ mv mm'', ValRel calleeRetTy mv rv ∧ MemRel mm'' km'' ∧ P mv mm'',
                  fun sym cs _ km'' =>
                    sym = mrAbortSym ∧ cs = [] ∧ ∃ mm'', MemRel mm'' km'' ∧ E mm'',
                  hΓ (vals argTup) km' hvalArgs hmem',
                  fun rv km'' ⟨mv, mm'', hrv, hmem'', hp⟩ => ?_,
                  fun sym cs _ km'' ⟨hsym, hcs, mm'', hmem'', he⟩ => ?_⟩
                · obtain ⟨ty, hty, hht, hnext⟩ := hP mv mm'' hp
                  obtain ⟨sDest, hsDest, hsty⟩ :=
                    parseLocalTysGo_getElem? pf.func.stackLocals pf.func.locals 0 hpLocs
                      dest hty (by simpa using hnotStack)
                  have hsEq : calleeRetTy = sDest := hasType_implies_sty hht hsty hrv
                  have hlocDest : pf.localTys[dest]? = some calleeRetTy := hsEq ▸ hsDest
                  have hfrNext : FrameRel frame (setLocal st.locals dest (.val mv)) :=
                    frameRel_set_nonInMem dest (.val mv)
                      (fun _ _ h => by cases h)
                      (fun fp slots off ty' hf hl =>
                        absurd ((hslots dest).mpr ⟨fp, slots, off, ty', hf, hl⟩) hnotStack) hfr'
                  exact hJumpInv nextBb (setLocal st.locals dest (.val mv)) mm''
                    (SEnv.set qEnv dest calleeRetTy (SVal.ofTup calleeRetTy rv)) km''
                    hnext hfrNext
                    (envRel_set_val dest henv hlocDest (by rwa [sVal_ofTup_eval]))
                    hmem''
                · subst hsym; cases hcs
                  exact hX mm'' km'' hmem'' (hE mm'' he)
      · rw [ite_eq_right hdestCond] at hstep; exact False.elim hstep
  | ret =>
      dsimp only [stepTerm] at hstep
      cases hg : getLocal st.locals pf.func.retLocal with
      | none => rw [hg] at hstep; exact False.elim hstep
      | some sl =>
          rw [hg] at hstep
          cases sl with
          | dead | uninit => exact False.elim hstep
          | inMem addr tyMem =>
              rw [hretMr] at hstep; dsimp only at hstep
              cases hld : loadMrVal TargetSpec.x64 st.mem tyMem addr with
              | none => rw [hld] at hstep; exact False.elim hstep
              | some rv =>
                  rw [hld] at hstep; dsimp only [MrITree.wp] at hstep
                  obtain ⟨fp, slots, off, hfr, hlook, haddr⟩ :=
                    hfr'.1 pf.func.retLocal addr tyMem hg
                  have htyEq : tyMem = retMrTy :=
                    Option.some.inj
                      ((hslotTy fp slots pf.func.retLocal off tyMem hfr hlook).symm.trans hretMr)
                  subst htyEq; subst hfr
                  dsimp only [compileTerm]
                  rw [hlook]; dsimp only; rw [hretSty]; dsimp only
                  rw [dite_eq_left rfl]
                  by_cases hoff0 : (off == 0) = true
                  · rw [ite_eq_left hoff0]
                    have h0 : off = 0 := beq_iff_eq.mp hoff0
                    subst h0
                    have hfp : fp.val = addr := by rw [haddr]; simp
                    exact emitLoadScalar_wp hmem' hretSty (hfp.symm ▸ hld) fun sv hrel =>
                      hQ rv sv.eval st.mem km' hrel hmem' hstep
                  · rw [ite_eq_right hoff0]
                    exact emitLoadScalar_wp (addr := .var (fp.val + BitVec.ofNat 64 off))
                      hmem' hretSty (haddr.symm ▸ hld) fun sv hrel =>
                        hQ rv sv.eval st.mem km' hrel hmem' hstep
          | val rv =>
              rw [hretMr] at hstep; dsimp only at hstep
              by_cases hht : rv.hasType retMrTy = true
              · rw [ite_eq_left hht] at hstep
                dsimp only [MrITree.wp] at hstep
                have hnotStack : ¬ pf.func.stackLocals.contains pf.func.retLocal = true := by
                  intro hct
                  obtain ⟨fp, slots, off, ty', hfr, hlook⟩ :=
                    (hslots pf.func.retLocal).mp hct
                  exact absurd hg ((hfr'.2 fp slots pf.func.retLocal off ty' hfr hlook).2 rv)
                obtain ⟨sRet, sv, hqget, hrel⟩ := envRel_get? pf.func.retLocal henv hg
                obtain ⟨sDecl, _, hsty⟩ :=
                  parseLocalTysGo_getElem? pf.func.stackLocals pf.func.locals 0 hpLocs
                    pf.func.retLocal hretMr (by simpa using hnotStack)
                have hsEq : sRet = pf.retTy :=
                  (hasType_implies_sty hht hsty hrel).trans
                    (Option.some.inj (hsty.symm.trans hretSty))
                subst hsEq
                cases hfr : frame with
                | none =>
                    dsimp only [compileTerm]
                    rw [hqget]; dsimp only; rw [dite_eq_left rfl]
                    exact hQ rv sv.eval st.mem km' hrel hmem' hstep
                | some pair =>
                    rcases pair with ⟨fp, slots⟩
                    have hnone : lookupStackSlot slots pf.func.retLocal = none := by
                      cases hl : lookupStackSlot slots pf.func.retLocal with
                      | none => rfl
                      | some entry =>
                          rcases entry with ⟨off, ty'⟩
                          exact absurd
                            ((hslots pf.func.retLocal).mpr ⟨fp, slots, off, ty', hfr, hl⟩)
                            hnotStack
                    dsimp only [compileTerm]
                    rw [hnone]; dsimp only
                    rw [hqget]; dsimp only; rw [dite_eq_left rfl]
                    exact hQ rv sv.eval st.mem km' hrel hmem' hstep
              · rw [ite_eq_right hht] at hstep; exact False.elim hstep
  | abort =>
      exact hX st.mem km' hmem' hstep
  | unreachable =>
      exact False.elim hstep

private theorem compileParsedBody_sound_core {sigs : List CompiledSig} {calleeEnv : MrFnEnv}
    {Γ : Env} {pf : ParsedFunc} {frame : FrameCtx QVal}
    (hparse : parseFunc pf.func = some pf)
    (hframeShape : match frame with
      | some (_, slots) => slots = pf.frameSlots
      | none => pf.frameSlots = [])
    (hcallees : EnvCalleeOk sigs calleeEnv Γ)
    {mrLocs : MrLocalEnv} {qEnv0 : SEnv QVal pf.localTys}
    {mm : MrMem} {km : Mem 64}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {Q' : Post pf.retTy.flatTys} {X : XPost}
    (hfr0 : FrameRel frame mrLocs)
    (henv0 : EnvRel pf.localTys mrLocs qEnv0)
    (hmem : MemRel mm km)
    (hse : MrSafeExec TargetSpec.x64 calleeEnv pf.func Q A ⟨pf.func.start, 0, mrLocs, mm⟩)
    (hQ : ∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' rv km')
    (hX : ∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km') :
    LeanQbe.T.wp Γ Q' X
      (.group (sig := List.replicate pf.func.blocks.length (flatTysList pf.localTys))
        (fun Js => compileBlocks sigs pf.retTy rfl pf.func.retLocal frame Js pf.func.blocks)
        (fun Js => jumpBlock Js pf.func.start qEnv0)) km := by
  obtain ⟨_, hpLocs, _, ⟨retMrTy, hretMr, hretSty⟩, hslots0, hslotTy0, _⟩ := parseFunc_meta hparse
  have hslots : ∀ id, pf.func.stackLocals.contains id = true ↔
      ∃ fp slots off ty, frame = some (fp, slots) ∧ lookupStackSlot slots id = some (off, ty) := by
    intro id; rw [hslots0 id]
    cases frame with
    | none =>
        dsimp only at hframeShape; rw [hframeShape]
        exact ⟨(fun ⟨_, _, hl⟩ => by cases hl), (fun ⟨_, _, _, _, hf, _⟩ => by cases hf)⟩
    | some pair =>
        rcases pair with ⟨fp, slots⟩
        dsimp only at hframeShape; subst hframeShape
        exact ⟨(fun ⟨off, ty, hl⟩ => ⟨fp, pf.frameSlots, off, ty, rfl, hl⟩),
               (fun ⟨_, _, off, ty, hf, hl⟩ => by cases hf; exact ⟨off, ty, hl⟩)⟩
  have hslotTy : ∀ fp slots id off ty, frame = some (fp, slots) →
      lookupStackSlot slots id = some (off, ty) → pf.func.locals[id]? = some ty := by
    intro fp slots id off ty hf hl
    rcases frame with _ | ⟨fp0, slots0⟩
    · cases hf
    · cases hf; dsimp only at hframeShape; subst hframeShape; exact hslotTy0 id off ty hl
  intro Js hClosed
  let Inv (st : MrFrameState) : Prop :=
    ∃ (blk : BasicBlock),
      pf.func.blocks[st.bb]? = some blk ∧
      st.stmtIdx ≤ blk.stmts.length ∧
      ∀ (qEnv : SEnv QVal pf.localTys) (km' : Mem 64),
        FrameRel frame st.locals →
        EnvRel pf.localTys st.locals qEnv →
        MemRel st.mem km' →
        LeanQbe.T.wp Γ Q' X
          (compileBlockFrom sigs pf.retTy rfl pf.func.retLocal frame Js qEnv
            (blk.stmts.drop st.stmtIdx) blk.term) km'
  have hJumpInv : ∀ (target : BbId) (mrLocs' : MrLocalEnv) (mm' : MrMem)
      (qEnv : SEnv QVal pf.localTys) (km' : Mem 64),
      Inv ⟨target, 0, mrLocs', mm'⟩ →
      FrameRel frame mrLocs' →
      EnvRel pf.localTys mrLocs' qEnv →
      MemRel mm' km' →
      LeanQbe.T.wp Γ Q' X (jumpBlock Js target qEnv) km' := by
    intro target mrLocs' mm' qEnv km' ⟨tblk, htb, _, hwpBlk⟩ hfr' henv hmem'
    dsimp only [jumpBlock]
    obtain ⟨j, hj, hcl⟩ := closed_compileBlocks_get pf.func.blocks Js hClosed target tblk htb
    rw [hj]
    apply hcl (vals (SEnv.pack qEnv)) km'
    exact hwpBlk _ km' hfr'
      (envRel_of_pack_eq (sEnv_pack_unpack pf.localTys _).symm henv) hmem'
  have hInv : Inv ⟨pf.func.start, 0, mrLocs, mm⟩ := by
    apply hse Inv
    intro st hstep
    unfold step at hstep
    cases hblk : pf.func.blocks[st.bb]? with
    | none => rw [hblk] at hstep; exact False.elim hstep
    | some blk =>
        rw [hblk] at hstep; dsimp only at hstep
        cases hs : blk.stmts[st.stmtIdx]? with
        | some stmt =>
            rw [hs] at hstep; dsimp only at hstep
            have hlt : st.stmtIdx < blk.stmts.length := (List.getElem?_eq_some_iff.mp hs).1
            rcases stepStmt_trichotomy TargetSpec.x64 pf.func.locals st stmt with
              hub | ⟨st', hst, hbb'⟩
            · rw [hub] at hstep; exact False.elim hstep
            · rw [hst] at hstep
              dsimp only [MrITree.bind, MrITree.wp] at hstep
              obtain ⟨blk', hblk', _, hwp'⟩ := hstep
              have hblkEq : blk' = blk := by
                rw [hbb'.1, hblk] at hblk'; exact Option.some.inj hblk'.symm
              subst blk'
              refine ⟨blk, hblk, Nat.le_of_lt hlt, fun qEnv km' hfr' henv hmem' => ?_⟩
              have hdrop : blk.stmts.drop st.stmtIdx = stmt :: blk.stmts.drop (st.stmtIdx + 1) := by
                rw [List.drop_eq_getElem_cons hlt]
                exact congrArg (· :: _)
                  (Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hs))
              rw [hdrop]; dsimp only [compileBlockFrom]
              exact compileStmt_wp hpLocs hslots hslotTy hfr' henv hmem' stmt hst
                fun qEnv' km'' hfr'' henv' hmem'' =>
                  hbb'.2 ▸ hwp' qEnv' km'' hfr'' henv' hmem''
        | none =>
            rw [hs] at hstep; dsimp only at hstep
            by_cases hlenBeq : (st.stmtIdx == blk.stmts.length) = true
            · rw [ite_eq_left hlenBeq] at hstep
              have hlenEq : st.stmtIdx = blk.stmts.length := beq_iff_eq.mp hlenBeq
              refine ⟨blk, hblk, Nat.le_of_eq hlenEq, fun qEnv km' hfr' henv hmem' => ?_⟩
              rw [hlenEq, List.drop_length]; dsimp only [compileBlockFrom]
              exact compileTerm_wp hpLocs hretMr hretSty hslots hslotTy hcallees
                hJumpInv hQ hX hstep hfr' henv hmem'
            · rw [ite_eq_right hlenBeq] at hstep; exact False.elim hstep
  exact hJumpInv pf.func.start mrLocs mm qEnv0 km hInv hfr0 henv0 hmem

/-- **Frame-Aware Demonic Refinement (`compileParsedBody_sound_frame`, `<= std3`).**
For stack-frame functions (`pf.hasFrame = true`), transfers `MrWpFrame` at `frameBase` to
`LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf)` with trailing frame-pointer argument. -/
theorem compileParsedBody_sound_frame {sigs : List CompiledSig} {calleeEnv : MrFnEnv} {Γ : Env}
    {pf : ParsedFunc}
    (hparse : parseFunc pf.func = some pf)
    (hhas : pf.hasFrame = true)
    (hcallees : EnvCalleeOk sigs calleeEnv Γ)
    {args : List MrVal} {xs : Tup QVal pf.qbeArgTys}
    {mm : MrMem} {km : Mem 64}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {Q' : Post pf.retTy.flatTys} {X : XPost}
    (hargs : ValsRel pf.argTys args
      (tupSplit (flatTysList pf.argTys)
        (cast (by simp [ParsedFunc.qbeArgTys, hhas]) xs :
          Tup QVal (flatTysList pf.argTys ++ [i64]))).1)
    (hmem : MemRel mm km)
    (hwp : MrWpFrame TargetSpec.x64 calleeEnv pf.func pf.frameSlots
      ((tupSplit (flatTysList pf.argTys)
        (cast (by simp [ParsedFunc.qbeArgTys, hhas]) xs :
          Tup QVal (flatTysList pf.argTys ++ [i64]))).2 : BitVec 64 × Unit).1
      args mm Q A)
    (hQ : ∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' rv km')
    (hX : ∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km') :
    LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf) xs km Q' X := by
  unfold LeanQbe.T.Func.wp compileParsedBody
  rw [dite_eq_left hhas]
  let xs' : Tup QVal (flatTysList pf.argTys ++ [i64]) :=
    cast (by simp [ParsedFunc.qbeArgTys, hhas]) xs
  let split := tupSplit (flatTysList pf.argTys) xs'
  let fp : BitVec 64 := (split.2 : BitVec 64 × Unit).1
  have hfr0 : FrameRel (some (.var fp, pf.frameSlots))
      (initLocalsWithFrame pf.func pf.frameSlots fp args) := by
    have h := frameRel_initFromArgsWithFrame (fp := .var fp) (args := args) hparse
    simpa [hhas] using h
  exact compileParsedBody_sound_core hparse rfl hcallees hfr0
    (envRel_initFromArgsWithFrame fp hparse hargs) hmem hwp hQ hX

/-- **Core End-to-End Demonic Refinement Theorem (`compileParsedBody_sound`, `<= std3`).**
If register-only `pf.func` (`pf.frameSlots = []`) is UB-free under `MrWp TargetSpec.x64 calleeEnv`
with return postcondition `Q` and abort postcondition `A`, and `calleeEnv` refines `Γ` on `sigs`,
then the compiled `LeanQbe.T.Func` satisfies `LeanQbe.T.Func.wp Γ` with `Q'` and `X`! -/
theorem compileParsedBody_sound {sigs : List CompiledSig} {calleeEnv : MrFnEnv} {Γ : Env}
    {pf : ParsedFunc}
    (hparse : parseFunc pf.func = some pf)
    (hnoFrame : pf.frameSlots = [])
    (hcallees : EnvCalleeOk sigs calleeEnv Γ)
    {args : List MrVal} {xs : Tup QVal pf.qbeArgTys}
    {mm : MrMem} {km : Mem 64}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {Q' : Post pf.retTy.flatTys} {X : XPost}
    (hargs : ValsRel pf.argTys args
      (cast (by simp [ParsedFunc.qbeArgTys, ParsedFunc.hasFrame, hnoFrame]) xs))
    (hmem : MemRel mm km)
    (hwp : MrWp TargetSpec.x64 calleeEnv pf.func args mm Q A)
    (hQ : ∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' rv km')
    (hX : ∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km') :
    LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf) xs km Q' X := by
  have hnotHas : ¬ pf.hasFrame = true := by simp [ParsedFunc.hasFrame, hnoFrame]
  unfold LeanQbe.T.Func.wp compileParsedBody
  rw [dite_eq_right hnotHas]
  have hfr0 : FrameRel (none : FrameCtx QVal) (initLocals pf.func args) := by
    have h := frameRel_initFromArgsWithFrame (fp := .imm 0#64) (args := args) hparse
    simpa [ParsedFunc.hasFrame, initLocalsWithFrame, initLocals, hnoFrame] using h
  exact compileParsedBody_sound_core hparse hnoFrame hcallees hfr0
    (envRel_initFromArgs hparse hnoFrame hargs) hmem hwp hQ hX

/-- **Headline Single-Function Refinement (`compileFunc_sound`, `<= std3`).**
If `compileFunc sigs f = some fn` with `f.stackLocals = []`, then `fn.Wf` holds and any `MrWp`
proof for `f` transfers to `LeanQbe.T.Func.wp Γ fn.body`. -/
theorem compileFunc_sound {sigs : List CompiledSig} {calleeEnv : MrFnEnv} {Γ : Env}
    {f : MrFunc} {fn : Fn}
    (hcomp : compileFunc sigs f = some fn)
    (hnoStack : f.stackLocals = [])
    (hcallees : EnvCalleeOk sigs calleeEnv Γ) :
    fn.Wf ∧
    ∃ (pf : ParsedFunc) (hnoFrame : pf.frameSlots = []),
      parseFunc f = some pf ∧
      fn = compileParsedFn sigs pf ∧
      ∀ {args : List MrVal} {xs : Tup QVal pf.qbeArgTys}
        {mm : MrMem} {km : Mem 64}
        {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
        {Q' : Post pf.retTy.flatTys} {X : XPost},
        ValsRel pf.argTys args
          (cast (by simp [ParsedFunc.qbeArgTys, ParsedFunc.hasFrame, hnoFrame]) xs) →
        MemRel mm km →
        MrWp TargetSpec.x64 calleeEnv f args mm Q A →
        (∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' rv km') →
        (∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km') →
        LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf) xs km Q' X := by
  unfold compileFunc at hcomp
  simp only [Option.map_eq_some_iff] at hcomp
  obtain ⟨pf, hparse, rfl⟩ := hcomp
  obtain ⟨hfuncEq, _, _, _, hslots, _, _⟩ := parseFunc_meta hparse
  have hnoFrame : pf.frameSlots = [] := by
    cases hfs : pf.frameSlots with
    | nil => rfl
    | cons s _ =>
        have hct : f.stackLocals.contains s.1 = true :=
          (hslots s.1).mpr ⟨s.2.1, s.2.2, by simp [lookupStackSlot, hfs]⟩
        rw [hnoStack] at hct; cases hct
  refine ⟨compileParsedFn_wf sigs pf, pf, hnoFrame, hparse, rfl, fun hargs hmem hwp hQ hX =>
    compileParsedBody_sound (hfuncEq.symm ▸ hparse) hnoFrame hcallees hargs hmem
      (hfuncEq.symm ▸ hwp) hQ hX⟩

/-! ## 6. Acyclic Multi-Function Program Refinement (`compileProgram_sound`) -/

/-- Arguments match the declared parameter types of `f`. -/
@[expose] def argsMatchFunc (f : MrFunc) (args : List MrVal) : Prop :=
  args.length = f.args.length ∧
  ∀ i (h1 : i < args.length) (h2 : i < f.args.length),
    ∃ ty, f.locals[f.args[i]]? = some ty ∧ args[i].hasType ty = true

/-- Callees-first MiniRust environment accumulated across a list of functions (register-only
callees, matching the direct-call ABI). -/
@[expose] def mrFuncsEnv : List MrFunc → MrFnEnv
  | [] => MrFnEnv.empty
  | f :: rest =>
      fun name args mm Q A =>
        if name = f.name ∧ f.stackLocals = [] then
          argsMatchFunc f args ∧ MrWp TargetSpec.x64 (mrFuncsEnv rest) f args mm Q A
        else
          mrFuncsEnv rest name args mm Q A

/-- Induced `LeanQbe.T.Env` for an acyclic callees-first `MrProgram` (covering both register-only
functions via `MrWp` and stack-frame functions via `MrWpFrame`). -/
@[expose] def mrProgramEnv (p : MrProgram) : Env :=
  fun name as bs xs km Q' X =>
    ∃ (pre post : List MrFunc) (f : MrFunc) (pf : ParsedFunc),
      p.funcs = pre ++ f :: post ∧
      f.name = name ∧
      parseFunc f = some pf ∧
      ∃ (ha : pf.qbeArgTys = as) (hr : pf.retTy.flatTys = bs),
        ∃ (args : List MrVal) (mm : MrMem) (Q : MrVal → MrMem → Prop) (A : MrMem → Prop),
          MemRel mm km ∧
          (∀ mv rv mm' km', ValRel pf.retTy mv rv → MemRel mm' km' → Q mv mm' → Q' (hr ▸ rv) km') ∧
          (∀ mm' km', MemRel mm' km' → A mm' → X mrAbortSym [] () km') ∧
          if h : pf.hasFrame = true then
            let xs0 : Tup QVal pf.qbeArgTys := ha ▸ xs
            let xs' : Tup QVal (flatTysList pf.argTys ++ [i64]) :=
              cast (by simp [ParsedFunc.qbeArgTys, h]) xs0
            let split := tupSplit (flatTysList pf.argTys) xs'
            ValsRel pf.argTys args split.1 ∧
            MrWpFrame TargetSpec.x64 (mrFuncsEnv pre.reverse) f pf.frameSlots
              (split.2 : BitVec 64 × Unit).1 args mm Q A
          else
            let xs0 : Tup QVal pf.qbeArgTys := ha ▸ xs
            let regXs : Tup QVal (flatTysList pf.argTys) :=
              cast (by simp [ParsedFunc.qbeArgTys, h]) xs0
            ValsRel pf.argTys args regXs ∧
            MrWp TargetSpec.x64 (mrFuncsEnv pre.reverse) f args mm Q A

private theorem lookupSig_of_nodup {sigs : List CompiledSig}
    (hnd : (sigs.map Prod.fst).Nodup) :
    ∀ {nm : FnName} {ps : List STy} {rt : STy},
      (nm, ps, rt) ∈ sigs → lookupSig sigs nm = some (ps, rt) := by
  induction sigs with
  | nil => intro _ _ _ h; nomatch h
  | cons hd rest ih =>
      rcases hd with ⟨n0, p0, r0⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      intro nm ps rt hmem
      rcases List.mem_cons.mp hmem with heq | htail
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        simp [lookupSig]
      · have hne : n0 ≠ nm := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(nm, ps, rt), htail, rfl⟩)
        have hbeq : (n0 == nm) = false := beq_false_of_ne hne
        simp only [lookupSig, List.find?_cons, hbeq]
        exact ih hnd.2 htail

private theorem parseFunc_func_eq {f : MrFunc} {pf : ParsedFunc} (hp : parseFunc f = some pf) :
    pf.func = f := (parseFunc_meta hp).1

private theorem parseFunc_noStack_noFrame {f : MrFunc} {pf : ParsedFunc}
    (hp : parseFunc f = some pf) (hno : f.stackLocals = []) :
    pf.frameSlots = [] := by
  obtain ⟨_, _, _, _, hslots, _, _⟩ := parseFunc_meta hp
  cases hfs : pf.frameSlots with
  | nil => rfl
  | cons s _ =>
      have hct : f.stackLocals.contains s.1 = true :=
        (hslots s.1).mpr ⟨s.2.1, s.2.2, by simp [lookupStackSlot, hfs]⟩
      rw [hno] at hct; cases hct

private theorem mrFuncsEnv_split (xs : List MrFunc) :
    ∀ {nm : FnName} {args : List MrVal} {mm : MrMem}
      {P : MrVal → MrMem → Prop} {E : MrMem → Prop},
      mrFuncsEnv xs nm args mm P E →
      ∃ r1 r2 g,
        xs = r1 ++ g :: r2 ∧
        g.name = nm ∧
        g.stackLocals = [] ∧
        argsMatchFunc g args ∧
        MrWp TargetSpec.x64 (mrFuncsEnv r2) g args mm P E := by
  induction xs with
  | nil => intro _ _ _ _ _ h; exact False.elim h
  | cons x xs ih =>
      intro nm args mm P E h
      dsimp only [mrFuncsEnv] at h
      by_cases hcond : nm = x.name ∧ x.stackLocals = []
      · rw [ite_eq_left hcond] at h
        exact ⟨[], xs, x, rfl, hcond.1.symm, hcond.2, h.1, h.2⟩
      · rw [ite_eq_right hcond] at h
        obtain ⟨r1, r2, g, hxs, hnm, hns, hmatch, hwp⟩ := ih h
        exact ⟨x :: r1, r2, g, by rw [hxs]; rfl, hnm, hns, hmatch, hwp⟩

private theorem compileFuncsGo_meta (fs : List MrFunc) :
    ∀ (sigs : List CompiledSig) (fns : List Fn),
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
          (∀ g ∈ preM, g.stackLocals = [] →
            ∃ pg, parseFunc g = some pg ∧ (g.name, pg.argTys, pg.retTy) ∈ sigsPre) := by
  induction fs with
  | nil =>
      intro _ fns h _
      cases h
      exact ⟨rfl, fun pre _ _ hsp => by cases pre <;> cases hsp⟩
  | cons f rest ih =>
      intro sigs fns h hnd
      unfold compileFuncsGo at h
      cases hp : parseFunc f with
      | none => rw [hp] at h; cases h
      | some pf =>
          rw [hp] at h; dsimp only [Option.bind] at h
          let sigs' := if pf.hasFrame then sigs else (f.name, pf.argTys, pf.retTy) :: sigs
          cases hr : compileFuncsGo sigs' rest with
          | none => rw [hr] at h; cases h
          | some restFns =>
              rw [hr] at h; cases h
              have hnd' : (rest.map MrFunc.name ++ sigs'.map Prod.fst).Nodup := by
                rw [List.map_cons, List.cons_append, List.nodup_cons] at hnd
                dsimp only [sigs']
                by_cases hfr : pf.hasFrame = true
                · rw [ite_eq_left hfr]; exact hnd.2
                · rw [ite_eq_right hfr, List.map_cons]
                  exact List.nodup_append.mpr
                    ⟨(List.nodup_append.mp hnd.2).1,
                     List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_append_right _ hm),
                       (List.nodup_append.mp hnd.2).2.1⟩,
                     fun x hx y hy heq => by
                       subst heq
                       rcases List.mem_cons.mp hy with rfl | hys
                       · exact hnd.1 (List.mem_append_left _ hx)
                       · exact (List.nodup_append.mp hnd.2).2.2 x hx x hys rfl⟩
              obtain ⟨hnames, hsplit⟩ := ih sigs' restFns hr hnd'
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
                      fun _ hm _ => nomatch hm⟩
                | cons hd tl =>
                    simp only [List.cons_append, List.cons.injEq] at hsp
                    rcases hsp with ⟨rfl, hrestEq⟩
                    obtain ⟨preM, postM, g, pg, sigsPre, hfsEq, hpg, hfnEq, hndPre, hsigsExt,
                      hsigsSub, hpreMem⟩ := hsplit tl fn postF hrestEq
                    have hsubSigs : ∀ x ∈ sigs, x ∈ sigs' := fun x hx => by
                      dsimp only [sigs']
                      by_cases hfr : pf.hasFrame = true
                      · rw [ite_eq_left hfr]; exact hx
                      · rw [ite_eq_right hfr]; exact List.mem_cons_of_mem _ hx
                    refine ⟨f :: preM, postM, g, pg, sigsPre, by rw [hfsEq]; rfl, hpg, hfnEq,
                      hndPre, fun x hx => hsigsExt x (hsubSigs x hx), ?_, ?_⟩
                    · intro nm ps rt hm
                      rcases hsigsSub nm ps rt hm with htl | hin
                      · exact Or.inl (by simp [List.mem_cons, htl])
                      · dsimp only [sigs'] at hin
                        by_cases hfr : pf.hasFrame = true
                        · rw [ite_eq_left hfr] at hin; exact Or.inr hin
                        · rw [ite_eq_right hfr] at hin
                          rcases List.mem_cons.mp hin with heq | htail
                          · simp only [Prod.mk.injEq] at heq
                            rcases heq with ⟨rfl, rfl, rfl⟩
                            have hqa : pf.qbeArgTys = flatTysList pf.argTys := by
                              simp [ParsedFunc.qbeArgTys, hfr]
                            exact Or.inl (by simp [Fn.sig, compileParsedFn, hpfFunc, hqa])
                          · exact Or.inr htail
                    · intro g0 hg0 hns0
                      rcases List.mem_cons.mp hg0 with rfl | htl
                      · have hnoFr : pf.frameSlots = [] := parseFunc_noStack_noFrame hp hns0
                        have hnf : pf.hasFrame = false := by simp [ParsedFunc.hasFrame, hnoFr]
                        refine ⟨pf, hp, hsigsExt _ ?_⟩
                        dsimp only [sigs']; rw [hnf]; exact List.mem_cons_self ..
                      · exact hpreMem g0 htl hns0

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
          cases h1.symm.trans h2
          exact ⟨rfl, rfl, rfl⟩
      | cons b bs =>
          rw [List.nil_append] at h1
          rw [List.cons_append] at h2
          cases h1.symm.trans h2
          rw [h1, List.map_cons, List.nodup_cons] at hnd
          exact False.elim (hnd.1 (hfeq ▸ List.mem_map.mpr ⟨a2, by simp, rfl⟩))
  | cons x xs1 ih =>
      intro post1 pre2 post2 a1 a2 f hnd h1 h2 hfeq
      cases pre2 with
      | nil =>
          rw [List.nil_append] at h2
          rw [List.cons_append] at h1
          cases h2.symm.trans h1
          rw [h2, List.map_cons, List.nodup_cons] at hnd
          exact False.elim (hnd.1 (hfeq.symm ▸ List.mem_map.mpr ⟨a1, by simp, rfl⟩))
      | cons y ys2 =>
          rw [List.cons_append] at h1 h2
          have heq := h1.symm.trans h2
          injection heq with hxy htl
          subst hxy
          rw [h1, List.map_cons, List.nodup_cons] at hnd
          obtain ⟨hp, ha, hpo⟩ := ih hnd.2 rfl htl hfeq
          exact ⟨congrArg (x :: ·) hp, ha, hpo⟩

private theorem lookupArgTys_spec {locals : List STy} (argIds : List LocalId) :
    ∀ {argTys : List STy},
      lookupArgTys locals argIds = some argTys →
      argTys.length = argIds.length ∧
      ∀ i (h1 : i < argTys.length) (h2 : i < argIds.length),
        locals[argIds[i]]? = some argTys[i] := by
  induction argIds with
  | nil => intro _ h; cases h; exact ⟨rfl, fun _ h1 _ => nomatch h1⟩
  | cons id ids ih =>
      intro argTys h
      unfold lookupArgTys at h
      cases h1 : locals[id]? with
      | none => rw [h1] at h; cases h
      | some s =>
          rw [h1] at h; dsimp only [Option.bind] at h
          cases h2 : lookupArgTys locals ids with
          | none => rw [h2] at h; cases h
          | some rest =>
              rw [h2] at h; cases h
              obtain ⟨hlen, hall⟩ := ih h2
              refine ⟨congrArg Nat.succ hlen, fun i hi1 hi2 => ?_⟩
              cases i with
              | zero => exact h1
              | succ k => exact hall k (by simpa using hi1) (by simpa using hi2)

private theorem sty_ofMrType_toMrType {ty : MrType} {s : STy} (h : STy.ofMrType ty = some s) :
    s.toMrType = ty := by
  cases ty with
  | int _ | bool | ptr => cases h; rfl
  | tuple fs => cases fs with | nil => cases h; rfl | cons _ _ => cases h
  | array _ _ | enum _ _ => cases h

private theorem argsMatchFunc_to_sty {g : MrFunc} {pg : ParsedFunc} {args : List MrVal}
    (hpg : parseFunc g = some pg) (hmatch : argsMatchFunc g args) :
    args.length = pg.argTys.length ∧
    ∀ i (h1 : i < args.length) (h2 : i < pg.argTys.length),
      args[i].hasType pg.argTys[i].toMrType = true := by
  obtain ⟨_, hpLocs, hlook, _, _, _, hargsNoStack⟩ := parseFunc_meta hpg
  obtain ⟨hlenA, hallA⟩ := lookupArgTys_spec g.args hlook
  refine ⟨hmatch.1.trans hlenA.symm, fun i hi1 hi2 => ?_⟩
  obtain ⟨ty, hty, hht⟩ := hmatch.2 i hi1 (by omega)
  have hnotStack : ¬ g.stackLocals.contains (0 + g.args[i]) = true := by
    rw [Nat.zero_add]
    exact hargsNoStack g.args[i] (List.getElem_mem _)
  obtain ⟨s, hsLoc, hsOf⟩ :=
    parseLocalTysGo_getElem? g.stackLocals g.locals 0 hpLocs g.args[i] hty hnotStack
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
  by_cases hndBool : LeanQbe.T.listNodup (p.funcs.map MrFunc.name) = true
  · rw [ite_eq_left hndBool] at hcomp
    simp only [Option.map_eq_some_iff] at hcomp
    obtain ⟨fns, hgo, rfl⟩ := hcomp
    have hndNames : (p.funcs.map MrFunc.name).Nodup := LeanQbe.T.listNodup_nodup hndBool
    obtain ⟨hnamesEq, hsplit⟩ :=
      compileFuncsGo_meta p.funcs [] fns hgo (by simpa using hndNames)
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
        · exact List.mem_cons_self ..
      · intro xs km Q' X hΓ
        obtain ⟨pre1, post1, f1, pf1, hfs1, hnm1, hpf1, ha, hr, args, mm, Q, A,
          hmem, hQ, hX, hbody⟩ := hΓ
        have hpfFunc := parseFunc_func_eq hpf
        have hfnName : (compileParsedFn sigsPre pf).name = f.name := congrArg MrFunc.name hpfFunc
        rw [hfnName] at hnm1
        obtain ⟨rfl, rfl, rfl⟩ := nodup_split_unique hndNames hfsEq hfs1 hnm1.symm
        have hpfEq : pf1 = pf := Option.some.inj (hpf1.symm.trans hpf)
        subst pf1
        cases ha; cases hr
        have hcallees : EnvCalleeOk sigsPre (mrFuncsEnv preM.reverse) (mrProgramEnv p) := by
          intro nm cargs cmm P E hcall
          obtain ⟨r1, r2, g, hrevEq, hgnm, hgNoStack, hmatchG, hwpG⟩ :=
            mrFuncsEnv_split preM.reverse hcall
          have hpreEq : preM = r2.reverse ++ g :: r1.reverse := by
            have hr := congrArg List.reverse hrevEq
            simpa [List.reverse_append, List.reverse_cons] using hr
          have hgMem : g ∈ preM := hpreEq ▸ by simp
          obtain ⟨pg, hpg, hmemS⟩ := hpreEnv g hgMem hgNoStack
          have hpgNoFrame : pg.frameSlots = [] := parseFunc_noStack_noFrame hpg hgNoStack
          have hpgNoHas : pg.hasFrame = false := by simp [ParsedFunc.hasFrame, hpgNoFrame]
          have hpgArgTys : pg.qbeArgTys = flatTysList pg.argTys := by
            simp [ParsedFunc.qbeArgTys, hpgNoHas]
          obtain ⟨hlenC, htyC⟩ := argsMatchFunc_to_sty hpg hmatchG
          refine ⟨pg.argTys, pg.retTy, lookupSig_of_nodup hndPre (hgnm ▸ hmemS), hlenC, htyC, ?_⟩
          intro qArgs ckm hqArgs hcmem
          refine ⟨r2.reverse, r1.reverse ++ f :: postM, g, pg,
            by rw [hfsEq, hpreEq, List.append_assoc, List.cons_append],
            hgnm, hpg, hpgArgTys, rfl, cargs, cmm, P, E, hcmem,
            fun mv rv mm' km' hr hm hp => ⟨mv, mm', hr, hm, hp⟩,
            fun mm' km' hm he => ⟨rfl, rfl, mm', hm, he⟩, ?_⟩
          have hnotHasG : ¬ pg.hasFrame = true := by simp [hpgNoHas]
          rw [dite_eq_right hnotHasG]
          refine ⟨?_, by simpa using hwpG⟩
          have heq : (cast (by simp [ParsedFunc.qbeArgTys, hpgNoHas])
              (hpgArgTys ▸ qArgs : Tup QVal pg.qbeArgTys) :
              Tup QVal (flatTysList pg.argTys)) = qArgs := by
            have h1 : ∀ {α β : List Ty} (heq : α = β) (x : Tup QVal β),
                (heq ▸ x : Tup QVal α) = cast (congrArg (Tup QVal) heq.symm) x := by
              intro _ _ heq x; cases heq; rfl
            rw [h1 hpgArgTys qArgs, cast_cast, cast_eq]
          simpa [heq] using hqArgs
        by_cases hhas : pf.hasFrame = true
        · rw [dite_eq_left hhas] at hbody
          exact compileParsedBody_sound_frame (hpfFunc.symm ▸ hpf) hhas hcallees
            hbody.1 hmem (hpfFunc.symm ▸ hbody.2) hQ hX
        · rw [dite_eq_right hhas] at hbody
          have hnoFrame : pf.frameSlots = [] := by
            cases hfs : pf.frameSlots with
            | nil => rfl
            | cons _ _ => simp [ParsedFunc.hasFrame, hfs] at hhas
          exact compileParsedBody_sound (hpfFunc.symm ▸ hpf) hnoFrame hcallees
            hbody.1 hmem (hpfFunc.symm ▸ hbody.2) hQ hX
  · rw [ite_eq_right hndBool] at hcomp; cases hcomp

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
      match getLocal env id with
      | some (.val v) => some v
      | some (.inMem addr ty) => loadMrVal tgt mem ty addr
      | _ => none := by
  rw [evalPlaceLoad]; rfl

private theorem evalPlaceLoad_deref (tgt : TargetSpec) (env : MrLocalEnv) (mem : MrMem)
    (ptrExpr : ValueExpr) (ty : MrType) :
    evalPlaceLoad tgt env mem (.deref ptrExpr ty) =
      match evalValue tgt env mem ptrExpr with
      | some (.ptr a) => loadMrVal tgt mem ty a
      | _ => none := by
  rw [evalPlaceLoad]; rfl

private theorem step_assign_reg {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {id : LocalId} {rhs : ValueExpr}
    {v : MrVal} {sl : MrSlot} {ty : MrType}
    (hblk : f.blocks[bb]? = some blk)
    (hstmt : blk.stmts[stmtIdx]? = some (.assign (.local id) rhs))
    (heval : evalValue TargetSpec.x64 locs mm rhs = some v)
    (hslot : getLocal locs id = some sl)
    (hlive : sl = .uninit ∨ ∃ v0, sl = .val v0)
    (hty : f.locals[id]? = some ty)
    (hhas : v.hasType ty = true)
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A
      ⟨bb, stmtIdx + 1, setLocal locs id (.val v), mm⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  unfold step
  rw [hblk]; dsimp only
  rw [hstmt]; dsimp only [stepStmt]
  rw [heval]; dsimp only
  rw [hslot, hty]
  rcases hlive with rfl | ⟨_, rfl⟩ <;>
    (dsimp only; rw [ite_eq_left hhas]; exact hnext)

private theorem step_term_goto {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {target : BbId}
    (hblk : f.blocks[bb]? = some blk)
    (hnone : blk.stmts[stmtIdx]? = none)
    (hlen : (stmtIdx == blk.stmts.length) = true)
    (hterm : blk.term = .goto target)
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨target, 0, locs, mm⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  unfold step
  rw [hblk]; dsimp only
  rw [hnone]; dsimp only
  rw [ite_eq_left hlen, hterm]
  exact hnext

private theorem step_term_switchInt {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {discr : ValueExpr} {it : IntType}
    {targets : List (BitVec it.bits × BbId)} {otherwise : BbId} {v : BitVec it.bits}
    (hblk : f.blocks[bb]? = some blk)
    (hnone : blk.stmts[stmtIdx]? = none)
    (hlen : (stmtIdx == blk.stmts.length) = true)
    (hterm : blk.term = .switchInt discr it targets otherwise)
    (heval : evalValue TargetSpec.x64 locs mm discr = some (.int it v))
    (hnext : MrSafeExec TargetSpec.x64 calleeEnv f Q A
      ⟨lookupSwitchTarget v targets otherwise, 0, locs, mm⟩) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  unfold step
  rw [hblk]; dsimp only
  rw [hnone]; dsimp only
  rw [ite_eq_left hlen, hterm]
  dsimp only [stepTerm]
  rw [heval]; dsimp only
  rw [dite_eq_left rfl]
  exact hnext

private theorem step_term_ret_reg {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem}
    {blk : BasicBlock} {v : MrVal} {ty : MrType}
    (hblk : f.blocks[bb]? = some blk)
    (hnone : blk.stmts[stmtIdx]? = none)
    (hlen : (stmtIdx == blk.stmts.length) = true)
    (hterm : blk.term = .ret)
    (hslot : getLocal locs f.retLocal = some (.val v))
    (hty : f.locals[f.retLocal]? = some ty)
    (hhas : v.hasType ty = true)
    (hpost : Q v mm) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  unfold step
  rw [hblk]; dsimp only
  rw [hnone]; dsimp only
  rw [ite_eq_left hlen, hterm]
  dsimp only [stepTerm]
  rw [hslot, hty]; dsimp only
  rw [ite_eq_left hhas]
  exact hpost

private theorem step_term_abort {calleeEnv : MrFnEnv} {f : MrFunc}
    {Q : MrVal → MrMem → Prop} {A : MrMem → Prop}
    {bb stmtIdx : Nat} {locs : MrLocalEnv} {mm : MrMem} {blk : BasicBlock}
    (hblk : f.blocks[bb]? = some blk)
    (hnone : blk.stmts[stmtIdx]? = none)
    (hlen : (stmtIdx == blk.stmts.length) = true)
    (hterm : blk.term = .abort)
    (habort : A mm) :
    MrSafeExec TargetSpec.x64 calleeEnv f Q A ⟨bb, stmtIdx, locs, mm⟩ := by
  apply MrSafeExec.step_intro
  unfold step
  rw [hblk]; dsimp only
  rw [hnone]; dsimp only
  rw [ite_eq_left hlen, hterm]
  exact habort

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
    [.int .u64, .int .u64], .int .u64, [], 0⟩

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
  change MrSafeExec TargetSpec.x64 MrFnEnv.empty mrCheckedAdd _ _
    ⟨0, 0, [.uninit, .val (.int .u64 a), .val (.int .u64 b), .uninit], mm⟩
  refine step_assign_reg (v := .int .u64 (a + b)) rfl rfl ?_ rfl (Or.inl rfl) rfl rfl ?_
  · rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local,
        evalValue_load, evalPlaceLoad_local]
    rfl
  · refine step_assign_reg (v := .int .u8 (if (a + b).ult a then 1#8 else 0#8))
      rfl rfl ?_ rfl (Or.inl rfl) rfl rfl ?_
    · rw [evalValue_cast, evalValue_binOp, evalValue_load, evalPlaceLoad_local,
          evalValue_load, evalPlaceLoad_local]
      rfl
    · refine step_term_switchInt (v := if (a + b).ult a then 1#8 else 0#8) rfl rfl rfl rfl ?_ ?_
      · rw [evalValue_load, evalPlaceLoad_local]; rfl
      · cases hov : (a + b).ult a with
        | false =>
            exact step_term_ret_reg rfl rfl rfl rfl rfl rfl rfl
              ⟨rfl, Bool.false_ne_true, rfl⟩
        | true =>
            exact step_term_abort rfl rfl rfl rfl ⟨rfl, rfl⟩

/-- End-to-end verified lowering of `mrCheckedAdd` preserving `MemRel mm km'` (`<= std3`). -/
theorem mrCheckedAdd_compiled_wp (Γ : Env) (a b : BitVec 64) (mm : MrMem) (km : Mem 64)
    (hmem : MemRel mm km) :
    LeanQbe.T.Func.wp Γ mrCheckedAddFn.body (a, b, ()) km
      (fun (r, ()) km' => MemRel mm km' ∧ ¬ (a + b).ult a = true ∧ r = a + b)
      (fun sym cs _ km' => sym = mrAbortSym ∧ cs = [] ∧ MemRel mm km' ∧ (a + b).ult a = true) := by
  have hcallees : EnvCalleeOk [] MrFnEnv.empty Γ := fun _ _ _ _ _ h => False.elim h
  have hargs : ValsRel mrCheckedAddParsed.argTys [.int .u64 a, .int .u64 b] (a, b, ()) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
  exact compileParsedBody_sound mrCheckedAdd_parse rfl hcallees hargs hmem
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
    [.ptr, .int .u64], .int .u64, [], 0⟩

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

private theorem mrSumArray_loop_mrWp (mm : MrMem) (words : List (BitVec 64)) :
    ∀ (ptr acc : BitVec 64) (elemSlot : MrSlot),
      (elemSlot = .uninit ∨ ∃ v, elemSlot = .val v) →
      words.length < 2 ^ 64 →
      arrayInMrMem mm ptr words →
      MrSafeExec TargetSpec.x64 MrFnEnv.empty mrSumArray
        (fun rv mm' => mm' = mm ∧ rv = .int .u64 (acc + sumU64 words))
        (fun _ => False)
        ⟨1, 0, [.val (.int .u64 acc), .val (.ptr ptr),
          .val (.int .u64 (BitVec.ofNat 64 words.length)), elemSlot], mm⟩ := by
  induction words with
  | nil =>
      intro ptr acc elemSlot _ _ _
      refine step_term_switchInt (v := 0#64) rfl rfl rfl rfl ?_ ?_
      · rw [evalValue_load, evalPlaceLoad_local]; rfl
      · exact step_term_ret_reg rfl rfl rfl rfl rfl rfl rfl
          ⟨rfl, by dsimp only [sumU64]; rw [BitVec.add_zero]⟩
  | cons w ws ih =>
      intro ptr acc elemSlot hElem hlen ⟨hw, hws⟩
      have hne : ¬ (BitVec.ofNat 64 (ws.length + 1) == 0#64) = true := by
        intro h0
        have htn := congrArg BitVec.toNat (beq_iff_eq.mp h0)
        simp only [BitVec.toNat_ofNat] at htn
        rw [Nat.mod_eq_of_lt (by simpa using hlen)] at htn
        omega
      refine step_term_switchInt (v := BitVec.ofNat 64 (ws.length + 1)) rfl rfl rfl rfl ?_ ?_
      · rw [evalValue_load, evalPlaceLoad_local]; rfl
      · dsimp only [lookupSwitchTarget]
        rw [ite_eq_right hne]
        -- Step 1: `_3 = *_1`
        refine step_assign_reg (v := .int .u64 w) rfl rfl ?_ rfl hElem rfl rfl ?_
        · rw [evalValue_load, evalPlaceLoad_deref, evalValue_load, evalPlaceLoad_local]
          exact hw
        · -- Step 2: `_0 = _0 + _3`
          refine step_assign_reg (v := .int .u64 (acc + w))
            rfl rfl ?_ rfl (Or.inr ⟨_, rfl⟩) rfl rfl ?_
          · rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local,
                evalValue_load, evalPlaceLoad_local]
            rfl
          · -- Step 3: `_1 = ptrAdd(_1, 8)`
            refine step_assign_reg (v := .ptr (ptr + 8#64))
              rfl rfl ?_ rfl (Or.inr ⟨_, rfl⟩) rfl rfl ?_
            · rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local, evalValue_constInt]
              rfl
            · -- Step 4: `_2 = _2 - 1`
              refine step_assign_reg (v := .int .u64 (BitVec.ofNat 64 (ws.length + 1) - 1#64))
                rfl rfl ?_ rfl (Or.inr ⟨_, rfl⟩) rfl rfl ?_
              · rw [evalValue_binOp, evalValue_load, evalPlaceLoad_local, evalValue_constInt]
                rfl
              · -- Step 5: `goto bb1`
                refine step_term_goto rfl rfl rfl rfl ?_
                dsimp only [setLocal, List.set]
                have hsub : BitVec.ofNat 64 (ws.length + 1) - 1#64 = BitVec.ofNat 64 ws.length := by
                  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
                rw [hsub]
                have hih := ih (ptr + 8#64) (acc + w) (.val (.int .u64 w))
                  (Or.inr ⟨_, rfl⟩) (by simp at hlen; omega) hws
                have hsum : acc + w + sumU64 ws = acc + sumU64 (w :: ws) := by
                  dsimp only [sumU64]; rw [BitVec.add_assoc]
                rwa [hsum] at hih

/-- Source-level MiniRust proof: `mrSumArray(ptr, words.length)` safely sums `words` without UB
or abort. -/
theorem mrSumArray_mrWp (mm : MrMem) (ptr : BitVec 64) (words : List (BitVec 64))
    (hlen : words.length < 2 ^ 64) (harr : arrayInMrMem mm ptr words) :
    MrWp TargetSpec.x64 MrFnEnv.empty mrSumArray
      [.ptr ptr, .int .u64 (BitVec.ofNat 64 words.length)] mm
      (fun rv mm' => mm' = mm ∧ rv = .int .u64 (sumU64 words))
      (fun _ => False) := by
  unfold MrWp
  change MrSafeExec TargetSpec.x64 MrFnEnv.empty mrSumArray _ _
    ⟨0, 0, [.uninit, .val (.ptr ptr),
      .val (.int .u64 (BitVec.ofNat 64 words.length)), .uninit], mm⟩
  refine step_assign_reg (v := .int .u64 0#64)
    rfl rfl (evalValue_constInt ..) rfl (Or.inl rfl) rfl rfl ?_
  refine step_term_goto rfl rfl rfl rfl ?_
  have hloop := mrSumArray_loop_mrWp mm words ptr 0#64 .uninit (Or.inl rfl) hlen harr
  rw [BitVec.zero_add] at hloop
  exact hloop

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
  exact compileParsedBody_sound mrSumArray_parse rfl hcallees hargs hmem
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
