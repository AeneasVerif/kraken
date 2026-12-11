module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound0Bridge
public import LeanQbe.T.LeanLCNF.Sem.LowerSound2d
public import LeanQbe.T.LeanLCNF.Sem.LowerSound1c

/-!
# Case Dispatch & Monotonicity Helpers for `lowerCode` (`Lower1.lean`)

Provides `LMMono` preservation for Phase-1 `lowerCode`/`lowerVal`/`lowerCases`,
invariant transfer across fresh-id allocation (`HSimInv.transfer`, `VarRel.bindAll_of_pushJp`),
and case-dispatch soundness (`lowerCases_sound`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Proofs.Lib

/-! ## §1. Monotonicity & Structural Utilities -/

/-- Loads the tag byte at `addr + 7#64` for a heap object in `HState`. -/
theorem mem_load_lcnfObj_tag {rt addr : BitVec 64} {σ : HState}
    {mem_f : Mem 64 → Prop} {mem : Mem 64} {o : LcnfObj}
    (ho : o ∈ σ.objs) (hwf : o.Wf) (haddr : o.addr = addr)
    (hm : (HState.mem rt σ ⋆ mem_f) mem) :
    loadVal mem i8 (addr + 7#64) = some (BitVec.ofNat 8 o.tag) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
  rw [← haddr]
  dsimp only [HState.mem] at hm
  rw [lcnfHeap_focus σ.objs hi, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc,
    Std.ExtHashMap.sep_comm_l] at hm
  exact lcnfObjMem_load_i8_tag hwf hm

@[scoped grind ←] theorem spillExtras_mono (rt : LArg) :
    ∀ (extras : List (LArg × Ty)) (off : Nat) (k : LM LExpr),
      LMMono k → LMMono (spillExtras rt off extras k)
  | [], _, _, hk => hk
  | (_, _) :: rest, off, k, hk =>
    storeAt_mono (spillExtras_mono rt rest (off + 1) k hk)

@[scoped grind ←] theorem callFn_mono (rt : LArg) (sym : Sym) (args : List (LArg × Ty)) (ret : Ty)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (callFn rt sym args ret k) := by
  dsimp only [callFn]
  by_cases hlen : args.length > regArgs + rtMaxExtraSlots
  · rw [ite_eq_left hlen]; grind
  · rw [ite_eq_right hlen]; grind

theorem m_decl_inFirstOrder {m : LcModule} (hfrag : m.inFirstOrderFragment = true)
    {d : LcDecl} (hd : d ∈ m.decls) : d.inFirstOrder m.decls = true := by
  simp only [LcModule.inFirstOrderFragment, Bool.and_eq_true] at hfrag
  exact List.all_eq_true.mp hfrag.2 d hd

theorem lowerFap_mono_core {m : LcModule} {env : LEnv}
    (hnoConst : ∀ d ∈ m.decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk m env)
    (c : LCtx) (f : String) (as : List LcArg) (ty : LcTy)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerFap env c f as ty k) := by
  dsimp only [lowerFap]
  cases hlu : List.lookup f env.decls with
  | none =>
    exact bind_mono (mapM_mono as (fun a _ => argOwn_mono c a)) (fun _ => externPrim_mono hk)
  | some d =>
    obtain ⟨hd, _⟩ := (henv f d).mp hlu
    have hnoC := hnoConst d hd
    have hnoConstB : (d.params.isEmpty && !d.retTy.isScalar) = false := by
      cases hc : d.params.isEmpty && !d.retTy.isScalar with
      | false => rfl
      | true => simp [hc] at hnoC
    simp only [hnoConstB, Bool.false_eq_true, ↓reduceIte]
    have hbodyMono : LMMono (do
        let args ← List.mapM (fun x : LcArg × LcParam => do
          let la ← argAt c x.1 x.2.ty
          pure (la, x.2.ty.toTTy)) (as.zip d.params)
        callFn c.rt (mangleLc f) args d.retTy.toTTy fun r =>
          convW d.retTy.width ty.width r k) := by
      refine bind_mono (mapM_mono _ (fun p _ => bind_mono (argAt_mono c p.1 p.2.ty)
        (fun _ => pure_mono _))) (fun _ => callFn_mono _ _ _ _ (fun _ => convW_mono hk))
    by_cases har : (as.length != d.params.length) = true
    · rw [ite_eq_left har]; exact bind_mono lfail_mono (fun _ => hbodyMono)
    · rw [ite_eq_right har]; exact hbodyMono

theorem lowerFap_mono_of_fo {m : LcModule} {env : LEnv}
    (hfrag : m.inFirstOrderFragment = true) (henv : LEnvOk m env)
    (c : LCtx) (f : String) (as : List LcArg) (ty : LcTy)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerFap env c f as ty k) :=
  lowerFap_mono_core (fun d hd => by
    have hdFo := m_decl_inFirstOrder hfrag hd
    simp only [LcDecl.inFirstOrder, Bool.and_eq_true] at hdFo
    exact hdFo.1.1.2) henv c f as ty hk

@[scoped grind ←] theorem dispatchAlts_mono (tag : LArg) (w : Nat) :
    ∀ (alts : List (LcPat × LM LExpr)), (∀ p ∈ alts, LMMono p.2) → LMMono (dispatchAlts tag w alts)
  | [], _ => by dsimp only [dispatchAlts]; exact pure_mono _
  | [(fst, b)], halts => by dsimp only [dispatchAlts]; exact halts (fst, b) (by simp)
  | (.dflt, b) :: d :: tl, halts => by
    dsimp only [dispatchAlts]
    exact halts (.dflt, b) (by simp)
  | (.ctor ci nm, b) :: d :: tl, halts => by
    dsimp only [dispatchAlts]
    have hb := halts (.ctor ci nm, b) (by simp)
    have htl := dispatchAlts_mono tag w (d :: tl) (fun q hq => halts q (by simp [hq]))
    grind

private theorem lowerCases_body_mono (xa : LArg) (xt : LcTy) :
    ∀ (sorted : List (LcPat × LM LExpr)), (∀ p ∈ sorted, LMMono p.2) →
      LMMono (match sorted with
        | [] => pure LExpr.hlt
        | [(_, b)] => b
        | sorted =>
          if xt.isScalar then dispatchAlts xa xt.width sorted
          else if xt == .object then loadAt i8 xa 7 fun t => dispatchAlts t 8 sorted
          else if xt == .tagged then lshr64 xa (imm64 1) fun t => dispatchAlts t 64 sorted
          else isScalarObj xa fun s =>
            withJoin1 i64 (fun t => dispatchAlts t 64 sorted) fun j => do
              let ptr ← loadAt i8 xa 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
              let sc ← lshr64 xa (imm64 1) fun t => pure (j t)
              pure (.jnz s sc ptr))
  | [], _ => pure_mono _
  | [(_, _)], h => h _ List.mem_cons_self
  | p1 :: p2 :: rest, h => by
    dsimp only
    by_cases hsc : xt.isScalar = true
    · rw [ite_eq_left hsc]; exact dispatchAlts_mono xa xt.width _ h
    · rw [ite_eq_right hsc]
      by_cases hobj : (xt == .object) = true
      · rw [ite_eq_left hobj]; exact loadAt_mono fun t => dispatchAlts_mono t 8 _ h
      · rw [ite_eq_right hobj]
        by_cases htag : (xt == .tagged) = true
        · rw [ite_eq_left htag]; exact lshr64_mono fun t => dispatchAlts_mono t 64 _ h
        · rw [ite_eq_right htag]
          refine isScalarObj_mono fun _ => withJoin1_mono
            (fun t => dispatchAlts_mono t 64 _ h) fun _ => by grind

theorem lowerCases_mono (c : LCtx) (x : Nat) (alts : List (LcPat × LM LExpr))
    (halts : ∀ p ∈ alts, LMMono p.2) :
    LMMono (lowerCases c x alts) := by
  dsimp only [lowerCases]
  refine bind_mono (var_mono c x) fun ⟨xa, xt⟩ => ?_
  have hmem : ∀ (f1 f2 : LcPat × LM LExpr → Bool) p,
      p ∈ alts.filter f1 ++ alts.filter f2 → LMMono p.2 := fun f1 f2 p hp => by
    rcases List.mem_append.mp hp with hp | hp <;> exact halts p (List.mem_filter.mp hp).1
  dsimp only
  exact lowerCases_body_mono xa xt _ (hmem _ _)

theorem sizeOf_snd_lt_of_mem_cases {x : Nat} {alts : List (LcPat × LcCode)}
    {p : LcPat × LcCode} (hp : p ∈ alts) : sizeOf p.2 < sizeOf (LcCode.cases x alts) := by
  have h1 : sizeOf p.2 < sizeOf p := by cases p; simp only [Prod.mk.sizeOf_spec]; omega
  have h2 := List.sizeOf_lt_of_mem hp
  simp only [LcCode.cases.sizeOf_spec]; omega

theorem foldl_bind_jps : ∀ (l : List (LcParam × LArg)) (c : LCtx),
    (l.foldl (fun cc x => cc.bind x.1.id x.2 x.1.ty) c).jps = c.jps
  | [], _ => rfl
  | pa :: rest, c => foldl_bind_jps rest (c.bind pa.1.id pa.2 pa.1.ty)

theorem bindAll_jps (ps : List LcParam) (as : List LArg) (c : LCtx) :
    (c.bindAll ps as).jps = c.jps :=
  foldl_bind_jps (ps.zip as) c

theorem lowerC0ExtArgs_mono (c : LCtx) :
    ∀ (ts : List LcTy) (as : List LcArg), LMMono (lowerC0ExtArgs c ts as)
  | [], [] => pure_mono _
  | [], _ :: _ | _ :: _, [] => lfail_mono
  | t :: ts, a :: as =>
    bind_mono (argAt_mono c a t) fun _ =>
      bind_mono (lowerC0ExtArgs_mono c ts as) fun _ => pure_mono _

theorem lowerC0ExternCall_mono (c : LCtx) (ty : LcTy) (ext : C0Extern)
    (args : List LcArg) {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerC0ExternCall c ty ext args k) := by
  unfold lowerC0ExternCall
  have hbody : ∀ _ : Unit, LMMono (do
      let lowered ← lowerC0ExtArgs c ext.params args
      let fullArgs := if ext.passRt then (i64, c.rt) :: lowered else lowered
      if ext.c0Void || ext.retTy == .void then
        call0 ext.c0Sym (fullArgs.map (·.1)) (fullArgs.map (·.2))
          (k (imm ty.width (if ty.isScalar then 0 else 1)))
      else
        call1 ext.c0Sym (fullArgs.map (·.1)) ext.retTy.toTTy (fullArgs.map (·.2)) fun r =>
          convW ext.retTy.width ty.width r k) := fun _ =>
    bind_mono (lowerC0ExtArgs_mono c ext.params args) fun _ => by
      dsimp only
      by_cases hv : (ext.c0Void || ext.retTy == .void) = true
      · rw [ite_eq_left hv]; grind
      · rw [ite_eq_right hv]; grind
  dsimp only
  by_cases hwf : (!ext.wf) = true
  · rw [ite_eq_left hwf]; refine bind_mono lfail_mono fun _ => ?_
    by_cases har : (args.length != ext.params.length) = true
    · rw [ite_eq_left har]; exact bind_mono lfail_mono hbody
    · rw [ite_eq_right har]; exact hbody ()
  · rw [ite_eq_right hwf]
    by_cases har : (args.length != ext.params.length) = true
    · rw [ite_eq_left har]; exact bind_mono lfail_mono hbody
    · rw [ite_eq_right har]; exact hbody ()

theorem lowerFapWithExts_mono_core {m : LcModule} {exts : List C0Extern} {env : LEnv}
    (hnoConst : ∀ d ∈ (m.stripExts exts).decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk (m.stripExts exts) env)
    (c : LCtx) (f : String) (as : List LcArg) (ty : LcTy)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerFapWithExts exts env c f as ty k) := by
  unfold lowerFapWithExts
  cases lookupC0Extern exts f with
  | some ext => exact lowerC0ExternCall_mono c ty ext as hk
  | none => exact lowerFap_mono_core hnoConst henv c f as ty hk

theorem lowerValWithExts_mono_core {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv}
    (hnoConst : ∀ d ∈ (m.stripExts exts).decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk (m.stripExts exts) env) (c : LCtx) (ty : LcTy) (v : LcVal)
    (hval : LcVal.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls ty v = true)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerValWithExts exts env c ty v k) := by
  cases v with
  | lit l =>
    cases l with
    | nat natN =>
      dsimp only [lowerValWithExts, lowerVal]
      by_cases hlt : natN < 2 ^ 63
      · rw [ite_eq_left hlt]; exact hk _
      · rw [ite_eq_right hlt]
        cases env.bigNatLits.lookup natN with
        | none => exact lfail_mono
        | some _ => exact readBigNatLit_mono hk
    | scalar _ => exact hk _
    | str _ => simp [LcVal.inFirstOrderExts] at hval
  | erased => exact hk _
  | ap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | isShared _ =>
    simp [LcVal.inFirstOrderExts] at hval
  | ctor ci as =>
    dsimp only [lowerValWithExts, lowerVal]
    by_cases hsc : ci.isScalar = true
    · simp [hsc, hk]
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
      exact bind_mono (mapM_mono as fun a _ => argAt_mono c a .tobject)
        fun _ => allocObj_mono fun p => storeFields_mono 8 _ (k p) (hk p)
  | oproj _ x | uproj _ x | sproj _ _ x => exact bind_mono (var_mono c x) fun _ => loadAt_mono hk
  | fap f as => exact lowerFapWithExts_mono_core hnoConst henv c f as ty hk
  | box t x =>
    refine bind_mono (var_mono c x) fun ⟨xa, _⟩ => ?_
    cases t <;> first
      | exact boxU64_mono hk | exact convW_mono fun _ => boxSmall_mono hk | exact hk xa
  | unbox x =>
    refine bind_mono (var_mono c x) fun ⟨_, _⟩ => ?_
    cases ty <;> first | exact loadAt_mono hk | exact lshr64_mono fun _ => convW_mono hk

theorem lowerVal_mono_core {m : LcModule} {env : LEnv}
    (hnoConst : ∀ d ∈ m.decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk m env) (c : LCtx) (ty : LcTy) (v : LcVal)
    (hval : LcVal.inFirstOrder m.decls ty v = true)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerVal env c ty v k) := by
  rw [← lowerValWithExts_nil]
  exact lowerValWithExts_mono_core (m := m) (exts := []) (allowBigNat := false)
    (by simpa [LcModule.stripExts_nil] using hnoConst)
    (by simpa [LcModule.stripExts_nil] using henv) c ty v
    (by simpa [LcModule.stripExts_nil, LcVal.inFirstOrderExts_nil_false] using hval) hk

theorem lowerVal_mono_of_fo {m : LcModule} {env : LEnv}
    (hfrag : m.inFirstOrderFragment = true) (henv : LEnvOk m env)
    (c : LCtx) (ty : LcTy) (v : LcVal)
    (hval : LcVal.inFirstOrder m.decls ty v = true)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerVal env c ty v k) :=
  lowerVal_mono_core (fun d hd => by
    have hdFo := m_decl_inFirstOrder hfrag hd
    simp only [LcDecl.inFirstOrder, Bool.and_eq_true] at hdFo; exact hdFo.1.1.2) henv c ty v hval hk

theorem m_decl_inFirstOrderExts {m : LcModule} {exts : List C0Extern} {allowBigNat : Bool}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    {d : LcDecl} (hd : d ∈ (m.stripExts exts).decls) :
    d.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls = true := by
  simp only [LcModule.inFirstOrderFragmentExts, Bool.and_eq_true] at hfrag
  exact List.all_eq_true.mp hfrag.1.2 d hd

theorem lowerAltsWithExts_eq_map (exts : List C0Extern) (env : LEnv) (c : LCtx) :
    ∀ (alts : List (LcPat × LcCode)),
      lowerAltsWithExts exts env c alts =
        alts.map (fun p => (p.1, lowerCodeWithExts exts env c p.2))
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [lowerAltsWithExts]
    rw [List.map_cons, lowerAltsWithExts_eq_map exts env c rest]

theorem lowerAlts_eq_map (env : LEnv) (c : LCtx) (alts : List (LcPat × LcCode)) :
    lowerAlts env c alts = alts.map (fun p => (p.1, lowerCode env c p.2)) := by
  rw [← lowerAltsWithExts_nil, lowerAltsWithExts_eq_map]
  simp only [lowerCodeWithExts_nil]

theorem inFirstOrderExts_of_mem_alts {exts : List C0Extern} {allowBigNat : Bool}
    {decls : List LcDecl} {jps : List (Nat × List LcTy)} :
    ∀ {alts : List (LcPat × LcCode)},
      LcAlts.inFirstOrderExts exts allowBigNat decls jps alts = true →
      ∀ p ∈ alts, (∀ ci nm, p.1 = .ctor ci nm → ci < 256) ∧
        LcCode.inFirstOrderExts exts allowBigNat decls jps p.2 = true
  | [], _, _, hp => by cases hp
  | (.ctor ci nm, b) :: rest, hfo, p, hp => by
    dsimp only [LcAlts.inFirstOrderExts] at hfo
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfo
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨fun _ _ heq => (LcPat.ctor.inj heq).1 ▸ hfo.1.1, hfo.1.2⟩
    · exact inFirstOrderExts_of_mem_alts hfo.2 p hrest
  | (.dflt, b) :: rest, hfo, p, hp => by
    dsimp only [LcAlts.inFirstOrderExts] at hfo
    simp only [Bool.and_eq_true] at hfo
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨fun _ _ heq => (by cases heq), hfo.1.2⟩
    · exact inFirstOrderExts_of_mem_alts hfo.2 p hrest

theorem inFirstOrder_of_mem_alts {decls : List LcDecl} {jps : List (Nat × List LcTy)}
    {alts : List (LcPat × LcCode)}
    (hfo : LcAlts.inFirstOrder decls jps alts = true) :
    ∀ p ∈ alts, (∀ ci nm, p.1 = .ctor ci nm → ci < 256) ∧
      LcCode.inFirstOrder decls jps p.2 = true := fun p hp => by
  have h := inFirstOrderExts_of_mem_alts (exts := []) (allowBigNat := false)
    (by rwa [LcAlts.inFirstOrderExts_nil_false]) p hp
  rwa [LcCode.inFirstOrderExts_nil_false] at h

private theorem lowerCodeWithExts_mono_core {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv}
    (hnoConst : ∀ d ∈ (m.stripExts exts).decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk (m.stripExts exts) env) :
    ∀ (code : LcCode) (c : LCtx),
      code.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (c.jps.map fun p => (p.1, p.2.2)) = true →
      LMMono (lowerCodeWithExts exts env c code)
  | .let_ x ty v k, c, hc => by
    dsimp only [lowerCodeWithExts]
    dsimp only [LcCode.inFirstOrderExts] at hc
    rw [Bool.and_eq_true] at hc
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      dsimp only [selfTailJump?] at hst
      cases hl : c.loop? with
      | none => simp [hl] at hst
      | some lbl =>
        simp only [hl] at hst
        cases hv : v with
        | fap f as =>
          subst hv; dsimp only at hst
          by_cases hself : isSelfTail c.fn c.params.length (.let_ x ty (.fap f as) k) = true
          · rw [ite_eq_left hself] at hst; injection hst with hj; subst hj; grind
          · rw [ite_eq_right hself] at hst; cases hst
        | _ => simp [hv] at hst
    | none =>
      exact lowerValWithExts_mono_core hnoConst henv c ty v hc.1
        fun r => lowerCodeWithExts_mono_core hnoConst henv k (c.bind x r ty) hc.2
  | .jp j ps body k, c, hc => by
    dsimp only [lowerCodeWithExts]
    dsimp only [LcCode.inFirstOrderExts] at hc
    rw [Bool.and_eq_true] at hc
    refine bind_mono fresh_mono fun lbl =>
      bind_mono (mapM_mono ps fun p _ => freshVar_mono p.ty.toTTy) fun pvs => ?_
    let c' : LCtx := { c with jps := (j, lbl, ps.map (·.ty)) :: c.jps }
    have hbody := lowerCodeWithExts_mono_core hnoConst henv body (c'.bindAll ps (pvs.map vArg))
      (by rw [bindAll_jps]; exact hc.1)
    have hk := lowerCodeWithExts_mono_core hnoConst henv k c' hc.2
    exact bind_mono hbody fun _ => bind_mono hk fun _ => pure_mono _
  | .jmp j as, c, _ => by
    dsimp only [lowerCodeWithExts]
    cases List.lookup j c.jps with
    | none => exact lfail_mono
    | some p =>
      dsimp only
      by_cases hlen : (as.length != p.2.length) = true
      · rw [ite_eq_left hlen]; grind
      · rw [ite_eq_right hlen]; grind
  | .cases x alts, c, hc => by
    dsimp only [lowerCodeWithExts]
    dsimp only [LcCode.inFirstOrderExts] at hc
    refine lowerCases_mono c x (lowerAltsWithExts exts env c alts) fun q hq => ?_
    rw [lowerAltsWithExts_eq_map, List.mem_map] at hq
    obtain ⟨p, hpMem, rfl⟩ := hq
    have hlt := sizeOf_snd_lt_of_mem_cases (x := x) hpMem
    exact lowerCodeWithExts_mono_core hnoConst henv p.2 c
      (inFirstOrderExts_of_mem_alts hc p hpMem).2
  | .ret a, c, _ => by dsimp only [lowerCodeWithExts]; grind
  | .unreach, _, _ => by dsimp only [lowerCodeWithExts]; exact pure_mono _
  | .inc x n chk k, c, hc => by
    dsimp only [lowerCodeWithExts]
    dsimp only [LcCode.inFirstOrderExts] at hc
    exact bind_mono (var_mono c x) fun ⟨_, _⟩ =>
      emitInc_mono (lowerCodeWithExts_mono_core hnoConst henv k c hc)
  | .dec x n chk k, c, hc => by
    dsimp only [lowerCodeWithExts]
    dsimp only [LcCode.inFirstOrderExts] at hc
    exact bind_mono (var_mono c x) fun ⟨_, _⟩ =>
      emitDec_mono (lowerCodeWithExts_mono_core hnoConst henv k c hc) n
  | .oset _ _ _ _, _, hc => by dsimp only [LcCode.inFirstOrderExts] at hc; cases hc
  | .uset _ _ _ _, _, hc => by dsimp only [LcCode.inFirstOrderExts] at hc; cases hc
  | .sset _ _ _ _ _ _, _, hc => by dsimp only [LcCode.inFirstOrderExts] at hc; cases hc
  | .setTag _ _ _, _, hc | .del _ _, _, hc => by
    dsimp only [LcCode.inFirstOrderExts] at hc; cases hc
termination_by code _ _ => sizeOf code
decreasing_by
  all_goals first
    | (simp only [LcCode.let_.sizeOf_spec, LcCode.jp.sizeOf_spec, LcCode.inc.sizeOf_spec,
        LcCode.dec.sizeOf_spec]; omega)
    | exact hlt

theorem lowerCodeWithExts_mono_of_fo {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (henv : LEnvOk (m.stripExts exts) env) :
    ∀ (code : LcCode) (c : LCtx),
      code.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (c.jps.map fun p => (p.1, p.2.2)) = true →
      LMMono (lowerCodeWithExts exts env c code) :=
  lowerCodeWithExts_mono_core (fun d hd => by
    have hdFo := m_decl_inFirstOrderExts hfrag hd
    simp only [LcDecl.inFirstOrderExts, Bool.and_eq_true] at hdFo; exact hdFo.1.1.2) henv

theorem lowerCode_mono_of_fo {m : LcModule} {env : LEnv}
    (hfrag : m.inFirstOrderFragment = true) (henv : LEnvOk m env)
    (code : LcCode) (c : LCtx)
    (hc : code.inFirstOrder m.decls (c.jps.map fun p => (p.1, p.2.2)) = true) :
    LMMono (lowerCode env c code) := by
  rw [← lowerCodeWithExts_nil]
  exact lowerCodeWithExts_mono_core (m := m) (exts := []) (allowBigNat := false)
    (fun d hd => by
      rw [LcModule.stripExts_nil] at hd
      have hdFo := m_decl_inFirstOrder hfrag hd
      simp only [LcDecl.inFirstOrder, Bool.and_eq_true] at hdFo; exact hdFo.1.1.2)
    (by simpa [LcModule.stripExts_nil] using henv) code c
    (by simpa [LcModule.stripExts_nil, LcCode.inFirstOrderExts_nil_false] using hc)

theorem ctxVar_run_eq {c : LCtx} {x n n' : Nat} {p : LArg × LcTy}
    (h : (c.var x).run n = .ok (p, n')) :
    n' = n ∧ List.lookup x c.vars = some p := by
  dsimp only [LCtx.var] at h
  cases hlu : List.lookup x c.vars with
  | none =>
    simp [hlu, lfail, StateT.run, throw, throwThe, MonadExceptOf.throw,
      StateT.lift, Functor.map, Except.map] at h
  | some q =>
    simp [hlu, pure, Pure.pure, StateT.run, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.symm, h.1 ▸ rfl⟩

/-! ## §2. Simulation Invariant Transfer & Join Helpers -/

/-- Transfers `HSimInv` across fresh variable/label allocations that preserve ids below `n`. -/
theorem HSimInv.transfer {Δ : HEnv} {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx}
    {n m : Nat} {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL ρL' : Frontend.C0.VEnv} {JL JL' : Frontend.C0.JEnv}
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hn : n ≤ m)
    (hρ : VEnvAgreeBelow n ρL' ρL)
    (hJ : JEnvAgreeBelow n JL' JL) :
    HSimInv Δ rt R c m QH XH QT XT JH ρH ρL' JL' := by
  refine HSimInv.mk (ctxIdsBelow_mono hn hsim.idsOk) ?_ ?_ ?_ ?_ hsim.postRel hsim.xpostRel
  · exact (hρ.eval hsim.idsOk.1).trans hsim.rtOk
  · intro x ty w hx
    obtain ⟨a, h, hlu, hev⟩ := hsim.varRel x ty w hx
    exact ⟨a, h, hlu, (hρ.eval (ctxIdsBelow_lookup_var hsim.idsOk hlu)).trans hev⟩
  · intro j lbl ts hlu
    obtain ⟨k, hget, hk⟩ := hsim.jpRel j lbl ts hlu
    exact ⟨k, (hJ lbl (ts.map (·.toTTy)) (ctxIdsBelow_lookup_jp hsim.idsOk hlu)).trans hget, hk⟩
  · intro lbl heq
    obtain ⟨k, hget, hk⟩ := hsim.loopRel lbl heq
    exact ⟨k, (hJ lbl (c.params.map (·.toTTy)) (hsim.idsOk.2.2.2 lbl heq)).trans hget, hk⟩

theorem VEnv.bind_cast_tys (ρ : Frontend.C0.VEnv) (bs : List Frontend.C0.LVar)
    {ts₁ ts₂ : List Ty} (h : ts₁ = ts₂) (xs : Tup Val ts₁) :
    ρ.bind bs ts₂ (h ▸ xs) = ρ.bind bs ts₁ xs := by
  cases h; rfl

theorem evalArgs_getElem_of_wordsOfTup {ρ : Frontend.C0.VEnv} :
    ∀ (ts : List Ty) (as : List LArg) (xs : Tup Val ts) (ws : List Word),
      evalArgs ρ ts as = some xs →
      wordsOfTup xs = ws →
      ∀ (i : Nat) (hi : i < ts.length) (hia : i < as.length) (hiw : i < ws.length),
        ∃ (h : ws[i].fst = ts[i]), LArg.eval ρ ts[i] as[i] = some (h ▸ ws[i].snd)
  | [], _, _, _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | t :: ts', [], _, _, hev, _, _, _, _, _ => by
    dsimp only [evalArgs] at hev
    cases hev
  | t :: ts', a :: as', (v, vs), ws, hev, hws, i, hi, hia, hiw => by
    dsimp only [evalArgs] at hev
    cases heva : LArg.eval ρ t a with
    | none => simp [heva] at hev
    | some va =>
      cases hevs : evalArgs ρ ts' as' with
      | none => simp [heva, hevs] at hev
      | some vvs =>
        simp only [heva, hevs, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        dsimp only [wordsOfTup] at hws
        cases hws
        cases i with
        | zero => exact ⟨rfl, heva⟩
        | succ j =>
          exact evalArgs_getElem_of_wordsOfTup ts' as' vvs (wordsOfTup vvs) hevs rfl j
            (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hia) (Nat.lt_of_succ_lt_succ hiw)

private theorem larg_eval_cast_ty {ρ : Frontend.C0.VEnv} {a : LArg} {t₁ t₂ : Ty}
    (ht : t₁ = t₂) {wt : Ty} (hw : wt = t₁) (wv : Val wt)
    (hev : LArg.eval ρ t₁ a = some (hw ▸ wv)) :
    LArg.eval ρ t₂ a = some ((hw.trans ht) ▸ wv) := by
  cases ht; exact hev

theorem VarRel.bindAll_of_pushJp {c' : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv}
    {n : Nat} {ps : List LcParam} {as : List Word}
    (hc : ctxIdsBelow c' (n + 1)) (hvar : VarRel c' ρH ρL) (hpm : paramsMatch ps as)
    {xs : Tup Val (ps.map (·.ty.toTTy))} (hws : wordsOfTup xs = as) :
    let pvs := mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)
    let hpvTy : pvs.map (·.ty) = ps.map (·.ty.toTTy) := mkFreshVars_map_ty _ (n + 1)
    VarRel (c'.bindAll ps (pvs.map vArg)) (ρH.bindAll ps as)
      (ρL.bind pvs (pvs.map (·.ty)) (hpvTy ▸ xs)) := by
  intro pvs hpvTy
  have hevVars : evalArgs (ρL.bind pvs (pvs.map (·.ty)) (hpvTy ▸ xs))
      (ps.map (·.ty.toTTy)) (pvs.map vArg) = some xs := by
    rw [VEnv.bind_cast_tys ρL pvs hpvTy.symm xs]
    exact evalArgs_bind_mkFreshVars (ps.map (·.ty.toTTy)) (n + 1) ρL xs
  have hvarFresh : VarRel c' ρH (ρL.bind pvs (pvs.map (·.ty)) (hpvTy ▸ xs)) :=
    VarRel.bind_fresh _ hc hvar fun b hb => (mkFreshVars_id_bounds _ (n + 1) b hb).1
  have hlen : (pvs.map vArg).length = ps.length := by
    simp [pvs, mkFreshVars_length]
  refine VarRel.bindAll hvarFresh hlen hpm (fun i hi hia hiw => ?_)
  have hget := evalArgs_getElem_of_wordsOfTup (ps.map (·.ty.toTTy)) (pvs.map vArg) xs as
    hevVars hws i (by simp [hi]) hia hiw
  obtain ⟨hw, hev⟩ := hget
  have htyEq : (List.map (fun x => x.ty.toTTy) ps)[i]'(by simp [hi]) = ps[i].ty.toTTy := by simp
  exact ⟨hw.trans htyEq, larg_eval_cast_ty htyEq hw as[i].snd hev⟩

/-! ## §3. Case Dispatch Soundness (`dispatchAlts_wp`, `lowerCases_sound`) -/

private theorem width_ge_8_of_isScalar {ty : LcTy} (h : ty.isScalar = true) : 8 ≤ ty.width := by
  cases ty <;> simp [LcTy.isScalar, LcTy.width] at h ⊢

private theorem lcty_beq_object {x : LcTy} : (x == .object) = true ↔ x = .object := by
  cases x <;> decide

private theorem lcty_beq_tagged {x : LcTy} : (x == .tagged) = true ↔ x = .tagged := by
  cases x <;> decide

private theorem setWidth_64_of_eq {w : Nat} (hw : w = 64) (v : BitVec w) :
    BitVec.setWidth 64 v = hw ▸ v := by
  cases hw; simp

private theorem larg_eval_width64 {ρ : Frontend.C0.VEnv} {a : LArg} {w : Nat}
    (hw : w = 64) (v : BitVec w) (v64 : BitVec 64) (hv : v64 = hw ▸ v)
    (hev : LArg.eval ρ (Ty.bits w) a = some v) :
    LArg.eval ρ i64 a = some v64 := by
  cases hw; subst hv; exact hev

theorem pure_run_eq {α : Type} {a b : α} {n n' : Nat}
    (h : (pure a : LM α).run n = .ok (b, n')) : a = b ∧ n = n' :=
  (sem_lm_pure_run a n).mp h

private theorem eq_of_bitVec_ofNat_eq {w tag ci : Nat}
    (h8 : 8 ≤ w) (ht : tag < 2 ^ w) (hc : ci < 256)
    (heq : BitVec.ofNat w tag = BitVec.ofNat w ci) :
    ci = tag := by
  have hcLt : ci < 2 ^ w :=
    Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (n := 2) (by decide) h8)
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hcLt] at hnat
  exact hnat.symm

@[expose] def isCtorPat (p : LcPat × LcCode) : Bool :=
  match p.1 with | .ctor _ _ => true | _ => false

@[expose] def isDfltPat (p : LcPat × LcCode) : Bool :=
  match p.1 with | .dflt => true | _ => false

@[expose] def altsPred (tag : Nat) (B : LcCode → Prop) :
    List (LcPat × LcCode) → Prop → Prop
  | [], kD => kD
  | (.ctor ci _, b) :: rest, kD => if ci = tag then B b else altsPred tag B rest kD
  | (.dflt, _) :: rest, kD => altsPred tag B rest kD

@[expose] def dfltPred (B : LcCode → Prop) : List (LcPat × LcCode) → Prop
  | [] => False
  | (.dflt, b) :: _ => B b
  | (.ctor _ _, _) :: rest => dfltPred B rest

private theorem altsPred_mono {tag : Nat} {B : LcCode → Prop} {kD₁ kD₂ : Prop}
    (hk : kD₁ → kD₂) : ∀ (alts : List (LcPat × LcCode)), altsPred tag B alts kD₁ →
      altsPred tag B alts kD₂
  | [], h => hk h
  | (.ctor ci _, b) :: rest, h => by
    dsimp only [altsPred] at h ⊢
    by_cases hci : ci = tag
    · simpa [hci] using h
    · simp only [hci, ↓reduceIte] at h ⊢
      exact altsPred_mono hk rest h
  | (.dflt, _) :: rest, h => altsPred_mono hk rest h

public theorem altsPred_iff_filter (tag : Nat) (B : LcCode → Prop) (kD : Prop) :
    ∀ (alts : List (LcPat × LcCode)),
      altsPred tag B alts kD ↔ altsPred tag B (alts.filter isCtorPat) kD
  | [] => Iff.rfl
  | (.ctor ci _, b) :: rest => by
    simp only [List.filter_cons]
    have hc : isCtorPat (.ctor ci ‹_›, b) = true := rfl
    rw [hc, ite_eq_left rfl]
    dsimp only [altsPred]
    by_cases hci : ci = tag
    · simp [hci]
    · simp [hci, altsPred_iff_filter tag B kD rest]
  | (.dflt, _) :: rest => by
    simp only [List.filter_cons, isCtorPat]
    dsimp only [altsPred]
    exact altsPred_iff_filter tag B kD rest

public theorem dfltPred_iff_filter (B : LcCode → Prop) :
    ∀ (alts : List (LcPat × LcCode)),
      dfltPred B alts ↔ dfltPred B (alts.filter isDfltPat)
  | [] => Iff.rfl
  | (.dflt, _) :: _ => by
    simp only [List.filter_cons, isDfltPat]
    rfl
  | (.ctor _ _, _) :: rest => by
    simp only [List.filter_cons, isDfltPat]
    dsimp only [dfltPred]
    exact dfltPred_iff_filter B rest

private theorem filter_ctor_map {f : LcCode → LM LExpr}
    (p : LcPat × LM LExpr → Bool)
    (hc : ∀ c n b, p (.ctor c n, b) = true) (hd : ∀ b, p (.dflt, b) = false) :
    ∀ (alts : List (LcPat × LcCode)),
      (alts.map (fun q => (q.1, f q.2))).filter p =
        (alts.filter isCtorPat).map (fun q => (q.1, f q.2))
  | [] => rfl
  | (.ctor c n, b) :: rest => by
    simp only [List.map_cons, List.filter_cons, isCtorPat, hc c n (f b), ↓reduceIte,
      filter_ctor_map p hc hd rest]
  | (.dflt, b) :: rest => by
    simp only [List.map_cons, List.filter_cons, isCtorPat, hd (f b), Bool.false_eq_true,
      ↓reduceIte, filter_ctor_map p hc hd rest]

private theorem filter_dflt_map {f : LcCode → LM LExpr}
    (p : LcPat × LM LExpr → Bool)
    (hc : ∀ c n b, p (.ctor c n, b) = false) (hd : ∀ b, p (.dflt, b) = true) :
    ∀ (alts : List (LcPat × LcCode)),
      (alts.map (fun q => (q.1, f q.2))).filter p =
        (alts.filter isDfltPat).map (fun q => (q.1, f q.2))
  | [] => rfl
  | (.ctor c n, b) :: rest => by
    simp only [List.map_cons, List.filter_cons, isDfltPat, hc c n (f b), Bool.false_eq_true,
      ↓reduceIte, filter_dflt_map p hc hd rest]
  | (.dflt, b) :: rest => by
    simp only [List.map_cons, List.filter_cons, isDfltPat, hd (f b), ↓reduceIte,
      filter_dflt_map p hc hd rest]

public theorem dispatchAlts_wp_generic {rs : List Ty} {Γ : Env} {QT : Post rs} {XT : XPost}
    {mem : Mem 64} {lbr : LcCode → LM LExpr} {B : LcCode → Prop} {w tag : Nat}
    (hw8 : 8 ≤ w) (htag : tag < 2 ^ w) :
    ∀ (cs ds : List (LcPat × LcCode)) (n n' : Nat) (e : LExpr)
      (ρL : Frontend.C0.VEnv) (JL : Frontend.C0.JEnv) (tagArg : LArg),
      cs ++ ds ≠ [] →
      (∀ p ∈ cs, ∃ ci nm, p.1 = .ctor ci nm ∧ ci < 256) →
      (∀ p ∈ ds, p.1 = .dflt) →
      (∀ p ∈ cs ++ ds, LMMono (lbr p.2)) →
      altsPred tag B cs (dfltPred B ds) →
      StateT.run (dispatchAlts tagArg w ((cs ++ ds).map (fun p => (p.1, lbr p.2)))) n =
        .ok (e, n') →
      LArg.eval ρL (Ty.bits w) tagArg = some (BitVec.ofNat w tag) →
      argIdsBelow tagArg n →
      (∀ p ∈ cs ++ ds, ∀ nr nr' ek ρ' J',
        n ≤ nr → VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
        StateT.run (lbr p.2) nr = .ok (ek, nr') →
        B p.2 → LExpr.wp Γ QT XT ek ρ' J' mem) →
      LExpr.wp Γ QT XT e ρL JL mem
  | [], [], _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _ => by simp at hne
  | [], (.dflt, b) :: [], n, n', e, ρL, JL, _, _, _, _, _, hhw, hrun, _, _, hBr => by
    simp only [List.nil_append, List.map_cons, List.map_nil] at hrun
    dsimp only [dispatchAlts] at hrun
    dsimp only [altsPred, dfltPred] at hhw
    exact hBr (.dflt, b) (by simp) n n' e ρL JL (Nat.le_refl n)
      (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) hrun hhw
  | [], (.dflt, b) :: d2 :: ds', n, n', e, ρL, JL, tagArg, _, _, _, _, hhw, hrun, _, _, hBr => by
    simp only [List.nil_append, List.map_cons] at hrun
    dsimp only [dispatchAlts] at hrun
    dsimp only [altsPred, dfltPred] at hhw
    exact hBr (.dflt, b) (by simp) n n' e ρL JL (Nat.le_refl n)
      (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) hrun hhw
  | [], (.ctor ci nm, b) :: _, _, _, _, _, _, _, _, _, hdsPat, _, _, _, _, _, _ => by
    exfalso; have h := hdsPat (.ctor ci nm, b) (by simp); cases h
  | (.dflt, b) :: _, _, _, _, _, _, _, _, _, hcsPat, _, _, _, _, _, _, _ => by
    exfalso; obtain ⟨_, _, hcon, _⟩ := hcsPat (.dflt, b) (by simp); injection hcon
  | (.ctor ci nm, b) :: cs', ds, n, n', e, ρL, JL, tagArg, _, hcsPat, hdsPat,
      hmono, hhw, hrun, hEv, hId, hBr => by
    cases hrest : cs' ++ ds with
    | nil =>
      have hcs0 : cs' = [] := (List.append_eq_nil_iff.mp hrest).1
      have hds0 : ds = [] := (List.append_eq_nil_iff.mp hrest).2
      subst hcs0; subst hds0
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hrun
      dsimp only [dispatchAlts] at hrun
      dsimp only [altsPred, dfltPred] at hhw
      by_cases hci : ci = tag
      · rw [ite_eq_left hci] at hhw
        exact hBr (.ctor ci nm, b) (by simp) n n' e ρL JL (Nat.le_refl n)
          (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) hrun hhw
      · rw [ite_eq_right hci] at hhw; cases hhw
    | cons p2 rest2 =>
      have hneRest : cs' ++ ds ≠ [] := by rw [hrest]; simp
      have hmap : (((.ctor ci nm, b) :: cs') ++ ds).map (fun p => (p.1, lbr p.2)) =
          (.ctor ci nm, lbr b) :: ((cs' ++ ds).map (fun p => (p.1, lbr p.2))) := by simp
      have hmapNe : ((cs' ++ ds).map (fun p => (p.1, lbr p.2))) ≠ [] :=
        fun hnil => hneRest (List.map_eq_nil_iff.mp hnil)
      rw [hmap] at hrun
      rw [show ((cs' ++ ds).map (fun p => (p.1, lbr p.2))) =
          (p2.1, lbr p2.2) :: rest2.map (fun p => (p.1, lbr p.2)) from by
        have := congrArg (List.map (fun p => (p.1, lbr p.2))) hrest; simpa using this] at hrun
      dsimp only [dispatchAlts] at hrun
      rw [← show ((cs' ++ ds).map (fun p => (p.1, lbr p.2))) =
          (p2.1, lbr p2.2) :: rest2.map (fun p => (p.1, lbr p.2)) from by
        have := congrArg (List.map (fun p => (p.1, lbr p.2))) hrest; simpa using this] at hrun
      refine cmpOp_wp hrun hEv (LArg.eval_imm_self ρL (Ty.bits w) (BitVec.ofNat w ci))
        (fun r ek ρ' hrunK hrId hagr hEvEq => ?_)
      simp only [lm_bind_run] at hrunK
      rcases hrunK with ⟨tb, n2, htb, eb, n3, heb, hpure⟩
      simp only [pure, Pure.pure, StateT.run, StateT.pure] at hpure
      rcases hpure with ⟨rfl, rfl⟩
      have hciLt : ci < 256 := by
        obtain ⟨ci', _, heq, hlt⟩ := hcsPat (.ctor ci nm, b) (by simp)
        injection heq with hci; exact hci ▸ hlt
      have hn2 : n + 1 ≤ n2 := hmono (.ctor ci nm, b) (by simp) _ _ _ htb
      have hn'2 : n ≤ n2 := Nat.le_trans (Nat.le_succ n) hn2
      dsimp only [altsPred] at hhw
      simp only [CmpOp.evalBits] at hEvEq
      refine wp_jnz hEvEq (fun htrue => ?_) (fun hfalse => ?_)
      · have hbv : BitVec.ofNat w tag = BitVec.ofNat w ci := by
          simpa [decide_eq_true_iff] using htrue
        have hEqTag : ci = tag := eq_of_bitVec_ofNat_eq hw8 htag hciLt hbv
        simp only [hEqTag, ↓reduceIte] at hhw
        exact hBr (.ctor ci nm, b) (by simp) (n + 1) n2 tb ρ' JL (Nat.le_succ n)
          hagr (JEnvAgreeBelow.refl n JL) htb hhw
      · have hbv : BitVec.ofNat w tag ≠ BitVec.ofNat w ci := by
          simpa [decide_eq_true_iff] using hfalse
        have hNeTag : ci ≠ tag := fun heq => hbv (heq ▸ rfl)
        simp only [hNeTag, ↓reduceIte] at hhw
        have hEv' : LArg.eval ρ' (Ty.bits w) tagArg = some (BitVec.ofNat w tag) :=
          (hagr.eval hId).trans hEv
        have hId' : argIdsBelow tagArg n2 := argIdsBelow_mono hn'2 hId
        exact dispatchAlts_wp_generic hw8 htag cs' ds n2 n' eb ρ' JL tagArg hneRest
          (fun p hp => hcsPat p (by simp [hp])) hdsPat
          (fun p hp => hmono p (by simp [hp])) hhw heb hEv' hId'
          (fun p hp nr nr' ek' ρ'' J'' hnr hagr2 hJ2 hek' hwpP =>
            hBr p (by simp [hp]) nr nr' ek' ρ'' J'' (Nat.le_trans hn'2 hnr)
              ((hagr2.mono hn'2).trans hagr) (hJ2.mono hn'2) hek' hwpP)

/-- Core `lowerCases` soundness taking only `ctxIdsBelow` and `VarRel`, shared by `lowerCases_sound`
and `lowerCasesWithExts_sound`. -/
public theorem lowerCases_sound_core {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x n n' : Nat}
    {alts : List (LcPat × LcCode)} {altsL : List (LcPat × LM LExpr)} {e : LExpr}
    {rs : List Ty} {QT : Post rs} {XT : XPost}
    {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : Frontend.C0.JEnv}
    {σ : HState} {mem : Mem 64}
    (lbr : LcCode → LM LExpr) (B : LcCode → Prop)
    (hAltsMap : altsL = alts.map (fun p => (p.1, lbr p.2)))
    (hctors : ∀ p ∈ alts, ∀ ci nm, p.1 = .ctor ci nm → ci < 256)
    (hmono : ∀ p ∈ alts, LMMono (lbr p.2))
    (hrun : (lowerCases c x altsL).run n = .ok (e, n'))
    (hids : ctxIdsBelow c n) (hvar : VarRel c ρH ρL)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : ∃ tag, σ.casesTag ρH x tag ∧ altsPred tag B alts (dfltPred B alts))
    (hBr : ∀ p ∈ alts, ∀ nr nr' ek ρ' J',
      n ≤ nr → VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (lbr p.2).run nr = .ok (ek, nr') → B p.2 → LExpr.wp Γ QT XT ek ρ' J' mem) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCases] at hrun
  rw [lm_bind_run] at hrun
  rcases hrun with ⟨⟨xa, xt⟩, n1, hvarRun, hrunCases⟩
  obtain ⟨hn1, hlu⟩ := ctxVar_run_eq hvarRun
  subst n1
  have hxaId : argIdsBelow xa n := ctxIdsBelow_lookup_var hids hlu
  rcases hwp with ⟨tag, hcasesTag, hhwAlts⟩
  dsimp only [HState.casesTag] at hcasesTag
  cases hρ : ρH x with
  | none => simp [hρ] at hcasesTag
  | some p =>
    rcases p with ⟨ty, ⟨tWord, v⟩⟩
    cases tWord with
    | bool | float _ | pair _ _ => simp [hρ] at hcasesTag
    | bits w =>
      simp only [hρ] at hcasesTag
      obtain ⟨hwEq, hcasesBody⟩ := hcasesTag
      obtain ⟨la, _, hlaLu, hEvLa⟩ := hvar x ty ⟨Ty.bits w, v⟩ hρ
      rw [hlu] at hlaLu
      injection hlaLu with hlap
      have rfl_la : la = xa := (congrArg Prod.fst hlap).symm
      have rfl_ty : ty = xt := (congrArg Prod.snd hlap).symm
      subst la; subst ty
      have hw : w = xt.width := hwEq
      subst hw
      dsimp only [Val] at v
      have hEvXa : LArg.eval ρL (Ty.bits xt.width) xa = some v := by
        dsimp only [LcTy.toTTy] at hEvLa
        exact hEvLa
      let cs := alts.filter isCtorPat
      let ds := alts.filter isDfltPat
      have hmapEq : ∀ (f1 f2 : LcPat × LM LExpr → Bool),
          (∀ c n b, f1 (.ctor c n, b) = true) → (∀ b, f1 (.dflt, b) = false) →
          (∀ c n b, f2 (.ctor c n, b) = false) → (∀ b, f2 (.dflt, b) = true) →
          altsL.filter f1 ++ altsL.filter f2 = (cs ++ ds).map (fun p => (p.1, lbr p.2)) := by
        intro f1 f2 h1c h1d h2c h2d
        rw [hAltsMap, filter_ctor_map f1 h1c h1d, filter_dflt_map f2 h2c h2d, ← List.map_append]
      have hhw : altsPred tag B cs (dfltPred B ds) := by
        have hc := (altsPred_iff_filter tag B (dfltPred B alts) alts).mp hhwAlts
        exact altsPred_mono (fun h => (dfltPred_iff_filter B alts).mp h) cs hc
      have hmemAlts : ∀ p ∈ cs ++ ds, p ∈ alts := by
        intro p hp
        simp only [List.mem_append, cs, ds, List.mem_filter] at hp
        rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp
      have hcsPat : ∀ p ∈ cs, ∃ ci nm, p.1 = .ctor ci nm ∧ ci < 256 := by
        intro p hp
        have hpMem : p ∈ alts := hmemAlts p (List.mem_append_left _ hp)
        have hfo := hctors p hpMem
        have hpF := (List.mem_filter.mp hp).2
        cases hp1 : p.1 with
        | ctor ci nm => exact ⟨ci, nm, rfl, hfo ci nm hp1⟩
        | dflt => simp [isCtorPat, hp1] at hpF
      have hdsPat : ∀ p ∈ ds, p.1 = .dflt := by
        intro p hp
        have hpF := (List.mem_filter.mp hp).2
        cases hp1 : p.1 with
        | dflt => rfl
        | ctor _ _ => simp [isDfltPat, hp1] at hpF
      have hmonoCD : ∀ p ∈ cs ++ ds, LMMono (lbr p.2) :=
        fun p hp => hmono p (hmemAlts p hp)
      have hBrCD : ∀ p ∈ cs ++ ds, ∀ nr nr' ek ρ' J',
          n ≤ nr → VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
          (lbr p.2).run nr = .ok (ek, nr') → B p.2 → LExpr.wp Γ QT XT ek ρ' J' mem := by
        intro p hp nr nr' ek ρ' J' hnr hagr hJ hek hwpP
        exact hBr p (hmemAlts p hp) nr nr' ek ρ' J' hnr hagr hJ hek hwpP
      dsimp only at hrunCases
      rw [hmapEq _ _ (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)]
        at hrunCases
      cases hcd : cs ++ ds with
      | nil =>
        have hcs0 : cs = [] := (List.append_eq_nil_iff.mp hcd).1
        have hds0 : ds = [] := (List.append_eq_nil_iff.mp hcd).2
        rw [hcs0, hds0] at hhw
        cases hhw
      | cons p1 rest =>
        cases rest with
        | nil =>
          simp only [hcd, List.map_cons, List.map_nil] at hrunCases
          have hp1Mem : p1 ∈ cs ++ ds := by rw [hcd]; simp
          cases hcsVal : cs with
          | nil =>
            rw [hcsVal, List.nil_append] at hcd
            have hpPat := hdsPat p1 (by rw [hcd]; simp)
            rcases p1 with ⟨pat1, b1⟩; dsimp only at hpPat; subst hpPat
            rw [hcsVal, hcd] at hhw; dsimp only [altsPred, dfltPred] at hhw
            exact hBrCD (.dflt, b1) hp1Mem n n' e ρL JL (Nat.le_refl n)
              (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) hrunCases hhw
          | cons a tl =>
            have htlDs : tl = [] ∧ ds = [] ∧ p1 = a := by
              rw [hcsVal, List.cons_append] at hcd
              injection hcd with ha hrest
              exact ⟨(List.append_eq_nil_iff.mp hrest).1,
                (List.append_eq_nil_iff.mp hrest).2, ha.symm⟩
            rcases htlDs with ⟨rfl, hds0, rfl⟩
            obtain ⟨ci, nm, hpPat, _⟩ := hcsPat p1 (by rw [hcsVal]; simp)
            rcases p1 with ⟨pat1, b1⟩; dsimp only at hpPat; subst hpPat
            rw [hcsVal, hds0] at hhw; dsimp only [altsPred, dfltPred] at hhw
            by_cases hci : ci = tag
            · rw [ite_eq_left hci] at hhw
              exact hBrCD (.ctor ci nm, b1) hp1Mem n n' e ρL JL (Nat.le_refl n)
                (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) hrunCases hhw
            · rw [ite_eq_right hci] at hhw; cases hhw
        | cons p2 rest2 =>
          have hneCD : cs ++ ds ≠ [] := by rw [hcd]; simp
          have hmapCons : List.map (fun p => (p.1, lbr p.2)) (cs ++ ds) =
              (p1.1, lbr p1.2) :: (p2.1, lbr p2.2) ::
                List.map (fun p => (p.1, lbr p.2)) rest2 := by
            rw [hcd]; rfl
          rw [hmapCons] at hrunCases
          dsimp only at hrunCases
          rw [← hmapCons] at hrunCases
          by_cases hsc : xt.isScalar = true
          · simp only [hsc, ↓reduceIte] at hrunCases hcasesBody
            have h8 := width_ge_8_of_isScalar hsc
            have htagLt : tag < 2 ^ xt.width := hcasesBody ▸ v.isLt
            have hEvOfNat :
                LArg.eval ρL (Ty.bits xt.width) xa = some (BitVec.ofNat xt.width tag) := by
              have hvEq : BitVec.ofNat xt.width tag = v := by
                rw [hcasesBody]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]
              rw [hvEq]
              exact hEvXa
            exact dispatchAlts_wp_generic h8 htagLt cs ds n n' e ρL JL xa hneCD hcsPat hdsPat
              hmonoCD hhw hrunCases hEvOfNat hxaId hBrCD
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hrunCases hcasesBody
            by_cases hobjB : (xt == .object) = true
            · have hobj := lcty_beq_object.mp hobjB
              subst hobj
              dsimp only [LcTy.width] at v
              simp only [hobjB, ↓reduceIte] at hrunCases
              simp only [↓reduceIte] at hcasesBody
              obtain ⟨_, o, hoMem, hoAddr, hoWf, hoTag⟩ := hcasesBody
              have hload := mem_load_lcnfObj_tag hoMem hoWf hoAddr hm
              have h8 : 8 ≤ 8 := Nat.le_refl 8
              have htagLt : tag < 2 ^ 8 := by rw [hoTag]; exact hoWf.2.2.2.2.2.1
              refine lm_loadAt_wp hrunCases hEvXa hxaId hload
                (fun r ek ρ' nr hnr hek hrId hagr hrEv => ?_)
              have hrEv' : LArg.eval ρ' (Ty.bits 8) r = some (BitVec.ofNat 8 tag) := by
                rw [hoTag]; exact hrEv
              exact dispatchAlts_wp_generic h8 htagLt cs ds nr n' ek ρ' JL r hneCD hcsPat hdsPat
                hmonoCD hhw hek hrEv' hrId
                (fun p hp nr2 nr2' ek2 ρ2 J2 hnr2 hagr2 hJ2 hek2 hwpP =>
                  hBrCD p hp nr2 nr2' ek2 ρ2 J2 (Nat.le_trans (by omega) hnr2)
                    ((hagr2.mono (by omega)).trans hagr) (hJ2.mono (by omega)) hek2 hwpP)
            · have hobjNe : xt ≠ .object := fun heq => hobjB (lcty_beq_object.mpr heq)
              have hobjF : (xt == .object) = false := Bool.eq_false_iff.mpr hobjB
              simp only [hobjF, Bool.false_eq_true, ↓reduceIte] at hrunCases
              simp only [hobjNe, ↓reduceIte] at hcasesBody
              by_cases htagB : (xt == .tagged) = true
              · have htagTy := lcty_beq_tagged.mp htagB
                subst htagTy
                dsimp only [LcTy.width] at v
                simp only [htagB, ↓reduceIte] at hrunCases
                simp only [↓reduceIte] at hcasesBody
                have htagEq : tag = (BitVec.setWidth 64 v >>> 1).toNat := hcasesBody.2
                have htagLt : tag < 2 ^ 64 := by
                  rw [htagEq]; exact (BitVec.setWidth 64 v >>> 1).isLt
                refine lshr64_wp hrunCases hEvXa (LArg.eval_imm_self ρL i64 1#64)
                  (fun r ek ρ' hek hrId hagr hrEv => ?_)
                have h1Mod : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
                rw [h1Mod] at hrEv
                have hrEv' : LArg.eval ρ' (Ty.bits 64) r = some (BitVec.ofNat 64 tag) := by
                  have hvSelf : BitVec.setWidth 64 v = v := by
                    have := v.isLt
                    bv_omega
                  have hvEq : BitVec.ofNat 64 tag = v >>> 1 := by
                    rw [htagEq, hvSelf]
                    bv_omega
                  rw [hvEq]; exact hrEv
                exact dispatchAlts_wp_generic (by omega) htagLt cs ds (n + 1) n' ek ρ' JL r
                  hneCD hcsPat hdsPat hmonoCD hhw hek hrEv' hrId
                  (fun p hp nr2 nr2' ek2 ρ2 J2 hnr2 hagr2 hJ2 hek2 hwpP =>
                    hBrCD p hp nr2 nr2' ek2 ρ2 J2 (Nat.le_trans (Nat.le_succ n) hnr2)
                      ((hagr2.mono (Nat.le_succ n)).trans hagr)
                      (hJ2.mono (Nat.le_succ n)) hek2 hwpP)
              · have htagNe : xt ≠ .tagged := fun heq => htagB (lcty_beq_tagged.mpr heq)
                have htagF : (xt == .tagged) = false := Bool.eq_false_iff.mpr htagB
                simp only [htagF, Bool.false_eq_true, ↓reduceIte] at hrunCases
                simp only [htagNe, ↓reduceIte] at hcasesBody
                have hwid64 : xt.width = 64 := hcasesBody.1
                let v64 : BitVec 64 := hwid64 ▸ v
                have hv64 : BitVec.setWidth 64 v = v64 := setWidth_64_of_eq hwid64 v
                have hEv64 : LArg.eval ρL i64 xa = some v64 :=
                  larg_eval_width64 hwid64 v v64 rfl hEvXa
                rw [hv64] at hcasesBody
                have htagLt : tag < 2 ^ 64 := by
                  have hb := hcasesBody.2
                  by_cases hbit : (v64 &&& 1#64) ≠ 0#64
                  · rw [ite_eq_left hbit] at hb; rw [hb]; exact (v64 >>> 1).isLt
                  · rw [ite_eq_right hbit] at hb
                    obtain ⟨o, _, _, hwf, htagO⟩ := hb
                    rw [htagO]; exact Nat.lt_trans hwf.2.2.2.2.2.1 (by decide)
                refine isScalarObj_wp hrunCases hEv64 (fun s ekJ ρ1 hrunJ hsId hagr1 hsEv => ?_)
                let Inv : Val i64 → Mem 64 → Prop := fun vJ m1 =>
                  vJ = BitVec.ofNat 64 tag ∧ m1 = mem
                have hdispMono : LMMono
                    (dispatchAlts (vArg { id := n + 2 + 1, name := "", ty := i64 }) 64
                    ((cs ++ ds).map (fun p => (p.1, lbr p.2)))) :=
                  dispatchAlts_mono _ 64 _ (fun q hq => by
                    rw [List.mem_map] at hq
                    obtain ⟨p, hpMem, rfl⟩ := hq
                    exact hmonoCD p hpMem)
                refine withJoin1_wp Inv hrunJ hdispMono
                  (fun r blk n2 J' hblk hrId hJ1 vJ m1 hInvJ hagr2 hrEv => ?_)
                  (fun j body n2 J' hn2 hpre hJ1 hj => ?_)
                · obtain ⟨hvJ, rfl⟩ := hInvJ
                  subst hvJ
                  exact dispatchAlts_wp_generic (by omega) htagLt cs ds (n + 2 + 2) n2 blk
                    (ρ1.set (n + 2 + 1) i64 (BitVec.ofNat 64 tag)) J' r
                    hneCD hcsPat hdsPat hmonoCD hhw hblk hrEv hrId
                    (fun p hp nr2 nr2' ek2 ρ2 J2 hnr2 hagr3 hJ3 hek2 hwpP =>
                      have hagr0 : VEnvAgreeBelow n ρ2 ρL :=
                        ((hagr3.mono (by omega)).trans (hagr2.mono (by omega))).trans hagr1
                      have hJ0 : JEnvAgreeBelow n J2 JL :=
                        (hJ3.mono (by omega)).trans (hJ1.mono (by omega))
                      hBrCD p hp nr2 nr2' ek2 ρ2 J2 (Nat.le_trans (by omega) hnr2)
                        hagr0 hJ0 hek2 hwpP)
                · rw [lm_bind_run] at hpre
                  obtain ⟨ptr, n3, hptr, hrest⟩ := hpre
                  rw [lm_bind_run] at hrest
                  obtain ⟨sc, n4, hscPre, hpure⟩ := hrest
                  obtain ⟨hbodyEq, hn4Eq⟩ := pure_run_eq hpure
                  subst hbodyEq; subst hn4Eq
                  have hxaEv1 : LArg.eval ρ1 i64 xa = some v64 := (hagr1.eval hxaId).trans hEv64
                  have hxaId2 : argIdsBelow xa n2 := argIdsBelow_mono (by omega) hxaId
                  refine wp_jnz hsEv (fun htrue => ?_) (fun hfalse => ?_)
                  · have hvBit : v64 &&& 1#64 ≠ 0#64 := of_decide_eq_true htrue
                    have hb := hcasesBody.2
                    rw [ite_eq_left hvBit] at hb
                    refine lshr64_wp hscPre hxaEv1 (LArg.eval_imm_self ρ1 i64 1#64)
                      (fun rS ekS ρS hekS _ _ hrEvS => ?_)
                    obtain ⟨hekEq, _⟩ := pure_run_eq hekS
                    subst hekEq
                    have h1Mod : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
                    rw [h1Mod] at hrEvS
                    have hvEq : v64 >>> 1 = BitVec.ofNat 64 tag := by
                      rw [hb]
                      bv_omega
                    exact hj J' rS ρS mem (BitVec.ofNat 64 tag)
                      (JEnvAgreeBelow.refl _ J') (hvEq ▸ hrEvS) ⟨rfl, rfl⟩
                  · have hvBit : ¬(v64 &&& 1#64 ≠ 0#64) := of_decide_eq_false hfalse
                    have hb := hcasesBody.2
                    rw [ite_eq_right hvBit] at hb
                    obtain ⟨o, hoMem, hoAddr, hoWf, hoTag⟩ := hb
                    have hload := mem_load_lcnfObj_tag hoMem hoWf hoAddr hm
                    refine lm_loadAt_wp hptr hxaEv1 hxaId2 hload
                      (fun t8 ek8 ρ8 nr8 hnr8 hek8 ht8Id hagr8 ht8Ev => ?_)
                    refine convW_wp hek8 ht8Ev ht8Id
                      (fun t64 ek64 ρ64 _ _ hek64 _ _ ht64Ev => ?_)
                    obtain ⟨hekEq, _⟩ := pure_run_eq hek64
                    subst hekEq
                    have hsetW :
                        BitVec.setWidth 64 (BitVec.ofNat 8 o.tag) = BitVec.ofNat 64 tag := by
                      have := hoWf.2.2.2.2.2.1
                      rw [hoTag]
                      bv_omega
                    exact hj J' t64 ρ64 mem (BitVec.ofNat 64 tag)
                      (JEnvAgreeBelow.refl _ J') (hsetW ▸ ht64Ev) ⟨rfl, rfl⟩

private theorem hwpDfltAlts_iff_dfltPred {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {σ : HState} :
    ∀ (alts : List (LcPat × LcCode)),
      HWpDfltAlts Δ rt retTy J ρ Q X alts σ ↔
        dfltPred (fun b => HWp Δ rt retTy J ρ Q X b σ) alts
  | [] => Iff.rfl
  | (.dflt, _) :: _ => Iff.rfl
  | (.ctor _ _, _) :: rest => by
    dsimp only [HWpDfltAlts]
    exact hwpDfltAlts_iff_dfltPred rest

private theorem hwpCtorAlts_iff_altsPred {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {tag : Nat} {kD : HState → Prop}
    {σ : HState} :
    ∀ (alts : List (LcPat × LcCode)),
      HWpCtorAlts Δ rt retTy J ρ Q X tag alts kD σ ↔
        altsPred tag (fun b => HWp Δ rt retTy J ρ Q X b σ) alts (kD σ)
  | [] => Iff.rfl
  | (.ctor ci _, b) :: rest => by
    dsimp only [HWpCtorAlts, altsPred]
    by_cases hci : ci = tag
    · simp [hci]
    · simp only [hci, ↓reduceIte]
      exact hwpCtorAlts_iff_altsPred rest
  | (.dflt, _) :: rest => by
    dsimp only [HWpCtorAlts]
    exact hwpCtorAlts_iff_altsPred rest

/-- Soundness of `lowerCases` (`LcCode.cases`). -/
theorem lowerCases_sound {m : LcModule} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x n n' : Nat}
    {alts : List (LcPat × LcCode)} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : Frontend.C0.JEnv}
    {σ : HState} {mem : Mem 64}
    (hfrag : m.inFirstOrderFragment = true) (henv : LEnvOk m env)
    (hAlts : LcAlts.inFirstOrder m.decls (c.jps.map fun p => (p.1, p.2.2)) alts = true)
    (hrun : (lowerCases c x (lowerAlts env c alts)).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.cases x alts) σ)
    (hBr : ∀ p ∈ alts, ∀ nr nr' ek ρ' J',
      n ≤ nr → VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (lowerCode env c p.2).run nr = .ok (ek, nr') →
      HSimInv Δ rt R c nr QH XH QT XT JH ρH ρ' J' →
      HWp Δ rt c.retTy JH ρH QH XH p.2 σ →
      LExpr.wp Γ QT XT ek ρ' J' mem) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  have hwp' : ∃ tag, σ.casesTag ρH x tag ∧
      altsPred tag (fun b => HWp Δ rt c.retTy JH ρH QH XH b σ) alts
        (dfltPred (fun b => HWp Δ rt c.retTy JH ρH QH XH b σ) alts) := by
    dsimp only [HWp] at hwp
    obtain ⟨tag, htag, hcAlts⟩ := hwp
    refine ⟨tag, htag, altsPred_mono (fun hd => (hwpDfltAlts_iff_dfltPred alts).mp hd) alts ?_⟩
    exact (hwpCtorAlts_iff_altsPred alts).mp hcAlts
  exact lowerCases_sound_core (lowerCode env c)
    (fun b => HWp Δ rt c.retTy JH ρH QH XH b σ)
    (lowerAlts_eq_map env c alts)
    (fun p hp => (inFirstOrder_of_mem_alts hAlts p hp).1)
    (fun p hp => lowerCode_mono_of_fo hfrag henv p.2 c
      (inFirstOrder_of_mem_alts hAlts p hp).2)
    hrun hsim.idsOk hsim.varRel hm hwp'
    (fun p hp nr nr' ek ρ' J' hnr hagr hJ hek hwpP =>
      hBr p hp nr nr' ek ρ' J' hnr hagr hJ hek (HSimInv.transfer hsim hnr hagr hJ) hwpP)

/-- Generic `lowerCases` soundness parameterized over branch lowering `lbr` and predicate `B`. -/
public theorem lowerCases_sound_generic {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x n n' : Nat}
    {alts : List (LcPat × LcCode)} {altsL : List (LcPat × LM LExpr)} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : Frontend.C0.JEnv}
    {σ : HState} {mem : Mem 64}
    (lbr : LcCode → LM LExpr) (B : LcCode → Prop)
    (hAltsMap : altsL = alts.map (fun p => (p.1, lbr p.2)))
    (hctors : ∀ p ∈ alts, ∀ ci nm, p.1 = .ctor ci nm → ci < 256)
    (hmono : ∀ p ∈ alts, LMMono (lbr p.2))
    (hrun : (lowerCases c x altsL).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : ∃ tag, σ.casesTag ρH x tag ∧ altsPred tag B alts (dfltPred B alts))
    (hBr : ∀ p ∈ alts, ∀ nr nr' ek ρ' J',
      n ≤ nr → VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (lbr p.2).run nr = .ok (ek, nr') →
      HSimInv Δ rt R c nr QH XH QT XT JH ρH ρ' J' →
      B p.2 → LExpr.wp Γ QT XT ek ρ' J' mem) :
    LExpr.wp Γ QT XT e ρL JL mem :=
  lowerCases_sound_core lbr B hAltsMap hctors hmono hrun hsim.idsOk hsim.varRel hm hwp
    (fun p hp nr nr' ek ρ' J' hnr hagr hJ hek hwpP =>
      hBr p hp nr nr' ek ρ' J' hnr hagr hJ hek (HSimInv.transfer hsim hnr hagr hJ) hwpP)

/-! ## §4. Generalized `WithExts` & Big-Nat Transfer and Case Dispatch -/

/-- Transfers `HSimInvExts` across fresh variable/label allocations preserving ids below `n`. -/
theorem HSimInvExts.transfer {Δ : HEnv} {lits : List (Nat × Nat)} {rt : BitVec 64}
    {R : Mem 64 → Prop} {c : LCtx} {n m : Nat} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL ρL' : Frontend.C0.VEnv} {JL JL' : Frontend.C0.JEnv}
    (hsim : HSimInvExts Δ lits rt R c n QH XH QT XT JH ρH ρL JL)
    (hn : n ≤ m) (hρ : VEnvAgreeBelow n ρL' ρL) (hJ : JEnvAgreeBelow n JL' JL) :
    HSimInvExts Δ lits rt R c m QH XH QT XT JH ρH ρL' JL' := by
  refine HSimInvExts.mk (ctxIdsBelow_mono hn hsim.idsOk) ?_ ?_ ?_ ?_ hsim.postRel hsim.xpostRel
  · exact (hρ.eval hsim.idsOk.1).trans hsim.rtOk
  · intro x ty w hx
    obtain ⟨a, h, hlu, hev⟩ := hsim.varRel x ty w hx
    exact ⟨a, h, hlu, (hρ.eval (ctxIdsBelow_lookup_var hsim.idsOk hlu)).trans hev⟩
  · intro j lbl ts hlu
    obtain ⟨k, hget, hk⟩ := hsim.jpRel j lbl ts hlu
    exact ⟨k, (hJ lbl (ts.map (·.toTTy)) (ctxIdsBelow_lookup_jp hsim.idsOk hlu)).trans hget, hk⟩
  · intro lbl heq
    obtain ⟨k, hget, hk⟩ := hsim.loopRel lbl heq
    exact ⟨k, (hJ lbl (c.params.map (·.toTTy)) (hsim.idsOk.2.2.2 lbl heq)).trans hget, hk⟩

/-- Generalized `lowerCases` soundness for `lowerCodeWithExts`. -/
theorem lowerCasesWithExts_sound {m : LcModule} {exts : List C0Extern} {allowBigNat : Bool}
    {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x n n' : Nat}
    {alts : List (LcPat × LcCode)} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : Frontend.C0.JEnv}
    {σ : HState} {mem : Mem 64}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (henv : LEnvOk (m.stripExts exts) env)
    (hAlts : LcAlts.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      (c.jps.map fun p => (p.1, p.2.2)) alts = true)
    (hrun : (lowerCases c x (lowerAltsWithExts exts env c alts)).run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.cases x alts) σ)
    (hBr : ∀ p ∈ alts, ∀ nr nr' ek ρ' J',
      n ≤ nr → VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (lowerCodeWithExts exts env c p.2).run nr = .ok (ek, nr') →
      HSimInvExts Δ env.bigNatLits rt R c nr QH XH QT XT JH ρH ρ' J' →
      HWp Δ rt c.retTy JH ρH QH XH p.2 σ →
      LExpr.wp Γ QT XT ek ρ' J' mem) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  have hwp' : ∃ tag, σ.casesTag ρH x tag ∧
      altsPred tag (fun b => HWp Δ rt c.retTy JH ρH QH XH b σ) alts
        (dfltPred (fun b => HWp Δ rt c.retTy JH ρH QH XH b σ) alts) := by
    dsimp only [HWp] at hwp
    obtain ⟨tag, htag, hcAlts⟩ := hwp
    refine ⟨tag, htag, altsPred_mono (fun hd => (hwpDfltAlts_iff_dfltPred alts).mp hd) alts ?_⟩
    exact (hwpCtorAlts_iff_altsPred alts).mp hcAlts
  exact lowerCases_sound_core (lowerCodeWithExts exts env c)
    (fun b => HWp Δ rt c.retTy JH ρH QH XH b σ)
    (lowerAltsWithExts_eq_map exts env c alts)
    (fun p hp => (inFirstOrderExts_of_mem_alts hAlts p hp).1)
    (fun p hp => lowerCodeWithExts_mono_of_fo hfrag henv p.2 c
      (inFirstOrderExts_of_mem_alts hAlts p hp).2)
    hrun hsim.idsOk hsim.varRel hm hwp'
    (fun p hp nr nr' ek ρ' J' hnr hagr hJ hek hwpP =>
      hBr p hp nr nr' ek ρ' J' hnr hagr hJ hek (hsim.transfer hnr hagr hJ) hwpP)

end LeanQbe.T.LeanLCNF.Sem
