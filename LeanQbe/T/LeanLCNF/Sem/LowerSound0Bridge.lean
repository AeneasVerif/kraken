module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound0

/-!
# Compositional Declaration Bridge & `lowerModule` Structure (`LowerSound0Bridge`)

Companion to `LowerSound0.lean` keeping both files cleanly `< 1,200` LOC:
1. **Fragment & `lowerModule` Structural Lemmas**:
   `isPrimName_of_isPhase1Prim`, `nodup_of_symsNodup`, `inFirstOrderFragment_no_closures`,
   `firstOrderLEnv`, `firstOrderLEnv_ok`, `lowerModule_firstOrder_decls`, `mapM_ok_mem`,
   `mapM_ok_mem_inv`.
2. **Compositional Bridge (`LExprSem.TFlatFn.wp_of_lExpr` ↔ `Sem.H.liftDeclSpec`/`liftSpec`)**:
   `finishFn_wp_of_lExpr`, `loadAt_wp`, `loadExtras_wp`, `lowerDecl_sig`, `HCodeSim`,
   `lowerDecl_of_body_sim` (acyclic & general recursive decls), `lowerDecl_loop_of_body_sim`
   (self-tail loop lfp induction), and their `liftSpec` specializations for `params.length ≤ 5`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.BigNum Runtime.Proofs.Lib
open LeanQbe.T.Frontend.C0
open Std.ExtHashMap

/-! ## 1. Fragment & `lowerModule` Structural Lemmas -/

private theorem dite_opt_some' {α : Type} {c : Prop} [Decidable c]
    {t : c → Option α} {e : ¬c → Option α} {v : α} {P : Prop}
    (ht : ∀ hc : c, t hc = some v → P) (he : ∀ hnc : ¬c, e hnc = some v → P)
    (h : dite c t e = some v) : P := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private theorem uintWidth_cases' {s : String} {w : Nat} (hw : uintWidth? s = some w) :
    s = "UInt8" ∨ s = "UInt16" ∨ s = "UInt32" ∨ s = "UInt64" ∨ s = "USize" := by
  unfold uintWidth? uintWidth?.match_1 at hw
  exact dite_opt_some' (fun h _ => Or.inl h) (fun _ h1 =>
    dite_opt_some' (fun h _ => Or.inr (Or.inl h)) (fun _ h2 =>
      dite_opt_some' (fun h _ => Or.inr (Or.inr (Or.inl h))) (fun _ h3 =>
        dite_opt_some' (fun h _ => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun _ h4 =>
          dite_opt_some' (fun h _ => Or.inr (Or.inr (Or.inr (Or.inr h))))
            (fun _ h5 => by cases h5) h4) h3) h2) h1) hw

public theorem isPrimName_of_isPhase1Prim {name : String} {arity : Nat} {retTy : LcTy}
    (h : isPhase1Prim name arity retTy = true) : isPrimName name = true := by
  unfold isPhase1Prim isPhase1Prim.match_3 isPhase1StringPrim._sparseCasesOn_1
    isPhase1StringPrim._sparseCasesOn_2 at h
  unfold isPrimName
  generalize splitDot name = parts at h ⊢
  rcases parts with _ | ⟨p0, rest⟩
  · cases h
  · dsimp only at h
    by_cases h1 : p0 = "Nat"; · subst h1; rcases rest with _ | ⟨_, _ | _⟩ <;> first | rfl | cases h
    rw [dite_eq_right h1] at h
    by_cases h2 : p0 = "Array"
    · subst h2; rcases rest with _ | ⟨_, _ | _⟩ <;> first | rfl | cases h
    rw [dite_eq_right h2] at h
    by_cases h3 : p0 = "String"; · subst h3; rfl
    rw [dite_eq_right h3] at h
    by_cases h4 : p0 = "ByteArray"
    · subst h4; rcases rest with _ | ⟨_, _ | _⟩ <;> first | rfl | cases h
    rw [dite_eq_right h4] at h
    by_cases h5 : p0 = "Char"; · subst h5; rcases rest with _ | ⟨_, _ | _⟩ <;> first | rfl | cases h
    rw [dite_eq_right h5] at h
    by_cases h6 : p0 = "Int"; · subst h6; rcases rest with _ | ⟨_, _ | _⟩ <;> first | rfl | cases h
    rw [dite_eq_right h6] at h
    by_cases h7 : p0 = "Int64"
    · subst h7; rcases rest with _ | ⟨_, _ | _⟩ <;> first | rfl | cases h
    rw [dite_eq_right h7] at h
    by_cases h8 : p0 = "System"
    · subst h8; rw [dite_eq_left rfl] at h
      have hwu : uintWidth? "System" = none := rfl
      rcases rest with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> try dsimp only at h
      · cases h
      · by_cases hp1 : p1 = "Platform" <;> first
          | (subst hp1; rw [dite_eq_left rfl, hwu] at h; cases h)
          | (rw [dite_eq_right hp1, hwu] at h; cases h)
      · by_cases hp1 : p1 = "Platform"
        · subst hp1; rw [dite_eq_left rfl] at h; try dsimp only at h
          by_cases hp2 : p2 = "getNumBits"
          · subst hp2; rfl
          · rw [dite_eq_right hp2] at h; cases h
        · rw [dite_eq_right hp1] at h; cases h
      · by_cases hp1 : p1 = "Platform"
        · subst hp1; rw [dite_eq_left rfl] at h; try dsimp only at h
          by_cases hp2 : p2 = "getNumBits" <;> first
            | (subst hp2; rw [dite_eq_left rfl] at h; try dsimp only at h; cases h)
            | (rw [dite_eq_right hp2] at h; cases h)
        · rw [dite_eq_right hp1] at h; cases h
    rw [dite_eq_right h8] at h
    by_cases h9 : p0 = "getObjTagNat"
    · subst h9; rw [dite_eq_left rfl] at h
      have hwu : uintWidth? "getObjTagNat" = none := rfl
      rcases rest with _ | ⟨p1, _ | _⟩ <;> try dsimp only at h
      · rfl
      · rw [hwu] at h; cases h
      · cases h
    rw [dite_eq_right h9] at h
    by_cases h10 : p0 = "outOfBounds"
    · subst h10; rw [dite_eq_left rfl] at h
      have hwu : uintWidth? "outOfBounds" = none := rfl
      rcases rest with _ | ⟨p1, _ | _⟩ <;> try dsimp only at h
      · cases h
      · by_cases hp1 : p1 = "_redArg" <;> first
          | (subst hp1; rfl) | (rw [dite_eq_right hp1, hwu] at h; cases h)
      · by_cases hp1 : p1 = "_redArg" <;> first
          | (subst hp1; rw [dite_eq_left rfl] at h; try dsimp only at h; cases h)
          | (rw [dite_eq_right hp1] at h; cases h)
    rw [dite_eq_right h10] at h
    rcases rest with _ | ⟨p1, _ | _⟩ <;> try dsimp only at h
    · cases h
    · cases hu : uintWidth? p0 with
      | none => rw [hu] at h; cases h
      | some w => rcases uintWidth_cases' hu with rfl | rfl | rfl | rfl | rfl <;> rfl
    · cases h

public theorem nodup_of_symsNodup : ∀ {xs : List String}, symsNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    dsimp only [symsNodup] at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := by
      intro hmem
      have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
      rw [hc] at h
      cases h.1
    exact List.nodup_cons.mpr ⟨hnot, nodup_of_symsNodup h.2⟩

private theorem lookup_foldl_cons_of_nodup :
    ∀ (decls : List LcDecl) (acc : List (String × LcDecl)),
      (decls.map (·.name)).Nodup →
      (∀ d ∈ decls, ∀ p ∈ acc, d.name ≠ p.1) →
      (∀ f d, acc.lookup f = some d ↔ (f, d) ∈ acc) →
      ∀ f d, (decls.foldl (fun s x => (x.name, x) :: s) acc).lookup f = some d ↔
        (d ∈ decls ∧ d.name = f) ∨ (f, d) ∈ acc
  | [], acc, _, _, hacc, f, d => by
    dsimp only [List.foldl_nil]; rw [hacc]
    exact ⟨Or.inr, fun | Or.inl h => by cases h.1 | Or.inr h => h⟩
  | x :: xs, acc, hnd, hdisj, hacc, f, d => by
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxsnd⟩
    have hdisj' : ∀ d' ∈ xs, ∀ p ∈ (x.name, x) :: acc, d'.name ≠ p.1 := fun d' hd' p hp =>
      (List.mem_cons.mp hp).elim
        (fun heq h => hxnot (List.mem_map.mpr ⟨d', hd', by cases heq; exact h⟩))
        (hdisj d' (List.mem_cons_of_mem _ hd') p)
    have hacc' : ∀ g d',
        ((x.name, x) :: acc).lookup g = some d' ↔ (g, d') ∈ (x.name, x) :: acc := by
      intro g d'; dsimp only [List.lookup]
      cases hg : (g == x.name) with
      | true =>
        have heq : g = x.name := eq_of_beq hg
        subst heq
        simp only [Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
        exact ⟨Or.inl ∘ Eq.symm, fun
          | Or.inl h => h.symm
          | Or.inr hm => absurd rfl (hdisj x (List.mem_cons_self ..) (x.name, d') hm)⟩
      | false =>
        have hne : g ≠ x.name := fun he => by subst he; rw [beq_self_eq_true] at hg; cases hg
        simp only [hacc g d', List.mem_cons, Prod.mk.injEq, hne, false_and, false_or]
    simp only [List.foldl_cons,
      lookup_foldl_cons_of_nodup xs ((x.name, x) :: acc) hxsnd hdisj' hacc' f d,
      List.mem_cons, Prod.mk.injEq]
    exact ⟨fun
      | Or.inl ⟨hm, rfl⟩ => Or.inl ⟨Or.inr hm, rfl⟩
      | Or.inr (Or.inl ⟨rfl, rfl⟩) => Or.inl ⟨Or.inl rfl, rfl⟩
      | Or.inr (Or.inr hm) => Or.inr hm, fun
      | Or.inl ⟨Or.inl rfl, rfl⟩ => Or.inr (Or.inl ⟨rfl, rfl⟩)
      | Or.inl ⟨Or.inr hm, rfl⟩ => Or.inl ⟨hm, rfl⟩
      | Or.inr hm => Or.inr (Or.inr hm)⟩

private theorem lookup_foldl_nil {decls : List LcDecl}
    (hnd : (decls.map (·.name)).Nodup) (f : String) (d : LcDecl) :
    (decls.foldl (fun s x => (x.name, x) :: s) []).lookup f = some d ↔
      d ∈ decls ∧ d.name = f :=
  (lookup_foldl_cons_of_nodup decls [] hnd (fun _ _ _ hp => by cases hp)
    (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) f d).trans
    ⟨(fun | Or.inl h => h | Or.inr h => by cases h), Or.inl⟩

/-- Canonical `LEnv` built by `lowerModule` for a Phase-1 first-order module (empty closure,
global, string-literal, and big-nat tables). -/
@[expose] public def firstOrderLEnv (m : LcModule) : LEnv :=
  { decls := m.decls.foldl (fun s d => (d.name, d) :: s) []
    funIds := []
    globals := []
    strLits := []
    bigNatLits := [] }

public theorem firstOrderLEnv_ok {m : LcModule} (hfrag : m.inFirstOrderFragment = true) :
    LEnvOk m (firstOrderLEnv m) := by
  simp only [LcModule.inFirstOrderFragment, Bool.and_eq_true] at hfrag
  have hnd := nodup_of_symsNodup hfrag.1.1
  intro f d
  exact lookup_foldl_nil hnd f d

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem except_mapM_cons_eq_ok {α β ε : Type} {f : α → Except ε β}
    {x : α} {xs : List α} {ys : List β} (h : (x :: xs).mapM f = .ok ys) :
    ∃ y ys', f x = .ok y ∧ xs.mapM f = .ok ys' ∧ ys = y :: ys' := by
  rw [List.mapM_cons] at h
  obtain ⟨y, hy, h⟩ := except_bind_eq_ok h
  obtain ⟨ys', hys, h⟩ := except_bind_eq_ok h
  cases h; exact ⟨y, ys', hy, hys, rfl⟩

public theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => by cases hx
  | _ :: xs, _, h, z, hz => by
    obtain ⟨y, ys', hy, hys, rfl⟩ := except_mapM_cons_eq_ok h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · obtain ⟨y', hy', hfy'⟩ := mapM_ok_mem hys z hz'
      exact ⟨y', List.mem_cons_of_mem _ hy', hfy'⟩

public theorem mapM_ok_mem_inv {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], _, h, _, hy => by
    rw [List.mapM_nil] at h; cases h; cases hy
  | x :: xs, _, h, y, hy => by
    obtain ⟨y0, ys', hy0, hys, rfl⟩ := except_mapM_cons_eq_ok h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, List.mem_cons_self .., hy0⟩
    · obtain ⟨x', hx', hfx'⟩ := mapM_ok_mem_inv hys y hy'
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

/-! ## 2. Compositional Bridge: `finishFn`, `loadExtras`, `withParams`, & `lowerDecl` -/

/-- Direct bridge from `finishFn` + `LExpr.wp` to `Func.wp` of `TFlatFn.toFn.body`, via
`LExprSem.TFlatFn.wp_of_lExpr`. -/
public theorem finishFn_wp_of_lExpr {nm : Sym} {ps : List Frontend.C0.LVar} {ret : Ty}
    {body : LExpr} {fn : Frontend.C0.TFlatFn} (hfin : finishFn nm ps ret body = .ok fn) :
    fn.name = nm ∧
    ∃ (ha : fn.toFn.as = ps.map (·.ty)) (hr : fn.toFn.rs = [ret]),
      ∀ (Γ : Env) (xs : Tup Val fn.toFn.as) (m : Mem 64) (Q : Post fn.toFn.rs) (X : XPost),
        LExpr.wp Γ (hr ▸ Q) X body
          (Frontend.C0.VEnv.empty.bind ps (ps.map (·.ty)) (ha ▸ xs)) JEnv.empty m →
        Func.wp Γ fn.toFn.body xs m Q X := by
  unfold finishFn at hfin
  cases htf : lExprToTFlat (({} : LFlatCtx).pushVars ps) [ret] body with
  | error e => rw [htf] at hfin; cases hfin
  | ok tf =>
    rw [htf] at hfin
    dsimp only [Bind.bind, Except.bind] at hfin
    by_cases hwf : tf.wfCheck (pushTypes (ps.map (·.ty)) []) [] = true
    · rw [ite_eq_left hwf] at hfin
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfin
      subst hfin
      exact ⟨rfl, rfl, rfl,
        fun Γ xs m Q X hwp => Frontend.C0.TFlatFn.wp_of_lExpr htf Γ xs m Q X hwp⟩
    · rw [ite_eq_right hwf] at hfin; cases hfin

private theorem lm_bind_run {α β : Type} (x : LM α) (f : α → LM β) (n : Nat) :
    (x >>= f).run n =
      match x.run n with
      | Except.ok (a, n') => (f a).run n'
      | Except.error e => Except.error e := by
  simp only [Bind.bind, StateT.bind, StateT.run, Except.bind]
  cases x n <;> rfl

private theorem lm_pure_run {α : Type} (a : α) (n : Nat) :
    (pure a : LM α).run n = Except.ok (a, n) := rfl

/-- `loadAt` WP helper when the loaded value is known at `base + off`. -/
public theorem loadAt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {t : Ty} {x : LArg} {off : Nat} {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {m : Mem 64} {base : BitVec 64} {val : Val t}
    (hrun : (loadAt t x off k).run n = .ok (e, n'))
    (hx : LArg.eval ρ i64 x = some base)
    (hload : loadVal m t (base + BitVec.ofNat 64 off) = some val)
    (hk : ∀ (lv : Frontend.C0.LVar) (ek : LExpr) (ρ' : Frontend.C0.VEnv),
      n ≤ lv.id → lv.ty = t →
      (k (vArg lv)).run (lv.id + 1) = .ok (ek, n') →
      LArg.eval ρ' t (vArg lv) = some val →
      (∀ a u, argIdsBelow a n → LArg.eval ρ' u a = LArg.eval ρ u a) →
      LExpr.wp Γ Q X ek ρ' J m) :
    LExpr.wp Γ Q X e ρ J m := by
  unfold loadAt addrOf at hrun
  by_cases hoff : (off == 0) = true
  · have hoff0 : off = 0 := beq_iff_eq.mp hoff
    subst hoff0
    simp only [beq_self_eq_true, ↓reduceIte, lm_bind_run, freshVar_run] at hrun
    cases hkr : (k (vArg { id := n, name := "", ty := t })).run (n + 1) with
    | error _ => rw [hkr] at hrun; cases hrun
    | ok p =>
      rcases p with ⟨ek, nk⟩
      rw [hkr] at hrun
      simp only [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      have hload0 : loadVal m t base = some val := by
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hload
      refine ⟨rfl, base, hx, val, hload0, ?_⟩
      exact hk { id := n, name := "", ty := t } ek (ρ.set n t val)
        (Nat.le_refl _) rfl hkr
        (LArg.eval_vArg_set_self ρ { id := n, name := "", ty := t } val)
        (fun a u ha => LArg.eval_set_of_ltBound ha (Nat.le_refl _))
  · simp only [hoff, Bool.false_eq_true, ↓reduceIte, add64, op1, lm_bind_run, freshVar_run] at hrun
    cases hkr : (k (vArg { id := n + 1, name := "", ty := t })).run (n + 2) with
    | error _ => rw [hkr] at hrun; cases hrun
    | ok p =>
      rcases p with ⟨ek, nk⟩
      rw [hkr] at hrun
      simp only [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      dsimp only [LExpr.wp, evalArgs, imm64, imm]
      rw [hx, LArg.eval_imm_self]
      refine ⟨rfl, (base, BitVec.ofNat 64 off, ()), rfl, ?_⟩
      dsimp only [OpCode.wp, Frontend.C0.VEnv.bind]
      refine ⟨rfl, base + BitVec.ofNat 64 off,
        LArg.eval_vArg_set_self ρ { id := n, name := "", ty := i64 } _, val, hload, ?_⟩
      exact hk { id := n + 1, name := "", ty := t } ek
        ((ρ.set n i64 (base + BitVec.ofNat 64 off)).set (n + 1) t val)
        (Nat.le_succ n) rfl hkr
        (LArg.eval_vArg_set_self _ { id := n + 1, name := "", ty := t } val)
        (fun a u ha => by
          rw [LArg.eval_set_of_ltBound ha (Nat.le_succ n),
            LArg.eval_set_of_ltBound ha (Nat.le_refl n)])

private theorem loadVal_extraArgs_bits {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop}
    {m : Mem 64} {i w : Nat}
    (hi : i < σ.st.extraArgs.length) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hm : (σ.mem rt ⋆ R) m) :
    loadVal m (.bits w) (rt + BitVec.ofNat 64 (rtExtraOff + 8 * i)) =
      some ((σ.st.extraArgs[i]'hi).setWidth w) := by
  have hm' : (array64 rt σ.st.extraArgs ⋆
      ((array64 (rt + BitVec.ofNat 64 rtGlobalsOff) σ.st.globals ⋆
        array64 (rt + 33024#64) σ.st.freeList ⋆
        LcnfC0Rt.At rt σ.st.hdr ⋆
        array64 σ.st.hdr.s_work σ.st.workBuf ⋆
        smallPoolsAt σ.st.freeList σ.st.smallPools rtNumClasses ⋆
        largeFreeList σ.st.hdr.s_large_free σ.st.largeNodes ⋆
        region σ.st.hdr.s_cur σ.st.rem) ⋆
       cell64 (rt + 33672#64) σ.scr ⋆
       cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
       array64 σ.scr σ.scrLimbs ⋆
       lcnfHeap σ.objs ⋆ R)) m := by
    unfold HState.mem bigNumRtInv rtC0Inv at hm
    exact sep_cast hm (by ac_rfl)
  rw [array64_focus rt σ.st.extraArgs hi, sep_assoc] at hm'
  simpa [rtExtraOff] using loadVal_bits_of_cell64 hw hm'

private theorem lcTy_width_cases (t : LcTy) :
    t.width = 8 ∨ t.width = 16 ∨ t.width = 32 ∨ t.width = 64 := by
  cases t <;> decide

/-- `loadExtras` WP bridge: reloading spilled parameters `i..` from `rt->extra_args` succeeds
under `(σ.mem rt ⋆ R) m` and yields fresh `LArg`s matching `spilledWords (extraArgs.drop i) ts`.
-/
public theorem loadExtras_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt : BitVec 64} {rtArg : LArg} {σ : HState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (σ.mem rt ⋆ R) m) :
    ∀ (i : Nat) (lctys : List LcTy) (k : List LArg → LM LExpr) (n n' : Nat)
      (e : LExpr) (ρ : Frontend.C0.VEnv) (J : JEnv),
      (loadExtras rtArg i (lctys.map LcTy.toTTy) k).run n = .ok (e, n') →
      argIdsBelow rtArg n →
      LArg.eval ρ i64 rtArg = some rt →
      i + lctys.length ≤ σ.st.extraArgs.length →
      (∀ (extras : List LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nk : Nat),
        n ≤ nk →
        (k extras).run nk = .ok (ek, n') →
        extras.length = lctys.length →
        (∀ a ∈ extras, argIdsBelow a nk) →
        (∀ a u, argIdsBelow a n → LArg.eval ρ' u a = LArg.eval ρ u a) →
        (∃ (xs : Tup Val (lctys.map LcTy.toTTy)),
          evalArgs ρ' (lctys.map LcTy.toTTy) extras = some xs ∧
          wordsOfTup xs = spilledWords (σ.st.extraArgs.drop i) (lctys.map LcTy.toTTy)) →
        LExpr.wp Γ Q X ek ρ' J m) →
      LExpr.wp Γ Q X e ρ J m
  | i, [], k, n, n', e, ρ, J, hrun, _, _, _, hk =>
    hk [] e ρ n (Nat.le_refl _) hrun rfl (fun _ h => by cases h) (fun _ _ _ => rfl)
      ⟨(), rfl, by unfold wordsOfTup spilledWords; dsimp only [List.map_nil]; rfl⟩
  | i, t :: ts, k, n, n', e, ρ, J, hrun, hrtLt, hrtEv, hlen, hk => by
    have hi : i < σ.st.extraArgs.length := by simp only [List.length_cons] at hlen; omega
    have hiSlot : i < rtExtraSlots := by rw [σ.st.extraLen] at hi; exact hi
    have hload := loadVal_extraArgs_bits (w := t.width) hi (lcTy_width_cases t) hm
    rw [← extraSlotOff_of_lt hiSlot] at hload
    refine loadAt_wp hrun hrtEv hload ?_
    intro lv ek1 ρ1 hlvGe hlvTy hrun1 hlvEv hpres1
    have hrtLt1 : argIdsBelow rtArg (lv.id + 1) := argIdsBelow_mono (by omega) hrtLt
    have hrtEv1 : LArg.eval ρ1 i64 rtArg = some rt := by rw [hpres1 rtArg i64 hrtLt]; exact hrtEv
    have hlen1 : (i + 1) + ts.length ≤ σ.st.extraArgs.length := by
      simp only [List.length_cons] at hlen; omega
    refine loadExtras_wp hm (i + 1) ts (fun vs => k (vArg lv :: vs)) (lv.id + 1) n' ek1 ρ1 J
      hrun1 hrtLt1 hrtEv1 hlen1 ?_
    intro extras ek ρ2 nk hnk hrun2 hexLen hexLt hpres2 ⟨xs, hxsEv, hxsWords⟩
    refine hk (vArg lv :: extras) ek ρ2 nk (by omega) hrun2
      (by simp only [List.length_cons, hexLen]) ?_ ?_ ?_
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact argIdsBelow_mono hnk (argIdsBelow_vArg (Nat.lt_succ_self lv.id))
      · exact hexLt a ha'
    · intro a u ha
      rw [hpres2 a u (argIdsBelow_mono (by omega) ha), hpres1 a u ha]
    · have hdrop : σ.st.extraArgs.drop i = (σ.st.extraArgs[i]'hi) :: σ.st.extraArgs.drop (i + 1) :=
        List.drop_eq_getElem_cons hi
      have hlvEv2 : LArg.eval ρ2 t.toTTy (vArg lv) =
          some ((σ.st.extraArgs[i]'hi).setWidth t.width) := by
        rw [hpres2 (vArg lv) t.toTTy (argIdsBelow_vArg (Nat.lt_succ_self lv.id))]
        exact hlvEv
      refine ⟨((σ.st.extraArgs[i]'hi).setWidth t.width, xs), ?_, ?_⟩
      · show evalArgs ρ2 (t.toTTy :: ts.map LcTy.toTTy) (vArg lv :: extras) = _
        unfold evalArgs
        rw [hlvEv2, hxsEv]
      · rw [hdrop]
        change ⟨t.toTTy, (σ.st.extraArgs[i]'hi).setWidth t.width⟩ :: wordsOfTup xs =
          ⟨.bits t.width, (σ.st.extraArgs[i]'hi).setWidth t.width⟩ ::
            spilledWords (σ.st.extraArgs.drop (i + 1)) (ts.map LcTy.toTTy)
        rw [hxsWords]; rfl

private theorem withParams_run (tys : List Ty) (k : LArg → List LArg → LM LExpr)
    {ps : List Frontend.C0.LVar} {body : LExpr} {nEnd : Nat}
    (h : (withParams tys k).run 1 = .ok ((ps, body), nEnd)) :
    let rtV : Frontend.C0.LVar := { id := 1, name := "", ty := i64 }
    let regVs : List Frontend.C0.LVar := mkFreshVars (tys.take regArgs) 2
    ps = rtV :: regVs ∧
    (loadExtras (vArg rtV) 0 (tys.drop regArgs)
      (fun extras => k (vArg rtV) (regVs.map vArg ++ extras))).run
        (2 + (tys.take regArgs).length) = .ok (body, nEnd) := by
  unfold withParams at h
  simp only [lm_bind_run, freshVar_run, mapM_freshVar_run] at h
  dsimp only
  cases hle : (loadExtras (vArg { id := 1, name := "", ty := i64 }) 0 (tys.drop regArgs)
      (fun extras => k (vArg { id := 1, name := "", ty := i64 })
        ((mkFreshVars (tys.take regArgs) 2).map vArg ++ extras))).run
          (2 + (tys.take regArgs).length) with
  | error e =>
    have h1 : 1 + 1 = 2 := rfl
    rw [h1] at h
    rw [hle] at h
    cases h
  | ok p2 =>
    rcases p2 with ⟨b2, n2⟩
    have h1 : 1 + 1 = 2 := rfl
    rw [h1] at h
    rw [hle] at h
    simp only [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩

private theorem paramsMatch_of_wordsOfTup :
    ∀ {ps : List LcParam} (xs : Tup Val (ps.map (·.ty.toTTy))),
      paramsMatch ps (wordsOfTup xs)
  | [], () => trivial
  | _ :: _, (_, xs) => ⟨rfl, paramsMatch_of_wordsOfTup xs⟩

private theorem evalArgs_append {ρ : Frontend.C0.VEnv} :
    ∀ {ts₁ ts₂ : List Ty} {as₁ as₂ : List LArg}
      {xs₁ : Tup Val ts₁} {xs₂ : Tup Val ts₂},
      evalArgs ρ ts₁ as₁ = some xs₁ → evalArgs ρ ts₂ as₂ = some xs₂ →
      ∃ xs : Tup Val (ts₁ ++ ts₂),
        evalArgs ρ (ts₁ ++ ts₂) (as₁ ++ as₂) = some xs ∧
        wordsOfTup xs = wordsOfTup xs₁ ++ wordsOfTup xs₂
  | [], _, [], _, (), xs₂, _, h2 => ⟨xs₂, h2, rfl⟩
  | [], _, _ :: _, _, _, _, h1, _ => by cases h1
  | _ :: _, _, [], _, _, _, h1, _ => by cases h1
  | t :: ts₁, ts₂, a :: as₁, as₂, (x, xs₁), xs₂, h1, h2 => by
    dsimp only [evalArgs] at h1
    cases ha : LArg.eval ρ t a with
    | none => rw [ha] at h1; cases h1
    | some v =>
      cases has : evalArgs ρ ts₁ as₁ with
      | none => rw [ha, has] at h1; cases h1
      | some vs =>
        rw [ha, has] at h1; cases h1
        obtain ⟨xs, hev, hws⟩ := evalArgs_append has h2
        refine ⟨(x, xs), ?_, ?_⟩
        · dsimp only [List.cons_append, evalArgs]
          rw [ha, hev]
        · dsimp only [List.cons_append, wordsOfTup]
          rw [hws]

private theorem evalArgs_cons_eq_some {ρ : Frontend.C0.VEnv} {t : Ty} {ts : List Ty}
    {a : LArg} {as : List LArg} {x : Val t} {xs : Tup Val ts}
    (h : evalArgs ρ (t :: ts) (a :: as) = some (x, xs)) :
    LArg.eval ρ t a = some x ∧ evalArgs ρ ts as = some xs := by
  unfold evalArgs at h
  cases ha : LArg.eval ρ t a with
  | none => rw [ha] at h; cases h
  | some v =>
    cases has : evalArgs ρ ts as with
    | none => rw [ha, has] at h; cases h
    | some vs => rw [ha, has] at h; cases h; exact ⟨rfl, rfl⟩

private theorem varRel_bindAll_of_evalArgs :
    ∀ {ps : List LcParam} {as : List LArg} {xs : Tup Val (ps.map (·.ty.toTTy))}
      {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv},
      VarRel c ρH ρL → evalArgs ρL (ps.map (·.ty.toTTy)) as = some xs →
      VarRel (c.bindAll ps as) (ρH.bindAll ps (wordsOfTup xs)) ρL
  | [], [], (), _, _, _, hvr, _ => hvr
  | [], _ :: _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | p :: ps, a :: as, (x, xs), c, ρH, ρL, hvr, h => by
    obtain ⟨ha, has⟩ := evalArgs_cons_eq_some (t := p.ty.toTTy) (ts := ps.map (·.ty.toTTy)) h
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons, HValEnv.bindAll, wordsOfTup]
    exact varRel_bindAll_of_evalArgs
      (hvr.bind_lcVar (x := p.id) (a := a) (ty := p.ty) (w := ⟨p.ty.toTTy, x⟩) rfl ha) has

private theorem evalArgs_cast {ρ : Frontend.C0.VEnv} {ts₁ ts₂ : List Ty} (h : ts₁ = ts₂)
    {as : List LArg} {xs : Tup Val ts₁} (he : evalArgs ρ ts₁ as = some xs) :
    evalArgs ρ ts₂ as = some (h ▸ xs) := by
  cases h; exact he

private theorem wordsOfTup_cast {ts₁ ts₂ : List Ty} (h : ts₁ = ts₂) (xs : Tup Val ts₁) :
    wordsOfTup (h ▸ xs) = wordsOfTup xs := by
  cases h; rfl

private theorem bind_cons_cast (ρ : Frontend.C0.VEnv) (v : Frontend.C0.LVar)
    (vs : List Frontend.C0.LVar) {t : Ty} {ts : List Ty} (ht : v.ty = t)
    (hts : vs.map (·.ty) = ts) (x : Val t) (xs : Tup Val ts)
    (h : (v :: vs).map (·.ty) = t :: ts) :
    ρ.bind (v :: vs) ((v :: vs).map (·.ty)) (h.symm ▸ ((x, xs) : Tup Val (t :: ts))) =
      (ρ.set v.id t x).bind vs ts xs := by
  cases ht; cases hts; rfl

private theorem jenv_bind_single_cast (lbl : Nat) {ts₁ ts₂ : List Ty} (h : ts₁ = ts₂)
    (k : Cont ts₁) :
    JEnv.empty.bind [lbl] [ts₁] (k, ()) = JEnv.empty.set lbl ts₂ (h ▸ k) := by
  cases h; rfl

private theorem cont_cast_apply {ts₁ ts₂ : List Ty} (h : ts₁ = ts₂) (k : Cont ts₁)
    (xs : Tup Val ts₂) (m : Mem 64) : (h ▸ k) xs m ↔ k (h.symm ▸ xs) m := by
  cases h; exact Iff.rfl

private theorem venv_bind_cast (ρ : Frontend.C0.VEnv) (vs : List Frontend.C0.LVar)
    {ts₁ ts₂ : List Ty} (h : ts₁ = ts₂) (xs : Tup Val ts₂) :
    ρ.bind vs ts₁ (h.symm ▸ xs) = ρ.bind vs ts₂ xs := by cases h; rfl

private theorem jenv_get_cast (J : JEnv) (lid : Nat) {ts₁ ts₂ : List Ty}
    (h : ts₁ = ts₂) (k : Cont ts₂) : (J.set lid ts₂ k).get lid ts₁ = some (h.symm ▸ k) := by
  cases h; exact JEnv.get_set_self J lid ts₁ k

private theorem bindAll_meta (c : LCtx) (ps : List LcParam) (as : List LArg) :
    (c.bindAll ps as).fn = c.fn ∧
    (c.bindAll ps as).rt = c.rt ∧
    (c.bindAll ps as).retTy = c.retTy ∧
    (c.bindAll ps as).params = c.params ∧
    (c.bindAll ps as).jps = c.jps ∧
    (c.bindAll ps as).loop? = c.loop? := by
  induction ps generalizing c as with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    cases as with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons a as => exact ih (c.bind p.id a p.ty) as

private theorem lexpr_wp_cast_rs {Γ : Env} {rs₁ rs₂ : List Ty} (h : rs₁ = rs₂)
    {Q : Post rs₂} {X : XPost} {e : LExpr} {ρ : Frontend.C0.VEnv} {J : JEnv} {m : Mem 64}
    (hw : LExpr.wp Γ (h.symm ▸ Q) X e ρ J m) : LExpr.wp Γ Q X e ρ J m := by
  cases h; exact hw

private theorem hwp_cast_retTy {Δ : HEnv} {rt : BitVec 64} {t₁ t₂ : LcTy} (h : t₁ = t₂)
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {code : LcCode} {σ : HState}
    (hw : HWp Δ rt t₂ J ρ Q X code σ) : HWp Δ rt t₁ J ρ Q X code σ := by
  cases h; exact hw

/-- Body-level simulation interface discharged once in Stage 2 (`lowerCode_sound`):
for any code `code` in the Phase-1 fragment, `HWp` under `HSimInv` implies `LExpr.wp` under any
`Γ` satisfying `HCallEnvOk m Δ Γ`. -/
@[expose] public def HCodeSim (m : LcModule) (env : LEnv) : Prop :=
  ∀ (Δ : HEnv) (Γ : Env) (rt : BitVec 64) (R : Mem 64 → Prop)
    (c : LCtx) (n n' : Nat) (code : LcCode) (e : LExpr)
    (QH : HPost) (XH : HXPost) (QT : Post [c.retTy.toTTy]) (XT : XPost)
    (JH : HJEnv) (ρH : HValEnv) (ρL : Frontend.C0.VEnv) (JL : JEnv)
    (σ : HState) (mem : Mem 64),
    HCallEnvOk m Δ Γ →
    HEnv.RetTyped m Δ →
    code.inFirstOrder m.decls (c.jps.map fun p => (p.1, p.2.2)) = true →
    (lowerCode env c code).run n = .ok (e, n') →
    HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL →
    (∀ lbl, c.loop? = some lbl →
      ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty)) →
    HInv rt σ →
    (σ.mem rt ⋆ R) mem →
    HWp Δ rt c.retTy JH ρH QH XH code σ →
    LExpr.wp Γ QT XT e ρL JL mem

/-! ## 3. Generalized First-Order `C0Extern` / Big-Nat Once-Cell Bridge (`Exts`) -/

private theorem dedupNat_foldl_mem_self :
    ∀ (xs acc : List Nat) (x : Nat),
      x ∈ acc → x ∈ xs.foldl (fun a y => if a.contains y then a else a ++ [y]) acc
  | [], _, _, hx => hx
  | y :: ys, acc, x, hx => by
    dsimp only [List.foldl_cons]
    refine dedupNat_foldl_mem_self ys _ x ?_
    by_cases h : acc.contains y = true
    · rw [ite_eq_left h]; exact hx
    · rw [ite_eq_right h]; exact List.mem_append.mpr (Or.inl hx)

private theorem dedupNat_foldl_mem :
    ∀ (xs acc : List Nat) (x : Nat),
      x ∈ xs → x ∈ xs.foldl (fun a y => if a.contains y then a else a ++ [y]) acc
  | [], _, _, hx => by cases hx
  | y :: ys, acc, x, hx => by
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine dedupNat_foldl_mem_self ys _ x ?_
      by_cases h : acc.contains x = true
      · rw [ite_eq_left h]; exact List.contains_iff_mem.mp h
      · rw [ite_eq_right h]; exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
    · exact dedupNat_foldl_mem ys _ x hx'

public theorem mem_dedupNat_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    x ∈ dedupNat xs :=
  dedupNat_foldl_mem xs [] x hx

private theorem foldl_flip_cons_eq_reverse_append {α : Type} :
    ∀ (l acc : List α), l.foldl (fun s p => p :: s) acc = l.reverse ++ acc
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact foldl_flip_cons_eq_reverse_append xs (x :: acc)

private theorem list_lookup_isSome_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, (a, b) ∈ l → ∃ b', l.lookup a = some b'
  | [], _, _, h => by cases h
  | (k, v) :: rest, a, b, h => by
    dsimp only [List.lookup]
    by_cases he : a = k
    · subst he; exact ⟨v, by rw [beq_self_eq_true]⟩
    · rw [beq_false_of_ne he]
      rcases List.mem_cons.mp h with hpair | hrest
      · injection hpair with ha; exact absurd ha he
      · exact list_lookup_isSome_of_mem hrest

mutual
private theorem code_refs_no_clo_exts {exts : List C0Extern} {allowBigNat : Bool}
    {decls : List LcDecl} :
    ∀ {jps : List (Nat × List LcTy)} (c : LcCode),
      c.inFirstOrderExts exts allowBigNat decls jps = true →
      c.refs.2.1 = [] ∧ c.refs.2.2 = 0
  | jps, .let_ _ ty v k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; rw [Bool.and_eq_true] at h
    have ih := code_refs_no_clo_exts k h.2
    cases v with
    | ap _ _ | pap _ _ => cases h.1
    | _ => dsimp only [LcCode.refs]; exact ⟨ih.1, ih.2⟩
  | jps, .jp j ps body k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; rw [Bool.and_eq_true] at h
    have ih1 := code_refs_no_clo_exts body h.1
    have ih2 := code_refs_no_clo_exts k h.2
    dsimp only [LcCode.refs]
    exact ⟨by simp only [ih1.1, ih2.1, List.append_nil], by simp only [ih1.2, ih2.2, Nat.max_self]⟩
  | jps, .cases _ alts, h => alts_refs_no_clo_exts alts h
  | _, .jmp _ _, _ | _, .ret _, _ | _, .unreach, _ => ⟨rfl, rfl⟩
  | jps, .inc _ _ _ k, h | jps, .dec _ _ _ k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; exact code_refs_no_clo_exts k h
  | _, .oset _ _ _ _, h | _, .uset _ _ _ _, h | _, .sset _ _ _ _ _ _, h
  | _, .setTag _ _ _, h | _, .del _ _, h => by cases h

private theorem alts_refs_no_clo_exts {exts : List C0Extern} {allowBigNat : Bool}
    {decls : List LcDecl} :
    ∀ {jps : List (Nat × List LcTy)} (alts : List (LcPat × LcCode)),
      LcAlts.inFirstOrderExts exts allowBigNat decls jps alts = true →
      (LcCode.altsRefs alts).2.1 = [] ∧ (LcCode.altsRefs alts).2.2 = 0
  | _, [], _ => ⟨rfl, rfl⟩
  | jps, (_, b) :: rest, h => by
    dsimp only [LcAlts.inFirstOrderExts] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    have ih1 := code_refs_no_clo_exts b h.1.2
    have ih2 := alts_refs_no_clo_exts rest h.2
    dsimp only [LcCode.altsRefs]
    exact ⟨by simp only [ih1.1, ih2.1, List.append_nil], by simp only [ih1.2, ih2.2, Nat.max_self]⟩
end

public theorem inFirstOrderFragmentExts_no_closures {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true) :
    (m.stripExts exts).papTargets = [] ∧ (m.stripExts exts).maxAp = 0 := by
  simp only [LcModule.inFirstOrderFragmentExts, Bool.and_eq_true, List.all_eq_true] at hfrag
  let m' := m.stripExts exts
  have hall : ∀ d ∈ m'.decls, d.body.refs.2.1 = [] ∧ d.body.refs.2.2 = 0 := by
    intro d hd
    have hdi := hfrag.1.2 d hd
    simp only [LcDecl.inFirstOrderExts, Bool.and_eq_true] at hdi
    exact code_refs_no_clo_exts d.body hdi.2
  have hpap : m'.decls.flatMap (fun d => d.body.refs.2.1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s hs
    obtain ⟨d, hd, hmem⟩ := List.mem_flatMap.mp hs
    rw [(hall d hd).1] at hmem
    cases hmem
  have hmax : ∀ (ds : List LcDecl), (∀ d ∈ ds, d.body.refs.2.2 = 0) →
      ds.foldl (fun a d => Nat.max a d.body.refs.2.2) 0 = 0 := by
    intro ds hds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.foldl_cons, hds d (List.mem_cons_self ..), Nat.max_self]
      exact ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
  exact ⟨by dsimp only [LcModule.papTargets, m']; rw [hpap]; rfl,
    hmax m'.decls (fun d hd => (hall d hd).2)⟩

mutual
private theorem code_lits_exts_str_empty {exts : List C0Extern} {allowBigNat : Bool}
    {decls : List LcDecl} :
    ∀ {jps : List (Nat × List LcTy)} (c : LcCode),
      c.inFirstOrderExts exts allowBigNat decls jps = true → c.lits.1 = []
  | jps, .let_ _ ty v k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; rw [Bool.and_eq_true] at h
    have ih := code_lits_exts_str_empty k h.2
    cases v with
    | lit l =>
      cases l with
      | str _ => cases h.1
      | nat n =>
        dsimp only [LcCode.lits]
        by_cases hn : n < 2 ^ 63
        · rw [ite_eq_left hn]; exact ih
        · rw [ite_eq_right hn]; exact ih
      | scalar _ => dsimp only [LcCode.lits]; exact ih
    | _ => dsimp only [LcCode.lits]; exact ih
  | jps, .jp _ _ body k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; rw [Bool.and_eq_true] at h; dsimp only [LcCode.lits]
    rw [code_lits_exts_str_empty body h.1, code_lits_exts_str_empty k h.2]; rfl
  | jps, .cases _ alts, h => alts_lits_exts_str_empty alts h
  | _, .jmp _ _, _ | _, .ret _, _ | _, .unreach, _ => rfl
  | jps, .inc _ _ _ k, h | jps, .dec _ _ _ k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; exact code_lits_exts_str_empty k h
  | _, .oset _ _ _ _, h | _, .uset _ _ _ _, h | _, .sset _ _ _ _ _ _, h
  | _, .setTag _ _ _, h | _, .del _ _, h => by cases h

private theorem alts_lits_exts_str_empty {exts : List C0Extern} {allowBigNat : Bool}
    {decls : List LcDecl} :
    ∀ {jps : List (Nat × List LcTy)} (alts : List (LcPat × LcCode)),
      LcAlts.inFirstOrderExts exts allowBigNat decls jps alts = true →
      (LcCode.altsLits alts).1 = []
  | _, [], _ => rfl
  | jps, (_, b) :: rest, h => by
    dsimp only [LcAlts.inFirstOrderExts] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [LcCode.altsLits]
    rw [code_lits_exts_str_empty b h.1.2, alts_lits_exts_str_empty rest h.2]; rfl
end

mutual
public theorem code_lits_exts_false_nat_empty {exts : List C0Extern} {decls : List LcDecl} :
    ∀ {jps : List (Nat × List LcTy)} (c : LcCode),
      c.inFirstOrderExts exts false decls jps = true → c.lits.2 = []
  | jps, .let_ _ ty v k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; rw [Bool.and_eq_true] at h
    have ih := code_lits_exts_false_nat_empty k h.2
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        dsimp only [LcVal.inFirstOrderExts] at h
        rw [Bool.and_eq_true, Bool.false_and, Bool.or_false, decide_eq_true_eq] at h
        dsimp only [LcCode.lits]; rw [ite_eq_left h.1.1]; exact ih
      | scalar _ => dsimp only [LcCode.lits]; exact ih
      | str _ => cases h.1
    | _ => dsimp only [LcCode.lits]; exact ih
  | jps, .jp _ _ body k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; rw [Bool.and_eq_true] at h; dsimp only [LcCode.lits]
    rw [code_lits_exts_false_nat_empty body h.1, code_lits_exts_false_nat_empty k h.2]; rfl
  | jps, .cases _ alts, h => alts_lits_exts_false_nat_empty alts h
  | _, .jmp _ _, _ | _, .ret _, _ | _, .unreach, _ => rfl
  | jps, .inc _ _ _ k, h | jps, .dec _ _ _ k, h => by
    dsimp only [LcCode.inFirstOrderExts] at h; exact code_lits_exts_false_nat_empty k h
  | _, .oset _ _ _ _, h | _, .uset _ _ _ _, h | _, .sset _ _ _ _ _ _, h
  | _, .setTag _ _ _, h | _, .del _ _, h => by cases h

private theorem alts_lits_exts_false_nat_empty {exts : List C0Extern} {decls : List LcDecl} :
    ∀ {jps : List (Nat × List LcTy)} (alts : List (LcPat × LcCode)),
      LcAlts.inFirstOrderExts exts false decls jps alts = true →
      (LcCode.altsLits alts).2 = []
  | _, [], _ => rfl
  | jps, (_, b) :: rest, h => by
    dsimp only [LcAlts.inFirstOrderExts] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [LcCode.altsLits]
    rw [code_lits_exts_false_nat_empty b h.1.2, alts_lits_exts_false_nat_empty rest h.2]; rfl
end

/-- Canonical `LEnv` built by `lowerModuleWithExts` for a first-order module with optional
`C0Extern`s and big-`Nat` once-cell table (`exts = []`, `allowBigNat = false` coincides with
`firstOrderLEnv`). -/
@[expose] public def firstOrderLEnvExts (m : LcModule) (exts : List C0Extern)
    (allowBigNat : Bool) : LEnv :=
  let m' := m.stripExts exts
  let bigNats := if allowBigNat then dedupNat ((m'.decls.map (·.body.lits)).flatMap (·.2)) else []
  { decls := m'.decls.foldl (fun s d => (d.name, d) :: s) []
    funIds := []
    globals := []
    strLits := []
    bigNatLits :=
      bigNats.zip (List.range bigNats.length) |>.foldl (fun s (x, i) => (x, i) :: s) [] }

public theorem firstOrderLEnvExts_nil_false (m : LcModule) :
    firstOrderLEnvExts m [] false = firstOrderLEnv m := by
  dsimp only [firstOrderLEnvExts, firstOrderLEnv]
  rw [LcModule.stripExts_nil]
  rfl

public theorem firstOrderLEnvExts_ok {m : LcModule} {exts : List C0Extern} {allowBigNat : Bool}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true) :
    LEnvOk (m.stripExts exts) (firstOrderLEnvExts m exts allowBigNat) := by
  simp only [LcModule.inFirstOrderFragmentExts, Bool.and_eq_true] at hfrag
  have hnd := nodup_of_symsNodup hfrag.1.1.1.2
  intro f d
  exact lookup_foldl_nil hnd f d

private theorem list_nodup_reverse_of {α : Type} :
    ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [List.nodup_cons] at h
    rw [List.reverse_cons]
    refine List.nodup_append.mpr
      ⟨list_nodup_reverse_of h.2, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb heq
    subst heq
    simp only [List.mem_singleton] at hb
    subst hb
    exact h.1 (List.mem_reverse.mp ha)

public theorem bigNatLitsOk_firstOrderLEnvExts {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    {d : LcDecl} (hd : d ∈ (m.stripExts exts).decls) :
    BigNatLitsOk (firstOrderLEnvExts m exts allowBigNat).bigNatLits d.body := by
  cases allowBigNat with
  | false =>
    dsimp only [firstOrderLEnvExts]
    rw [ite_eq_right Bool.false_ne_true]
    dsimp only [List.zip_nil_left, List.foldl_nil]
    simp only [LcModule.inFirstOrderFragmentExts, Bool.and_eq_true, List.all_eq_true] at hfrag
    have hdi := hfrag.1.2 d hd
    simp only [LcDecl.inFirstOrderExts, Bool.and_eq_true] at hdi
    have hnat0 := code_lits_exts_false_nat_empty d.body hdi.2
    exact ⟨(fun _ _ h => False.elim (List.not_mem_nil h)), List.nodup_nil,
      (fun _ _ h => by cases h), (fun n hn => by rw [hnat0] at hn; cases hn)⟩
  | true =>
    have hfrag' := hfrag
    simp only [LcModule.inFirstOrderFragmentExts, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hfrag'
    let bigNats := dedupNat (((m.stripExts exts).decls.map (·.body.lits)).flatMap (·.2))
    have hlenSlots : bigNats.length ≤ rtGlobalSlots := hfrag'.2
    have hfold : (firstOrderLEnvExts m exts true).bigNatLits =
        (bigNats.zip (List.range bigNats.length)).reverse := by
      dsimp only [firstOrderLEnvExts, bigNats]
      rw [ite_eq_left rfl]
      have hfn : (fun s (p : Nat × Nat) => (p.1, p.2) :: s) = fun s (p : Nat × Nat) => p :: s := rfl
      rw [hfn, foldl_flip_cons_eq_reverse_append, List.append_nil]
    rw [hfold]
    refine ⟨?_, ?_, (fun _ _ hs => mem_of_lookup_eq_some hs), ?_⟩
    · intro b s hmem
      exact Nat.lt_of_lt_of_le (List.mem_range.mp (List.of_mem_zip (List.mem_reverse.mp hmem)).2)
        hlenSlots
    · rw [List.map_reverse, List.map_snd_zip (by rw [List.length_range]; exact Nat.le_refl _)]
      exact list_nodup_reverse_of List.nodup_range
    · intro n hn
      have hdedup : n ∈ bigNats := mem_dedupNat_of_mem
        (List.mem_flatMap.mpr ⟨d.body.lits, List.mem_map.mpr ⟨d, hd, rfl⟩, hn⟩)
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hdedup
      have hlt : k < (bigNats.zip (List.range bigNats.length)).length := by
        rw [List.length_zip, List.length_range, Nat.min_self]; exact hk
      have hzip : (bigNats[k]'hk, k) ∈ bigNats.zip (List.range bigNats.length) :=
        List.mem_iff_getElem.mpr ⟨k, hlt, by rw [List.getElem_zip]; simp only [List.getElem_range]⟩
      rw [hget] at hzip
      exact list_lookup_isSome_of_mem (List.mem_reverse.mpr hzip)

private theorem flatMap_body_lits_eq_nil {α : Type} {decls : List LcDecl}
    {proj : List String × List Nat → List α}
    (h : ∀ d ∈ decls, proj d.body.lits = []) :
    (decls.map (·.body.lits)).flatMap proj = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨_, hp, hmem⟩ := List.mem_flatMap.mp hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
  rw [h d hd] at hmem; cases hmem

/-- Reduces `lowerModuleWithExts m exts = .ok tfs` under `m.inFirstOrderFragmentExts exts
allowBigNat = true` to `(m.stripExts exts).decls.mapM (lowerDeclWithExts exts
(firstOrderLEnvExts m exts allowBigNat)) = .ok tfs`. -/
public theorem lowerModuleWithExts_firstOrder_decls {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {tfs : List Frontend.C0.TFlatFn}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (hlow : lowerModuleWithExts m exts = .ok tfs) :
    (m.stripExts exts).decls.mapM
      (lowerDeclWithExts exts (firstOrderLEnvExts m exts allowBigNat)) = .ok tfs := by
  obtain ⟨hpap, hmax⟩ := inFirstOrderFragmentExts_no_closures hfrag
  have hfrag' := hfrag
  simp only [LcModule.inFirstOrderFragmentExts, Bool.and_eq_true, List.all_eq_true] at hfrag'
  let m' := m.stripExts exts
  have hchk : checkLcModuleExts m exts none = true := hfrag'.1.1.1.1
  have hconsts : (m'.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    have hdi := hfrag'.1.2 d hd
    simp only [LcDecl.inFirstOrderExts, Bool.and_eq_true, Bool.not_eq_true'] at hdi
    exact Bool.eq_false_iff.mp hdi.1.1.2
  have hlits1 : (m'.decls.map (·.body.lits)).flatMap (·.1) = [] :=
    flatMap_body_lits_eq_nil fun d hd => code_lits_exts_str_empty d.body
      (by have hdi := hfrag'.1.2 d hd; simp only [LcDecl.inFirstOrderExts, Bool.and_eq_true] at hdi
          exact hdi.2)
  have hclo : (m.stripExts exts).cloTargets = .ok [] := by
    dsimp only [LcModule.cloTargets]; rw [hpap]; rfl
  unfold lowerModuleWithExts at hlow
  simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hlow
  rw [hclo] at hlow; dsimp only at hlow
  simp only [show (m.stripExts exts) = m' from rfl] at hlow
  have hpap' : m'.papTargets = [] := hpap
  have hmax' : m'.maxAp = 0 := hmax
  simp only [hconsts, hlits1, hpap', hmax', dedupStr, List.zip_nil_left, List.foldl_nil,
    List.length_nil, Nat.zero_add, List.isEmpty_nil, List.range_zero, ↓reduceIte,
    Pure.pure, Except.pure] at hlow
  let bigNats := dedupNat ((m'.decls.map (·.body.lits)).flatMap (·.2))
  have hbnEq : bigNats = (if allowBigNat then bigNats else []) := by
    cases allowBigNat with
    | true => rfl
    | false =>
      have hlits2 : (m'.decls.map (·.body.lits)).flatMap (·.2) = [] :=
        flatMap_body_lits_eq_nil fun d hd => code_lits_exts_false_nat_empty d.body
          (by have hdi := hfrag'.1.2 d hd
              simp only [LcDecl.inFirstOrderExts, Bool.and_eq_true] at hdi; exact hdi.2)
      dsimp only [bigNats, dedupNat]; rw [hlits2]; rfl
  have hbnLen : ¬ bigNats.length > rtMaxGlobalSlots := by
    intro hgt; rw [ite_eq_left hgt] at hlow; cases hlow
  rw [ite_eq_right hbnLen] at hlow
  have henvEq :
      ({ decls := m'.decls.foldl (fun s d => (d.name, d) :: s) []
         funIds := [], globals := [], strLits := []
         bigNatLits := (bigNats.zip (List.range bigNats.length)).foldl
           (fun s x => (x.fst, x.snd) :: s) [] } : LEnv) =
      firstOrderLEnvExts m exts allowBigNat := by
    dsimp only [firstOrderLEnvExts]; rw [← hbnEq]
  rw [henvEq] at hlow
  dsimp only [List.mapM_nil, List.append_nil] at hlow
  cases hmap : m'.decls.mapM
      (lowerDeclWithExts exts (firstOrderLEnvExts m exts allowBigNat)) with
  | error e => rw [hmap] at hlow; cases hlow
  | ok fns =>
    rw [hmap] at hlow
    dsimp only at hlow
    simp only [Pure.pure, Except.pure, List.append_nil] at hlow
    by_cases hdup : symsNodup (fns.map (·.name)) = true
    · rw [ite_eq_right (by simp only [hdup, Bool.not_true, Bool.false_eq_true, not_false_eq_true])]
        at hlow
      cases hlow; rfl
    · rw [ite_eq_left (by simp only [hdup, Bool.not_eq_true'])] at hlow
      cases hlow

public theorem inFirstOrderFragment_no_closures {m : LcModule}
    (hfrag : m.inFirstOrderFragment = true) :
    m.papTargets = [] ∧ m.maxAp = 0 := by
  have h := inFirstOrderFragmentExts_no_closures (exts := []) (allowBigNat := false)
    (by rw [LcModule.inFirstOrderFragmentExts_nil_false]; exact hfrag)
  simpa only [LcModule.stripExts_nil] using h

/-- For a Phase-1 first-order module, `lowerModule m = .ok tfs` reduces directly to
`m.decls.mapM (lowerDecl (firstOrderLEnv m)) = .ok tfs` (no `lcnf_apply_k` functions, no
once-cell globals). -/
public theorem lowerModule_firstOrder_decls {m : LcModule} {tfs : List Frontend.C0.TFlatFn}
    (hfrag : m.inFirstOrderFragment = true) (hlow : lowerModule m = .ok tfs) :
    m.decls.mapM (lowerDecl (firstOrderLEnv m)) = .ok tfs := by
  have h := lowerModuleWithExts_firstOrder_decls (exts := []) (allowBigNat := false)
    (by rw [LcModule.inFirstOrderFragmentExts_nil_false]; exact hfrag)
    (by rw [lowerModuleWithExts_nil]; exact hlow)
  simp only [LcModule.stripExts_nil, firstOrderLEnvExts_nil_false] at h
  exact (congrArg (fun f => List.mapM f m.decls = .ok tfs)
    (funext (lowerDeclWithExts_nil _))).mp h

private theorem hpostRelExts_cast {rt : BitVec 64} {lits : List (Nat × Nat)}
    {t₁ t₂ : LcTy} (h : t₁ = t₂) {R : Mem 64 → Prop} {QH : HPost} {QT : Post [t₂.toTTy]}
    (hp : HPostRelExts rt t₂ lits R QH QT) :
    HPostRelExts rt t₁ lits R QH ((congrArg (fun t => [t.toTTy]) h).symm ▸ QT) := by
  cases h; exact hp

/-- Postcondition/exit-postcondition framing & return-shape invariant for a `C0Extern` spec
`S : HSpec`: ensures `S` frames both `Q` (with `GlobalsPres σ σ'` and the void/scalar/boxed
return constraint) and `X`. Needed because `HEnv.RetTyped (m.stripExts exts) Δ` does not
constrain `C0Extern`s removed from `m`. -/
@[expose] public def _root_.LeanQbe.T.LeanLCNF.C0Extern.SpecOk (ext : C0Extern) (S : HSpec) :
    Prop :=
  ∀ as σ (Q₁ Q₂ : HPost) (X₁ X₂ : HXPost),
    (∀ r σ',
      GlobalsPres σ σ' →
      (if ext.c0Void || ext.retTy == .void then
        r = ⟨ext.retTy.toTTy,
          BitVec.ofNat ext.retTy.width (if ext.retTy.isScalar then 0 else 1)⟩
       else r.1 = ext.retTy.toTTy) →
      Q₁ r σ' → Q₂ r σ') →
    (∀ c σ', X₁ c σ' → X₂ c σ') →
    S as σ Q₁ X₁ → S as σ Q₂ X₂

@[expose] public def HEnv.ExtsOk (exts : List C0Extern) (Δ : HEnv) : Prop :=
  ∀ ext ∈ exts, ∀ nm, ext.matchesSym nm = true → ext.SpecOk (Δ nm)

public theorem HEnv.ExtsOk_nil (Δ : HEnv) : HEnv.ExtsOk [] Δ := by
  intro ext hmem; cases hmem

public theorem HEnv.ExtsOk_bot (exts : List C0Extern) : HEnv.ExtsOk exts HEnv.bot := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ h; cases h

/-- Lift a non-`Exts` simulation invariant `HSimInv` to `HSimInvExts` at empty big-`Nat`
literal table (`lits = []`). -/
public theorem HSimInv.toExts {Δ : HEnv} {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {n : Nat}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    (h : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL) :
    HSimInvExts Δ [] rt R c n QH XH QT XT JH ρH ρL JL :=
  { idsOk := h.idsOk
    rtOk := h.rtOk
    varRel := h.varRel
    jpRel := fun j lbl ts hl =>
      have ⟨k, hk, hbody⟩ := h.jpRel j lbl ts hl
      ⟨k, hk, fun ws σ hj hinv _ xs hws m hm => hbody ws σ hj hinv xs hws m hm⟩
    loopRel := fun lbl hl =>
      have ⟨k, hk, hbody⟩ := h.loopRel lbl hl
      ⟨k, hk, fun ws σ P E hcall hinv _ hP hE xs hws m hm =>
        hbody ws σ P E hcall hinv hP hE xs hws m hm⟩
    postRel := fun r σ' hq hty m' hinv _ hm' => h.postRel r σ' hq hty m' hinv hm'
    xpostRel := h.xpostRel }

/-- Generalized body-level simulation interface discharged in `LowerSound3b`
(`lowerCodeWithExts_sound`): supports `C0Extern` dispatch (`exts`) and big-`Nat` once-cell
literals (`env.bigNatLits`) threading `OnceCellGlobalsOk` and `BigNatLitsOk`. -/
@[expose] public def HCodeSimExts (m : LcModule) (exts : List C0Extern) (allowBigNat : Bool)
    (env : LEnv) : Prop :=
  ∀ (Δ : HEnv) (Γ : Env) (rt : BitVec 64) (R : Mem 64 → Prop)
    (c : LCtx) (n n' : Nat) (code : LcCode) (e : LExpr)
    (QH : HPost) (XH : HXPost) (QT : Post [c.retTy.toTTy]) (XT : XPost)
    (JH : HJEnv) (ρH : HValEnv) (ρL : Frontend.C0.VEnv) (JL : JEnv)
    (σ : HState) (mem : Mem 64),
    HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ Γ →
    HEnv.RetTyped (m.stripExts exts) Δ →
    HEnv.ExtsOk exts Δ →
    (allowBigNat = false → env.bigNatLits = []) →
    code.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true →
    BigNatLitsOk env.bigNatLits code →
    (lowerCodeWithExts exts env c code).run n = .ok (e, n') →
    HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL →
    (∀ lbl, c.loop? = some lbl →
      ∃ d, (m.stripExts exts).decls.find? (·.name == c.fn) = some d ∧
        c.params = d.params.map (·.ty)) →
    HInv rt σ → OnceCellGlobalsOk env.bigNatLits σ → (σ.mem rt ⋆ R) mem →
    HWp Δ rt c.retTy JH ρH QH XH code σ →
    LExpr.wp Γ QT XT e ρL JL mem

private def declBodyAction (exts : List C0Extern) (env : LEnv) (d : LcDecl)
    (rt : LArg) (pargs : List LArg) : LM LExpr := do
  let c0 : LCtx := { fn := d.name, rt, retTy := d.retTy, params := d.params.map (·.ty) }
  if hasSelfTail d.name d.params.length d.body then
    let lbl ← fresh
    let lvs ← (d.params.map (·.ty.toTTy)).mapM freshVar
    let b ← lowerCodeWithExts exts env
      ({ c0 with loop? := some lbl }.bindAll d.params (lvs.map vArg)) d.body
    pure (.group [(lbl, lvs, b)] (.jump lbl (d.params.map (·.ty.toTTy)) pargs))
  else lowerCodeWithExts exts env (c0.bindAll d.params pargs) d.body

private theorem lowerDeclWithExts_unpack {exts : List C0Extern} {env : LEnv} {d : LcDecl}
    {fn : Frontend.C0.TFlatFn} (hlow : lowerDeclWithExts exts env d = .ok fn) :
    ∃ (ps : List Frontend.C0.LVar) (body : LExpr) (nEnd : Nat),
      (withParams (d.params.map (·.ty.toTTy)) (declBodyAction exts env d)).run 1 =
        .ok ((ps, body), nEnd) ∧
      finishFn (mangleLc d.name) ps d.retTy.toTTy body = .ok fn := by
  unfold lowerDeclWithExts at hlow
  obtain ⟨⟨⟨ps, body⟩, nEnd⟩, hact, hfin⟩ := except_bind_eq_ok hlow
  exact ⟨ps, body, nEnd, hact, hfin⟩

/-- Signature shape of every function produced by `lowerDeclWithExts`. -/
public theorem lowerDeclWithExts_sig {exts : List C0Extern} {env : LEnv} {d : LcDecl}
    {fn : Frontend.C0.TFlatFn} (hlow : lowerDeclWithExts exts env d = .ok fn) :
    fn.name = mangleLc d.name ∧
    fn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs ∧
    fn.rs = [d.retTy.toTTy] := by
  obtain ⟨ps, body, nEnd, hact, hfin⟩ := lowerDeclWithExts_unpack hlow
  obtain ⟨hnm, ha, hr, _⟩ := finishFn_wp_of_lExpr hfin
  obtain ⟨rfl, _⟩ := withParams_run _ _ hact
  dsimp only [Frontend.C0.TFlatFn.toFn] at ha
  rw [List.map_cons, mkFreshVars_map_ty] at ha
  exact ⟨hnm, ha, hr⟩

private theorem evalArgs_congr {ρ₁ ρ₂ : Frontend.C0.VEnv} {n : Nat}
    (hpres : ∀ a u, argIdsBelow a n → LArg.eval ρ₁ u a = LArg.eval ρ₂ u a) :
    ∀ {ts : List Ty} {as : List LArg},
      (∀ a ∈ as, argIdsBelow a n) → evalArgs ρ₁ ts as = evalArgs ρ₂ ts as
  | [], [], _ => rfl
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | _ :: _, a' :: as', has => by
    dsimp only [evalArgs]
    rw [hpres a' _ (has a' (List.mem_cons_self ..)),
      evalArgs_congr hpres (fun b hb => has b (List.mem_cons_of_mem _ hb))]

private theorem hpostRel_of_exists {rt : BitVec 64} {retTy : LcTy} {lits : List (Nat × Nat)}
    {R : Mem 64 → Prop} {Q : Post [retTy.toTTy]} :
    HPostRelExts rt retTy lits R
      (fun r σ' => ∃ h : r.1 = retTy.toTTy, ∀ m', HInv rt σ' → OnceCellGlobalsOk lits σ' →
        (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m') Q :=
  fun _ _ ⟨_, hk⟩ _ m' hinv honce hm' => hk m' hinv honce hm'

private theorem withParams_declWithExts_bridge {exts : List C0Extern} {env : LEnv}
    {d : LcDecl} {fn : Frontend.C0.TFlatFn}
    (hlow : lowerDeclWithExts exts env d = .ok fn)
    {Γ : Env} {S : HSpec}
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {m : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hspec : liftDeclSpecWithLits env.bigNatLits S d.params d.retTy xs m Q X)
    (hbody : ∀ (rt : BitVec 64) (σ : HState) (R : Mem 64 → Prop)
      (pargs : List LArg) (n2 n3 : Nat) (e : LExpr) (ρL : Frontend.C0.VEnv)
      (allXs : Tup Val (d.params.map (·.ty.toTTy))),
      HInv rt σ → OnceCellGlobalsOk env.bigNatLits σ → (σ.mem rt ⋆ R) m →
      S (wordsOfTup allXs) σ
        (fun r σ' =>
          ∃ h : r.1 = d.retTy.toTTy, ∀ m', HInv rt σ' → OnceCellGlobalsOk env.bigNatLits σ' →
            (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m')
        (fun c σ' =>
          ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m') →
      argIdsBelow (vArg { id := 1, name := "", ty := i64 }) n2 →
      LArg.eval ρL i64 (vArg { id := 1, name := "", ty := i64 }) = some rt →
      (∀ a ∈ pargs, argIdsBelow a n2) →
      evalArgs ρL (d.params.map (·.ty.toTTy)) pargs = some allXs →
      (declBodyAction exts env d (vArg { id := 1, name := "", ty := i64 }) pargs).run n2 =
        .ok (e, n3) →
      LExpr.wp Γ Q X e ρL JEnv.empty m) :
    ∀ (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs)
      (hr : fn.toFn.rs = [d.retTy.toTTy]),
      Func.wp Γ fn.toFn.body (ha.symm ▸ xs) m (hr.symm ▸ Q) X := by
  intro ha hr
  obtain ⟨ps, body, nEnd, hact, hfin⟩ := lowerDeclWithExts_unpack hlow
  obtain ⟨_, haFin, hrFin, hwpFin⟩ := finishFn_wp_of_lExpr hfin
  obtain ⟨rfl, hle⟩ := withParams_run _ _ hact
  let tys := d.params.map (·.ty.toTTy)
  let rtV : Frontend.C0.LVar := { id := 1, name := "", ty := i64 }
  let regVs : List Frontend.C0.LVar := mkFreshVars (tys.take regArgs) 2
  let n1 : Nat := 2 + (tys.take regArgs).length
  have hpsMap : (rtV :: regVs).map (·.ty) = i64 :: tys.take regArgs := by
    dsimp only [rtV, regVs]; rw [List.map_cons, mkFreshVars_map_ty]
  have hcast : haFin ▸ (ha.symm ▸ xs) = hpsMap.symm ▸ xs := by
    cases fn; dsimp only [Frontend.C0.TFlatFn.toFn] at ha haFin ⊢; subst ha; rfl
  have hQeq : (hrFin ▸ (hr.symm ▸ Q)) = Q := by
    cases fn; dsimp only [Frontend.C0.TFlatFn.toFn] at hr hrFin ⊢; subst hr; rfl
  refine hwpFin Γ (ha.symm ▸ xs) m (hr.symm ▸ Q) X ?_
  rw [hcast, hQeq]
  rcases xs with ⟨rt, regXs⟩
  rcases hspec with ⟨σ, R, hspLen, hinv, honce, hm, hS⟩
  have hbindEq : Frontend.C0.VEnv.empty.bind (rtV :: regVs) ((rtV :: regVs).map (·.ty))
      (hpsMap.symm ▸ ((rt, regXs) : Tup Val (i64 :: tys.take regArgs))) =
      (Frontend.C0.VEnv.empty.set 1 i64 rt).bind regVs (tys.take regArgs) regXs :=
    bind_cons_cast Frontend.C0.VEnv.empty rtV regVs rfl (mkFreshVars_map_ty _ _) rt regXs hpsMap
  rw [hbindEq]
  let ρ0 := (Frontend.C0.VEnv.empty.set 1 i64 rt).bind regVs (tys.take regArgs) regXs
  have hrtEv0 : LArg.eval ρ0 i64 (vArg rtV) = some rt := by
    dsimp only [ρ0, regVs]
    rw [LArg.eval_bind_mkFreshVars_lt (a := vArg rtV) (n := 2)
      (by dsimp [rtV, argIdsBelow, vArg]; omega) regXs]
    exact LArg.eval_vArg_set_self Frontend.C0.VEnv.empty rtV rt
  have hregEv0 : evalArgs ρ0 (tys.take regArgs) (regVs.map vArg) = some regXs :=
    evalArgs_bind_mkFreshVars (tys.take regArgs) 2 (Frontend.C0.VEnv.empty.set 1 i64 rt) regXs
  have hdropMap : tys.drop regArgs = ((d.params.drop regArgs).map (·.ty)).map LcTy.toTTy := by
    simp only [tys, List.map_drop, List.map_map, Function.comp_def]
  have hspLen' : 0 + ((d.params.drop regArgs).map (·.ty)).length ≤ σ.st.extraArgs.length := by
    simp only [Nat.zero_add, List.length_map, List.length_drop]
    rw [List.length_drop, List.length_map] at hspLen
    exact hspLen
  rw [hdropMap] at hle
  refine loadExtras_wp hm 0 ((d.params.drop regArgs).map (·.ty)) _ n1 nEnd body ρ0
    JEnv.empty hle (by dsimp only [rtV, n1, argIdsBelow, vArg]; omega) hrtEv0 hspLen' ?_
  intro extras ek ρ2 nk hnk hrunBody _ hexLt hpres2 ⟨spXs, hspEv, hspWords⟩
  have hrtEv2 : LArg.eval ρ2 i64 (vArg rtV) = some rt := by
    rw [hpres2 (vArg rtV) i64 (by dsimp only [rtV, n1, argIdsBelow, vArg]; omega)]; exact hrtEv0
  have hregLt1 : ∀ a ∈ regVs.map vArg, argIdsBelow a n1 := mkFreshVars_vArg_ltBound
  have hregEv2 : evalArgs ρ2 (tys.take regArgs) (regVs.map vArg) = some regXs := by
    rw [evalArgs_congr hpres2 hregLt1]; exact hregEv0
  have hspEv' : evalArgs ρ2 (tys.drop regArgs) extras = some (hdropMap.symm ▸ spXs) :=
    evalArgs_cast hdropMap.symm hspEv
  obtain ⟨allXsRaw, hallEvRaw, hallWordsRaw⟩ := evalArgs_append hregEv2 hspEv'
  have hsplit : tys.take regArgs ++ tys.drop regArgs = tys := List.take_append_drop regArgs tys
  let allXs : Tup Val tys := hsplit ▸ allXsRaw
  have hallEv : evalArgs ρ2 tys (regVs.map vArg ++ extras) = some allXs :=
    evalArgs_cast hsplit hallEvRaw
  have hallWords : wordsOfTup allXs =
      wordsOfTup regXs ++ spilledWords σ.st.extraArgs (tys.drop regArgs) := by
    rw [wordsOfTup_cast hsplit allXsRaw, hallWordsRaw, wordsOfTup_cast hdropMap.symm spXs,
      hspWords, List.drop_zero, ← hdropMap]
  have hpargsLt : ∀ a ∈ regVs.map vArg ++ extras, argIdsBelow a nk := by
    intro a ha
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact argIdsBelow_mono hnk (hregLt1 a ha1)
    · exact hexLt a ha2
  rw [← hallWords] at hS
  exact hbody rt σ R (regVs.map vArg ++ extras) nk nEnd ek ρ2 allXs hinv honce hm hS
    (by dsimp only [rtV, argIdsBelow, vArg]; omega) hrtEv2 hpargsLt hallEv hrunBody

/-- Compositional `lowerDeclWithExts` bridge for non-self-tail declarations, parametric in any `Γ`
satisfying `HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ Γ`. -/
public theorem lowerDeclWithExts_of_body_sim {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv} {d : LcDecl} {fn : Frontend.C0.TFlatFn}
    {Δ : HEnv} {Γ : Env} {S : HSpec}
    (hsim : HCodeSimExts m exts allowBigNat env)
    (hΓ : HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ Γ)
    (hret : HEnv.RetTyped (m.stripExts exts) Δ)
    (hexts : HEnv.ExtsOk exts Δ)
    (hbnEmpty : allowBigNat = false → env.bigNatLits = [])
    (hdFrag : d.body.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls [] = true)
    (hbn : BigNatLitsOk env.bigNatLits d.body)
    (hnotTail : hasSelfTail d.name d.params.length d.body = false)
    (hlow : lowerDeclWithExts exts env d = .ok fn)
    (hS : ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as → S as σ Q' X' →
      HWp Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hspec : liftDeclSpecWithLits env.bigNatLits S d.params d.retTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs :=
      (lowerDeclWithExts_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDeclWithExts_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X := by
  refine withParams_declWithExts_bridge hlow hspec ?_ ha hr
  intro rt σ R pargs n2 n3 e ρL allXs hinv honce hm hSrun hrtLt hrtEv hpargsLt hallEv hrun
  dsimp only [declBodyAction] at hrun
  simp only [hnotTail, Bool.false_eq_true, ↓reduceIte] at hrun
  let rtArg : LArg := vArg { id := 1, name := "", ty := i64 }
  let c0 : LCtx := { fn := d.name, rt := rtArg, retTy := d.retTy, params := d.params.map (·.ty) }
  let QH : HPost := fun r σ' =>
    ∃ h : r.1 = d.retTy.toTTy, ∀ m', HInv rt σ' → OnceCellGlobalsOk env.bigNatLits σ' →
      (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m'
  let XH : HXPost := fun c σ' =>
    ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m'
  have hpm : paramsMatch d.params (wordsOfTup allXs) := paramsMatch_of_wordsOfTup allXs
  have hwpH := hS rt (wordsOfTup allXs) σ QH XH hinv hpm hSrun
  have hc0Ids : ctxIdsBelow c0 n2 :=
    ⟨hrtLt, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hmeta := bindAll_meta c0 d.params pargs
  have hretEq : (c0.bindAll d.params pargs).retTy = d.retTy := hmeta.2.2.1
  have hinvSim : HSimInvExts Δ env.bigNatLits rt R (c0.bindAll d.params pargs) n2 QH XH
      ((congrArg (fun t => [t.toTTy]) hretEq).symm ▸ Q) X
      HJEnv.empty (HValEnv.empty.bindAll d.params (wordsOfTup allXs)) ρL JEnv.empty :=
    { idsOk := ctxIdsBelow_bindAll hc0Ids hpargsLt
      rtOk := by rw [hmeta.2.1]; exact hrtEv
      varRel := varRel_bindAll_of_evalArgs (VarRel.empty c0 ρL) hallEv
      jpRel := JpRelExts.empty rt env.bigNatLits R _ hmeta.2.2.2.2.1 HJEnv.empty JEnv.empty
      loopRel := LoopRelExts.none Δ env.bigNatLits rt R _ hmeta.2.2.2.2.2 QH XH JEnv.empty
      postRel := hpostRelExts_cast hretEq hpostRel_of_exists
      xpostRel := fun code σ' hx m' hm' => hx m' hm' }
  have hdFrag' : d.body.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      ((c0.bindAll d.params pargs).jps.map fun p => (p.1, p.2.2)) = true := by
    rw [hmeta.2.2.2.2.1]; exact hdFrag
  exact lexpr_wp_cast_rs (congrArg (fun t => [t.toTTy]) hretEq)
    (hsim Δ Γ rt R (c0.bindAll d.params pargs) n2 n3 d.body e QH XH
      ((congrArg (fun t => [t.toTTy]) hretEq).symm ▸ Q) X
      HJEnv.empty (HValEnv.empty.bindAll d.params (wordsOfTup allXs)) ρL JEnv.empty σ mem
      hΓ hret hexts hbnEmpty hdFrag' hbn hrun hinvSim
      (fun _ hlbl => by rw [hmeta.2.2.2.2.2] at hlbl; cases hlbl)
      hinv honce hm (hwp_cast_retTy hretEq hwpH))

/-- Compositional self-tail loop `lowerDeclWithExts` bridge by lfp induction on measure
`k : Nat`. -/
public theorem lowerDeclWithExts_loop_of_body_sim {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv} {d : LcDecl} {fn : Frontend.C0.TFlatFn}
    {Δ : Nat → HEnv} {Γ : Env} {k : Nat}
    (hsim : HCodeSimExts m exts allowBigNat env)
    (hrt : Env.le rtCoreCallEnv Γ)
    (hΓ : ∀ j < k, HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) (Δ j) Γ)
    (hret : ∀ j < k, HEnv.RetTyped (m.stripExts exts) (Δ j))
    (hexts : ∀ j < k, HEnv.ExtsOk exts (Δ j))
    (hbnEmpty : allowBigNat = false → env.bigNatLits = [])
    (hdFrag : d.body.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls [] = true)
    (hbn : BigNatLitsOk env.bigNatLits d.body)
    (hmFind : (m.stripExts exts).decls.find? (·.name == d.name) = some d)
    (hTail : hasSelfTail d.name d.params.length d.body = true)
    (hlow : lowerDeclWithExts exts env d = .ok fn)
    (hstep : ∀ j ≤ k, ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as →
      Δ j d.name as σ Q' X' →
      HWp (match j with | 0 => HEnv.bot | j' + 1 => Δ j')
        rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hspec : liftDeclSpecWithLits env.bigNatLits (Δ k d.name) d.params d.retTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs :=
      (lowerDeclWithExts_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDeclWithExts_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X := by
  refine withParams_declWithExts_bridge hlow hspec ?_ ha hr
  intro rt σ0 R pargs n2 n3 e ρL initXs hinv0 honce0 hm0 hS0 hrtLt hrtEv hpargsLt hallEv hrun
  dsimp only [declBodyAction] at hrun
  simp only [hTail, ↓reduceIte, lm_bind_run, fresh_run, mapM_freshVar_run] at hrun
  let tys := d.params.map (·.ty.toTTy)
  let rtArg : LArg := vArg { id := 1, name := "", ty := i64 }
  let c0 : LCtx := { fn := d.name, rt := rtArg, retTy := d.retTy, params := d.params.map (·.ty) }
  let lvs : List Frontend.C0.LVar := mkFreshVars tys (n2 + 1)
  let nBody : Nat := n2 + 1 + tys.length
  let cLoop : LCtx := ({ c0 with loop? := some n2 }).bindAll d.params (lvs.map vArg)
  cases hb : (lowerCodeWithExts exts env cLoop d.body).run nBody with
  | error _ => dsimp only [cLoop, nBody] at hb; rw [hb] at hrun; cases hrun
  | ok p =>
    rcases p with ⟨bExpr, nEnd⟩
    dsimp only [cLoop, nBody] at hb; rw [hb] at hrun
    simp only [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    dsimp only [LExpr.wp]
    intro Js hcl
    rcases Js with ⟨kLoopRaw, ⟨⟩⟩
    have hlvsMap : lvs.map (·.ty) = tys := mkFreshVars_map_ty tys (n2 + 1)
    let kLoop : Cont tys := hlvsMap ▸ kLoopRaw
    have hbindJ : JEnv.empty.bind (lBlockIds [(n2, lvs, bExpr)])
        (lBlockSig [(n2, lvs, bExpr)]) (kLoopRaw, ()) = JEnv.empty.set n2 tys kLoop :=
      jenv_bind_single_cast n2 hlvsMap kLoopRaw
    have hclLoop : ∀ (xs' : Tup Val tys) (m' : Mem 64),
        LExpr.wp Γ Q X bExpr (ρL.bind lvs tys xs') (JEnv.empty.set n2 tys kLoop) m' →
        kLoop xs' m' := by
      intro xs' m' hwpB
      refine (cont_cast_apply hlvsMap kLoopRaw xs' m').mpr ?_
      have h1 := hcl.1 (hlvsMap.symm ▸ xs') m'
      rw [hbindJ, venv_bind_cast ρL lvs hlvsMap xs'] at h1
      exact h1 hwpB
    have hc0Ids : ctxIdsBelow { c0 with loop? := some n2 } nBody :=
      ⟨argIdsBelow_mono (by omega) hrtLt,
       fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h; omega)⟩
    have hmeta := bindAll_meta { c0 with loop? := some n2 } d.params (lvs.map vArg)
    have hretEq : cLoop.retTy = d.retTy := hmeta.2.2.1
    have hparamsEq : cLoop.params.map LcTy.toTTy = tys := by
      rw [hmeta.2.2.2.1]; simp only [c0, tys, List.map_map, Function.comp_def]
    have hkLookup : (JEnv.empty.set n2 tys kLoop).get n2 (cLoop.params.map LcTy.toTTy) =
        some (hparamsEq.symm ▸ kLoop) :=
      jenv_get_cast JEnv.empty n2 hparamsEq kLoop
    have hdFrag' : d.body.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (cLoop.jps.map fun p => (p.1, p.2.2)) = true := by
      rw [hmeta.2.2.2.2.1]; exact hdFrag
    have hstepBody : ∀ (Δ' : HEnv)
        (hΓ' : HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ' Γ)
        (hret' : HEnv.RetTyped (m.stripExts exts) Δ')
        (hexts' : HEnv.ExtsOk exts Δ')
        (ws : List Word) (σ : HState) (QH : HPost) (XH : HXPost)
        (xs' : Tup Val tys) (m' : Mem 64),
        HInv rt σ → OnceCellGlobalsOk env.bigNatLits σ →
        HPostRelExts rt d.retTy env.bigNatLits R QH Q →
        HXPostRel rt R XH X → wordsOfTup xs' = ws → (σ.mem rt ⋆ R) m' →
        LoopRelExts Δ' env.bigNatLits rt R cLoop QH XH (JEnv.empty.set n2 tys kLoop) →
        HWp Δ' rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params ws) QH XH d.body σ →
        kLoop xs' m' := by
      intro Δ' hΓ' hret' hexts' ws σ QH XH xs' m' hinv honce hQRel hXRel hws hm'
        hloopRel hwpH
      refine hclLoop xs' m' ?_
      have hevLvs := evalArgs_bind_mkFreshVars tys (n2 + 1) ρL xs'
      have hinvSim : HSimInvExts Δ' env.bigNatLits rt R cLoop nBody QH XH
          ((congrArg (fun t => [t.toTTy]) hretEq).symm ▸ Q) X
          HJEnv.empty (HValEnv.empty.bindAll d.params ws) (ρL.bind lvs tys xs')
          (JEnv.empty.set n2 tys kLoop) :=
        { idsOk := ctxIdsBelow_bindAll hc0Ids mkFreshVars_vArg_ltBound
          rtOk := by
            rw [hmeta.2.1]
            exact (LArg.eval_bind_mkFreshVars_lt (a := rtArg)
              (argIdsBelow_mono (Nat.le_succ n2) hrtLt) xs').trans hrtEv
          varRel := by subst hws; exact varRel_bindAll_of_evalArgs (VarRel.empty _ _) hevLvs
          jpRel := JpRelExts.empty rt env.bigNatLits R cLoop hmeta.2.2.2.2.1 HJEnv.empty _
          loopRel := hloopRel
          postRel := hpostRelExts_cast hretEq hQRel
          xpostRel := hXRel }
      exact lexpr_wp_cast_rs (congrArg (fun t => [t.toTTy]) hretEq)
        (hsim Δ' Γ rt R cLoop nBody nEnd d.body bExpr QH XH
          ((congrArg (fun t => [t.toTTy]) hretEq).symm ▸ Q) X
          HJEnv.empty (HValEnv.empty.bindAll d.params ws) (ρL.bind lvs tys xs')
          (JEnv.empty.set n2 tys kLoop) σ m' hΓ' hret' hexts' hbnEmpty hdFrag' hbn hb hinvSim
          (fun _ _ => ⟨d, by rw [hmeta.1]; exact hmFind, hmeta.2.2.2.1⟩)
          hinv honce hm' (hwp_cast_retTy hretEq hwpH))
    have hloopInd : ∀ (j : Nat), j ≤ k →
        ∀ (ws : List Word) (σ : HState) (QH : HPost) (XH : HXPost),
          HInv rt σ → OnceCellGlobalsOk env.bigNatLits σ →
          HPostRelExts rt d.retTy env.bigNatLits R QH Q →
          HXPostRel rt R XH X →
          Δ j d.name ws σ QH XH →
          ∀ (xs' : Tup Val tys), wordsOfTup xs' = ws →
            ∀ m', (σ.mem rt ⋆ R) m' → kLoop xs' m' := by
      intro j
      induction j with
      | zero =>
        intro hj ws σ QH XH hinv honce hQRel hXRel hΔ xs' hws m' hm'
        refine hstepBody HEnv.bot (HCallEnvOkExts_bot hrt) (HEnv.RetTyped_bot _)
          (HEnv.ExtsOk_bot _) ws σ QH XH xs' m' hinv honce hQRel hXRel hws hm'
          (fun _ hlbl => by rw [hmeta.2.2.2.2.2] at hlbl; cases hlbl; exact
            ⟨hparamsEq.symm ▸ kLoop, hkLookup, fun _ _ _ _ hbot => False.elim hbot⟩)
          (hstep 0 hj rt ws σ QH XH hinv (hws ▸ paramsMatch_of_wordsOfTup xs') hΔ)
      | succ j' ih =>
        intro hj ws σ QH XH hinv honce hQRel hXRel hΔ xs' hws m' hm'
        have hj'Lt : j' < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j') hj
        refine hstepBody (Δ j') (hΓ j' hj'Lt) (hret j' hj'Lt) (hexts j' hj'Lt)
          ws σ QH XH xs' m' hinv honce hQRel hXRel hws hm' ?_
          (hstep (j' + 1) hj rt ws σ QH XH hinv (hws ▸ paramsMatch_of_wordsOfTup xs') hΔ)
        intro lbl hlbl; rw [hmeta.2.2.2.2.2] at hlbl; cases hlbl
        refine ⟨hparamsEq.symm ▸ kLoop, hkLookup, fun ws1 σ1 P E hcall hinv1 honce1 hP hE xs1 hws1
            m1 hm1 => ?_⟩
        rw [hmeta.1] at hcall; rw [hretEq] at hP
        have hPRel : HPostRelExts rt d.retTy env.bigNatLits R P Q := by
          intro r σ2 hp hrTy m2 hinv2 honce2 hm2
          obtain ⟨r', hr', hqr'⟩ := hP r σ2 hp
          rcases r with ⟨rt1, rv1⟩
          dsimp only at hrTy hr'; subst hrTy
          dsimp only [Word.toWidth, LcTy.toTTy] at hr'; cases hr'
          have hsw : ∀ (w : Nat) (b : BitVec w), b.setWidth w = b := fun _ b =>
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.isLt])
          rw [hsw d.retTy.width rv1] at hqr'
          exact hQRel ⟨d.retTy.toTTy, rv1⟩ σ2 hqr' rfl m2 hinv2 honce2 hm2
        refine (cont_cast_apply hparamsEq.symm kLoop xs1 m1).mpr ?_
        exact ih (Nat.le_of_succ_le hj) ws1 σ1 P E hinv1 honce1 hPRel
          (fun c σ2 he m2 hm2 => hXRel c σ2 (hE c σ2 he) m2 hm2) hcall (hparamsEq ▸ xs1)
          (by rw [wordsOfTup_cast hparamsEq xs1]; exact hws1) m1 hm1
    dsimp only [LExpr.wp]
    rw [hbindJ]
    exact ⟨kLoop, initXs, JEnv.get_set_self JEnv.empty n2 tys kLoop, hallEv,
      hloopInd k (Nat.le_refl k) (wordsOfTup initXs) σ0 _ _ hinv0 honce0
        hpostRel_of_exists (fun _ _ hx _ hm' => hx _ hm') hS0 initXs rfl mem hm0⟩

/-! ### Non-`Exts` wrappers derived from `WithExts [] false` -/

/-- Signature shape of every function produced by `lowerDecl`. -/
public theorem lowerDecl_sig {env : LEnv} {d : LcDecl} {fn : Frontend.C0.TFlatFn}
    (hlow : lowerDecl env d = .ok fn) :
    fn.name = mangleLc d.name ∧
    fn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs ∧
    fn.rs = [d.retTy.toTTy] :=
  lowerDeclWithExts_sig (by rw [lowerDeclWithExts_nil]; exact hlow)

public theorem lowerVal_congr_bigNat (env : LEnv) (c : LCtx) (ty : LcTy) (v : LcVal)
    (k : LArg → LM LExpr) (decls : List LcDecl)
    (hv : v.inFirstOrderExts [] false decls ty = true) :
    lowerVal { env with bigNatLits := [] } c ty v k = lowerVal env c ty v k := by
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [LcVal.inFirstOrderExts] at hv
      rw [Bool.and_eq_true, Bool.false_and, Bool.or_false, decide_eq_true_eq] at hv
      dsimp only [lowerVal]
      rw [ite_eq_left hv.1, ite_eq_left hv.1]
    | scalar _ | str _ => rfl
  | erased | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
  | fap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | box _ _ | unbox _ | isShared _ =>
    rfl

mutual
private theorem lowerCode_congr_bigNat (env : LEnv) (decls : List LcDecl) :
    ∀ (code : LcCode) (c : LCtx),
      code.inFirstOrderExts [] false decls (c.jps.map fun p => (p.1, p.2.2)) = true →
      lowerCode { env with bigNatLits := [] } c code = lowerCode env c code
  | .let_ x ty v k, c, hc => by
    dsimp only [LcCode.inFirstOrderExts] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [lowerCode]
    cases selfTailJump? c (.let_ x ty v k) with
    | some _ => rfl
    | none =>
      rw [lowerVal_congr_bigNat env c ty v _ decls hc.1]
      refine congrArg (lowerVal env c ty v) (funext fun r => ?_)
      have hbc : (c.bind x r ty).jps.map (fun p => (p.1, p.2.2)) =
          c.jps.map (fun p => (p.1, p.2.2)) := rfl
      exact lowerCode_congr_bigNat env decls k (c.bind x r ty) (by rw [hbc]; exact hc.2)
  | .jp j ps body k, c, hc => by
    dsimp only [LcCode.inFirstOrderExts] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [lowerCode]
    congr 1; funext lbl; congr 1; funext pvs
    let c' : LCtx := { c with jps := (j, lbl, ps.map (·.ty)) :: c.jps }
    have hm := bindAll_meta c' ps (pvs.map vArg)
    have hb := lowerCode_congr_bigNat env decls body (c'.bindAll ps (pvs.map vArg))
      (by rw [hm.2.2.2.2.1]; exact hc.1)
    have hk := lowerCode_congr_bigNat env decls k c' hc.2
    rw [hb, hk]
  | .jmp _ _, _, _ | .ret _, _, _ | .unreach, _, _ => rfl
  | .cases x alts, c, hc => by
    dsimp only [LcCode.inFirstOrderExts] at hc; dsimp only [lowerCode]
    rw [lowerAlts_congr_bigNat env decls alts c hc]
  | .inc _ _ _ k, c, hc | .dec _ _ _ k, c, hc => by
    dsimp only [LcCode.inFirstOrderExts] at hc; dsimp only [lowerCode]
    rw [lowerCode_congr_bigNat env decls k c hc]
  | .oset _ _ _ _, _, hc | .uset _ _ _ _, _, hc | .sset _ _ _ _ _ _, _, hc
  | .setTag _ _ _, _, hc | .del _ _, _, hc => by cases hc

private theorem lowerAlts_congr_bigNat (env : LEnv) (decls : List LcDecl) :
    ∀ (alts : List (LcPat × LcCode)) (c : LCtx),
      LcAlts.inFirstOrderExts [] false decls (c.jps.map fun p => (p.1, p.2.2)) alts = true →
      lowerAlts { env with bigNatLits := [] } c alts = lowerAlts env c alts
  | [], _, _ => rfl
  | (_, b) :: rest, c, h => by
    dsimp only [LcAlts.inFirstOrderExts] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [lowerAlts]
    rw [lowerCode_congr_bigNat env decls b c h.1.2, lowerAlts_congr_bigNat env decls rest c h.2]
end

private theorem lowerDecl_congr_bigNat (env : LEnv) (decls : List LcDecl) (d : LcDecl)
    (hb : d.body.inFirstOrderExts [] false decls [] = true) :
    lowerDeclWithExts [] { env with bigNatLits := [] } d = lowerDecl env d := by
  rw [lowerDeclWithExts_nil]
  unfold lowerDecl
  let tys : List Ty := d.params.map (·.ty.toTTy)
  let bodyAct (env' : LEnv) (rt : LArg) (pargs : List LArg) : LM LExpr := do
    let c0 : LCtx := { fn := d.name, rt, retTy := d.retTy, params := d.params.map (·.ty) }
    if hasSelfTail d.name d.params.length d.body then
      let lbl ← fresh
      let lvs ← tys.mapM freshVar
      let b ← lowerCode env' ({ c0 with loop? := some lbl }.bindAll d.params (lvs.map vArg)) d.body
      pure (.group [(lbl, lvs, b)] (.jump lbl tys pargs))
    else lowerCode env' (c0.bindAll d.params pargs) d.body
  have hsub : bodyAct { env with bigNatLits := [] } = bodyAct env :=
    funext fun rt => funext fun pargs => by
    let c0 : LCtx := { fn := d.name, rt, retTy := d.retTy, params := d.params.map (·.ty) }
    dsimp only [bodyAct]
    by_cases htail : hasSelfTail d.name d.params.length d.body = true
    · rw [ite_eq_left htail, ite_eq_left htail]
      congr 1; funext lbl; congr 1; funext lvs
      have hm := bindAll_meta { c0 with loop? := some lbl } d.params (lvs.map vArg)
      exact congrArg (fun (m : LM LExpr) => m >>= fun b =>
          pure (LExpr.group [(lbl, lvs, b)] (LExpr.jump lbl tys pargs)))
        (lowerCode_congr_bigNat env decls d.body _ (by rw [hm.2.2.2.2.1]; exact hb))
    · rw [ite_eq_right htail, ite_eq_right htail]
      have hm := bindAll_meta c0 d.params pargs
      exact lowerCode_congr_bigNat env decls d.body _ (by rw [hm.2.2.2.2.1]; exact hb)
  exact congrArg (fun (k : LArg → List LArg → LM LExpr) => do
      let ((ps, body), _) ← (withParams tys k).run 1
      finishFn (mangleLc d.name) ps d.retTy.toTTy body) hsub

private theorem bigNatLitsOk_nil_of_firstOrder {m : LcModule} {d : LcDecl}
    (hd : d.body.inFirstOrderExts [] false (m.stripExts []).decls [] = true) :
    BigNatLitsOk ([] : List (Nat × Nat)) d.body :=
  ⟨fun _ _ h => False.elim (List.not_mem_nil h), List.nodup_nil,
   (fun _ _ h => by cases h),
   (fun _ h => by rw [code_lits_exts_false_nat_empty d.body hd] at h; cases h)⟩

private theorem HCodeSim.toExts {m : LcModule} {env : LEnv} (hsim : HCodeSim m env) :
    HCodeSimExts m [] false { env with bigNatLits := [] } := by
  intro Δ Γ rt R c n n' code e QH XH QT XT JH ρH ρL JL σ mem
    hΓ hret _ _ hc _ hrun hinvSim hloop hinv _ hm hw
  rw [LcModule.stripExts_nil] at hΓ hret hc hloop
  rw [lowerCodeWithExts_nil, lowerCode_congr_bigNat env m.decls code c hc] at hrun
  exact hsim Δ Γ rt R c n n' code e QH XH QT XT JH ρH ρL JL σ mem
    ((HCallEnvOkExts_iff_nil m Δ Γ).mp hΓ) hret
    (by rw [← LcCode.inFirstOrderExts_nil_false]; exact hc) hrun
    { idsOk := hinvSim.idsOk, rtOk := hinvSim.rtOk, varRel := hinvSim.varRel
      jpRel := fun j lbl ts hl =>
        have ⟨k, hk, hb⟩ := hinvSim.jpRel j lbl ts hl
        ⟨k, hk, fun ws σ' hj hinv' xs hws m' hm' =>
          hb ws σ' hj hinv' (OnceCellGlobalsOk_nil σ') xs hws m' hm'⟩
      loopRel := fun lbl hl =>
        have ⟨k, hk, hb⟩ := hinvSim.loopRel lbl hl
        ⟨k, hk, fun ws σ' P E hcall hinv' hP hE xs hws m' hm' =>
          hb ws σ' P E hcall hinv' (OnceCellGlobalsOk_nil σ') hP hE xs hws m' hm'⟩
      postRel := fun r σ' hq hty m' hinv' hm' =>
        hinvSim.postRel r σ' hq hty m' hinv' (OnceCellGlobalsOk_nil σ') hm'
      xpostRel := hinvSim.xpostRel }
    hloop hinv hm hw

/-- Compositional declaration bridge (non-self-tail declarations, env-parametric in arbitrary
`Γ` with `HCallEnvOk m Δ Γ`): lifts a body-level `HCodeSim` + Tier-H proof into
`Func.wp Γ fn.toFn.body` for `liftDeclSpec`. -/
public theorem lowerDecl_of_body_sim {m : LcModule} {env : LEnv} {d : LcDecl}
    {fn : Frontend.C0.TFlatFn} {Δ : HEnv} {Γ : Env} {S : HSpec}
    (hsim : HCodeSim m env)
    (hΓ : HCallEnvOk m Δ Γ)
    (hret : HEnv.RetTyped m Δ)
    (hdFrag : d.body.inFirstOrder m.decls [] = true)
    (hnotTail : hasSelfTail d.name d.params.length d.body = false)
    (hlow : lowerDecl env d = .ok fn)
    (hS : ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as → S as σ Q' X' →
      HWp Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hspec : liftDeclSpec S d.params d.retTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs := (lowerDecl_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDecl_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X := by
  have hdExts : d.body.inFirstOrderExts [] false (m.stripExts []).decls [] = true := by
    rw [LcModule.stripExts_nil, LcCode.inFirstOrderExts_nil_false]; exact hdFrag
  exact lowerDeclWithExts_of_body_sim hsim.toExts
    (by rw [LcModule.stripExts_nil]; exact (HCallEnvOkExts_iff_nil m Δ Γ).mpr hΓ)
    (by rw [LcModule.stripExts_nil]; exact hret) (HEnv.ExtsOk_nil Δ) (fun _ => rfl)
    hdExts (bigNatLitsOk_nil_of_firstOrder hdExts) hnotTail
    (by rw [LcModule.stripExts_nil] at hdExts
        rw [lowerDecl_congr_bigNat env m.decls d hdExts]; exact hlow)
    hS (by rw [liftDeclSpecWithLits_nil]; exact hspec) ha hr

/-- Compositional self-tail loop declaration bridge (env-parametric in arbitrary `Γ`, discharging
the loop-header `.group` by lfp induction on the measure `k : Nat`): lifts `HCodeSim` +
measure-indexed `Δ : Nat → HEnv` into `Func.wp Γ fn.toFn.body` for `liftDeclSpec (Δ k d.name)`. -/
public theorem lowerDecl_loop_of_body_sim {m : LcModule} {env : LEnv} {d : LcDecl}
    {fn : Frontend.C0.TFlatFn}
    {Δ : Nat → HEnv} {Γ : Env} {k : Nat}
    (hsim : HCodeSim m env)
    (hrt : Env.le rtCoreCallEnv Γ)
    (hΓ : ∀ j < k, HCallEnvOk m (Δ j) Γ)
    (hret : ∀ j < k, HEnv.RetTyped m (Δ j))
    (hdFrag : d.body.inFirstOrder m.decls [] = true)
    (hmFind : m.decls.find? (·.name == d.name) = some d)
    (hTail : hasSelfTail d.name d.params.length d.body = true)
    (hlow : lowerDecl env d = .ok fn)
    (hstep : ∀ j ≤ k, ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as →
      Δ j d.name as σ Q' X' →
      HWp (match j with | 0 => HEnv.bot | j' + 1 => Δ j')
        rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hspec : liftDeclSpec (Δ k d.name) d.params d.retTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs := (lowerDecl_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDecl_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X := by
  have hdExts : d.body.inFirstOrderExts [] false (m.stripExts []).decls [] = true := by
    rw [LcModule.stripExts_nil, LcCode.inFirstOrderExts_nil_false]; exact hdFrag
  exact lowerDeclWithExts_loop_of_body_sim hsim.toExts hrt
    (fun j hj => by
      rw [LcModule.stripExts_nil]; exact (HCallEnvOkExts_iff_nil m (Δ j) Γ).mpr (hΓ j hj))
    (fun j hj => by rw [LcModule.stripExts_nil]; exact hret j hj)
    (fun j _ => HEnv.ExtsOk_nil (Δ j)) (fun _ => rfl) hdExts
    (bigNatLitsOk_nil_of_firstOrder hdExts)
    (by rw [LcModule.stripExts_nil]; exact hmFind) hTail
    (by rw [LcModule.stripExts_nil] at hdExts
        rw [lowerDecl_congr_bigNat env m.decls d hdExts]; exact hlow)
    hstep (by rw [liftDeclSpecWithLits_nil]; exact hspec) ha hr

/-- `liftSpec` specialization of `lowerDecl_of_body_sim` when `d.params.length ≤ regArgs` (`5`). -/
public theorem lowerDecl_liftSpec_of_body_sim {m : LcModule} {env : LEnv} {d : LcDecl}
    {fn : Frontend.C0.TFlatFn}
    {Δ : HEnv} {Γ : Env} {S : HSpec}
    (hsim : HCodeSim m env) (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ)
    (hdFrag : d.body.inFirstOrder m.decls [] = true)
    (hnotTail : hasSelfTail d.name d.params.length d.body = false)
    (hlen : d.params.length ≤ regArgs)
    (hlow : lowerDecl env d = .ok fn)
    (hS : ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as → S as σ Q' X' →
      HWp Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hspec : liftSpec S ((d.params.map (·.ty.toTTy)).take regArgs) d.retTy.toTTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs := (lowerDecl_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDecl_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X :=
  lowerDecl_of_body_sim hsim hΓ hret hdFrag hnotTail hlow hS
    ((liftDeclSpec_iff_liftSpec_of_le S d.params d.retTy hlen xs mem Q X).mpr hspec) ha hr

/-- `liftSpec` specialization of `lowerDecl_loop_of_body_sim` when `d.params.length ≤ regArgs`. -/
public theorem lowerDecl_loop_liftSpec_of_body_sim {m : LcModule} {env : LEnv} {d : LcDecl}
    {fn : Frontend.C0.TFlatFn}
    {Δ : Nat → HEnv} {Γ : Env} {k : Nat}
    (hsim : HCodeSim m env) (hrt : Env.le rtCoreCallEnv Γ)
    (hΓ : ∀ j < k, HCallEnvOk m (Δ j) Γ) (hret : ∀ j < k, HEnv.RetTyped m (Δ j))
    (hdFrag : d.body.inFirstOrder m.decls [] = true)
    (hmFind : m.decls.find? (·.name == d.name) = some d)
    (hTail : hasSelfTail d.name d.params.length d.body = true)
    (hlen : d.params.length ≤ regArgs)
    (hlow : lowerDecl env d = .ok fn)
    (hstep : ∀ j ≤ k, ∀ rt as σ Q' X', HInv rt σ → paramsMatch d.params as →
      Δ j d.name as σ Q' X' →
      HWp (match j with | 0 => HEnv.bot | j' + 1 => Δ j')
        rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q' X' d.body σ)
    {xs : Tup Val (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)}
    {mem : Mem 64} {Q : Post [d.retTy.toTTy]} {X : XPost}
    (hspec : liftSpec (Δ k d.name) ((d.params.map (·.ty.toTTy)).take regArgs)
      d.retTy.toTTy xs mem Q X)
    (ha : fn.toFn.as = i64 :: (d.params.map (·.ty.toTTy)).take regArgs := (lowerDecl_sig hlow).2.1)
    (hr : fn.toFn.rs = [d.retTy.toTTy] := (lowerDecl_sig hlow).2.2) :
    Func.wp Γ fn.toFn.body (ha.symm ▸ xs) mem (hr.symm ▸ Q) X :=
  lowerDecl_loop_of_body_sim hsim hrt hΓ hret hdFrag hmFind hTail hlow hstep
    ((liftDeclSpec_iff_liftSpec_of_le (Δ k d.name) d.params d.retTy hlen xs mem Q X).mpr hspec)
    ha hr

end LeanQbe.T.LeanLCNF.Sem
