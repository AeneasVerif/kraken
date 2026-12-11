/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.EncodeSoundBase
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas
import Init.Data.BitVec.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Soundness of the goal encoder (`Sundance/Tactic/EncodeSound.lean`)

Completes quantifier-body evaluation and proves `encode_model`, `encode_sound`,
`encode_sound_of_nil`, and `lowerUflia_holds` on top of `EncodeSoundBase`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Sundance.Ref LeanQbe.T.Examples.Sundance.Spec
  LeanQbe.T.Examples.Cpc.SmtLib2

@[expose] public section

variable {dts : List DtSpec}

/-! ## Bound-variable and `forall` nodes -/

private theorem Seg.append_split {α : Type} {pool : Array α} :
    ∀ {off : Nat} (l₁ l₂ : List α), Seg pool off (l₁ ++ l₂) →
      Seg pool off l₁ ∧ Seg pool (off + l₁.length) l₂
  | _, [], _, h => ⟨trivial, by simpa using h⟩
  | _, _ :: l₁, l₂, ⟨h1, h2⟩ => by
    obtain ⟨a, b⟩ := Seg.append_split l₁ l₂ h2
    exact ⟨⟨h1, a⟩, by simpa [Nat.add_assoc, Nat.add_comm 1] using b⟩

/-- Node `x` of `F` is a reference to the bound-variable symbol `m` of sort `s`. -/
def QVarNode (ds : List Nat) (F : EncState) (x m : Nat) (s : Srt) : Prop :=
  F.nodes[x]? = some (mkNodeRec .symRef .symRef m 0 s F.nU F.bvs) ∧
    (∃ r, F.syms[m]? = some ⟨.bvar, ⟨[], s⟩, r⟩) ∧
    s.dtOk ds = true

private theorem ev_varRef {c : Ctx} {F : EncState} (hF : F.Small) (hi : F.Inv)
    (ρ : VarEnv (encModel c F dts)) {x m : Nat} {s : Srt}
    (h : QVarNode (dts.map (·.slot)) F x m s) :
    evalDagNode (F.dag dts) (encModel c F dts) ρ x = some ⟨s.toSmt, ρ m s.toSmt⟩ := by
  obtain ⟨hk, ⟨r, he⟩, hsd⟩ := h
  obtain ⟨hdecl, off, hrec, -⟩ := hi.syms m _ he
  have hm : m < 2 ^ 32 := by
    have := lt_of_getElem? he; have := hF.syms; unfold sizeBound at this; omega
  have hs : Srt.DeclOk F.nU F.bvs s := FnSig.declOk_ret hdecl
  have hsym : (F.dag dts).syms[m]? = some (SymEntry.wireRec dts ⟨.bvar, ⟨[], s⟩, r⟩) := by
    simp [dag_syms_getElem?, he]
  dsimp only at hrec
  conv => lhs; unfold evalDagNode
  simp only [EncState.dag] at hk hsym ⊢
  simp only [hk, mkNodeRec, NodeOp.ofUInt16?_toUInt16, toNat_ofNat32 (Srt.sid_lt hs hF.tab),
    resolveSort_mkSorts hs hF.tab hsd, toNat_ofNat32 hm, hsym]
  simp only [SymEntry.wireRec, hrec, symKind, List.length_nil]
  simp only [show (NodeOp.symRef != NodeOp.symRef) = false by decide,
    show (UInt32.ofNat 0 != (0 : UInt32)) = false by decide, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    show (SymKind.varSym == SymKind.varSym) = true by decide]

/-- The bound-variable nodes `xs` (symbols `ms`, sorts `ss`) decode from their pool segment. -/
private theorem decodeBinderVars_vars {F : EncState} (hF : F.Small) (hi : F.Inv) :
    ∀ (xs ms : List Nat) (ss : List Srt) (off : Nat),
      xs.length = ms.length → ms.length = ss.length →
      (∀ (i x m : Nat) (s : Srt), xs[i]? = some x → ms[i]? = some m → ss[i]? = some s →
        QVarNode (dts.map (·.slot)) F x m s) →
      Seg F.pool off (xs.map UInt32.ofNat) →
      decodeBinderVars (F.dag dts) off xs.length = some ((ms.zip ss).map fun p => (p.1, p.2.toSmt))
  | [], [], [], _, _, _, _, _ => rfl
  | x :: xs, m :: ms, s :: ss, off, h1, h2, hv, ⟨hp, hseg⟩ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    obtain ⟨hk, ⟨r, he⟩, hsd⟩ := hv 0 x m s rfl rfl rfl
    obtain ⟨hdecl, off', hrec, -⟩ := hi.syms m _ he
    dsimp only at hrec
    have hm : m < 2 ^ 32 := by
      have := lt_of_getElem? he; have := hF.syms; unfold sizeBound at this; omega
    have hx : x < 2 ^ 32 := node_lt32 hF hk
    have hs : Srt.DeclOk F.nU F.bvs s := FnSig.declOk_ret hdecl
    have ih := decodeBinderVars_vars hF hi xs ms ss (off + 1) h1 h2
      (fun i x m s hx hm hs => hv (i + 1) x m s hx hm hs) hseg
    have hsym : (F.dag dts).syms[m]? = some (SymEntry.wireRec dts ⟨.bvar, ⟨[], s⟩, r⟩) := by
      simp [dag_syms_getElem?, he]
    have hp' : (F.dag dts).pool[off]? = some (UInt32.ofNat x) := hp
    have hk' : (F.dag dts).nodes[x]? = some (mkNodeRec .symRef .symRef m 0 s F.nU F.bvs) := hk
    have hsorts : (F.dag dts).sorts = mkSorts F.nU F.bvs (dts.map (·.slot)) := rfl
    rw [List.length_cons, decodeBinderVars]
    simp only [hp', Option.bind_eq_bind, Option.bind_some, toNat_ofNat32 hx, hk', mkNodeRec,
      NodeOp.ofUInt16?_toUInt16, toNat_ofNat32 hm, hsym, hsorts, ih]
    simp only [SymEntry.wireRec, hrec, symKind, List.length_nil,
      toNat_ofNat32 (Srt.sid_lt hs hF.tab), resolveSort_mkSorts hs hF.tab hsd]
    simp only [show (ArityCode.symRef != ArityCode.symRef) = false by decide,
      show (some NodeOp.symRef != some NodeOp.symRef) = false by decide,
      show (SymKind.varSym != SymKind.varSym) = false by decide]
    simp
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | _, [], _ :: _, _, _, h, _, _ | _, _ :: _, [], _, _, h, _, _ => by simp at h

/-- Unfolding of `evalDagNode` on a `forall` node over the bound-variable nodes `xs`. -/
private theorem ev_forall {c : Ctx} {F : EncState} (hF : F.Small) (hi : F.Inv)
    (ρ : VarEnv (encModel c F dts)) {k off b : Nat} {xs ms : List Nat} {ss : List Srt}
    (hk : F.nodes[k]? = some (mkNodeRec .forallOp .pooled off (xs ++ [b]).length .bool F.nU F.bvs))
    (hseg : Seg F.pool off ((xs ++ [b]).map UInt32.ofNat)) (hne : xs ≠ []) (hb : b < k)
    (h1 : xs.length = ms.length) (h2 : ms.length = ss.length)
    (hv : ∀ (i x m : Nat) (s : Srt), xs[i]? = some x → ms[i]? = some m → ss[i]? = some s →
      QVarNode (dts.map (·.slot)) F x m s) :
    evalDagNode (F.dag dts) (encModel c F dts) ρ k = some ⟨.bool, evalForall (encModel c F dts)
      ((ms.zip ss).map fun p => (p.1, p.2.toSmt))
      (fun ρ' => ∃ p : Prop,
        evalDagNode (F.dag dts) (encModel c F dts) ρ' b = some ⟨.bool, p⟩ ∧ p) ρ⟩ := by
  have hk32 := node_lt32 hF hk
  have hb' := hseg.bound
  simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_map,
    List.length_cons, List.length_nil] at hb'
  rcases hb' with hb' | hb'
  · simp at hb'
  have hp := hF.pool
  unfold sizeBound at hp
  have hlen : (xs ++ [b]).length = xs.length + 1 := by simp
  have hx0 : 1 ≤ xs.length := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons => simp
  rw [List.map_append] at hseg
  obtain ⟨hsegx, hsegb⟩ := Seg.append_split _ _ hseg
  simp only [List.map_cons, List.map_nil, List.length_map] at hsegb
  have hbody : F.pool[off + xs.length]? = some (UInt32.ofNat b) := hsegb.1
  have hb32 : b < 2 ^ 32 := by omega
  have hdec := decodeBinderVars_vars hF hi xs ms ss off h1 h2 hv hsegx
  have hk' : (F.dag dts).nodes[k]? =
      some (mkNodeRec .forallOp .pooled off (xs ++ [b]).length .bool F.nU F.bvs) := hk
  have hpool : (F.dag dts).pool = F.pool := rfl
  have hsorts : (F.dag dts).sorts = mkSorts F.nU F.bvs (dts.map (·.slot)) := rfl
  have hbool := declOk_bool F.nU F.bvs
  conv => lhs; unfold evalDagNode
  simp only [hk', mkNodeRec, NodeOp.ofUInt16?_toUInt16, hsorts,
    toNat_ofNat32 (Srt.sid_lt hbool hF.tab), resolveSort_mkSorts hbool hF.tab rfl,
    toNat_ofNat32 (show off < 2 ^ 32 by omega), hlen,
    toNat_ofNat32 (show xs.length + 1 < 2 ^ 32 by omega), hpool]
  have e1 : off + (xs.length + 1) ≤ F.pool.size := by omega
  have e2 : 2 ≤ xs.length + 1 := by omega
  simp only [e1, e2, ↓reduceIte, Nat.add_sub_cancel, hbody, Option.getD_some, toNat_ofNat32 hb32,
    hb, ↓reduceDIte, hdec]
  have hb2 : (Srt.bool.toSmt == SmtSort.bool) = true := beq_self_eq_true _
  simp only [hb2, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
  congr 1
  funext ρ'
  apply propext
  rcases evalDagNode (F.dag dts) (encModel c F dts) ρ' b with _ | ⟨σ, v⟩
  · simp
  · cases σ <;> simp
    exact ⟨fun h => ⟨v, Iff.rfl, h⟩, fun ⟨_, hp, h⟩ => hp.mpr h⟩

/-! ## Encoder steps of the quantifier pass -/

/-- Node `x` of every final state extending `st` evaluates to symbol `m` applied to `ids`. -/
def QAppNode (st : EncState) (x m : Nat) (ids : List Nat) (s : Srt) : Prop :=
  ∀ (c : Ctx) (F : EncState), st.Le F → F.Inv → F.Small → ∀ e, F.syms[m]? = some e →
    e.src ≠ .bvar → e.sig.dtOk (dts.map (·.slot)) = true → e.sig.args.length = ids.length →
    e.sig.ret = s →
    ∀ ρ, evalDagNode (F.dag dts) (encModel c F dts) ρ x =
      evalSymApply (encModel c F dts) m
        (ids.map fun y => evalDagNode (F.dag dts) (encModel c F dts) ρ y)

private theorem pushSymApp_spec {st st' : EncState} {m : Nat} {ids : List Nat} {s : Srt}
    (hi : st.Inv)
    (hids : ∀ y ∈ ids, y < st.nodes.size) (hs : Srt.DeclOk st.nU st.bvs s) (hm : m < 2 ^ 32)
    (h : st.pushSymApp m ids s = some st') :
    st'.Inv ∧ st.Le st' ∧ st'.syms = st.syms ∧ st'.nodes.size = st.nodes.size + 1 ∧
      st'.nU = st.nU ∧ st'.bvs = st.bvs ∧ QAppNode (dts := dts) st' st.nodes.size m ids s := by
  cases ids with
  | nil =>
    obtain ⟨i1, l, hsy, hnode, hsz, -, hu, hbv, -, -⟩ := push_spec hi h
    refine ⟨i1, l, hsy, hsz, hu, hbv, fun c F hF hiF hsF e he hk hd hl hr ρ => ?_⟩
    have hk' : F.nodes[st.nodes.size]? = some (mkNodeRec .symRef .symRef m 0 s F.nU F.bvs) := by
      rw [← (l.trans hF).nU, ← (l.trans hF).bvs]; exact getElem?_of_prefix hF.nodes hnode
    rw [ev_symRef hsF hiF ρ hk' he (List.eq_nil_of_length_eq_zero hl) hr hd hk]
    rfl
  | cons y ys =>
    obtain ⟨i1, l, hsy, hnode, hseg, hsz, hu, hbv, -, -⟩ := pushApp_spec hi h
    refine ⟨i1, l, hsy, hsz, hu, hbv, fun c F hF hiF hsF e he hk hd hl hr ρ => ?_⟩
    have hle := l.trans hF
    have hk' : F.nodes[st.nodes.size]? = some (mkNodeRec .symApp .symApp st.pool.size
        ((y :: ys).length + 1) s F.nU F.bvs) := by
      rw [← hle.nU, ← hle.bvs]; exact getElem?_of_prefix hF.nodes hnode
    rw [ev_symApp hsF ρ hk' (Seg.mono hF.pool hseg) hids (by rw [← hle.nU, ← hle.bvs]; exact hs)
      (hr ▸ FnSig.dtOk_ret hd) hm]

/-- The bound-variable nodes `venv` (with sorts) of `st` refer to the symbols `ms`. -/
def QVarList (ds : List Nat) (st : EncState) (venv : List (Nat × Srt)) (ms : List Nat) : Prop :=
  venv.length = ms.length ∧
    ∀ (i : Nat) (p : Nat × Srt) (m : Nat), venv[i]? = some p → ms[i]? = some m →
      QVarNode ds st p.1 m p.2

private theorem QVarNode.mono {st st' : EncState} {x m : Nat} {s : Srt}
    (h : QVarNode (dts.map (·.slot)) st x m s)
    (hl : st.Le st') : QVarNode (dts.map (·.slot)) st' x m s := by
  obtain ⟨hk, ⟨r, he⟩, hsd⟩ := h
  exact ⟨by rw [← hl.nU, ← hl.bvs]; exact getElem?_of_prefix hl.nodes hk, ⟨r,
    getElem?_of_prefix hl.syms he⟩, hsd⟩

private theorem QVarList.mono {st st' : EncState} {venv : List (Nat × Srt)} {ms : List Nat}
    (h : QVarList (dts.map (·.slot)) st venv ms) (hl : st.Le st') :
    QVarList (dts.map (·.slot)) st' venv ms :=
  ⟨h.1, fun i p m hp hm => (h.2 i p m hp hm).mono hl⟩

private theorem QVarList.append {st : EncState} {v₁ v₂ : List (Nat × Srt)} {m₁ m₂ : List Nat}
    (h₁ : QVarList (dts.map (·.slot)) st v₁ m₁) (h₂ : QVarList (dts.map (·.slot)) st v₂ m₂) :
    QVarList (dts.map (·.slot)) st (v₁ ++ v₂) (m₁ ++ m₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun i p m hp hm => ?_⟩
  rcases Nat.lt_or_ge i v₁.length with hi | hi
  · rw [List.getElem?_append_left hi] at hp
    rw [List.getElem?_append_left (by rw [← h₁.1]; exact hi)] at hm
    exact h₁.2 i p m hp hm
  · rw [List.getElem?_append_right hi] at hp
    rw [List.getElem?_append_right (by rw [← h₁.1]; exact hi), ← h₁.1] at hm
    exact h₂.2 _ p m hp hm

/-- Under `ρ` bound at the symbols `ms` to sorted values `ys`, the variable nodes evaluate to
`ys`. -/
private theorem QVarList.envRel {c : Ctx} {F : EncState} (hF : F.Small) (hi : F.Inv)
    (ρ : VarEnv (encModel c F dts)) {venv : List (Nat × Srt)} {ms : List Nat}
    (h : QVarList (dts.map (·.slot)) F venv ms) (hnd : ms.Nodup) {ys : List (SVal c.sorts.U)}
    (hys : ys.map (·.1) = venv.map (·.2)) :
    QEnvRel c F (qBindVals c F ρ ms ys) ys venv := by
  suffices ∀ (j : Nat) (ys' : List (SVal c.sorts.U)) (venv' : List (Nat × Srt)),
      ys.drop j = ys' → venv.drop j = venv' →
      QEnvRel c F (qBindVals c F ρ ms ys) ys' venv' by
    simpa using this 0 ys venv rfl rfl
  intro j ys' venv' hy hv
  induction ys' generalizing j venv' with
  | nil =>
    cases venv' with
    | nil => trivial
    | cons p venv' =>
      have : (ys.map (·.1)).length = (venv.map (·.2)).length := by rw [hys]
      simp only [List.length_map] at this
      have h1 := congrArg List.length hy; have h2 := congrArg List.length hv
      simp at h1 h2; omega
  | cons y ys' ih =>
    cases venv' with
    | nil =>
      have : (ys.map (·.1)).length = (venv.map (·.2)).length := by rw [hys]
      simp only [List.length_map] at this
      have h1 := congrArg List.length hy; have h2 := congrArg List.length hv
      simp at h1 h2; omega
    | cons p venv' =>
      have hyj : ys[j]? = some y := by rw [← List.head?_drop, hy]; rfl
      have hpj : venv[j]? = some p := by rw [← List.head?_drop, hv]; rfl
      have hsrt : y.1 = p.2 := by
        have := congrArg (·[j]?) hys
        simp only [List.getElem?_map, hyj, hpj, Option.map_some, Option.some.injEq] at this
        exact this
      obtain ⟨m, hm⟩ : ∃ m, ms[j]? = some m := by
        have hl : j < ms.length := by rw [← h.1]; exact (List.getElem?_eq_some_iff.mp hpj).1
        exact ⟨ms[j], List.getElem?_eq_getElem hl⟩
      obtain ⟨s', v⟩ := y
      obtain ⟨x, s⟩ := p
      dsimp only at hsrt
      subst hsrt
      refine ⟨⟨v, rfl, ?_⟩, ih (j + 1) venv' ?_ ?_⟩
      · rw [Ev, ev_varRef hF hi _ (h.2 j _ m hpj hm), bindVals_get ρ ms ys hnd hm hyj]
        rfl
      · rw [← List.drop_drop, hy]; rfl
      · rw [← List.drop_drop, hv]; rfl

private theorem foldr_need_le {nU : Nat} :
    ∀ (l : List Srt) (r : Nat), r ≤ nU → (∀ s ∈ l, s.need ≤ nU) →
    l.foldr (fun s n => max s.need n) r ≤ nU
  | [], _, h, _ => h
  | s :: l, r, h, hl => by
    simp only [List.foldr_cons]
    have := foldr_need_le l r h (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have := hl s (List.mem_cons_self ..)
    omega

theorem FnSig.declOk_of {nU : Nat} {bvs : List Nat} {ts : List Srt} {r : Srt}
    (hts : ∀ t ∈ ts, Srt.DeclOk nU bvs t) (hr : Srt.DeclOk nU bvs r) :
    FnSig.DeclOk nU bvs ⟨ts, r⟩ :=
  ⟨foldr_need_le ts _ hr.1 fun t ht => (hts t ht).1, by
    simp only [FnSig.bvOk, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hr.2, fun t ht => (hts t ht).2⟩⟩

private theorem addVars_spec : ∀ (ss : List Srt) (st st' : EncState) (vs : List (Nat × Srt)),
    st.Inv → (∀ s ∈ ss, Srt.DeclOk st.nU st.bvs s) → (∀ s ∈ ss, s.dtOk (dts.map (·.slot)) = true) →
    st.addVars ss = some (st', vs) →
    st'.Inv ∧ st.Le st' ∧ vs.map (·.2) = ss ∧ (∀ p ∈ vs, p.1 < st'.nodes.size) ∧
      ∃ ms, QVarList (dts.map (·.slot)) st' vs ms ∧ ms.Nodup ∧
        ∀ m ∈ ms, st.syms.size ≤ m ∧ m < st'.syms.size
  | [], st, st', vs, hi, _, _, h => by
    simp only [EncState.addVars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hi, .refl _, rfl, by simp, [], ⟨rfl, by simp⟩, List.nodup_nil, by simp⟩
  | s :: ss, st, st', vs, hi, hd, hdt, h => by
    simp only [EncState.addVars] at h
    split at h
    · rename_i st₁ h₁
      split at h
      · rename_i st₂ h₂
        split at h
        · rename_i st₃ vs₃ h₃
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hds := hd s (List.mem_cons_self ..)
          obtain ⟨i1, l1, hn1, hu1, hb1, -, -, hsz1, r, hr⟩ :=
            addSym_spec hi (FnSig.declOk_of (by simp) hds) h₁
          obtain ⟨i2, l2, hsy2, hnode2, hsz2, -, hu2, hb2, -, -⟩ := push_spec i1 h₂
          obtain ⟨i3, l3, hv3, hx3, ms, hvl, hnd, hms⟩ := addVars_spec ss st₂ st₃ vs₃ i2
            (fun t ht => by rw [hu2, hu1, hb2, hb1]; exact hd t (List.mem_cons_of_mem _ ht))
            (fun t ht => hdt t (List.mem_cons_of_mem _ ht)) h₃
          have hns : st.nSyms = st.syms.size := by rw [hi.nSyms, EncState.size_syms]
          have hnn : st₁.nNodes = st.nodes.size := by rw [i1.nNodes, ← EncState.size_nodes, hn1]
          have hle := l1.trans (l2.trans l3)
          refine ⟨i3, hle, by simp [hv3], ?_, st.syms.size :: ms, ⟨by simp [hvl.1], ?_⟩, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · have := size_le l3.nodes; dsimp only; rw [hnn]; rw [hn1] at hsz2; omega
            · exact hx3 p hp
          · intro i p m hp hm
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hm
              subst hp hm
              refine QVarNode.mono ⟨?_, ⟨r, ?_⟩, hdt _ (List.mem_cons_self ..)⟩ l3
              · rw [hnn, hu2, hu1, hb2, hb1, ← hns, ← hn1]; exact hnode2
              · rw [hsy2]; exact hr
            | succ i =>
              simp only [List.getElem?_cons_succ] at hp hm
              exact hvl.2 i p m hp hm
          · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
            have := (hms _ hm).1
            rw [hsy2, hsz1] at this
            omega
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm
            · have := size_le l3.syms; rw [hsy2, hsz1] at this; omega
            · have := hms m hm; rw [hsy2, hsz1] at this; omega
        · cases h
      · cases h
    · cases h

private theorem QAppNode.mono {st st' : EncState} {x m : Nat} {ids : List Nat} {s : Srt}
    (h : QAppNode (dts := dts) st x m ids s) (hl : st.Le st') :
    QAppNode (dts := dts) st' x m ids s :=
  fun c F hF => h c F (hl.trans hF)

/-- Value of an application node of a symbol standing for `src`. -/
private theorem ev_app {c : Ctx} {st F : EncState} (hF : F.Small) (hi : F.Inv) (hle : st.Le F)
    {x m : Nat} {ids : List Nat} {ts : List Srt} {s : Srt} {src : SymSrc} {r : SymRec}
    (happ : QAppNode (dts := dts) st x m ids s) (he : F.syms[m]? = some ⟨src, ⟨ts, s⟩, r⟩)
    (hk : src ≠ .bvar) (hd : FnSig.dtOk (dts.map (·.slot)) ⟨ts, s⟩ = true)
    (hl : ts.length = ids.length) (ρ : VarEnv (encModel c F dts))
    {X : (encModel c F dts).Args (ts.map Srt.toSmt)}
    (hx : buildArgsVal? (ts.map Srt.toSmt)
      (ids.map fun y => evalDagNode (F.dag dts) (encModel c F dts) ρ y) = some X) :
    evalDagNode (F.dag dts) (encModel c F dts) ρ x =
      some ⟨s.toSmt, FunVal.apply (FnSig.up ts s (c.srcVal src ⟨ts, s⟩)) X⟩ := by
  rw [happ c F hle hi hF _ he hk hd hl rfl ρ]
  obtain ⟨hm, hG, hv⟩ := encModel_sym (c := c) hF hi he hd
  exact evalSymApply_of _ hm hG _ hv hx

private theorem addSkolems_spec (funs : List FnSig) (all : Bool) (ss : List Srt) (b : QTerm)
    (ts : List Srt) (xs : List Nat) (hts : ts.length = xs.length) :
    ∀ (rs : List Srt) (i : Nat) (st st' : EncState) (sks : List (Nat × Srt)), st.Inv →
      (∀ t ∈ ts, Srt.DeclOk st.nU st.bvs t) → (∀ s ∈ rs, Srt.DeclOk st.nU st.bvs s) →
      (∀ x ∈ xs, x < st.nodes.size) →
      st.addSkolems funs all ss b ts xs i rs = some (st', sks) →
      st'.Inv ∧ st.Le st' ∧ sks.map (·.2) = rs ∧ (∀ p ∈ sks, p.1 < st'.nodes.size) ∧
        ∀ (j : Nat) (p : Nat × Srt), sks[j]? = some p → ∃ m r,
          st'.syms[m]? = some ⟨.sk funs all ss b (i + j), ⟨ts, p.2⟩, r⟩ ∧
            QAppNode (dts := dts) st' p.1 m xs p.2
  | [], i, st, st', sks, hi, _, _, _, h => by
    simp only [EncState.addSkolems, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hi, .refl _, rfl, by simp, by simp⟩
  | s :: rs, i, st, st', sks, hi, hdt, hds, hxs, h => by
    simp only [EncState.addSkolems] at h
    split at h
    · rename_i st₁ h₁
      split at h
      · rename_i st₂ h₂
        split at h
        · rename_i st₃ sks₃ h₃
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hds0 := hds s (List.mem_cons_self ..)
          obtain ⟨i1, l1, hn1, hu1, hb1, -, -, hsz1, r, hr⟩ :=
            addSym_spec hi (FnSig.declOk_of hdt hds0) h₁
          have hns : st.nSyms = st.syms.size := by rw [hi.nSyms, EncState.size_syms]
          have hm32 : st.nSyms < 2 ^ 32 := by
            have := i1.symsB; rw [i1.nSyms, ← EncState.size_syms, hsz1] at this
            unfold sizeBound at this; omega
          obtain ⟨i2, l2, hsy2, hsz2, hu2, hb2, happ⟩ := pushSymApp_spec i1
            (fun x hx => by rw [hn1]; exact hxs x hx) (by rw [hu1, hb1]; exact hds0) hm32 h₂
          obtain ⟨i3, l3, hv3, hx3, he3⟩ := addSkolems_spec funs all ss b ts xs hts rs (i + 1) st₂
            st₃ sks₃ i2 (fun t ht => by rw [hu2, hu1, hb2, hb1]; exact hdt t ht)
            (fun t ht => by rw [hu2, hu1, hb2, hb1]; exact hds t (List.mem_cons_of_mem _ ht))
            (fun x hx => by rw [hsz2, hn1]; have := hxs x hx; omega) h₃
          have hnn : st₁.nNodes = st₁.nodes.size := by rw [i1.nNodes, ← EncState.size_nodes]
          refine ⟨i3, l1.trans (l2.trans l3), by simp [hv3], ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · have := size_le l3.nodes; dsimp only; rw [hnn]; omega
            · exact hx3 p hp
          · intro j p hp
            cases j with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
              subst hp
              refine ⟨st.nSyms, r, ?_, ?_⟩
              · rw [hns]; exact getElem?_of_prefix l3.syms (by rw [hsy2]; exact hr)
              · rw [hnn]; exact happ.mono l3
            | succ j =>
              simp only [List.getElem?_cons_succ] at hp
              obtain ⟨m, r', h1, h2⟩ := he3 j p hp
              exact ⟨m, r', by rw [show i + (j + 1) = i + 1 + j by omega]; exact h1, h2⟩
        · cases h
      · cases h
    · cases h

/-- A `forall` over the variable nodes `xs` (symbols `ms`) of the clause `c₁` is a true assertion
if the clause holds under every binding of the variables. -/
private theorem forallOver_spec {st st' : EncState} {xs : List (Nat × Srt)} {ms : List Nat}
    {c₁ a : Nat}
    (hi : st.Inv) (hvl : QVarList (dts.map (·.slot)) st xs ms) (hc₁ : c₁ < st.nodes.size)
    (hx : ∀ p ∈ xs, p.1 < st.nodes.size)
    (h : st.forallOver (xs.map (·.1)) c₁ = some (st', a)) :
    st'.Inv ∧ st.Le st' ∧ a < st'.nodes.size ∧
      ∀ (c : Ctx) (F : EncState), st'.Le F → F.Inv → F.Small → ms.Nodup →
        (∀ ys : List (SVal c.sorts.U), ys.map (·.1) = xs.map (·.2) →
          ∃ P : Prop, P ∧
            Ev c F (qBindVals c F (defaultVarEnv (encModel c F dts)) ms ys) c₁ .bool P) →
        QAsserted (dts := dts) c F a := by
  cases hxs : xs with
  | nil =>
    subst hxs
    simp only [List.map_nil, EncState.forallOver, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hms : ms = [] := List.eq_nil_of_length_eq_zero hvl.1.symm
    subst hms
    refine ⟨hi, .refl _, hc₁, fun c F hF hiF hsF _ hall => ?_⟩
    obtain ⟨P, hP, hev⟩ := hall [] rfl
    exact ⟨Nat.lt_of_lt_of_le hc₁ (size_le hF.nodes), P, hP, hev⟩
  | cons p xs' =>
    rw [← hxs]
    have hne : xs.map (·.1) ≠ [] := by simp [hxs]
    simp only [EncState.forallOver] at h
    split at h
    · rename_i heq; exact absurd heq hne
    · split at h
      · obtain ⟨st₁, h₁, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨i1, l1, -, hnode, hseg, hsz, hu, hb, -, -⟩ := pushPooled_spec hi h₁
        have hnn : st.nNodes = st.nodes.size := by rw [hi.nNodes, ← EncState.size_nodes]
        rw [hnn]
        refine ⟨i1, l1, by omega, fun c F hF hiF hsF hnd hall => ?_⟩
        have hle := l1.trans hF
        have hk : F.nodes[st.nodes.size]? = some (mkNodeRec .forallOp .pooled st.pool.size
            (xs.map (·.1) ++ [c₁]).length .bool F.nU F.bvs) := by
          rw [← hle.nU, ← hle.bvs]; exact getElem?_of_prefix hF.nodes hnode
        have hlen : (xs.map (·.1)).length = ms.length := by simp [hvl.1]
        have hv : ∀ (i x m : Nat) (s : Srt), (xs.map (·.1))[i]? = some x → ms[i]? = some m →
            (xs.map (·.2))[i]? = some s → QVarNode (dts.map (·.slot)) F x m s := by
          intro i x m s hx' hm hs'
          simp only [List.getElem?_map] at hx' hs'
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hx'
          obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hs'
          rw [hq] at hq'; cases hq'
          exact (hvl.2 i q m hq hm).mono hle
        have hev := ev_forall (c := c) hsF hiF (defaultVarEnv (encModel c F dts)) hk
          (Seg.mono hF.pool hseg) hne
          (by have := size_le l1.nodes; omega) hlen (by simp [hvl.1]) hv
        refine ⟨by have := size_le hF.nodes; omega, _, ?_, hev⟩
        refine (evalForall_iff (c := c) (F := F)
          (fun ρ' => ∃ p : Prop,
            evalDagNode (F.dag dts) (encModel c F dts) ρ' c₁ = some ⟨.bool, p⟩ ∧ p)
          ms (xs.map (·.2)) (defaultVarEnv (encModel c F dts))
          (by simp [hvl.1])).mpr fun ys hys => ?_
        obtain ⟨P, hP, hP'⟩ := hall ys hys
        exact ⟨P, hP', hP⟩
      · cases h

/-! ## Encoding quantifier bodies -/

/-- The bound-variable nodes `venv` exist in `st` and have declared sorts. -/
def QVOk (ds : List Nat) (st : EncState) (venv : List (Nat × Srt)) : Prop :=
  ∀ p ∈ venv, p.1 < st.nodes.size ∧ Srt.DeclOk st.nU st.bvs p.2 ∧
    p.2.dtOk ds = true

private theorem QVOk.mono {st st' : EncState} {venv : List (Nat × Srt)}
    (h : QVOk (dts.map (·.slot)) st venv)
    (hl : st.Le st') : QVOk (dts.map (·.slot)) st' venv := fun p hp =>
  ⟨Nat.lt_of_lt_of_le (h p hp).1 (size_le hl.nodes), by rw [← hl.nU, ← hl.bvs]; exact (h p hp).2.1,
    (h p hp).2.2⟩

private theorem PInv.mono {g : Goal} {L n : Nat} {st st' : EncState} (h : PInv g L n st)
    (hl : st.Le st') (hi : st'.Inv) : PInv g L n st' :=
  ⟨hi, h.k2, Nat.le_trans h.size (size_le hl.nodes), hl.nU.symm.trans h.nU,
    hl.bvs.symm.trans h.bvs, h.bvSrt,
    fun f sig hf => (h.funs f sig hf).imp fun _ hr => getElem?_of_prefix hl.syms hr, h.funBv,
    h.dtFun, h.dtSrt⟩

private theorem PInv.declOk {g : Goal} {L n : Nat} {st : EncState} (h : PInv g L n st) (k : Nat) :
    Srt.DeclOk st.nU st.bvs (g.srts.get k) :=
  ⟨by rw [h.nU]; exact g.need_srt k, by rw [h.bvs]; exact srtsBvOk_get h.bvSrt k⟩

private theorem PInv.funDecl {g : Goal} {L n : Nat} {st : EncState} (h : PInv g L n st) {f : Nat}
    {sig : FnSig} (hf : g.funs[f]? = some sig) : FnSig.DeclOk st.nU st.bvs sig :=
  ⟨by rw [h.nU]; exact g.need_fun (List.mem_of_getElem? hf),
    by rw [h.bvs]; exact h.funBv sig (List.mem_of_getElem? hf)⟩

/-- Encoding a body term went from `σ` to `σ'` and produced node `x` of sort `s` with value
`V env` under bound-variable values `env` of the nodes `venv`. -/
structure QRes (c : Ctx) (g : Goal) (L n : Nat) (venv : List (Nat × Srt)) (σ σ' : QSt)
    (x : Nat) (s : Srt) (V : List (SVal c.sorts.U) → s.carrier c.sorts.U) : Prop where
  pinv : PInv g L n σ'.1
  le : σ.1.Le σ'.1
  lt : x < σ'.1.nodes.size
  decl : Srt.DeclOk σ'.1.nU σ'.1.bvs s
  sem : ∀ F, σ'.1.Le F → F.Inv → F.Small → (∀ a < n, GEv c F g L a) →
    ((∀ y ∈ σ.2, QAsserted (dts := g.dts) c F y) → ∀ y ∈ σ'.2, QAsserted (dts := g.dts) c F y) ∧
    ∀ ρ env, QEnvRel (dts := g.dts) c F ρ env venv → Ev c F ρ x s (V env)

/-- `ea` encodes the term `t` correctly at every state and bound-variable nodes `venv`. -/
def QESpec (c : Ctx) (g : Goal) (L n : Nat) (venv : List (Nat × Srt)) (t : QTerm)
    (ea : QSt → Option (QSt × Nat × Srt)) : Prop :=
  ∀ σ σ' x s, PInv g L n σ.1 → QVOk (g.dts.map (·.slot)) σ.1 venv → ea σ = some (σ', x, s) →
    QRes c g L n venv σ σ' x s fun env => t.eval c g.funs env s

/-- `eb` encodes the body `b` correctly at every polarity and bound-variable nodes. -/
def QBSpec (c : Ctx) (g : Goal) (L n : Nat) (b : QTerm)
    (eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)) : Prop :=
  ∀ pos neg venv, QESpec c g L n venv b (eb pos neg venv)

private theorem QRes.trans_push {c : Ctx} {g : Goal} {L n : Nat} {venv : List (Nat × Srt)}
    {σ σ₁ : QSt} {st₂ : EncState} {x : Nat} {s : Srt}
    {V : List (SVal c.sorts.U) → s.carrier c.sorts.U}
    {r : NodeRec} (h : QRes c g L n venv σ σ₁ x s V) (hp : σ₁.1.push r = some st₂) :
    st₂.Inv ∧ σ.1.Le st₂ ∧ PInv g L n st₂ ∧ st₂.nodes[σ₁.1.nodes.size]? = some r ∧
      st₂.nodes.size = σ₁.1.nodes.size + 1 ∧ st₂.nU = σ₁.1.nU ∧ st₂.bvs = σ₁.1.bvs ∧
      σ₁.1.Le st₂ := by
  obtain ⟨i2, l2, -, hn, hsz, -, hu, hb, -, -⟩ := push_spec h.pinv.inv hp
  exact ⟨i2, h.le.trans l2, h.pinv.mono l2 i2, hn, hsz, hu, hb, l2⟩

private theorem qres_un {c : Ctx} {g : Goal} {L n : Nat} {venv : List (Nat × Srt)} {σ σ₁ : QSt}
    {x : Nat} {sa s : Srt} {Va : List (SVal c.sorts.U) → sa.carrier c.sorts.U}
    {T : List (SVal c.sorts.U) → s.carrier c.sorts.U} {op : NodeOp} {st₂ : EncState}
    (h : QRes c g L n venv σ σ₁ x sa Va) (hs : ∀ st : EncState, Srt.DeclOk st.nU st.bvs s)
    (hsd : s.dtOk (g.dts.map (·.slot)) = true) (hp : σ₁.1.push1 op x s = some st₂)
    (hval : ∀ (F : EncState) env, evalUnaryOp (encModel c F g.dts) op s.toSmt 0
      ⟨sa.toSmt, sa.up (Va env)⟩ = some ⟨s.toSmt, s.up (T env)⟩) :
    QRes c g L n venv σ (st₂, σ₁.2) σ₁.1.nNodes s T := by
  obtain ⟨i2, l, hp2, hn, hsz, hu, hb, l2⟩ := h.trans_push hp
  have hnn : σ₁.1.nNodes = σ₁.1.nodes.size := by rw [h.pinv.inv.nNodes, ← EncState.size_nodes]
  refine ⟨hp2, l, by dsimp only; omega, hs _, fun F hF hiF hsF hg => ?_⟩
  obtain ⟨ha, hev⟩ := h.sem F (l2.trans hF) hiF hsF hg
  refine ⟨ha, fun ρ env henv => ?_⟩
  have hk : F.nodes[σ₁.1.nNodes]? = some (mkNodeRec op .inline1 x 0 s F.nU F.bvs) := by
    rw [← hF.nU, ← hF.bvs, hu, hb, hnn]; exact getElem?_of_prefix hF.nodes hn
  rw [Ev, ev_inline1 hsF ρ hk (by rw [hnn]; exact h.lt) (hs F) hsd (hev ρ env henv)]
  exact hval F env

private theorem qres_bin {c : Ctx} {g : Goal} {L n : Nat} {venv : List (Nat × Srt)} {σ σ₁ σ₂ : QSt}
    {a b : Nat} {sa sb s : Srt} {Va : List (SVal c.sorts.U) → sa.carrier c.sorts.U}
    {Vb : List (SVal c.sorts.U) → sb.carrier c.sorts.U}
    {T : List (SVal c.sorts.U) → s.carrier c.sorts.U} {op : NodeOp} {st₃ : EncState}
    (h₁ : QRes c g L n venv σ σ₁ a sa Va) (h₂ : QRes c g L n venv σ₁ σ₂ b sb Vb)
    (hs : ∀ st : EncState, Srt.DeclOk st.nU st.bvs s) (hsd : s.dtOk (g.dts.map (·.slot)) = true)
    (hidx : isIndexedInline2Op op = false) (hp : σ₂.1.push2 op a b s = some st₃)
    (hval : ∀ (F : EncState) env, evalBinaryOp (encModel c F g.dts) op
      ⟨sa.toSmt, sa.up (Va env)⟩ ⟨sb.toSmt, sb.up (Vb env)⟩ = some ⟨s.toSmt, s.up (T env)⟩) :
    QRes c g L n venv σ (st₃, σ₂.2) σ₂.1.nNodes s T := by
  obtain ⟨i3, l, hp3, hn, hsz, hu, hb, l3⟩ := h₂.trans_push hp
  have hnn : σ₂.1.nNodes = σ₂.1.nodes.size := by rw [h₂.pinv.inv.nNodes, ← EncState.size_nodes]
  refine ⟨hp3, h₁.le.trans l, by dsimp only; omega, hs _, fun F hF hiF hsF hg => ?_⟩
  obtain ⟨hb2, hev2⟩ := h₂.sem F (l3.trans hF) hiF hsF hg
  obtain ⟨hb1, hev1⟩ := h₁.sem F (h₂.le.trans (l3.trans hF)) hiF hsF hg
  refine ⟨fun hy => hb2 (hb1 hy), fun ρ env henv => ?_⟩
  have hk : F.nodes[σ₂.1.nNodes]? = some (mkNodeRec op .inline2 a b s F.nU F.bvs) := by
    rw [← hF.nU, ← hF.bvs, hu, hb, hnn]; exact getElem?_of_prefix hF.nodes hn
  have ha : a < σ₂.1.nodes.size := Nat.lt_of_lt_of_le h₁.lt (size_le h₂.le.nodes)
  rw [Ev, ev_inline2 hsF ρ hk (by rw [hnn]; exact ha) (by rw [hnn]; exact h₂.lt) (hs F) hsd
    hidx (hev1 ρ env henv) (hev2 ρ env henv)]
  exact hval F env

private theorem encQBin_spec {c : Ctx} {g : Goal} {L n : Nat} {venv : List (Nat × Srt)} {σ σ' : QSt}
    {op : NodeOp} {sa s s' : Srt} {x : Nat} {ta tb : QTerm}
    {ea eb : QSt → Option (QSt × Nat × Srt)}
    (hea : QESpec c g L n venv ta ea) (heb : QESpec c g L n venv tb eb)
    (hp : PInv g L n σ.1) (hv : QVOk (g.dts.map (·.slot)) σ.1 venv)
    (hs : ∀ st : EncState, Srt.DeclOk st.nU st.bvs s) (hsd : s.dtOk (g.dts.map (·.slot)) = true)
    (hidx : isIndexedInline2Op op = false) {T : List (SVal c.sorts.U) → s.carrier c.sorts.U}
    (hval : ∀ (F : EncState) env, evalBinaryOp (encModel c F g.dts) op
      ⟨sa.toSmt, sa.up (ta.eval c g.funs env sa)⟩ ⟨sa.toSmt, sa.up (tb.eval c g.funs env sa)⟩ =
        some ⟨s.toSmt, s.up (T env)⟩)
    (h : encQBin σ op sa s ea eb = some (σ', x, s')) :
    s' = s ∧ QRes c g L n venv σ σ' x s T := by
  unfold encQBin at h
  split at h
  · rename_i σ₁ a sa' h₁
    split at h
    · rename_i hsa
      subst hsa
      have r₁ := hea σ σ₁ a sa' hp hv h₁
      split at h
      · rename_i σ₂ b sb' h₂
        have r₂ := heb σ₁ σ₂ b sb' r₁.pinv (hv.mono r₁.le) h₂
        split at h
        · rename_i hsb
          subst hsb
          obtain ⟨st₃, h₃, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact ⟨rfl, qres_bin r₁ r₂ hs hsd hidx h₃ hval⟩
        · cases h
      · cases h
    · cases h
  · cases h

private theorem QEnvRel.split {c : Ctx} {F : EncState} {ρ : VarEnv (encModel c F dts)} :
    ∀ {env : List (SVal c.sorts.U)} {v₁ v₂ : List (Nat × Srt)}, QEnvRel c F ρ env (v₁ ++ v₂) →
      QEnvRel c F ρ (env.take v₁.length) v₁ ∧ QEnvRel c F ρ (env.drop v₁.length) v₂
  | env, [], _, h => ⟨by cases env <;> trivial, by simpa using h⟩
  | [], _ :: _, _, h => h.elim
  | _ :: env, _ :: v₁, _, ⟨h, h'⟩ => by
    obtain ⟨a, b⟩ := QEnvRel.split (v₁ := v₁) h'
    exact ⟨⟨h, a⟩, b⟩

/-- Nodes `sks` evaluating to the Skolem values `w[i], w[i+1], …`. -/
private theorem QEnvRel.qSkList {c : Ctx} {F : EncState} {ρ : VarEnv (encModel c F dts)}
    (w : List (SVal c.sorts.U)) :
    ∀ (sks : List (Nat × Srt)) (i : Nat),
      (∀ (j x : Nat) (s : Srt), sks[j]? = some (x, s) → Ev c F ρ x s (c.sorts.envGet w (i + j) s)) →
      QEnvRel c F ρ (c.sorts.qSkList w i (sks.map (·.2))) sks
  | [], _, _ => trivial
  | (x, s) :: sks, i, h =>
    ⟨⟨_, rfl, by simpa using h 0 x s rfl⟩, QEnvRel.qSkList w sks (i + 1) fun j x s hj => by
      have := h (j + 1) x s (by simpa using hj)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this⟩

/-- Encoding a quantifier's assertions went from `σ` to `σ'`. -/
structure QJRes (c : Ctx) (g : Goal) (L n : Nat) (σ σ' : QSt) : Prop where
  pinv : PInv g L n σ'.1
  le : σ.1.Le σ'.1
  sem : ∀ F, σ'.1.Le F → F.Inv → F.Small → (∀ a < n, GEv c F g L a) →
    (∀ y ∈ σ.2, QAsserted (dts := g.dts) c F y) → ∀ y ∈ σ'.2, QAsserted (dts := g.dts) c F y

/-- Preconditions of a quantifier job: the bound variables `xs` (symbols `xms`) and the head
node `h` evaluating to the quantifier. -/
structure QJPre (c : Ctx) (g : Goal) (L n : Nat) (all : Bool) (ss : List Srt) (b : QTerm)
    (xs : List (Nat × Srt)) (xms : List Nat) (h : Nat) (st : EncState) : Prop where
  pinv : PInv g L n st
  vok : QVOk (g.dts.map (·.slot)) st xs
  vars : QVarList (g.dts.map (·.slot)) st xs xms
  nodup : xms.Nodup
  fresh : ∀ m ∈ xms, m < st.syms.size
  hlt : h < st.nodes.size
  sdecl : ∀ s ∈ ss, Srt.DeclOk st.nU st.bvs s
  sdt : ∀ s ∈ ss, s.dtOk (g.dts.map (·.slot)) = true
  head : ∀ F, st.Le F → F.Inv → F.Small → (∀ a < n, GEv c F g L a) →
    ∀ ρ env, QEnvRel (dts := g.dts) c F ρ env xs → Ev c F ρ h .bool (c.qProp g.funs all ss b env)

private theorem QJPre.mono {c : Ctx} {g : Goal} {L n : Nat} {all : Bool} {ss : List Srt} {b : QTerm}
    {xs : List (Nat × Srt)} {xms : List Nat} {h : Nat} {st st' : EncState}
    (p : QJPre c g L n all ss b xs xms h st) (hl : st.Le st') (hi : st'.Inv) :
    QJPre c g L n all ss b xs xms h st' :=
  ⟨p.pinv.mono hl hi, p.vok.mono hl, p.vars.mono hl, p.nodup,
    fun m hm => Nat.lt_of_lt_of_le (p.fresh m hm) (size_le hl.syms),
    Nat.lt_of_lt_of_le p.hlt (size_le hl.nodes), by rw [← hl.nU, ← hl.bvs]; exact p.sdecl,
    p.sdt, fun F hF => p.head F (hl.trans hF)⟩

private theorem nodup_append_of_lt {l₁ l₂ : List Nat} {k : Nat} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hl₁ : ∀ m ∈ l₁, m < k) (hl₂ : ∀ m ∈ l₂, k ≤ m) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun a ha b hb hab => by
    have := hl₁ a ha; have := hl₂ b hb; omega⟩

private theorem push2_ev {st st' : EncState} {op : NodeOp} {a b : Nat} {s : Srt} (hi : st.Inv)
    (h : st.push2 op a b s = some st') (ha : a < st.nodes.size) (hb : b < st.nodes.size)
    (hs : Srt.DeclOk st.nU st.bvs s) (hsd : s.dtOk (dts.map (·.slot)) = true)
    (hidx : isIndexedInline2Op op = false) :
    st'.Inv ∧ st.Le st' ∧ st'.nodes.size = st.nodes.size + 1 ∧
      ∀ (c : Ctx) (F : EncState), st'.Le F → F.Small → ∀ (ρ : VarEnv (encModel c F dts)) v0 v1,
        evalDagNode (F.dag dts) (encModel c F dts) ρ a = some v0 →
        evalDagNode (F.dag dts) (encModel c F dts) ρ b = some v1 →
        evalDagNode (F.dag dts) (encModel c F dts) ρ st.nodes.size =
          evalBinaryOp (encModel c F dts) op v0 v1 := by
  obtain ⟨i1, l, -, hn, hsz, -, hu, hbv, -, -⟩ := push_spec hi h
  refine ⟨i1, l, hsz, fun c F hF hsF ρ v0 v1 h0 h1 => ?_⟩
  have hle := l.trans hF
  have hk : F.nodes[st.nodes.size]? = some (mkNodeRec op .inline2 a b s F.nU F.bvs) := by
    rw [← hle.nU, ← hle.bvs]; exact getElem?_of_prefix hF.nodes hn
  exact ev_inline2 hsF ρ hk ha hb (by rw [← hle.nU, ← hle.bvs]; exact hs) hsd hidx h0 h1

private theorem push1_ev {st st' : EncState} {op : NodeOp} {a : Nat} {s : Srt} (hi : st.Inv)
    (h : st.push1 op a s = some st') (ha : a < st.nodes.size)
    (hs : Srt.DeclOk st.nU st.bvs s) (hsd : s.dtOk (dts.map (·.slot)) = true) :
    st'.Inv ∧ st.Le st' ∧ st'.nodes.size = st.nodes.size + 1 ∧
      ∀ (c : Ctx) (F : EncState), st'.Le F → F.Small → ∀ (ρ : VarEnv (encModel c F dts)) v0,
        evalDagNode (F.dag dts) (encModel c F dts) ρ a = some v0 →
        evalDagNode (F.dag dts) (encModel c F dts) ρ st.nodes.size =
          evalUnaryOp (encModel c F dts) op s.toSmt 0 v0 := by
  obtain ⟨i1, l, -, hn, hsz, -, hu, hbv, -, -⟩ := push_spec hi h
  refine ⟨i1, l, hsz, fun c F hF hsF ρ v0 h0 => ?_⟩
  have hle := l.trans hF
  have hk : F.nodes[st.nodes.size]? = some (mkNodeRec op .inline1 a 0 s F.nU F.bvs) := by
    rw [← hle.nU, ← hle.bvs]; exact getElem?_of_prefix hF.nodes hn
  exact ev_inline1 hsF ρ hk ha (by rw [← hle.nU, ← hle.bvs]; exact hs) hsd h0

/-- The clause of `encQA1`: `h ⇒ φ` (`∀`) or `h ∨ ¬φ` (`∃`). -/
private theorem clause1_spec {st st' : EncState} {all : Bool} {h φ c₁ : Nat} (hi : st.Inv)
    (hh : h < st.nodes.size) (hφ : φ < st.nodes.size)
    (hc : (if all then (st.push2 .implies h φ .bool).map fun st' => (st', st.nNodes)
        else (st.push1 .not φ .bool).bind fun st₁ =>
          (st₁.push2 .or h st.nNodes .bool).map fun st' => (st', st₁.nNodes)) = some (st', c₁)) :
    st'.Inv ∧ st.Le st' ∧ c₁ < st'.nodes.size ∧
      ∀ (c : Ctx) (F : EncState), st'.Le F → F.Small →
        ∀ (ρ : VarEnv (encModel c F dts)) (H Φ : Prop),
        Ev c F ρ h .bool H → Ev c F ρ φ .bool Φ →
        Ev c F ρ c₁ .bool (if all then (H → Φ) else (H ∨ ¬ Φ)) := by
  have hnn : st.nNodes = st.nodes.size := by rw [hi.nNodes, ← EncState.size_nodes]
  have hb := declOk_bool st.nU st.bvs
  cases all with
  | true =>
    simp only [↓reduceIte] at hc
    obtain ⟨st₁, h₁, he⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨i1, l1, hsz, hev⟩ := push2_ev hi h₁ hh hφ hb rfl rfl
    refine ⟨i1, l1, by omega, fun c F hF hsF ρ H Φ eH eΦ => ?_⟩
    rw [Ev, hnn, hev c F hF hsF ρ _ _ eH eΦ]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨st₁, h₁, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨i1, l1, hsz1, hev1⟩ := push1_ev hi h₁ hφ hb rfl
    have hnn1 : st₁.nNodes = st₁.nodes.size := by rw [i1.nNodes, ← EncState.size_nodes]
    obtain ⟨i2, l2, hsz2, hev2⟩ := push2_ev i1 h₂ (by omega) (by rw [hnn]; omega)
      (by rw [← l1.nU, ← l1.bvs]; exact hb) rfl rfl
    refine ⟨i2, l1.trans l2, by omega, fun c F hF hsF ρ H Φ eH eΦ => ?_⟩
    have e1 := hev1 c F (l2.trans hF) hsF ρ _ eΦ
    rw [Ev, hnn1, hev2 c F hF hsF ρ _ _ eH (by rw [hnn, e1]; rfl)]
    rfl

private theorem encQA1_spec {c : Ctx} {g : Goal} {L n : Nat} {all : Bool} {ss : List Srt}
    {b : QTerm}
    {xs : List (Nat × Srt)} {xms : List Nat} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)} {σ σ' : QSt}
    (heb : QBSpec c g L n b eb) (pre : QJPre c g L n all ss b xs xms h σ.1)
    (hq : encQA1 all ss xs h eb σ = some σ') : QJRes c g L n σ σ' := by
  unfold encQA1 at hq
  split at hq
  · rename_i st₁ ys h₁
    obtain ⟨i1, l1, hys, hyx, yms, hvy, hndy, hfy⟩ :=
      addVars_spec ss σ.1 st₁ ys pre.pinv.inv pre.sdecl pre.sdt h₁
    have pre1 := pre.mono l1 i1
    split at hq
    · rename_i st₂ as₂ φ h₂
      have hv12 : QVOk (g.dts.map (·.slot)) st₁ (xs ++ ys) := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact pre1.vok p hp
        · have : p.2 ∈ ss := by rw [← hys]; exact List.mem_map_of_mem hp
          refine ⟨hyx p hp, ?_, pre.sdt _ this⟩
          rw [← l1.nU, ← l1.bvs]; exact pre.sdecl _ this
      have r := heb all (!all) (xs ++ ys) (st₁, σ.2) (st₂, as₂) φ .bool pre1.pinv hv12 h₂
      split at hq
      · rename_i st₃ c₁ h₃
        obtain ⟨i3, l3, hc₁, hev₃⟩ := clause1_spec r.pinv.inv
          (Nat.lt_of_lt_of_le pre1.hlt (size_le r.le.nodes)) r.lt h₃
        obtain ⟨⟨st₄, a₁⟩, h₄, he⟩ := Option.map_eq_some_iff.mp hq
        subst he
        have hvl : QVarList (g.dts.map (·.slot)) st₃ (xs ++ ys) (xms ++ yms) :=
          (pre1.vars.append hvy).mono (r.le.trans l3)
        have hx3 : ∀ p ∈ xs ++ ys, p.1 < st₃.nodes.size := fun p hp =>
          Nat.lt_of_lt_of_le (hv12 p hp).1 (size_le (r.le.trans l3).nodes)
        obtain ⟨i4, l4, ha₁, hev₄⟩ := forallOver_spec i3 hvl hc₁ hx3 h₄
        have hnd : (xms ++ yms).Nodup := nodup_append_of_lt pre.nodup hndy pre.fresh
          (fun m hm => (hfy m hm).1)
        refine ⟨r.pinv.mono (l3.trans l4) i4, l1.trans (r.le.trans (l3.trans l4)),
          fun F hF hiF hsF hg hσ => ?_⟩
        have hF3 := l4.trans hF
        obtain ⟨hasr, hevr⟩ := r.sem F (l3.trans hF3) hiF hsF hg
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · refine hev₄ c F hF hiF hsF hnd fun vals hvals => ?_
          have henv := hvl.mono hF3 |>.envRel hsF hiF (defaultVarEnv (encModel c F g.dts)) hnd hvals
          obtain ⟨hex, hey⟩ := QEnvRel.split henv
          have eH := pre.head F (l1.trans (r.le.trans (l3.trans hF3))) hiF hsF hg _ _ hex
          have eΦ := hevr _ vals henv
          have hy' : (vals.drop xs.length).map (·.1) = ss := by
            rw [QEnvRel.sorts hey, ← hys]
          have hsplit : vals = vals.take xs.length ++ vals.drop xs.length :=
            (List.take_append_drop _ _).symm
          refine ⟨_, ?_, hev₃ c F hF3 hsF _ _ _ eH eΦ⟩
          cases all with
          | true =>
            intro hH
            rw [hsplit]
            exact c.inst_of_qProp g.funs ss b _ _ hy' hH
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Classical.byCases (fun hH : c.qProp g.funs false ss b _ => Or.inl hH)
              fun hH => Or.inr fun hΦ => hH ?_
            rw [hsplit] at hΦ
            exact c.qProp_of_inst g.funs ss b _ _ hy' hΦ
        · exact hasr hσ y hy
      · cases hq
    · cases hq
  · cases hq

/-- Value of a node applying a symbol valued `curryEnv F` to the nodes `xs` of values `env`. -/
private theorem ev_curry {c : Ctx} {st F : EncState} (hF : F.Small) (hi : F.Inv) (hle : st.Le F)
    {x m : Nat} {xs : List (Nat × Srt)} {s : Srt} {src : SymSrc} {r : SymRec}
    (happ : QAppNode (dts := dts) st x m (xs.map (·.1)) s)
    (he : F.syms[m]? = some ⟨src, ⟨xs.map (·.2), s⟩, r⟩) (hk : src ≠ .bvar)
    (hd : FnSig.dtOk (dts.map (·.slot)) ⟨xs.map (·.2), s⟩ = true)
    (G : List (SVal c.sorts.U) → s.carrier c.sorts.U)
    (hsrc : c.srcVal src ⟨xs.map (·.2), s⟩ = c.sorts.curryEnv G (xs.map (·.2)) [])
    (ρ : VarEnv (encModel c F dts)) {env : List (SVal c.sorts.U)} (henv : QEnvRel c F ρ env xs) :
    Ev c F ρ x s (G env) := by
  rw [Ev, ev_app hF hi hle happ he hk hd (by simp) ρ henv.buildArgs, hsrc]
  have := UTab.apply_curryEnv (R := Rat) c.sorts G _ [] env
    (QEnvRel.sorts henv)
  rw [List.nil_append] at this
  exact congrArg (fun v => (some ⟨s.toSmt, v⟩ : Option (Σ σ, (encModel c F dts).Val σ))) this

private theorem encQA2_spec {c : Ctx} {g : Goal} {L n : Nat} {all : Bool} {ss : List Srt}
    {b : QTerm}
    {xs : List (Nat × Srt)} {xms : List Nat} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)} {σ σ' : QSt}
    (heb : QBSpec c g L n b eb) (pre : QJPre c g L n all ss b xs xms h σ.1)
    (hq : encQA2 g.funs all ss b xs h eb σ = some σ') : QJRes c g L n σ σ' := by
  unfold encQA2 at hq
  split at hq
  · rename_i st₁ sks h₁
    obtain ⟨i1, l1, hsk, hskx, hske⟩ := addSkolems_spec g.funs all ss b (xs.map (·.2))
      (xs.map (·.1)) (by simp) ss 0 σ.1 st₁ sks pre.pinv.inv
      (fun t ht => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact (pre.vok p hp).2.1) pre.sdecl
      (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (pre.vok p hp).1) h₁
    have pre1 := pre.mono l1 i1
    split at hq
    · rename_i st₂ as₂ φ h₂
      have hv12 : QVOk (g.dts.map (·.slot)) st₁ (xs ++ sks) := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact pre1.vok p hp
        · have : p.2 ∈ ss := by rw [← hsk]; exact List.mem_map_of_mem hp
          refine ⟨hskx p hp, ?_, pre.sdt _ this⟩
          rw [← l1.nU, ← l1.bvs]; exact pre.sdecl _ this
      have r := heb (!all) all (xs ++ sks) (st₁, σ.2) (st₂, as₂) φ .bool pre1.pinv hv12 h₂
      have hh2 : h < st₂.nodes.size := Nat.lt_of_lt_of_le pre1.hlt (size_le r.le.nodes)
      have hb2 := declOk_bool st₂.nU st₂.bvs
      have hnn2 : st₂.nNodes = st₂.nodes.size := by
        rw [r.pinv.inv.nNodes, ← EncState.size_nodes]
      split at hq
      · rename_i st₃ h₃
        obtain ⟨⟨st₄, a₂⟩, h₄, he⟩ := Option.map_eq_some_iff.mp hq
        subst he
        obtain ⟨i3, l3, hsz3, hev3⟩ : st₃.Inv ∧ st₂.Le st₃ ∧ st₃.nodes.size = st₂.nodes.size + 1 ∧
            ∀ (F : EncState), st₃.Le F → F.Small → ∀ (ρ : VarEnv (encModel c F g.dts)) (H Φ : Prop),
              Ev c F ρ h .bool H → Ev c F ρ φ .bool Φ →
              Ev c F ρ st₂.nNodes .bool (if all then (Φ → H) else (H → Φ)) := by
          cases all with
          | true =>
            obtain ⟨i3, l3, hsz, hev⟩ := push2_ev r.pinv.inv h₃ r.lt hh2 hb2 rfl rfl
            exact ⟨i3, l3, hsz, fun F hF hsF ρ H Φ eH eΦ => by
              rw [Ev, hnn2, hev c F hF hsF ρ _ _ eΦ eH]; rfl⟩
          | false =>
            obtain ⟨i3, l3, hsz, hev⟩ := push2_ev r.pinv.inv h₃ hh2 r.lt hb2 rfl rfl
            exact ⟨i3, l3, hsz, fun F hF hsF ρ H Φ eH eΦ => by
              rw [Ev, hnn2, hev c F hF hsF ρ _ _ eH eΦ]; rfl⟩
        have hvl : QVarList (g.dts.map (·.slot)) st₃ xs xms := pre1.vars.mono (r.le.trans l3)
        have hx3 : ∀ p ∈ xs, p.1 < st₃.nodes.size := fun p hp =>
          Nat.lt_of_lt_of_le (pre1.vok p hp).1 (size_le (r.le.trans l3).nodes)
        obtain ⟨i4, l4, ha₂, hev₄⟩ := forallOver_spec i3 hvl (by rw [hnn2]; omega) hx3 h₄
        refine ⟨r.pinv.mono (l3.trans l4) i4, l1.trans (r.le.trans (l3.trans l4)),
          fun F hF hiF hsF hg hσ => ?_⟩
        have hF3 := l4.trans hF
        obtain ⟨hasr, hevr⟩ := r.sem F (l3.trans hF3) hiF hsF hg
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · refine hev₄ c F hF hiF hsF pre.nodup fun vx hvx => ?_
          have hex := hvl.mono hF3 |>.envRel hsF hiF
            (defaultVarEnv (encModel c F g.dts)) pre.nodup hvx
          have hsks : QEnvRel c F (qBindVals c F (defaultVarEnv (encModel c F g.dts)) xms vx)
              (c.sorts.qSkList (c.qWit g.funs all ss b vx) 0 ss) sks := by
            have := QEnvRel.qSkList (ρ := qBindVals c F (defaultVarEnv (encModel c F g.dts)) xms vx)
                (c.qWit g.funs all ss b vx) sks 0 fun j x s hj => by
              obtain ⟨m, r', hm, happ⟩ := hske j (x, s) hj
              have := ev_curry hsF hiF (r.le.trans (l3.trans hF3)) (xs := xs) (happ.mono (.refl _))
                (getElem?_of_prefix (r.le.trans (l3.trans hF3)).syms hm) (by nofun)
                (by
                  have hs : s ∈ ss := by
                    rw [← hsk]; exact List.mem_map_of_mem (f := (·.2)) (List.mem_of_getElem? hj)
                  simp only [FnSig.dtOk, Bool.and_eq_true, List.all_eq_true]
                  refine ⟨pre.sdt s hs, fun t ht => ?_⟩
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
                  exact (pre.vok p hp).2.2)
                (fun env => c.sorts.envGet (c.qWit g.funs all ss b env) (0 + j) s) rfl _ hex
              exact this
            rwa [hsk] at this
          have eH := pre.head F (l1.trans (r.le.trans (l3.trans hF3))) hiF hsF hg _ _ hex
          have eΦ := hevr _ _ (QEnvRel.append hex hsks)
          refine ⟨_, ?_, hev3 F hF3 hsF _ _ _ eH eΦ⟩
          cases all with
          | true => exact c.qProp_of_sk g.funs ss b vx
          | false => exact c.sk_of_qProp g.funs ss b vx
        · exact hasr hσ y hy
      · cases hq
    · cases hq
  · cases hq

private theorem QJRes.refl {c : Ctx} {g : Goal} {L n : Nat} {σ : QSt} (h : PInv g L n σ.1) :
    QJRes c g L n σ σ :=
  ⟨h, .refl _, fun _ _ _ _ _ h => h⟩

private theorem QJRes.trans {c : Ctx} {g : Goal} {L n : Nat} {σ σ₁ σ₂ : QSt}
    (h₁ : QJRes c g L n σ σ₁)
    (h₂ : QJRes c g L n σ₁ σ₂) : QJRes c g L n σ σ₂ :=
  ⟨h₂.pinv, h₁.le.trans h₂.le, fun F hF hiF hsF hg hσ =>
    h₂.sem F hF hiF hsF hg (h₁.sem F (h₂.le.trans hF) hiF hsF hg hσ)⟩

private theorem encQJob_spec {c : Ctx} {g : Goal} {L n : Nat} {all pos neg : Bool} {ss : List Srt}
    {b : QTerm} {xs : List (Nat × Srt)} {xms : List Nat} {h : Nat}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)} {σ σ' : QSt}
    (heb : QBSpec c g L n b eb)
    (pre : (∀ s ∈ ss, Srt.DeclOk σ.1.nU σ.1.bvs s) → QJPre c g L n all ss b xs xms h σ.1)
    (hq : encQJob g.funs all pos neg ss b xs h eb σ = some σ') : QJRes c g L n σ σ' := by
  unfold encQJob at hq
  split at hq
  · cases hq
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
      List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    have p := pre fun s hs => (hc.2 s hs)
    split at hq
    · rename_i σ₁ h₁
      have r₁ : QJRes c g L n σ σ₁ := by
        generalize (if all then pos else neg) = e₁ at h₁
        cases e₁
        · cases h₁; exact .refl p.pinv
        · exact encQA1_spec heb p h₁
      generalize (if all then neg else pos) = e₂ at hq
      cases e₂
      · cases hq; exact r₁
      · exact r₁.trans (encQA2_spec heb (p.mono r₁.le r₁.pinv.inv) hq)
    · cases hq

private theorem encQNest_spec {c : Ctx} {g : Goal} {L n : Nat} {pos neg all : Bool} {ss : List Srt}
    {b : QTerm} {env : List (Nat × Srt)}
    {eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)} {σ σ' : QSt}
    {x : Nat} {s : Srt} (heb : QBSpec c g L n b eb)
    (hsd : ∀ s ∈ ss, s.dtOk (g.dts.map (·.slot)) = true) (hp : PInv g L n σ.1)
    (hv : QVOk (g.dts.map (·.slot)) σ.1 env)
    (hq : encQNest g.funs pos neg env all ss b eb σ = some (σ', x, s)) :
    s = .bool ∧ QRes c g L n env σ σ' x .bool fun e => c.qProp g.funs all ss b e := by
  unfold encQNest at hq
  split at hq
  · rename_i st₁ h₁
    have hdecl : FnSig.DeclOk σ.1.nU σ.1.bvs ⟨env.map (·.2), .bool⟩ :=
      FnSig.declOk_of (fun t ht => by
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ht; exact (hv p hp').2.1) (declOk_bool _ _)
    have henvd : ∀ t ∈ env.map (·.2), t.dtOk (g.dts.map (·.slot)) = true := fun t ht => by
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ht; exact (hv p hp').2.2
    have hqd : FnSig.dtOk (g.dts.map (·.slot)) ⟨env.map (·.2), .bool⟩ = true := by
      simp only [FnSig.dtOk, Bool.and_eq_true, List.all_eq_true]; exact ⟨rfl, henvd⟩
    obtain ⟨i1, l1, hn1, hu1, hb1, -, -, hsz1, r, hr⟩ := addSym_spec hp.inv hdecl h₁
    have hns : σ.1.nSyms = σ.1.syms.size := by rw [hp.inv.nSyms, EncState.size_syms]
    have hm32 : σ.1.nSyms < 2 ^ 32 := by
      have := i1.symsB; rw [i1.nSyms, ← EncState.size_syms, hsz1] at this
      unfold sizeBound at this; omega
    have hnn1 : st₁.nNodes = σ.1.nodes.size := by rw [i1.nNodes, ← EncState.size_nodes, hn1]
    split at hq
    · rename_i st₂ h₂
      obtain ⟨i2, l2, hsy2, hsz2, hu2, hb2, happ2⟩ := pushSymApp_spec i1
        (fun y hy => by
          obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hy; rw [hn1]; exact (hv p hp').1)
        (by rw [hu1, hb1]; exact declOk_bool _ _) hm32 h₂
      split at hq
      · rename_i st₃ zs h₃
        obtain ⟨i3, l3, hzs, hzx, zms, hvz, hndz, hfz⟩ := addVars_spec (env.map (·.2)) st₂ st₃ zs i2
          (fun t ht => by
            obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ht
            rw [hu2, hu1, hb2, hb1]; exact (hv p hp').2.1) henvd h₃
        split at hq
        · rename_i st₄ h₄
          obtain ⟨i4, l4, hsy4, hsz4, hu4, hb4, happ4⟩ := pushSymApp_spec i3
            (fun y hy => by obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hy; exact hzx p hp')
            (by rw [← l3.nU, ← l3.bvs, hu2, hu1, hb2, hb1]; exact declOk_bool _ _) hm32 h₄
          obtain ⟨σ'', h₅, he⟩ := Option.map_eq_some_iff.mp hq
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          have hl14 := l1.trans (l2.trans (l3.trans l4))
          have hpin4 : PInv g L n st₄ := hp.mono hl14 i4
          have hnn3 : st₃.nNodes = st₃.nodes.size := by rw [i3.nNodes, ← EncState.size_nodes]
          have hentry : ∀ F : EncState, st₄.Le F → F.syms[σ.1.nSyms]? =
              some ⟨.qf g.funs all ss b, ⟨env.map (·.2), .bool⟩, r⟩ := fun F hF => by
            rw [hns]; exact getElem?_of_prefix ((l2.trans (l3.trans l4)).trans hF).syms hr
          have hJ : QJRes c g L n (st₄, σ.2) σ'' := by
            refine encQJob_spec (xms := zms) heb (fun hss => ⟨hpin4, ?_, hvz.mono l4, hndz, ?_, ?_,
              hss, hsd, ?_⟩) h₅
            · intro p hp'
              have : p.2 ∈ env.map (·.2) := by rw [← hzs]; exact List.mem_map_of_mem hp'
              refine ⟨Nat.lt_of_lt_of_le (hzx p hp') (size_le l4.nodes), ?_, henvd _ this⟩
              obtain ⟨q, hq', he⟩ := List.mem_map.mp this
              rw [← he, ← hl14.nU, ← hl14.bvs]; exact (hv q hq').2.1
            · intro m hm
              show m < st₄.syms.size
              rw [hsy4]; exact (hfz m hm).2
            · dsimp only; rw [hnn3, hsz4]; omega
            · intro F hF hiF hsF _ ρ e henv
              have hzs' : zs.map (·.2) = env.map (·.2) := hzs
              have := ev_curry hsF hiF hF (xs := zs) happ4
                (by rw [hzs']; exact hentry F hF) (by nofun)
                (by rw [hzs']; exact hqd)
                (c.qProp g.funs all ss b) (by rw [hzs']; rfl) ρ henv
              rwa [hnn3]
          refine ⟨rfl, ⟨hJ.pinv, hl14.trans hJ.le, ?_, declOk_bool _ _, fun F hF hiF hsF hg => ?_⟩⟩
          · have e1 := size_le l2.nodes
            have e2 := size_le (l3.trans l4).nodes
            have e3 := size_le hJ.le.nodes
            dsimp only at e3 ⊢; rw [hnn1]; rw [hn1] at hsz2 e1; omega
          · refine ⟨hJ.sem F hF hiF hsF hg, fun ρ e henv => ?_⟩
            have hF4 := hJ.le.trans hF
            have := ev_curry hsF hiF ((l3.trans l4).trans hF4) (xs := env) happ2
              (hentry F hF4) (by nofun) hqd (c.qProp g.funs all ss b) rfl ρ henv
            rw [hnn1]; rw [hn1] at this; exact this
        · cases hq
      · cases hq
    · cases hq
  · cases hq

private theorem qres_bin_swap {c : Ctx} {g : Goal} {L n : Nat} {venv : List (Nat × Srt)}
    {σ σ₁ σ₂ : QSt} {a b : Nat} {sa sb s : Srt} {Va : List (SVal c.sorts.U) → sa.carrier c.sorts.U}
    {Vb : List (SVal c.sorts.U) → sb.carrier c.sorts.U}
    {T : List (SVal c.sorts.U) → s.carrier c.sorts.U} {op : NodeOp} {st₃ : EncState}
    (h₁ : QRes c g L n venv σ σ₁ a sa Va) (h₂ : QRes c g L n venv σ₁ σ₂ b sb Vb)
    (hs : ∀ st : EncState, Srt.DeclOk st.nU st.bvs s) (hsd : s.dtOk (g.dts.map (·.slot)) = true)
    (hidx : isIndexedInline2Op op = false) (hp : σ₂.1.push2 op b a s = some st₃)
    (hval : ∀ (F : EncState) env, evalBinaryOp (encModel c F g.dts) op
      ⟨sb.toSmt, sb.up (Vb env)⟩ ⟨sa.toSmt, sa.up (Va env)⟩ = some ⟨s.toSmt, s.up (T env)⟩) :
    QRes c g L n venv σ (st₃, σ₂.2) σ₂.1.nNodes s T := by
  obtain ⟨i3, l, hp3, hn, hsz, hu, hb, l3⟩ := h₂.trans_push hp
  have hnn : σ₂.1.nNodes = σ₂.1.nodes.size := by rw [h₂.pinv.inv.nNodes, ← EncState.size_nodes]
  refine ⟨hp3, h₁.le.trans l, by dsimp only; omega, hs _, fun F hF hiF hsF hg => ?_⟩
  obtain ⟨hb2, hev2⟩ := h₂.sem F (l3.trans hF) hiF hsF hg
  obtain ⟨hb1, hev1⟩ := h₁.sem F (h₂.le.trans (l3.trans hF)) hiF hsF hg
  refine ⟨fun hy => hb2 (hb1 hy), fun ρ env henv => ?_⟩
  have hk : F.nodes[σ₂.1.nNodes]? = some (mkNodeRec op .inline2 b a s F.nU F.bvs) := by
    rw [← hF.nU, ← hF.bvs, hu, hb, hnn]; exact getElem?_of_prefix hF.nodes hn
  have ha : a < σ₂.1.nodes.size := Nat.lt_of_lt_of_le h₁.lt (size_le h₂.le.nodes)
  rw [Ev, ev_inline2 hsF ρ hk (by rw [hnn]; exact h₂.lt) (by rw [hnn]; exact ha) (hs F) hsd
    hidx (hev2 ρ env henv) (hev1 ρ env henv)]
  exact hval F env

private theorem QTerm.eval_app {c : Ctx} {funs : List FnSig} {env : List (SVal c.sorts.U)} {f : Nat}
    {sig : FnSig} {args : QArgs} (hf : funs[f]? = some sig) :
    QTerm.eval c funs env sig.ret (.app f args) =
      QTerm.evalArgs c funs env sig.args args (c.funVal f sig) := by
  have hg : funs.getD f default = sig := by simp [List.getD_eq_getElem?_getD, hf]
  simp only [QTerm.eval]
  split
  · generalize hd : funs.getD f default = d at *
    subst hg
    rfl
  · rename_i hn; exact absurd (by rw [hg]) hn

private theorem decl_bool (st : EncState) : Srt.DeclOk st.nU st.bvs .bool := declOk_bool _ _
private theorem decl_int (st : EncState) : Srt.DeclOk st.nU st.bvs .int := declOk_int _ _

mutual

private theorem encQ_spec {c : Ctx} {g : Goal} {L n : Nat} :
    ∀ (t : QTerm) (pos neg : Bool) (venv : List (Nat × Srt)),
      t.dtFree (g.dts.map (·.slot)) g.dtSyms = true →
      QESpec c g L n venv t (fun σ => encQ g L n pos neg venv σ t)
  | .gnd k, pos, neg, venv, hdt => by
    intro σ σ' x s hp hv h
    simp only [encQ] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hp, .refl _, Nat.lt_of_lt_of_le (nid_lt hk hp.k2) hp.size, hp.declOk k,
        fun F hF hiF hsF hg => ⟨id, fun ρ env _ => (hg k hk).at rfl ρ⟩⟩
    · cases h
  | .bvar i, pos, neg, venv, hdt => by
    intro σ σ' x s hp hv h
    simp only [encQ] at h
    split at h
    · rename_i x' s' hi
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hm := List.mem_of_getElem? hi
      exact ⟨hp, .refl _, (hv _ hm).1, (hv _ hm).2.1,
        fun F hF hiF hsF hg => ⟨id, fun ρ env henv => henv.get hi⟩⟩
    · cases h
  | .app f args, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    simp only [encQ] at h
    split at h
    · rename_i sig hf
      split at h
      · rename_i σ₁ ids h₁
        obtain ⟨p1, l1, hlen, hids, hsem1⟩ :=
          encQArgs_spec (c := c) args (pos || neg) (pos || neg) venv sig.args σ σ₁ ids hdt.2 hp hv
            h₁
        obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨r, hr⟩ := p1.funs f sig hf
        have hf32 : f < 2 ^ 32 := by
          have := lt_of_getElem? hr; have := p1.inv.symsB
          rw [p1.inv.nSyms, ← EncState.size_syms] at this; unfold sizeBound at this; omega
        obtain ⟨i2, l2, hsy2, hsz2, hu2, hb2, happ⟩ := pushSymApp_spec p1.inv hids
          (FnSig.declOk_ret (p1.funDecl hf)) hf32 h₂
        have hnn : σ₁.1.nNodes = σ₁.1.nodes.size := by
          rw [p1.inv.nNodes, ← EncState.size_nodes]
        refine ⟨p1.mono l2 i2, l1.trans l2, by dsimp only; omega,
          by rw [hu2, hb2]; exact FnSig.declOk_ret (p1.funDecl hf), fun F hF hiF hsF hg => ?_⟩
        obtain ⟨has, hev⟩ := hsem1 F (l2.trans hF) hiF hsF hg
        refine ⟨has, fun ρ env henv => ?_⟩
        obtain ⟨X, hX, hap⟩ := hev ρ env henv
        obtain ⟨sargs, sret⟩ := sig
        have he := getElem?_of_prefix (l2.trans hF).syms hr
        rw [Ev, hnn,
          ev_app hsF hiF hF happ he (by nofun) (p1.dtFun _ (List.mem_of_getElem? hf)) hlen ρ hX,
          QTerm.eval_app hf]
        exact congrArg (fun v => (some ⟨sret.toSmt, v⟩ : Option (Σ σ, (encModel c F g.dts).Val σ)))
          (hap _)
      · cases h
    · cases h
  | .not a, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree] at hdt
    intro σ σ' x s hp hv h
    simp only [encQ] at h
    split at h
    · rename_i σ₁ a' h₁
      have r₁ := encQ_spec (c := c) a neg pos venv hdt σ σ₁ a' .bool hp hv h₁
      obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact qres_un r₁ decl_bool rfl h₂ fun _ _ => rfl
    · cases h
  | .neg a, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree] at hdt
    intro σ σ' x s hp hv h
    simp only [encQ] at h
    split at h
    · rename_i σ₁ a' h₁
      have r₁ := encQ_spec (c := c) a pos neg venv hdt σ σ₁ a' .int hp hv h₁
      obtain ⟨st₂, h₂, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact qres_un r₁ decl_int rfl h₂ fun _ _ => rfl
    · cases h
  | .mulLit z a, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree] at hdt
    intro σ σ' x s hp hv h
    simp only [encQ] at h
    split at h
    · rename_i σ₁ a' h₁
      have r₁ := encQ_spec (c := c) a pos neg venv hdt σ σ₁ a' .int hp hv h₁
      split at h
      · rename_i st₂ h₂
        obtain ⟨i2, l2, -, hsz2, hu2, hb2, -, -, hlit⟩ := pushLit_spec r₁.pinv.inv h₂
        have hnn : σ₁.1.nNodes = σ₁.1.nodes.size := by
          rw [r₁.pinv.inv.nNodes, ← EncState.size_nodes]
        have r₂ : QRes c g L n venv σ₁ (st₂, σ₁.2) σ₁.1.nNodes .int fun _ => z :=
          ⟨r₁.pinv.mono l2 i2, l2, by dsimp only; omega, decl_int _,
            fun F hF hiF hsF hg => ⟨id, fun ρ _ _ => by rw [hnn]; exact hlit c F hF hsF ρ⟩⟩
        obtain ⟨st₃, h₃, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact qres_bin_swap (σ₂ := (st₂, σ₁.2)) r₁ r₂ decl_int rfl rfl h₃ fun _ _ => rfl
      · cases h
    · cases h
  | .and a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a pos neg venv hdt.1)
      (encQ_spec (c := c) b pos neg venv hdt.2) hp hv
      decl_bool rfl rfl (T := fun env => (QTerm.and a b).eval c g.funs env .bool)
      (fun _ _ => rfl) h
    exact r
  | .or a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a pos neg venv hdt.1)
      (encQ_spec (c := c) b pos neg venv hdt.2) hp hv
      decl_bool rfl rfl (T := fun env => (QTerm.or a b).eval c g.funs env .bool)
      (fun _ _ => rfl) h
    exact r
  | .imp a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a neg pos venv hdt.1)
      (encQ_spec (c := c) b pos neg venv hdt.2) hp hv
      decl_bool rfl rfl (T := fun env => (QTerm.imp a b).eval c g.funs env .bool)
      (fun _ _ => rfl) h
    exact r
  | .iff a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a (pos || neg) (pos || neg) venv hdt.1)
      (encQ_spec (c := c) b (pos || neg) (pos || neg) venv hdt.2) hp hv decl_bool rfl rfl
      (T := fun env => (QTerm.iff a b).eval c g.funs env .bool) (fun F _ => by
        erw [evalBinaryOp_eq]
        exact congrArg (fun P => (some ⟨.bool, P⟩ : Option (Σ σ, (encModel c F g.dts).Val σ)))
          (propext eq_iff_iff)) h
    exact r
  | .eq s₀ a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a (pos || neg) (pos || neg) venv hdt.1)
      (encQ_spec (c := c) b (pos || neg) (pos || neg) venv hdt.2) hp hv decl_bool rfl rfl
      (T := fun env => (QTerm.eq s₀ a b).eval c g.funs env .bool) (fun F env => by
        erw [evalBinaryOp_eq]
        exact congrArg (fun P => (some ⟨.bool, P⟩ : Option (Σ σ, (encModel c F g.dts).Val σ)))
          (Srt.up_eq_up (R := Rat) s₀ _ _)) h
    exact r
  | .add a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a pos neg venv hdt.1)
      (encQ_spec (c := c) b pos neg venv hdt.2) hp hv
      decl_int rfl rfl (T := fun env => (QTerm.add a b).eval c g.funs env .int)
      (fun _ _ => rfl) h
    exact r
  | .sub a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a pos neg venv hdt.1)
      (encQ_spec (c := c) b pos neg venv hdt.2) hp hv
      decl_int rfl rfl (T := fun env => (QTerm.sub a b).eval c g.funs env .int)
      (fun _ _ => rfl) h
    exact r
  | .le a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a pos neg venv hdt.1)
      (encQ_spec (c := c) b pos neg venv hdt.2) hp hv
      decl_bool rfl rfl (T := fun env => (QTerm.le a b).eval c g.funs env .bool)
      (fun _ _ => rfl) h
    exact r
  | .lt a b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQBin_spec (encQ_spec (c := c) a pos neg venv hdt.1)
      (encQ_spec (c := c) b pos neg venv hdt.2) hp hv
      decl_bool rfl rfl (T := fun env => (QTerm.lt a b).eval c g.funs env .bool)
      (fun _ _ => rfl) h
    exact r
  | .qall ss b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQNest_spec (fun pos neg venv => encQ_spec (c := c) b pos neg venv hdt.2)
      (fun s hs => qBinderOk_dtOk (List.all_eq_true.mp hdt.1 s hs)) hp hv h
    exact r
  | .qex ss b, pos, neg, venv, hdt => by
    simp only [QTerm.dtFree, Bool.and_eq_true] at hdt
    intro σ σ' x s hp hv h
    obtain ⟨rfl, r⟩ := encQNest_spec (fun pos neg venv => encQ_spec (c := c) b pos neg venv hdt.2)
      (fun s hs => qBinderOk_dtOk (List.all_eq_true.mp hdt.1 s hs)) hp hv h
    exact r
  termination_by structural t => t

private theorem encQArgs_spec {c : Ctx} {g : Goal} {L n : Nat} :
    ∀ (as : QArgs) (pos neg : Bool) (venv : List (Nat × Srt)) (ss : List Srt) (σ σ' : QSt)
      (ids : List Nat), QArgs.dtFree (g.dts.map (·.slot)) g.dtSyms as = true →
        PInv g L n σ.1 → QVOk (g.dts.map (·.slot)) σ.1 venv →
      encQArgs g L n pos neg venv σ ss as = some (σ', ids) →
      PInv g L n σ'.1 ∧ σ.1.Le σ'.1 ∧ ss.length = ids.length ∧
        (∀ y ∈ ids, y < σ'.1.nodes.size) ∧
        ∀ F, σ'.1.Le F → F.Inv → F.Small → (∀ a < n, GEv c F g L a) →
          ((∀ y ∈ σ.2, QAsserted (dts := g.dts) c F y) →
            ∀ y ∈ σ'.2, QAsserted (dts := g.dts) c F y) ∧
          ∀ ρ env, QEnvRel c F ρ env venv → ∃ X : (encModel c F g.dts).Args (ss.map Srt.toSmt),
            buildArgsVal? (ss.map Srt.toSmt)
              (ids.map fun y => evalDagNode (F.dag g.dts) (encModel c F g.dts) ρ y) = some X ∧
            ∀ {r : Srt} (f : FnSig.funCarrier c.sorts.U ss r),
              FunVal.apply (FnSig.up (R := Rat) ss r f) X =
                r.up (QTerm.evalArgs c g.funs env ss as f)
  | .nil, pos, neg, venv, [], σ, σ', ids, _, hp, hv, h => by
    simp only [encQArgs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hp, .refl _, rfl, by simp, fun F hF hiF hsF hg =>
      ⟨id, fun ρ env henv => ⟨.nil, rfl, fun f => rfl⟩⟩⟩
  | .cons a as, pos, neg, venv, s :: ss, σ, σ', ids, hdt, hp, hv, h => by
    simp only [QArgs.dtFree, Bool.and_eq_true] at hdt
    simp only [encQArgs] at h
    split at h
    · rename_i σ₁ a' sa h₁
      split at h
      · rename_i hsa
        subst hsa
        have r₁ := encQ_spec (c := c) a pos neg venv hdt.1 σ σ₁ a' sa hp hv h₁
        split at h
        · rename_i σ₂ ids₂ h₂
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨p2, l2, hlen, hids, hsem2⟩ :=
            encQArgs_spec (c := c) as pos neg venv ss σ₁ σ₂ ids₂ hdt.2 r₁.pinv (hv.mono r₁.le) h₂
          refine ⟨p2, r₁.le.trans l2, by simp [hlen], ?_, fun F hF hiF hsF hg => ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact Nat.lt_of_lt_of_le r₁.lt (size_le l2.nodes)
            · exact hids y hy
          · obtain ⟨has2, hev2⟩ := hsem2 F hF hiF hsF hg
            obtain ⟨has1, hev1⟩ := r₁.sem F (l2.trans hF) hiF hsF hg
            refine ⟨fun hy => has2 (has1 hy), fun ρ env henv => ?_⟩
            obtain ⟨X, hX, hap⟩ := hev2 ρ env henv
            refine ⟨.cons (sa.up (a.eval c g.funs env sa)) X,
              buildArgsVal?_cons (hev1 ρ env henv) hX, fun {r} f => ?_⟩
            exact (congrArg (fun v => FunVal.apply (FnSig.up (R := Rat) ss r
              (f v)) X) (Srt.down_up sa _)).trans (hap _)
        · cases h
      · cases h
    · cases h
  | .nil, _, _, _, _ :: _, _, _, _, _, _, _, h => by simp [encQArgs] at h
  | .cons _ _, _, _, _, [], _, _, _, _, _, _, h => by simp [encQArgs] at h
  termination_by structural as => as

end

private theorem encQuants_spec {c : Ctx} {g : Goal} {L n : Nat} :
    ∀ (qs : List QItem) (σ σ' : QSt),
      PInv g L n σ.1 →
      (∀ q ∈ qs, (∀ s ∈ q.ss, s.dtOk (g.dts.map (·.slot)) = true) ∧
        q.b.dtFree (g.dts.map (·.slot)) g.dtSyms = true) →
      (∀ q ∈ qs, QHolds c g.funs q) → encQuants g L n σ qs = some σ' →
      σ.1.Le σ'.1 ∧ σ'.1.Inv ∧ σ'.1.nU = σ.1.nU ∧ σ'.1.bvs = σ.1.bvs ∧
        ∀ F', σ'.1.Le F' → F'.Inv → F'.Small → (∀ a < n, GEv c F' g L a) →
          (∀ x ∈ σ.2, QAsserted (dts := g.dts) c F' x) → ∀ x ∈ σ'.2, QAsserted (dts := g.dts) c F' x
  | [], σ, σ', hp, _, _, h => by
    cases h
    exact ⟨.refl _, hp.inv, rfl, rfl, fun _ _ _ _ _ h => h⟩
  | q :: qs, σ, σ', hp, hd, hq, h => by
    simp only [encQuants] at h
    split at h
    · rename_i hk
      split at h
      · rename_i σ₁ h₁
        have hJ : QJRes c g L n σ σ₁ := by
          have hdq := hd q (List.mem_cons_self ..)
          refine encQJob_spec (xms := [])
            (fun pos neg venv => encQ_spec (c := c) q.b pos neg venv hdq.2)
            (fun hss => ⟨hp, by simp [QVOk], ⟨rfl, by simp⟩, List.nodup_nil, by simp,
              Nat.lt_of_lt_of_le (nid_lt hk.1 hp.k2) hp.size, hss, hdq.1, ?_⟩) h₁
          intro F hF hiF hsF hg ρ env henv
          cases env with
          | cons => exact henv.elim
          | nil =>
            have hQ : c.get q.k .bool = c.qProp g.funs q.all q.ss q.b [] :=
              hq q (List.mem_cons_self ..)
            rw [← hQ]
            exact (hg q.k hk.1).at hk.2 ρ
        obtain ⟨l2, i2, hu2, hb2, e2⟩ := encQuants_spec qs σ₁ σ' hJ.pinv
          (fun q' hq' => hd q' (List.mem_cons_of_mem _ hq'))
          (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) h
        refine ⟨hJ.le.trans l2, i2, hu2.trans hJ.le.nU.symm, hb2.trans hJ.le.bvs.symm,
          fun F hF hiF hsF hg hσ => e2 F hF hiF hsF hg (hJ.sem F (l2.trans hF) hiF hsF hg hσ)⟩
      · cases h
    · cases h

/-! ## Soundness -/

theorem RootsHold.mem {c : Ctx} : ∀ {rs : List Nat}, RootsHold c rs → ∀ r ∈ rs, c.get r .bool
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, r, .tail _ hr => RootsHold.mem hs r hr

theorem selsOk_mem {funs : List FnSig} {j : Nat} :
    ∀ {as : List Srt} {ss : List Nat}, selsOk funs j as ss = true →
      ∀ s ∈ ss, ∃ sig, funs[s]? = some sig
  | [], [], _, s, hs => by cases hs
  | _ :: _, _ :: _, h, s, hs => by
    simp only [selsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, h.1⟩
    · exact selsOk_mem h.2 s hs
  | [], _ :: _, h, _, _ => by simp [selsOk] at h
  | _ :: _, [], h, _, _ => by simp [selsOk] at h

/-- If the encoding of `g` succeeds and `g` holds in `c` (with its datatype axioms), then the
problem has a model of its asserts satisfying the datatype axioms of its raw `PROB.DT` table. -/
theorem encode_model {g : Goal} {p : SundanceProb} (h : encode g = some p) (c : Ctx)
    (hc : g.Holds c) (hdt : g.EncDtOk c) :
    ∃ M : Model (probToSig p), DtModelAxioms (probToSig p) (probToDtDeclsRaw p) M ∧
      ∀ tid ∈ p.asserts.toList, evalBoolNode (probToDag p) M (defaultVarEnv M) tid := by
  unfold encode at h
  split at h
  · rename_i rest hnodes
    rw [Goal.Holds, hnodes] at hc
    obtain ⟨⟨h0, h1, hrest⟩, hroots⟩ := hc
    split at h
    · rename_i st0 hst
      dsimp only at h
      split at h
      · rename_i F1 n hF
        split at h
        · rename_i F qas hQ
          split at h
          · rename_i hok
            cases h
            rw [Bool.and_eq_true, Bool.and_eq_true] at hok
            obtain ⟨⟨hok, hdts⟩, hqdt⟩ := hok
            have hdtsOk := hdts
            simp only [Goal.finalOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
            obtain ⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hr⟩, hbvW⟩, hbvSrt⟩, hbvFun⟩, hsz⟩ := hok
            simp only [Goal.dtsOk, Bool.and_eq_true, List.all_eq_true] at hdts
            obtain ⟨⟨⟨⟨⟨hdtSrt, hdtFun⟩, hdecls⟩, -⟩, -⟩, -⟩ := hdts
            obtain ⟨s0, e0⟩ := start_spec c hbvSrt hbvFun hdtSrt hdtFun hst
            have hL : st0.nNodes - 2 = (mulLits rest).length := by
              have := s0.size; rw [s0.inv.nNodes, ← EncState.size_nodes, this]; simp [Goal.nid]
            rw [hL] at hF hQ ⊢
            obtain ⟨rfl, sF, l0, eF⟩ := encNodes_spec c g _ rest st0 F1 2 n s0 hrest hF
            obtain ⟨lQ, iQ, nUQ, bvsQ, eQ⟩ := encQuants_spec (c := c) _ (F1, []) (F, qas)
              (PInv.of_stInv sF hbvFun)
              (quantNodes_dtOk (by
                simp only [Goal.quantDtOk, hnodes, List.all_cons, Bool.and_eq_true] at hqdt
                exact hqdt.2.2))
              (quantNodes_holds hrest) hQ
            dsimp only at lQ iQ nUQ bvsQ eQ
            have htab : BvTabOk F.nU F.bvs := by
              rw [nUQ, bvsQ, sF.nU, sF.bvs]; exact ⟨hsz, hbvW⟩
            have hsF : F.Small := iQ.small htab
            have hfunsF : ∀ f sig, g.funs[f]? = some sig →
                ∃ r, F.syms[f]? = some (SymEntry.mk (.fn f) sig r) := fun f sig hf => by
              obtain ⟨r, hr⟩ := sF.funs f sig hf
              exact ⟨r, getElem?_of_prefix lQ.syms hr⟩
            have hsem := eF F lQ iQ hsF ⟨fun a ha => ?_, e0 F (l0.trans lQ) hsF⟩
            · have hqa := eQ F (.refl F) iQ hsF hsem.prev (by simp)
              refine ⟨encModel c F g.dts, ?_, fun tid htid => ?_⟩
              · have hax := hdt F hsF iQ hfunsF hdtsOk
                have hb : ∀ f sig, g.funs[f]? = some sig → f < 2 ^ 32 := fun f sig hf => by
                  obtain ⟨r, hr⟩ := hfunsF f sig hf
                  have := lt_of_getElem? hr; have := hsF.syms; unfold sizeBound at this; omega
                have hconds : ∀ d ∈ g.dts, d.slot < F.nU ∧ d.slot ∈ g.dts.map (·.slot) ∧
                    ∀ ct ∈ d.ctors, ct.fn < 2 ^ 32 ∧ ∀ s ∈ ct.sels, s < 2 ^ 32 := by
                  intro d hd
                  obtain ⟨hslot, hcts⟩ := hdecls d hd
                  refine ⟨by rw [nUQ, sF.nU]; exact of_decide_eq_true hslot, ?_, fun ct hct => ?_⟩
                  · simp only [List.mem_map]
                    exact ⟨d, hd, rfl⟩
                  · have hok := hcts ct hct
                    simp only [CtorSpec.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
                    refine ⟨hb _ _ hok.1, fun s hs => ?_⟩
                    obtain ⟨sig', hs'⟩ := selsOk_mem hok.2 s hs
                    exact hb _ _ hs'
                have hraw : ∀ q : SundanceProb, q.sorts = mkSorts F.nU F.bvs (g.dts.map (·.slot)) →
                    q.dts = (g.dts.map DtSpec.toWire).toArray →
                    probToDtDeclsRaw q = g.dts.map DtSpec.toDecl := by
                  intro q hqs hqd
                  unfold probToDtDeclsRaw
                  rw [hqs, hqd, List.toList_toArray]
                  exact toDecl_toWire htab g.dts hconds
                rw [hraw _ rfl rfl]
                exact hax
              · simp only [mkSundanceProb, List.toList_toArray, List.mem_append, List.mem_map,
                  List.mem_reverse] at htid
                rcases htid with ⟨r, hrm, rfl⟩ | ⟨x, hx, rfl⟩
                · obtain ⟨hrl, hrs⟩ := child_spec (hr r hrm)
                  have hlt := nid_lt (L := (mulLits rest).length) hrl (by omega)
                  rw [← sF.size] at hlt
                  have hlt' := Nat.lt_of_lt_of_le hlt (size_le lQ.nodes)
                  have h32 : Goal.nid (mulLits rest).length r < 2 ^ 32 := by
                    have := hsF.nodes; unfold sizeBound at this; omega
                  have hv := (hsem.prev r hrl).at hrs (defaultVarEnv _)
                  unfold evalBoolNode
                  rw [toNat_ofNat32 h32]
                  erw [hv]
                  exact hroots.mem r hrm
                · exact (hqa x hx).evalBool hsF
            · rcases Nat.lt_or_ge a 1 with ha' | ha'
              · rw [show a = 0 by omega]
                have h0 : c.get 0 .bool = True := h0
                exact GEv.of hs0 fun ρ => by rw [h0]; exact ev_tt iQ hsF ρ
              · rw [show a = 1 by omega]
                have h1 : c.get 1 .bool = False := h1
                exact GEv.of hs1 fun ρ => by rw [h1]; exact ev_ff iQ hsF ρ
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- If the encoding of `g` succeeds and `g` holds in `c` (with its datatype axioms), then the
problem is satisfiable. -/
theorem encode_sound {g : Goal} {p : SundanceProb} (h : encode g = some p) (c : Ctx)
    (hc : g.Holds c) (hdt : g.EncDtOk c) : ¬ SundanceUnsat p := by
  obtain ⟨M, hax, has⟩ := encode_model h c hc hdt
  intro hunsat
  refine hunsat M ⟨?_, has⟩
  unfold probToDtDecls
  split
  · exact hax
  · exact dtModelAxioms_nil _ _

/-- `encode_sound` for goals without datatypes. -/
theorem encode_sound_of_nil {g : Goal} {p : SundanceProb} (h : encode g = some p) (c : Ctx)
    (hc : g.Holds c) (hdts : g.dts = []) : ¬ SundanceUnsat p :=
  encode_sound h c hc (Goal.encDtOk_nil c hdts)

end

public section

/-! ## Soundness of mixed `QF_UFLIA` finite-image `usort → Int` lowering -/

/-- Least node index in `[lo, lo + cnt)` whose value at `.usort j` in `c` equals `x`, if any. -/
private noncomputable def findUsortAux (c : Ctx) (j : Nat) (x : c.sorts.U j) :
    Nat → Nat → Option Nat
  | _, 0 => none
  | lo, cnt + 1 =>
    if @decide (c.get lo (.usort j) = x) (Classical.propDecidable _) then some lo
    else findUsortAux c j x (lo + 1) cnt

private theorem findUsortAux_some {c : Ctx} {j : Nat} {x : c.sorts.U j} :
    ∀ {cnt lo k : Nat}, findUsortAux c j x lo cnt = some k →
      k < lo + cnt ∧ c.get k (.usort j) = x
  | 0, _, _, h => by cases h
  | cnt + 1, lo, k, h => by
    unfold findUsortAux at h
    split at h
    · rename_i heq
      cases h
      exact ⟨by omega, @of_decide_eq_true _ (Classical.propDecidable _) heq⟩
    · obtain ⟨hlt, heq⟩ := findUsortAux_some h
      exact ⟨by omega, heq⟩

private theorem findUsortAux_isSome {c : Ctx} {j : Nat} :
    ∀ {cnt lo a : Nat}, lo ≤ a → a < lo + cnt →
      ∃ k, findUsortAux c j (c.get a (.usort j)) lo cnt = some k
  | 0, _, _, _, hhi => absurd hhi (by omega)
  | cnt + 1, lo, a, hlo, hhi => by
    unfold findUsortAux
    split
    · exact ⟨lo, rfl⟩
    · rename_i hne
      have hne' : c.get lo (.usort j) ≠ c.get a (.usort j) :=
        fun h => hne (@decide_eq_true _ (Classical.propDecidable _) h)
      have haGt : lo + 1 ≤ a := by
        rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
        · exact absurd rfl hne'
        · exact hlt
      exact findUsortAux_isSome haGt (by omega)

/-- Finite-image encoding of `c.sorts.U j` into `Int` over the first `N` nodes of `c`. -/
private noncomputable def encU (c : Ctx) (N j : Nat) (x : c.sorts.U j) : Int :=
  match findUsortAux c j x 0 N with
  | some k => Int.ofNat k
  | none => -1

/-- Left inverse of `encU` on node values `< N` (falls back to `c.sorts.dflt j` off-image). -/
private def decU (c : Ctx) (N j : Nat) (z : Int) : c.sorts.U j :=
  if 0 ≤ z ∧ z.toNat < N then c.get z.toNat (.usort j) else c.sorts.dflt j

private theorem decU_encU_on_nodes {c : Ctx} {N j a : Nat} (ha : a < N) :
    decU c N j (encU c N j (c.get a (.usort j))) = c.get a (.usort j) := by
  obtain ⟨k, hk⟩ := findUsortAux_isSome (c := c) (j := j) (Nat.zero_le a) (by omega : a < 0 + N)
  obtain ⟨hkLt, hkEq⟩ := findUsortAux_some hk
  have hkN : k < N := by omega
  have hpos : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
  have htoNat : (Int.ofNat k).toNat = k := rfl
  simp only [encU, hk, decU, hpos, htoNat, hkN, and_self, ↓reduceIte, hkEq]

private theorem encU_inj_on_nodes {c : Ctx} {N j a b : Nat} (ha : a < N) (hb : b < N) :
    (encU c N j (c.get a (.usort j)) = encU c N j (c.get b (.usort j))) ↔
      c.get a (.usort j) = c.get b (.usort j) :=
  ⟨fun h => by
    have := congrArg (decU c N j) h
    rwa [decU_encU_on_nodes ha, decU_encU_on_nodes hb] at this,
   congrArg _⟩

private noncomputable def Srt.upUflia (c : Ctx) (N : Nat) :
    (s : Srt) → s.carrier c.sorts.U → s.lowerUflia.carrier (c.sorts.U)
  | .bool, x => x
  | .int, x => x
  | .usort j, x => encU c N j x
  | .bv _, x => x
  | .dt _, x => x

private def Srt.downUflia (c : Ctx) (N : Nat) :
    (s : Srt) → s.lowerUflia.carrier (c.sorts.U) → s.carrier c.sorts.U
  | .bool, x => x
  | .int, x => x
  | .usort j, x => decU c N j x
  | .bv _, x => x
  | .dt _, x => x

private theorem Srt.downUflia_upUflia_node {c : Ctx} {N a : Nat} (ha : a < N) (s : Srt) :
    Srt.downUflia c N s (Srt.upUflia c N s (c.get a s)) = c.get a s := by
  cases s with
  | bool | int | bv _ | dt _ => rfl
  | usort j => exact decU_encU_on_nodes ha

private theorem Srt.upUflia_eq_node {c : Ctx} {N a b : Nat} (ha : a < N) (hb : b < N) (s : Srt) :
    (Srt.upUflia c N s (c.get a s) = Srt.upUflia c N s (c.get b s)) =
      (c.get a s = c.get b s) := by
  cases s with
  | bool | int | bv _ | dt _ => rfl
  | usort j => exact propext (encU_inj_on_nodes ha hb)

private noncomputable def FnSig.lowerFun (c : Ctx) (N : Nat) :
    (args : List Srt) → (r : Srt) → FnSig.funCarrier c.sorts.U args r →
      FnSig.funCarrier (c.sorts.U) (args.map Srt.lowerUflia) r.lowerUflia
  | [], r, v => Srt.upUflia c N r v
  | s :: ss, r, f => fun x => FnSig.lowerFun c N ss r (f (Srt.downUflia c N s x))

private def mkRArrayRange {α : Type} (f : Nat → α) : Nat → Nat → Lean.RArray α
  | lo, 0 => .leaf (f lo)
  | lo, 1 => .leaf (f lo)
  | lo, n + 2 => .branch (lo + 1) (.leaf (f lo)) (mkRArrayRange f (lo + 1) (n + 1))

private theorem mkRArrayRange_get {α : Type} (f : Nat → α) :
    ∀ (n lo i : Nat), i < n → (mkRArrayRange f lo n).get (lo + i) = f (lo + i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, lo, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | n + 2, lo, 0, _ => by
    rw [Lean.RArray.get_eq_getImpl]
    simp [mkRArrayRange, Lean.RArray.getImpl]
  | n + 2, lo, i + 1, hi => by
    rw [Lean.RArray.get_eq_getImpl]
    unfold mkRArrayRange Lean.RArray.getImpl
    simp only [show ¬ (lo + (i + 1) < lo + 1) by omega, ↓reduceIte, ← Lean.RArray.get_eq_getImpl]
    rw [show lo + (i + 1) = (lo + 1) + i by omega]
    exact mkRArrayRange_get f (n + 1) (lo + 1) i (by omega)

private noncomputable def lowerFunsAux (c : Ctx) (N : Nat) :
    Nat → List FnSig → List (Σ sig : FnSig, sig.Val (c.sorts.U))
  | _, [] => []
  | f, sig :: sigs =>
    ⟨sig.lowerUflia, FnSig.lowerFun c N sig.args sig.ret (c.funVal f sig)⟩ ::
      lowerFunsAux c N (f + 1) sigs

private theorem lowerFunsAux_getElem? (c : Ctx) (N : Nat) :
    ∀ (sigs : List FnSig) (base i : Nat) {sig : FnSig},
      sigs[i]? = some sig →
      (lowerFunsAux c N base sigs)[i]? =
        some ⟨sig.lowerUflia, FnSig.lowerFun c N sig.args sig.ret (c.funVal (base + i) sig)⟩
  | [], _, _, _, h => by simp at h
  | _ :: _, base, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [lowerFunsAux]
  | _ :: sigs, base, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [lowerFunsAux, List.getElem?_cons_succ,
      lowerFunsAux_getElem? c N sigs (base + 1) i h]
    rw [show base + 1 + i = base + (i + 1) by omega]

private noncomputable abbrev Ctx.lowerUfliaCore (g : Goal) (c : Ctx) : Ctx :=
  let N := g.nodes.length
  { sorts := c.sorts
    funs := lowerFunsAux c N 0 g.funs
    vals := mkRArrayRange
      (fun k : Nat =>
        let s := g.srts.get k
        (⟨s.lowerUflia, Srt.upUflia c N s (c.get k s)⟩ : SVal (c.sorts.U)))
      0 N }

/-- Lower `c` to an uninterpreted-sort-free context for `g.lowerUfliaRaw` (identity when
`g.lowerUfliaRaw = g`). -/
private noncomputable def Ctx.lowerUfliaRaw (g : Goal) (c : Ctx) : Ctx :=
  if g.mixUflia && g.dts.isEmpty then c.lowerUfliaCore g else c

private theorem Ctx.get_mk (sorts : UTab) (funs : List (Σ sig : FnSig, sig.Val sorts.U))
    (vals : Lean.RArray (SVal sorts.U)) (k : Nat) (s : Srt) (v : s.carrier sorts.U)
    (h : vals.get k = ⟨s, v⟩) :
    (Ctx.mk sorts funs vals).get k s = v := by
  unfold Ctx.get; rw [h]; simp

private theorem Ctx.funVal_mk (sorts : UTab) (funs : List (Σ sig : FnSig, sig.Val sorts.U))
    (vals : Lean.RArray (SVal sorts.U)) (f : Nat) (sig : FnSig) (v : sig.Val sorts.U)
    (h : funs[f]? = some ⟨sig, v⟩) :
    (Ctx.mk sorts funs vals).funVal f sig = v := by
  unfold Ctx.funVal; rw [h]; simp

private theorem lowerUfliaCore_get {g : Goal} {c : Ctx} {k : Nat} {s : Srt}
    (hk : k < g.nodes.length) (hs : g.srts.get k = s) :
    (c.lowerUfliaCore g).get k s.lowerUflia = Srt.upUflia c g.nodes.length s (c.get k s) := by
  subst hs
  refine Ctx.get_mk _ _ _ k _ _ ?_
  have h := mkRArrayRange_get
    (fun i : Nat => (⟨(g.srts.get i).lowerUflia,
      Srt.upUflia c g.nodes.length (g.srts.get i) (c.get i (g.srts.get i))⟩ : SVal (c.sorts.U)))
    g.nodes.length 0 k hk
  rw [Nat.zero_add] at h
  exact h

private theorem lowerUfliaCore_get_bool {g : Goal} {c : Ctx} {k : Nat}
    (hk : k < g.nodes.length) (hs : g.srts.get k = .bool) :
    (c.lowerUfliaCore g).get k .bool = c.get k .bool :=
  lowerUfliaCore_get hk hs

private theorem lowerUfliaCore_get_int {g : Goal} {c : Ctx} {k : Nat}
    (hk : k < g.nodes.length) (hs : g.srts.get k = .int) :
    (c.lowerUfliaCore g).get k .int = c.get k .int :=
  lowerUfliaCore_get hk hs

private theorem lowerUfliaCore_get_bv {g : Goal} {c : Ctx} {k w : Nat}
    (hk : k < g.nodes.length) (hs : g.srts.get k = .bv w) :
    (c.lowerUfliaCore g).get k (.bv w) = c.get k (.bv w) :=
  lowerUfliaCore_get hk hs

private theorem lowerUfliaCore_funVal {g : Goal} {c : Ctx} {f : Nat} {sig : FnSig}
    (hf : g.funs[f]? = some sig) :
    (c.lowerUfliaCore g).funVal f sig.lowerUflia =
      FnSig.lowerFun c g.nodes.length sig.args sig.ret (c.funVal f sig) := by
  have h := lowerFunsAux_getElem? c g.nodes.length g.funs 0 f hf
  rw [Nat.zero_add] at h
  exact Ctx.funVal_mk _ _ _ f _ _ h

private theorem lowerUfliaCore_applyArgs {g : Goal} {c : Ctx} {k : Nat} {r : Srt}
    (hk : k ≤ g.nodes.length) :
    ∀ (ss : List Srt) (args : List Nat) (fn : FnSig.funCarrier c.sorts.U ss r),
      g.children k ss args = true →
      (c.lowerUfliaCore g).applyArgs (ss.map Srt.lowerUflia) args
        (FnSig.lowerFun c g.nodes.length ss r fn) =
      Srt.upUflia c g.nodes.length r (c.applyArgs ss args fn)
  | [], [], _, _ => rfl
  | s :: ss, a :: as, fn, hch => by
    simp only [Goal.children, Bool.and_eq_true] at hch
    obtain ⟨ha, hsa⟩ := child_spec hch.1
    have haN : a < g.nodes.length := Nat.lt_of_lt_of_le ha hk
    dsimp only [List.map, Ctx.applyArgs, FnSig.lowerFun]
    rw [lowerUfliaCore_get haN hsa, Srt.downUflia_upUflia_node haN s]
    exact lowerUfliaCore_applyArgs hk ss as (fn (c.get a s)) hch.2
  | [], _ :: _, _, hch | _ :: _, [], _, hch => by simp [Goal.children] at hch

private theorem lowerUfliaCore_nodeHolds {g : Goal} {c : Ctx} {k : Nat} {nd : Node}
    (hk : k < g.nodes.length) (hsort : g.nodeSorted k nd = true) (hH : nd.Holds c g.funs k) :
    nd.lowerUflia.Holds (c.lowerUfliaCore g) (g.funs.map FnSig.lowerUflia) k := by
  cases nd with
  | atom s => trivial
  | qall _ _ _ _ | qex _ _ _ _ => simp [Goal.nodeSorted] at hsort
  | app f args =>
    simp only [Goal.nodeSorted] at hsort
    cases hf : g.funs[f]? with
    | none => rw [hf] at hsort; cases hsort
    | some sig =>
      rw [hf] at hsort
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort
      have hmap : (g.funs.map FnSig.lowerUflia)[f]? = some sig.lowerUflia := by
        simp [hf]
      have hd1 : g.funs.getD f default = sig := funs_getD hf
      have hd2 : (g.funs.map FnSig.lowerUflia).getD f default = sig.lowerUflia := by
        simp [List.getD_eq_getElem?_getD, hmap]
      dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
      rw [hd1] at hH
      rw [hd2, lowerUfliaCore_funVal hf]
      change (c.lowerUfliaCore g).get k sig.ret.lowerUflia =
        (c.lowerUfliaCore g).applyArgs (sig.args.map Srt.lowerUflia) args
          (FnSig.lowerFun c g.nodes.length sig.args sig.ret (c.funVal f sig))
      rw [lowerUfliaCore_get hk hsort.1,
        lowerUfliaCore_applyArgs (Nat.le_of_lt hk) sig.args args _ hsort.2, hH]
  | tt | ff =>
    simp only [Goal.nodeSorted, decide_eq_true_eq] at hsort
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsort, hH]
  | not a =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨ha, hsa⟩ := child_spec hsort.2
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsort.1,
      lowerUfliaCore_get_bool (Nat.lt_trans ha hk) hsa, hH]
  | and a b | or a b | imp a b | iff a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsk,
      lowerUfliaCore_get_bool (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_bool (Nat.lt_trans hb hk) hsb, hH]
  | eq s a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    have haN := Nat.lt_trans ha hk
    have hbN := Nat.lt_trans hb hk
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsk, lowerUfliaCore_get haN hsa, lowerUfliaCore_get hbN hsb,
      Srt.upUflia_eq_node haN hbN s, hH]
  | intLit z =>
    simp only [Goal.nodeSorted, decide_eq_true_eq] at hsort
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_int hk hsort, hH]
  | neg a | mulLit _ a =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨ha, hsa⟩ := child_spec hsort.2
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_int hk hsort.1,
      lowerUfliaCore_get_int (Nat.lt_trans ha hk) hsa, hH]
  | add a b | sub a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_int hk hsk,
      lowerUfliaCore_get_int (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_int (Nat.lt_trans hb hk) hsb, hH]
  | le a b | lt a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsk,
      lowerUfliaCore_get_int (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_int (Nat.lt_trans hb hk) hsb, hH]
  | bvLit w val =>
    simp only [Goal.nodeSorted, decide_eq_true_eq] at hsort
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bv hk hsort, hH]
  | bvnot w a | bvneg w a =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨ha, hsa⟩ := child_spec hsort.2
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bv hk hsort.1,
      lowerUfliaCore_get_bv (Nat.lt_trans ha hk) hsa, hH]
  | bvand w a b | bvor w a b | bvxor w a b | bvadd w a b | bvsub w a b | bvmul w a b
  | bvudiv w a b | bvurem w a b | bvsdiv w a b | bvsrem w a b | bvsmod w a b
  | bvshl w a b | bvlshr w a b | bvashr w a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bv hk hsk,
      lowerUfliaCore_get_bv (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_bv (Nat.lt_trans hb hk) hsb, hH]
  | bvconcat w₁ w₂ a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bv hk hsk,
      lowerUfliaCore_get_bv (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_bv (Nat.lt_trans hb hk) hsb, hH]
  | bvult w a b | bvule w a b | bvslt w a b | bvsle w a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨hsk, ha⟩, hb⟩ := hsort
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool hk hsk,
      lowerUfliaCore_get_bv (Nat.lt_trans ha hk) hsa,
      lowerUfliaCore_get_bv (Nat.lt_trans hb hk) hsb, hH]
  | ite s p a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨⟨⟨hsk, hp⟩, ha⟩, hb⟩ := hsort
    obtain ⟨hp, hsp⟩ := child_spec hp
    obtain ⟨ha, hsa⟩ := child_spec ha
    obtain ⟨hb, hsb⟩ := child_spec hb
    dsimp only [Node.lowerUflia, Node.Holds] at hH ⊢
    rw [lowerUfliaCore_get_bool (Nat.lt_trans hp hk) hsp, lowerUfliaCore_get hk hsk,
      lowerUfliaCore_get (Nat.lt_trans ha hk) hsa, lowerUfliaCore_get (Nat.lt_trans hb hk) hsb]
    exact ⟨fun h => congrArg _ (hH.1 h), fun h => congrArg _ (hH.2 h)⟩

private theorem lowerUfliaCore_nodesHold {g : Goal} {c : Ctx} :
    ∀ (ns : List Node) (k : Nat),
      k + ns.length = g.nodes.length →
      g.nodesSorted k ns = true →
      NodesHold c g.funs k ns →
      NodesHold (c.lowerUfliaCore g) (g.funs.map FnSig.lowerUflia) k (ns.map Node.lowerUflia) ∧
        g.roots.all (g.child g.nodes.length .bool) = true
  | [], k, hlen, hsort, _ => by
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst hlen
    exact ⟨trivial, hsort⟩
  | nd :: ns, k, hlen, hsort, hH => by
    simp only [Goal.nodesSorted, withNat_eq, Bool.and_eq_true] at hsort
    have hk : k < g.nodes.length := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hrest, hroots⟩ := lowerUfliaCore_nodesHold ns (k + 1)
      (by simp only [List.length_cons] at hlen; omega) hsort.2 hH.2
    exact ⟨⟨lowerUfliaCore_nodeHolds hk hsort.1 hH.1, hrest⟩, hroots⟩

private theorem lowerUfliaCore_rootsHold {g : Goal} {c : Ctx} :
    ∀ (rs : List Nat),
      rs.all (g.child g.nodes.length .bool) = true →
      RootsHold c rs →
      RootsHold (c.lowerUfliaCore g) rs
  | [], _, _ => trivial
  | r :: rs, hok, hR => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hrLt, hrSrt⟩ := child_spec hok.1
    refine ⟨?_, lowerUfliaCore_rootsHold rs hok.2 hR.2⟩
    rw [lowerUfliaCore_get_bool hrLt hrSrt]
    exact hR.1

private theorem lowerUfliaRaw_holds (g : Goal) (c : Ctx) (hc : g.Holds c) :
    g.lowerUfliaRaw.Holds (c.lowerUfliaRaw g) := by
  unfold Goal.lowerUfliaRaw Ctx.lowerUfliaRaw
  split
  · rename_i hmix
    simp only [Goal.mixUflia, Bool.and_eq_true] at hmix
    obtain ⟨hnodes, hroots⟩ :=
      lowerUfliaCore_nodesHold g.nodes 0 (Nat.zero_add _) hmix.1.2 hc.1
    exact ⟨hnodes, lowerUfliaCore_rootsHold g.roots hroots hc.2⟩
  · exact hc

/-! ### Soundness of `Goal.addIntTri` -/

private def TriItem.Valid (c : Ctx) (N : Nat) : TriItem → Prop
  | .reuseEq eqId a b =>
    eqId < N ∧ a < N ∧ b < N ∧ c.get eqId .bool = (c.get a .int = c.get b .int)
  | .freshEq a b => a < N ∧ b < N

private theorem collectReuseEq_valid {g : Goal} {c : Ctx} {N : Nat} :
    ∀ (ns : List Node) (k : Nat),
      k + ns.length = N →
      g.nodesSorted k ns = true →
      NodesHold c g.funs k ns →
      ∀ item ∈ collectReuseEq g.roots k ns, item.Valid c N
  | [], _, _, _, _, _, hm => by simp [collectReuseEq] at hm
  | nd :: ns, k, hlen, hsort, hH, item, hm => by
    simp only [Goal.nodesSorted, withNat_eq, Bool.and_eq_true] at hsort
    have hk : k < N := by simp only [List.length_cons] at hlen; omega
    have hih := collectReuseEq_valid (N := N) ns (k + 1)
      (by simp only [List.length_cons] at hlen; omega) hsort.2 hH.2
    cases nd with
    | eq s a b =>
      cases s with
      | int =>
        simp only [collectReuseEq, withNat_eq] at hm
        split at hm
        · exact hih item hm
        · rcases List.mem_cons.mp hm with rfl | hm
          · simp only [Goal.nodeSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
            obtain ⟨⟨_, ha⟩, hb⟩ := hsort.1
            exact ⟨hk, Nat.lt_trans (child_spec ha).1 hk,
              Nat.lt_trans (child_spec hb).1 hk, hH.1⟩
          · exact hih item hm
      | bool | usort _ | bv _ | dt _ =>
        simp only [collectReuseEq, withNat_eq] at hm
        exact hih item hm
    | atom _ | app _ _ | tt | ff | not _ | and _ _ | or _ _ | imp _ _ | iff _ _
    | intLit _ | add _ _ | sub _ _ | neg _ | mulLit _ _ | le _ _ | lt _ _
    | bvLit _ _ | bvnot _ _ | bvneg _ _ | bvand _ _ _ | bvor _ _ _ | bvxor _ _ _
    | bvadd _ _ _ | bvsub _ _ _ | bvmul _ _ _ | bvudiv _ _ _ | bvurem _ _ _
    | bvsdiv _ _ _ | bvsrem _ _ _ | bvsmod _ _ _ | bvshl _ _ _ | bvlshr _ _ _
    | bvashr _ _ _ | bvconcat _ _ _ _ | bvult _ _ _ | bvule _ _ _
    | bvslt _ _ _ | bvsle _ _ _ | ite _ _ _ _ | qall _ _ _ _ | qex _ _ _ _ =>
      simp only [collectReuseEq, withNat_eq] at hm
      exact hih item hm

private theorem triItems_valid {g : Goal} {c : Ctx}
    (hsort : g.nodesSorted 0 g.nodes = true) (hH : NodesHold c g.funs 0 g.nodes) :
    ∀ item ∈ g.triItems g.nodes.length, item.Valid c g.nodes.length := by
  intro item hm
  simp only [Goal.triItems, List.mem_append] at hm
  rcases hm with hm | hm
  · exact collectReuseEq_valid g.nodes 0 (Nat.zero_add _) hsort hH item hm
  · simp only [List.mem_filterMap] at hm
    obtain ⟨⟨u, v⟩, _, hfm⟩ := hm
    split at hfm
    · rename_i hch
      cases hfm
      simp only [Bool.and_eq_true] at hch
      exact ⟨(child_spec hch.1).1, (child_spec hch.2).1⟩
    · cases hfm

private def triItemVals (c : Ctx) : TriItem → List (SVal c.sorts.U)
  | .reuseEq eqId a b =>
    let xa := c.get a .int
    let xb := c.get b .int
    [⟨.bool, xa < xb⟩, ⟨.bool, xb < xa⟩, ⟨.bool, xa < xb ∨ xb < xa⟩,
     ⟨.bool, c.get eqId .bool ∨ (xa < xb ∨ xb < xa)⟩]
  | .freshEq a b =>
    let xa := c.get a .int
    let xb := c.get b .int
    [⟨.bool, xa = xb⟩, ⟨.bool, xa < xb⟩, ⟨.bool, xb < xa⟩,
     ⟨.bool, xa < xb ∨ xb < xa⟩, ⟨.bool, xa = xb ∨ (xa < xb ∨ xb < xa)⟩]

private def triVals (c : Ctx) : List TriItem → List (SVal c.sorts.U)
  | [] => []
  | item :: rest => triItemVals c item ++ triVals c rest

private abbrev Ctx.extVals (c : Ctx) (N : Nat) (vs : List (SVal c.sorts.U)) : Ctx :=
  { sorts := c.sorts
    funs := c.funs
    vals := .branch N c.vals
      (mkRArrayRange (fun k => vs.getD (k - N) ⟨.bool, True⟩) N vs.length) }

private theorem extVals_funVal {c : Ctx} {N : Nat} {vs : List (SVal c.sorts.U)}
    (f : Nat) (sig : FnSig) :
    (c.extVals N vs).funVal f sig = c.funVal f sig := by
  revert vs; rcases c with ⟨sorts, funs, vals⟩; intro _
  unfold Ctx.funVal Ctx.extVals; dsimp only
  cases funs[f]? <;> rfl

private theorem extVals_get_lt {c : Ctx} {N k : Nat} {vs : List (SVal c.sorts.U)}
    (hk : k < N) (s : Srt) :
    (c.extVals N vs).get k s = c.get k s := by
  have hv : (c.extVals N vs).vals.get k = c.vals.get k := by
    change (Lean.RArray.branch N c.vals _).get k = c.vals.get k
    rw [Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
    simp only [hk, ↓reduceIte, ← Lean.RArray.get_eq_getImpl]
  conv => lhs; unfold Ctx.get
  conv => rhs; unfold Ctx.get
  rw [hv]

private theorem extVals_get_ge_bool {c : Ctx} {N j : Nat} {vs : List (SVal c.sorts.U)} {P : Prop}
    (hj : vs[j]? = some ⟨.bool, P⟩) :
    (c.extVals N vs).get (N + j) .bool = P := by
  have hjLt : j < vs.length := (List.getElem?_eq_some_iff.mp hj).1
  refine Ctx.get_mk _ _ _ (N + j) .bool P ?_
  rw [Lean.RArray.get_eq_getImpl]
  unfold Lean.RArray.getImpl
  simp only [show ¬ (N + j < N) by omega, ↓reduceIte, ← Lean.RArray.get_eq_getImpl]
  rw [mkRArrayRange_get _ vs.length N j hjLt]
  simp [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hj]

private theorem extVals_applyArgs {g : Goal} {c : Ctx} {N k : Nat} {vs : List (SVal c.sorts.U)}
    {r : Srt} (hk : k ≤ N) :
    ∀ (ss : List Srt) (args : List Nat) (fn : FnSig.funCarrier c.sorts.U ss r),
      g.children k ss args = true →
      (c.extVals N vs).applyArgs ss args fn = c.applyArgs ss args fn
  | [], [], _, _ => rfl
  | s :: ss, a :: as, fn, hch => by
    simp only [Goal.children, Bool.and_eq_true] at hch
    have haN : a < N := Nat.lt_of_lt_of_le (child_spec hch.1).1 hk
    dsimp only [Ctx.applyArgs]
    rw [extVals_get_lt haN s]
    exact extVals_applyArgs hk ss as (fn (c.get a s)) hch.2
  | [], _ :: _, _, hch | _ :: _, [], _, hch => by simp [Goal.children] at hch

private theorem extVals_nodeHolds {g : Goal} {c : Ctx} {N k : Nat} {vs : List (SVal c.sorts.U)}
    {nd : Node} (hk : k < N) (hsort : g.nodeSorted k nd = true) (hH : nd.Holds c g.funs k) :
    nd.Holds (c.extVals N vs) g.funs k := by
  cases nd with
  | atom _ => trivial
  | qall _ _ _ _ | qex _ _ _ _ => simp [Goal.nodeSorted] at hsort
  | app f args =>
    simp only [Goal.nodeSorted] at hsort
    cases hf : g.funs[f]? with
    | none => rw [hf] at hsort; cases hsort
    | some sig =>
      rw [hf] at hsort
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort
      dsimp only [Node.Holds] at hH ⊢
      rw [funs_getD hf] at hH ⊢
      rw [extVals_get_lt hk sig.ret,
        extVals_applyArgs (Nat.le_of_lt hk) sig.args args _ hsort.2, extVals_funVal]
      exact hH
  | tt | ff | intLit _ | bvLit _ _ =>
    dsimp only [Node.Holds] at hH ⊢
    rwa [extVals_get_lt hk]
  | not a | neg a | mulLit _ a | bvnot _ a | bvneg _ a =>
    simp only [Goal.nodeSorted, Bool.and_eq_true] at hsort
    have haN := Nat.lt_trans (child_spec hsort.2).1 hk
    dsimp only [Node.Holds] at hH ⊢
    rwa [extVals_get_lt hk, extVals_get_lt haN]
  | and a b | or a b | imp a b | iff a b | eq _ a b | add a b | sub a b | le a b | lt a b
  | bvand _ a b | bvor _ a b | bvxor _ a b | bvadd _ a b | bvsub _ a b | bvmul _ a b
  | bvudiv _ a b | bvurem _ a b | bvsdiv _ a b | bvsrem _ a b | bvsmod _ a b
  | bvshl _ a b | bvlshr _ a b | bvashr _ a b | bvconcat _ _ a b
  | bvult _ a b | bvule _ a b | bvslt _ a b | bvsle _ a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true] at hsort
    have haN := Nat.lt_trans (child_spec hsort.1.2).1 hk
    have hbN := Nat.lt_trans (child_spec hsort.2).1 hk
    dsimp only [Node.Holds] at hH ⊢
    rwa [extVals_get_lt hk, extVals_get_lt haN, extVals_get_lt hbN]
  | ite _ p a b =>
    simp only [Goal.nodeSorted, Bool.and_eq_true] at hsort
    have hpN := Nat.lt_trans (child_spec hsort.1.1.2).1 hk
    have haN := Nat.lt_trans (child_spec hsort.1.2).1 hk
    have hbN := Nat.lt_trans (child_spec hsort.2).1 hk
    dsimp only [Node.Holds] at hH ⊢
    rwa [extVals_get_lt hk, extVals_get_lt hpN, extVals_get_lt haN, extVals_get_lt hbN]

private theorem extVals_nodesHold {g : Goal} {c : Ctx} {N : Nat} {vs : List (SVal c.sorts.U)} :
    ∀ (ns : List Node) (k : Nat),
      k + ns.length = N →
      g.nodesSorted k ns = true →
      NodesHold c g.funs k ns →
      NodesHold (c.extVals N vs) g.funs k ns ∧ g.roots.all (g.child N .bool) = true
  | [], k, hlen, hsort, _ => by
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst hlen
    exact ⟨trivial, hsort⟩
  | nd :: ns, k, hlen, hsort, hH => by
    simp only [Goal.nodesSorted, withNat_eq, Bool.and_eq_true] at hsort
    have hk : k < N := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hrest, hroots⟩ := extVals_nodesHold (N := N) ns (k + 1)
      (by simp only [List.length_cons] at hlen; omega) hsort.2 hH.2
    exact ⟨⟨extVals_nodeHolds hk hsort.1 hH.1, hrest⟩, hroots⟩

private theorem extVals_rootsHold {g : Goal} {c : Ctx} {N : Nat} {vs : List (SVal c.sorts.U)} :
    ∀ (rs : List Nat),
      rs.all (g.child N .bool) = true →
      RootsHold c rs →
      RootsHold (c.extVals N vs) rs
  | [], _, _ => trivial
  | r :: rs, hok, hR => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have hrN := (child_spec hok.1).1
    refine ⟨?_, extVals_rootsHold rs hok.2 hR.2⟩
    rw [extVals_get_lt hrN .bool]
    exact hR.1

private theorem nodesHold_append_local {c : Ctx} {funs : List FnSig} :
    ∀ (xs ys : List Node) (k : Nat),
      NodesHold c funs k xs → NodesHold c funs (k + xs.length) ys →
      NodesHold c funs k (xs ++ ys)
  | [], ys, k, _, hy => by simpa using hy
  | _ :: xs, ys, k, hx, hy =>
    ⟨hx.1, nodesHold_append_local xs ys (k + 1) hx.2
      (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hy)⟩

private theorem rootsHold_append_local {c : Ctx} :
    ∀ (xs ys : List Nat), RootsHold c xs → RootsHold c ys → RootsHold c (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: xs, ys, hx, hy => ⟨hx.1, rootsHold_append_local xs ys hx.2 hy⟩

private theorem getElem?_mid {α : Type} (pre mid suf : List α) {i : Nat} {x : α}
    (h : mid[i]? = some x) :
    (pre ++ (mid ++ suf))[pre.length + i]? = some x := by
  have hi : i < mid.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, h]

private theorem int_tri (x y : Int) : x = y ∨ (x < y ∨ y < x) := by omega

private theorem buildTriNodes_holds {c : Ctx} {funs : List FnSig} {N : Nat}
    {vs : List (SVal c.sorts.U)} :
    ∀ (items : List TriItem) (pre : List (SVal c.sorts.U)),
      vs = pre ++ triVals c items →
      (∀ item ∈ items, item.Valid c N) →
      NodesHold (c.extVals N vs) funs (N + pre.length) (buildTriNodes (N + pre.length) items).1 ∧
        RootsHold (c.extVals N vs) (buildTriNodes (N + pre.length) items).2
  | [], _, _, _ => ⟨trivial, trivial⟩
  | .reuseEq eqId a b :: rest, pre, hvs, hval => by
    obtain ⟨heqLt, haLt, hbLt, heqVal⟩ := hval _ List.mem_cons_self
    let mid := triItemVals c (.reuseEq eqId a b)
    have hvs' : vs = pre ++ (mid ++ triVals c rest) := by simpa [triVals, mid] using hvs
    have hg0 : (c.extVals N vs).get (N + pre.length) .bool = (c.get a .int < c.get b .int) := by
      rw [show N + pre.length = N + (pre.length + 0) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 0) rfl)
    have hg1 : (c.extVals N vs).get (N + pre.length + 1) .bool = (c.get b .int < c.get a .int) := by
      rw [show N + pre.length + 1 = N + (pre.length + 1) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 1) rfl)
    have hg2 : (c.extVals N vs).get (N + pre.length + 2) .bool =
        (c.get a .int < c.get b .int ∨ c.get b .int < c.get a .int) := by
      rw [show N + pre.length + 2 = N + (pre.length + 2) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 2) rfl)
    have hg3 : (c.extVals N vs).get (N + pre.length + 3) .bool =
        (c.get eqId .bool ∨ (c.get a .int < c.get b .int ∨ c.get b .int < c.get a .int)) := by
      rw [show N + pre.length + 3 = N + (pre.length + 3) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 3) rfl)
    have hih := buildTriNodes_holds (funs := funs) rest (pre ++ mid)
      (by simpa [List.append_assoc] using hvs')
      (fun it hit => hval it (List.mem_cons_of_mem _ hit))
    have hlen : N + (pre ++ mid).length = N + pre.length + 4 := by
      simp only [List.length_append, List.length_cons, List.length_nil, mid, triItemVals]; omega
    rw [hlen] at hih
    simp only [buildTriNodes, withNat_eq, show N + pre.length + 1 + 1 = N + pre.length + 2 by omega,
      show N + pre.length + 2 + 1 = N + pre.length + 3 by omega,
      show N + pre.length + 3 + 1 = N + pre.length + 4 by omega]
    refine ⟨⟨?_, ?_, ?_, ?_, hih.1⟩, ⟨?_, hih.2⟩⟩
    · dsimp only [Node.Holds]; rw [hg0, extVals_get_lt haLt, extVals_get_lt hbLt]
    · dsimp only [Node.Holds]; rw [hg1, extVals_get_lt hbLt, extVals_get_lt haLt]
    · dsimp only [Node.Holds]; rw [hg2, hg0, hg1]
    · dsimp only [Node.Holds]; rw [hg3, extVals_get_lt heqLt, hg2]
    · rw [hg3, heqVal]; exact int_tri (c.get a .int) (c.get b .int)
  | .freshEq a b :: rest, pre, hvs, hval => by
    obtain ⟨haLt, hbLt⟩ := hval _ List.mem_cons_self
    let mid := triItemVals c (.freshEq a b)
    have hvs' : vs = pre ++ (mid ++ triVals c rest) := by simpa [triVals, mid] using hvs
    have hg0 : (c.extVals N vs).get (N + pre.length) .bool = (c.get a .int = c.get b .int) := by
      rw [show N + pre.length = N + (pre.length + 0) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 0) rfl)
    have hg1 : (c.extVals N vs).get (N + pre.length + 1) .bool = (c.get a .int < c.get b .int) := by
      rw [show N + pre.length + 1 = N + (pre.length + 1) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 1) rfl)
    have hg2 : (c.extVals N vs).get (N + pre.length + 2) .bool = (c.get b .int < c.get a .int) := by
      rw [show N + pre.length + 2 = N + (pre.length + 2) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 2) rfl)
    have hg3 : (c.extVals N vs).get (N + pre.length + 3) .bool =
        (c.get a .int < c.get b .int ∨ c.get b .int < c.get a .int) := by
      rw [show N + pre.length + 3 = N + (pre.length + 3) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 3) rfl)
    have hg4 : (c.extVals N vs).get (N + pre.length + 4) .bool =
        (c.get a .int = c.get b .int ∨
          (c.get a .int < c.get b .int ∨ c.get b .int < c.get a .int)) := by
      rw [show N + pre.length + 4 = N + (pre.length + 4) by omega]
      exact extVals_get_ge_bool (hvs' ▸ getElem?_mid pre mid _ (i := 4) rfl)
    have hih := buildTriNodes_holds (funs := funs) rest (pre ++ mid)
      (by simpa [List.append_assoc] using hvs')
      (fun it hit => hval it (List.mem_cons_of_mem _ hit))
    have hlen : N + (pre ++ mid).length = N + pre.length + 5 := by
      simp only [List.length_append, List.length_cons, List.length_nil, mid, triItemVals]; omega
    rw [hlen] at hih
    simp only [buildTriNodes, withNat_eq, show N + pre.length + 1 + 1 = N + pre.length + 2 by omega,
      show N + pre.length + 2 + 1 = N + pre.length + 3 by omega,
      show N + pre.length + 3 + 1 = N + pre.length + 4 by omega,
      show N + pre.length + 4 + 1 = N + pre.length + 5 by omega]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, hih.1⟩, ⟨?_, hih.2⟩⟩
    · dsimp only [Node.Holds]; rw [hg0, extVals_get_lt haLt, extVals_get_lt hbLt]
    · dsimp only [Node.Holds]; rw [hg1, extVals_get_lt haLt, extVals_get_lt hbLt]
    · dsimp only [Node.Holds]; rw [hg2, extVals_get_lt hbLt, extVals_get_lt haLt]
    · dsimp only [Node.Holds]; rw [hg3, hg1, hg2]
    · dsimp only [Node.Holds]; rw [hg4, hg0, hg3]
    · rw [hg4]; exact int_tri (c.get a .int) (c.get b .int)

private def Ctx.addIntTri (g : Goal) (c : Ctx) : Ctx :=
  if g.bvWidths.isEmpty && decide (g.nU = 0) && g.hasInt && g.nodesSorted 0 g.nodes then
    let N := g.nodes.length
    match g.triItems N with
    | [] => c
    | items => c.extVals N (triVals c items)
  else c

private theorem addIntTri_holds (g : Goal) (c : Ctx) (hc : g.Holds c) :
    g.addIntTri.Holds (c.addIntTri g) := by
  unfold Goal.addIntTri Ctx.addIntTri
  split
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    dsimp only
    cases hitems : g.triItems g.nodes.length with
    | nil => exact hc
    | cons item rest =>
      dsimp only
      obtain ⟨hBaseN, hRootsOk⟩ :=
        extVals_nodesHold (vs := triVals c (item :: rest)) g.nodes 0 (Nat.zero_add _) hcond.2 hc.1
      have hBaseR :=
        extVals_rootsHold (vs := triVals c (item :: rest)) g.roots hRootsOk hc.2
      have hValid : ∀ it ∈ item :: rest, it.Valid c g.nodes.length := by
        rw [← hitems]
        exact triItems_valid hcond.2 hc.1
      obtain ⟨hExtraN, hExtraR⟩ :=
        buildTriNodes_holds (funs := g.funs) (N := g.nodes.length)
          (vs := triVals c (item :: rest)) (item :: rest) [] (by simp) hValid
      simp only [List.length_nil, Nat.add_zero] at hExtraN hExtraR
      exact ⟨nodesHold_append_local g.nodes _ 0 hBaseN (by simpa using hExtraN),
        rootsHold_append_local g.roots _ hBaseR hExtraR⟩
  · exact hc

/-- Lower `c` to an uninterpreted-sort-free context for `g.lowerUflia` (with values for any
appended `Int` trichotomy nodes). -/
noncomputable def Ctx.lowerUflia (g : Goal) (c : Ctx) : Ctx :=
  (c.lowerUfliaRaw g).addIntTri g.lowerUfliaRaw

/-- Finite-image `usort → Int` lowering (plus `Int` trichotomy pre-assertion) preserves
`Goal.Holds`. -/
theorem lowerUflia_holds (g : Goal) (c : Ctx) (hc : g.Holds c) :
    g.lowerUflia.Holds (c.lowerUflia g) :=
  addIntTri_holds g.lowerUfliaRaw (c.lowerUfliaRaw g) (lowerUfliaRaw_holds g c hc)

#assert_std3 encode_model
#assert_std3 encode_sound
#assert_std3 encode_sound_of_nil
#assert_std3 lowerUflia_holds

end -- public section

end LeanQbe.T.Examples.Sundance.Tactic
