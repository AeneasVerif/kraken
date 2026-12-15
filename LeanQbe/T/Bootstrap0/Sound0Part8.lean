module

public import LeanQbe.T.Bootstrap0.Sound0Part7

/-!
# Bootstrap Stage B (`Sound0Part8`): `.group` Preparation & Precondition Helpers

Contains group-label, target-slot, `prePushGroup0` `defScope`/`uses` helpers,
`regaPrepGroup0_spec`, and `regaStep0_group_pre` for the `.group` / lockstep proofs
completed in `Sound0Part9a`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T

private theorem lt32_of_lt31_8 {n : Nat} (h : n < 2 ^ 31) : n < 2 ^ 32 := Nat.lt_trans h (by decide)
private theorem lt31_of_lt30_8 {n : Nat} (h : n < 2 ^ 30) : n < 2 ^ 31 := Nat.lt_trans h (by decide)
private theorem add_lt_left8 {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem add_le_left8 {a b c : Nat} (h : a + b = c) : a ≤ c := h ▸ Nat.le_add_right a b
private theorem add_add_lt_left8 {a b c d : Nat} (h : a + (b + c) < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right b c) a) h
private theorem add_add_lt8 {a b c d : Nat} (h : a + (b + c) < d) : a + b + c < d := by
  rwa [Nat.add_assoc]
private theorem add_le_lt8 {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 a) h2
private theorem add_succ_comm8 (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_comm b 1, ← Nat.add_assoc]
private theorem add_swap3_8 (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]
private theorem add_swap_bc8 (a b c d : Nat) : a + (b + c + d) = a + (c + (b + d)) := by
  rw [Nat.add_assoc b c d, add_swap3_8 b c d]
private theorem pos_of_sub_eq_zero8 {a b : Nat} (ha : 0 < a) (hz : a - b = 0) : 0 < b :=
  Nat.lt_of_lt_of_le ha (Nat.le_of_sub_eq_zero hz)
private theorem argUses0_le_one8 (vid : UInt32) (venv : List UInt32) (c : Arg0) :
    argUses0 vid venv c ≤ 1 := by
  cases c with
  | var idx =>
    dsimp only [argUses0]
    by_cases h : listGetU32 venv idx = vid <;> simp only [h, ↓reduceIte]
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1
  | immBool _ | immBits _ _ => exact Nat.zero_le 1
private theorem regaPrependLbl0_fields8 (cur : RegaTask0) (st : RegaSt0) (ctrl : CtrlSt0) :
    (regaPrependLbl0 cur st ctrl).nextVid = st.nextVid ∧
    (regaPrependLbl0 cur st ctrl).maxSlots = st.maxSlots ∧
    (regaPrependLbl0 cur st ctrl).vslot = st.vslot ∧
    (regaPrependLbl0 cur st ctrl).remUses = st.remUses := by
  dsimp only [regaPrependLbl0]
  by_cases h0 : cur.lblId = 0 <;> simp only [h0, ↓reduceIte] <;>
    exact ⟨trivial, trivial, trivial, trivial⟩
private theorem list_getElem_of_eq8 {α : Type} {xs ys : List α} (heq : xs = ys) {i : Nat}
    (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by subst heq; rfl
private theorem sc_jnz_ub8 {s t e r len : Nat} (ht : 1 ≤ t) (he : 1 ≤ e) (hr : len ≤ r)
    (h : s + 2 * (1 + t + e + r) < 2 ^ 31 + 2 * (len + 1)) : s + 2 < 2 ^ 31 := by omega
private theorem sc_jnz_inv8 {s t e r len : Nat}
    (h : s + 2 * (1 + t + e + r) < 2 ^ 31 + 2 * (len + 1)) :
    s + 2 + 2 * (e + (t + r)) < 2 ^ 31 + 2 * (len + 1 + 1) := by omega
private theorem ctrl_nl_jnz_ub8 {nl t e r len : Nat} (ht : 1 ≤ t) (he : 1 ≤ e) (hr : len ≤ r)
    (h : nl + (1 + t + e + r) < 2 ^ 31 + (len + 1)) : nl + 1 < 2 ^ 31 := by omega
private theorem ctrl_nl_jnz_inv8 {nl t e r len : Nat}
    (h : nl + (1 + t + e + r) < 2 ^ 31 + (len + 1)) :
    nl + 1 + (e + (t + r)) < 2 ^ 31 + (len + 1 + 1) := by omega
private theorem sc_grp_ub8 {s bl b k r len : Nat} (hb : bl ≤ b) (hk : 1 ≤ k) (hr : len ≤ r)
    (h : s + 2 * (1 + b + k + r) < 2 ^ 31 + 2 * (len + 1)) : s + bl + 1 < 2 ^ 31 := by omega
private theorem sc_grp_inv8 {s bl b k r len : Nat}
    (h : s + 2 * (1 + b + k + r) < 2 ^ 31 + 2 * (len + 1)) :
    s + bl + 1 + 2 * (k + (b + r)) < 2 ^ 31 + 2 * (bl + len + 1) := by omega

private theorem list_nodup_append_of {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a ∈ xs, a ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hdisj => by
    obtain ⟨hx1, hx2⟩ := List.nodup_cons.mp hx
    refine List.nodup_cons.mpr ⟨fun hm => ?_, list_nodup_append_of hx2 hy
      fun a ha => hdisj a (List.mem_cons_of_mem _ ha)⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hx1 h1
    · exact hdisj x List.mem_cons_self h2

theorem list_nodup_getD_ne {α : Type} :
    ∀ {xs : List α} {d : α} {i j : Nat},
      xs.Nodup → i < xs.length → j < xs.length → i ≠ j → xs.getD i d ≠ xs.getD j d
  | x :: xs, d, 0, j + 1, hx, _, hj, _ => by
    obtain ⟨hx1, _⟩ := List.nodup_cons.mp hx
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    dsimp only [List.getD]; simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_eq_getElem hj', Option.getD_some]
    intro he; exact hx1 (he ▸ List.getElem_mem hj')
  | x :: xs, d, i + 1, 0, hx, hi, _, _ => by
    obtain ⟨hx1, _⟩ := List.nodup_cons.mp hx
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    dsimp only [List.getD]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getElem?_eq_getElem hi', Option.getD_some]
    intro he; exact hx1 (he.symm ▸ List.getElem_mem hi')
  | x :: xs, d, i + 1, j + 1, hx, hi, hj, hne => by
    obtain ⟨_, hx2⟩ := List.nodup_cons.mp hx
    dsimp only [List.getD]; rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact list_nodup_getD_ne hx2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      (fun h => hne (congrArg Nat.succ h))
  | [], _, i, _, _, hi, _, _ => False.elim (Nat.not_lt_zero i hi)
  | _ :: _, _, 0, 0, _, _, _, hne => absurd rfl hne

private theorem regaStep0_jnz_pre {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {c : Arg0} {t e : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hpn_j : curPre.node = .jnz c t e) (hpv : curPre.venv = cur.venv)
    (hvlen : cur.venv.length = mCur.vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwft : WfNode0 ctx mCur.vT mCur.lT t) (hwfe : WfNode0 ctx mCur.vT mCur.lT e)
    (hfitt : t.sigLensFitU32 = true) (hfite : e.sigLensFitU32 = true)
    (hnbt : t.noNegBool = true) (hnbe : e.noNegBool = true) :
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    out = PreOut0.mk preSt1 (nextSc + 2)
      (PreItem0.mk e curPre.venv (nextSc + 1) :: PreItem0.mk t curPre.venv nextSc :: restPre) ∧
    PreWorkInv0 ctx out.nextScope out.st out.work ∧
    (preRunAux0 (UInt32.ofNat (workNodeCount0 (out.work.map PreItem0.node)))
      out.nextScope out.st out.work).2 = preRes := by
  intro preSt1 out
  have hp_inv := h.pre_inv.items_ok curPre List.mem_cons_self
  obtain ⟨vT', lT', hvlen', hvlt', hwf', _, _⟩ := hp_inv
  have hst1 := preNoteNode0_spec curPre.scope curPre.venv curPre.node preSt
    h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz hvlt'
    (hvlen' ▸ wfNode0_nodeArgsInVenv0 hwf')
    (fun v hv => lt32_of_lt31_8 (add_add_lt_left8 (h.pre_inv.uses_bound v hv)))
    (fun v hv => Nat.lt_trans (h.pre_inv.defScope_lt v hv) (UInt32.toNat_lt nextSc))
    h.pre_inv.escaped_bit
  dsimp only at hst1
  have hout : out = PreOut0.mk preSt1 (nextSc + 2)
      (PreItem0.mk e curPre.venv (nextSc + 1) ::
        PreItem0.mk t curPre.venv nextSc :: restPre) := by
    dsimp only [out, preStepPush0]; rw [hpn_j]; rfl
  have hsc_ub : nextSc.toNat + 2 * (1 + nodeCount0 t + nodeCount0 e +
      workNodeCount0 (restPre.map PreItem0.node)) < 2 ^ 31 + 2 * (restPre.length + 1) ∧
      1 + nodeCount0 t + nodeCount0 e + workNodeCount0 (restPre.map PreItem0.node) < 2 ^ 30 := by
    have hb := h.pre_inv.nextSc_bound
    rw [List.map_cons, List.length_cons, hpn_j] at hb
    dsimp only [workNodeCount0, nodeCount0] at hb; exact hb
  have hsc2_lt : nextSc.toNat + 2 < 2 ^ 31 :=
    sc_jnz_ub8 (nodeCount0_pos t) (nodeCount0_pos e) (workPreNodeCount0_ge_len restPre) hsc_ub.1
  have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 :=
    u32_add1_toNat7 (lt32_of_lt31_8 (add_le_lt8 (by decide) hsc2_lt))
  have hsc2 : (nextSc + 2).toNat = nextSc.toNat + 2 :=
    u32_add_ofNat_lt7 (m := 2) (lt32_of_lt31_8 hsc2_lt)
  have hrest_nodup : (restPre.map PreItem0.scope).Nodup :=
    (List.nodup_cons.mp h.pre_inv.scopes_nodup).2
  have hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat := fun p hp =>
    h.pre_inv.scopes_lt p (List.mem_cons_of_mem _ hp)
  have hnd_scopes : ([nextSc + 1, nextSc] ++ restPre.map PreItem0.scope).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrest_nodup⟩⟩
    · intro hm; rcases List.mem_cons.mp hm with h1 | h1
      · exact Nat.ne_of_gt (hsc1.symm ▸ Nat.lt_succ_self _) (congrArg UInt32.toNat h1)
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
        exact Nat.ne_of_lt (Nat.lt_trans (hrest_lt p hp) (hsc1.symm ▸ Nat.lt_succ_self _))
          (congrArg UInt32.toNat hpe)
    · intro hm; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact Nat.ne_of_lt (hrest_lt p hp) (congrArg UInt32.toNat hpe)
  have hpre_inv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨hst1.1 ▸ hst1.2.1.symm ▸ h.pre_inv.defScope_sz,
      hst1.1 ▸ hst1.2.2.1, hst1.1 ▸ hst1.2.2.2.1,
      fun v hv => by
        rw [hst1.2.1, hsc2]
        exact Nat.lt_of_lt_of_le (h.pre_inv.defScope_lt v (hst1.1 ▸ hv)) (Nat.le_add_right _ 2),
      fun v hv => hst1.2.2.2.2.1 v (hst1.1 ▸ hv),
      by simpa only [List.map_cons, List.cons_append, List.nil_append] using hnd_scopes,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · dsimp only; rw [hsc1, hsc2]; exact Nat.lt_succ_self _
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · dsimp only; rw [hsc2]; exact Nat.lt_add_of_pos_right (by decide)
          · rw [hsc2]; exact Nat.lt_of_lt_of_le (hrest_lt p hp2) (Nat.le_add_right _ 2),
      fun p hp => by
        rw [hst1.1]; rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨mCur.vT, mCur.lT, hpv ▸ hvlen,
            fun v hm => h.st_nv ▸ hvlt v (hpv ▸ hm), hwfe, hfite, hnbe⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact ⟨mCur.vT, mCur.lT, hpv ▸ hvlen,
              fun v hm => h.st_nv ▸ hvlt v (hpv ▸ hm), hwft, hfitt, hnbt⟩
          · exact h.pre_inv.items_ok p (List.mem_cons_of_mem _ hp2),
      by rw [hst1.1]; have hb := h.pre_inv.nextVid_bound
         rw [List.map_cons, hpn_j] at hb; simp only [List.map_cons]
         dsimp only [workBinderCount0, binderCount0] at hb ⊢
         rwa [← add_swap_bc8],
      ⟨by simp only [List.map_cons, List.length_cons]; dsimp only [workNodeCount0]; rw [hsc2]
          exact sc_jnz_inv8 hsc_ub.1,
       by simp only [List.map_cons]; dsimp only [workNodeCount0]
          have h1 : nodeCount0 e + (nodeCount0 t + workNodeCount0 (restPre.map PreItem0.node)) ≤
              1 + nodeCount0 t + nodeCount0 e + workNodeCount0 (restPre.map PreItem0.node) := by
            rw [Nat.add_assoc (1 + nodeCount0 t), Nat.add_assoc 1, add_swap3_8 (nodeCount0 t)]
            exact Nat.le_add_left _ 1
          exact Nat.lt_of_le_of_lt h1 hsc_ub.2⟩,
      by have hb := h.pre_inv.argCount_bound
         rw [List.map_cons, hpn_j] at hb; simp only [List.map_cons]
         dsimp only [workArgCount0, argCount0] at hb ⊢
         have h1 : argCount0 e + (argCount0 t + workArgCount0 (restPre.map PreItem0.node)) ≤
             1 + argCount0 t + argCount0 e + workArgCount0 (restPre.map PreItem0.node) := by
           rw [Nat.add_assoc (1 + argCount0 t), Nat.add_assoc 1, add_swap3_8 (argCount0 t)]
           exact Nat.le_add_left _ 1
         exact Nat.lt_of_le_of_lt h1 hb,
      fun v hv => by
        rw [hst1.1] at hv
        have hv1 := hst1.2.2.2.2.2 v hv
        have hau := argUses0_le_one8 (UInt32.ofNat v) curPre.venv c
        have hb := h.pre_inv.uses_bound v hv
        rw [List.map_cons, hpn_j] at hb; dsimp only [workArgCount0, argCount0] at hb
        have hsum : argUses0 (UInt32.ofNat v) curPre.venv c +
            (argCount0 e + (argCount0 t + workArgCount0 (restPre.map PreItem0.node))) ≤
            1 + argCount0 t + argCount0 e + workArgCount0 (restPre.map PreItem0.node) := by
          rw [Nat.add_assoc (1 + argCount0 t), Nat.add_assoc 1, add_swap3_8 (argCount0 t)]
          exact Nat.add_le_add_right hau _
        by_cases hsc : preSt.defScope.getD v 0 = curPre.scope.toNat
        · simp only [hsc, ↓reduceIte] at hv1
          rw [hv1.1]; dsimp only [nodeArgsUses0]; rw [hpn_j]; dsimp only [nodeArgsUses0]
          simp only [List.map_cons]; dsimp only [workArgCount0]; rw [Nat.add_assoc]
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hsum _) hb
        · simp only [hsc, ↓reduceIte] at hv1
          rw [hv1.1]; simp only [List.map_cons]; dsimp only [workArgCount0]
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_left
            (Nat.le_trans (Nat.le_add_left _ _) hsum) _) hb⟩
  exact ⟨hout, hpre_inv', preRun_step_eq7 (lt31_of_lt30_8 h.pre_inv.nextSc_bound.2) h.pre_run⟩

private theorem regaStep0_jnz_rel {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {c : Arg0} {t e : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hnd : cur.node = .jnz c t e) (hpn_j : curPre.node = .jnz c t e)
    (hpv : curPre.venv = cur.venv) (hvlen : cur.venv.length = mCur.vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwf : WfNode0 ctx mCur.vT mCur.lT cur.node)
    (hpool : SlotPoolInv0 cur.freeSlots cur.nextSlot st.maxSlots (preRes.nextVid.toNat + fnMaxJump))
    (hwait : ∀ info ∈ mCur.gl, info.waiting = true →
      (∀ s ∈ info.tgts, s.toNat < cur.nextSlot.toNat ∧ s ∉ cur.freeSlots) ∧
      (∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
        arrGetU0 st.vslot (UInt32.ofNat v) ∉ info.tgts))
    (hlive : ∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
      (arrGetU0 st.vslot (UInt32.ofNat v)).toNat < cur.nextSlot.toNat ∧
      arrGetU0 st.vslot (UInt32.ofNat v) ∉ cur.freeSlots ∧
      ∀ w < st.nextVid.toNat, w ≠ v → LiveInTask0 preRes.escaped preSt st curPre cur w →
        arrGetU0 st.vslot (UInt32.ofNat w) ≠ arrGetU0 st.vslot (UInt32.ofNat v))
    (hpr_noesc : ∀ v < preSt.nextVid.toNat, preRes.escaped.getD v 0 = 0 →
      ∀ p ∈ curPre :: restPre,
        if p.scope.toNat = preSt.defScope.getD v 0 then
          astUses0 (UInt32.ofNat v) p.venv preSt.nextVid p.node =
            spineUses0 (UInt32.ofNat v) p.venv preSt.nextVid p.node
        else astUses0 (UInt32.ofNat v) p.venv preSt.nextVid p.node = 0) :
    let st0 := regaPrependLbl0 cur st ctrl
    let rel := releaseArg0 preRes.escaped st0.vslot cur.venv ⟨st0.remUses, cur.freeSlots⟩ c
    rel.remUses.size = preRes.nextVid.toNat ∧
    rel.free.Nodup ∧ (∀ s ∈ rel.free, s.toNat < cur.nextSlot.toNat) ∧
    (∀ v < preRes.nextVid.toNat, rel.remUses.getD v 0 =
      if preRes.escaped.getD v 0 = 0 then
        st0.remUses.getD v 0 - argUses0 (UInt32.ofNat v) cur.venv c
      else st0.remUses.getD v 0) ∧
    (∀ s, s ∈ rel.free ↔ s ∈ cur.freeSlots ∨
      (∃ v < preRes.nextVid.toNat, ActiveDefScope0 preSt (curPre :: restPre) v ∧
        preRes.escaped.getD v 0 = 0 ∧ 0 < st0.remUses.getD v 0 ∧ rel.remUses.getD v 0 = 0 ∧
        s = arrGetU0 st0.vslot (UInt32.ofNat v))) ∧
    (∀ v < st.nextVid.toNat, preRes.escaped.getD v 0 = 1 → UInt32.ofNat v ∈ cur.venv →
      arrGetU0 st.vslot (UInt32.ofNat v) ∉ rel.free) ∧
    (∀ info ∈ mCur.gl, info.waiting = true → ∀ s ∈ info.tgts, s ∉ rel.free) := by
  intro st0 rel
  have hst0_eqs := regaPrependLbl0_fields8 cur st ctrl
  have hst_le_res : st.nextVid.toNat ≤ preRes.nextVid.toNat := add_le_left8 h.preRes_uses_lt_bd
  have hva_c : ∀ idx, c = .var idx → idx.toNat < cur.venv.length := by
    have hva := wfNode0_nodeArgsInVenv0 hwf; rw [← hvlen, hnd] at hva; exact hva
  have hscope_of_pos : ∀ v < preSt.nextVid.toNat, preRes.escaped.getD v 0 = 0 →
      0 < argUses0 (UInt32.ofNat v) cur.venv c →
      curPre.scope.toNat = preSt.defScope.getD v 0 := fun v hv hesc hpos => by
    by_cases he : curPre.scope.toNat = preSt.defScope.getD v 0
    · exact he
    · exfalso
      have h0 := hpr_noesc v hv hesc curPre List.mem_cons_self
      simp only [he, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
      exact Nat.ne_of_gt hpos (nodeArgsUses0_zero_of_astZero h0)
  have harg_zero_of_ge : ∀ v, st.nextVid.toNat ≤ v → v < preRes.nextVid.toNat →
      argUses0 (UInt32.ofNat v) cur.venv c = 0 := fun v hge hv => by
    cases c with
    | immBool _ | immBits _ _ => rfl
    | var idx =>
      dsimp only [argUses0]
      have hlt := hvlt (listGetU32 cur.venv idx)
        (listGetU32_eq_listGetD cur.venv idx ▸ listGetD_mem (hva_c idx rfl))
      have hne : listGetU32 cur.venv idx ≠ UInt32.ofNat v := fun he => by
        have hn := congrArg UInt32.toNat he
        rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (lt32_of_lt31_8 h.preRes_nv))] at hn
        exact Nat.not_lt_of_ge hge (hn ▸ hlt)
      simp only [hne, ↓reduceIte]
  have hrel := releaseArg0_spec preRes.escaped st0.vslot cur.venv ⟨st0.remUses, cur.freeSlots⟩ c
    preRes.nextVid.toNat cur.nextSlot (Nat.le_of_lt (lt32_of_lt31_8 h.preRes_nv))
    (ActiveDefScope0 preSt (curPre :: restPre))
    (hst0_eqs.2.2.2.symm ▸ h.st_rem_sz)
    (fun v hv => Nat.lt_of_lt_of_le (hvlt v hv) hst_le_res) hva_c
    (fun idx heq hesc => by
      subst heq
      have hvid_mem : listGetU32 cur.venv idx ∈ cur.venv :=
        listGetU32_eq_listGetD cur.venv idx ▸ listGetD_mem (hva_c idx rfl)
      have hv_st : (listGetU32 cur.venv idx).toNat < preSt.nextVid.toNat :=
        h.st_nv ▸ hvlt _ hvid_mem
      have hpos1 :
          0 < argUses0 (UInt32.ofNat (listGetU32 cur.venv idx).toNat) cur.venv (.var idx) := by
        dsimp only [argUses0]; rw [UInt32.ofNat_toNat, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        exact Nat.zero_lt_one
      exact ⟨hv_st, curPre, List.mem_cons_self, hscope_of_pos _ hv_st hesc hpos1⟩)
    h.preRes_es_bit
    (fun v hv => hst0_eqs.2.2.2.symm ▸ Nat.lt_of_le_of_lt (h.st_rem_le v hv) (h.preRes_us_bd v hv))
    (fun v hv hesc => by
      rw [hst0_eqs.2.2.2]
      rcases Nat.eq_zero_or_pos (argUses0 (UInt32.ofNat v) cur.venv c) with hz | hpos
      · rw [hz]; exact Nat.zero_le _
      · have hv_st : v < preSt.nextVid.toNat := h.st_nv ▸ Nat.lt_of_not_le fun hge =>
          Nat.ne_of_gt hpos (harg_zero_of_ge v hge hv)
        have hsc := hscope_of_pos v hv_st hesc hpos
        have hact : ActiveDefScope0 preSt (curPre :: restPre) v :=
          ⟨hv_st, curPre, List.mem_cons_self, hsc⟩
        rw [h.st_rem_active v (h.st_nv ▸ hv_st) hesc hact]
        dsimp only [sameScopeSpineSum0]
        rw [hsc.symm]; simp only [↓reduceIte, hpv, hpn_j, ← h.st_nv]
        dsimp only [spineUses0, nodeArgsUses0]
        exact Nat.le_add_right _ _)
    (fun v hv hDv hev hrv => by
      dsimp only [st0] at hrv ⊢; rw [hst0_eqs.2.2.2] at hrv
      rw [hst0_eqs.2.2.1, hst0_eqs.2.2.2]
      exact activeDefScope0_live_slots_ok h v hv hDv hev hrv)
    hpool.1 hpool.2.1
  change rel.remUses.size = _ ∧ _ at hrel
  have hfree_no_esc1 : ∀ v < st.nextVid.toNat,
      preRes.escaped.getD v 0 = 1 → UInt32.ofNat v ∈ cur.venv →
      arrGetU0 st.vslot (UInt32.ofNat v) ∉ rel.free := by
    intro v hv hesc1 hvmem hm
    have hlv : LiveInTask0 preRes.escaped preSt st curPre cur v := Or.inl ⟨hesc1, hvmem⟩
    rcases (hrel.2.2.2.2.1 _).mp hm with hc | ⟨u, hu, hDu, hescu, hposu, hzu, heq⟩
    · exact (hlive v hv hlv).2.1 hc
    · rw [hst0_eqs.2.2.1] at heq; dsimp only at hposu; rw [hst0_eqs.2.2.2] at hposu
      have hu_lt : u < st.nextVid.toNat := h.st_nv ▸ hDu.1
      have hne : u ≠ v := fun he => by subst he; rw [hesc1] at hescu; cases hescu
      have hrs := hrel.2.2.2.1 u hu; dsimp only at hrs hzu
      rw [hst0_eqs.2.2.2] at hrs hzu; rw [hzu] at hrs; simp only [hescu, ↓reduceIte] at hrs
      have hsc_u := hscope_of_pos u (h.st_nv ▸ hu_lt) hescu (pos_of_sub_eq_zero8 hposu hrs.symm)
      exact (hlive v hv hlv).2.2 u hu_lt hne (Or.inr ⟨hescu, hsc_u, hposu⟩) heq.symm
  have hfree_no_wait : ∀ info ∈ mCur.gl, info.waiting = true →
      ∀ s ∈ info.tgts, s ∉ rel.free := by
    intro info hi hw s hs hm
    rcases (hrel.2.2.2.2.1 _).mp hm with hc | ⟨u, hu, hDu, hescu, hposu, hzu, rfl⟩
    · exact (hwait info hi hw).1 s hs |>.2 hc
    · rw [hst0_eqs.2.2.1] at hs; dsimp only at hposu; rw [hst0_eqs.2.2.2] at hposu
      have hu_lt : u < st.nextVid.toNat := h.st_nv ▸ hDu.1
      have hrs := hrel.2.2.2.1 u hu; dsimp only at hrs hzu
      rw [hst0_eqs.2.2.2] at hrs hzu; rw [hzu] at hrs; simp only [hescu, ↓reduceIte] at hrs
      have hsc_u := hscope_of_pos u (h.st_nv ▸ hu_lt) hescu (pos_of_sub_eq_zero8 hposu hrs.symm)
      exact (hwait info hi hw).2 u hu_lt (Or.inr ⟨hescu, hsc_u, hposu⟩) hs
  exact ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1,
    hfree_no_esc1, hfree_no_wait⟩

theorem regaStep0_jnz {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {c : Arg0} {t e : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hnd : cur.node = .jnz c t e) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 preRes.escaped cur st0 ctrl rest
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    let mB := TaskMeta0.mk mCur.vT mCur.lT mCur.gl none
    RegaStepInv0 ctx fnIdx fnMaxJump preRes out.nextScope out.st out.work true
      ls.st ls.ctrl ls.work (mB :: mB :: restMeta) := by
  intro st0 ls preSt1 out mB
  have hcur_ok := h.items_ok 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  obtain ⟨hpn, hpv, hvlen, hvlt, hllen, hgl, hgi, hwf, hfit, hnb, hpool, hnxt_nv,
    hinfo_ok, hwait, hentry, hlive⟩ := hcur_ok
  have hpn_j : curPre.node = .jnz c t e := hpn.trans hnd
  have hwf_c := hwf
  rw [hnd] at hwf hfit hnb
  have ⟨_, hwft, hwfe⟩ :
      checkArg0 mCur.vT .bool c = true ∧ WfNode0 ctx mCur.vT mCur.lT t ∧
        WfNode0 ctx mCur.vT mCur.lT e := by
    cases hwf; exact ⟨‹_›, ‹_›, ‹_›⟩
  dsimp only [TFlat0.sigLensFitU32] at hfit; rw [Bool.and_eq_true] at hfit
  dsimp only [TFlat0.noNegBool] at hnb; rw [Bool.and_eq_true] at hnb
  have hsub := preRunAux0_sub_active h.pre_inv h.pre_run
  obtain ⟨_, hpr_noesc⟩ := hsub
  have hp_inv := h.pre_inv.items_ok curPre List.mem_cons_self
  obtain ⟨vT', lT', hvlen', hvlt', hwf', _, _⟩ := hp_inv
  have hst1 := preNoteNode0_spec curPre.scope curPre.venv curPre.node preSt
    h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz hvlt'
    (hvlen' ▸ wfNode0_nodeArgsInVenv0 hwf')
    (fun v hv => lt32_of_lt31_8 (add_add_lt_left8 (h.pre_inv.uses_bound v hv)))
    (fun v hv => Nat.lt_trans (h.pre_inv.defScope_lt v hv) (UInt32.toNat_lt nextSc))
    h.pre_inv.escaped_bit
  dsimp only at hst1
  obtain ⟨hout, hpre_inv', hpre_run'⟩ :=
    regaStep0_jnz_pre h hpn_j hpv hvlen hvlt hwft hwfe hfit.1 hfit.2 hnb.1 hnb.2
  have hout_rw : out = PreOut0.mk preSt1 (nextSc + 2)
      (PreItem0.mk e curPre.venv (nextSc + 1) :: PreItem0.mk t curPre.venv nextSc :: restPre) :=
    hout
  have hrest_scopes : ∀ p ∈ restPre, p.scope ≠ curPre.scope := by
    have hnd_sc := h.pre_inv.scopes_nodup
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd_sc
    exact hnd_sc.1
  have hst0_eqs := regaPrependLbl0_fields8 cur st ctrl
  have hst_le_res : st.nextVid.toNat ≤ preRes.nextVid.toNat := add_le_left8 h.preRes_uses_lt_bd
  have hsc_ub1 := h.pre_inv.nextSc_bound.1
  rw [List.map_cons, List.length_cons, hpn_j] at hsc_ub1
  dsimp only [workNodeCount0, nodeCount0] at hsc_ub1
  have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 :=
    u32_add1_toNat7 (lt32_of_lt31_8 (add_le_lt8 (by decide)
      (sc_jnz_ub8 (nodeCount0_pos t) (nodeCount0_pos e)
        (workPreNodeCount0_ge_len restPre) hsc_ub1)))
  let rd := jnzPrep0 preRes.escaped c cur st0 ctrl
  let st2 : RegaSt0 := { st0 with remUses := rd.1.remUses, revDirs := rd.2 }
  let ctrl2 : CtrlSt0 :=
    { ctrl with nextLbl := ctrl.nextLbl + 1, lblSlots := ctrl.lblSlots.push [] }
  let tTask := RegaTask0.mk ctrl.nextLbl t cur.venv cur.lenv rd.1.free cur.nextSlot
  let eTask := RegaTask0.mk 0 e cur.venv cur.lenv rd.1.free cur.nextSlot
  have hst2_eqs : st2.nextVid = st.nextVid ∧ st2.maxSlots = st.maxSlots ∧
      st2.vslot = st.vslot := ⟨hst0_eqs.1, hst0_eqs.2.1, hst0_eqs.2.2.1⟩
  have hlen_rest : restPre.length = rest.length := Nat.succ.inj h.len_pw
  have hlen_mrest : restMeta.length = rest.length := Nat.succ.inj h.len_mw
  have hls_eq : ls.st = st2 ∧ ls.ctrl = ctrl2 ∧ ls.work = eTask :: tTask :: rest := by
    dsimp only [ls, regaStep0]; rw [hnd]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hrel_sz, hrel_nd, hrel_flt, hrel_rem, hrel_fr, hfree_no_esc1, hfree_no_wait⟩ :=
    regaStep0_jnz_rel h hnd hpn_j hpv hvlen hvlt hwf_c hpool hwait hlive hpr_noesc
  have hrd1 :
      rd.1 = releaseArg0 preRes.escaped st0.vslot cur.venv ⟨st0.remUses, cur.freeSlots⟩ c := rfl
  rw [← hrd1] at hrel_sz hrel_nd hrel_flt hrel_rem hrel_fr hfree_no_esc1 hfree_no_wait
  have hlive_branch' : ∀ (lbl : UInt32) (sc : UInt32), nextSc.toNat ≤ sc.toNat →
      ∀ (nd : TFlat0) (fr : List UInt32) (v : Nat), v < st.nextVid.toNat →
      LiveInTask0 preRes.escaped preSt1 st2 ⟨nd, curPre.venv, sc⟩
        ⟨lbl, nd, cur.venv, cur.lenv, fr, cur.nextSlot⟩ v →
      preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv := by
    intro _ sc hsc _ _ v hv hlv
    rcases hlv with ⟨hes, hvmem⟩ | ⟨_, hsc_v, _⟩
    · exact ⟨hes, hvmem⟩
    · have hlt := h.pre_inv.defScope_lt v (h.st_nv ▸ hv)
      rw [hst1.2.1] at hsc_v; exact absurd (hsc_v ▸ hlt) (Nat.not_lt_of_ge hsc)
  have hnl_ub := h.ctrl_nl
  rw [List.map_cons, List.length_cons, hnd] at hnl_ub
  dsimp only [workNodeCount0, nodeCount0] at hnl_ub
  have hnl1 : (ctrl.nextLbl + 1).toNat = ctrl.nextLbl.toNat + 1 :=
    u32_add1_toNat7 (lt32_of_lt31_8
      (ctrl_nl_jnz_ub8 (nodeCount0_pos t) (nodeCount0_pos e)
        (workTaskNodeCount0_ge_len rest) hnl_ub.2.1))
  have hctrl2_lt : ctrl.nextLbl.toNat ≤ ctrl2.nextLbl.toNat :=
    hnl1.symm ▸ Nat.le_succ _
  have hctrl2_get_old : ∀ l, 1 ≤ l → l < ctrl.nextLbl.toNat →
      ctrl2.lblSlots.getD l [] = ctrl.lblSlots.getD l [] := fun l _ hl => by
    dsimp only [ctrl2]; rw [arrPush_getD7, h.seenJnz_ctrl]; simp only [hl, ↓reduceIte]
  have htm_branch : ∀ (lbl : UInt32) (sc : UInt32) (nd : TFlat0),
      nextSc.toNat ≤ sc.toNat → WfNode0 ctx mCur.vT mCur.lT nd → nd.sigLensFitU32 = true →
      nd.noNegBool = true →
      TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped preSt1 st2 ctrl2
        ⟨nd, curPre.venv, sc⟩ ⟨lbl, nd, cur.venv, cur.lenv, rd.1.free, cur.nextSlot⟩ mB := by
    intro lbl sc nd hsc hwfb hfitb hnbb
    refine ⟨rfl, hpv, hvlen, fun v hv => hst2_eqs.1.symm ▸ hvlt v hv,
      hllen, hgl, hgi, hwfb, hfitb, hnbb,
      ⟨hrel_nd, hrel_flt, hst2_eqs.2.1.symm ▸ hpool.2.2.1, hst2_eqs.2.1.symm ▸ h.st_maxSl_le,
       hpool.2.2.2.2⟩,
      hst2_eqs.1.symm ▸ hnxt_nv,
      fun info hi => lblInfoOk0_mono (hinfo_ok info hi) hctrl2_lt hctrl2_get_old
        (hst2_eqs.1.symm ▸ Nat.le_refl _) (hst2_eqs.2.1.symm ▸ Nat.le_refl _)
        (fun v _ => by rw [hst2_eqs.2.2]),
      fun info hi hw =>
        ⟨fun s hs => ⟨(hwait info hi hw).1 s hs |>.1, hfree_no_wait info hi hw s hs⟩,
        fun v hv hlv => by
          have hv' : v < st.nextVid.toNat := hst2_eqs.1 ▸ hv
          obtain ⟨hes, hvmem⟩ := hlive_branch' lbl sc hsc nd rd.1.free v hv' hlv
          rw [hst2_eqs.2.2]
          exact (hwait info hi hw).2 v hv' (Or.inl ⟨hes, hvmem⟩)⟩,
      trivial,
      fun v hv hlv => by
        have hv' : v < st.nextVid.toNat := hst2_eqs.1 ▸ hv
        obtain ⟨hes, hvmem⟩ := hlive_branch' lbl sc hsc nd rd.1.free v hv' hlv
        rw [hst2_eqs.2.2]
        have hlv_cur := hlive v hv' (Or.inl ⟨hes, hvmem⟩)
        refine ⟨hlv_cur.1, hfree_no_esc1 v hv' hes hvmem, fun w hw hne hlw => ?_⟩
        have hw' : w < st.nextVid.toNat := hst2_eqs.1 ▸ hw
        obtain ⟨hesw, hwmemw⟩ := hlive_branch' lbl sc hsc nd rd.1.free w hw' hlw
        exact hlv_cur.2.2 w hw' hne (Or.inl ⟨hesw, hwmemw⟩)⟩
  have hout_st : out.st = preSt1 := by rw [hout_rw]
  have hout_work : out.work = PreItem0.mk e curPre.venv (nextSc + 1) ::
      PreItem0.mk t curPre.venv nextSc :: restPre := by rw [hout_rw]
  refine
    { preRes_nv := h.preRes_nv, preRes_ds_sz := h.preRes_ds_sz, preRes_us_sz := h.preRes_us_sz
      preRes_es_sz := h.preRes_es_sz, preRes_es_bit := h.preRes_es_bit
      preRes_us_bd := h.preRes_us_bd, maxBd_lt := h.maxBd_lt, pre_inv := hpre_inv'
      pre_run := hpre_run'
      len_pw := by rw [hout_work, hls_eq.2.2]; simp only [List.length_cons, hlen_rest]
      len_mw := by rw [hls_eq.2.2]; simp only [List.length_cons, hlen_mrest]
      seenJnz_ctrl := by
        rw [hls_eq.2.1]; dsimp only [ctrl2]; rw [Array.size_push, h.seenJnz_ctrl, hnl1]
      maxJump_bd := by
        rw [hls_eq.2.2]; have hm := h.maxJump_bd
        rw [List.map_cons, hnd] at hm
        rw [List.map_cons, List.map_cons]
        dsimp only [workMaxJumpArity0, maxJumpArity0, eTask, tTask] at hm ⊢
        have h1 := Nat.max_le.mp hm; have h2 := Nat.max_le.mp h1.1
        exact Nat.max_le.mpr ⟨h2.2, Nat.max_le.mpr ⟨h2.1, h1.2⟩⟩
      ctrl_fn := hls_eq.2.1 ▸ h.ctrl_fn
      ctrl_nl := by
        rw [hls_eq.2.1, hls_eq.2.2]
        dsimp only [ctrl2, eTask, tTask]
        rw [List.map_cons, List.map_cons, List.length_cons, List.length_cons]
        dsimp only [workNodeCount0]; rw [hnl1]
        have hnc_le : nodeCount0 e + (nodeCount0 t + workNodeCount0 (rest.map RegaTask0.node)) ≤
            1 + nodeCount0 t + nodeCount0 e + workNodeCount0 (rest.map RegaTask0.node) := by
          rw [Nat.add_assoc (1 + nodeCount0 t), Nat.add_assoc 1, add_swap3_8 (nodeCount0 t)]
          exact Nat.le_add_left _ 1
        exact ⟨Nat.le_trans hnl_ub.1 (Nat.le_succ _), ctrl_nl_jnz_inv8 hnl_ub.2.1,
          Nat.lt_of_le_of_lt hnc_le hnl_ub.2.2⟩
      st_nv := by rw [hls_eq.1, hout_st, hst2_eqs.1, hst1.1, h.st_nv]
      st_vslot_sz := by rw [hls_eq.1, hst2_eqs.1, hst2_eqs.2.2]; exact h.st_vslot_sz
      st_rem_sz := hls_eq.1.symm ▸ hrel_sz
      st_maxSl_le := by rw [hls_eq.1, hst2_eqs.2.1]; exact h.st_maxSl_le
      st_rem_le := fun v hv => by
        rw [hls_eq.1]
        have hrs := hrel_rem v hv; rw [hst0_eqs.2.2.2] at hrs
        change rd.1.remUses.getD v 0 ≤ preRes.uses.getD v 0
        rw [hrs]
        by_cases h0 : preRes.escaped.getD v 0 = 0
        · simp only [h0, ↓reduceIte]; exact Nat.le_trans (Nat.sub_le _ _) (h.st_rem_le v hv)
        · simp only [h0, ↓reduceIte]; exact h.st_rem_le v hv
      st_rem_future := fun v h1 h2 => by
        rw [hls_eq.1] at h1 ⊢; rw [hst2_eqs.1] at h1
        have hrs := hrel_rem v h2
        rw [hst0_eqs.2.2.2, h.st_rem_future v h1 h2] at hrs
        have hnu : argUses0 (UInt32.ofNat v) cur.venv c = 0 := by
          cases c with
          | immBool _ | immBits _ _ => rfl
          | var idx =>
            dsimp only [argUses0]
            have hva := wfNode0_nodeArgsInVenv0 hwf_c; rw [← hvlen, hnd] at hva
            have hlt := hvlt (listGetU32 cur.venv idx)
              (listGetU32_eq_listGetD cur.venv idx ▸ listGetD_mem (hva idx rfl))
            have hne : listGetU32 cur.venv idx ≠ UInt32.ofNat v := fun he => by
              have hn := congrArg UInt32.toNat he
              rw [u32_toNat_ofNat7,
                Nat.mod_eq_of_lt (Nat.lt_trans h2 (lt32_of_lt31_8 h.preRes_nv))] at hn
              exact Nat.not_lt_of_ge h1 (hn ▸ hlt)
            simp only [hne, ↓reduceIte]
        change rd.1.remUses.getD v 0 = preRes.uses.getD v 0
        rw [hrs, hnu, Nat.sub_zero]
        by_cases h0 : preRes.escaped.getD v 0 = 0 <;> simp only [h0, ↓reduceIte]
      st_rem_active := fun v hv hesc hact => by
        rw [hls_eq.1] at hv ⊢; rw [hout_work, hout_st] at hact ⊢
        rw [hst2_eqs.1] at hv; rw [hst1.2.1, hst1.1]
        have hdl := h.pre_inv.defScope_lt v (h.st_nv ▸ hv)
        have hact_rest : ∃ q ∈ restPre, q.scope.toNat = preSt.defScope.getD v 0 := by
          obtain ⟨q, hq, hq_sc⟩ := hact.2; rw [hst1.2.1] at hq_sc
          rcases List.mem_cons.mp hq with rfl | hq1
          · exact absurd (hq_sc ▸ hdl) (Nat.not_lt_of_ge (hsc1.symm ▸ Nat.le_succ _))
          · rcases List.mem_cons.mp hq1 with rfl | hq2
            · exact absurd (hq_sc ▸ hdl) (Nat.lt_irrefl _)
            · exact ⟨q, hq2, hq_sc⟩
        obtain ⟨q, hq, hq_sc⟩ := hact_rest
        have hact0 : ActiveDefScope0 preSt (curPre :: restPre) v :=
          ⟨h.st_nv ▸ hv, q, List.mem_cons_of_mem _ hq, hq_sc⟩
        have hsc_ne : curPre.scope.toNat ≠ preSt.defScope.getD v 0 := fun he =>
          hrest_scopes q hq (u32_ext7 (hq_sc.trans he.symm))
        have h0 := hpr_noesc v (h.st_nv ▸ hv) hesc curPre List.mem_cons_self
        simp only [hsc_ne, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
        have hnz : argUses0 (UInt32.ofNat v) cur.venv c = 0 := nodeArgsUses0_zero_of_astZero h0
        have hrs := hrel_rem v (Nat.lt_of_lt_of_le hv hst_le_res)
        change rd.1.remUses.getD v 0 = _ at hrs
        rw [hst0_eqs.2.2.2] at hrs; simp only [hesc, ↓reduceIte] at hrs
        change rd.1.remUses.getD v 0 = _
        rw [hrs, hnz, Nat.sub_zero, h.st_rem_active v hv hesc hact0]
        have hne0 : preSt.defScope.getD v 0 ≠ curPre.scope.toNat := hsc_ne.symm
        have hne1 : preSt.defScope.getD v 0 ≠ (nextSc + 1).toNat :=
          Nat.ne_of_lt (hsc1.symm ▸ Nat.lt_succ_of_lt hdl)
        have hne2 : preSt.defScope.getD v 0 ≠ nextSc.toNat := Nat.ne_of_lt hdl
        dsimp only [sameScopeSpineSum0]
        simp only [hne0, hne1, hne2, ↓reduceIte, Nat.zero_add]
      items_ok := fun i hi1 hi2 hi3 => by
        let pE : PreItem0 := PreItem0.mk e curPre.venv (nextSc + 1)
        let pT : PreItem0 := PreItem0.mk t curPre.venv nextSc
        have hi1' : i < (pE :: pT :: restPre).length := hout_work ▸ hi1
        have hi2' : i < (eTask :: tTask :: rest).length := hls_eq.2.2 ▸ hi2
        rw [list_getElem_of_eq8 hout_work hi1 hi1', list_getElem_of_eq8 hls_eq.2.2 hi2 hi2',
          hout_st, hls_eq.1, hls_eq.2.1]
        cases i with
        | zero =>
          exact htm_branch 0 (nextSc + 1) e (hsc1.symm ▸ Nat.le_succ _) hwfe hfit.2 hnb.2
        | succ i' =>
          cases i' with
          | zero => exact htm_branch ctrl.nextLbl nextSc t (Nat.le_refl _) hwft hfit.1 hnb.1
          | succ j' =>
            dsimp only [List.getElem_cons_succ]
            have hj'_lt : j' < restPre.length :=
              Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi1')
            have hj2'_lt : j' < rest.length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi2')
            have hj3'_lt : j' < restMeta.length :=
              Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi3)
            have htm := h.items_ok (j' + 1) (Nat.succ_lt_succ hj'_lt) (Nat.succ_lt_succ hj2'_lt)
              (Nat.succ_lt_succ hj3'_lt)
            dsimp only [List.getElem_cons_succ] at htm
            refine taskMetaOk0_mono_rest htm
              (fun w h1 h2 => absurd (hst1.1 ▸ h2) (Nat.not_lt_of_ge (h.st_nv ▸ h1)))
              (fun _ _ => by rw [hst1.2.1]) (hst1.1 ▸ Nat.le_refl _)
              h.st_nv (u32_ext7 (by rw [hst2_eqs.1, h.st_nv, hst1.1]))
              (hst2_eqs.2.1.symm ▸ Nat.le_refl _) (hst2_eqs.2.1.symm ▸ h.st_maxSl_le)
              (fun _ _ => by rw [hst2_eqs.2.2]) hctrl2_lt hctrl2_get_old
              (fun v hv hesc hsc => by
                have hsc_ne : curPre.scope.toNat ≠ preSt.defScope.getD v 0 := fun he =>
                  hrest_scopes (restPre[j']'hj'_lt) (List.getElem_mem hj'_lt)
                    (u32_ext7 (hsc ▸ he.symm))
                have h0 := hpr_noesc v (h.st_nv ▸ hv) hesc curPre List.mem_cons_self
                simp only [hsc_ne, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
                have hnz : argUses0 (UInt32.ofNat v) cur.venv c = 0 :=
                  nodeArgsUses0_zero_of_astZero h0
                have hrs := hrel_rem v (Nat.lt_of_lt_of_le hv hst_le_res)
                change rd.1.remUses.getD v 0 = _ at hrs
                rw [hst0_eqs.2.2.2] at hrs; simp only [hesc, ↓reduceIte] at hrs
                change 0 < rd.1.remUses.getD v 0 ↔ _
                rw [hrs, hnz, Nat.sub_zero])
      later_live := fun i j hi1 hi2 hi3 hj1 hj2 hij w hw hlive_j => by
        rw [hls_eq.1, hst2_eqs.1] at hw
        let pE : PreItem0 := PreItem0.mk e curPre.venv (nextSc + 1)
        let pT : PreItem0 := PreItem0.mk t curPre.venv nextSc
        have hi1' : i < (pE :: pT :: restPre).length := hout_work ▸ hi1
        have hj1' : j < (pE :: pT :: restPre).length := hout_work ▸ hj1
        have hi2' : i < (eTask :: tTask :: rest).length := hls_eq.2.2 ▸ hi2
        have hj2' : j < (eTask :: tTask :: rest).length := hls_eq.2.2 ▸ hj2
        rw [list_getElem_of_eq8 hout_work hj1 hj1', list_getElem_of_eq8 hls_eq.2.2 hj2 hj2',
          hout_st, hls_eq.1] at hlive_j
        rw [list_getElem_of_eq8 hout_work hi1 hi1', list_getElem_of_eq8 hls_eq.2.2 hi2 hi2',
          hout_st, hls_eq.1]
        have hlive_rest_iff : ∀ (k : Nat) (hk1 : k < restPre.length) (hk2 : k < rest.length),
            LiveInTask0 preRes.escaped preSt1 st2 restPre[k] rest[k] w ↔
            LiveInTask0 preRes.escaped preSt st restPre[k] rest[k] w := fun k hk1 _ => by
          simp only [LiveInTask0]; rw [hst1.2.1]
          have hw_res : w < preRes.nextVid.toNat := Nat.lt_of_lt_of_le hw hst_le_res
          have hrs := hrel_rem w hw_res; rw [hst0_eqs.2.2.2] at hrs
          rcases h.preRes_es_bit w hw_res with he0 | he1
          · simp only [he0, ↓reduceIte] at hrs
            by_cases hsc : restPre[k].scope.toNat = preSt.defScope.getD w 0
            · have hne_s : ¬ (curPre.scope.toNat = preSt.defScope.getD w 0) := fun he =>
                hrest_scopes (restPre[k]'hk1) (List.getElem_mem hk1) (u32_ext7 (hsc.trans he.symm))
              have h0 := hpr_noesc w (h.st_nv ▸ hw) he0 curPre List.mem_cons_self
              simp only [hne_s, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
              have hnz : argUses0 (UInt32.ofNat w) cur.venv c = 0 :=
                nodeArgsUses0_zero_of_astZero h0
              dsimp only [st2]; rw [hrs, hnz, Nat.sub_zero]
            · simp only [he0, hsc, Nat.zero_ne_one, false_and, false_or]
          · simp only [he1, Nat.one_ne_zero, false_and, or_false]
        cases j with
        | zero => exact absurd hij (Nat.not_lt_zero _)
        | succ j' =>
          cases j' with
          | zero =>
            cases i with
            | zero =>
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, pT] at hlive_j ⊢
              obtain ⟨hes, hvmem⟩ := hlive_branch' ctrl.nextLbl nextSc (Nat.le_refl _) t
                rd.1.free w hw hlive_j
              exact Or.inl (Or.inl ⟨hes, hvmem⟩)
            | succ _ => exact absurd hij (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le _)))
          | succ k =>
            dsimp only [List.getElem_cons_succ] at hlive_j
            have hk1_lt : k < restPre.length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj1')
            have hk2_lt : k < rest.length := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj2')
            have hk1_s := Nat.succ_lt_succ hk1_lt
            have hk2_s := Nat.succ_lt_succ hk2_lt
            have hj_old := (hlive_rest_iff k hk1_lt hk2_lt).mp hlive_j
            have hcov0 : (preRes.escaped.getD w 0 = 1 ∧ UInt32.ofNat w ∈ cur.venv) ∨
                ∃ info ∈ mCur.gl, info.waiting = true ∧
                  arrGetU0 st2.vslot (UInt32.ofNat w) ∈ info.tgts := by
              have hcov := h.later_live 0 (k + 1) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                (Nat.zero_lt_succ _) hk1_s hk2_s (Nat.zero_lt_succ k) w hw hj_old
              rcases hcov with hl0 | ⟨info, hm, hwt, hsl⟩
              · rcases hl0 with ⟨hes, hvmem⟩ | ⟨hes, hsc, _⟩
                · exact Or.inl ⟨hes, hvmem⟩
                · exfalso; dsimp only [List.getElem_cons_zero] at hsc
                  rcases hj_old with ⟨hes1, _⟩ | ⟨_, hsc_j, _⟩
                  · rw [hes] at hes1; cases hes1
                  · exact hrest_scopes (restPre[k]'hk1_lt) (List.getElem_mem hk1_lt)
                      (u32_ext7 (hsc_j.trans hsc.symm))
              · exact Or.inr ⟨info, hm, hwt, hst2_eqs.2.2.symm ▸ hsl⟩
            cases i with
            | zero => exact hcov0.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr
            | succ i' =>
              cases i' with
              | zero => exact hcov0.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr
              | succ m =>
                dsimp only [List.getElem_cons_succ]
                have hm1_lt : m < restPre.length :=
                  Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi1')
                have hm2_lt : m < rest.length :=
                  Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi2')
                have hm3_s : m + 1 < (mCur :: restMeta).length :=
                  Nat.succ_lt_succ (hlen_mrest.symm ▸ hm2_lt)
                have hcov := h.later_live (m + 1) (k + 1) (Nat.succ_lt_succ hm1_lt)
                  (Nat.succ_lt_succ hm2_lt) hm3_s hk1_s hk2_s
                  (Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hij)))
                  w hw hj_old
                rcases hcov with hli | ⟨info, hm, hwt, hsl⟩
                · exact Or.inl ((hlive_rest_iff m hm1_lt hm2_lt).mpr hli)
                · exact Or.inr ⟨info, hm, hwt, hst2_eqs.2.2.symm ▸ hsl⟩ }

@[expose] def clearWait (lbl : UInt32) (gl : List LblInfo0) : List LblInfo0 :=
  gl.map fun info => if info.lbl = lbl then { info with waiting := false } else info

theorem clearWait_length (lbl : UInt32) (gl : List LblInfo0) :
    (clearWait lbl gl).length = gl.length := List.length_map _

theorem clearWait_getElem {lbl : UInt32} {gl : List LblInfo0} {i : Nat}
    (h1 : i < (clearWait lbl gl).length) (h2 : i < gl.length) :
    (clearWait lbl gl)[i].lbl = gl[i].lbl ∧ (clearWait lbl gl)[i].pts = gl[i].pts := by
  simp only [clearWait, List.getElem_map]
  by_cases h : gl[i].lbl = lbl <;> simp only [h, ↓reduceIte] <;> exact ⟨trivial, trivial⟩

theorem mem_clearWait_info {info : LblInfo0} {gl : List LblInfo0}
    (hm : info ∈ gl) : { info with waiting := false } ∈ clearWait info.lbl gl := by
  dsimp only [clearWait]; exact List.mem_map.mpr ⟨info, hm, by simp⟩

theorem clearWait_mem_inv {lbl : UInt32} {gl : List LblInfo0} {x : LblInfo0}
    (hx : x ∈ clearWait lbl gl) :
    x ∈ gl ∨ (∃ info ∈ gl, info.lbl = lbl ∧ x = { info with waiting := false }) := by
  obtain ⟨info, hm, he⟩ := List.mem_map.mp hx
  by_cases hlbl : info.lbl = lbl
  · rw [ite_eq_left_iff.mpr fun h => absurd hlbl h] at he
    exact Or.inr ⟨info, hm, hlbl, he.symm⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlbl] at he
    exact Or.inl (he ▸ hm)

theorem clearWait_mem_waiting {lbl : UInt32} {gl : List LblInfo0} {x : LblInfo0}
    (hx : x ∈ clearWait lbl gl) (hw : x.waiting = true) : x ∈ gl ∧ x.lbl ≠ lbl := by
  obtain ⟨info, hm, he⟩ := List.mem_map.mp hx
  by_cases hlbl : info.lbl = lbl
  · simp only [hlbl, ↓reduceIte] at he; rw [← he] at hw; cases hw
  · simp only [hlbl, ↓reduceIte] at he; rw [← he]; exact ⟨hm, hlbl⟩

theorem clearWait_lblInfoOk {esc : Array Nat} {st : RegaSt0} {ctrl : CtrlSt0}
    {lbl : UInt32} {gl : List LblInfo0} (hok : ∀ info ∈ gl, LblInfoOk0 esc st ctrl info)
    {x : LblInfo0} (hx : x ∈ clearWait lbl gl) : LblInfoOk0 esc st ctrl x := by
  rcases clearWait_mem_inv hx with hm | ⟨info, hm, _, rfl⟩
  · exact hok x hm
  · exact hok info hm

@[expose] def blockVidOffset0 (nv : Nat) : List (List Ty0 × TFlat0) → Nat → Nat
  | [], _ => nv
  | (_, _) :: _, 0 => nv
  | (pts, _) :: rest, i + 1 => blockVidOffset0 (nv + pts.length) rest i

@[expose] def blockMetasFwd0 (venv : List UInt32) :
    List LblInfo0 → List (List Ty0 × TFlat0) → List GroupMeta0
  | info :: gl, (_, b) :: bs =>
    GroupMeta0.mk info.lbl b (pushFreshVids0 info.pts.length info.outerNextVid venv) ::
      blockMetasFwd0 venv gl bs
  | _, _ => []

@[expose] def blockTasksFwd0 (venv lenv free : List UInt32) (nxt : UInt32) :
    List LblInfo0 → List (List Ty0 × TFlat0) → List RegaTask0
  | info :: gl, (_, b) :: bs =>
    RegaTask0.mk info.lbl b (pushFreshVids0 info.pts.length info.outerNextVid venv)
      lenv free nxt :: blockTasksFwd0 venv lenv free nxt gl bs
  | _, _ => []

@[expose] def groupBlockMetas0 (curVT : List Ty0) (lT' : List (List Ty0))
    (glNewRev mCurGl : List LblInfo0) : List LblInfo0 → List TaskMeta0
  | [] => []
  | info :: rest =>
    TaskMeta0.mk (pushTys0 info.pts curVT) lT' (clearWait info.lbl glNewRev ++ mCurGl)
      (some { info with waiting := false }) ::
      groupBlockMetas0 curVT lT' glNewRev mCurGl rest

theorem blockTasksFwd0_eq (venv lenv free : List UInt32) (nxt : UInt32) :
    ∀ (gl : List LblInfo0) (bs : List (List Ty0 × TFlat0)),
      (regaGroupTasks0 (blockMetasFwd0 venv gl bs).reverse lenv free nxt).reverse =
        blockTasksFwd0 venv lenv free nxt gl bs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | info :: gl, (_, b) :: bs => by
    dsimp only [blockMetasFwd0, blockTasksFwd0]
    simp only [List.reverse_cons, regaGroupTasks0, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    exact congrArg (_ :: ·) (blockTasksFwd0_eq venv lenv free nxt gl bs)

theorem blockTasksFwd0_len (venv lenv free : List UInt32) (nxt : UInt32) :
    ∀ (gl : List LblInfo0) (bs : List (List Ty0 × TFlat0)),
      gl.length = bs.length → (blockTasksFwd0 venv lenv free nxt gl bs).length = bs.length
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: gl, _ :: bs, h =>
    congrArg Nat.succ (blockTasksFwd0_len venv lenv free nxt gl bs (Nat.succ.inj h))

theorem blockTasksFwd0_map_node (venv lenv free : List UInt32) (nxt : UInt32) :
    ∀ (gl : List LblInfo0) (bs : List (List Ty0 × TFlat0)),
      gl.length = bs.length →
      (blockTasksFwd0 venv lenv free nxt gl bs).map RegaTask0.node = bs.map Prod.snd
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: gl, (_, b) :: bs, h =>
    congrArg (b :: ·) (blockTasksFwd0_map_node venv lenv free nxt gl bs (Nat.succ.inj h))

theorem blockTasksFwd0_getElem (venv lenv free : List UInt32) (nxt : UInt32) :
    ∀ {gl : List LblInfo0} {bs : List (List Ty0 × TFlat0)} {i : Nat},
      gl.length = bs.length →
      ∀ (h1 : i < (blockTasksFwd0 venv lenv free nxt gl bs).length)
      (h2 : i < gl.length) (_h3 : i < bs.length),
      (blockTasksFwd0 venv lenv free nxt gl bs)[i]'h1 =
        RegaTask0.mk (gl[i]'h2).lbl (bs[i]'_h3).2
          (pushFreshVids0 (gl[i]'h2).pts.length (gl[i]'h2).outerNextVid venv) lenv free nxt := by
  intro gl; induction gl with
  | nil => intro _ _ _ _ h2 _; exact False.elim (Nat.not_lt_zero _ h2)
  | cons _ gl ih =>
    intro bs i hg h1 h2 h3
    cases bs with
    | nil => cases hg
    | cons _ bs =>
      cases i with
      | zero => rfl
      | succ i =>
        exact ih (Nat.succ.inj hg) (Nat.lt_of_succ_lt_succ h1)
          (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h3)

theorem groupBlockMetas0_length (curVT : List Ty0) (lT' : List (List Ty0))
    (glNewRev mCurGl : List LblInfo0) :
    ∀ (gl : List LblInfo0), (groupBlockMetas0 curVT lT' glNewRev mCurGl gl).length = gl.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (groupBlockMetas0_length curVT lT' glNewRev mCurGl rest)

theorem groupBlockMetas0_getElem (curVT : List Ty0) (lT' : List (List Ty0))
    (glNewRev mCurGl : List LblInfo0) :
    ∀ {gl : List LblInfo0} {i : Nat}
      (h1 : i < (groupBlockMetas0 curVT lT' glNewRev mCurGl gl).length) (h2 : i < gl.length),
      (groupBlockMetas0 curVT lT' glNewRev mCurGl gl)[i]'h1 =
        TaskMeta0.mk (pushTys0 (gl[i]'h2).pts curVT) lT'
          (clearWait (gl[i]'h2).lbl glNewRev ++ mCurGl) (some { gl[i]'h2 with waiting := false })
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, _, _ =>
    groupBlockMetas0_getElem curVT lT' glNewRev mCurGl (gl := rest) (i := i) _ _

theorem legalAddSigs0_eq_map_pts_rev :
    ∀ (bodies : List (List Ty0 × TFlat0)) (acc : List (List Ty0)),
      legalAddSigs0 bodies acc = (bodies.map Prod.fst).reverse ++ acc
  | [], acc => rfl
  | (pts, _) :: rest, acc => by
    simp only [legalAddSigs0, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact legalAddSigs0_eq_map_pts_rev rest (pts :: acc)

theorem preBlockItems0_at_lt (venv : List UInt32) :
    ∀ (bodies : List (List Ty0 × TFlat0)) (nv sc : UInt32),
      nv.toNat + blocksParamLen0 bodies < 2 ^ 32 →
      sc.toNat + bodies.length < 2 ^ 32 →
      ∀ (i : Nat) (h1 : i < (preBlockItems0 venv nv sc bodies).length) (h2 : i < bodies.length),
      (preBlockItems0 venv nv sc bodies)[i]'h1 =
        PreItem0.mk (bodies[i]'h2).2
          (pushFreshVids0 (bodies[i]'h2).1.length
            (UInt32.ofNat (blockVidOffset0 nv.toNat bodies i)) venv)
          (sc + UInt32.ofNat i) ∧
      (sc + UInt32.ofNat i).toNat = sc.toNat + i ∧
      nv.toNat ≤ blockVidOffset0 nv.toNat bodies i ∧
      blockVidOffset0 nv.toNat bodies i + (bodies[i]'h2).1.length ≤
        nv.toNat + blocksParamLen0 bodies
  | (pts, b) :: rest, nv, sc, hnv, hsc, 0, _, _ => by
    dsimp only [preBlockItems0, blockVidOffset0, blocksParamLen0, List.getElem_cons_zero]
    rw [u32_add_zero, UInt32.ofNat_toNat]
    exact ⟨rfl, (Nat.add_zero _).symm, Nat.le_refl _,
      Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  | (pts, b) :: rest, nv, sc, hnv, hsc, i + 1, h1, h2 => by
    dsimp only [blocksParamLen0, List.length_cons] at hnv hsc
    have hnv1 : (nv + UInt32.ofNat pts.length).toNat = nv.toNat + pts.length :=
      u32_add_ofNat_lt7 (add_add_lt_left8 hnv)
    have hsc1 : (sc + 1).toNat = sc.toNat + 1 :=
      u32_add1_toNat7 (add_le_lt8 (Nat.succ_le_succ (Nat.zero_le _)) hsc)
    have hi : i < rest.length := Nat.lt_of_succ_lt_succ h2
    have ih := preBlockItems0_at_lt venv rest (nv + UInt32.ofNat pts.length) (sc + 1)
      (hnv1.symm ▸ add_add_lt8 hnv)
      (hsc1.symm ▸ (add_succ_comm8 sc.toNat rest.length ▸ hsc))
      i (Nat.lt_of_succ_lt_succ h1) hi
    dsimp only [preBlockItems0, List.getElem_cons_succ, blockVidOffset0, blocksParamLen0]
    rw [hnv1, hsc1] at ih
    have hsc_i_lt : sc.toNat + (i + 1) < 2 ^ 32 :=
      add_le_lt8 (Nat.le_of_lt (Nat.succ_lt_succ hi)) hsc
    have hsc_i : sc + 1 + UInt32.ofNat i = sc + UInt32.ofNat (i + 1) := by
      apply u32_ext7
      rw [u32_add_ofNat_lt7 (hsc1.symm ▸ add_succ_comm8 sc.toNat i ▸ hsc_i_lt), hsc1,
        u32_add_ofNat_lt7 hsc_i_lt, ← add_succ_comm8]
    rw [hsc_i] at ih
    exact ⟨ih.1, ih.2.1.trans (add_succ_comm8 sc.toNat i).symm,
      Nat.le_trans (Nat.le_add_right _ _) ih.2.2.1,
      Nat.add_assoc nv.toNat pts.length (blocksParamLen0 rest) ▸ ih.2.2.2⟩

theorem prePushGroup0_defScope_at (venv : List UInt32) :
    ∀ (bodies : List (List Ty0 × TFlat0)) (st : PreSt0) (nextSc : UInt32)
      (acc : List PreItem0),
      blocksSigLensFitU32 bodies = true →
      st.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32 →
      nextSc.toNat + bodies.length < 2 ^ 32 →
      st.defScope.size = st.nextVid.toNat →
      st.uses.size = st.nextVid.toNat →
      st.escaped.size = st.nextVid.toNat →
      let out := prePushGroup0 bodies venv (PreOut0.mk st nextSc acc)
      ∀ (i : Nat) (hi : i < bodies.length) (v : Nat),
        st.nextVid.toNat ≤ v → v < out.st.nextVid.toNat →
        out.st.defScope.getD v 0 = nextSc.toNat + i →
        blockVidOffset0 st.nextVid.toNat bodies i ≤ v ∧
          v < blockVidOffset0 st.nextVid.toNat bodies i + (bodies[i]'hi).1.length
  | [], _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | (pts, b) :: rest, st, nextSc, acc, hfit, hnv, hsc, hds, hus, hes, i, hi, v,
      hv1, hv2, hdv => by
    simp only [blocksSigLensFitU32, listLenFitsU32, Bool.and_eq_true, decide_eq_true_eq] at hfit
    dsimp only [blocksParamLen0, List.length_cons] at hnv hsc
    have hlen : (tyLenU0 pts 0).toNat = pts.length := tyLenU0_eq_of_lt hfit.1.1
    have hbind := preBindLoop0_spec pts.length (tyLenU0 pts 0) nextSc venv st hlen
      (add_add_lt_left8 hnv) hds hus hes
    dsimp only at hbind
    let st1 := (preBindLoop0 (tyLenU0 pts 0) nextSc venv st).2
    let item0 := PreItem0.mk b (pushFreshVids0 pts.length st.nextVid venv) nextSc
    have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 :=
      u32_add1_toNat7 (add_le_lt8 (Nat.succ_le_succ (Nat.zero_le _)) hsc)
    have hnv_r : st1.nextVid.toNat + blocksParamLen0 rest < 2 ^ 32 :=
      hbind.2.1.symm ▸ add_add_lt8 hnv
    have hsc_r : (nextSc + 1).toNat + rest.length < 2 ^ 32 :=
      hsc1.symm ▸ (add_succ_comm8 nextSc.toNat rest.length ▸ hsc)
    have hsp_rest := prePushGroup0_spec venv rest st1 (nextSc + 1) (item0 :: acc) hfit.2
      hnv_r hsc_r (hbind.2.2.1.trans hbind.2.1.symm) (hbind.2.2.2.1.trans hbind.2.1.symm)
      (hbind.2.2.2.2.1.trans hbind.2.1.symm)
    dsimp only at hsp_rest
    have heq_s : prePushGroup0 ((pts, b) :: rest) venv (PreOut0.mk st nextSc acc) =
        prePushGroup0 rest venv (PreOut0.mk st1 (nextSc + 1) (item0 :: acc)) := by
      dsimp only [prePushGroup0, prePushOne0]; rw [hbind.1]
    rw [heq_s] at hv2 hdv
    cases i with
    | zero =>
      dsimp only [blockVidOffset0, List.getElem_cons_zero]
      by_cases hv_lt1 : v < st1.nextVid.toNat
      · exact ⟨hv1, hbind.2.1 ▸ hv_lt1⟩
      · exfalso
        have hm := (hsp_rest.2.2.2.2.2.2.2.1 v (Nat.le_of_not_lt hv_lt1) hv2).1
        rw [hsc1, hdv, Nat.add_zero] at hm
        exact Nat.not_le_of_gt (Nat.lt_succ_self _) hm
    | succ i' =>
      by_cases hv_lt1 : v < st1.nextVid.toNat
      · exfalso
        rw [hsp_rest.2.2.2.2.2.2.1 v hv_lt1, hbind.2.2.2.2.2.1 v] at hdv
        have hn0 : ¬ v < st.nextVid.toNat := Nat.not_lt_of_ge hv1
        have hv_lt1' : v < st.nextVid.toNat + pts.length := hbind.2.1 ▸ hv_lt1
        simp only [hn0, hv_lt1', ↓reduceIte] at hdv
        exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ i')) hdv
      · have hih := prePushGroup0_defScope_at venv rest st1 (nextSc + 1) (item0 :: acc) hfit.2
          hnv_r hsc_r (hbind.2.2.1.trans hbind.2.1.symm) (hbind.2.2.2.1.trans hbind.2.1.symm)
          (hbind.2.2.2.2.1.trans hbind.2.1.symm)
          i' (Nat.lt_of_succ_lt_succ hi) v (Nat.le_of_not_lt hv_lt1) hv2
          (hdv.trans (add_succ_comm8 nextSc.toNat i') |>.trans (hsc1.symm ▸ rfl))
        dsimp only [blockVidOffset0, List.getElem_cons_succ]
        rwa [hbind.2.1] at hih

private theorem prepOneBlock0_spec {pts : List Ty0} {b : TFlat0} {venv : List UInt32}
    {vT : List Ty0} {gp : GroupPrepOut0} {maxBd : Nat} {esc : Array Nat} {origNextVid : UInt32}
    (hvlen : venv.length = vT.length) (hvlt : ∀ v ∈ venv, v.toNat < origNextVid.toNat)
    (horig : origNextVid.toNat ≤ gp.st.nextVid.toNat) (hpts : pts.length < 2 ^ 32)
    (hvsz : gp.st.vslot.size = gp.st.nextVid.toNat)
    (hnv : gp.st.nextVid.toNat + pts.length < 2 ^ 31)
    (hpool : SlotPoolInv0 gp.free gp.nxt gp.st.maxSlots maxBd)
    (hnxt_bd : gp.nxt.toNat + pts.length ≤ maxBd) (hnxt_nv : gp.nxt.toNat ≤ gp.st.nextVid.toNat)
    (hnl : 1 ≤ gp.ctrl.nextLbl.toNat ∧ gp.ctrl.nextLbl.toNat + 1 < 2 ^ 31)
    (hctrl_sz : gp.ctrl.lblSlots.size = gp.ctrl.nextLbl.toNat)
    (hw_venv : ∀ w < origNextVid.toNat, esc.getD w 0 = 1 → UInt32.ofNat w ∈ venv →
      (arrGetU0 gp.st.vslot (UInt32.ofNat w)).toNat < gp.nxt.toNat ∧
      arrGetU0 gp.st.vslot (UInt32.ofNat w) ∉ gp.free) :
    let gp1 := prepOneBlock0 (pts, b) venv gp
    let bb := bindBlockParams0 pts venv gp.st gp.free gp.nxt
    let slots := slotsOfVids0 (tyLenU0 pts 0) bb.venv bb.st.vslot []
    let info := LblInfo0.mk gp.ctrl.nextLbl pts slots bb.nxt venv vT gp.st.nextVid true
    gp1 = GroupPrepOut0.mk (gp.ctrl.nextLbl :: gp.lenv) bb.st
      { gp.ctrl with nextLbl := gp.ctrl.nextLbl + 1, lblSlots := gp.ctrl.lblSlots.push slots }
      bb.free bb.nxt (GroupMeta0.mk gp.ctrl.nextLbl b bb.venv :: gp.metas) ∧
    bb.venv = pushFreshVids0 pts.length gp.st.nextVid venv ∧
    bb.st.nextVid.toNat = gp.st.nextVid.toNat + pts.length ∧
    bb.st.vslot.size = bb.st.nextVid.toNat ∧
    bb.st.remUses = gp.st.remUses ∧ bb.st.revDirs = gp.st.revDirs ∧
    gp1.ctrl.fnIdx = gp.ctrl.fnIdx ∧ gp1.ctrl.nextLbl.toNat = gp.ctrl.nextLbl.toNat + 1 ∧
    gp1.ctrl.lblSlots.size = gp1.ctrl.nextLbl.toNat ∧
    (∀ l, 1 ≤ l → l < gp.ctrl.nextLbl.toNat →
      gp1.ctrl.lblSlots.getD l [] = gp.ctrl.lblSlots.getD l []) ∧
    SlotPoolInv0 bb.free bb.nxt bb.st.maxSlots maxBd ∧
    gp.nxt.toNat ≤ bb.nxt.toNat ∧ bb.nxt.toNat ≤ gp.nxt.toNat + pts.length ∧
    bb.nxt.toNat ≤ bb.st.nextVid.toNat ∧ gp.st.maxSlots.toNat ≤ bb.st.maxSlots.toNat ∧
    (∀ x, x ∈ bb.free → x ∈ gp.free) ∧
    (∀ v < gp.st.nextVid.toNat, arrGetU0 bb.st.vslot (UInt32.ofNat v) =
      arrGetU0 gp.st.vslot (UInt32.ofNat v)) ∧
    LblInfoOk0 esc bb.st gp1.ctrl info ∧
    (∀ s ∈ slots, s.toNat < bb.nxt.toNat ∧ s ∉ bb.free ∧
      (s ∈ gp.free ∨ gp.nxt.toNat ≤ s.toNat)) := by
  intro gp1 bb slots info
  have hlen_pts : (tyLenU0 pts 0).toNat = pts.length := tyLenU0_eq_of_lt hpts
  have hbb := bindBlockParams0_spec_clean pts venv gp.st gp.free gp.nxt maxBd
    hvsz hnv hpool hnxt_bd
  dsimp only at hbb
  rw [show bindBlockParams0 pts venv gp.st gp.free gp.nxt = bb from rfl] at hbb
  obtain ⟨hbb_venv, hbb_nv, hbb_vsz, hbb_rem, hbb_rd, hbb_pool, hbb_nlo, hbb_nhi, hbb_fr,
    hbb_pres, hbb_sl⟩ := hbb
  have hnl1 : (gp.ctrl.nextLbl + 1).toNat = gp.ctrl.nextLbl.toNat + 1 :=
    u32_add1_toNat7 (lt32_of_lt31_8 hnl.2)
  have hslots_eq : slots =
      (List.range pts.length).map
        (fun j => arrGetU0 bb.st.vslot (gp.st.nextVid + UInt32.ofNat j)) := by
    dsimp only [slots]
    rw [hbb_venv, slotsOfVids0_pushFreshVids0 pts.length (tyLenU0 pts 0) gp.st.nextVid venv
      bb.st.vslot [] hlen_pts (lt32_of_lt31_8 hnv)]
    simp only [List.append_nil]
  have hslots_len : slots.length = pts.length := by
    rw [hslots_eq, List.length_map, List.length_range]
  have hslots_getD : ∀ j < pts.length,
      slots.getD j 0 = arrGetU0 bb.st.vslot (gp.st.nextVid + UInt32.ofNat j) := by
    intro j hj
    rw [listGetD_eq_getElem7 slots 0 j (hslots_len.symm ▸ hj)]
    simp only [hslots_eq, List.getElem_map, List.getElem_range]
  have hslots_nd : slots.Nodup := by
    refine nodup_of_getD7 slots 0 fun i j hi hj hij => ?_
    rw [hslots_len] at hi hj
    rw [hslots_getD i hi, hslots_getD j hj]
    exact (hbb_sl j hj).2.2.2 i hij
  have hslots_mem : ∀ s ∈ slots, s.toNat < bb.nxt.toNat ∧ s ∉ bb.free ∧
      (s ∈ gp.free ∨ gp.nxt.toNat ≤ s.toNat) := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have hj' : j < pts.length := hslots_len ▸ hj
    have hgs := hslots_getD j hj'
    rw [listGetD_eq_getElem7 slots 0 j hj] at hgs
    rw [hgs]; have hbj := hbb_sl j hj'
    exact ⟨hbj.1, hbj.2.1, hbj.2.2.1⟩
  have hctrl1_get_new : gp1.ctrl.lblSlots.getD gp.ctrl.nextLbl.toNat [] = slots := by
    dsimp only [gp1, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
    rw [arrPush_getD7, hctrl_sz]; simp [slots, bb]
  have hctrl1_get_old : ∀ l, 1 ≤ l → l < gp.ctrl.nextLbl.toNat →
      gp1.ctrl.lblSlots.getD l [] = gp.ctrl.lblSlots.getD l [] := fun l _ hl => by
    dsimp only [gp1, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
    rw [arrPush_getD7, hctrl_sz]; simp only [hl, ↓reduceIte]
  have hinfo_ok : LblInfoOk0 esc bb.st gp1.ctrl info := by
    refine ⟨hnl.1, by
        dsimp only [info]
        rw [show gp1.ctrl.nextLbl.toNat = gp.ctrl.nextLbl.toNat + 1 from hnl1]
        exact Nat.lt_succ_self _,
      hctrl1_get_new, hslots_len, hslots_nd, hbb_nv.symm ▸ Nat.le_refl _,
      fun k hk => by dsimp only [info]; rw [← hslots_getD k hk],
      hbb_pool.2.2.1, fun s hs => (hslots_mem s hs).1, hvlen,
      fun v hm => Nat.lt_of_lt_of_le (hvlt v hm) horig,
      fun s hs u hu hescu humem => ?_⟩
    dsimp only [info] at hs hu humem
    have hu_orig : u < origNextVid.toNat := by
      have hlt := hvlt (UInt32.ofNat u) humem
      rwa [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hu (UInt32.toNat_lt _))] at hlt
    have hu_st : u < gp.st.nextVid.toNat := Nat.lt_of_lt_of_le hu_orig horig
    rw [hbb_pres u hu_st]
    have hlu := hw_venv u hu_orig hescu humem
    have hsm := hslots_mem s hs
    intro heq
    rcases hsm.2.2 with hfr | hge
    · exact hlu.2 (heq ▸ hfr)
    · exact Nat.not_lt_of_ge (heq ▸ hge) hlu.1
  exact ⟨rfl, hbb_venv, hbb_nv, by rw [hbb_vsz, hbb_nv], hbb_rem, hbb_rd,
    rfl, hnl1, by dsimp only [gp1, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
                  rw [Array.size_push, hctrl_sz, hnl1],
    hctrl1_get_old, hbb_pool, hbb_nlo, hbb_nhi,
    hbb_nv.symm ▸ Nat.le_trans hbb_nhi (Nat.add_le_add_right hnxt_nv _),
    bindBlockParams0_maxSlots_le pts venv gp.st gp.free gp.nxt,
    hbb_fr, hbb_pres, hinfo_ok, hslots_mem⟩

theorem regaPrepGroup0_spec :
    ∀ (bodies : List (List Ty0 × TFlat0)) (venv : List UInt32) (vT : List Ty0)
      (gp : GroupPrepOut0) (maxBd : Nat) (esc : Array Nat) (origNextVid : UInt32),
      venv.length = vT.length →
      (∀ v ∈ venv, v.toNat < origNextVid.toNat) →
      origNextVid.toNat ≤ gp.st.nextVid.toNat →
      blocksSigLensFitU32 bodies = true →
      gp.st.vslot.size = gp.st.nextVid.toNat →
      gp.st.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 31 →
      SlotPoolInv0 gp.free gp.nxt gp.st.maxSlots maxBd →
      gp.nxt.toNat + blocksParamLen0 bodies ≤ maxBd →
      gp.nxt.toNat ≤ gp.st.nextVid.toNat →
      1 ≤ gp.ctrl.nextLbl.toNat →
      gp.ctrl.nextLbl.toNat + bodies.length < 2 ^ 31 →
      gp.ctrl.lblSlots.size = gp.ctrl.nextLbl.toNat →
      (∀ w < origNextVid.toNat, esc.getD w 0 = 1 → UInt32.ofNat w ∈ venv →
        (arrGetU0 gp.st.vslot (UInt32.ofNat w)).toNat < gp.nxt.toNat ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat w) ∉ gp.free) →
      let gp' := regaPrepGroup0 bodies venv gp
      ∃ glNewFwd : List LblInfo0,
        glNewFwd.length = bodies.length ∧
        gp'.lenv = glNewFwd.reverse.map LblInfo0.lbl ++ gp.lenv ∧
        gp'.metas = (blockMetasFwd0 venv glNewFwd bodies).reverse ++ gp.metas ∧
        gp'.st.nextVid.toNat = gp.st.nextVid.toNat + blocksParamLen0 bodies ∧
        gp'.st.vslot.size = gp'.st.nextVid.toNat ∧
        gp'.st.remUses = gp.st.remUses ∧ gp'.st.revDirs = gp.st.revDirs ∧
        gp'.ctrl.fnIdx = gp.ctrl.fnIdx ∧
        gp'.ctrl.nextLbl.toNat = gp.ctrl.nextLbl.toNat + bodies.length ∧
        gp'.ctrl.lblSlots.size = gp'.ctrl.nextLbl.toNat ∧
        (∀ l, 1 ≤ l → l < gp.ctrl.nextLbl.toNat →
          gp'.ctrl.lblSlots.getD l [] = gp.ctrl.lblSlots.getD l []) ∧
        SlotPoolInv0 gp'.free gp'.nxt gp'.st.maxSlots maxBd ∧
        gp.nxt.toNat ≤ gp'.nxt.toNat ∧
        gp'.nxt.toNat ≤ gp.nxt.toNat + blocksParamLen0 bodies ∧
        gp'.nxt.toNat ≤ gp'.st.nextVid.toNat ∧
        gp.st.maxSlots.toNat ≤ gp'.st.maxSlots.toNat ∧
        (∀ x, x ∈ gp'.free → x ∈ gp.free) ∧
        (∀ v < gp.st.nextVid.toNat, arrGetU0 gp'.st.vslot (UInt32.ofNat v) =
          arrGetU0 gp.st.vslot (UInt32.ofNat v)) ∧
        (glNewFwd.map LblInfo0.lbl).Nodup ∧
        (∀ info ∈ glNewFwd,
          LblInfoOk0 esc gp'.st gp'.ctrl info ∧
          gp.ctrl.nextLbl.toNat ≤ info.lbl.toNat ∧
          info.lbl.toNat < gp'.ctrl.nextLbl.toNat ∧
          info.outerVenv = venv ∧ info.outerVT = vT ∧ info.waiting = true ∧
          info.nxt.toNat ≤ gp'.nxt.toNat ∧
          (∀ s ∈ info.tgts, s.toNat < gp'.nxt.toNat ∧ s ∉ gp'.free ∧
            (s ∈ gp.free ∨ gp.nxt.toNat ≤ s.toNat))) ∧
        (∀ (i : Nat) (hi1 : i < glNewFwd.length) (hi2 : i < bodies.length),
          (glNewFwd[i]'hi1).pts = (bodies[i]'hi2).1 ∧
          (glNewFwd[i]'hi1).outerNextVid.toNat = blockVidOffset0 gp.st.nextVid.toNat bodies i) ∧
        (∀ (i j : Nat) (hi : i < glNewFwd.length) (hj : j < glNewFwd.length),
          i ≠ j → (∀ s ∈ (glNewFwd[i]'hi).tgts, s ∉ (glNewFwd[j]'hj).tgts) ∧
            (glNewFwd[i]'hi).lbl ≠ (glNewFwd[j]'hj).lbl)
  | [], venv, vT, gp, maxBd, esc, origNextVid, _, _, _, _, hvsz, _, hpool, _, hnxt_nv,
      _, _, hctrl_sz, _ => by
    refine ⟨[], rfl, rfl, rfl, rfl, hvsz, rfl, rfl, rfl, rfl, hctrl_sz, fun _ _ _ => rfl,
      hpool, Nat.le_refl _, Nat.le_refl _, hnxt_nv, Nat.le_refl _, fun _ hx => hx,
      fun _ _ => rfl, List.nodup_nil, fun _ hm => False.elim (List.not_mem_nil hm),
      fun _ hi1 _ => False.elim (Nat.not_lt_zero _ hi1),
      fun _ _ hi _ => False.elim (Nat.not_lt_zero _ hi)⟩
  | (pts, b) :: rest, venv, vT, gp, maxBd, esc, origNextVid, hvlen, hvlt, horig, hfit, hvsz,
      hnv, hpool, hnxt_bd, hnxt_nv, hnl1, hnl2, hctrl_sz, hw_venv => by
    simp only [blocksSigLensFitU32, listLenFitsU32, Bool.and_eq_true, decide_eq_true_eq] at hfit
    dsimp only [blocksParamLen0, List.length_cons] at hnv hnxt_bd hnl2
    have hp1 := prepOneBlock0_spec (b := b) (vT := vT) (esc := esc) hvlen hvlt horig hfit.1.1
      hvsz (add_add_lt_left8 hnv) hpool
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hnxt_bd)
      hnxt_nv ⟨hnl1, add_le_lt8 (Nat.succ_le_succ (Nat.zero_le _)) hnl2⟩ hctrl_sz hw_venv
    dsimp only at hp1
    let gp1 := prepOneBlock0 (pts, b) venv gp
    let bb := bindBlockParams0 pts venv gp.st gp.free gp.nxt
    let slots := slotsOfVids0 (tyLenU0 pts 0) bb.venv bb.st.vslot []
    let info0 := LblInfo0.mk gp.ctrl.nextLbl pts slots bb.nxt venv vT gp.st.nextVid true
    obtain ⟨hgp1_eq, hbb_venv, hbb_nv, hbb_vsz, hbb_rem, hbb_rd, hfn1, hnl1', hcsz1, hget1,
      hpool1, hnlo1, hnhi1, hnnv1, hms1, hfr1, hvsl1, hok1, hslots1⟩ := hp1
    have hgp1_eq' : gp1 = GroupPrepOut0.mk (gp.ctrl.nextLbl :: gp.lenv) bb.st
        { gp.ctrl with nextLbl := gp.ctrl.nextLbl + 1, lblSlots := gp.ctrl.lblSlots.push slots }
        bb.free bb.nxt (GroupMeta0.mk gp.ctrl.nextLbl b bb.venv :: gp.metas) := hgp1_eq
    have hnl1_gp1 : gp1.ctrl.nextLbl.toNat = gp.ctrl.nextLbl.toNat + 1 := hnl1'
    have hcsz1_gp1 : gp1.ctrl.lblSlots.size = gp1.ctrl.nextLbl.toNat := hcsz1
    have hget1_gp1 : ∀ l, 1 ≤ l → l < gp.ctrl.nextLbl.toNat →
        gp1.ctrl.lblSlots.getD l [] = gp.ctrl.lblSlots.getD l [] := hget1
    have hfn1_gp1 : gp1.ctrl.fnIdx = gp.ctrl.fnIdx := hfn1
    have hok1_gp1 : LblInfoOk0 esc gp1.st gp1.ctrl info0 := hgp1_eq'.symm ▸ hok1
    have horig1 : origNextVid.toNat ≤ gp1.st.nextVid.toNat := by
      rw [hgp1_eq']; dsimp only; rw [hbb_nv]; exact Nat.le_trans horig (Nat.le_add_right _ _)
    have hw_venv1 : ∀ w < origNextVid.toNat, esc.getD w 0 = 1 → UInt32.ofNat w ∈ venv →
        (arrGetU0 gp1.st.vslot (UInt32.ofNat w)).toNat < gp1.nxt.toNat ∧
        arrGetU0 gp1.st.vslot (UInt32.ofNat w) ∉ gp1.free := by
      intro w hw hesc hwmem
      have hvw := hw_venv w hw hesc hwmem
      rw [hgp1_eq']; dsimp only
      rw [hvsl1 w (Nat.lt_of_lt_of_le hw horig)]
      exact ⟨Nat.lt_of_lt_of_le hvw.1 hnlo1, fun hm => hvw.2 (hfr1 _ hm)⟩
    have ih := regaPrepGroup0_spec rest venv vT gp1 maxBd esc origNextVid hvlen hvlt horig1
      hfit.2 (hgp1_eq'.symm ▸ hbb_vsz)
      (by rw [hgp1_eq']; dsimp only; rw [hbb_nv]; exact add_add_lt8 hnv)
      (hgp1_eq'.symm ▸ hpool1)
      (by rw [hgp1_eq']; dsimp only [bb]
          exact Nat.le_trans (Nat.add_le_add_right hnhi1 _)
            (Nat.add_assoc gp.nxt.toNat pts.length (blocksParamLen0 rest) ▸ hnxt_bd))
      (hgp1_eq'.symm ▸ hnnv1)
      (hnl1_gp1.symm ▸ Nat.le_trans hnl1 (Nat.le_succ _))
      (hnl1_gp1.symm ▸ (add_succ_comm8 gp.ctrl.nextLbl.toNat rest.length ▸ hnl2))
      hcsz1_gp1 hw_venv1
    dsimp only at ih
    obtain ⟨glRest, hlen_r, hlenv_r, hmetas_r, hnv_r, hvsz_r, hrem_r, hrd_r, hfn_r, hnl_r,
      hcsz_r, hget_r, hpool_r, hnlo_r, hnhi_r, hnnv_r, hms_r, hfr_r, hvsl_r, hnd_r, hmem_r,
      hat_r, hdisj_r⟩ := ih
    dsimp only [regaPrepGroup0]
    rw [show prepOneBlock0 (pts, b) venv gp = gp1 from rfl]
    refine ⟨info0 :: glRest, congrArg Nat.succ hlen_r, ?_, ?_, ?_, hvsz_r, ?_, ?_, ?_, ?_, hcsz_r,
      ?_, hpool_r, ?_, ?_, hnnv_r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlenv_r, hgp1_eq']; dsimp only [info0]
      simp only [List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.singleton_append]
    · rw [hmetas_r, hgp1_eq']; dsimp only [blockMetasFwd0, info0]
      rw [← hbb_venv]; dsimp only [bb]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [hnv_r, hgp1_eq']; dsimp only; rw [hbb_nv]; exact Nat.add_assoc ..
    · rw [hrem_r, hgp1_eq']; exact hbb_rem
    · rw [hrd_r, hgp1_eq']; exact hbb_rd
    · rw [hfn_r, hfn1_gp1]
    · rw [hnl_r, hnl1_gp1]; exact (add_succ_comm8 ..).symm
    · intro l hl1 hl2
      rw [hget_r l hl1 (hnl1_gp1.symm ▸ Nat.lt_succ_of_lt hl2)]; exact hget1_gp1 l hl1 hl2
    · exact Nat.le_trans (hgp1_eq'.symm ▸ hnlo1) hnlo_r
    · refine Nat.le_trans hnhi_r ?_
      rw [hgp1_eq']; dsimp only [blocksParamLen0, bb]
      exact Nat.add_assoc gp.nxt.toNat pts.length _ ▸ Nat.add_le_add_right hnhi1 _
    · exact Nat.le_trans (hgp1_eq'.symm ▸ hms1) hms_r
    · intro x hx; exact hfr1 x (hfr_r x (hgp1_eq'.symm ▸ hx))
    · intro v hv
      have hv1 : v < gp1.st.nextVid.toNat := by
        rw [hgp1_eq']; dsimp only; rw [hbb_nv]; exact Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _)
      rw [hvsl_r v hv1, hgp1_eq']; exact hvsl1 v hv
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd_r⟩
      obtain ⟨info', hm', he⟩ := List.mem_map.mp hm
      have hmi := (hmem_r info' hm').2.1
      rw [hnl1_gp1, congrArg UInt32.toNat he] at hmi
      exact Nat.not_le_of_gt (Nat.lt_succ_self _) hmi
    · intro info hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hok0 : LblInfoOk0 esc (regaPrepGroup0 rest venv gp1).st
            (regaPrepGroup0 rest venv gp1).ctrl info0 :=
          lblInfoOk0_mono hok1_gp1 (hnl_r.symm ▸ Nat.le_add_right _ _) hget_r
            (hnv_r.symm ▸ Nat.le_add_right _ _) hms_r hvsl_r
        refine ⟨hok0, Nat.le_refl _,
          by rw [hnl_r, hnl1_gp1]; dsimp only [info0]
             exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _),
          rfl, rfl, rfl, hgp1_eq' ▸ hnlo_r, fun s hs => ?_⟩
        have hsm := hslots1 s hs
        have hnlo_r' : bb.nxt.toNat ≤ (regaPrepGroup0 rest venv gp1).nxt.toNat := hgp1_eq' ▸ hnlo_r
        exact ⟨Nat.lt_of_lt_of_le hsm.1 hnlo_r',
          fun hf => hsm.2.1 (hfr_r s (hgp1_eq'.symm ▸ hf)), hsm.2.2⟩
      · have hr := hmem_r info hm'
        refine ⟨hr.1, Nat.le_trans (Nat.le_add_right _ 1) (hnl1_gp1 ▸ hr.2.1), hr.2.2.1,
          hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, fun s hs => ?_⟩
        have hsr := hr.2.2.2.2.2.2.2 s hs
        refine ⟨hsr.1, hsr.2.1, ?_⟩
        rcases hsr.2.2 with hfg1 | hnx1
        · rw [hgp1_eq'] at hfg1; exact Or.inl (hfr1 s hfg1)
        · rw [hgp1_eq'] at hnx1; exact Or.inr (Nat.le_trans hnlo1 hnx1)
    · intro i hi1 hi2
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ i' =>
        have hr := hat_r i' (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
        dsimp only [List.getElem_cons_succ, blockVidOffset0]
        rw [hgp1_eq'] at hr; dsimp only at hr; rwa [hbb_nv] at hr
    · intro i j hi hj hij
      have hpair : ∀ (k' : Nat) (hk' : k' < glRest.length),
          (∀ s ∈ info0.tgts, s ∉ (glRest[k']'hk').tgts) ∧
          (∀ s ∈ (glRest[k']'hk').tgts, s ∉ info0.tgts) ∧
          info0.lbl ≠ (glRest[k']'hk').lbl := by
        intro k' hk'
        have hmem_k := hmem_r (glRest[k']'hk') (List.getElem_mem hk')
        refine ⟨fun s hs hm => ?_, fun s hs hm => ?_, fun he => ?_⟩
        · have hs0 := hslots1 s hs
          have hsk := hmem_k.2.2.2.2.2.2.2 s hm
          rw [hgp1_eq'] at hsk; dsimp only [bb] at hs0 hsk
          rcases hsk.2.2 with hfr | hge
          · exact hs0.2.1 hfr
          · exact Nat.not_lt_of_ge hge hs0.1
        · have hs0 := hslots1 s hm
          have hsk := hmem_k.2.2.2.2.2.2.2 s hs
          rw [hgp1_eq'] at hsk; dsimp only [bb] at hs0 hsk
          rcases hsk.2.2 with hfr | hge
          · exact hs0.2.1 hfr
          · exact Nat.not_lt_of_ge hge hs0.1
        · have hlt := hmem_k.2.1
          rw [hnl1_gp1, ← he] at hlt
          exact Nat.not_le_of_gt (Nat.lt_succ_self _) hlt
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j' =>
          have hp := hpair j' (Nat.lt_of_succ_lt_succ hj)
          exact ⟨hp.1, hp.2.2⟩
      | succ i' =>
        cases j with
        | zero =>
          have hp := hpair i' (Nat.lt_of_succ_lt_succ hi)
          exact ⟨hp.2.1, hp.2.2.symm⟩
        | succ j' =>
          exact hdisj_r i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (fun h => hij (congrArg Nat.succ h))

theorem regaStep0_group_pre {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hpn_g : curPre.node = .group bodies k) (hpv : curPre.venv = cur.venv)
    (hvlen : cur.venv.length = mCur.vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwfk : WfNode0 ctx mCur.vT (legalAddSigs0 bodies mCur.lT) k)
    (hfitk : k.sigLensFitU32 = true) (hnbk : k.noNegBool = true)
    (hfit_bs : blocksSigLensFitU32 bodies = true)
    (hblocks : ∀ entry ∈ bodies, entry.1.length < 2 ^ 32 ∧
      WfNode0 ctx (pushTys0 entry.1 mCur.vT) (legalAddSigs0 bodies mCur.lT) entry.2 ∧
      entry.2.sigLensFitU32 = true ∧ entry.2.noNegBool = true) :
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    let pOut := prePushGroup0 bodies curPre.venv (PreOut0.mk preSt nextSc [])
    let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
    let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
    preSt1 = preSt ∧
    out = PreOut0.mk pOut.st (nextSc + UInt32.ofNat bodies.length + 1) (pK :: (items ++ restPre)) ∧
    pOut.nextScope.toNat = nextSc.toNat + bodies.length ∧
    pOut.st.nextVid.toNat = preSt.nextVid.toNat + blocksParamLen0 bodies ∧
    (nextSc + UInt32.ofNat bodies.length).toNat = nextSc.toNat + bodies.length ∧
    (nextSc + UInt32.ofNat bodies.length + 1).toNat = nextSc.toNat + bodies.length + 1 ∧
    (∀ v < preSt.nextVid.toNat, pOut.st.defScope.getD v 0 = preSt.defScope.getD v 0) ∧
    (∀ v, preSt.nextVid.toNat ≤ v → v < pOut.st.nextVid.toNat →
      nextSc.toNat ≤ pOut.st.defScope.getD v 0 ∧
      pOut.st.defScope.getD v 0 < nextSc.toNat + bodies.length) ∧
    PreWorkInv0 ctx out.nextScope out.st out.work ∧
    (preRunAux0 (UInt32.ofNat (workNodeCount0 (out.work.map PreItem0.node)))
      out.nextScope out.st out.work).2 = preRes := by
  intro preSt1 out pOut items pK
  have hpreSt1 : preSt1 = preSt := by dsimp only [preSt1]; rw [hpn_g]; rfl
  have hsc_ub := h.pre_inv.nextSc_bound
  rw [List.map_cons, List.length_cons, hpn_g] at hsc_ub
  dsimp only [workNodeCount0, nodeCount0] at hsc_ub
  have hsc_b1_31 : nextSc.toNat + bodies.length + 1 < 2 ^ 31 :=
    sc_grp_ub8 (blocksNodeCount0_ge_len bodies) (nodeCount0_pos k)
      (workPreNodeCount0_ge_len restPre) hsc_ub.1
  have hsc_b1_32 : nextSc.toNat + bodies.length + 1 < 2 ^ 32 := lt32_of_lt31_8 hsc_b1_31
  have hsc_b32 : nextSc.toNat + bodies.length < 2 ^ 32 := add_lt_left8 hsc_b1_32
  have hsc_nb : (nextSc + UInt32.ofNat bodies.length).toNat = nextSc.toNat + bodies.length :=
    u32_add_ofNat_lt7 hsc_b32
  have hsc_nb1 :
      (nextSc + UInt32.ofNat bodies.length + 1).toNat = nextSc.toNat + bodies.length + 1 := by
    rw [u32_add1_toNat7 (hsc_nb.symm ▸ hsc_b1_32), hsc_nb]
  have hnv_bs : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 31 := by
    have hnb := h.pre_inv.nextVid_bound
    rw [List.map_cons, hpn_g] at hnb; dsimp only [workBinderCount0, binderCount0] at hnb
    exact add_le_lt8 (blocksParamLen0_le_binderCount0 bodies)
      (add_add_lt_left8 (add_add_lt_left8 hnb))
  have hsp := prePushGroup0_spec curPre.venv bodies preSt nextSc [] hfit_bs
    (lt32_of_lt31_8 hnv_bs) hsc_b32 h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz
  dsimp only at hsp
  have hout : out = PreOut0.mk pOut.st (nextSc + UInt32.ofNat bodies.length + 1)
      (pK :: (items ++ restPre)) := by
    dsimp only [out, preStepPush0]; rw [hpn_g, hpreSt1]
    change preStepGroup0 bodies k _ _ restPre = _
    dsimp only [preStepGroup0]
    rw [preEnqueueGroup0_eq, show pOut = prePushGroup0 bodies curPre.venv ⟨preSt, nextSc, []⟩
      from rfl, hsp.1, List.append_nil, List.reverse_reverse,
      show pOut.nextScope = nextSc + UInt32.ofNat bodies.length from
        u32_ext7 (hsp.2.1.trans hsc_nb.symm)]
  have hcnt := preBlockItems0_counts curPre.venv preSt.nextVid nextSc bodies
  have hitems_ok := preBlockItems0_ok (ctx := ctx) (vT := mCur.vT)
    (lT' := legalAddSigs0 bodies mCur.lT)
    (venv := curPre.venv) (maxVid := pOut.st.nextVid.toNat) (bodies := bodies)
    (nv := preSt.nextVid) (sc := nextSc) (hpv ▸ hvlen)
    (fun v hm => h.st_nv ▸ hvlt v (hpv ▸ hm))
    (hsp.2.2.1.symm ▸ Nat.le_refl _) (UInt32.toNat_lt _) hsc_b32 hblocks
  have hrest_nodup : (restPre.map PreItem0.scope).Nodup :=
    (List.nodup_cons.mp h.pre_inv.scopes_nodup).2
  have hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat := fun p hp =>
    h.pre_inv.scopes_lt p (List.mem_cons_of_mem _ hp)
  have hnd_items_rest : ((items ++ restPre).map PreItem0.scope).Nodup := by
    rw [List.map_append]
    refine list_nodup_append_of hitems_ok.2.2 hrest_nodup fun s hs1 hs2 => ?_
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hs1
    obtain ⟨p2, hp2, hp2e⟩ := List.mem_map.mp hs2
    exact Nat.not_lt_of_ge (congrArg UInt32.toNat hp2e ▸ hitems_ok.2.1 p1 hp1) (hrest_lt p2 hp2)
  have hnd_all : (pK.scope :: (items ++ restPre).map PreItem0.scope).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd_items_rest⟩
    rw [List.map_append, List.mem_append] at hm
    rcases hm with hm1 | hm2
    · obtain ⟨p1, hp1, hpe⟩ := List.mem_map.mp hm1
      have hpe' := congrArg UInt32.toNat hpe
      dsimp only [pK] at hpe'; rw [hsc_nb] at hpe'
      exact Nat.ne_of_lt (hitems_ok.1 p1 hp1).1 hpe'
    · obtain ⟨p2, hp2, hpe⟩ := List.mem_map.mp hm2
      have hpe' := congrArg UInt32.toNat hpe
      dsimp only [pK] at hpe'; rw [hsc_nb] at hpe'
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hrest_lt p2 hp2) (Nat.le_add_right _ _)) hpe'
  have hpre_inv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
      fun v hv => by
        rw [hsc_nb1]
        by_cases hv0 : v < preSt.nextVid.toNat
        · rw [hsp.2.2.2.2.2.2.1 v hv0]
          exact Nat.lt_of_lt_of_le (h.pre_inv.defScope_lt v hv0)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
        · exact Nat.lt_succ_of_lt (hsp.2.2.2.2.2.2.2.1 v (Nat.le_of_not_lt hv0) hv).2,
      fun v hv => by
        rw [hsp.2.2.2.2.2.2.2.2.2 v]
        by_cases hv0 : v < preSt.nextVid.toNat
        · simp only [hv0, ↓reduceIte]; exact h.pre_inv.escaped_bit v hv0
        · simp only [hv0, ↓reduceIte]; exact Or.inl trivial,
      by simpa only [List.map_cons] using hnd_all,
      fun p hp => by
        rw [hsc_nb1]
        rcases List.mem_cons.mp hp with rfl | hp1
        · dsimp only [pK]; rw [hsc_nb]; exact Nat.lt_succ_self _
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · exact Nat.lt_succ_of_lt (hitems_ok.1 p hp2).1
          · exact Nat.lt_of_lt_of_le (hrest_lt p hp3)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)),
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨mCur.vT, legalAddSigs0 bodies mCur.lT, hpv ▸ hvlen,
            fun v hm => Nat.lt_of_lt_of_le (h.st_nv ▸ hvlt v (hpv ▸ hm))
              (hsp.2.2.1.symm ▸ Nat.le_add_right _ _),
            hwfk, hfitk, hnbk⟩
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · exact (hitems_ok.1 p hp2).2
          · obtain ⟨vT2, lT2, hvl2, hvlt2, hwf2, hfit2, hnb2⟩ :=
              h.pre_inv.items_ok p (List.mem_cons_of_mem _ hp3)
            exact ⟨vT2, lT2, hvl2,
              fun v hm => Nat.lt_of_lt_of_le (hvlt2 v hm) (hsp.2.2.1.symm ▸ Nat.le_add_right _ _),
              hwf2, hfit2, hnb2⟩,
      by rw [hsp.2.2.1]; have hb := h.pre_inv.nextVid_bound
         rw [List.map_cons, hpn_g] at hb; simp only [List.map_cons]
         dsimp only [workBinderCount0, binderCount0, pK, items] at hb ⊢
         rw [List.map_append, workBinderCount0_append]
         have h1 : preSt.nextVid.toNat + blocksParamLen0 bodies +
             (binderCount0 k + (workBinderCount0 (items.map PreItem0.node) +
               workBinderCount0 (restPre.map PreItem0.node))) =
             preSt.nextVid.toNat + (blocksBinderCount0 bodies + binderCount0 k +
               workBinderCount0 (restPre.map PreItem0.node)) := by
           rw [Nat.add_assoc (preSt.nextVid.toNat), add_swap3_8 (blocksParamLen0 bodies),
             ← Nat.add_assoc (blocksParamLen0 bodies), Nat.add_comm (blocksParamLen0 bodies),
             hcnt.2.2.1, ← Nat.add_assoc (binderCount0 k),
             Nat.add_comm (binderCount0 k) (blocksBinderCount0 bodies)]
         exact h1 ▸ hb,
      ⟨by simp only [List.map_cons, List.length_cons, List.length_append]
          dsimp only [workNodeCount0, pK, items]
          rw [List.map_append, workNodeCount0_append, hcnt.2.1, hcnt.1, hsc_nb1]
          exact sc_grp_inv8 hsc_ub.1,
       by simp only [List.map_cons]; dsimp only [workNodeCount0, pK, items]
          rw [List.map_append, workNodeCount0_append, hcnt.2.1]
          have h1 : nodeCount0 k + (blocksNodeCount0 bodies +
              workNodeCount0 (restPre.map PreItem0.node)) ≤
              1 + blocksNodeCount0 bodies + nodeCount0 k +
                workNodeCount0 (restPre.map PreItem0.node) := by
            rw [Nat.add_assoc (1 + blocksNodeCount0 bodies), Nat.add_assoc 1,
              add_swap3_8 (blocksNodeCount0 bodies)]
            exact Nat.le_add_left _ 1
          exact Nat.lt_of_le_of_lt h1 hsc_ub.2⟩,
      by have hb := h.pre_inv.argCount_bound
         rw [List.map_cons, hpn_g] at hb; simp only [List.map_cons]
         dsimp only [workArgCount0, argCount0, pK, items] at hb ⊢
         rw [List.map_append, workArgCount0_append, hcnt.2.2.2]
         rwa [Nat.add_assoc (blocksArgCount0 bodies), add_swap3_8 (blocksArgCount0 bodies)] at hb,
      fun v hv => by
        rw [hsp.2.2.2.2.2.2.2.2.1 v]
        simp only [List.map_cons]; dsimp only [workArgCount0, pK, items]
        rw [List.map_append, workArgCount0_append, hcnt.2.2.2]
        by_cases hv0 : v < preSt.nextVid.toNat
        · simp only [hv0, ↓reduceIte]
          have hb := h.pre_inv.uses_bound v hv0
          rw [List.map_cons, hpn_g] at hb; dsimp only [workArgCount0, argCount0] at hb
          rwa [Nat.add_assoc (blocksArgCount0 bodies), add_swap3_8 (blocksArgCount0 bodies)] at hb
        · simp only [hv0, ↓reduceIte, Nat.zero_add]
          have hb := h.pre_inv.argCount_bound
          rw [List.map_cons, hpn_g] at hb; dsimp only [workArgCount0, argCount0] at hb
          rwa [Nat.add_assoc (blocksArgCount0 bodies), add_swap3_8 (blocksArgCount0 bodies)] at hb⟩
  exact ⟨hpreSt1, hout, hsp.2.1, hsp.2.2.1, hsc_nb, hsc_nb1,
    hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hpre_inv',
    preRun_step_eq7 (lt31_of_lt30_8 h.pre_inv.nextSc_bound.2) h.pre_run⟩

end LeanQbe.T.Bootstrap0
