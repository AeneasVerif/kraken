module

public import LeanQbe.T.Bootstrap0.Sound0Part7

/-!
# Bootstrap Stage B (`Sound0Part8`): `.jnz` / `.group` Lockstep & `compileFn0_maxSlots_lt`

Completes the full lockstep `PrePass0` ↔ `Rega0` proof started in `Sound0Part7`:
* `regaStep0_jnz`: `.jnz` branch target labels, condition release, and `seenJnz := true`.
* `regaStep0_group`: arbitrary `bodies` `.group bodies k` with `ctrl.lblSlots.size` alignment,
  `slotsOfVids0` target tracking, `clearWait` / pairwise disjoint targets, and `waiting` protection.
* `regaStep0_lockstep`, `regaRunAux0_lockstep`, and `compileFn0_maxSlots_lt`
  (x64-only `Compiler0` verification targeting `LeanQbe.T.Amd64.ScalarTarg` via `Sound0Part1`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T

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

private theorem list_nodup_getD_ne {α : Type} :
    ∀ {xs : List α} {d : α} {i j : Nat},
      xs.Nodup → i < xs.length → j < xs.length → i ≠ j → xs.getD i d ≠ xs.getD j d
  | x :: xs, d, 0, j + 1, hx, _, hj, _ => by
    obtain ⟨hx1, _⟩ := List.nodup_cons.mp hx
    have hj' : j < xs.length := by simp only [List.length_cons] at hj; omega
    dsimp only [List.getD]; simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_eq_getElem hj', Option.getD_some]
    intro he
    have hmem := List.getElem_mem hj'
    first | (rw [he] at hmem; exact hx1 hmem) | (rw [← he] at hmem; exact hx1 hmem)
  | x :: xs, d, i + 1, 0, hx, hi, _, _ => by
    obtain ⟨hx1, _⟩ := List.nodup_cons.mp hx
    have hi' : i < xs.length := by simp only [List.length_cons] at hi; omega
    dsimp only [List.getD]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getElem?_eq_getElem hi', Option.getD_some]
    intro he
    have hmem := List.getElem_mem hi'
    first | (rw [he] at hmem; exact hx1 hmem) | (rw [← he] at hmem; exact hx1 hmem)
  | x :: xs, d, i + 1, j + 1, hx, hi, hj, hne => by
    obtain ⟨_, hx2⟩ := List.nodup_cons.mp hx
    dsimp only [List.getD]; rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact list_nodup_getD_ne hx2 (by simp at hi; omega) (by simp at hj; omega) (by omega)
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
    (fun v hv => by
      have hb := h.pre_inv.uses_bound v hv
      rw [List.map_cons] at hb; dsimp only [workArgCount0] at hb; omega)
    (fun v hv => Nat.lt_trans (h.pre_inv.defScope_lt v hv) (UInt32.toNat_lt nextSc))
    h.pre_inv.escaped_bit
  dsimp only at hst1
  have hout : out = PreOut0.mk preSt1 (nextSc + 2)
      (PreItem0.mk e curPre.venv (nextSc + 1) ::
        PreItem0.mk t curPre.venv nextSc :: restPre) := by
    dsimp only [out, preStepPush0]; simp [isTerm0, preStepJnz0, hpn_j]
  have hsc_ub : nextSc.toNat + 2 * (1 + nodeCount0 t + nodeCount0 e +
      workNodeCount0 (restPre.map PreItem0.node)) < 2 ^ 31 + 2 * (restPre.length + 1) ∧
      1 + nodeCount0 t + nodeCount0 e + workNodeCount0 (restPre.map PreItem0.node) < 2 ^ 30 := by
    have := h.pre_inv.nextSc_bound
    rw [List.map_cons, List.length_cons, hpn_j] at this
    dsimp only [workNodeCount0, nodeCount0] at this; exact this
  have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 := u32_add1_toNat7 (by
    have := workPreNodeCount0_ge_len restPre; omega)
  have hsc2 : (nextSc + 2).toNat = nextSc.toNat + 2 := u32_add_ofNat_lt7 (m := 2) (by
    have := workPreNodeCount0_ge_len restPre; omega)
  have hrest_nodup : (restPre.map PreItem0.scope).Nodup := by
    have hnd_sc := h.pre_inv.scopes_nodup
    simp only [List.map_cons, List.nodup_cons] at hnd_sc; exact hnd_sc.2
  have hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat := fun p hp =>
    h.pre_inv.scopes_lt p (List.mem_cons_of_mem _ hp)
  have hnd_scopes : ([nextSc + 1, nextSc] ++ restPre.map PreItem0.scope).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrest_nodup⟩⟩
    · intro hm; rcases List.mem_cons.mp hm with h1 | h1
      · have := congrArg UInt32.toNat h1; omega
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
        have := hrest_lt p hp; have := congrArg UInt32.toNat hpe; omega
    · intro hm; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      have := hrest_lt p hp; have := congrArg UInt32.toNat hpe; omega
  have hpre_inv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨hst1.1 ▸ hst1.2.1.symm ▸ h.pre_inv.defScope_sz,
      hst1.1 ▸ hst1.2.2.1, hst1.1 ▸ hst1.2.2.2.1,
      fun v hv => by have := h.pre_inv.defScope_lt v (hst1.1 ▸ hv); rw [hst1.2.1]; omega,
      fun v hv => hst1.2.2.2.2.1 v (hst1.1 ▸ hv),
      by simpa only [List.map_cons, List.cons_append, List.nil_append] using hnd_scopes,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · dsimp only; omega
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · dsimp only; omega
          · have := hrest_lt p hp2; omega,
      fun p hp => by
        rw [hst1.1]; rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨mCur.vT, mCur.lT, by rw [hpv, hvlen],
            fun v hm => by rw [hpv] at hm; exact h.st_nv ▸ hvlt v hm, hwfe, hfite, hnbe⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact ⟨mCur.vT, mCur.lT, by rw [hpv, hvlen],
              fun v hm => by rw [hpv] at hm; exact h.st_nv ▸ hvlt v hm, hwft, hfitt, hnbt⟩
          · exact h.pre_inv.items_ok p (List.mem_cons_of_mem _ hp2),
      by rw [hst1.1]; have := h.pre_inv.nextVid_bound
         rw [List.map_cons, hpn_j] at this; simp only [List.map_cons]
         dsimp only [workBinderCount0, binderCount0] at this ⊢; omega,
      ⟨by have := hsc_ub.1; simp only [List.map_cons, List.length_cons]
          dsimp only [workNodeCount0]; omega,
       by have := hsc_ub.2; simp only [List.map_cons]; dsimp only [workNodeCount0]; omega⟩,
      by have := h.pre_inv.argCount_bound
         rw [List.map_cons, hpn_j] at this; simp only [List.map_cons]
         dsimp only [workArgCount0, argCount0] at this ⊢; omega,
      fun v hv => by
        rw [hst1.1] at hv
        have hv1 := hst1.2.2.2.2.2 v hv
        have hau : argUses0 (UInt32.ofNat v) curPre.venv c ≤ 1 := by
          cases c <;> simp [argUses0] <;> try split <;> omega
        have hb := h.pre_inv.uses_bound v hv
        rw [List.map_cons, hpn_j] at hb; dsimp only [workArgCount0, argCount0] at hb
        split at hv1
        · rw [hv1.1]; dsimp only [nodeArgsUses0]; rw [hpn_j]; dsimp only [nodeArgsUses0]
          simp only [List.map_cons]; dsimp only [workArgCount0]; omega
        · rw [hv1.1]; simp only [List.map_cons]; dsimp only [workArgCount0]; omega⟩
  exact ⟨hout, hpre_inv', preRun_step_eq7 (by have := h.pre_inv.nextSc_bound.2; omega) h.pre_run⟩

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
  have hst0_eqs : st0.nextVid = st.nextVid ∧ st0.maxSlots = st.maxSlots ∧
      st0.vslot = st.vslot ∧ st0.remUses = st.remUses := by
    dsimp only [st0, regaPrependLbl0]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hrel := releaseArg0_spec preRes.escaped st0.vslot cur.venv ⟨st0.remUses, cur.freeSlots⟩ c
    preRes.nextVid.toNat cur.nextSlot (by have := h.preRes_nv; omega)
    (ActiveDefScope0 preSt (curPre :: restPre))
    (by rw [hst0_eqs.2.2.2]; exact h.st_rem_sz)
    (fun v hv => Nat.lt_of_lt_of_le (hvlt v hv) (by have := h.preRes_uses_lt_bd; omega))
    (by have hva := wfNode0_nodeArgsInVenv0 hwf; rw [← hvlen] at hva; rw [hnd] at hva; exact hva)
    (fun idx heq hesc => by
      subst heq
      have hva := wfNode0_nodeArgsInVenv0 hwf; rw [← hvlen] at hva; rw [hnd] at hva
      have hidx := hva idx rfl
      have hvid_mem : listGetU32 cur.venv idx ∈ cur.venv := by
        rw [listGetU32_eq_listGetD, listGetD_eq_getElem7 _ _ _ hidx]; exact List.getElem_mem _
      have hv_st : (listGetU32 cur.venv idx).toNat < preSt.nextVid.toNat :=
        h.st_nv ▸ hvlt _ hvid_mem
      refine ⟨hv_st, curPre, List.mem_cons_self, ?_⟩
      by_cases he : curPre.scope.toNat = preSt.defScope.getD (listGetU32 cur.venv idx).toNat 0
      · exact he
      · exfalso
        have h0 := hpr_noesc _ hv_st hesc curPre List.mem_cons_self
        simp only [he, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
        have hnz := nodeArgsUses0_zero_of_astZero h0
        dsimp only [nodeArgsUses0] at hnz
        have hev : argUses0 (UInt32.ofNat (listGetU32 cur.venv idx).toNat) cur.venv (.var idx) =
            1 := by simp [argUses0, UInt32.ofNat_toNat]
        omega)
    h.preRes_es_bit
    (fun v hv => by
      rw [hst0_eqs.2.2.2]; exact Nat.lt_of_le_of_lt (h.st_rem_le v hv) (h.preRes_us_bd v hv))
    (fun v hv hesc => by
      rw [hst0_eqs.2.2.2]
      by_cases hpos : 0 < argUses0 (UInt32.ofNat v) cur.venv c
      · have hact : ActiveDefScope0 preSt (curPre :: restPre) v := by
          have hv_st : v < preSt.nextVid.toNat := Nat.lt_of_not_le fun hge => False.elim <| by
            have h0 : argUses0 (UInt32.ofNat v) cur.venv c = 0 := by
              cases c with
              | immBool _ | immBits _ _ => rfl
              | var idx =>
                dsimp only [argUses0]
                have hva := wfNode0_nodeArgsInVenv0 hwf; rw [← hvlen] at hva; rw [hnd] at hva
                have hlt := hvlt (listGetU32 cur.venv idx) (by
                  rw [listGetU32_eq_listGetD, listGetD_eq_getElem7 _ _ _ (hva idx rfl)]
                  exact List.getElem_mem _)
                have hne : listGetU32 cur.venv idx ≠ UInt32.ofNat v := fun he => by
                  have hn := congrArg UInt32.toNat he
                  have hnv_lt : v < 2 ^ 32 :=
                    Nat.lt_trans hv (Nat.lt_trans h.preRes_nv (by decide : 2 ^ 31 < 2 ^ 32))
                  rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hnv_lt] at hn
                  rw [h.st_nv] at hlt; omega
                simp [hne]
            omega
          refine ⟨hv_st, curPre, List.mem_cons_self, ?_⟩
          by_cases he : curPre.scope.toNat = preSt.defScope.getD v 0
          · exact he
          · exfalso
            have h0 := hpr_noesc v hv_st hesc curPre List.mem_cons_self
            simp only [he, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
            have hnz := nodeArgsUses0_zero_of_astZero h0
            dsimp only [nodeArgsUses0] at hnz; omega
        have hsc : curPre.scope.toNat = preSt.defScope.getD v 0 := by
          by_cases he : curPre.scope.toNat = preSt.defScope.getD v 0
          · exact he
          · exfalso
            have h0 := hpr_noesc v hact.1 hesc curPre List.mem_cons_self
            simp only [he, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
            have hnz := nodeArgsUses0_zero_of_astZero h0
            dsimp only [nodeArgsUses0] at hnz; omega
        rw [h.st_rem_active v (h.st_nv ▸ hact.1) hesc hact]
        dsimp only [sameScopeSpineSum0]
        rw [hsc.symm]; simp only [↓reduceIte]
        rw [hpv, hpn_j, ← h.st_nv]; dsimp only [spineUses0, nodeArgsUses0]
        omega
      · omega)
    (fun v hv hDv hev hrv => by
      dsimp only at hrv ⊢
      rw [hst0_eqs.2.2.2] at hrv
      simp only [hst0_eqs.2.2.1, hst0_eqs.2.2.2]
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
    · rw [hst0_eqs.2.2.1] at heq
      dsimp only at hposu; rw [hst0_eqs.2.2.2] at hposu
      have hu_lt : u < st.nextVid.toNat := h.st_nv ▸ hDu.1
      have hne : u ≠ v := fun he => by subst he; rw [hesc1] at hescu; cases hescu
      have hrs := hrel.2.2.2.1 u hu
      dsimp only at hrs hzu; rw [hst0_eqs.2.2.2] at hrs hzu
      rw [hzu] at hrs; simp only [hescu, ↓reduceIte] at hrs
      have hpos_nu : 0 < argUses0 (UInt32.ofNat u) cur.venv c := by omega
      have hsc_u : curPre.scope.toNat = preSt.defScope.getD u 0 := by
        by_cases he : curPre.scope.toNat = preSt.defScope.getD u 0
        · exact he
        · exfalso
          have hp0 := hpr_noesc u (h.st_nv ▸ hu_lt) hescu curPre List.mem_cons_self
          simp only [he, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at hp0
          have hnz := nodeArgsUses0_zero_of_astZero hp0
          dsimp only [nodeArgsUses0] at hnz; omega
      exact (hlive v hv hlv).2.2 u hu_lt hne (Or.inr ⟨hescu, hsc_u, hposu⟩) heq.symm
  have hfree_no_wait : ∀ info ∈ mCur.gl, info.waiting = true →
      ∀ s ∈ info.tgts, s ∉ rel.free := by
    intro info hi hw s hs hm
    rcases (hrel.2.2.2.2.1 _).mp hm with hc | ⟨u, hu, hDu, hescu, hposu, hzu, rfl⟩
    · exact (hwait info hi hw).1 s hs |>.2 hc
    · rw [hst0_eqs.2.2.1] at hs; dsimp only at hposu; rw [hst0_eqs.2.2.2] at hposu
      have hu_lt : u < st.nextVid.toNat := h.st_nv ▸ hDu.1
      have hsc_u : curPre.scope.toNat = preSt.defScope.getD u 0 := by
        have hrs := hrel.2.2.2.1 u hu
        dsimp only at hrs hzu; rw [hst0_eqs.2.2.2] at hrs hzu
        rw [hzu] at hrs; simp only [hescu, ↓reduceIte] at hrs
        by_cases he : curPre.scope.toNat = preSt.defScope.getD u 0
        · exact he
        · exfalso
          have hp0 := hpr_noesc u (h.st_nv ▸ hu_lt) hescu curPre List.mem_cons_self
          simp only [he, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at hp0
          have hnz := nodeArgsUses0_zero_of_astZero hp0
          dsimp only [nodeArgsUses0] at hnz; omega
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
  have hcur_ok := h.items_ok 0 (by simp) (by simp) (by simp)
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
    (fun v hv => by
      have hb := h.pre_inv.uses_bound v hv
      rw [List.map_cons] at hb; dsimp only [workArgCount0] at hb; omega)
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
  have hst0_eqs : st0.nextVid = st.nextVid ∧ st0.maxSlots = st.maxSlots ∧
      st0.vslot = st.vslot ∧ st0.remUses = st.remUses := by
    dsimp only [st0, regaPrependLbl0]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  let rd := jnzPrep0 preRes.escaped c cur st0 ctrl
  let st2 : RegaSt0 := { st0 with remUses := rd.1.remUses, revDirs := rd.2 }
  let ctrl2 : CtrlSt0 :=
    { ctrl with nextLbl := ctrl.nextLbl + 1, lblSlots := ctrl.lblSlots.push [] }
  let tTask := RegaTask0.mk ctrl.nextLbl t cur.venv cur.lenv rd.1.free cur.nextSlot
  let eTask := RegaTask0.mk 0 e cur.venv cur.lenv rd.1.free cur.nextSlot
  have hst2_eqs : st2.nextVid = st.nextVid ∧ st2.maxSlots = st.maxSlots ∧
      st2.vslot = st.vslot := ⟨hst0_eqs.1, hst0_eqs.2.1, hst0_eqs.2.2.1⟩
  have hlen_rest : restPre.length = rest.length := by simpa using h.len_pw
  have hlen_mrest : restMeta.length = rest.length := by simpa using h.len_mw
  have hls_eq : ls.st = st2 ∧ ls.ctrl = ctrl2 ∧ ls.work = eTask :: tTask :: rest := by
    dsimp only [ls, regaStep0]; rw [hnd]
    dsimp only [stepJnzPush0, jnzBuildSt0, jnzWrapRes0, st2, ctrl2, tTask, eTask, rd]
    exact ⟨rfl, rfl, rfl⟩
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
    · have := h.pre_inv.defScope_lt v (h.st_nv ▸ hv)
      rw [hst1.2.1] at hsc_v; dsimp only at hsc_v; omega
  have hnl1 : (ctrl.nextLbl + 1).toNat = ctrl.nextLbl.toNat + 1 :=
    u32_add1_toNat7 (by
      have := h.ctrl_nl
      have hge := workTaskNodeCount0_ge_len rest
      rw [List.map_cons, List.length_cons, hnd] at this
      dsimp only [workNodeCount0, nodeCount0] at this; omega)
  have hctrl2_lt : ctrl.nextLbl.toNat ≤ ctrl2.nextLbl.toNat := by dsimp only [ctrl2]; omega
  have hctrl2_get_old : ∀ l, 1 ≤ l → l < ctrl.nextLbl.toNat →
      ctrl2.lblSlots.getD l [] = ctrl.lblSlots.getD l [] := by
    intro l _ hl
    dsimp only [ctrl2]
    rw [arrPush_getD7, h.seenJnz_ctrl]
    simp [hl]
  have htm_branch : ∀ (lbl : UInt32) (sc : UInt32) (nd : TFlat0),
      nextSc.toNat ≤ sc.toNat → WfNode0 ctx mCur.vT mCur.lT nd → nd.sigLensFitU32 = true →
      nd.noNegBool = true →
      TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped preSt1 st2 ctrl2
        ⟨nd, curPre.venv, sc⟩ ⟨lbl, nd, cur.venv, cur.lenv, rd.1.free, cur.nextSlot⟩ mB := by
    intro lbl sc nd hsc hwfb hfitb hnbb
    refine ⟨rfl, hpv, hvlen, fun v hv => by rw [hst2_eqs.1]; exact hvlt v hv,
      hllen, hgl, fun k h1 h2 h3 => hgi k h1 h2 h3, hwfb, hfitb, hnbb,
      ⟨hrel_nd, hrel_flt, by rw [hst2_eqs.2.1]; exact hpool.2.2.1,
       by rw [hst2_eqs.2.1]; exact h.st_maxSl_le, hpool.2.2.2.2⟩,
      by rw [hst2_eqs.1]; exact hnxt_nv,
      fun info hi => lblInfoOk0_mono (hinfo_ok info hi) hctrl2_lt hctrl2_get_old
        (by rw [hst2_eqs.1]; exact Nat.le_refl _)
        (by rw [hst2_eqs.2.1]; exact Nat.le_refl _)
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
  refine
    { preRes_nv := h.preRes_nv
      preRes_ds_sz := h.preRes_ds_sz
      preRes_us_sz := h.preRes_us_sz
      preRes_es_sz := h.preRes_es_sz
      preRes_es_bit := h.preRes_es_bit
      preRes_us_bd := h.preRes_us_bd
      maxBd_lt := h.maxBd_lt
      pre_inv := hpre_inv'
      pre_run := hpre_run'
      len_pw := by rw [hout_rw, hls_eq.2.2]; simp only [List.length_cons, hlen_rest]
      len_mw := by rw [hls_eq.2.2]; simp only [List.length_cons, hlen_mrest]
      seenJnz_ctrl := by
        rw [hls_eq.2.1]; dsimp only [ctrl2]; rw [Array.size_push, h.seenJnz_ctrl, hnl1]
      maxJump_bd := by
        rw [hls_eq.2.2]; have hm := h.maxJump_bd
        rw [List.map_cons, hnd] at hm
        rw [List.map_cons, List.map_cons]
        dsimp only [workMaxJumpArity0, maxJumpArity0, eTask, tTask] at hm ⊢
        omega
      ctrl_fn := hls_eq.2.1 ▸ h.ctrl_fn
      ctrl_nl := by
        rw [hls_eq.2.1, hls_eq.2.2]; have hnl := h.ctrl_nl
        rw [List.map_cons, List.length_cons, hnd] at hnl
        dsimp only [workNodeCount0, nodeCount0] at hnl
        dsimp only [ctrl2, eTask, tTask]
        rw [List.map_cons, List.map_cons, List.length_cons, List.length_cons]
        dsimp only [workNodeCount0]; rw [hnl1]
        exact ⟨by omega, by omega, by omega⟩
      st_nv := by rw [hls_eq.1, hout_rw, hst2_eqs.1, hst1.1, h.st_nv]
      st_vslot_sz := by rw [hls_eq.1, hst2_eqs.1, hst2_eqs.2.2]; exact h.st_vslot_sz
      st_rem_sz := by rw [hls_eq.1]; exact hrel_sz
      st_maxSl_le := by rw [hls_eq.1, hst2_eqs.2.1]; exact h.st_maxSl_le
      st_rem_le := fun v hv => by
        rw [hls_eq.1]
        have hrs := hrel_rem v hv
        have hle := h.st_rem_le v hv
        rw [hst0_eqs.2.2.2] at hrs
        change rd.1.remUses.getD v 0 ≤ preRes.uses.getD v 0
        rw [hrs]
        split <;> omega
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
            have hlt := hvlt (listGetU32 cur.venv idx) (by
              rw [listGetU32_eq_listGetD, listGetD_eq_getElem7 _ _ _ (hva idx rfl)]
              exact List.getElem_mem _)
            have hne : listGetU32 cur.venv idx ≠ UInt32.ofNat v := fun he => by
              have hn := congrArg UInt32.toNat he
              rw [u32_toNat_ofNat7,
                Nat.mod_eq_of_lt (Nat.lt_trans h2 (by have := h.preRes_nv; omega))] at hn
              omega
            simp [hne]
        change rd.1.remUses.getD v 0 = preRes.uses.getD v 0
        rw [hrs, hnu, Nat.sub_zero]; split <;> rfl
      st_rem_active := fun v hv hesc hact => by
        rw [hls_eq.1] at hv ⊢; rw [hout_rw] at hact ⊢; dsimp only at hv hact ⊢
        rw [hst2_eqs.1] at hv
        rw [hst1.2.1, hst1.1]
        have hdl := h.pre_inv.defScope_lt v (h.st_nv ▸ hv)
        have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 := u32_add1_toNat7 (by
          have hns := h.pre_inv.nextSc_bound
          have hge := workPreNodeCount0_ge_len restPre
          rw [List.map_cons, List.length_cons, hpn_j] at hns
          dsimp only [workNodeCount0, nodeCount0] at hns hge
          omega)
        have hact_rest : ∃ q ∈ restPre, q.scope.toNat = preSt.defScope.getD v 0 := by
          obtain ⟨q, hq, hq_sc⟩ := hact.2
          rw [hst1.2.1] at hq_sc
          rcases List.mem_cons.mp hq with rfl | hq1
          · dsimp only at hq_sc; rw [hsc1] at hq_sc; omega
          · rcases List.mem_cons.mp hq1 with rfl | hq2
            · dsimp only at hq_sc; omega
            · exact ⟨q, hq2, hq_sc⟩
        obtain ⟨q, hq, hq_sc⟩ := hact_rest
        have hact0 : ActiveDefScope0 preSt (curPre :: restPre) v :=
          ⟨h.st_nv ▸ hv, q, List.mem_cons_of_mem _ hq, hq_sc⟩
        have hsc_ne : curPre.scope.toNat ≠ preSt.defScope.getD v 0 := fun he =>
          hrest_scopes q hq (u32_ext7 (by omega))
        have h0 := hpr_noesc v (h.st_nv ▸ hv) hesc curPre List.mem_cons_self
        have hne' : ¬ (curPre.scope.toNat = preSt.defScope.getD v 0) := hsc_ne
        simp only [hne', ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
        have hnz := nodeArgsUses0_zero_of_astZero h0
        dsimp only [nodeArgsUses0] at hnz
        have hrs := hrel_rem v (Nat.lt_of_lt_of_le hv (by have := h.preRes_uses_lt_bd; omega))
        change rd.1.remUses.getD v 0 = _ at hrs
        rw [hst0_eqs.2.2.2] at hrs
        simp only [hesc, ↓reduceIte] at hrs
        change rd.1.remUses.getD v 0 = _
        rw [hrs, hnz, Nat.sub_zero, h.st_rem_active v hv hesc hact0]
        have hne0 : preSt.defScope.getD v 0 ≠ curPre.scope.toNat := hsc_ne.symm
        have hne1 : preSt.defScope.getD v 0 ≠ (nextSc + 1).toNat := by rw [hsc1]; omega
        have hne2 : preSt.defScope.getD v 0 ≠ nextSc.toNat := by omega
        dsimp only [sameScopeSpineSum0]
        simp only [hne0, hne1, hne2, ↓reduceIte, Nat.zero_add]
      items_ok := fun i hi1 hi2 hi3 => by
        let pE : PreItem0 := PreItem0.mk e curPre.venv (nextSc + 1)
        let pT : PreItem0 := PreItem0.mk t curPre.venv nextSc
        have hi1' : i < (pE :: pT :: restPre).length := by rw [hout_rw] at hi1; exact hi1
        have hi2' : i < (eTask :: tTask :: rest).length := by rw [hls_eq.2.2] at hi2; exact hi2
        have hout_st : out.st = preSt1 := by rw [hout_rw]
        rw [show out.work[i] = (pE :: pT :: restPre)[i]'hi1' from by simp [hout_rw, pE, pT],
          show ls.work[i] = (eTask :: tTask :: rest)[i]'hi2' from by simp [hls_eq.2.2],
          hout_st, hls_eq.1, hls_eq.2.1]
        cases i with
        | zero =>
          dsimp only [List.getElem_cons_zero, pE]
          have hns_sc : nextSc.toNat ≤ (nextSc + 1).toNat := by
            have h1 : (nextSc + 1).toNat = nextSc.toNat + 1 := by
              have hb := h.pre_inv.nextSc_bound
              have hgr := workPreNodeCount0_ge_len restPre
              rw [List.map_cons, List.length_cons, hpn_j] at hb
              dsimp only [workNodeCount0, nodeCount0] at hb
              exact u32_add1_toNat7 (by omega)
            omega
          exact htm_branch 0 (nextSc + 1) e hns_sc hwfe hfit.2 hnb.2
        | succ i' =>
          cases i' with
          | zero =>
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, pT]
            exact htm_branch ctrl.nextLbl nextSc t (Nat.le_refl _) hwft hfit.1 hnb.1
          | succ j' =>
            dsimp only [List.getElem_cons_succ]
            have hj'_lt : j' < restPre.length := by simp only [List.length_cons] at hi1'; omega
            have htm := h.items_ok (j' + 1) (by simp only [List.length_cons] at hi1' ⊢; omega)
              (by simp only [List.length_cons] at hi2' ⊢; omega)
              (by simp only [List.length_cons] at hi3 ⊢; omega)
            dsimp only [List.getElem_cons_succ] at htm
            refine taskMetaOk0_mono_rest htm
              (fun w h1 h2 => by rw [hst1.1] at h2; rw [h.st_nv] at h1; omega)
              (fun _ _ => by rw [hst1.2.1]) (by rw [hst1.1]; exact Nat.le_refl _)
              h.st_nv (u32_ext7 (by rw [hst2_eqs.1, h.st_nv, hst1.1]))
              (by rw [hst2_eqs.2.1]; exact Nat.le_refl _)
              (by rw [hst2_eqs.2.1]; exact h.st_maxSl_le)
              (fun _ _ => by rw [hst2_eqs.2.2])
              hctrl2_lt hctrl2_get_old
              (fun v hv hesc hsc => by
                have hsc_ne : curPre.scope.toNat ≠ preSt.defScope.getD v 0 := fun he =>
                  hrest_scopes (restPre[j']'hj'_lt) (List.getElem_mem hj'_lt)
                    (u32_ext7 (hsc ▸ he.symm))
                have h0 := hpr_noesc v (h.st_nv ▸ hv) hesc curPre List.mem_cons_self
                simp only [hsc_ne, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
                have hnz := nodeArgsUses0_zero_of_astZero h0
                dsimp only [nodeArgsUses0] at hnz
                have hrs := hrel_rem v (Nat.lt_of_lt_of_le hv
                  (by have := h.preRes_uses_lt_bd; omega))
                change rd.1.remUses.getD v 0 = _ at hrs
                rw [hst0_eqs.2.2.2] at hrs
                simp only [hesc, ↓reduceIte] at hrs
                change 0 < rd.1.remUses.getD v 0 ↔ _
                rw [hrs, hnz, Nat.sub_zero])
      later_live := fun i j hi1 hi2 hi3 hj1 hj2 hij w hw hlive_j => by
        rw [hls_eq.1, hst2_eqs.1] at hw
        let pE : PreItem0 := PreItem0.mk e curPre.venv (nextSc + 1)
        let pT : PreItem0 := PreItem0.mk t curPre.venv nextSc
        have hi1' : i < (pE :: pT :: restPre).length := by rw [hout_rw] at hi1; exact hi1
        have hj1' : j < (pE :: pT :: restPre).length := by rw [hout_rw] at hj1; exact hj1
        have hi2' : i < (eTask :: tTask :: rest).length := by rw [hls_eq.2.2] at hi2; exact hi2
        have hj2' : j < (eTask :: tTask :: rest).length := by rw [hls_eq.2.2] at hj2; exact hj2
        have hout_st : out.st = preSt1 := by rw [hout_rw]
        rw [show out.work[j] = (pE :: pT :: restPre)[j]'hj1' from by simp [hout_rw, pE, pT],
          show ls.work[j] = (eTask :: tTask :: rest)[j]'hj2' from by simp [hls_eq.2.2],
          hout_st, hls_eq.1] at hlive_j
        rw [show out.work[i] = (pE :: pT :: restPre)[i]'hi1' from by simp [hout_rw, pE, pT],
          show ls.work[i] = (eTask :: tTask :: rest)[i]'hi2' from by simp [hls_eq.2.2],
          hout_st, hls_eq.1]
        have hlive_rest_iff : ∀ (k : Nat) (hk1 : k < restPre.length) (hk2 : k < rest.length),
            LiveInTask0 preRes.escaped preSt1 st2 restPre[k] rest[k] w ↔
            LiveInTask0 preRes.escaped preSt st restPre[k] rest[k] w := by
          intro k hk1 hk2
          simp only [LiveInTask0]; rw [hst1.2.1]
          have hrs := hrel_rem w (Nat.lt_of_lt_of_le hw
            (by have := h.preRes_uses_lt_bd; omega))
          rw [hst0_eqs.2.2.2] at hrs
          rcases h.preRes_es_bit w (Nat.lt_of_lt_of_le hw
              (by have := h.preRes_uses_lt_bd; omega)) with he0 | he1
          · simp only [he0, ↓reduceIte] at hrs
            by_cases hsc : restPre[k].scope.toNat = preSt.defScope.getD w 0
            · have hne_s : ¬ (curPre.scope.toNat = preSt.defScope.getD w 0) := fun he =>
                hrest_scopes (restPre[k]'hk1) (List.getElem_mem hk1) (u32_ext7 (hsc.trans he.symm))
              have h0 := hpr_noesc w (h.st_nv ▸ hw) he0 curPre List.mem_cons_self
              simp only [hne_s, ↓reduceIte, hpn_j, hpv, ← h.st_nv] at h0
              have hnz := nodeArgsUses0_zero_of_astZero h0
              dsimp only [nodeArgsUses0] at hnz
              dsimp only [st2]
              rw [hrs, hnz, Nat.sub_zero]
            · simp only [he0, hsc, Nat.zero_ne_one, false_and, false_or]
          · simp only [he1, Nat.one_ne_zero, false_and, or_false]
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero =>
            cases i with
            | zero =>
              dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, pT] at hlive_j ⊢
              obtain ⟨hes, hvmem⟩ := hlive_branch' ctrl.nextLbl nextSc (Nat.le_refl _) t
                rd.1.free w hw hlive_j
              exact Or.inl (Or.inl ⟨hes, hvmem⟩)
            | succ _ => omega
          | succ k =>
            dsimp only [List.getElem_cons_succ] at hlive_j
            have hk1_lt : k < restPre.length := by simp only [List.length_cons] at hj1'; omega
            have hk2_lt : k < rest.length := by simp only [List.length_cons] at hj2'; omega
            have hk1_s : k + 1 < (curPre :: restPre).length := by
              simp only [List.length_cons]; omega
            have hk2_s : k + 1 < (cur :: rest).length := by simp only [List.length_cons]; omega
            have hj_old := (hlive_rest_iff k hk1_lt hk2_lt).mp hlive_j
            cases i with
            | zero =>
              dsimp only [List.getElem_cons_zero]
              have hcov := h.later_live 0 (k + 1) (by simp) (by simp) (by simp)
                hk1_s hk2_s (Nat.zero_lt_succ k) w hw hj_old
              rcases hcov with hl0 | ⟨info, hm, hwt, hsl⟩
              · left
                rcases hl0 with ⟨hes, hvmem⟩ | ⟨hes, hsc, _⟩
                · exact Or.inl ⟨hes, hvmem⟩
                · exfalso
                  dsimp only [List.getElem_cons_zero] at hsc
                  rcases hj_old with ⟨hes1, _⟩ | ⟨_, hsc_j, _⟩
                  · rw [hes] at hes1; cases hes1
                  · exact hrest_scopes (restPre[k]'hk1_lt) (List.getElem_mem hk1_lt)
                      (u32_ext7 (hsc_j.trans hsc.symm))
              · right; refine ⟨info, hm, hwt, ?_⟩
                rw [hst2_eqs.2.2]; exact hsl
            | succ i' =>
              cases i' with
              | zero =>
                dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
                have hcov := h.later_live 0 (k + 1) (by simp) (by simp) (by simp)
                  hk1_s hk2_s (Nat.zero_lt_succ k) w hw hj_old
                rcases hcov with hl0 | ⟨info, hm, hwt, hsl⟩
                · left
                  rcases hl0 with ⟨hes, hvmem⟩ | ⟨hes, hsc, _⟩
                  · exact Or.inl ⟨hes, hvmem⟩
                  · exfalso
                    dsimp only [List.getElem_cons_zero] at hsc
                    rcases hj_old with ⟨hes1, _⟩ | ⟨_, hsc_j, _⟩
                    · rw [hes] at hes1; cases hes1
                    · exact hrest_scopes (restPre[k]'hk1_lt) (List.getElem_mem hk1_lt)
                        (u32_ext7 (hsc_j.trans hsc.symm))
                · right; refine ⟨info, hm, hwt, ?_⟩
                  rw [hst2_eqs.2.2]; exact hsl
              | succ m =>
                dsimp only [List.getElem_cons_succ]
                have hm1_lt : m < restPre.length := by simp only [List.length_cons] at hi1'; omega
                have hm2_lt : m < rest.length := by simp only [List.length_cons] at hi2'; omega
                have hm1_s : m + 1 < (curPre :: restPre).length := by
                  simp only [List.length_cons]; omega
                have hm2_s : m + 1 < (cur :: rest).length := by
                  simp only [List.length_cons]; omega
                have hm3_s : m + 1 < (mCur :: restMeta).length := by
                  have := hlen_mrest; simp only [List.length_cons]; omega
                have hcov := h.later_live (m + 1) (k + 1) hm1_s hm2_s hm3_s
                  hk1_s hk2_s (by omega) w hw hj_old
                rcases hcov with hli | ⟨info, hm, hwt, hsl⟩
                · left; exact (hlive_rest_iff m hm1_lt hm2_lt).mpr hli
                · right; refine ⟨info, hm, hwt, ?_⟩
                  rw [hst2_eqs.2.2]; exact hsl }

@[expose] def clearWait (lbl : UInt32) (gl : List LblInfo0) : List LblInfo0 :=
  gl.map fun info => if info.lbl = lbl then { info with waiting := false } else info

theorem clearWait_length (lbl : UInt32) (gl : List LblInfo0) :
    (clearWait lbl gl).length = gl.length := List.length_map _

theorem clearWait_getElem {lbl : UInt32} {gl : List LblInfo0} {i : Nat}
    (h1 : i < (clearWait lbl gl).length) (h2 : i < gl.length) :
    (clearWait lbl gl)[i].lbl = gl[i].lbl ∧ (clearWait lbl gl)[i].pts = gl[i].pts := by
  simp only [clearWait, List.getElem_map]; split <;> exact ⟨rfl, rfl⟩

theorem mem_clearWait_info {info : LblInfo0} {gl : List LblInfo0}
    (hm : info ∈ gl) : { info with waiting := false } ∈ clearWait info.lbl gl := by
  dsimp only [clearWait]; exact List.mem_map.mpr ⟨info, hm, by simp⟩

theorem clearWait_mem_inv {lbl : UInt32} {gl : List LblInfo0} {x : LblInfo0}
    (hx : x ∈ clearWait lbl gl) :
    x ∈ gl ∨ (∃ info ∈ gl, info.lbl = lbl ∧ x = { info with waiting := false }) := by
  obtain ⟨info, hm, he⟩ := List.mem_map.mp hx
  split at he
  · rename_i hlbl; exact Or.inr ⟨info, hm, hlbl, he.symm⟩
  · rw [← he]; exact Or.inl hm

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
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: gl, _ :: bs, h => by
    simp only [blockTasksFwd0, List.length_cons]
    exact congrArg Nat.succ (blockTasksFwd0_len venv lenv free nxt gl bs (by simp at h; omega))

theorem blockTasksFwd0_map_node (venv lenv free : List UInt32) (nxt : UInt32) :
    ∀ (gl : List LblInfo0) (bs : List (List Ty0 × TFlat0)),
      gl.length = bs.length →
      (blockTasksFwd0 venv lenv free nxt gl bs).map RegaTask0.node = bs.map Prod.snd
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: gl, (_, b) :: bs, h => by
    simp only [blockTasksFwd0, List.map_cons]
    exact congrArg (b :: ·) (blockTasksFwd0_map_node venv lenv free nxt gl bs (by simp at h; omega))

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
    | nil => simp only [List.length_cons, List.length_nil] at hg; omega
    | cons _ bs =>
      cases i with
      | zero => rfl
      | succ i =>
        exact ih (by simp only [List.length_cons] at hg; omega)
          (by simpa [blockTasksFwd0] using h1) (by simpa using h2) (by simpa using h3)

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

private theorem legalAddSigs0_eq_map_pts_rev :
    ∀ (bodies : List (List Ty0 × TFlat0)) (acc : List (List Ty0)),
      legalAddSigs0 bodies acc = (bodies.map Prod.fst).reverse ++ acc
  | [], acc => rfl
  | (pts, _) :: rest, acc => by
    simp only [legalAddSigs0, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact legalAddSigs0_eq_map_pts_rev rest (pts :: acc)

private theorem preBlockItems0_at_lt (venv : List UInt32) :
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
    rw [show sc + UInt32.ofNat 0 = sc from u32_ext7 (by simp),
      UInt32.ofNat_toNat]
    exact ⟨rfl, by simp, Nat.le_refl _, by omega⟩
  | (pts, b) :: rest, nv, sc, hnv, hsc, i + 1, h1, h2 => by
    dsimp only [blocksParamLen0, List.length_cons] at hnv hsc
    have hnv1 : (nv + UInt32.ofNat pts.length).toNat = nv.toNat + pts.length := by
      rw [UInt32.toNat_add, u32_toNat_ofNat7,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsc1 : (sc + 1).toNat = sc.toNat + 1 := u32_add1_toNat7 (by omega)
    have ih := preBlockItems0_at_lt venv rest (nv + UInt32.ofNat pts.length) (sc + 1)
      (by rw [hnv1]; omega) (by rw [hsc1]; omega) i (by simpa [preBlockItems0] using h1)
      (by simp only [List.length_cons] at h2; omega)
    dsimp only [preBlockItems0, List.getElem_cons_succ, blockVidOffset0, blocksParamLen0]
    rw [hnv1, hsc1] at ih
    have hsc_i : sc + 1 + UInt32.ofNat i = sc + UInt32.ofNat (i + 1) := by
      apply u32_ext7
      rw [UInt32.toNat_add (sc + 1) (UInt32.ofNat i), hsc1, u32_toNat_ofNat7,
        UInt32.toNat_add sc (UInt32.ofNat (i + 1)), u32_toNat_ofNat7]
      have hi : i < rest.length := by simp only [List.length_cons] at h2; omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsc_i] at ih
    exact ⟨ih.1, by rw [ih.2.1]; omega, Nat.le_trans (Nat.le_add_right _ _) ih.2.2.1, by omega⟩

private theorem prePushGroup0_defScope_at (venv : List UInt32) :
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
  | (pts, b) :: rest, st, nextSc, acc, hfit, hnv, hsc, hds, hus, hes, 0, _, v, hv1, hv2, hdv => by
    simp only [blocksSigLensFitU32, listLenFitsU32, Bool.and_eq_true, decide_eq_true_eq] at hfit
    dsimp only [blocksParamLen0, List.length_cons] at hnv hsc
    have hlen : (tyLenU0 pts 0).toNat = pts.length := tyLenU0_eq_of_lt hfit.1.1
    have hbind := preBindLoop0_spec pts.length (tyLenU0 pts 0) nextSc venv st hlen
      (by omega) hds hus hes
    dsimp only at hbind
    let st1 := (preBindLoop0 (tyLenU0 pts 0) nextSc venv st).2
    let item0 := PreItem0.mk b (pushFreshVids0 pts.length st.nextVid venv) nextSc
    have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 := u32_add1_toNat7 (by omega)
    have hsp_rest := prePushGroup0_spec venv rest st1 (nextSc + 1) (item0 :: acc) hfit.2
      (by rw [hbind.2.1]; omega) (by rw [hsc1]; omega)
      (hbind.2.2.1.trans hbind.2.1.symm) (hbind.2.2.2.1.trans hbind.2.1.symm)
      (hbind.2.2.2.2.1.trans hbind.2.1.symm)
    dsimp only at hsp_rest
    have heq_s : prePushGroup0 ((pts, b) :: rest) venv (PreOut0.mk st nextSc acc) =
        prePushGroup0 rest venv (PreOut0.mk st1 (nextSc + 1) (item0 :: acc)) := by
      dsimp only [prePushGroup0, prePushOne0]; rw [hbind.1]
    dsimp only [blockVidOffset0, List.getElem_cons_zero]
    rw [heq_s] at hv2 hdv
    by_cases hv_lt1 : v < st1.nextVid.toNat
    · rw [hbind.2.1] at hv_lt1; exact ⟨hv1, hv_lt1⟩
    · exfalso
      have hm := (hsp_rest.2.2.2.2.2.2.2.1 v (Nat.le_of_not_lt hv_lt1) hv2).1
      rw [hsc1] at hm; omega
  | (pts, b) :: rest, st, nextSc, acc, hfit, hnv, hsc, hds, hus, hes, i + 1, hi, v,
      hv1, hv2, hdv => by
    simp only [blocksSigLensFitU32, listLenFitsU32, Bool.and_eq_true, decide_eq_true_eq] at hfit
    dsimp only [blocksParamLen0, List.length_cons] at hnv hsc
    have hlen : (tyLenU0 pts 0).toNat = pts.length := tyLenU0_eq_of_lt hfit.1.1
    have hbind := preBindLoop0_spec pts.length (tyLenU0 pts 0) nextSc venv st hlen
      (by omega) hds hus hes
    dsimp only at hbind
    let st1 := (preBindLoop0 (tyLenU0 pts 0) nextSc venv st).2
    let item0 := PreItem0.mk b (pushFreshVids0 pts.length st.nextVid venv) nextSc
    have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 := u32_add1_toNat7 (by omega)
    have hsp_rest := prePushGroup0_spec venv rest st1 (nextSc + 1) (item0 :: acc) hfit.2
      (by rw [hbind.2.1]; omega) (by rw [hsc1]; omega)
      (hbind.2.2.1.trans hbind.2.1.symm) (hbind.2.2.2.1.trans hbind.2.1.symm)
      (hbind.2.2.2.2.1.trans hbind.2.1.symm)
    dsimp only at hsp_rest
    have heq_s : prePushGroup0 ((pts, b) :: rest) venv (PreOut0.mk st nextSc acc) =
        prePushGroup0 rest venv (PreOut0.mk st1 (nextSc + 1) (item0 :: acc)) := by
      dsimp only [prePushGroup0, prePushOne0]; rw [hbind.1]
    rw [heq_s] at hv2 hdv
    by_cases hv_lt1 : v < st1.nextVid.toNat
    · exfalso
      rw [hsp_rest.2.2.2.2.2.2.1 v hv_lt1, hbind.2.2.2.2.2.1 v] at hdv
      have hn0 : ¬ v < st.nextVid.toNat := by omega
      have hv_lt1' : v < st.nextVid.toNat + pts.length := by rw [← hbind.2.1]; exact hv_lt1
      simp only [hn0, hv_lt1', ↓reduceIte] at hdv
      omega
    · have hih := prePushGroup0_defScope_at venv rest st1 (nextSc + 1) (item0 :: acc) hfit.2
        (by rw [hbind.2.1]; omega) (by rw [hsc1]; omega)
        (hbind.2.2.1.trans hbind.2.1.symm) (hbind.2.2.2.1.trans hbind.2.1.symm)
        (hbind.2.2.2.2.1.trans hbind.2.1.symm)
        i (by simp only [List.length_cons] at hi; omega) v
        (Nat.le_of_not_lt hv_lt1) hv2 (by rw [hsc1]; omega)
      dsimp only [blockVidOffset0, List.getElem_cons_succ]
      rw [hbind.2.1] at hih; exact hih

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
    hvsz (by omega) hpool hnxt_bd
  dsimp only at hbb
  rw [show bindBlockParams0 pts venv gp.st gp.free gp.nxt = bb from rfl] at hbb
  obtain ⟨hbb_venv, hbb_nv, hbb_vsz, hbb_rem, hbb_rd, hbb_pool, hbb_nlo, hbb_nhi, hbb_fr,
    hbb_pres, hbb_sl⟩ := hbb
  have hnl1 : (gp.ctrl.nextLbl + 1).toNat = gp.ctrl.nextLbl.toNat + 1 :=
    u32_add1_toNat7 (by omega)
  have hslots_eq : slots =
      (List.range pts.length).map
        (fun j => arrGetU0 bb.st.vslot (gp.st.nextVid + UInt32.ofNat j)) := by
    dsimp only [slots]
    rw [hbb_venv, slotsOfVids0_pushFreshVids0 pts.length (tyLenU0 pts 0) gp.st.nextVid venv
      bb.st.vslot [] hlen_pts (by omega)]
    simp only [List.append_nil]
  have hslots_len : slots.length = pts.length := by
    rw [hslots_eq, List.length_map, List.length_range]
  have hslots_getD : ∀ j < pts.length,
      slots.getD j 0 = arrGetU0 bb.st.vslot (gp.st.nextVid + UInt32.ofNat j) := by
    intro j hj
    rw [listGetD_eq_getElem7 slots 0 j (by rw [hslots_len]; exact hj)]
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
    have hj' : j < pts.length := by rwa [← hslots_len]
    have hgs := hslots_getD j hj'
    rw [listGetD_eq_getElem7 slots 0 j hj] at hgs
    rw [hgs]; have hbj := hbb_sl j hj'
    exact ⟨hbj.1, hbj.2.1, hbj.2.2.1⟩
  have hctrl1_get_new : gp1.ctrl.lblSlots.getD gp.ctrl.nextLbl.toNat [] = slots := by
    dsimp only [gp1, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
    rw [arrPush_getD7, hctrl_sz]; simp [slots, bb]
  have hctrl1_get_old : ∀ l, 1 ≤ l → l < gp.ctrl.nextLbl.toNat →
      gp1.ctrl.lblSlots.getD l [] = gp.ctrl.lblSlots.getD l [] := by
    intro l _ hl
    dsimp only [gp1, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
    rw [arrPush_getD7, hctrl_sz]; simp [hl]
  have hinfo_ok : LblInfoOk0 esc bb.st gp1.ctrl info := by
    refine ⟨hnl.1, by dsimp only [info]; rw [show gp1.ctrl.nextLbl.toNat = gp.ctrl.nextLbl.toNat + 1
      from by dsimp only [gp1, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
              exact hnl1]; omega,
      hctrl1_get_new, hslots_len, hslots_nd, by dsimp only [info]; omega,
      fun k hk => by dsimp only [info]; rw [← hslots_getD k hk],
      hbb_pool.2.2.1, fun s hs => (hslots_mem s hs).1, hvlen,
      fun v hm => Nat.lt_of_lt_of_le (hvlt v hm) horig,
      fun s hs u hu hescu humem => ?_⟩
    dsimp only [info] at hs hu humem
    have hu_orig : u < origNextVid.toNat := by
      have := hvlt (UInt32.ofNat u) humem
      rwa [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hu (UInt32.toNat_lt _))] at this
    have hu_st : u < gp.st.nextVid.toNat := Nat.lt_of_lt_of_le hu_orig horig
    rw [hbb_pres u hu_st]
    have hlu := hw_venv u hu_orig hescu humem
    have hsm := hslots_mem s hs
    intro heq
    rcases hsm.2.2 with hfr | hge
    · exact hlu.2 (heq ▸ hfr)
    · have := hlu.1; rw [heq] at this; omega
  exact ⟨rfl, hbb_venv, hbb_nv, by rw [hbb_vsz, hbb_nv], hbb_rem, hbb_rd,
    rfl, hnl1, by dsimp only [gp1, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
                  rw [Array.size_push, hctrl_sz, hnl1],
    hctrl1_get_old, hbb_pool, hbb_nlo, hbb_nhi, by omega,
    bindBlockParams0_maxSlots_le pts venv gp.st gp.free gp.nxt,
    hbb_fr, hbb_pres, hinfo_ok, hslots_mem⟩

private theorem regaPrepGroup0_spec :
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
      hvsz (by omega) hpool (by omega) hnxt_nv ⟨hnl1, by omega⟩ hctrl_sz hw_venv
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
    have hok1_gp1 : LblInfoOk0 esc gp1.st gp1.ctrl info0 := by
      dsimp only [gp1]; rw [hgp1_eq]; exact hok1
    have horig1 : origNextVid.toNat ≤ gp1.st.nextVid.toNat := by
      rw [hgp1_eq']; dsimp only; rw [hbb_nv]; omega
    have hw_venv1 : ∀ w < origNextVid.toNat, esc.getD w 0 = 1 → UInt32.ofNat w ∈ venv →
        (arrGetU0 gp1.st.vslot (UInt32.ofNat w)).toNat < gp1.nxt.toNat ∧
        arrGetU0 gp1.st.vslot (UInt32.ofNat w) ∉ gp1.free := by
      intro w hw hesc hwmem
      have hvw := hw_venv w hw hesc hwmem
      rw [hgp1_eq']; dsimp only
      rw [hvsl1 w (Nat.lt_of_lt_of_le hw horig)]
      exact ⟨Nat.lt_of_lt_of_le hvw.1 hnlo1, fun hm => hvw.2 (hfr1 _ hm)⟩
    have ih := regaPrepGroup0_spec rest venv vT gp1 maxBd esc origNextVid hvlen hvlt horig1
      hfit.2 (by rw [hgp1_eq']; exact hbb_vsz)
      (by rw [hgp1_eq']; dsimp only; rw [hbb_nv]; omega)
      (by rw [hgp1_eq']; exact hpool1)
      (by rw [hgp1_eq']; dsimp only [bb]; have := hnhi1; omega)
      (by rw [hgp1_eq']; exact hnnv1)
      (by rw [hnl1_gp1]; omega) (by rw [hnl1_gp1]; omega)
      hcsz1_gp1 hw_venv1
    dsimp only at ih
    obtain ⟨glRest, hlen_r, hlenv_r, hmetas_r, hnv_r, hvsz_r, hrem_r, hrd_r, hfn_r, hnl_r,
      hcsz_r, hget_r, hpool_r, hnlo_r, hnhi_r, hnnv_r, hms_r, hfr_r, hvsl_r, hnd_r, hmem_r,
      hat_r, hdisj_r⟩ := ih
    dsimp only [regaPrepGroup0]
    rw [show prepOneBlock0 (pts, b) venv gp = gp1 from rfl]
    refine ⟨info0 :: glRest, by simp [hlen_r], ?_, ?_, ?_, hvsz_r, ?_, ?_, ?_, ?_, hcsz_r, ?_,
      hpool_r, ?_, ?_, hnnv_r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlenv_r, hgp1_eq']; dsimp only [info0]
      simp only [List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.singleton_append]
    · rw [hmetas_r, hgp1_eq']; dsimp only [blockMetasFwd0, info0]
      rw [← hbb_venv]; dsimp only [bb]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [hnv_r, hgp1_eq']; dsimp only; rw [hbb_nv]; simp only [blocksParamLen0]; omega
    · rw [hrem_r, hgp1_eq']; exact hbb_rem
    · rw [hrd_r, hgp1_eq']; exact hbb_rd
    · rw [hfn_r, hfn1_gp1]
    · rw [hnl_r, hnl1_gp1]; simp only [List.length_cons]; omega
    · intro l hl1 hl2
      rw [hget_r l hl1 (by rw [hnl1_gp1]; omega)]; exact hget1_gp1 l hl1 hl2
    · exact Nat.le_trans (by rw [hgp1_eq']; exact hnlo1) hnlo_r
    · refine Nat.le_trans hnhi_r ?_
      rw [hgp1_eq']; dsimp only [blocksParamLen0, bb]; have := hnhi1; omega
    · exact Nat.le_trans (by rw [hgp1_eq']; exact hms1) hms_r
    · intro x hx; exact hfr1 x (hfr_r x (by rw [hgp1_eq']; exact hx))
    · intro v hv
      have hv1 : v < gp1.st.nextVid.toNat := by rw [hgp1_eq']; dsimp only; rw [hbb_nv]; omega
      rw [hvsl_r v hv1, hgp1_eq']; exact hvsl1 v hv
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd_r⟩
      obtain ⟨info', hm', he⟩ := List.mem_map.mp hm
      have hmi := (hmem_r info' hm').2.1
      rw [hnl1_gp1] at hmi
      have hn : info'.lbl.toNat = info0.lbl.toNat := congrArg UInt32.toNat he
      dsimp only [info0] at hn; omega
    · intro info hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hok0 : LblInfoOk0 esc (regaPrepGroup0 rest venv gp1).st
            (regaPrepGroup0 rest venv gp1).ctrl info0 :=
          lblInfoOk0_mono hok1_gp1
            (by rw [hnl_r, hnl1_gp1]; omega)
            (fun l hl1 hl2 => hget_r l hl1 hl2)
            (by rw [hnv_r]; exact Nat.le_add_right _ _)
            hms_r
            (fun v hv => hvsl_r v hv)
        refine ⟨hok0, Nat.le_refl _, by rw [hnl_r, hnl1_gp1]; dsimp only [info0]; omega,
          rfl, rfl, rfl, by rw [hgp1_eq'] at hnlo_r; exact hnlo_r, fun s hs => ?_⟩
        have hsm := hslots1 s hs
        have hnlo_r' : bb.nxt.toNat ≤ (regaPrepGroup0 rest venv gp1).nxt.toNat := by
          rw [hgp1_eq'] at hnlo_r; exact hnlo_r
        exact ⟨Nat.lt_of_lt_of_le hsm.1 hnlo_r',
          fun hf => hsm.2.1 (hfr_r s (by rw [hgp1_eq']; exact hf)), hsm.2.2⟩
      · have hr := hmem_r info hm'
        refine ⟨hr.1, by have := hr.2.1; rw [hnl1_gp1] at this; omega, hr.2.2.1,
          hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, fun s hs => ?_⟩
        have hsr := hr.2.2.2.2.2.2.2 s hs
        refine ⟨hsr.1, hsr.2.1, ?_⟩
        rcases hsr.2.2 with hfg1 | hnx1
        · rw [hgp1_eq'] at hfg1; exact Or.inl (hfr1 s hfg1)
        · rw [hgp1_eq'] at hnx1; dsimp only at hnx1
          exact Or.inr (Nat.le_trans hnlo1 hnx1)
    · intro i hi1 hi2
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ i' =>
        have hr := hat_r i' (by simp only [List.length_cons] at hi1; omega)
          (by simp only [List.length_cons] at hi2; omega)
        dsimp only [List.getElem_cons_succ, blockVidOffset0]
        rw [hgp1_eq'] at hr; dsimp only at hr; rw [hbb_nv] at hr
        exact hr
    · intro i j hi hj hij
      have hpair : ∀ (idx : Nat) (hidx : 0 < idx) (hjl : idx < (info0 :: glRest).length),
          (∀ s ∈ info0.tgts, s ∉ ((info0 :: glRest)[idx]'hjl).tgts) ∧
          (∀ s ∈ ((info0 :: glRest)[idx]'hjl).tgts, s ∉ info0.tgts) ∧
          info0.lbl ≠ ((info0 :: glRest)[idx]'hjl).lbl := by
        intro idx hidx hjl
        cases idx with
        | zero => omega
        | succ k' =>
          have hk' : k' < glRest.length := by simp only [List.length_cons] at hjl; omega
          have hmem_k := hmem_r (glRest[k']'hk') (List.getElem_mem hk')
          refine ⟨fun s hs hm => ?_, fun s hs hm => ?_, fun he => ?_⟩
          · have hs0 := hslots1 s hs
            have hsk := hmem_k.2.2.2.2.2.2.2 s hm
            rw [hgp1_eq'] at hsk; dsimp only [bb] at hs0 hsk
            rcases hsk.2.2 with hfr | hge
            · exact hs0.2.1 hfr
            · have := hs0.1; omega
          · have hs0 := hslots1 s hm
            have hsk := hmem_k.2.2.2.2.2.2.2 s hs
            rw [hgp1_eq'] at hsk; dsimp only [bb] at hs0 hsk
            rcases hsk.2.2 with hfr | hge
            · exact hs0.2.1 hfr
            · have := hs0.1; omega
          · have := hmem_k.2.1
            dsimp only [List.getElem_cons_succ] at he
            rw [hnl1_gp1, ← he] at this; dsimp only [info0] at this; omega
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j' =>
          have hp := hpair (j' + 1) (Nat.zero_lt_succ j') hj
          exact ⟨hp.1, hp.2.2⟩
      | succ i' =>
        cases j with
        | zero =>
          have hp := hpair (i' + 1) (Nat.zero_lt_succ i') hi
          exact ⟨hp.2.1, hp.2.2.symm⟩
        | succ j' =>
          exact hdisj_r i' j' (by simp only [List.length_cons] at hi; omega)
            (by simp only [List.length_cons] at hj; omega) (by omega)

private theorem regaStep0_group_pre {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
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
  have hge_bs := blocksNodeCount0_ge_len bodies
  have hge_rest := workPreNodeCount0_ge_len restPre
  have hsc_b : nextSc.toNat + bodies.length < 2 ^ 31 + 2 * (restPre.length + 1) := by omega
  have hsc_b32 : nextSc.toNat + bodies.length < 2 ^ 32 := by omega
  have hsc_b1_32 : nextSc.toNat + bodies.length + 1 < 2 ^ 32 := by omega
  have hb32 : bodies.length < 2 ^ 32 := by omega
  have hsc_nb : (nextSc + UInt32.ofNat bodies.length).toNat = nextSc.toNat + bodies.length := by
    rw [UInt32.toNat_add, u32_toNat_ofNat7, Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hsc_b32]
  have hsc_nb1 :
      (nextSc + UInt32.ofNat bodies.length + 1).toNat = nextSc.toNat + bodies.length + 1 := by
    rw [u32_add1_toNat7 (by rw [hsc_nb]; omega), hsc_nb]
  have hnv_bs : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 31 := by
    have hnb := h.pre_inv.nextVid_bound
    have hpl := blocksParamLen0_le_binderCount0 bodies
    rw [List.map_cons, hpn_g] at hnb; dsimp only [workBinderCount0, binderCount0] at hnb; omega
  have hsp := prePushGroup0_spec curPre.venv bodies preSt nextSc [] hfit_bs
    (by omega) hsc_b32 h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz
  dsimp only at hsp
  have hout : out = PreOut0.mk pOut.st (nextSc + UInt32.ofNat bodies.length + 1)
      (pK :: (items ++ restPre)) := by
    dsimp only [out, preStepPush0]; rw [hpn_g, hpreSt1]
    simp only [isTerm0, Bool.false_eq_true, ↓reduceIte]
    dsimp only [preStepGroup0]
    rw [preEnqueueGroup0_eq, show pOut = prePushGroup0 bodies curPre.venv ⟨preSt, nextSc, []⟩
      from rfl, hsp.1]
    rw [List.append_nil, List.reverse_reverse]
    have hns_eq : pOut.nextScope = nextSc + UInt32.ofNat bodies.length :=
      u32_ext7 (by rw [hsp.2.1, hsc_nb])
    rw [hns_eq]
  have hcnt := preBlockItems0_counts curPre.venv preSt.nextVid nextSc bodies
  have hitems_ok := preBlockItems0_ok (ctx := ctx) (vT := mCur.vT)
    (lT' := legalAddSigs0 bodies mCur.lT)
    (venv := curPre.venv) (maxVid := pOut.st.nextVid.toNat) (bodies := bodies)
    (nv := preSt.nextVid) (sc := nextSc) (by rw [hpv, hvlen])
    (fun v hm => by rw [hpv] at hm; exact h.st_nv ▸ hvlt v hm)
    (by rw [hsp.2.2.1]; exact Nat.le_refl _) (UInt32.toNat_lt _) hsc_b32 hblocks
  have hrest_nodup : (restPre.map PreItem0.scope).Nodup := by
    have hnd_sc := h.pre_inv.scopes_nodup
    simp only [List.map_cons, List.nodup_cons] at hnd_sc; exact hnd_sc.2
  have hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat := fun p hp =>
    h.pre_inv.scopes_lt p (List.mem_cons_of_mem _ hp)
  have hnd_items_rest : ((items ++ restPre).map PreItem0.scope).Nodup := by
    rw [List.map_append]
    refine list_nodup_append_of hitems_ok.2.2 hrest_nodup fun s hs1 hs2 => ?_
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hs1
    obtain ⟨p2, hp2, hp2e⟩ := List.mem_map.mp hs2
    have h1 := hitems_ok.2.1 p1 hp1
    have h2 := hrest_lt p2 hp2
    have h3 := congrArg UInt32.toNat hp2e
    omega
  have hnd_all : (pK.scope :: (items ++ restPre).map PreItem0.scope).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd_items_rest⟩
    rw [List.map_append, List.mem_append] at hm
    rcases hm with hm1 | hm2
    · obtain ⟨p1, hp1, hpe⟩ := List.mem_map.mp hm1
      have h1 := (hitems_ok.1 p1 hp1).1
      have hpe' := congrArg UInt32.toNat hpe
      dsimp only [pK] at hpe'; rw [hsc_nb] at hpe'; omega
    · obtain ⟨p2, hp2, hpe⟩ := List.mem_map.mp hm2
      have h2 := hrest_lt p2 hp2
      have hpe' := congrArg UInt32.toNat hpe
      dsimp only [pK] at hpe'; rw [hsc_nb] at hpe'; omega
  have hpre_inv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
      fun v hv => by
        by_cases hv0 : v < preSt.nextVid.toNat
        · rw [hsp.2.2.2.2.2.2.1 v hv0]
          have := h.pre_inv.defScope_lt v hv0; omega
        · dsimp only [pOut] at hv ⊢
          have hbd := (hsp.2.2.2.2.2.2.2.1 v (Nat.le_of_not_lt hv0) hv).2
          rw [hsc_nb1]; omega,
      fun v hv => by
        rw [hsp.2.2.2.2.2.2.2.2.2 v]
        split
        · exact h.pre_inv.escaped_bit v ‹_›
        · exact Or.inl rfl,
      by simpa only [List.map_cons] using hnd_all,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · dsimp only [pK]; rw [hsc_nb1, hsc_nb]; omega
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · have := (hitems_ok.1 p hp2).1; rw [hsc_nb1]; omega
          · have := hrest_lt p hp3; rw [hsc_nb1]; omega,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨mCur.vT, legalAddSigs0 bodies mCur.lT, by rw [hpv, hvlen],
            fun v hm => Nat.lt_of_lt_of_le (h.st_nv ▸ hvlt v (hpv ▸ hm))
              (by rw [hsp.2.2.1]; exact Nat.le_add_right _ _),
            hwfk, hfitk, hnbk⟩
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · exact (hitems_ok.1 p hp2).2
          · obtain ⟨vT2, lT2, hvl2, hvlt2, hwf2, hfit2, hnb2⟩ :=
              h.pre_inv.items_ok p (List.mem_cons_of_mem _ hp3)
            exact ⟨vT2, lT2, hvl2,
              fun v hm => Nat.lt_of_lt_of_le (hvlt2 v hm)
                (by rw [hsp.2.2.1]; exact Nat.le_add_right _ _),
              hwf2, hfit2, hnb2⟩,
      by rw [hsp.2.2.1]; have := h.pre_inv.nextVid_bound
         rw [List.map_cons, hpn_g] at this; simp only [List.map_cons]
         dsimp only [workBinderCount0, binderCount0, pK, items] at this ⊢
         rw [List.map_append, workBinderCount0_append]
         have hc := hcnt.2.2.1; omega,
      ⟨by simp only [List.map_cons, List.length_cons, List.length_append]
          dsimp only [workNodeCount0, pK, items]
          rw [List.map_append, workNodeCount0_append, hcnt.2.1, hcnt.1, hsc_nb1]; omega,
       by simp only [List.map_cons]
          dsimp only [workNodeCount0, pK, items]
          rw [List.map_append, workNodeCount0_append, hcnt.2.1]; omega⟩,
      by have := h.pre_inv.argCount_bound
         rw [List.map_cons, hpn_g] at this; simp only [List.map_cons]
         dsimp only [workArgCount0, argCount0, pK, items] at this ⊢
         rw [List.map_append, workArgCount0_append, hcnt.2.2.2]; omega,
      fun v hv => by
        rw [hsp.2.2.2.2.2.2.2.2.1 v]
        simp only [List.map_cons]
        dsimp only [workArgCount0, pK, items]
        rw [List.map_append, workArgCount0_append, hcnt.2.2.2]
        by_cases hv0 : v < preSt.nextVid.toNat
        · simp only [hv0, ↓reduceIte]
          have hb := h.pre_inv.uses_bound v hv0
          rw [List.map_cons, hpn_g] at hb
          dsimp only [workArgCount0, argCount0] at hb; omega
        · simp only [hv0, ↓reduceIte, Nat.zero_add]
          have hb := h.pre_inv.argCount_bound
          rw [List.map_cons, hpn_g] at hb
          dsimp only [workArgCount0, argCount0] at hb; omega⟩
  exact ⟨hpreSt1, hout, hsp.2.1, hsp.2.2.1, hsc_nb, hsc_nb1,
    hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hpre_inv',
    preRun_step_eq7 (by have := h.pre_inv.nextSc_bound.2; omega) h.pre_run⟩

private theorem list_getElem_idx_eq {α : Type} {xs : List α} {i j : Nat} (h : i = j)
    (h1 : i < xs.length) (h2 : j < xs.length) : xs[i]'h1 = xs[j]'h2 := by subst h; rfl

private theorem list_getElem_eq_of_eq {α : Type} {xs ys : List α} (h : xs = ys) {i : Nat}
    (h1 : i < xs.length) (h2 : i < ys.length) : xs[i]'h1 = ys[i]'h2 := by subst h; rfl

private theorem regaStep0_group_items_ok {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hpn_g : curPre.node = .group bodies k) (hpv : curPre.venv = cur.venv)
    (hvlen : cur.venv.length = mCur.vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hllen : cur.lenv.length = mCur.lT.length) (hgl : mCur.gl.length = cur.lenv.length)
    (hgi : ∀ (j : Nat) (h1 : j < mCur.gl.length) (h2 : j < cur.lenv.length)
      (h3 : j < mCur.lT.length), mCur.gl[j].lbl = cur.lenv[j] ∧ mCur.gl[j].pts = mCur.lT[j])
    (_hpool : SlotPoolInv0 cur.freeSlots cur.nextSlot st.maxSlots
      (preRes.nextVid.toNat + fnMaxJump))
    (_hnxt_nv : cur.nextSlot.toNat ≤ st.nextVid.toNat)
    (hinfo_ok : ∀ info ∈ mCur.gl, LblInfoOk0 preRes.escaped st ctrl info)
    (hwait : ∀ info ∈ mCur.gl, info.waiting = true →
      (∀ s ∈ info.tgts, s.toNat < cur.nextSlot.toNat ∧ s ∉ cur.freeSlots) ∧
      (∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
        arrGetU0 st.vslot (UInt32.ofNat v) ∉ info.tgts))
    (hlive : ∀ v < st.nextVid.toNat, LiveInTask0 preRes.escaped preSt st curPre cur v →
      (arrGetU0 st.vslot (UInt32.ofNat v)).toNat < cur.nextSlot.toNat ∧
      arrGetU0 st.vslot (UInt32.ofNat v) ∉ cur.freeSlots ∧
      ∀ w < st.nextVid.toNat, w ≠ v → LiveInTask0 preRes.escaped preSt st curPre cur w →
        arrGetU0 st.vslot (UInt32.ofNat w) ≠ arrGetU0 st.vslot (UInt32.ofNat v))
    (hwfk : WfNode0 ctx mCur.vT (legalAddSigs0 bodies mCur.lT) k)
    (hfitk : k.sigLensFitU32 = true) (hnbk : k.noNegBool = true)
    (hblocks : ∀ entry ∈ bodies, entry.1.length < 2 ^ 32 ∧
      WfNode0 ctx (pushTys0 entry.1 mCur.vT) (legalAddSigs0 bodies mCur.lT) entry.2 ∧
      entry.2.sigLensFitU32 = true ∧ entry.2.noNegBool = true)
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hlen_gl : glNewFwd.length = bodies.length)
    (hgp_lenv : gp.lenv = glNewFwd.reverse.map LblInfo0.lbl ++ cur.lenv)
    (hgp_nv : gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies)
    (hout_nv : outSt.nextVid.toNat = preSt.nextVid.toNat + blocksParamLen0 bodies)
    (hgp_rem : gp.st.remUses = st.remUses)
    (hgp_nl : gp.ctrl.nextLbl.toNat = ctrl.nextLbl.toNat + bodies.length)
    (hgp_get_old : ∀ l, 1 ≤ l → l < ctrl.nextLbl.toNat →
      gp.ctrl.lblSlots.getD l [] = ctrl.lblSlots.getD l [])
    (hgp_pool : SlotPoolInv0 gp.free gp.nxt gp.st.maxSlots (preRes.nextVid.toNat + fnMaxJump))
    (hgp_nlo : cur.nextSlot.toNat ≤ gp.nxt.toNat) (hgp_nnv : gp.nxt.toNat ≤ gp.st.nextVid.toNat)
    (hgp_ms : st.maxSlots.toNat ≤ gp.st.maxSlots.toNat)
    (hgp_fr : ∀ x, x ∈ gp.free → x ∈ cur.freeSlots)
    (hgp_vsl : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v))
    (hgl_mem : ∀ info ∈ glNewFwd, LblInfoOk0 preRes.escaped gp.st gp.ctrl info ∧
      ctrl.nextLbl.toNat ≤ info.lbl.toNat ∧ info.lbl.toNat < gp.ctrl.nextLbl.toNat ∧
      info.outerVenv = cur.venv ∧ info.outerVT = mCur.vT ∧ info.waiting = true ∧
      info.nxt.toNat ≤ gp.nxt.toNat ∧
      (∀ s ∈ info.tgts, s.toNat < gp.nxt.toNat ∧ s ∉ gp.free ∧
        (s ∈ cur.freeSlots ∨ cur.nextSlot.toNat ≤ s.toNat)))
    (hgl_at : ∀ (i : Nat) (hi1 : i < glNewFwd.length) (hi2 : i < bodies.length),
      (glNewFwd[i]'hi1).pts = (bodies[i]'hi2).1 ∧
      (glNewFwd[i]'hi1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i)
    (hgl_disj : ∀ (i j : Nat) (hi : i < glNewFwd.length) (hj : j < glNewFwd.length),
      i ≠ j → (∀ s ∈ (glNewFwd[i]'hi).tgts, s ∉ (glNewFwd[j]'hj).tgts) ∧
        (glNewFwd[i]'hi).lbl ≠ (glNewFwd[j]'hj).lbl)
    (hout_ds_old : ∀ v < preSt.nextVid.toNat, outSt.defScope.getD v 0 = preSt.defScope.getD v 0)
    (hout_ds_new : ∀ v, preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
      nextSc.toNat ≤ outSt.defScope.getD v 0 ∧
      outSt.defScope.getD v 0 < nextSc.toNat + bodies.length)
    (hout_ds_at : ∀ (i : Nat) (hi : i < bodies.length) (v : Nat),
      preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
      outSt.defScope.getD v 0 = nextSc.toNat + i →
      blockVidOffset0 preSt.nextVid.toNat bodies i ≤ v ∧
        v < blockVidOffset0 preSt.nextVid.toNat bodies i + (bodies[i]'hi).1.length)
    (hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat) :
    let lT' := legalAddSigs0 bodies mCur.lT; let glNewRev := glNewFwd.reverse
    let mK := TaskMeta0.mk mCur.vT lT' (glNewRev ++ mCur.gl) none
    let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
    let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
    let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
    let mBs := groupBlockMetas0 mCur.vT lT' glNewRev mCur.gl glNewFwd
    let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
    (∀ v < gp.st.nextVid.toNat, LiveInTask0 preRes.escaped outSt gp.st pK tK v →
      v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∧
    (∀ (i : Nat) (hi1 : i < items.length) (hi2 : i < tBs.length) (_hi3 : i < bodies.length)
      (hi4 : i < glNewFwd.length) (v : Nat),
      v < gp.st.nextVid.toNat →
      LiveInTask0 preRes.escaped outSt gp.st (items[i]'hi1) (tBs[i]'hi2) v →
      (v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∨
      ((glNewFwd[i]'hi4).outerNextVid.toNat ≤ v ∧
        v < (glNewFwd[i]'hi4).outerNextVid.toNat + (glNewFwd[i]'hi4).pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ (glNewFwd[i]'hi4).tgts)) ∧
    (∀ (i : Nat) (h1 : i < (pK :: (items ++ restPre)).length)
      (h2 : i < (tK :: (tBs ++ rest)).length) (h3 : i < (mK :: (mBs ++ restMeta)).length),
      TaskMetaOk0 ctx (preRes.nextVid.toNat + fnMaxJump) preRes.escaped outSt gp.st gp.ctrl
        ((pK :: (items ++ restPre))[i]'h1) ((tK :: (tBs ++ rest))[i]'h2)
        ((mK :: (mBs ++ restMeta))[i]'h3)) := by
  intro lT' glNewRev mK items tK tBs mBs pK
  have hsc_lt : nextSc.toNat + bodies.length < 2 ^ 32 := by
    have := h.pre_inv.nextSc_bound; rw [List.map_cons, List.length_cons, hpn_g] at this
    dsimp only [workNodeCount0, nodeCount0] at this
    have := blocksNodeCount0_ge_len bodies; have := workPreNodeCount0_ge_len restPre; omega
  have hitems_at := fun (i : Nat) (hi1 : i < items.length) (hi2 : i < bodies.length) =>
    preBlockItems0_at_lt curPre.venv bodies preSt.nextVid nextSc
      (by have hnv := h.pre_inv.nextVid_bound; rw [List.map_cons, hpn_g] at hnv
          have hpl := blocksParamLen0_le_binderCount0 bodies
          dsimp only [workBinderCount0, binderCount0] at hnv; omega)
      hsc_lt i hi1 hi2
  have hlT_eq : lT' = glNewRev.map LblInfo0.pts ++ mCur.lT := by
    dsimp only [lT', glNewRev]
    rw [legalAddSigs0_eq_map_pts_rev]; congr 1
    rw [List.map_reverse, List.reverse_inj]
    apply List.ext_getElem (by rw [List.length_map, List.length_map, hlen_gl])
    intro i h1 h2; simp only [List.getElem_map] at h1 h2 ⊢
    exact (hgl_at i (by simp only [List.length_map] at h2; omega)
      (by simp only [List.length_map] at h1; omega)).1.symm
  have hlive_k : ∀ v < gp.st.nextVid.toNat, LiveInTask0 preRes.escaped outSt gp.st pK tK v →
      v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv := by
    intro v hv hlv
    rcases hlv with ⟨hes, hvmem⟩ | ⟨_, hsc_v, _⟩
    · have hv' : v < st.nextVid.toNat := by
        have := hvlt (UInt32.ofNat v) hvmem
        rwa [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))] at this
      exact ⟨hv', hes, hvmem⟩
    · dsimp only [pK] at hsc_v
      have hb32 : bodies.length < 2 ^ 32 := by omega
      have hsc_k : (nextSc + UInt32.ofNat bodies.length).toNat = nextSc.toNat + bodies.length := by
        rw [UInt32.toNat_add, u32_toNat_ofNat7, Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hsc_lt]
      rw [hsc_k] at hsc_v
      by_cases hvo : v < preSt.nextVid.toNat
      · rw [hout_ds_old v hvo] at hsc_v; have := h.pre_inv.defScope_lt v hvo; omega
      · have hv_out : v < outSt.nextVid.toNat := by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hv
        have hbd := (hout_ds_new v (Nat.le_of_not_lt hvo) hv_out).2; omega
  have hlive_b : ∀ (i : Nat) (hi1 : i < items.length) (hi2 : i < tBs.length)
      (hi3 : i < bodies.length) (hi4 : i < glNewFwd.length) (v : Nat),
      v < gp.st.nextVid.toNat →
      LiveInTask0 preRes.escaped outSt gp.st (items[i]'hi1) (tBs[i]'hi2) v →
      (v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∨
      ((glNewFwd[i]'hi4).outerNextVid.toNat ≤ v ∧
        v < (glNewFwd[i]'hi4).outerNextVid.toNat + (glNewFwd[i]'hi4).pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ (glNewFwd[i]'hi4).tgts) := by
    intro i hi1 hi2 hi3 hi4 v hv hlv
    have hi_at := hitems_at i hi1 hi3; have hgi_at := hgl_at i hi4 hi3
    have htb_at := blockTasksFwd0_getElem cur.venv gp.lenv gp.free gp.nxt hlen_gl hi2 hi4 hi3
    let info := glNewFwd[i]'hi4
    have hinfo_mem := hgl_mem info (List.getElem_mem hi4)
    obtain ⟨_, _, _, hinfo_len, _, hinfo_ov, hinfo_vsl, _, _, _, _, _⟩ := hinfo_mem.1
    have hinfo_ub : info.outerNextVid.toNat + info.pts.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hinfo_ov (UInt32.toNat_lt gp.st.nextVid)
    have hrng_tgt : info.outerNextVid.toNat ≤ v →
        v < info.outerNextVid.toNat + info.pts.length →
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ info.tgts := by
      intro hlo hhi
      let q := v - info.outerNextVid.toNat
      have hq : q < info.pts.length := by omega
      have hv32 : v < 2 ^ 32 := Nat.lt_trans hv (UInt32.toNat_lt _)
      have hq_eq : UInt32.ofNat v = info.outerNextVid + UInt32.ofNat q := by
        apply u32_ext7
        rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hv32, u32_add_ofNat_lt7 (by omega)]; omega
      rw [hq_eq, hinfo_vsl q hq,
        listGetD_eq_getElem7 info.tgts 0 q (by rw [hinfo_len]; exact hq)]
      exact List.getElem_mem _
    by_cases hvo : v < st.nextVid.toNat
    · have hvo_nv : v < info.outerNextVid.toNat := by
        have hbv := hi_at.2.2.1; dsimp only [info]; rw [hgi_at.2, h.st_nv]
        rw [h.st_nv] at hvo; omega
      rcases hlv with ⟨hes, hvmem⟩ | ⟨_, hsc_v, _⟩
      · rw [htb_at] at hvmem; dsimp only at hvmem
        rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv _).mp hvmem
          with hm0 | ⟨q, hq, hqe⟩
        · exact Or.inl ⟨hvo, hes, hm0⟩
        · exfalso; have hn := congrArg UInt32.toNat hqe
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _)),
            u32_add_ofNat_lt7 (by omega)] at hn
          omega
      · exfalso; rw [hout_ds_old v (h.st_nv ▸ hvo), hi_at.1] at hsc_v
        dsimp only at hsc_v; rw [hi_at.2.1] at hsc_v
        have := h.pre_inv.defScope_lt v (h.st_nv ▸ hvo); omega
    · right
      change info.outerNextVid.toNat ≤ v ∧ v < info.outerNextVid.toNat + info.pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ info.tgts
      rcases hlv with ⟨_, hvmem⟩ | ⟨_, hsc_v, _⟩
      · rw [htb_at] at hvmem; dsimp only at hvmem
        rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv _).mp hvmem
          with hm0 | ⟨q, hq, hqe⟩
        · exfalso; have := hvlt (UInt32.ofNat v) hm0
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))] at this
          omega
        · have hn := congrArg UInt32.toNat hqe
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _)),
            u32_add_ofNat_lt7 (by omega)] at hn
          exact ⟨by omega, by omega, hrng_tgt (by omega) (by omega)⟩
      · rw [hi_at.1] at hsc_v; dsimp only at hsc_v; rw [hi_at.2.1] at hsc_v
        have hbd := hout_ds_at i hi3 v (by rw [← h.st_nv]; omega)
          (by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hv) hsc_v.symm
        have hov_eq : info.outerNextVid.toNat = blockVidOffset0 preSt.nextVid.toNat bodies i := by
          dsimp only [info]; rw [hgi_at.2, h.st_nv]
        have hpts_eq : info.pts.length = (bodies[i]'hi3).1.length := by
          dsimp only [info]; exact congrArg List.length hgi_at.1
        exact ⟨by omega, by omega, hrng_tgt (by omega) (by omega)⟩
  refine ⟨hlive_k, hlive_b, fun i h1 h2 h3 => ?_⟩
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero, pK, tK, mK]
    refine ⟨rfl, hpv, hvlen, fun v hm => Nat.lt_of_lt_of_le (hvlt v hm) (by omega),
      by rw [hgp_lenv, hlT_eq, List.length_append, List.length_append, List.length_map,
           List.length_map, hllen],
      by dsimp only [glNewRev]; rw [hgp_lenv, List.length_append, List.length_append,
           List.length_map, List.length_reverse, hgl],
      fun j hj1 hj2 hj3 => by
        dsimp only at hj1 hj2 hj3 ⊢
        have hj2' : j < (glNewRev.map LblInfo0.lbl ++ cur.lenv).length := by
          rw [← hgp_lenv]; exact hj2
        have hj3' : j < (glNewRev.map LblInfo0.pts ++ mCur.lT).length := by
          rw [← hlT_eq]; exact hj3
        rw [list_getElem_eq_of_eq hgp_lenv hj2 hj2', list_getElem_eq_of_eq hlT_eq hj3 hj3']
        by_cases hj : j < glNewRev.length
        · rw [List.getElem_append_left hj,
            List.getElem_append_left (by rw [List.length_map]; exact hj),
            List.getElem_append_left (by rw [List.length_map]; exact hj),
            List.getElem_map, List.getElem_map]
          exact ⟨rfl, rfl⟩
        · have hge : glNewRev.length ≤ j := Nat.le_of_not_lt hj
          have hj_gl : j - glNewRev.length < mCur.gl.length := by
            rw [List.length_append] at hj1; omega
          have hj_lb : j - glNewRev.length < cur.lenv.length := by
            rw [hgp_lenv, List.length_append, List.length_map] at hj2; omega
          have hj_pt : j - glNewRev.length < mCur.lT.length := by
            rw [hlT_eq, List.length_append, List.length_map] at hj3; omega
          have he_lb := (List.getElem_append_right (by rw [List.length_map]; exact hge)
            (bs := cur.lenv) (h₂ := hj2')).trans
            (list_getElem_idx_eq (by rw [List.length_map]) _ hj_lb)
          have he_pt := (List.getElem_append_right (by rw [List.length_map]; exact hge)
            (bs := mCur.lT) (h₂ := hj3')).trans
            (list_getElem_idx_eq (by rw [List.length_map]) _ hj_pt)
          rw [List.getElem_append_right hge, he_lb, he_pt]
          exact hgi (j - glNewRev.length) hj_gl hj_lb hj_pt,
      hwfk, hfitk, hnbk, hgp_pool, hgp_nnv,
      fun info hi => by
        rcases List.mem_append.mp hi with hi1 | hi2
        · exact (hgl_mem info (List.mem_reverse.mp hi1)).1
        · exact lblInfoOk0_mono (hinfo_ok info hi2) (by omega) hgp_get_old
            (by omega) hgp_ms hgp_vsl,
      fun info hi hw => by
        rcases List.mem_append.mp hi with hi1 | hi2
        · have hmi := hgl_mem info (List.mem_reverse.mp hi1)
          refine ⟨fun s hs => ⟨(hmi.2.2.2.2.2.2.2 s hs).1, (hmi.2.2.2.2.2.2.2 s hs).2.1⟩,
            fun v hv hlv => ?_⟩
          obtain ⟨hvo, hes, hvmem⟩ := hlive_k v hv hlv; rw [hgp_vsl v hvo]
          have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩); intro hm
          rcases (hmi.2.2.2.2.2.2.2 _ hm).2.2 with hfr | hge
          · exact hlc.2.1 hfr
          · have := hlc.1; omega
        · refine ⟨fun s hs => ⟨Nat.lt_of_lt_of_le ((hwait info hi2 hw).1 s hs).1 hgp_nlo,
              fun hf => ((hwait info hi2 hw).1 s hs).2 (hgp_fr s hf)⟩,
            fun v hv hlv => ?_⟩
          obtain ⟨hvo, hes, hvmem⟩ := hlive_k v hv hlv; rw [hgp_vsl v hvo]
          exact (hwait info hi2 hw).2 v hvo (Or.inl ⟨hes, hvmem⟩),
      trivial, fun v hv hlv => by
        obtain ⟨hvo, hes, hvmem⟩ := hlive_k v hv hlv; rw [hgp_vsl v hvo]
        have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩)
        refine ⟨Nat.lt_of_lt_of_le hlc.1 hgp_nlo, fun hf => hlc.2.1 (hgp_fr _ hf),
          fun w hw hne hlw => ?_⟩
        obtain ⟨hwo, hesw, hwmem⟩ := hlive_k w hw hlw; rw [hgp_vsl w hwo]
        exact hlc.2.2 w hwo hne (Or.inl ⟨hesw, hwmem⟩)⟩
  | succ j =>
    have hlen_tBs : tBs.length = bodies.length :=
      blockTasksFwd0_len cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies hlen_gl
    have hlen_items : items.length = bodies.length :=
      (preBlockItems0_counts curPre.venv preSt.nextVid nextSc bodies).1
    have hlen_mBs : mBs.length = glNewFwd.length :=
      groupBlockMetas0_length mCur.vT lT' glNewRev mCur.gl glNewFwd
    by_cases hj_b : j < bodies.length
    · have hj1 : j < items.length := (by omega); have hj2 : j < tBs.length := (by omega)
      have hj3 : j < glNewFwd.length := (by omega); have hj4 : j < mBs.length := (by omega)
      dsimp only [List.getElem_cons_succ]
      rw [List.getElem_append_left hj1, List.getElem_append_left hj2, List.getElem_append_left hj4]
      have hi_at := hitems_at j hj1 hj_b; have hgi_at := hgl_at j hj3 hj_b
      have htb_at := blockTasksFwd0_getElem cur.venv gp.lenv gp.free gp.nxt hlen_gl hj2 hj3 hj_b
      have hmb_at := groupBlockMetas0_getElem mCur.vT lT' glNewRev mCur.gl hj4 hj3
      let info := glNewFwd[j]'hj3
      have hinfo_mem := hgl_mem info (List.getElem_mem hj3)
      obtain ⟨_, _, _, hinfo_len, hinfo_nd, hinfo_ov, hinfo_vsl, _, _, _, _, _⟩ := hinfo_mem.1
      have hinfo_ub : info.outerNextVid.toNat + info.pts.length < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hinfo_ov (UInt32.toNat_lt gp.st.nextVid)
      have hblock_wf := hblocks (bodies[j]'hj_b) (List.getElem_mem hj_b)
      have hinfo_rev : info ∈ glNewRev := List.mem_reverse.mpr (List.getElem_mem hj3)
      rw [hi_at.1, htb_at, hmb_at]
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hblock_wf.2.2.1, hblock_wf.2.2.2,
        hgp_pool, hgp_nnv, ?_, ?_, ?_, ?_⟩
      · dsimp only
        have hov_b : UInt32.ofNat (blockVidOffset0 preSt.nextVid.toNat bodies j) =
            (glNewFwd[j]'hj3).outerNextVid := u32_ext7 (by
          have := hinfo_ub; dsimp only [info] at this; rw [hgi_at.2, h.st_nv] at this
          rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (by omega), hgi_at.2, h.st_nv])
        rw [hpv, ← hgi_at.1, hov_b]
      · dsimp only; rw [pushFreshVids0_length, hvlen, pushTys0_eq_pushTypes, pushTypes_length]
      · dsimp only; intro v hm
        rcases (mem_pushFreshVids0 info.pts.length info.outerNextVid cur.venv v).mp hm
          with h0 | ⟨q, hq, rfl⟩
        · exact Nat.lt_of_lt_of_le (hvlt v h0) (by omega)
        · rw [u32_add_ofNat_lt7 (by omega)]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) hinfo_ov
      · dsimp only; rw [hgp_lenv, hlT_eq, List.length_append, List.length_append, List.length_map,
          List.length_map, hllen]
      · dsimp only; rw [hgp_lenv, List.length_append, List.length_append, clearWait_length,
          List.length_map]; dsimp only [glNewRev]; rw [hgl]
      · intro r hr1 hr2 hr3
        dsimp only at hr1 hr2 hr3 ⊢
        have hr2' : r < (glNewRev.map LblInfo0.lbl ++ cur.lenv).length := hgp_lenv ▸ hr2
        have hr3' : r < (glNewRev.map LblInfo0.pts ++ mCur.lT).length := hlT_eq ▸ hr3
        rw [list_getElem_eq_of_eq hgp_lenv hr2 hr2', list_getElem_eq_of_eq hlT_eq hr3 hr3']
        by_cases hrg : r < glNewRev.length
        · have hrg_c : r < (clearWait (glNewFwd[j]'hj3).lbl glNewRev).length := by
            rw [clearWait_length]; exact hrg
          rw [List.getElem_append_left hrg_c,
            List.getElem_append_left (by rw [List.length_map]; exact hrg),
            List.getElem_append_left (by rw [List.length_map]; exact hrg),
            List.getElem_map, List.getElem_map]; exact clearWait_getElem hrg_c hrg
        · have hge : glNewRev.length ≤ r := Nat.le_of_not_lt hrg
          have hr_gl : r - glNewRev.length < mCur.gl.length := by
            rw [List.length_append, clearWait_length] at hr1; omega
          have hr_lb : r - glNewRev.length < cur.lenv.length := by
            rw [hgp_lenv, List.length_append, List.length_map] at hr2; omega
          have hr_pt : r - glNewRev.length < mCur.lT.length := by
            rw [hlT_eq, List.length_append, List.length_map] at hr3; omega
          dsimp only [glNewRev] at hge hr_gl hr_lb hr_pt
          have hcw : (clearWait (glNewFwd[j]'hj3).lbl glNewRev).length =
              glNewFwd.reverse.length := clearWait_length ..
          rw [List.getElem_append_right (by rw [hcw]; exact hge),
            List.getElem_append_right (by rw [List.length_map]; exact hge),
            List.getElem_append_right (by rw [List.length_map]; exact hge),
            list_getElem_idx_eq (by rw [hcw]) (by rw [hcw]; exact hr_gl) hr_gl,
            list_getElem_idx_eq (by rw [List.length_map])
              (by rw [List.length_map]; exact hr_lb) hr_lb,
            list_getElem_idx_eq (by rw [List.length_map])
              (by rw [List.length_map]; exact hr_pt) hr_pt]
          exact hgi (r - glNewRev.length) hr_gl hr_lb hr_pt
      · have := hgi_at.1; dsimp only [info]; rw [this]; exact hblock_wf.2.1
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact clearWait_lblInfoOk (fun inf hm => (hgl_mem inf (List.mem_reverse.mp hm)).1) hx1
        · exact lblInfoOk0_mono (hinfo_ok x hx2) (by omega) hgp_get_old (by omega) hgp_ms hgp_vsl
      · intro x hx hw
        rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨hxm, hxlbl⟩ := clearWait_mem_waiting hx1 hw
          have hx_fwd : x ∈ glNewFwd := List.mem_reverse.mp hxm
          obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hx_fwd
          have hxm_j := hgl_mem (glNewFwd[j']'hj') (List.getElem_mem hj')
          refine ⟨fun s hs => ⟨(hxm_j.2.2.2.2.2.2.2 s hs).1, (hxm_j.2.2.2.2.2.2.2 s hs).2.1⟩,
            fun v hv hlv => ?_⟩
          have hne_jj' : j ≠ j' := fun he => hxlbl (by subst he; rfl)
          rcases hlive_b j hj1 hj2 hj_b hj3 v hv (by rw [hi_at.1, htb_at]; exact hlv)
            with ⟨hvo, hes, hvmem⟩ | hloc
          · rw [hgp_vsl v hvo]
            have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩); intro hm
            rcases (hxm_j.2.2.2.2.2.2.2 _ hm).2.2 with hfr | hge
            · exact hlc.2.1 hfr
            · have := hlc.1; omega
          · exact fun hm => (hgl_disj j j' hj3 hj' hne_jj').1 _ hloc.2.2 hm
        · refine ⟨fun s hs => ⟨Nat.lt_of_lt_of_le ((hwait x hx2 hw).1 s hs).1 hgp_nlo,
              fun hf => ((hwait x hx2 hw).1 s hs).2 (hgp_fr s hf)⟩,
            fun v hv hlv => ?_⟩
          rcases hlive_b j hj1 hj2 hj_b hj3 v hv (by rw [hi_at.1, htb_at]; exact hlv)
            with ⟨hvo, hes, hvmem⟩ | hloc
          · rw [hgp_vsl v hvo]; exact (hwait x hx2 hw).2 v hvo (Or.inl ⟨hes, hvmem⟩)
          · have hs_new := hinfo_mem.2.2.2.2.2.2.2 _ hloc.2.2; intro hm
            rcases hs_new.2.2 with hfr | hge
            · exact ((hwait x hx2 hw).1 _ hm).2 hfr
            · have := ((hwait x hx2 hw).1 _ hm).1; omega
      · dsimp only
        exact ⟨rfl, List.mem_append_left mCur.gl (mem_clearWait_info hinfo_rev), rfl,
          by rw [hinfo_mem.2.2.2.1], by rw [hinfo_mem.2.2.2.2.1], hinfo_mem.2.2.2.2.2.2.1⟩
      · intro v hv hlv
        have hloc_v := hlive_b j hj1 hj2 hj_b hj3 v hv (by rw [hi_at.1, htb_at]; exact hlv)
        have hslot_v : (arrGetU0 gp.st.vslot (UInt32.ofNat v)).toNat < gp.nxt.toNat ∧
            arrGetU0 gp.st.vslot (UInt32.ofNat v) ∉ gp.free := by
          rcases hloc_v with ⟨hvo, hes, hvmem⟩ | hloc
          · rw [hgp_vsl v hvo]; have hlc := hlive v hvo (Or.inl ⟨hes, hvmem⟩)
            exact ⟨Nat.lt_of_lt_of_le hlc.1 hgp_nlo, fun hf => hlc.2.1 (hgp_fr _ hf)⟩
          · have hs := hinfo_mem.2.2.2.2.2.2.2 _ hloc.2.2; exact ⟨hs.1, hs.2.1⟩
        refine ⟨hslot_v.1, hslot_v.2, fun w hw hne hlw => ?_⟩
        have hloc_w := hlive_b j hj1 hj2 hj_b hj3 w hw (by rw [hi_at.1, htb_at]; exact hlw)
        rcases hloc_v with ⟨hvo, hesv, hvmem⟩ | hlocv <;>
          rcases hloc_w with ⟨hwo, hesw, hwmem⟩ | hlocw
        · rw [hgp_vsl v hvo, hgp_vsl w hwo]
          exact (hlive v hvo (Or.inl ⟨hesv, hvmem⟩)).2.2 w hwo hne (Or.inl ⟨hesw, hwmem⟩)
        · rw [hgp_vsl v hvo]; have hlc := hlive v hvo (Or.inl ⟨hesv, hvmem⟩)
          have hsw := hinfo_mem.2.2.2.2.2.2.2 _ hlocw.2.2; intro hcol
          rcases hsw.2.2 with hfr | hge
          · exact hlc.2.1 (hcol.symm ▸ hfr)
          · have := hlc.1; rw [← hcol] at this; omega
        · rw [hgp_vsl w hwo]; have hlc := hlive w hwo (Or.inl ⟨hesw, hwmem⟩)
          have hsv := hinfo_mem.2.2.2.2.2.2.2 _ hlocv.2.2; intro hcol
          rcases hsv.2.2 with hfr | hge
          · exact hlc.2.1 (hcol ▸ hfr)
          · have := hlc.1; rw [hcol] at this; omega
        · let qv := v - info.outerNextVid.toNat; let qw := w - info.outerNextVid.toNat
          have hqv : qv < info.pts.length := (by dsimp only [qv, info]; omega)
          have hqw : qw < info.pts.length := (by dsimp only [qw, info]; omega)
          have hv32 := Nat.lt_trans hv (UInt32.toNat_lt _)
          have hw32 := Nat.lt_trans hw (UInt32.toNat_lt _)
          have hqv_eq : UInt32.ofNat v = info.outerNextVid + UInt32.ofNat qv := u32_ext7 (by
            rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hv32,
              u32_add_ofNat_lt7 (by dsimp only [info, qv]; omega)]; dsimp only [info, qv]; omega)
          have hqw_eq : UInt32.ofNat w = info.outerNextVid + UInt32.ofNat qw := u32_ext7 (by
            rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt hw32,
              u32_add_ofNat_lt7 (by dsimp only [info, qw]; omega)]; dsimp only [info, qw]; omega)
          rw [hqv_eq, hqw_eq, hinfo_vsl qv hqv, hinfo_vsl qw hqw]
          exact list_nodup_getD_ne hinfo_nd (by rw [hinfo_len]; exact hqw)
            (by rw [hinfo_len]; exact hqv)
            (fun he => hne (by dsimp only [info, qv, qw] at he ⊢; omega))
    · have hmb_eq : mBs.length = bodies.length := hlen_mBs.trans hlen_gl
      have hj'_lt : j - bodies.length < restPre.length := (by
        simp only [List.length_cons, List.length_append] at h1; omega)
      have hj'_r : j - bodies.length < rest.length := (by
        simp only [List.length_cons, List.length_append] at h2; omega)
      have hj'_m : j - bodies.length < restMeta.length := (by
        simp only [List.length_cons, List.length_append] at h3; omega)
      dsimp only [List.getElem_cons_succ]
      rw [(List.getElem_append_right (show items.length ≤ j by omega)).trans
          (list_getElem_idx_eq (by rw [hlen_items]) _ hj'_lt),
        (List.getElem_append_right (show tBs.length ≤ j by omega)).trans
          (list_getElem_idx_eq (by rw [hlen_tBs]) _ hj'_r),
        (List.getElem_append_right (show mBs.length ≤ j by omega)).trans
          (list_getElem_idx_eq (by rw [hmb_eq]) _ hj'_m)]
      have htm := h.items_ok ((j - bodies.length) + 1) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      dsimp only [List.getElem_cons_succ] at htm
      refine taskMetaOk0_mono_rest htm (fun w hw1 hw2 => by
        have hds := hout_ds_new w (by rw [← h.st_nv]; exact hw1) hw2
        have hrl := hrest_lt (restPre[j - bodies.length]'hj'_lt) (List.getElem_mem hj'_lt)
        omega)
        hout_ds_old (by rw [hout_nv]; exact Nat.le_add_right _ _)
        h.st_nv (u32_ext7 (by rw [hgp_nv, hout_nv, h.st_nv])) hgp_ms hgp_pool.2.2.2.1 hgp_vsl
        (by rw [hgp_nl]; omega) hgp_get_old (fun _ _ _ _ => by rw [hgp_rem])

private theorem regaStep0_group_later_live {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    {outSt : PreSt0} {gp : GroupPrepOut0} {glNewFwd : List LblInfo0}
    (hlen_gl : glNewFwd.length = bodies.length)
    (hgp_nv : gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies)
    (hout_nv : outSt.nextVid.toNat = preSt.nextVid.toNat + blocksParamLen0 bodies)
    (hgp_rem : gp.st.remUses = st.remUses)
    (hgp_vsl : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v))
    (hgl_disj : ∀ (i j : Nat) (hi : i < glNewFwd.length) (hj : j < glNewFwd.length),
      i ≠ j → (∀ s ∈ (glNewFwd[i]'hi).tgts, s ∉ (glNewFwd[j]'hj).tgts) ∧
        (glNewFwd[i]'hi).lbl ≠ (glNewFwd[j]'hj).lbl)
    (hout_ds_old : ∀ v < preSt.nextVid.toNat, outSt.defScope.getD v 0 = preSt.defScope.getD v 0)
    (hout_ds_new : ∀ v, preSt.nextVid.toNat ≤ v → v < outSt.nextVid.toNat →
      nextSc.toNat ≤ outSt.defScope.getD v 0 ∧
      outSt.defScope.getD v 0 < nextSc.toNat + bodies.length)
    (hrest_scopes : ∀ p ∈ restPre, p.scope ≠ curPre.scope)
    (hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat)
    (hlive_b : ∀ (i : Nat)
      (hi1 : i < (preBlockItems0 curPre.venv preSt.nextVid nextSc bodies).length)
      (hi2 : i < (blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies).length),
      i < bodies.length → ∀ (hi4 : i < glNewFwd.length) (v : Nat),
      v < gp.st.nextVid.toNat →
      LiveInTask0 preRes.escaped outSt gp.st
        ((preBlockItems0 curPre.venv preSt.nextVid nextSc bodies)[i]'hi1)
        ((blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies)[i]'hi2) v →
      (v < st.nextVid.toNat ∧ preRes.escaped.getD v 0 = 1 ∧ UInt32.ofNat v ∈ cur.venv) ∨
      ((glNewFwd[i]'hi4).outerNextVid.toNat ≤ v ∧
        v < (glNewFwd[i]'hi4).outerNextVid.toNat + (glNewFwd[i]'hi4).pts.length ∧
        arrGetU0 gp.st.vslot (UInt32.ofNat v) ∈ (glNewFwd[i]'hi4).tgts))
    (hgl_mem : ∀ info ∈ glNewFwd, LblInfoOk0 preRes.escaped gp.st gp.ctrl info ∧
      ctrl.nextLbl.toNat ≤ info.lbl.toNat ∧ info.lbl.toNat < gp.ctrl.nextLbl.toNat ∧
      info.outerVenv = cur.venv ∧ info.outerVT = mCur.vT ∧ info.waiting = true ∧
      info.nxt.toNat ≤ gp.nxt.toNat ∧
      (∀ s ∈ info.tgts, s.toNat < gp.nxt.toNat ∧ s ∉ gp.free ∧
        (s ∈ cur.freeSlots ∨ cur.nextSlot.toNat ≤ s.toNat))) :
    let lT' := legalAddSigs0 bodies mCur.lT; let glNewRev := glNewFwd.reverse
    let mK := TaskMeta0.mk mCur.vT lT' (glNewRev ++ mCur.gl) none
    let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
    let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
    let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
    let mBs := groupBlockMetas0 mCur.vT lT' glNewRev mCur.gl glNewFwd
    let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
    ∀ (i j : Nat) (hi1 : i < (pK :: (items ++ restPre)).length)
      (hi2 : i < (tK :: (tBs ++ rest)).length) (hi3 : i < (mK :: (mBs ++ restMeta)).length)
      (hj1 : j < (pK :: (items ++ restPre)).length)
      (hj2 : j < (tK :: (tBs ++ rest)).length),
      i < j → ∀ w < gp.st.nextVid.toNat,
      LiveInTask0 preRes.escaped outSt gp.st
        ((pK :: (items ++ restPre))[j]'hj1) ((tK :: (tBs ++ rest))[j]'hj2) w →
      LiveInTask0 preRes.escaped outSt gp.st
        ((pK :: (items ++ restPre))[i]'hi1) ((tK :: (tBs ++ rest))[i]'hi2) w ∨
      ∃ info ∈ ((mK :: (mBs ++ restMeta))[i]'hi3).gl,
        info.waiting = true ∧ arrGetU0 gp.st.vslot (UInt32.ofNat w) ∈ info.tgts := by
  intro lT' glNewRev mK items tK tBs mBs pK i j hi1 hi2 hi3 hj1 hj2 hij w hw hlive_j
  have hlen_tBs : tBs.length = bodies.length :=
    blockTasksFwd0_len cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies hlen_gl
  have hlen_items : items.length = bodies.length :=
    (preBlockItems0_counts curPre.venv preSt.nextVid nextSc bodies).1
  have hlen_mBs : mBs.length = glNewFwd.length :=
    groupBlockMetas0_length mCur.vT lT' glNewRev mCur.gl glNewFwd
  have hmb_eq : mBs.length = bodies.length := hlen_mBs.trans hlen_gl
  have hlen_mrest : restMeta.length = rest.length := by simpa using h.len_mw
  have hlen_rest : restPre.length = rest.length := by simpa using h.len_pw
  have hrest_live : ∀ (r : Nat) (hr1 : r < restPre.length) (hr2 : r < rest.length),
      LiveInTask0 preRes.escaped outSt gp.st (restPre[r]'hr1) (rest[r]'hr2) w →
      w < st.nextVid.toNat ∧
      LiveInTask0 preRes.escaped preSt st (restPre[r]'hr1) (rest[r]'hr2) w := by
    intro r hr1 hr2 hlv
    rcases hlv with ⟨hes, hvmem⟩ | ⟨hes, hsc_v, hpos⟩
    · have htm := h.items_ok (r + 1) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
      dsimp only [List.getElem_cons_succ] at htm
      have hw_lt : w < st.nextVid.toNat := by
        have := htm.2.2.2.1 (UInt32.ofNat w) hvmem
        rwa [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hw (UInt32.toNat_lt _))] at this
      exact ⟨hw_lt, Or.inl ⟨hes, hvmem⟩⟩
    · have hw_lt : w < st.nextVid.toNat := Nat.lt_of_not_le fun hge => False.elim <| by
        have hbd := hout_ds_new w (by rw [← h.st_nv]; exact hge)
          (by rw [hout_nv, ← h.st_nv, ← hgp_nv]; exact hw)
        have hrl := hrest_lt (restPre[r]'hr1) (List.getElem_mem hr1)
        omega
      rw [hout_ds_old w (h.st_nv ▸ hw_lt)] at hsc_v; rw [hgp_rem] at hpos
      exact ⟨hw_lt, Or.inr ⟨hes, hsc_v, hpos⟩⟩
  have hcur_cov : ∀ (r : Nat) (hr1 : r < restPre.length) (hr2 : r < rest.length),
      LiveInTask0 preRes.escaped outSt gp.st (restPre[r]'hr1) (rest[r]'hr2) w →
      (w < st.nextVid.toNat ∧ preRes.escaped.getD w 0 = 1 ∧ UInt32.ofNat w ∈ cur.venv) ∨
      ∃ info ∈ mCur.gl, info.waiting = true ∧
        arrGetU0 st.vslot (UInt32.ofNat w) ∈ info.tgts := by
    intro r hr1 hr2 hlv
    obtain ⟨hw_lt, hj_old⟩ := hrest_live r hr1 hr2 hlv
    have hcov := h.later_live 0 (r + 1) (by simp) (by simp) (by simp)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      (Nat.zero_lt_succ r) w hw_lt hj_old
    rcases hcov with hl0 | hwait_m
    · rcases hl0 with ⟨hes, hvmem⟩ | ⟨hes, hsc, _⟩
      · exact Or.inl ⟨hw_lt, hes, hvmem⟩
      · exfalso
        dsimp only [List.getElem_cons_zero] at hsc
        rcases hj_old with ⟨hes1, _⟩ | ⟨_, hsc_j, _⟩
        · rw [hes] at hes1; cases hes1
        · exact hrest_scopes (restPre[r]'hr1) (List.getElem_mem hr1)
            (u32_ext7 (hsc_j.trans hsc.symm))
    · exact Or.inr hwait_m
  have hvenv_sub : ∀ (idx : Nat) (hi1' : idx < items.length) (hi2' : idx < tBs.length)
      (hi3' : idx < bodies.length) (hi4' : idx < glNewFwd.length),
      w < st.nextVid.toNat → preRes.escaped.getD w 0 = 1 → UInt32.ofNat w ∈ cur.venv →
      LiveInTask0 preRes.escaped outSt gp.st (items[idx]'hi1') (tBs[idx]'hi2') w := by
    intro idx hi1' hi2' hi3' hi4' hw_lt hes hvmem
    have htb_at := blockTasksFwd0_getElem cur.venv gp.lenv gp.free gp.nxt hlen_gl hi2' hi4' hi3'
    rw [htb_at]
    exact Or.inl ⟨hes, (mem_pushFreshVids0 _ _ _ _).mpr (Or.inl hvmem)⟩
  cases j with
  | zero => omega
  | succ j0 =>
    dsimp only [List.getElem_cons_succ] at hlive_j
    by_cases hj_b : j0 < bodies.length
    · have hj1' : j0 < items.length := by omega
      have hj2' : j0 < tBs.length := by omega
      have hj3' : j0 < glNewFwd.length := by omega
      rw [List.getElem_append_left hj1', List.getElem_append_left hj2'] at hlive_j
      have hlj := hlive_b j0 hj1' hj2' hj_b hj3' w hw hlive_j
      cases i with
      | zero =>
        dsimp only [List.getElem_cons_zero, pK, tK, mK]
        rcases hlj with ⟨_, hes, hvmem⟩ | hloc
        · exact Or.inl (Or.inl ⟨hes, hvmem⟩)
        · exact Or.inr ⟨glNewFwd[j0]'hj3',
            List.mem_append_left _ (List.mem_reverse.mpr (List.getElem_mem hj3')),
            (hgl_mem _ (List.getElem_mem hj3')).2.2.2.2.2.1, hloc.2.2⟩
      | succ i0 =>
        have hi_b : i0 < bodies.length := by omega
        have hi1' : i0 < items.length := by omega
        have hi2' : i0 < tBs.length := by omega
        have hi3' : i0 < glNewFwd.length := by omega
        have hi4' : i0 < mBs.length := by omega
        dsimp only [List.getElem_cons_succ]
        rw [List.getElem_append_left hi1', List.getElem_append_left hi2',
          List.getElem_append_left hi4']
        have hmb_at := groupBlockMetas0_getElem mCur.vT lT' glNewRev mCur.gl hi4' hi3'
        rw [hmb_at]; dsimp only
        rcases hlj with ⟨hw_lt, hes, hvmem⟩ | hloc
        · exact Or.inl (hvenv_sub i0 hi1' hi2' hi_b hi3' hw_lt hes hvmem)
        · have hne_ij : i0 ≠ j0 := by omega
          have hne_lbl : (glNewFwd[j0]'hj3').lbl ≠ (glNewFwd[i0]'hi3').lbl :=
            fun he => (hgl_disj i0 j0 hi3' hj3' hne_ij).2 he.symm
          have hcw_mem : (glNewFwd[j0]'hj3') ∈
              clearWait (glNewFwd[i0]'hi3').lbl glNewRev := by
            dsimp only [clearWait]
            refine List.mem_map.mpr ⟨glNewFwd[j0]'hj3',
              List.mem_reverse.mpr (List.getElem_mem hj3'), by simp [hne_lbl]⟩
          exact Or.inr ⟨glNewFwd[j0]'hj3', List.mem_append_left _ hcw_mem,
            (hgl_mem _ (List.getElem_mem hj3')).2.2.2.2.2.1, hloc.2.2⟩
    · have hj_r1 : j0 - bodies.length < restPre.length := by
        simp only [List.length_cons, List.length_append] at hj1; omega
      have hj_r2 : j0 - bodies.length < rest.length := by
        simp only [List.length_cons, List.length_append] at hj2; omega
      rw [(List.getElem_append_right (show items.length ≤ j0 by omega)).trans
          (list_getElem_idx_eq (by rw [hlen_items]) _ hj_r1),
        (List.getElem_append_right (show tBs.length ≤ j0 by omega)).trans
          (list_getElem_idx_eq (by rw [hlen_tBs]) _ hj_r2)] at hlive_j
      cases i with
      | zero =>
        dsimp only [List.getElem_cons_zero, pK, tK, mK]
        rcases hcur_cov (j0 - bodies.length) hj_r1 hj_r2 hlive_j
          with ⟨_, hes, hvmem⟩ | ⟨info, hm, hwt, hsl⟩
        · exact Or.inl (Or.inl ⟨hes, hvmem⟩)
        · have hw_lt := (hrest_live (j0 - bodies.length) hj_r1 hj_r2 hlive_j).1
          exact Or.inr ⟨info, List.mem_append_right _ hm, hwt,
            by rw [hgp_vsl w hw_lt]; exact hsl⟩
      | succ i0 =>
        dsimp only [List.getElem_cons_succ]
        by_cases hi_b : i0 < bodies.length
        · have hi1' : i0 < items.length := by omega
          have hi2' : i0 < tBs.length := by omega
          have hi3' : i0 < glNewFwd.length := by omega
          have hi4' : i0 < mBs.length := by omega
          rw [List.getElem_append_left hi1', List.getElem_append_left hi2',
            List.getElem_append_left hi4']
          rw [groupBlockMetas0_getElem mCur.vT lT' glNewRev mCur.gl hi4' hi3']; dsimp only
          rcases hcur_cov (j0 - bodies.length) hj_r1 hj_r2 hlive_j
            with ⟨hw_lt, hes, hvmem⟩ | ⟨info, hm, hwt, hsl⟩
          · exact Or.inl (hvenv_sub i0 hi1' hi2' hi_b hi3' hw_lt hes hvmem)
          · have hw_lt := (hrest_live (j0 - bodies.length) hj_r1 hj_r2 hlive_j).1
            exact Or.inr ⟨info, List.mem_append_right _ hm, hwt,
              by rw [hgp_vsl w hw_lt]; exact hsl⟩
        · have hi_r1 : i0 - bodies.length < restPre.length := by
            simp only [List.length_cons, List.length_append] at hi1; omega
          have hi_r2 : i0 - bodies.length < rest.length := by
            simp only [List.length_cons, List.length_append] at hi2; omega
          have hi_r3 : i0 - bodies.length < restMeta.length := by
            simp only [List.length_cons, List.length_append] at hi3; omega
          rw [(List.getElem_append_right (show items.length ≤ i0 by omega)).trans
              (list_getElem_idx_eq (by rw [hlen_items]) _ hi_r1),
            (List.getElem_append_right (show tBs.length ≤ i0 by omega)).trans
              (list_getElem_idx_eq (by rw [hlen_tBs]) _ hi_r2),
            (List.getElem_append_right (show mBs.length ≤ i0 by omega)).trans
              (list_getElem_idx_eq (by rw [hmb_eq]) _ hi_r3)]
          obtain ⟨hw_lt, hj_old⟩ := hrest_live (j0 - bodies.length) hj_r1 hj_r2 hlive_j
          have hcov := h.later_live ((i0 - bodies.length) + 1) ((j0 - bodies.length) + 1)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega) (by omega) w hw_lt hj_old
          dsimp only [List.getElem_cons_succ] at hcov
          rcases hcov with hl_old | ⟨info, hm, hwt, hsl⟩
          · left
            rcases hl_old with ⟨hes, hvmem⟩ | ⟨hes, hsc, hpos⟩
            · exact Or.inl ⟨hes, hvmem⟩
            · refine Or.inr ⟨hes, ?_, by rwa [hgp_rem]⟩
              rw [hout_ds_old w (h.st_nv ▸ hw_lt)]; exact hsc
          · right; exact ⟨info, hm, hwt, by rw [hgp_vsl w hw_lt]; exact hsl⟩

theorem regaStep0_group {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta))
    (hnd : cur.node = .group bodies k) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 preRes.escaped cur st0 ctrl rest
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    let gp := regaPrepGroup0 bodies cur.venv
      (GroupPrepOut0.mk cur.lenv st0 ctrl cur.freeSlots cur.nextSlot [])
    ∃ (glNewFwd : List LblInfo0),
      let lT' := legalAddSigs0 bodies mCur.lT
      let mK := TaskMeta0.mk mCur.vT lT' (glNewFwd.reverse ++ mCur.gl) none
      let mBs := groupBlockMetas0 mCur.vT lT' glNewFwd.reverse mCur.gl glNewFwd
      RegaStepInv0 ctx fnIdx fnMaxJump preRes out.nextScope out.st out.work seenJnz
        ls.st ls.ctrl ls.work ((mK :: mBs) ++ restMeta) ∧
      ls.st = gp.st ∧ ls.ctrl = gp.ctrl ∧
      ls.work = RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt ::
        (blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies ++ rest) ∧
      glNewFwd.length = bodies.length ∧
      gp.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies ∧
      (∀ v < st.nextVid.toNat, arrGetU0 ls.st.vslot (UInt32.ofNat v) =
        arrGetU0 st.vslot (UInt32.ofNat v)) ∧
      (∀ inf ∈ glNewFwd, inf.outerVenv = cur.venv ∧ inf.outerVT = mCur.vT) ∧
      (∀ i (h1 : i < glNewFwd.length) (h2 : i < bodies.length),
        (glNewFwd[i]'h1).pts = (bodies[i]'h2).1 ∧
        (glNewFwd[i]'h1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i) := by
  intro st0 ls preSt1 out gp
  have hcur_ok := h.items_ok 0 (by simp) (by simp) (by simp)
  dsimp only [List.getElem_cons_zero] at hcur_ok
  obtain ⟨hpn, hpv, hvlen, hvlt, hllen, hgl, hgi, hwf, hfit, hnb, hpool, hnxt_nv,
    hinfo_ok, hwait, hentry, hlive⟩ := hcur_ok
  have hpn_g : curPre.node = .group bodies k := hpn.trans hnd
  rw [hnd] at hwf hfit hnb
  have hfit_bs : blocksSigLensFitU32 bodies = true := by
    dsimp only [TFlat0.sigLensFitU32] at hfit; exact (Bool.and_eq_true _ _ |>.mp hfit).1
  obtain ⟨hwfk, hfitk, hnbk, hblocks⟩ := wfNode0_group_inv hwf hfit hnb
  have hpre_all := regaStep0_group_pre h hpn_g hpv hvlen hvlt hwfk hfitk hnbk hfit_bs hblocks
  obtain ⟨hpreSt1, hout, hpout_sc, hpout_nv, hsc_nb, hsc_nb1, hout_ds_old, hout_ds_new,
    hpre_inv', hpre_run'⟩ := hpre_all
  let pOut := prePushGroup0 bodies curPre.venv (PreOut0.mk preSt nextSc [])
  let items := preBlockItems0 curPre.venv preSt.nextVid nextSc bodies
  let pK := PreItem0.mk k curPre.venv (nextSc + UInt32.ofNat bodies.length)
  have hout_rw : out = PreOut0.mk pOut.st (nextSc + UInt32.ofNat bodies.length + 1)
      (pK :: (items ++ restPre)) := hout
  have hrest_scopes : ∀ p ∈ restPre, p.scope ≠ curPre.scope := by
    have hnd_sc := h.pre_inv.scopes_nodup
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd_sc
    exact hnd_sc.1
  have hrest_lt : ∀ p ∈ restPre, p.scope.toNat < nextSc.toNat := fun p hp =>
    h.pre_inv.scopes_lt p (List.mem_cons_of_mem _ hp)
  have hst0_eqs : st0.nextVid = st.nextVid ∧ st0.maxSlots = st.maxSlots ∧
      st0.vslot = st.vslot ∧ st0.remUses = st.remUses := by
    dsimp only [st0, regaPrependLbl0]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  let gp0 := GroupPrepOut0.mk cur.lenv st0 ctrl cur.freeSlots cur.nextSlot []
  have hst_bd_step : st.nextVid.toNat + blocksParamLen0 bodies ≤ preRes.nextVid.toNat := by
    have htot := h.preRes_uses_lt_bd
    have hpl := blocksParamLen0_le_binderCount0 bodies
    rw [List.map_cons, hnd] at htot; dsimp only [workBinderCount0, binderCount0] at htot; omega
  have hnl_bd : ctrl.nextLbl.toNat + bodies.length < 2 ^ 31 := by
    have hnl := h.ctrl_nl; have hge_b := blocksNodeCount0_ge_len bodies
    have hge_r := workTaskNodeCount0_ge_len rest
    rw [List.map_cons, List.length_cons, hnd] at hnl
    dsimp only [workNodeCount0, nodeCount0] at hnl; omega
  have hgp_all := regaPrepGroup0_spec bodies cur.venv mCur.vT gp0 (preRes.nextVid.toNat + fnMaxJump)
    preRes.escaped st.nextVid hvlen hvlt (by rw [hst0_eqs.1]; exact Nat.le_refl _) hfit_bs
    (by rw [hst0_eqs.1, hst0_eqs.2.2.1]; exact h.st_vslot_sz)
    (by rw [hst0_eqs.1]; have := h.preRes_nv; omega)
    ⟨hpool.1, hpool.2.1, by rw [hst0_eqs.2.1]; exact hpool.2.2.1,
      by rw [hst0_eqs.2.1]; exact h.st_maxSl_le, hpool.2.2.2.2⟩
    (by dsimp only [gp0]; omega) (by rw [hst0_eqs.1]; exact hnxt_nv) h.ctrl_nl.1 hnl_bd
    h.seenJnz_ctrl
    (fun w hw hesc hwmem => by
      rw [hst0_eqs.2.2.1]
      have hlc := hlive w hw (Or.inl ⟨hesc, hwmem⟩)
      exact ⟨hlc.1, hlc.2.1⟩)
  dsimp only at hgp_all
  obtain ⟨glNewFwd, hlen_gl, hgp_lenv, hgp_metas, hgp_nv, hgp_vsz, hgp_rem, hgp_rd, hgp_fn,
    hgp_nl, hgp_csz, hgp_get_old, hgp_pool, hgp_nlo, hgp_nhi, hgp_nnv, hgp_ms, hgp_fr, hgp_vsl,
    _, hgl_mem, hgl_at, hgl_disj⟩ := hgp_all
  rw [hst0_eqs.1] at hgp_nv; rw [hst0_eqs.2.1] at hgp_ms; rw [hst0_eqs.2.2.2] at hgp_rem
  have hgp_vsl' : ∀ v < st.nextVid.toNat, arrGetU0 gp.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v) := fun v hv => by
    rw [hgp_vsl v (by rw [hst0_eqs.1]; exact hv), hst0_eqs.2.2.1]
  have hgp_metas' : gp.metas = (blockMetasFwd0 cur.venv glNewFwd bodies).reverse := by
    rw [hgp_metas]; dsimp only [gp0]; rw [List.append_nil]
  let glNewRev := glNewFwd.reverse; let lT' := legalAddSigs0 bodies mCur.lT
  let mK := TaskMeta0.mk mCur.vT lT' (glNewFwd.reverse ++ mCur.gl) none
  let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
  let tBs := blockTasksFwd0 cur.venv gp.lenv gp.free gp.nxt glNewFwd bodies
  let mBs := groupBlockMetas0 mCur.vT lT' glNewRev mCur.gl glNewFwd
  have hls_eq : ls.st = gp.st ∧ ls.ctrl = gp.ctrl ∧ ls.work = tK :: (tBs ++ rest) := by
    dsimp only [ls, regaStep0]; rw [hnd]
    dsimp only [stepGroupFinish0, stepGroupPrep0, groupEnqCont0]
    rw [show regaPrepGroup0 bodies cur.venv ⟨cur.lenv, st0, ctrl, cur.freeSlots, cur.nextSlot, []⟩
      = gp from rfl, hgp_metas', regaEnqueueGroup0_eq, blockTasksFwd0_eq]
    exact ⟨rfl, rfl, rfl⟩
  have hlen_tBs : tBs.length = bodies.length := blockTasksFwd0_len _ _ _ _ _ _ hlen_gl
  have hlen_items : items.length = bodies.length := (preBlockItems0_counts ..).1
  have hlen_rest : restPre.length = rest.length := by simpa using h.len_pw
  have hlen_mrest : restMeta.length = rest.length := by simpa using h.len_mw
  have hpre_nv_bd : preSt.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 31 := by
    have hnb := h.pre_inv.nextVid_bound; have hpl := blocksParamLen0_le_binderCount0 bodies
    rw [List.map_cons, hpn_g] at hnb; dsimp only [workBinderCount0, binderCount0] at hnb; omega
  have hout_ds_at := prePushGroup0_defScope_at curPre.venv bodies preSt nextSc [] hfit_bs
    (by omega) (by
      have hns := h.pre_inv.nextSc_bound; rw [List.map_cons, List.length_cons, hpn_g] at hns
      dsimp only [workNodeCount0, nodeCount0] at hns
      have := blocksNodeCount0_ge_len bodies; have := workPreNodeCount0_ge_len restPre; omega)
    h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz
  have hgl_at' : ∀ i h1 h2, (glNewFwd[i]'h1).pts = (bodies[i]'h2).1 ∧
      (glNewFwd[i]'h1).outerNextVid.toNat = blockVidOffset0 st.nextVid.toNat bodies i := by
    simpa only [gp0, hst0_eqs.1] using hgl_at
  have hitems_ok_all := regaStep0_group_items_ok h hpn_g hpv hvlen hvlt hllen hgl hgi hpool hnxt_nv
    hinfo_ok hwait hlive hwfk hfitk hnbk hblocks hlen_gl hgp_lenv hgp_nv hpout_nv hgp_rem
    hgp_nl hgp_get_old hgp_pool hgp_nlo hgp_nnv hgp_ms hgp_fr hgp_vsl' hgl_mem hgl_at' hgl_disj
    hout_ds_old hout_ds_new hout_ds_at hrest_lt
  have hlater := regaStep0_group_later_live (k := k) h hlen_gl hgp_nv hpout_nv hgp_rem hgp_vsl'
    hgl_disj hout_ds_old hout_ds_new hrest_scopes hrest_lt hitems_ok_all.2.1 hgl_mem
  have hsub' := preRunAux0_sub_active hpre_inv' hpre_run'
  have hsc_b32 : nextSc.toNat + bodies.length < 2 ^ 32 := by rw [← hsc_nb]; exact UInt32.toNat_lt _
  have hp_items_sc := (preBlockItems0_ok (ctx := ctx) (vT := mCur.vT)
    (lT' := lT') (venv := curPre.venv) (maxVid := pOut.st.nextVid.toNat)
    (bodies := bodies) (nv := preSt.nextVid) (sc := nextSc) (by rw [hpv, hvlen])
    (fun w hm => by rw [hpv] at hm; exact h.st_nv ▸ hvlt w hm)
    (by rw [hpout_nv]; exact Nat.le_refl _) (UInt32.toNat_lt _) hsc_b32 hblocks).2.1
  have hst_rem_active' : ∀ v < gp.st.nextVid.toNat, preRes.escaped.getD v 0 = 0 →
      ActiveDefScope0 out.st out.work v → gp.st.remUses.getD v 0 =
        sameScopeSpineSum0 (UInt32.ofNat v) (out.st.defScope.getD v 0)
          out.st.nextVid out.work := by
    intro v hv hesc hact; rw [hout_rw] at hact ⊢; dsimp only at hact ⊢; rw [hgp_rem]
    by_cases hv_old : v < st.nextVid.toNat
    · have hds_v := hout_ds_old v (h.st_nv ▸ hv_old); rw [hds_v]
      have hdl := h.pre_inv.defScope_lt v (h.st_nv ▸ hv_old)
      obtain ⟨q, hq, hq_sc⟩ : ∃ q ∈ restPre, q.scope.toNat = preSt.defScope.getD v 0 := by
        obtain ⟨q, hq, hq_sc⟩ := hact.2; rw [hds_v] at hq_sc
        rcases List.mem_cons.mp hq with rfl | hq1
        · dsimp only [pK] at hq_sc; rw [hsc_nb] at hq_sc; omega
        · rcases List.mem_append.mp hq1 with hq2 | hq3
          · have := hp_items_sc q hq2; omega
          · exact ⟨q, hq3, hq_sc⟩
      have hact0 : ActiveDefScope0 preSt (curPre :: restPre) v :=
        ⟨h.st_nv ▸ hv_old, q, List.mem_cons_of_mem _ hq, hq_sc⟩
      have hsc_ne : preSt.defScope.getD v 0 ≠ curPre.scope.toNat := fun he =>
        hrest_scopes q hq (u32_ext7 (by omega))
      have hne_k : preSt.defScope.getD v 0 ≠ (nextSc + UInt32.ofNat bodies.length).toNat := by
        rw [hsc_nb]; omega
      have hzero_bs : sameScopeSpineSum0 (UInt32.ofNat v) (preSt.defScope.getD v 0)
          pOut.st.nextVid items = 0 :=
        sameScopeSpineSum0_eq_zero fun p hp => by have := hp_items_sc p hp; omega
      have hrest_congr := sameScopeSpineSum0_congr_nv (vid := UInt32.ofNat v)
        (ds := preSt.defScope.getD v 0) (nv₁ := preSt.nextVid) (nv₂ := pOut.st.nextVid)
        (work := restPre) (by rw [u32_toNat_ofNat7, Nat.mod_eq_of_lt (Nat.lt_trans hv_old
          (UInt32.toNat_lt _))]; exact h.st_nv ▸ hv_old) (by rw [hpout_nv]; omega)
        (by rw [hpout_nv]; have hnb := h.pre_inv.nextVid_bound
            have hpl := blocksParamLen0_le_binderCount0 bodies; rw [List.map_cons, hpn_g] at hnb
            dsimp only [workBinderCount0, binderCount0] at hnb; omega)
      rw [h.st_rem_active v hv_old hesc hact0]; dsimp only [sameScopeSpineSum0, pK]
      rw [sameScopeSpineSum0_append]
      simp only [hsc_ne, hne_k, ↓reduceIte, Nat.zero_add, hzero_bs, hrest_congr]
    · have hv_pre := Nat.lt_of_lt_of_le hv (by rw [hgp_nv]; exact hst_bd_step)
      rw [h.st_rem_future v (Nat.le_of_not_lt hv_old) hv_pre]
      have hout_eq : preStepPush0 curPre (preNoteNode0 curPre.scope curPre.venv
          curPre.node preSt) nextSc restPre = out := rfl
      have hu_eq := hsub'.1.2.2.2.2.2 v (by
        rw [hout_eq, hout_rw]; dsimp only; rw [hpout_nv, ← h.st_nv, ← hgp_nv]; exact hv)
      rw [hout_eq, hout_rw] at hu_eq; dsimp only at hu_eq
      have hesc_v := (prePushGroup0_spec curPre.venv bodies preSt nextSc [] hfit_bs (by omega)
        hsc_b32 h.pre_inv.defScope_sz h.pre_inv.uses_sz h.pre_inv.escaped_sz).2.2.2.2.2.2.2.2.1 v
      simp only [show ¬ v < preSt.nextVid.toNat from h.st_nv ▸ hv_old, ↓reduceIte] at hesc_v
      rw [hesc_v, Nat.zero_add] at hu_eq; exact hu_eq
  have hw_len : out.work.length = (pK :: (items ++ restPre)).length := by simp [hout_rw]
  have hl_len : ls.work.length = (tK :: (tBs ++ rest)).length := by simp [hls_eq.2.2]
  refine ⟨glNewFwd,
    { preRes_nv := h.preRes_nv, preRes_ds_sz := h.preRes_ds_sz, preRes_us_sz := h.preRes_us_sz
      preRes_es_sz := h.preRes_es_sz, preRes_es_bit := h.preRes_es_bit, maxBd_lt := h.maxBd_lt
      preRes_us_bd := h.preRes_us_bd, pre_inv := hpre_inv', pre_run := hpre_run'
      len_pw := by rw [hout_rw, hls_eq.2.2]; simp only [List.length_cons, List.length_append,
        hlen_items, hlen_tBs, hlen_rest]
      len_mw := by rw [hls_eq.2.2]; simp only [List.length_cons, List.length_append,
        groupBlockMetas0_length, hlen_tBs, hlen_gl, hlen_mrest]; omega
      seenJnz_ctrl := by rw [hls_eq.2.1]; exact hgp_csz
      maxJump_bd := by
        rw [hls_eq.2.2]; have hm := h.maxJump_bd; rw [List.map_cons, hnd] at hm
        simp only [List.map_cons, List.map_append]; dsimp only [workMaxJumpArity0] at hm ⊢
        rw [workMaxJumpArity0_append, blockTasksFwd0_map_node _ _ _ _ _ _ hlen_gl,
          workMaxJumpArity0_map_snd]; dsimp only [maxJumpArity0, tK] at hm ⊢; omega
      ctrl_fn := by rw [hls_eq.2.1, hgp_fn]; dsimp only [gp0]; exact h.ctrl_fn
      ctrl_nl := by
        rw [hls_eq.2.1, hls_eq.2.2]; have hnl := h.ctrl_nl
        rw [List.map_cons, List.length_cons, hnd] at hnl
        simp only [List.map_cons, List.map_append, List.length_cons, List.length_append]
        dsimp only [workNodeCount0] at hnl ⊢
        rw [workNodeCount0_append, blockTasksFwd0_map_node _ _ _ _ _ _ hlen_gl, hgp_nl]
        have hbn := workTaskNodeCount0_ge_len rest; dsimp only [nodeCount0, tK, gp0] at hnl ⊢
        rw [hlen_tBs, workNodeCount0_map_snd]; exact ⟨by omega, by omega, by omega⟩
      st_nv := by
        rw [hls_eq.1, hout_rw]; dsimp only; exact u32_ext7 (by rw [hgp_nv, hpout_nv, h.st_nv])
      st_vslot_sz := by rw [hls_eq.1]; exact hgp_vsz
      st_rem_sz := by rw [hls_eq.1, hgp_rem]; exact h.st_rem_sz
      st_maxSl_le := by rw [hls_eq.1]; exact hgp_pool.2.2.2.1
      st_rem_le := fun v hv => by rw [hls_eq.1, hgp_rem]; exact h.st_rem_le v hv
      st_rem_future := fun v h1 h2 => by
        rw [hls_eq.1, hgp_nv] at h1; rw [hls_eq.1, hgp_rem]; exact h.st_rem_future v (by omega) h2
      st_rem_active := fun v hv hesc hact => by
        rw [hls_eq.1] at hv ⊢; exact hst_rem_active' v hv hesc hact
      items_ok := fun i hi1 hi2 hi3 => by
        rw [show out.work[i] = (pK :: (items ++ restPre))[i]'(hw_len ▸ hi1) from by
            simp [hout_rw, pK, items],
          show ls.work[i] = (tK :: (tBs ++ rest))[i]'(hl_len ▸ hi2) from by simp [hls_eq.2.2],
          show out.st = pOut.st from by rw [hout_rw], hls_eq.1, hls_eq.2.1]
        exact hitems_ok_all.2.2 i (hw_len ▸ hi1) (hl_len ▸ hi2) hi3
      later_live := fun i j hi1 hi2 hi3 hj1 hj2 hij w hw hlive_j => by
        rw [hls_eq.1] at hw; have hout_st : out.st = pOut.st := by rw [hout_rw]
        rw [show out.work[j] = (pK :: (items ++ restPre))[j]'(hw_len ▸ hj1) from by
            simp [hout_rw, pK, items],
          show ls.work[j] = (tK :: (tBs ++ rest))[j]'(hl_len ▸ hj2) from by simp [hls_eq.2.2],
          hout_st, hls_eq.1] at hlive_j
        rw [show out.work[i] = (pK :: (items ++ restPre))[i]'(hw_len ▸ hi1) from by
            simp [hout_rw, pK, items],
          show ls.work[i] = (tK :: (tBs ++ rest))[i]'(hl_len ▸ hi2) from by simp [hls_eq.2.2],
          hout_st, hls_eq.1]
        exact hlater i j (hw_len ▸ hi1) (hl_len ▸ hi2) hi3 (hw_len ▸ hj1) (hl_len ▸ hj2)
          hij w hw hlive_j },
    hls_eq.1, hls_eq.2.1, hls_eq.2.2, hlen_gl, hgp_nv, fun v hv => hls_eq.1 ▸ hgp_vsl' v hv,
    fun inf hm => ⟨(hgl_mem inf hm).2.2.2.1, (hgl_mem inf hm).2.2.2.2.1⟩, hgl_at'⟩

theorem regaStep0_lockstep_head {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta)) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 preRes.escaped cur st0 ctrl rest
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    ∃ (seenJnz' : Bool) (headMeta : List TaskMeta0),
      RegaStepInv0 ctx fnIdx fnMaxJump preRes out.nextScope out.st out.work seenJnz'
        ls.st ls.ctrl ls.work (headMeta ++ restMeta) := by
  cases hnd : cur.node with
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt =>
    exact ⟨seenJnz, [], regaStep0_term h (by simp [isTerm0, hnd])⟩
  | jnz c t e =>
    let mB := TaskMeta0.mk mCur.vT mCur.lT mCur.gl none
    exact ⟨true, [mB, mB], regaStep0_jnz h hnd⟩
  | group bodies k =>
    obtain ⟨_, h', _⟩ := regaStep0_group h hnd
    exact ⟨seenJnz, _, h'⟩
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    let m0 := TaskMeta0.mk (legalNextVenv0 cur.node mCur.vT) mCur.lT mCur.gl none
    exact ⟨seenJnz, [m0], regaStep0_lin h (by simp [isTerm0, hnd])
      (fun _ _ _ he => by rw [hnd] at he; cases he)
      (fun _ _ he => by rw [hnd] at he; cases he)⟩

theorem regaStep0_lockstep {ctx : LegalCtx0} {fnIdx : UInt32} {fnMaxJump : Nat}
    {preRes : PreSt0} {nextSc : UInt32} {preSt : PreSt0} {curPre : PreItem0}
    {restPre : List PreItem0} {seenJnz : Bool} {st : RegaSt0} {ctrl : CtrlSt0}
    {cur : RegaTask0} {rest : List RegaTask0} {mCur : TaskMeta0} {restMeta : List TaskMeta0}
    (h : RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt (curPre :: restPre) seenJnz st ctrl
      (cur :: rest) (mCur :: restMeta)) :
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 preRes.escaped cur st0 ctrl rest
    let preSt1 := preNoteNode0 curPre.scope curPre.venv curPre.node preSt
    let out := preStepPush0 curPre preSt1 nextSc restPre
    ∃ (seenJnz' : Bool) (metas' : List TaskMeta0),
      RegaStepInv0 ctx fnIdx fnMaxJump preRes out.nextScope out.st out.work seenJnz'
        ls.st ls.ctrl ls.work metas' := by
  obtain ⟨seenJnz', headMeta, h'⟩ := regaStep0_lockstep_head h
  exact ⟨seenJnz', headMeta ++ restMeta, h'⟩

theorem regaRunAux0_lockstep :
    ∀ (N : Nat) (fuel : UInt32) (ctx : LegalCtx0) (fnIdx : UInt32) (fnMaxJump : Nat)
      (preRes : PreSt0) (nextSc : UInt32) (preSt : PreSt0) (preWork : List PreItem0)
      (seenJnz : Bool) (st : RegaSt0) (ctrl : CtrlSt0) (work : List RegaTask0)
      (metas : List TaskMeta0),
      workNodeCount0 (work.map RegaTask0.node) = N → N ≤ fuel.toNat →
      RegaStepInv0 ctx fnIdx fnMaxJump preRes nextSc preSt preWork seenJnz st ctrl work metas →
      let r := regaRunAux0 fuel preRes.escaped st ctrl work
      r.1.nextVid = preRes.nextVid ∧
      r.1.vslot.size = preRes.nextVid.toNat ∧
      r.1.maxSlots.toNat ≤ preRes.nextVid.toNat + fnMaxJump ∧
      r.2.fnIdx = fnIdx ∧
      1 ≤ r.2.nextLbl.toNat ∧ r.2.nextLbl.toNat < 2 ^ 31 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel ctx fnIdx fnMaxJump preRes nextSc preSt preWork seenJnz st ctrl work metas
      hN hle h
    cases work with
    | nil =>
      subst hN
      have hpw_nil : preWork = [] := List.eq_nil_of_length_eq_zero h.len_pw
      subst hpw_nil
      have hr : regaRunAux0 fuel preRes.escaped st ctrl [] = (st, ctrl) :=
        regaRunAux0_nil fuel preRes.escaped st ctrl
      rw [hr]
      have hbd := h.preRes_uses_lt_bd
      rw [List.map_nil] at hbd; dsimp only [workBinderCount0] at hbd; rw [Nat.add_zero] at hbd
      have hnv_eq : st.nextVid = preRes.nextVid := u32_ext7 hbd
      have hnl := h.ctrl_nl
      rw [List.map_nil] at hnl; dsimp only [workNodeCount0] at hnl; rw [Nat.add_zero] at hnl
      exact ⟨hnv_eq, h.st_vslot_sz.trans hbd, h.st_maxSl_le, h.ctrl_fn, hnl.1,
        by dsimp only; rw [List.length_nil] at hnl; omega⟩
    | cons cur rest =>
      cases preWork with
      | nil => have := h.len_pw; simp at this
      | cons curPre restPre =>
        cases metas with
        | nil => have := h.len_mw; simp at this
        | cons mCur restMeta =>
          have hpos : 0 < N := by
            rw [← hN, List.map_cons]; dsimp only [workNodeCount0]
            have := nodeCount0_pos cur.node; omega
          have hfne : fuel ≠ 0 := fun hz => by
            have := congrArg UInt32.toNat hz; simp at this; omega
          have hsub : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat7 (by omega)
          let st0 := regaPrependLbl0 cur st ctrl
          let ls := regaStep0 preRes.escaped cur st0 ctrl rest
          have hdef_eq : regaRunAux0 fuel preRes.escaped st ctrl (cur :: rest) =
              regaRunAux0 (fuel - 1) preRes.escaped ls.st ls.ctrl ls.work :=
            regaRunAux0_succ hfne preRes.escaped st ctrl cur rest
          have hcnt : workNodeCount0 (ls.work.map RegaTask0.node) + 1 = N := by
            rw [← hN]
            simpa only [ls, List.map_cons] using
              regaWorkNodeCount0_children preRes.escaped cur st0 ctrl rest
          have hlt_N : workNodeCount0 (ls.work.map RegaTask0.node) < N := by omega
          obtain ⟨seenJnz', metas', h'⟩ := regaStep0_lockstep h
          dsimp only
          rw [hdef_eq]
          exact ih (workNodeCount0 (ls.work.map RegaTask0.node)) hlt_N (fuel - 1) ctx fnIdx
            fnMaxJump preRes _ _ _ seenJnz' ls.st ls.ctrl ls.work metas' rfl (by omega) h'

theorem compileFn0_maxSlots_lt {ctx : LegalCtx0} (fnIdx : UInt32) (fn : TFlatFn0)
    (hwf : WfNode0 ctx (pushTys0 fn.as []) [] fn.body) (hg : fn.okGuardsFull = true) :
    (compileFn0 fnIdx fn).2.toNat ≤ fn.as.length + binderCount0 fn.body + maxJumpArity0 fn.body ∧
    (compileFn0 fnIdx fn).2.toNat + 1 < 2 ^ 31 := by
  have hpre := compileFnPre0_inv hwf hg
  dsimp only at hpre
  have hinv0 := regaStepInv0_init fnIdx fn hwf hg
  dsimp only at hinv0
  have hbd := TFlatFn0.okGuardsFull_boundsFitU32 hg
  simp only [TFlatFn0.boundsFitU32, Bool.and_eq_true, decide_eq_true_eq] at hbd
  have hrun := regaRunAux0_lockstep (nodeCount0 fn.body) 0x7fffffff ctx fnIdx
    (maxJumpArity0 fn.body) (compileFnPre0 fn) 1 (preInit0 fn.as).2 _ false _ _ _ _
    (by rw [List.map_singleton]; dsimp only [workNodeCount0]; exact Nat.add_zero _)
    (by change nodeCount0 fn.body ≤ 2147483647; omega) hinv0
  dsimp only at hrun
  dsimp only [compileFn0, compileFnFinish0]
  rw [← regaRunAux0_fst_eq_regaWorkLoop0]
  have hms := hrun.2.2.1
  rw [hpre.2.1] at hms
  exact ⟨hms, by omega⟩

end LeanQbe.T.Bootstrap0
