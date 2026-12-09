module

public import LeanQbe.T.LeanLCNF.Sem.Perceus3

/-!
# Perceus Tier-P → Tier-H Soundness:
Function Call Entry Framing & Post-Call Restoration (`PerceusCall`)

Connects `applyArgsHandles` (`Perceus3`) to callee `entryRcFrame` (`Perceus1`) and post-call
caller restoration via `CallPreserve`:
- `entryParamHandles`, `localHandles_bindParams_perm`
- `applyArgs_var_live`
- `entryRcFrame_fap_ok`
- `rcInv_after_call`
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

@[expose] public def paramRcVar (p : LcParam) : RcVar :=
  if p.borrow then
    { id := p.id, ty := p.ty, noRc := !p.ty.needsRc, persistent := false, owned := 0,
      borrowed := !(!p.ty.needsRc), parent? := none, excl := false, resetTok := false }
  else
    { id := p.id, ty := p.ty, noRc := !p.ty.needsRc, persistent := false,
      owned := if !p.ty.needsRc then 0 else 1, borrowed := false, parent? := none,
      excl := false, resetTok := false }

@[expose] public def entryParamHandles (p : LcParam) (w : Word) : List (BitVec 64) :=
  if p.borrow || !p.ty.needsRc then []
  else match w.toBV64? with
    | some bv => if (bv &&& 1#64 == 0#64) = true then [bv] else []
    | none => []

private theorem lcTy_isScalar_false_of_needsRc {ty : LcTy} (h : ty.needsRc = true) :
    ty.isScalar = false := by
  cases ty <;> first | rfl | cases h

private theorem cleanVar_paramRcVar (p : LcParam) : CleanVar (paramRcVar p) := by
  by_cases hb : p.borrow = true <;>
    (cases hty : p.ty <;>
      simp [paramRcVar, CleanVar, hb, Bool.eq_false_iff, LcTy.isScalar, LcTy.needsRc, hty])

private theorem bindParams_step_put (ctx : RcCtx) (p : LcParam) :
    (if p.borrow then ctx.bindBorrowed p.id p.ty none false
      else ctx.bindOwned p.id p.ty false false false) = ctx.put (paramRcVar p) := by
  by_cases hb : p.borrow = true <;>
    (cases hn : p.ty.needsRc <;>
      simp [hb, hn, RcCtx.bindBorrowed, RcCtx.bindOwned, paramRcVar])

private theorem paramRcVar_id (p : LcParam) : (paramRcVar p).id = p.id := by
  by_cases hb : p.borrow <;> simp [hb, paramRcVar]

private theorem owned_varHandles_eq (envH : HValEnv) (v : RcVar) {w : Word}
    (hnr : v.noRc = false) (hps : v.persistent = false) (hrt : v.resetTok = false)
    (hown : v.owned = 1) (hget : envH v.id = some (v.ty, w)) :
    varHandles envH v = match w.toBV64? with
      | some bv => if (bv &&& 1#64 == 0#64) = true then [bv] else []
      | none => [] := by
  unfold varHandles
  rw [hnr, hps, hrt, hown, hget]
  have hcond : (false || false || false || (1 : Nat) == 0) = false := rfl
  dsimp only; rw [hcond]
  cases w.toBV64? <;> rfl

public theorem localHandles_bindParams_perm (ps : List LcParam) (ws : List Word)
    (hlen : ws.length = ps.length) (hndP : (ps.map (·.id)).Nodup) :
    ∀ (ctx : RcCtx) (envH : HValEnv),
      (ctx.vars.map RcVar.id).Nodup →
      (∀ u ∈ ctx.vars, ∀ p ∈ ps, u.id ≠ p.id) →
      (localHandles (ctx.bindParams ps) (envH.bindAll ps ws)).Perm
        (localHandles ctx envH ++
          ((ps.zip ws).map (fun (p, w) => entryParamHandles p w)).flatten) := by
  induction ps generalizing ws with
  | nil =>
    cases ws with
    | nil =>
      intro ctx envH _ _
      dsimp only [RcCtx.bindParams, List.foldl_nil, HValEnv.bindAll]
      rw [List.zip_nil_left, List.map_nil, List.flatten_nil, List.append_nil]
    | cons _ _ => cases hlen
  | cons p ps ih =>
    cases ws with
    | nil => cases hlen
    | cons w ws =>
      intro ctx envH hndC hdisj
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndP
      dsimp only [RcCtx.bindParams, List.foldl_cons]
      rw [hValEnv_bindAll_cons]
      simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
      let vp := paramRcVar p
      rw [bindParams_step_put]
      have hnd1 := ctx.put_nodup hndC vp
      have hvp_id : vp.id = p.id := paramRcVar_id p
      have hdisj1 : ∀ u ∈ (ctx.put vp).vars, ∀ q ∈ ps, u.id ≠ q.id := by
        intro u hu q hq
        rcases (RcCtx.put_mem_iff hndC).mp hu with rfl | ⟨hum, _⟩
        · exact fun heq => hndP.1 ⟨q, hq, heq.symm.trans hvp_id⟩
        · exact hdisj u hum q (List.mem_cons_of_mem _ hq)
      have hih := ih ws (Nat.succ.inj hlen) hndP.2 (ctx.put vp) (envH.set p.id p.ty w) hnd1 hdisj1
      have hput_perm := localHandles_put_perm hndC (envH.set p.id p.ty w) vp
      have hcongr_ex : localHandlesExcept ctx (envH.set p.id p.ty w) vp.id =
          localHandles ctx envH := by
        unfold localHandlesExcept localHandles
        rw [List.filter_eq_self.mpr fun u hu => bne_iff_ne.mpr
          (hvp_id ▸ hdisj u hu p List.mem_cons_self)]
        refine congrArg List.flatten (List.map_congr_left fun u hu => ?_)
        have hne : u.id ≠ p.id := hdisj u hu p List.mem_cons_self
        unfold varHandles; simp [HValEnv.set, hne]
      have hvp_handles : varHandles (envH.set p.id p.ty w) vp = entryParamHandles p w := by
        unfold entryParamHandles
        by_cases hb : p.borrow = true
        · unfold varHandles; simp [hb, vp, paramRcVar]
        · have hbf : p.borrow = false := Bool.eq_false_iff.mpr hb
          rw [hbf]
          by_cases hnr : p.ty.needsRc = true
          · rw [hnr]; simp only [Bool.false_or, Bool.not_true]
            rw [ite_eq_right Bool.false_ne_true]
            exact owned_varHandles_eq (envH.set p.id p.ty w) vp
              (by simp [vp, paramRcVar, hbf, hnr]) (by simp [vp, paramRcVar, hbf])
              (by simp [vp, paramRcVar, hbf]) (by simp [vp, paramRcVar, hbf, hnr])
              (by simp [vp, paramRcVar, hbf, HValEnv.set])
          · have hnrf : p.ty.needsRc = false := Bool.eq_false_iff.mpr hnr
            unfold varHandles; simp [hbf, hnrf, vp, paramRcVar]
      rw [hvp_handles, hcongr_ex] at hput_perm
      refine hih.trans ((hput_perm.append_right _).trans ?_)
      exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega

private theorem bindParams_bindAll_mem_iff (ps : List LcParam) (pvs : List PVal) (ws : List Word)
    (hpv : pvs.length = ps.length) (hws : ws.length = ps.length) (hndP : (ps.map (·.id)).Nodup) :
    ∀ (ctx : RcCtx) (envP : PValEnv) (envH : HValEnv),
      (ctx.vars.map RcVar.id).Nodup →
      (∀ u ∈ ctx.vars, ∀ p ∈ ps, u.id ≠ p.id) →
      ∀ v ∈ (ctx.bindParams ps).vars,
        (v ∈ ctx.vars ∧ ∀ p ∈ ps, v.id ≠ p.id) ∨
        ∃ i, ∃ hi : i < ps.length,
          let p := ps[i]
          v = paramRcVar p ∧
          (envP.bindAll ps pvs) v.id = some (pvs[i]'(by omega)) ∧
          (envH.bindAll ps ws) v.id = some (p.ty, ws[i]'(by omega)) := by
  induction ps generalizing pvs ws with
  | nil =>
    cases pvs <;> cases ws <;> first
      | (intro ctx envP envH _ _ v hv; exact Or.inl ⟨hv, fun _ h => by cases h⟩)
      | cases hpv | cases hws
  | cons p ps ih =>
    cases pvs with
    | nil => cases hpv
    | cons pv pvs =>
      cases ws with
      | nil => cases hws
      | cons w ws =>
        intro ctx envP envH hndC hdisj v hv
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndP
        dsimp only [RcCtx.bindParams, List.foldl_cons] at hv ⊢
        rw [bindParams_step_put] at hv
        rw [pValEnv_bindAll_cons, hValEnv_bindAll_cons]
        let vp := paramRcVar p
        have hnd1 := ctx.put_nodup hndC vp
        have hvp_id : vp.id = p.id := paramRcVar_id p
        have hdisj1 : ∀ u ∈ (ctx.put vp).vars, ∀ q ∈ ps, u.id ≠ q.id := by
          intro u hu q hq
          rcases (RcCtx.put_mem_iff hndC).mp hu with rfl | ⟨hum, _⟩
          · exact fun heq => hndP.1 ⟨q, hq, heq.symm.trans hvp_id⟩
          · exact hdisj u hum q (List.mem_cons_of_mem _ hq)
        rcases ih pvs ws (Nat.succ.inj hpv) (Nat.succ.inj hws) hndP.2
            (ctx.put vp) (envP.set p.id pv) (envH.set p.id p.ty w) hnd1 hdisj1 v hv with
            ⟨hvc, hvne⟩ | ⟨i, hi, hveq, hep, heh⟩
        · rcases (RcCtx.put_mem_iff hndC).mp hvc with rfl | ⟨hvm, _⟩
          · refine Or.inr ⟨0, Nat.zero_lt_succ _, rfl, ?_, ?_⟩
            · have hpne : ∀ (l : List LcParam) (ys : List PVal) (ep : PValEnv),
                  (∀ q ∈ l, p.id ≠ q.id) → (ep.bindAll l ys) p.id = ep p.id := by
                intro l; induction l with
                | nil => intro ys ep _; cases ys <;> rfl
                | cons q qs ihL =>
                  intro ys ep hk; cases ys with
                  | nil => rfl
                  | cons y ys =>
                    rw [pValEnv_bindAll_cons, ihL ys _ (fun r hr => hk r (.tail _ hr))]
                    simp [PValEnv.set, hk q List.mem_cons_self]
              rw [hvp_id, hpne ps pvs _ (fun q hq h => hndP.1 ⟨q, hq, h.symm⟩)]
              simp [PValEnv.set]
            · have hhne : ∀ (l : List LcParam) (ys : List Word) (eh : HValEnv),
                  (∀ q ∈ l, p.id ≠ q.id) → (eh.bindAll l ys) p.id = eh p.id := by
                intro l; induction l with
                | nil => intro ys eh _; cases ys <;> rfl
                | cons q qs ihL =>
                  intro ys eh hk; cases ys with
                  | nil => rfl
                  | cons y ys =>
                    rw [hValEnv_bindAll_cons, ihL ys _ (fun r hr => hk r (.tail _ hr))]
                    simp [HValEnv.set, hk q List.mem_cons_self]
              rw [hvp_id, hhne ps ws _ (fun q hq h => hndP.1 ⟨q, hq, h.symm⟩)]
              simp [HValEnv.set]
          · refine Or.inl ⟨hvm, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqs
            · exact hdisj v hvm q List.mem_cons_self
            · exact hvne q hqs
        · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hi, hveq, hep, heh⟩

public theorem applyArgs_var_live {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hc : CleanVars ctx) {as : List LcArg} {bs : List Bool} {ctx' : RcCtx}
    (ha : ctx.applyArgs as bs = .ok ctx') :
    ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ ctx.get? z = some v ∧ v.isLive = true := by
  induction as generalizing ctx bs with
  | nil => intro a h; cases h
  | cons a as ih =>
    intro u hu
    cases bs with
    | nil => simp [RcCtx.applyArgs] at ha
    | cons b bs =>
      simp only [RcCtx.applyArgs, bind, Except.bind] at ha
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte] at ha
        cases hchk : ctx.checkArgLive a with
        | error _ => simp [hchk] at ha
        | ok _ =>
          simp only [hchk] at ha
          rcases List.mem_cons.mp hu with rfl | hus
          · cases u with
            | erased => exact Or.inl rfl
            | var z =>
              unfold RcCtx.checkArgLive RcCtx.checkLive at hchk
              dsimp only at hchk
              cases hgz : ctx.get? z with
              | none => simp [hgz] at hchk
              | some v =>
                rw [hgz] at hchk
                by_cases hl : v.isLive = true
                · exact Or.inr ⟨z, v, rfl, hgz, hl⟩
                · simp [hl] at hchk
          · exact ih hnd hc ha u hus
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at ha
        cases hcarg : ctx.consumeArg a with
        | error _ => simp [hcarg] at ha
        | ok ctx1 =>
          simp only [hcarg] at ha
          cases a with
          | erased =>
            simp only [RcCtx.consumeArg, pure, Except.pure] at hcarg; cases hcarg
            rcases List.mem_cons.mp hu with rfl | hus
            · exact Or.inl rfl
            · exact ih hnd hc ha u hus
          | var z =>
            have hnd1 := consumeVar_nodup hnd hcarg
            have hc1 := cleanVars_consumeVar hnd hc hcarg
            rcases List.mem_cons.mp hu with rfl | hus
            · unfold RcCtx.consumeArg RcCtx.consumeVar at hcarg
              dsimp only at hcarg
              cases hgz : ctx.get? z with
              | none => simp [hgz] at hcarg
              | some v =>
                have hrt := (hc v (RcCtx.get?_mem hgz).1).2.2.2.2
                rw [hgz] at hcarg; dsimp only at hcarg
                by_cases hnp : (v.noRc || v.persistent) = true
                · refine Or.inr ⟨z, v, rfl, hgz, ?_⟩
                  cases h1 : v.noRc <;> cases h2 : v.persistent <;> simp_all [RcVar.isLive]
                · have hnpf : (v.noRc || v.persistent) = false :=
                    Bool.eq_false_iff.mpr hnp
                  simp only [hnpf, Bool.false_eq_true, ↓reduceIte] at hcarg
                  by_cases hlt : v.owned < 1
                  · simp [hlt] at hcarg
                  · have hown : 0 < v.owned := by omega
                    refine Or.inr ⟨z, v, rfl, hgz, ?_⟩
                    cases h1 : v.noRc <;> cases h2 : v.persistent <;> simp_all [RcVar.isLive]
            · rcases ih hnd1 hc1 ha u hus with rfl | ⟨w, vw1, rfl, hgw1, hlw1⟩
              · exact Or.inl rfl
              · obtain ⟨vw0, hgw0, hlw0, _⟩ := consumeVar_get?_live_back hnd hc hcarg w hgw1 hlw1
                exact Or.inr ⟨w, vw0, rfl, hgw0, hlw0⟩

/-! ## 2. Callee Entry Framing (`entryRcFrame_fap_ok`) -/

private theorem handlesRcSound_of_nonPersist_count_le {h1 h2 : List (BitVec 64)}
    {objs : List LcnfObj}
    (hle : ∀ y ∈ objs, 0 < y.rc.toInt → h2.count y.addr ≤ h1.count y.addr)
    (hs : HandlesRcSound h1 objs) : HandlesRcSound h2 objs :=
  ⟨hs.1, fun y hy hrc => Nat.le_trans (Nat.add_le_add_left (hle y hy hrc) _) (hs.2 y hy hrc)⟩

private theorem bindParams_nodup (ps : List LcParam) (ctx : RcCtx)
    (hnd : (ctx.vars.map RcVar.id).Nodup) :
    ((ctx.bindParams ps).vars.map RcVar.id).Nodup := by
  induction ps generalizing ctx with
  | nil => exact hnd
  | cons p ps ih =>
    simp only [RcCtx.bindParams, List.foldl_cons]; apply ih
    by_cases hb : p.borrow <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, RcCtx.bindBorrowed, RcCtx.bindOwned] <;>
      exact ctx.put_nodup hnd _

private theorem bindParams_sharedPreds (ps : List LcParam) (ctx : RcCtx) :
    (ctx.bindParams ps).sharedPreds = ctx.sharedPreds := by
  induction ps generalizing ctx with
  | nil => rfl
  | cons p ps ih =>
    simp only [RcCtx.bindParams, List.foldl_cons]; refine (ih _).trans ?_
    by_cases hb : p.borrow <;> simp [hb, RcCtx.bindBorrowed, RcCtx.bindOwned, RcCtx.put]

private theorem varHandles_eq_nil_of_not_live (envH : HValEnv) {v : RcVar}
    (hl : v.isLive = false) : varHandles envH v = [] := by
  unfold RcVar.isLive at hl
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero] at hl
  rcases hl with ⟨⟨⟨⟨hnr, hps⟩, hown⟩, _⟩, hrt⟩; unfold varHandles; simp [hnr, hps, hown, hrt]

private theorem entry_count_le_applyArgsHandles {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (_hclean : CleanVars rf.ctx)
    (ps : List LcParam) (as : List LcArg) (ws : List Word)
    (hla : as.length = ps.length) (hlw : ws.length = ps.length)
    (hws : rf.envH.evalArgsOwn as = some ws)
    (hmatch : argsMatchTys rf.ctx as (ps.map (·.ty)) = true)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true) :
    ∀ y ∈ σ.objs, 0 < y.rc.toInt →
      ((ps.zip ws).map (fun (p, w) => entryParamHandles p w)).flatten.count y.addr ≤
        (applyArgsHandles rf as (ps.map (·.borrow))).count y.addr := by
  induction ps generalizing as ws with
  | nil =>
    cases as <;> cases ws <;> first | (intro _ _ _; exact Nat.zero_le _) | cases hla | cases hlw
  | cons p ps ih =>
    cases as with
    | nil => cases hla
    | cons a as =>
      cases ws with
      | nil => cases hlw
      | cons w ws =>
        dsimp only [HValEnv.evalArgsOwn] at hws
        cases h1 : rf.envH.evalArgOwn a with
        | none => rw [h1] at hws; cases hws
        | some w' =>
          rw [h1] at hws
          cases h2 : rf.envH.evalArgsOwn as with
          | none => rw [h2] at hws; cases hws
          | some ws' =>
            rw [h2] at hws; cases hws
            have hstep : ∀ (bs : List Bool),
                applyArgsHandles rf (a :: as) (p.borrow :: bs) =
                  (if p.borrow then [] else match a with
                    | .erased => []
                    | .var z => consumeVarHandles rf z 1) ++ applyArgsHandles rf as bs :=
                fun bs => by
              by_cases hbr : p.borrow <;> cases a <;>
                simp only [applyArgsHandles, hbr, Bool.false_eq_true, ↓reduceIte,
                  List.nil_append] <;>
                rfl
            simp only [List.map_cons]
            rw [hstep (ps.map (·.borrow))]
            simp only [List.count_append]
            have hla' : as.length = ps.length := Nat.succ.inj hla
            have hlw' : ws.length = ps.length := Nat.succ.inj hlw
            have hm := hmatch
            dsimp only [argsMatchTys] at hm
            simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hm
            have hih := ih as ws hla' hlw' h2 (by
              dsimp only [argsMatchTys]
              simp only [List.length_map, hla', beq_self_eq_true, Bool.true_and, hm.2.2])
              (fun u hu => hlive u (List.mem_cons_of_mem _ hu))
            intro y hy hrc
            have hih_y := hih y hy hrc
            simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons, List.count_append]
            have hhead : (entryParamHandles p w).count y.addr ≤
                ((if p.borrow then [] else match a with
                  | .erased => []
                  | .var z => consumeVarHandles rf z 1)).count y.addr := by
              unfold entryParamHandles
              by_cases hbr : p.borrow = true
              · simp [hbr]
              · have hbrf : p.borrow = false := Bool.eq_false_iff.mpr hbr
                simp only [hbrf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
                by_cases hnr : p.ty.needsRc = true
                · simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rcases hlive a List.mem_cons_self with rfl | ⟨z, vz, rfl, hgz, hzl⟩
                  · dsimp only [HValEnv.evalArgOwn] at h1; cases h1
                    rw [show (Word.i64 1#64).toBV64? = some 1#64 from rfl]
                    dsimp only; rw [ite_eq_right (by decide)]; exact Nat.zero_le _
                  · obtain ⟨hzm, hzid⟩ := RcCtx.get?_mem hgz
                    obtain ⟨_, wz, _, hwz, _, hnonz⟩ := hinv.2.2.2.1 vz hzm hzl
                    rw [hzid] at hwz
                    have hw_eq : w = wz := by
                      dsimp only [HValEnv.evalArgOwn] at h1; rw [hwz] at h1; cases h1; rfl
                    subst hw_eq
                    have hns_p : p.ty.isScalar = false := lcTy_isScalar_false_of_needsRc hnr
                    have hmt := hm.2.1
                    dsimp only at hmt; rw [hgz] at hmt; dsimp only at hmt
                    have hns_z : ¬vz.ty.isScalar := by
                      simp only [Bool.and_eq_true, beq_iff_eq] at hmt
                      intro hs; rw [hs, hns_p] at hmt; simp at hmt
                    obtain ⟨bv, rfl, hno_z, hps_z, _, _⟩ := hnonz hns_z
                    dsimp only
                    unfold consumeVarHandles
                    rw [hgz, hwz]; dsimp only
                    rw [show (Word.i64 bv).toBV64? = some bv from rfl]; dsimp only
                    by_cases hev : (bv &&& 1#64 == 0#64) = true
                    · have heven : bv &&& 1#64 = 0#64 := beq_iff_eq.mp hev
                      simp only [hev, ↓reduceIte]
                      by_cases hzn : vz.noRc = true
                      · exact absurd heven (hno_z hzn)
                      · have hzn0 : vz.noRc = false := Bool.eq_false_iff.mpr hzn
                        by_cases hzp : vz.persistent = true
                        · obtain ⟨o, ho, hoa, hrc0⟩ := hps_z hzp heven
                          have hne : y.addr ≠ bv := fun heq => by
                            have hyeo := obj_eq_of_addr_nodup hinv.1.2 hy ho (heq.trans hoa.symm)
                            subst hyeo; simp [hrc0] at hrc
                          simp [hzn0, hzp, hne.symm]
                        · simp [hzn0, Bool.eq_false_iff.mpr hzp]
                    · simp [hev]
                · simp [Bool.eq_false_iff.mpr hnr]
            exact Nat.add_le_add hhead hih_y

private theorem applyArgs_get?_eq_of_not_mem {ctx : RcCtx}
    (hnd : (ctx.vars.map RcVar.id).Nodup) (_hc : CleanVars ctx)
    {as : List LcArg} {bs : List Bool} {ctx' : RcCtx}
    (ha : ctx.applyArgs as bs = .ok ctx')
    {z : Nat} {v0 : RcVar} (hgz : ctx.get? z = some v0)
    (hpar : v0.parent? = none) (hnot : as.all (· != .var z) = true) :
    ctx'.get? z = some v0 :=
  (applyArgs_preserve (P := fun c => (c.vars.map RcVar.id).Nodup ∧ c.get? z = some v0)
    (fun hmem ⟨hnd1, hgz1⟩ hcarg =>
      ⟨consumeVar_nodup hnd1 hcarg, consumeVar_get?_eq_of_ne hnd1 hcarg
        (fun h => by subst h; have := List.all_eq_true.mp hnot _ hmem; simp at this)
        hgz1 hpar⟩)
    ⟨hnd, hgz⟩ ha).2

private theorem applyArgs_get?_meta_back {ctx : RcCtx}
    (hnd : (ctx.vars.map RcVar.id).Nodup) (_hc : CleanVars ctx)
    {as : List LcArg} {bs : List Bool} {ctx' : RcCtx}
    (ha : ctx.applyArgs as bs = .ok ctx')
    (z : Nat) {w' : RcVar} (hgz' : ctx'.get? z = some w') :
    ∃ w, ctx.get? z = some w ∧ w.noRc = w'.noRc ∧ w.persistent = w'.persistent ∧
      w.ty = w'.ty ∧ w'.owned ≤ w.owned :=
  (applyArgs_preserve (P := fun c => (c.vars.map RcVar.id).Nodup ∧
      ∀ {w' : RcVar}, c.get? z = some w' →
        ∃ w, ctx.get? z = some w ∧ w.noRc = w'.noRc ∧ w.persistent = w'.persistent ∧
          w.ty = w'.ty ∧ w'.owned ≤ w.owned)
    (fun _ ⟨hnd1, hprev⟩ hcarg =>
      ⟨consumeVar_nodup hnd1 hcarg, fun hgw' => by
        obtain ⟨w1, hg1, hn1, hp1, ht1, ho1⟩ := consumeVar_get?_meta_back hnd1 hcarg z hgw'
        obtain ⟨w0, hg0, hn0, hp0, ht0, ho0⟩ := hprev hg1
        exact ⟨w0, hg0, hn0.trans hn1, hp0.trans hp1, ht0.trans ht1, Nat.le_trans ho1 ho0⟩⟩)
    ⟨hnd, fun hg => ⟨_, hg, rfl, rfl, rfl, Nat.le_refl _⟩⟩ ha).2 hgz'

private theorem backed_trans_roots {objs : List LcnfObj} (hnd : (objs.map LcnfObj.addr).Nodup)
    {handles : List (BitVec 64)} (hhs : HandlesRcSound handles objs)
    {r1 r2 : List (BitVec 64)}
    (hsub : ∀ r ∈ r1, (∃ o ∈ objs, o.addr = r ∧ o.rc ≠ 0#32) → Backed objs r2 r) :
    ∀ {a : BitVec 64}, Backed objs r1 a → Backed objs r2 a := by
  intro a hb
  rcases hb with hp | ⟨r, hr, hreach⟩
  · exact Or.inl hp
  · induction hreach with
    | refl h0 =>
      rcases h0 with ⟨o, ho, hoa, hrcne⟩
      rcases hsub _ hr ⟨o, ho, hoa, hrcne⟩ with ⟨o', ho', hoa', hrc0⟩ | ⟨r2, hr2, hrch⟩
      · have heq := obj_eq_of_addr_nodup hnd ho ho' (hoa.trans hoa'.symm)
        subst heq; exact absurd hrc0 hrcne
      · exact Or.inr ⟨r2, hr2, hrch⟩
    | step _ hstep hev hne ih =>
      rcases ih with ⟨op, hop, hoap, hrcp⟩ | ⟨r2, hr2, hrch2⟩
      · rcases hstep with ⟨ou, hou, hoau, hmem⟩
        have heq := obj_eq_of_addr_nodup hnd hop hou (hoap.trans hoau.symm)
        subst heq
        exact Or.inl (hhs.1 op hop hrcp _ hmem hev)
      · exact Or.inr ⟨r2, hr2, NonPersistReach.step hrch2 hstep hev hne⟩

private theorem list_eval_spec {α β : Type} (f : α → Option β) (g : List α → Option (List β))
    (h_nil : g [] = some [])
    (h_cons : ∀ a l, g (a :: l) = match f a with
      | none => none
      | some b => match g l with | none => none | some bs => some (b :: bs)) :
    ∀ {l : List α} {bs : List β}, g l = some bs →
      bs.length = l.length ∧
        ∀ (i : Nat) (hl : i < l.length) (hb : i < bs.length),
          f (l[i]'hl) = some (bs[i]'hb)
  | [], bs, h => by rw [h_nil] at h; cases h; exact ⟨rfl, fun _ hl => by cases hl⟩
  | u :: us, bs, hev => by
    rw [h_cons] at hev
    cases h1 : f u with
    | none => rw [h1] at hev; cases hev
    | some v =>
      rw [h1] at hev
      cases h2 : g us with
      | none => rw [h2] at hev; cases hev
      | some vs =>
        rw [h2] at hev; cases hev
        have ih := list_eval_spec f g h_nil h_cons h2
        refine ⟨by simp [ih.1], fun i hl hb => ?_⟩
        cases i with
        | zero => exact h1
        | succ k => exact ih.2 k (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hb)

private theorem evalArgs_spec {envP : PValEnv} {l : List LcArg} :
    ∀ {pvs : List PVal}, envP.evalArgs l = some pvs →
      pvs.length = l.length ∧
        ∀ (i : Nat) (hl : i < l.length) (hp : i < pvs.length),
          envP.evalArg (l[i]'hl) = some (pvs[i]'hp) :=
  list_eval_spec envP.evalArg envP.evalArgs rfl (fun a l => by
    dsimp only [PValEnv.evalArgs]; cases envP.evalArg a <;> cases envP.evalArgs l <;> rfl)

private theorem evalArgsOwn_spec {envH : HValEnv} {l : List LcArg} :
    ∀ {ws : List Word}, envH.evalArgsOwn l = some ws →
      ws.length = l.length ∧
        ∀ (i : Nat) (hl : i < l.length) (hw : i < ws.length),
          envH.evalArgOwn (l[i]'hl) = some (ws[i]'hw) :=
  list_eval_spec envH.evalArgOwn envH.evalArgsOwn rfl (fun a l => by
    dsimp only [HValEnv.evalArgsOwn]; cases envH.evalArgOwn a <;> cases envH.evalArgsOwn l <;> rfl)

private theorem liveVar_backed {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (hhih_loc : HandlesInHeap (localHandles rf.ctx rf.envH) σ.objs)
    {u : RcVar} (hum : u ∈ rf.ctx.vars) (hul : u.isLive = true) {bv : BitVec 64}
    (hns_u : ¬u.ty.isScalar) (hw_u : rf.envH u.id = some (u.ty, Word.i64 bv))
    (hev_u : bv &&& 1#64 = 0#64) :
    Backed σ.objs (frameHandles rf) bv := by
  obtain ⟨_, wu, _, hwu, _, hnon_u⟩ := hinv.2.2.2.1 u hum hul
  rw [hw_u] at hwu; cases hwu
  obtain ⟨bv', hweq, hno_u, hps_u, _, hbr_u⟩ := hnon_u hns_u; cases hweq
  have hcv_u := hclean u hum
  by_cases hun : u.noRc = true
  · exact absurd hev_u (hno_u hun)
  · have hun0 : u.noRc = false := Bool.eq_false_iff.mpr hun
    by_cases hup : u.persistent = true
    · exact Or.inl (hps_u hup hev_u)
    · have hup0 : u.persistent = false := Bool.eq_false_iff.mpr hup
      by_cases hub : u.borrowed = true
      · exact (hbr_u hun0 hup0 hub hev_u).1
      · have hub0 : u.borrowed = false := Bool.eq_false_iff.mpr hub
        have hu_own : 0 < u.owned := by
          have := hul; simp [RcVar.isLive, hun0, hup0, hub0, hcv_u.2.2.2.2] at this; exact this
        have hmem : bv ∈ localHandles rf.ctx rf.envH :=
          localHandles_mem_of_owned hum hun0 hup0 hcv_u.2.2.2.2 hu_own hw_u hev_u
        obtain ⟨o, ho, hoa⟩ := hhih_loc bv hmem
        by_cases hrc0 : o.rc = 0#32
        · exact Or.inl ⟨o, ho, hoa, hrc0⟩
        · exact Or.inr ⟨bv, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hmem))),
            NonPersistReach.refl ⟨o, ho, hoa, hrc0⟩⟩

private theorem entryRcFrame_arg_inv {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (d : LcDecl) {as : List LcArg} {ctx' : RcCtx}
    (ha : rf.ctx.applyArgs as (d.params.map (·.borrow)) = .ok ctx')
    (hmatch : argsMatchTys rf.ctx as (d.params.map (·.ty)) = true)
    (hsurv : argsBorrowSurvive ctx' as (d.params.map (·.borrow)) = true)
    {pvs : List PVal} {ws : List Word}
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws)
    (hla : as.length = d.params.length) (hlw : ws.length = d.params.length)
    (hpv : pvs.length = d.params.length)
    (hinv_after : RcInv rt { rf with ctx := ctx' } σ) (hclean_after : CleanVars ctx')
    (hhih_loc : HandlesInHeap (localHandles ctx' rf.envH) σ.objs)
    (hlive_all : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧
      v.isLive = true)
    {calleeExtH : List (BitVec 64)}
    (hsub_loc : ∀ a, a ∈ frameHandles { rf with ctx := ctx' } → a ∈ calleeExtH ++ rf.ghostH)
    (i : Nat) (hi : i < d.params.length) :
    let p := d.params[i]
    ValRep p.ty (pvs[i]'(by omega)) (ws[i]'(by omega)) σ.objs ∧
    (¬p.ty.isScalar → ∃ bv, ws[i]'(by omega) = Word.i64 bv ∧
      (p.ty.needsRc = false → (bv &&& 1#64) ≠ 0#64) ∧
      (p.borrow = true → (bv &&& 1#64) = 0#64 →
        Backed σ.objs (calleeExtH ++ rf.ghostH) bv)) := by
  have hia : i < as.length := by omega
  have hap : (as[i]'hia, d.params[i].ty) ∈ as.zip (d.params.map (·.ty)) := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨hia, hi⟩, by simp⟩
  have hm1 := hmatch; dsimp only [argsMatchTys] at hm1
  simp only [Bool.and_eq_true, List.all_eq_true] at hm1
  have hmt := hm1.2 _ hap
  have h_evp := (evalArgs_spec hpvs).2 i hia (by omega)
  have h_evh := (evalArgsOwn_spec hws).2 i hia (by omega)
  have ham : as[i]'hia ∈ as := List.getElem_mem hia
  rcases hlive_all (as[i]'hia) ham with ha_er | ⟨z, vz, ha_z, hgz, hlz⟩
  · rw [ha_er] at h_evp h_evh hmt; dsimp only at h_evp h_evh hmt
    have hpv_eq : pvs[i]'(by omega) = .erased := by simpa [PValEnv.evalArg] using h_evp.symm
    have hw_eq : ws[i]'(by omega) = Word.i64 1#64 := by
      simpa [HValEnv.evalArgOwn] using h_evh.symm
    rw [hpv_eq, hw_eq]
    have hns_p : (d.params[i].ty).isScalar = false := by
      cases h : (d.params[i].ty).isScalar <;> simp_all
    have hno_o : d.params[i].ty ≠ .object := fun h => by rw [h] at hmt; revert hmt; decide
    have hno_t : d.params[i].ty ≠ .tagged := fun h => by rw [h] at hmt; revert hmt; decide
    refine ⟨?_, fun _ => ⟨1#64, rfl, fun _ => by decide, fun _ h => by cases h⟩⟩
    unfold ValRep; rw [hns_p, ite_eq_right Bool.false_ne_true]
    exact ⟨1#64, rfl, rfl, fun h => absurd h hno_o, fun h => absurd h hno_t⟩
  · rw [ha_z] at hmt; dsimp only at hmt; rw [hgz] at hmt; dsimp only at hmt
    rw [ha_z] at h_evp h_evh
    have hzm := (RcCtx.get?_mem hgz).1
    have hzid := (RcCtx.get?_mem hgz).2
    obtain ⟨pvz, wz, hpvz, hwz, hrepz, hnonz⟩ := hinv.2.2.2.1 vz hzm hlz
    rw [hzid] at hpvz hwz
    have hpv_eq : pvs[i]'(by omega) = pvz := by
      simpa [PValEnv.evalArg, hpvz] using h_evp.symm
    have hw_eq : ws[i]'(by omega) = wz := by
      simpa [HValEnv.evalArgOwn, hwz] using h_evh.symm
    rw [hpv_eq, hw_eq]
    have ⟨hmt1, hmt2⟩ := Bool.and_eq_true _ _ |>.mp hmt
    simp only [Bool.and_eq_true, beq_iff_eq] at hmt1
    have hcast : ValRep d.params[i].ty pvz wz σ.objs :=
      valRep_cast hrepz hmt1.1.1.1 hmt1.1.1.2
        (of_decide_eq_true hmt1.1.2) (of_decide_eq_true hmt1.2)
    refine ⟨hcast, fun hns_p => ?_⟩
    have hns_z : ¬vz.ty.isScalar := fun h => by
      rw [h] at hmt1; exact absurd hmt1.1.1.1.symm (by simp [hns_p])
    obtain ⟨bv, hweq, hno_z, _, _, _⟩ := hnonz hns_z
    refine ⟨bv, hweq, fun hnr => ?_, fun hbr heven => ?_⟩
    · cases hpt : d.params[i].ty with
      | tagged =>
        rw [hpt] at hcast; unfold ValRep at hcast
        rw [show LcTy.tagged.isScalar = false from rfl] at hcast
        rw [ite_eq_right Bool.false_ne_true] at hcast
        rcases hcast with ⟨bv', hw', _, _, ht'⟩
        rw [hweq] at hw'; cases hw'; exact ht' rfl
      | erased | void =>
        rw [hpt] at hmt2
        simp only [LcTy.isScalar, LcTy.needsRc, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true] at hmt2
        rcases hmt2 with hvzt | hvzn
        · have hvzt' : vz.ty = .tagged := by
            cases h : vz.ty <;> rw [h] at hvzt <;>
              first | rfl | exact absurd hvzt (by decide)
          rw [hvzt'] at hrepz; unfold ValRep at hrepz
          rw [show LcTy.tagged.isScalar = false from rfl] at hrepz
          rw [ite_eq_right Bool.false_ne_true] at hrepz
          rcases hrepz with ⟨bv', hw', _, _, ht'⟩
          rw [hweq] at hw'; cases hw'; exact ht' rfl
        · exact hno_z hvzn
      | _ => simp [hpt, LcTy.isScalar, LcTy.needsRc] at hnr hns_p
    · have hbr_zip : (as[i]'hia, d.params[i].borrow) ∈ as.zip (d.params.map (·.borrow)) := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨hia, hi⟩,
          by simp [hbr]⟩
      have hs1 := hsurv; simp only [argsBorrowSurvive, List.all_eq_true] at hs1
      have hsz := hs1 _ hbr_zip
      rw [ha_z, hbr] at hsz; dsimp only at hsz
      cases hgz' : ctx'.get? z with
      | none => simp [hgz'] at hsz
      | some vz' =>
        rw [hgz'] at hsz; dsimp only at hsz
        have hzm' := (RcCtx.get?_mem hgz').1
        have hzid' := (RcCtx.get?_mem hgz').2
        have hns_z' : ¬vz'.ty.isScalar := fun h => by
          obtain ⟨vz0, hgz0, _, _, _, hty0, _, _, _⟩ :=
            applyArgs_get?_live_back hinv.2.1 hclean ha z hgz' hsz
          rw [hgz] at hgz0; cases hgz0
          exact hns_z (hty0 ▸ h)
        obtain ⟨_, wz', _, hwz', _, _⟩ := hinv_after.2.2.2.1 vz' hzm' hsz
        have hw_eq' : wz' = wz := (Prod.mk.inj (Option.some.inj (hwz'.symm.trans (hzid' ▸ hwz)))).2
        exact backed_mono_roots hsub_loc (liveVar_backed hinv_after hclean_after hhih_loc
          hzm' hsz hns_z' (by rw [hwz', hw_eq', hweq]) heven)

public theorem entryRcFrame_fap_ok {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (d : LcDecl) (hndP : (d.params.map (·.id)).Nodup)
    {as : List LcArg} {ctx' : RcCtx}
    (ha : rf.ctx.applyArgs as (d.params.map (·.borrow)) = .ok ctx')
    (hmatch : argsMatchTys rf.ctx as (d.params.map (·.ty)) = true)
    (hsh : argsNoSharedTarget rf.ctx as (d.params.map (·.borrow)) = true)
    (hsurv : argsBorrowSurvive ctx' as (d.params.map (·.borrow)) = true)
    {pvs : List PVal} {ws : List Word}
    (hpvs : rf.envP.evalArgs as = some pvs) (hws : rf.envH.evalArgsOwn as = some ws) :
    let calleeExtH := localHandles ctx' rf.envH ++ rf.extH
    let calleeRf := entryRcFrame d pvs ws calleeExtH rf.ghostH
    pvs.length = d.params.length ∧ ws.length = d.params.length ∧
    RcInv rt calleeRf σ ∧ CleanVars calleeRf.ctx ∧ ParentsOwned calleeRf.ctx ∧
    HandlesInHeap (calleeExtH ++ rf.ghostH) σ.objs ∧
    RcInv rt { rf with ctx := ctx' } σ ∧ CleanVars ctx' ∧ ParentsOwned ctx' := by
  have ⟨hperm_loc, hinv_after, hclean_after, hpo_after⟩ :=
    rcInv_applyArgs_step hinv hclean hpo ha hsh
  have hlen_a : as.length = d.params.length := by
    have hm := hmatch; dsimp only [argsMatchTys] at hm
    rw [Bool.and_eq_true, beq_iff_eq] at hm; simpa using hm.1
  have hlen_pvs : pvs.length = d.params.length := (evalArgs_spec hpvs).1.trans hlen_a
  have hlen_ws : ws.length = d.params.length := (evalArgsOwn_spec hws).1.trans hlen_a
  let calleeExtH := localHandles ctx' rf.envH ++ rf.extH
  let calleeRf := entryRcFrame d pvs ws calleeExtH rf.ghostH
  have hhih_loc := handlesInHeap_localHandles hinv_after hclean_after
  have hhih_callee : HandlesInHeap (calleeExtH ++ rf.ghostH) σ.objs := by
    intro a ha'
    rcases List.mem_append.mp ha' with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hhih_loc a h1a
      · exact hhih a (List.mem_append.mpr (Or.inl h1b))
    · exact hhih a (List.mem_append.mpr (Or.inr h2))
  have hlive_all := applyArgs_var_live hinv.2.1 hclean ha
  have hsub_loc : ∀ a, a ∈ frameHandles { rf with ctx := ctx' } → a ∈ calleeExtH ++ rf.ghostH := by
    intro a hm; dsimp only [frameHandles, calleeExtH] at hm ⊢
    rcases List.mem_append.mp hm with h1 | h2
    · exact List.mem_append.mpr (Or.inl h1)
    · exact List.mem_append.mpr (Or.inr h2)
  have harg_inv := entryRcFrame_arg_inv hinv hclean d ha hmatch hsurv hpvs hws hlen_a hlen_ws
    hlen_pvs hinv_after hclean_after hhih_loc hlive_all hsub_loc
  have hbm := bindParams_bindAll_mem_iff d.params pvs ws hlen_pvs hlen_ws hndP ({} : RcCtx)
    PValEnv.empty HValEnv.empty (by simp) (fun u hu => by cases hu)
  have hclean_callee : CleanVars calleeRf.ctx := fun v hv => by
    rcases hbm v hv with ⟨hc, _⟩ | ⟨i, _, rfl, _, _⟩
    · cases hc
    · exact cleanVar_paramRcVar d.params[i]
  have hpo_callee : ParentsOwned calleeRf.ctx := fun v hv p hp => by
    rcases hbm v hv with ⟨hc, _⟩ | ⟨i, _, rfl, _, _⟩
    · cases hc
    · by_cases hb : d.params[i].borrow <;> simp [hb, paramRcVar] at hp
  have hnd_callee : (calleeRf.ctx.vars.map RcVar.id).Nodup :=
    bindParams_nodup d.params ({} : RcCtx) (by simp)
  have hloc_perm := localHandles_bindParams_perm d.params ws hlen_ws hndP ({} : RcCtx)
    HValEnv.empty (by simp) (fun u hu => by cases hu)
  have hloc_empty : localHandles ({} : RcCtx) HValEnv.empty = [] := rfl
  rw [hloc_empty, List.nil_append] at hloc_perm
  have hcnt_le := entry_count_le_applyArgsHandles hinv hclean d.params as ws
    hlen_a hlen_ws hws hmatch hlive_all
  have hhs_callee : HandlesRcSound (frameHandles calleeRf) σ.objs := by
    have hperm_rf : (frameHandles rf).Perm (applyArgsHandles rf as (d.params.map (·.borrow)) ++
        (calleeExtH ++ rf.ghostH)) := List.perm_iff_count.mpr fun a => by
      have hpc := hperm_loc.count_eq a
      simp only [frameHandles, calleeExtH, List.count_append] at hpc ⊢; omega
    have hperm_c : (frameHandles calleeRf).Perm
        (((d.params.zip ws).map (fun (p, w) => entryParamHandles p w)).flatten ++
          (calleeExtH ++ rf.ghostH)) := List.perm_iff_count.mpr fun a => by
      have hpc := hloc_perm.count_eq a
      dsimp only [frameHandles, calleeRf, entryRcFrame, calleeExtH] at hpc ⊢
      simp only [List.count_append] at hpc ⊢; omega
    have hhs_mid := handlesRcSound_of_perm hperm_rf hinv.2.2.1
    exact handlesRcSound_of_perm hperm_c.symm
      (handlesRcSound_of_nonPersist_count_le (fun y hy hrc => by
        simp only [List.count_append]; exact Nat.add_le_add_right (hcnt_le y hy hrc) _) hhs_mid)
  have hvar_callee : ∀ v ∈ calleeRf.ctx.vars, VarInv v calleeRf σ.objs := by
    intro v hv hl
    rcases hbm v hv with ⟨hc, _⟩ | ⟨i, hi, rfl, hep, heh⟩
    · cases hc
    · obtain ⟨hvr, hnon⟩ := harg_inv i hi
      have hvp : (paramRcVar d.params[i]).ty = d.params[i].ty ∧
          (paramRcVar d.params[i]).noRc = !d.params[i].ty.needsRc ∧
          (paramRcVar d.params[i]).persistent = false ∧
          (paramRcVar d.params[i]).excl = false ∧
          ((paramRcVar d.params[i]).borrowed = true → d.params[i].borrow = true) ∧
          (paramRcVar d.params[i]).parent? = none := by
        by_cases hb : d.params[i].borrow <;> simp [hb, paramRcVar]
      refine ⟨pvs[i]'(by omega), ws[i]'(by omega), hep, ?_, hvp.1 ▸ hvr, fun hns => ?_⟩
      · dsimp only [calleeRf, entryRcFrame] at heh ⊢; rw [hvp.1]; exact heh
      · obtain ⟨bv, hweq, hnr, hbr_back⟩ := hnon (hvp.1 ▸ hns)
        refine ⟨bv, hweq, fun hno => hnr (by simpa [hvp.2.1] using hno),
          fun hps => absurd hps (by simp [hvp.2.2.1]),
          fun hex => absurd hex (by simp [hvp.2.2.2.1]), fun _ _ hbr hev => ?_⟩
        have hb_ext := hbr_back (hvp.2.2.2.2.1 hbr) hev
        refine ⟨backed_mono_roots (fun r hr => ?_) hb_ext, ?_⟩
        · dsimp only [frameHandles, calleeRf, entryRcFrame, calleeExtH]
          rcases List.mem_append.mp hr with h1 | h2
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
          · exact List.mem_append.mpr (Or.inr h2)
        · dsimp only [calleeRf, entryRcFrame, frameHandles]; rw [hvp.2.2.2.2.2]; exact hb_ext
  have hsh_callee : SharedPredInv calleeRf σ.objs := fun p hp => by
    dsimp only [calleeRf, entryRcFrame] at hp; rw [bindParams_sharedPreds] at hp; cases hp
  exact ⟨hlen_pvs, hlen_ws, ⟨hinv.1, hnd_callee, hhs_callee, hvar_callee, hsh_callee⟩,
    hclean_callee, hpo_callee, hhih_callee, hinv_after, hclean_after, hpo_after⟩

private abbrev ownedRcVar (x : Nat) (ty : LcTy) : RcVar :=
  { id := x, ty := ty, noRc := !ty.needsRc, persistent := false,
    owned := if !ty.needsRc then 0 else 1, borrowed := false, parent? := none,
    excl := false, resetTok := false }

private abbrev callExt (rf : RcFrame) (ctx' : RcCtx) : List (BitVec 64) :=
  (localHandles ctx' rf.envH ++ rf.extH) ++ rf.ghostH

private abbrev callPostFrame (rf : RcFrame) (ctx' : RcCtx) (x : Nat) (ty : LcTy)
    (pv : PVal) (rw : Word) : RcFrame :=
  { ctx := ctx'.bindOwned x ty, envP := rf.envP.set x pv,
    envH := rf.envH.set x ty rw, extH := rf.extH, ghostH := rf.ghostH }

private abbrev TyCompat (ty rty : LcTy) : Prop :=
  ty.isScalar = rty.isScalar ∧ ty.width = rty.width ∧
    (ty.needsRc = rty.needsRc ∨ (ty = .tobject ∧ rty = .tagged)) ∧
    (ty = .object → rty = .object) ∧ (ty = .tagged → rty = .tagged)

private abbrev ExclGuard (rf : RcFrame) (ctx' : RcCtx) (as : List LcArg) : Prop :=
  ∀ u ∈ ctx'.vars, u.excl = true → ∀ a ∈ as, match a with
    | .erased => True
    | .var z => match rf.ctx.get? z with
      | some vz => vz.parent? ≠ some u.id ∧ ¬(vz.ty.isScalar = true ∧ vz.ty.width = 64)
      | none => True

private theorem bindOwned_eq_put (ctx : RcCtx) (x : Nat) (ty : LcTy) :
    ctx.bindOwned x ty = ctx.put (ownedRcVar x ty) := by
  cases hn : ty.needsRc <;> simp [RcCtx.bindOwned, ownedRcVar, hn]

private theorem rcInv_after_call_sharedPredInv {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    {x : Nat} {ty : LcTy} {as : List LcArg} {borrows : List Bool} {ctx' : RcCtx}
    {pv : PVal} {rw : Word} {ws nsWs : List Word}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (ha : rf.ctx.applyArgs as borrows = .ok ctx')
    (hsh : argsNoSharedTarget rf.ctx as borrows = true)
    (hnoexcl : argsNoExclBorrow rf.ctx as borrows = true)
    (hsh_call : ∀ p ∈ rf.ctx.sharedPreds,
      match rf.ctx.get? p.1, rf.ctx.get? p.2 with
      | some vb, some vt =>
        !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 ||
          (vt.excl && as.all (· != .var p.2))
      | _, _ => true)
    (hguard : ExclGuard rf ctx' as)
    (hws : rf.envH.evalArgsOwn as = some ws) (hns_sub : ∀ w, w ∈ nsWs → w ∈ ws)
    (hcall : CallPreserve nsWs (callExt rf ctx') σ σ')
    (hinv' : RcInv rt { rf with ctx := ctx' } σ) (hfr' : binderFreshOwned ctx' x = true)
    (hlive_all : ∀ a ∈ as,
      a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hnd_post : ((ctx'.bindOwned x ty).vars.map RcVar.id).Nodup)
    (hhs_post : HandlesRcSound (frameHandles (callPostFrame rf ctx' x ty pv rw)) σ'.objs) :
    SharedPredInv (callPostFrame rf ctx' x ty pv rw) σ'.objs := by
  let ext := callExt rf ctx'
  let rf_post := callPostFrame rf ctx' x ty pv rw
  intro p hp vb vt hgb hgt hbl htn htp
  dsimp only [rf_post, callPostFrame] at hp hgb hgt
  rw [bindOwned_eq_put] at hp hgb hgt
  have hp_ctx' : p ∈ ctx'.sharedPreds := by simpa [RcCtx.put] using hp
  have hfr_p : p.1 ≠ x ∧ p.2 ≠ x := by
    have hf := hfr'
    simp only [binderFreshOwned, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hf
    exact hf.1.2 p hp_ctx'
  have hgb' : ctx'.get? p.1 = some vb := by
    simpa [RcCtx.put_get? hinv'.2.1, ownedRcVar, beq_false_of_ne hfr_p.1] using hgb
  have hgt' : ctx'.get? p.2 = some vt := by
    simpa [RcCtx.put_get? hinv'.2.1, ownedRcVar, beq_false_of_ne hfr_p.2] using hgt
  have hps_0 := applyArgs_sharedPreds_sub ha p hp_ctx'
  obtain ⟨vb0, hgb0, hb0l, _⟩ := applyArgs_get?_live_back hinv.2.1 hclean ha p.1 hgb' hbl
  obtain ⟨vt0, hgt0, htn0, htp0, hty0, hown_le⟩ :=
    applyArgs_get?_meta_back hinv.2.1 hclean ha p.2 hgt'
  have hsp0 := hinv.2.2.2.2 p hps_0 vb0 vt0 hgb0 hgt0 hb0l (htn0 ▸ htn) (htp0 ▸ htp)
  have henvP1 : rf_post.envP p.1 = rf.envP p.1 := by simp [rf_post, PValEnv.set, hfr_p.1]
  have henvH2 : rf_post.envH p.2 = rf.envH p.2 := by simp [rf_post, HValEnv.set, hfr_p.2]
  rw [henvP1, henvH2, ← hty0]
  by_cases hown0 : vt.owned = 0
  · refine ⟨fun htag => ?_, fun _ hlt => by omega⟩
    obtain ⟨bv, hbvH, hevbv, _⟩ := hsp0.1 htag
    exact ⟨bv, hbvH, hevbv, fun hlt => by omega⟩
  · have hown_pos : 0 < vt.owned := Nat.pos_of_ne_zero hown0
    have hown0_pos : 0 < vt0.owned := Nat.lt_of_lt_of_le hown_pos hown_le
    have hcall_p := hsh_call p hps_0
    rw [hgb0, hgt0] at hcall_p; dsimp only at hcall_p
    have hvte : vt0.excl = true ∧ as.all (· != .var p.2) = true := by
      have hown0_ne : (vt0.owned == 0) = false := beq_false_of_ne (Nat.ne_of_gt hown0_pos)
      simp only [hb0l, Bool.not_true, htn0 ▸ htn, htp0 ▸ htp, hown0_ne, Bool.false_or,
        Bool.and_eq_true] at hcall_p
      exact hcall_p
    have hcv_t0 := hclean vt0 (RcCtx.get?_mem hgt0).1
    have ht0_nb : vt0.borrowed = false := by cases hb : vt0.borrowed <;> simp_all [CleanVar]
    have hgt'_0 := applyArgs_get?_eq_of_not_mem hinv.2.1 hclean ha hgt0
      (hcv_t0.2.2.2.1 ht0_nb) hvte.2
    rw [hgt'] at hgt'_0; cases hgt'_0
    have htl : vt.isLive = true := by simp [RcVar.isLive, hown_pos]
    have hvt_ns : ¬vt.ty.isScalar := fun hs => by
      have := hcv_t0.1.2 hs; rw [this] at htn; cases htn
    obtain ⟨_, wt0, _, hwt0, _, hnon_t0⟩ := hinv.2.2.2.1 vt (RcCtx.get?_mem hgt0).1 htl
    obtain ⟨bvt, hweq_t, _, _, hex_t0, _⟩ := hnon_t0 hvt_ns
    obtain ⟨_, _, hvt_own1, hvt_obj⟩ := hex_t0 hvte.1
    refine ⟨fun htag => ?_, fun htag hlt => ?_⟩
    · obtain ⟨bv, hbvH, hevbv, hpre_0⟩ := hsp0.1 htag
      have hpid0 := (RcCtx.get?_mem hgt0).2
      have hweq_b : bv = bvt := by
        have := hwt0.symm.trans (hpid0 ▸ hbvH); rw [hweq_t] at this; cases this; rfl
      subst hweq_b
      obtain ⟨hnp0_cnt0, o_t, hot, hoat, hrct⟩ := hpre_0 hown_pos
      have hrct1 : o_t.rc = 1#32 := by rw [← hvt_own1, ← hrct]; bv_omega
      have hwft := hinv.1.1.2.1 o_t hot
      have hdisj := applyArgs_eval_excl_disjoint hinv hclean hpo ha hsh hnoexcl hlive_all
        (RcCtx.get?_mem hgt').1 htl hvte.1 (hguard vt (RcCtx.get?_mem hgt').1 hvte.1)
        hws (hpid0 ▸ hbvH) hot hwft hoat hrct1
      have hmem_loc : bv ∈ localHandles ctx' rf.envH :=
        localHandles_mem_of_owned (RcCtx.get?_mem hgt').1 htn htp hcv_t0.2.2.2.2
          (by omega) (hpid0 ▸ hbvH) hevbv
      have hext_mem : o_t.addr ∈ ext :=
        List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (hoat ▸ hmem_loc))))
      obtain ⟨o', ho', hdeq, hrc'⟩ := hcall.2 o_t hot hwft hext_mem hrct1
        (by rw [hoat]; omega) (fun w hw heq => hdisj w (hns_sub w hw) (hoat ▸ heq))
      refine ⟨bv, hbvH, hevbv, fun _ =>
        ⟨?_, o', ho', hdeq.1.trans hoat, by rw [hrc', hvt_own1]; rfl⟩⟩
      have hvt_post : vt ∈ rf_post.ctx.vars := by
        dsimp only [rf_post, callPostFrame]; rw [bindOwned_eq_put]
        exact (RcCtx.put_mem_iff hinv'.2.1).mpr (Or.inr ⟨(RcCtx.get?_mem hgt').1,
          by rw [(RcCtx.get?_mem hgt').2]; exact hfr_p.2⟩)
      have hsplit := localHandles_perm_filter hnd_post rf_post.envH vt hvt_post
      have hperm_s : (frameHandles rf_post).Perm (varHandles rf_post.envH vt ++
          (localHandlesExcept rf_post.ctx rf_post.envH p.2 ++ rf.extH ++ rf.ghostH)) := by
        unfold frameHandles; rw [← (RcCtx.get?_mem hgt).2]
        exact List.perm_iff_count.mpr fun a => by
          have hpc := hsplit.count_eq a
          simp only [rf_post, List.count_append] at hpc ⊢; omega
      have hs := (handlesRcSound_of_perm hperm_s hhs_post).2 o' ho' (by rw [hrc']; decide)
      have hcnt_pos : 1 ≤ (varHandles rf_post.envH vt).count bv :=
        List.count_pos_iff.mpr (varHandles_mem_of_owned_eq htn htp hcv_t0.2.2.2.2 (by omega)
          (by rw [(RcCtx.get?_mem hgt).2, henvH2]; exact hbvH) hevbv)
      rw [List.count_append, hdeq.1.trans hoat, hrc'] at hs
      simp only [BitVec.toNat_ofNat] at hs
      dsimp only [rf_post] at hs hcnt_pos ⊢; omega
    · obtain ⟨bv, hbvH, hevbv, o, ho, hoa, hrc_or⟩ := hsp0.2 htag hown0_pos
      have hpid0 := (RcCtx.get?_mem hgt0).2
      have hweq_b : bv = bvt := by
        have := hwt0.symm.trans (hpid0 ▸ hbvH); rw [hweq_t] at this; cases this; rfl
      subst hweq_b
      obtain ⟨o_u, hou, hoau, hrcu1⟩ := hvt_obj hevbv
      have heq := obj_eq_of_addr_nodup hinv.1.2 ho hou (hoa.trans hoau.symm)
      subst heq; rw [hrcu1, hvt_own1] at hrc_or
      rcases hrc_or with h0 | hlt1 <;> exact absurd (by assumption) (by decide)

private theorem rcInv_after_call_hhs {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    {x : Nat} {ty rty : LcTy} {ctx' : RcCtx} {pv : PVal} {rw : Word}
    (hty : TyCompat ty rty) (hinv' : RcInv rt { rf with ctx := ctx' } σ)
    (hfr' : binderFreshOwned ctx' x = true)
    (hret_odd : ¬rty.isScalar → ¬rty.needsRc → ∃ bv, rw = Word.i64 bv ∧ (bv &&& 1#64) ≠ 0#64)
    (hhs_ret : HandlesRcSound (retHandles rty rw ++ (localHandles ctx' rf.envH ++ rf.extH) ++
      rf.ghostH) σ'.objs) :
    (frameHandles (callPostFrame rf ctx' x ty pv rw)).Perm
      (varHandles (rf.envH.set x ty rw) (ownedRcVar x ty) ++ callExt rf ctx') ∧
    HandlesRcSound (retHandles rty rw ++ callExt rf ctx') σ'.objs ∧
    HandlesRcSound (frameHandles (callPostFrame rf ctx' x ty pv rw)) σ'.objs := by
  let vx := ownedRcVar x ty
  let ext := callExt rf ctx'
  let rf_post := callPostFrame rf ctx' x ty pv rw
  have hcongr_ex : localHandles ctx' (rf.envH.set x ty rw) = localHandles ctx' rf.envH := by
    refine localHandles_congr_var_env x (fun y hy => by simp [HValEnv.set, hy]) ?_
    intro v hv hvid
    have hgf : ctx'.get? x = some v := hvid ▸ (RcCtx.mem_get?_iff hinv'.2.1).mpr hv
    have hnl : v.isLive = false := by
      have hf := hfr'; simp only [binderFreshOwned, Bool.and_eq_true, hgf] at hf
      cases hl : v.isLive <;> simp_all
    rw [varHandles_eq_nil_of_not_live _ hnl, varHandles_eq_nil_of_not_live _ hnl]
  have hloc_ex_perm : (localHandlesExcept ctx' (rf.envH.set x ty rw) x).Perm
      (localHandles ctx' rf.envH) :=
    hcongr_ex ▸ localHandlesExcept_fresh_perm hinv'.2.1 hfr'
  have hput_perm : (localHandles rf_post.ctx rf_post.envH).Perm
      (varHandles (rf.envH.set x ty rw) vx ++ localHandles ctx' rf.envH) := by
    dsimp only [rf_post, callPostFrame]; rw [bindOwned_eq_put]
    exact (localHandles_put_perm hinv'.2.1 (rf.envH.set x ty rw) vx).trans
      (List.Perm.append_left _ hloc_ex_perm)
  have hvx_le_ret : ∀ a : BitVec 64,
      (varHandles (rf.envH.set x ty rw) vx).count a ≤ (retHandles rty rw).count a := by
    intro a
    by_cases hnr : ty.needsRc = true
    · have hvh : varHandles (rf.envH.set x ty rw) vx = match rw.toBV64? with
          | some bv => if (bv &&& 1#64 == 0#64) = true then [bv] else [] | none => [] :=
        owned_varHandles_eq (rf.envH.set x ty rw) vx (by simp [vx, hnr]) rfl rfl
          (by simp [vx, hnr]) (by simp [vx, HValEnv.set])
      rw [hvh]
      have hty_ns : ty.isScalar = false := lcTy_isScalar_false_of_needsRc hnr
      have hrty_ns : rty.isScalar = false := by rw [← hty.1, hty_ns]
      rcases hty.2.2.1 with heq | ⟨rfl, rfl⟩
      · have hrnr : rty.needsRc = true := by rw [← heq, hnr]
        have hret : retHandles rty rw = match rw.toBV64? with
            | some bv => if (bv &&& 1#64 == 0#64) = true then [bv] else [] | none => [] := by
          unfold retHandles; simp only [hrnr, hrty_ns]; cases rw.toBV64? <;> rfl
        rw [hret]
        cases rw.toBV64? with
        | none => exact Nat.le_refl _
        | some bv => by_cases h : bv &&& 1#64 = 0#64 <;> simp [h]
      · obtain ⟨bv, hweq, hodd⟩ := hret_odd (by decide) (by decide)
        rw [hweq, show (Word.i64 bv).toBV64? = some bv from rfl]; dsimp only
        rw [ite_eq_right (fun he => absurd (beq_iff_eq.mp he) hodd)]; exact Nat.zero_le _
    · have hnrf : ty.needsRc = false := Bool.eq_false_iff.mpr hnr
      unfold varHandles; simp [vx, hnrf]
  have hperm_post : (frameHandles rf_post).Perm (varHandles (rf.envH.set x ty rw) vx ++ ext) :=
    List.perm_iff_count.mpr fun a => by
      have hpc := hput_perm.count_eq a
      simp only [frameHandles, rf_post, ext, List.count_append] at hpc ⊢; omega
  have hhs_ret' : HandlesRcSound (retHandles rty rw ++ ext) σ'.objs :=
    handlesRcSound_of_perm (List.perm_iff_count.mpr fun a => by
      simp only [ext, callExt, List.count_append]; omega) hhs_ret
  exact ⟨hperm_post, hhs_ret',
    handlesRcSound_of_perm hperm_post.symm (handlesRcSound_of_count_le (fun a => by
      simp only [List.count_append]; exact Nat.add_le_add_right (hvx_le_ret a) _) hhs_ret')⟩

private theorem rcInv_after_call_ctx'_backed {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    {ctx' : RcCtx} (hinv' : RcInv rt { rf with ctx := ctx' } σ) (hclean'_ctx : CleanVars ctx')
    (hhih_loc' : HandlesInHeap (localHandles ctx' rf.envH) σ.objs)
    (hext_perm_rf' : (callExt rf ctx').Perm (frameHandles { rf with ctx := ctx' })) :
    ∀ (u : RcVar), u ∈ ctx'.vars → u.isLive = true →
      ∀ (bv : BitVec 64),
        ¬u.ty.isScalar → rf.envH u.id = some (u.ty, Word.i64 bv) → bv &&& 1#64 = 0#64 →
        Backed σ.objs (callExt rf ctx') bv := fun _ hum hul _ hns_u hw_u hev_u =>
  backed_mono_roots (fun _ hr => hext_perm_rf'.symm.subset hr)
    (liveVar_backed hinv' hclean'_ctx hhih_loc' hum hul hns_u hw_u hev_u)

private theorem rcInv_after_call_varInv {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    {x : Nat} {ty rty : LcTy} {as : List LcArg} {borrows : List Bool} {ctx' : RcCtx}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (ha : rf.ctx.applyArgs as borrows = .ok ctx')
    (hsh : argsNoSharedTarget rf.ctx as borrows = true)
    (hnoexcl : argsNoExclBorrow rf.ctx as borrows = true)
    (hguard : ExclGuard rf ctx' as) (hty : TyCompat ty rty)
    {pv : PVal} {rw : Word} {ws nsWs : List Word}
    (hws : rf.envH.evalArgsOwn as = some ws) (hns_sub : ∀ w, w ∈ nsWs → w ∈ ws)
    (hrep_ty : ValRep ty pv rw σ'.objs)
    (hret_odd : ¬rty.isScalar → ¬rty.needsRc → ∃ bv, rw = Word.i64 bv ∧ (bv &&& 1#64) ≠ 0#64)
    (hcall : CallPreserve nsWs (callExt rf ctx') σ σ')
    (hinv' : RcInv rt { rf with ctx := ctx' } σ) (hclean'_ctx : CleanVars ctx')
    (hlive_all : ∀ a ∈ as,
      a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hne_fresh : ∀ u ∈ ctx'.vars, ∀ p, u.parent? = some p → p ≠ x)
    (hext_in_heap : ∀ a ∈ rf.extH ++ rf.ghostH, Backed σ.objs (callExt rf ctx') a)
    (hext_back : ∀ a, Backed σ.objs (rf.extH ++ rf.ghostH) a →
      Backed σ'.objs (rf.extH ++ rf.ghostH) a)
    (hhih_loc' : HandlesInHeap (localHandles ctx' rf.envH) σ.objs)
    (hext_perm_rf' : (callExt rf ctx').Perm (frameHandles { rf with ctx := ctx' }))
    (hperm_post : (frameHandles (callPostFrame rf ctx' x ty pv rw)).Perm
      (varHandles (rf.envH.set x ty rw) (ownedRcVar x ty) ++ callExt rf ctx')) :
    ∀ u ∈ (callPostFrame rf ctx' x ty pv rw).ctx.vars,
      VarInv u (callPostFrame rf ctx' x ty pv rw) σ'.objs := by
  let vx := ownedRcVar x ty
  let ext := callExt rf ctx'
  let rf_post := callPostFrame rf ctx' x ty pv rw
  have hvar_ctx'_backed := rcInv_after_call_ctx'_backed hinv' hclean'_ctx hhih_loc' hext_perm_rf'
  intro u hu hl
  dsimp only [rf_post, callPostFrame] at hu; rw [bindOwned_eq_put] at hu
  rcases (RcCtx.put_mem_iff hinv'.2.1).mp hu with rfl | ⟨hum, hne_u⟩
  · refine ⟨pv, rw, by simp [PValEnv.set],
      by simp [HValEnv.set], hrep_ty, fun hns => ?_⟩
    have hr_ns : ¬rty.isScalar := by rw [← hty.1]; exact hns
    by_cases hnr : vx.noRc = true
    · have htn : ty.needsRc = false := by simpa [vx, ownedRcVar] using hnr
      have hrtn : ¬rty.needsRc := by
        rcases hty.2.2.1 with heq | ⟨rfl, rfl⟩
        · rw [← heq, htn]; exact Bool.false_ne_true
        · simp [LcTy.needsRc] at htn
      obtain ⟨bv, hweq, hodd⟩ := hret_odd hr_ns hrtn
      exact ⟨bv, hweq, fun _ => hodd, fun h => absurd h Bool.false_ne_true,
        fun h => absurd h Bool.false_ne_true, fun _ _ h => absurd h Bool.false_ne_true⟩
    · have hnrf : vx.noRc = false := Bool.eq_false_iff.mpr hnr
      have hty_ns : ty.isScalar = false :=
        lcTy_isScalar_false_of_needsRc (by simpa [vx, ownedRcVar] using hnrf)
      have hval_nv := hrep_ty; unfold ValRep at hval_nv
      rw [hty_ns, ite_eq_right Bool.false_ne_true] at hval_nv
      rcases hval_nv with ⟨bv, hweq, _⟩
      exact ⟨bv, hweq, fun h => absurd h (Bool.eq_false_iff.mp hnrf),
        fun h => absurd h Bool.false_ne_true, fun h => absurd h Bool.false_ne_true,
        fun _ _ h => absurd h Bool.false_ne_true⟩
  · obtain ⟨pu, wu, hepu, hehu, hrepu, hnonu⟩ := hinv'.2.2.2.1 u hum hl
    have hrepu' : ValRep u.ty pu wu σ'.objs :=
      valRep_mono_pred (P := fun a => Backed σ.objs ext a)
        (fun o ho hwf hp =>
          let ⟨o', ho', hdeq, _⟩ := hcall.1.2.2.2.1 o ho hwf hp; ⟨o', ho', hdeq⟩)
        (fun o ho hwf hp f hf hev => backed_trans_child_simple hinv.1.2 hinv.1.1.2.2.1
          (handlesRcSound_of_perm hext_perm_rf'.symm hinv'.2.2.1) hp ho rfl hf hev)
        hrepu fun hns bv hweq hev => hvar_ctx'_backed u hum hl bv hns (hweq ▸ hehu) hev
    have hne_ux : u.id ≠ x := by simpa [vx, ownedRcVar] using hne_u
    refine ⟨pu, wu, by simpa [rf_post, PValEnv.set, hne_ux] using hepu,
      by simpa [rf_post, HValEnv.set, hne_ux] using hehu, hrepu', fun hns => ?_⟩
    obtain ⟨bv, hweq, hno_u, hps_u, hex_u, hbr_u⟩ := hnonu hns
    refine ⟨bv, hweq, hno_u, fun hup hev => ?_, fun hue => ?_, fun hun0 hup0 hub hev => ?_⟩
    · obtain ⟨o, ho, hoa, hrc0⟩ := hps_u hup hev
      obtain ⟨o', ho', hdeq, hpres0, _⟩ :=
        hcall.1.2.2.2.1 o ho (hinv.1.1.2.1 o ho) (Or.inl ⟨o, ho, rfl, hrc0⟩)
      exact ⟨o', ho', hdeq.1.trans hoa, hpres0 hrc0⟩
    · obtain ⟨uno, ups, uown, hobj⟩ := hex_u hue
      refine ⟨uno, ups, uown, fun hev => ?_⟩
      obtain ⟨o_u, hou, hoau, hrcu⟩ := hobj hev
      have hwfu := hinv.1.1.2.1 o_u hou
      have hmem_loc : bv ∈ localHandles ctx' rf.envH :=
        localHandles_mem_of_owned hum uno ups (hclean'_ctx u hum).2.2.2.2
          (by omega) (hweq ▸ hehu) hev
      have hnp0 : nonPersistRefs σ.objs o_u.addr = 0 := by
        have hs := (handlesRcSound_of_perm hext_perm_rf'.symm hinv'.2.2.1).2 o_u hou
          (by rw [hrcu]; decide)
        have hcnt : 1 ≤ ext.count o_u.addr := List.count_pos_iff.mpr
          (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (hoau ▸ hmem_loc)))))
        dsimp only [ext] at hcnt
        have hpc := hext_perm_rf'.count_eq o_u.addr
        rw [hrcu] at hs; simp only [BitVec.toNat_ofNat] at hs; omega
      have hdisj := applyArgs_eval_excl_disjoint hinv hclean hpo ha hsh hnoexcl hlive_all
        hum hl hue (hguard u hum hue) hws (hweq ▸ hehu) hou hwfu hoau hrcu
      have hext_mem : o_u.addr ∈ ext := List.mem_append.mpr
        (Or.inl (List.mem_append.mpr (Or.inl (hoau ▸ hmem_loc))))
      obtain ⟨o', ho', hdeq, hrc'⟩ := hcall.2 o_u hou hwfu hext_mem hrcu hnp0
        (fun w hw heq => hdisj w (hns_sub w hw) (hoau ▸ heq))
      exact ⟨o', ho', hdeq.1.trans hoau, hrc'⟩
    · obtain ⟨hb_rf', hpar⟩ := hbr_u hun0 hup0 hub hev
      have hb_ext' : Backed σ'.objs ext bv := hcall.1.2.2.2.2 bv
        (backed_mono_roots (fun r hr => hext_perm_rf'.symm.subset hr) hb_rf')
      refine ⟨backed_mono_roots
        (fun r hr => hperm_post.symm.subset (List.mem_append.mpr (Or.inr hr))) hb_ext', ?_⟩
      cases hup : u.parent? with
      | none => rw [hup] at hpar; exact hext_back bv hpar
      | some p =>
        rw [hup] at hpar
        rcases hpar with ⟨pv0, hpvm, hpvid, hp1, hp2, hp3, hbp_ev⟩
        have hne_px : p ≠ x := hne_fresh u hum p hup
        refine ⟨pv0, (RcCtx.put_mem_iff hinv'.2.1).mpr
          (Or.inr ⟨hpvm, by rw [hpvid]; exact hne_px⟩), hpvid, hp1, hp2, hp3, ?_⟩
        simp only [HValEnv.set, hne_px, ↓reduceIte]
        refine backed_of_objPres hinv.1.1.2.1 (fun o ho hwf hb => hcall.1.2.2.2.1 o ho hwf
          (backed_trans_roots hinv.1.2 hinv'.2.2.1 (fun r hr h0 => ?_) hb)) bv hbp_ev
        rcases List.mem_append.mp hr with h1 | h2
        · cases hrp : rf.envH p with
          | none => simp [hrp] at h1
          | some q =>
            rcases q with ⟨tp, wp⟩; simp only [hrp] at h1
            cases hwp : wp.toBV64? with
            | none => simp [hwp] at h1
            | some bp =>
              simp only [hwp, List.mem_singleton] at h1; subst h1
              have hpvl : pv0.isLive = true := by
                rcases hp3 with hpo0 | hpb0 <;> simp [RcVar.isLive, *]
              have hns_pv : ¬pv0.ty.isScalar := fun hs => by
                have := (hclean'_ctx pv0 hpvm).1.2 hs; rw [this] at hp1; cases hp1
              obtain ⟨_, wpu, _, hwpu, _, hnon_pu⟩ := hinv'.2.2.2.1 pv0 hpvm hpvl
              rw [hpvid, hrp] at hwpu; cases hwpu
              obtain ⟨bp', hweq', _⟩ := hnon_pu hns_pv
              rw [hweq', show (Word.i64 bp').toBV64? = some bp' from rfl] at hwp
              obtain ⟨o0, ho0, hoa0, _⟩ := h0
              have hev0 := obj_addr_and1_zero (hinv.1.1.2.1 o0 ho0)
              rw [hoa0, ← Option.some.inj hwp] at hev0
              rw [← Option.some.inj hwp]
              exact hvar_ctx'_backed pv0 hpvm hpvl bp' hns_pv (by rw [hpvid, hrp, hweq']) hev0
        · exact hext_in_heap r (by
            rcases List.mem_append.mp h2 with h2a | h2b
            · exact List.mem_append.mpr (Or.inl h2a)
            · exact List.mem_append.mpr (Or.inr h2b))

private theorem callExt_mem_of_ext {rf : RcFrame} {ctx' : RcCtx} {a : BitVec 64}
    (h : a ∈ rf.extH ++ rf.ghostH) : a ∈ callExt rf ctx' := by
  rcases List.mem_append.mp h with h1 | h2
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
  · exact List.mem_append.mpr (Or.inr h2)

public theorem rcInv_after_call {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    {x : Nat} {ty rty : LcTy} {as : List LcArg} {borrows : List Bool} {ctx' : RcCtx}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (ha : rf.ctx.applyArgs as borrows = .ok ctx')
    (hfr : binderFreshOwned rf.ctx x = true)
    (hsh : argsNoSharedTarget rf.ctx as borrows = true)
    (hnoexcl : argsNoExclBorrow rf.ctx as borrows = true)
    (hsh_call : ∀ p ∈ rf.ctx.sharedPreds,
      match rf.ctx.get? p.1, rf.ctx.get? p.2 with
      | some vb, some vt =>
        !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 ||
          (vt.excl && as.all (· != .var p.2))
      | _, _ => true)
    (hguard : ∀ u ∈ ctx'.vars, u.excl = true → ∀ a ∈ as, match a with
      | .erased => True
      | .var z => match rf.ctx.get? z with
        | some vz => vz.parent? ≠ some u.id ∧ ¬(vz.ty.isScalar = true ∧ vz.ty.width = 64)
        | none => True)
    (hty : ty.isScalar = rty.isScalar ∧ ty.width = rty.width ∧
      (ty.needsRc = rty.needsRc ∨ (ty = .tobject ∧ rty = .tagged)) ∧
      (ty = .object → rty = .object) ∧ (ty = .tagged → rty = .tagged))
    {pv : PVal} {rw : Word} {ws nsWs : List Word}
    (hws : rf.envH.evalArgsOwn as = some ws)
    (hns_sub : ∀ w, w ∈ nsWs → w ∈ ws)
    (hns_isol : ∀ a : BitVec 64, (a &&& 1#64) = 0#64 →
      (∀ v ∈ rf.ctx.vars, v.isLive = true → !v.ty.isScalar = true →
        ∀ w, rf.envH v.id = some (v.ty, w) → w.toBV64? ≠ some a) →
      ∀ w ∈ nsWs, w.toBV64? ≠ some a)
    (hclean' : HeapClean rt σ')
    (hrep_r : ValRep rty pv rw σ'.objs)
    (hret_odd : ¬rty.isScalar → ¬rty.needsRc → ∃ bv, rw = Word.i64 bv ∧ (bv &&& 1#64) ≠ 0#64)
    (hhs_ret : HandlesRcSound (retHandles rty rw ++ (localHandles ctx' rf.envH ++ rf.extH) ++
      rf.ghostH) σ'.objs)
    (hcall : CallPreserve nsWs ((localHandles ctx' rf.envH ++ rf.extH) ++ rf.ghostH) σ σ') :
    let rf_post : RcFrame :=
      { ctx := ctx'.bindOwned x ty, envP := rf.envP.set x pv,
        envH := rf.envH.set x ty rw, extH := rf.extH, ghostH := rf.ghostH }
    RcInv rt rf_post σ' ∧ CleanVars rf_post.ctx ∧ ParentsOwned rf_post.ctx ∧
    HandlesInHeap (rf.extH ++ rf.ghostH) σ'.objs ∧ IsolPreserve rf σ σ' ∧
    ValRep ty pv rw σ'.objs := by
  let rf_post := callPostFrame rf ctx' x ty pv rw
  have ⟨_, hinv', hclean'_ctx, hpo'⟩ := rcInv_applyArgs_step hinv hclean hpo ha hsh
  have hfr' := binderFreshOwned_applyArgs hinv.2.1 hclean ha hfr
  have hlive_all := applyArgs_var_live hinv.2.1 hclean ha
  let vx := ownedRcVar x ty
  have hcv_x : CleanVar vx := by
    cases hty_c : ty <;> simp [CleanVar, vx, LcTy.isScalar, LcTy.needsRc, hty_c]
  have hrep_ty : ValRep ty pv rw σ'.objs :=
    valRep_cast hrep_r hty.1.symm hty.2.1.symm hty.2.2.2.1 hty.2.2.2.2
  have hnd_post : (rf_post.ctx.vars.map RcVar.id).Nodup := by
    dsimp only [rf_post, callPostFrame]; rw [bindOwned_eq_put]; exact ctx'.put_nodup hinv'.2.1 vx
  have hclean_post : CleanVars rf_post.ctx := fun v hv => by
    dsimp only [rf_post, callPostFrame] at hv; rw [bindOwned_eq_put] at hv
    rcases (RcCtx.put_mem_iff hinv'.2.1).mp hv with rfl | ⟨hum, _⟩
    · exact hcv_x
    · exact hclean'_ctx v hum
  have hne_fresh : ∀ u ∈ ctx'.vars, ∀ p, u.parent? = some p → p ≠ x := fun u hum p hp heq => by
    subst heq; have hf := hfr'
    simp only [binderFreshOwned, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hf
    exact hf.1.1 u hum (by simp [hp])
  have hpo_post : ParentsOwned rf_post.ctx := fun v hv p hp => by
    dsimp only [rf_post, callPostFrame] at hv; rw [bindOwned_eq_put] at hv
    rcases (RcCtx.put_mem_iff hinv'.2.1).mp hv with rfl | ⟨hum, _⟩
    · cases hp
    · obtain ⟨pv0, hpvm, hpvid, hp1, hp2, hp3⟩ := hpo' v hum p hp
      refine ⟨pv0, (RcCtx.put_mem_iff hinv'.2.1).mpr
        (Or.inr ⟨hpvm, by rw [hpvid]; exact hne_fresh v hum p hp⟩), hpvid, hp1, hp2, hp3⟩
  let ext := callExt rf ctx'
  obtain ⟨hperm_post, hhs_ret', hhs_post⟩ :=
    rcInv_after_call_hhs hty hinv' hfr' hret_odd hhs_ret
  have hhih_loc' := handlesInHeap_localHandles hinv' hclean'_ctx
  have hext_in_heap : ∀ a ∈ rf.extH ++ rf.ghostH, Backed σ.objs ext a := fun a ha' => by
    obtain ⟨o, ho, hoa⟩ := hhih a ha'
    by_cases hrc0 : o.rc = 0#32
    · exact Or.inl ⟨o, ho, hoa, hrc0⟩
    · exact Or.inr ⟨a, callExt_mem_of_ext ha', NonPersistReach.refl ⟨o, ho, hoa, hrc0⟩⟩
  have hext_back : ∀ a, Backed σ.objs (rf.extH ++ rf.ghostH) a →
      Backed σ'.objs (rf.extH ++ rf.ghostH) a :=
    backed_of_objPres hinv.1.1.2.1 fun o ho hwf hb =>
      hcall.1.2.2.2.1 o ho hwf (backed_mono_roots (fun _ hr => callExt_mem_of_ext hr) hb)
  have hhih_post : HandlesInHeap (rf.extH ++ rf.ghostH) σ'.objs := fun a ha' => by
    obtain ⟨o, ho, hoa⟩ := hhih a ha'
    obtain ⟨o', ho', hdeq, _⟩ := hcall.1.2.2.2.1 o ho (hinv.1.1.2.1 o ho) (hoa ▸ hext_in_heap a ha')
    exact ⟨o', ho', hdeq.1.trans hoa⟩
  have hext_perm_rf' : ext.Perm (frameHandles { rf with ctx := ctx' }) :=
    List.perm_iff_count.mpr fun a => by simp only [ext, callExt, frameHandles, List.count_append]
  have hvar_post : ∀ u ∈ rf_post.ctx.vars, VarInv u rf_post σ'.objs :=
    rcInv_after_call_varInv hinv hclean hpo ha hsh hnoexcl hguard hty hws hns_sub hrep_ty hret_odd
      hcall hinv' hclean'_ctx hlive_all hne_fresh hext_in_heap hext_back hhih_loc' hext_perm_rf'
      hperm_post
  have hsh_post : SharedPredInv rf_post σ'.objs :=
    rcInv_after_call_sharedPredInv hinv hclean hpo ha hsh hnoexcl hsh_call hguard hws hns_sub hcall
      hinv' hfr' hlive_all hnd_post hhs_post
  have hisol_post : IsolPreserve rf σ σ' := fun a ha' hiso => by
    rcases hiso with ⟨hlive_nl, hnp0, o, ho, hwf, hoa, hrc1⟩
    have ha_ext : a ∈ ext := callExt_mem_of_ext ha'
    have hdisj : ∀ w ∈ nsWs, w.toBV64? ≠ some o.addr := hns_isol o.addr
      (obj_addr_and1_zero hwf) (fun v hm hl hns w hwe => hoa ▸ hlive_nl v hm hl hns w hwe)
    obtain ⟨o', ho', hdeq, hrc'⟩ := hcall.2 o ho hwf (hoa ▸ ha_ext) hrc1 (hoa ▸ hnp0) hdisj
    have hnp' : nonPersistRefs σ'.objs a = 0 := by
      have hs := hhs_ret'.2 o' ho' (by rw [hrc']; decide)
      have hcnt : 1 ≤ (retHandles rty rw ++ ext).count o'.addr :=
        List.count_pos_iff.mpr (List.mem_append.mpr (Or.inr (hdeq.1.trans hoa ▸ ha_ext)))
      dsimp only [ext, callExt] at hcnt
      rw [hrc', hdeq.1, hoa] at hs; rw [hdeq.1, hoa] at hcnt
      simp only [BitVec.toNat_ofNat, List.count_append] at hs hcnt; omega
    exact ⟨o', ho', hdeq.2.1, hdeq.1.trans hoa, hrc', hnp', fun o0 ho0 hoa0 => by
      have := obj_eq_of_addr_nodup hinv.1.2 ho0 ho (hoa0.trans hoa.symm); subst this; exact hdeq⟩
  exact ⟨⟨hclean', hnd_post, hhs_post, hvar_post, hsh_post⟩, hclean_post, hpo_post,
    hhih_post, hisol_post, hrep_ty⟩

end LeanQbe.T.LeanLCNF.Sem
