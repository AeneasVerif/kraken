module
public import LeanQbe.T.LeanLCNF.Sem.PerceusCases
public import LeanQbe.T.LeanLCNF.Sem.PerceusInc
public import LeanQbe.T.LeanLCNF.Sem.PerceusDec
public import LeanQbe.T.LeanLCNF.Sem.PerceusDel
public import LeanQbe.T.LeanLCNF.Sem.PerceusMut
public import LeanQbe.T.LeanLCNF.Sem.PerceusJp
public import LeanQbe.T.LeanLCNF.Sem.PerceusLetPrim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
set_option autoImplicit false
namespace LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
public section
theorem parentChildBacked_eraseClo_iff {rf : RcFrame} {objs : List LcnfObj} :
    ParentChildBacked (eraseCloFrame rf) (objs.map eraseCloObj) ↔ ParentChildBacked rf objs := by
  unfold ParentChildBacked
  constructor
  · intro h u hu hl hnr hps hbr p hp bv hHu hb0
    rcases h u hu hl hnr hps hbr p hp bv hHu hb0 with hext | ⟨wp, o', hHp, hbp, ho', hcf⟩
    · exact Or.inl (backed_eraseCloObj_iff.mp hext)
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'
      rw [eraseCloObj_addr] at hbp
      have hreach_cf :
          ∃ o_m ∈ objs, NonPersistReach objs o.addr o_m.addr ∧ bv ∈ o_m.childFields := by
        obtain ⟨o_m', hom', hrm', hcfm'⟩ := hcf
        obtain ⟨o_m, hom, rfl⟩ := List.mem_map.mp hom'
        rw [eraseCloObj_addr, eraseCloObj_addr, nonPersistReach_eraseCloObj_iff] at hrm'
        rw [eraseCloObj_childFields] at hcfm'
        exact ⟨o_m, hom, hrm', hcfm'⟩
      exact Or.inr ⟨wp, o, hHp, hbp, ho, hreach_cf⟩
  · intro h u hu hl hnr hps hbr p hp bv hHu hb0
    rcases h u hu hl hnr hps hbr p hp bv hHu hb0 with
      hext | ⟨wp, o, hHp, hbp, ho, o_m, hom, hrm, hcfm⟩
    · exact Or.inl (backed_eraseCloObj_iff.mpr hext)
    · refine Or.inr ⟨wp, eraseCloObj o, hHp, ?_, List.mem_map_of_mem ho,
        eraseCloObj o_m, List.mem_map_of_mem hom, ?_, ?_⟩
      · rwa [eraseCloObj_addr]
      · rw [eraseCloObj_addr, eraseCloObj_addr, nonPersistReach_eraseCloObj_iff]; exact hrm
      · rwa [eraseCloObj_childFields]
theorem exclCtorHeap_eraseCloFrame_iff {rf : RcFrame} :
    ExclCtorHeap (eraseCloFrame rf) ↔ ExclCtorHeap rf := by
  unfold ExclCtorHeap
  constructor
  · intro h u hu hl hex hnr hps cidx fs sc hP
    have hPe : (eraseCloFrame rf).envP u.id = some (.ctor cidx (eraseCloPVals fs) sc) := by
      simp [eraseCloFrame, eraseCloEnvP, hP, eraseCloPVal]
    exact h u hu hl hex hnr hps cidx (eraseCloPVals fs) sc hPe
  · intro h u hu hl hex hnr hps cidx fs' sc hPe
    dsimp only [eraseCloFrame, eraseCloEnvP] at hPe
    cases hP : rf.envP u.id with
    | none => simp [hP] at hPe
    | some pv =>
      simp only [hP, Option.map_some, Option.some.injEq] at hPe
      cases pv with
      | ctor c0 fs0 sc0 =>
        dsimp only [eraseCloPVal] at hPe
        cases hPe
        exact h u hu hl hex hnr hps cidx fs0 sc hP
      | _ => simp [eraseCloPVal] at hPe
theorem shadowOk_eraseClo {sm : List (Nat × Nat × List Bool)} {ctx : RcCtx}
    {ρP envP : PValEnv} (hsh : ShadowOk sm ctx ρP envP) :
    ShadowOk sm ctx (eraseCloEnvP ρP) (eraseCloEnvP envP) := by
  intro u hu hl
  have h0 := hsh u hu hl
  by_cases his : isVarScalarInit sm u.id = true
  · simp only [his, ↓reduceIte] at h0 ⊢
    simp [eraseCloEnvP, h0]
  · simp only [his, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    rcases h0 with ⟨sz, m, hfm, cidx, fs, pscal, hscal, hρ, hE, hpl, hhl, hfsz, hbytes⟩
    exact ⟨sz, m, hfm, cidx, eraseCloPVals fs, pscal, hscal,
      by simp [eraseCloEnvP, hρ, eraseCloPVal],
      by simp [eraseCloEnvP, hE, eraseCloPVal],
      hpl, hhl, (eraseCloPVals_length fs).trans hfsz, hbytes⟩
/-- Post-call return bundle generalized to `ValRepWith ct`. -/
@[expose] def CallPostOkHo (ct : CloTab) (rt : BitVec 64) (d : LcDecl)
    (calleeExtH : List (BitVec 64)) (nsWs : List Word) (σ σ' : HState)
    (rw : Word) (P : PResPost) : Prop :=
  ∃ pv rem' wr' rcr',
    P pv rem' wr' rcr' ∧ HeapClean rt σ' ∧ ValRepWith ct d.retTy pv rw σ'.objs ∧
      (¬d.retTy.isScalar = true → ¬d.retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) ∧
      HandlesRcSound (retHandles d.retTy rw ++ calleeExtH) σ'.objs ∧
      CallPreserve nsWs calleeExtH σ σ' ∧
      ResStateInv σ' rem' wr' rcr'
/-- Higher-order call compatibility connecting `Δr` to `Δh` across `.fap`, `.pap`, and `.ap`. -/
@[expose] def PRCallCompatHo (m : LcModule) (ct : CloTab) (Δr : PResEnv) (Δh : HEnv) : Prop :=
  (∀ (rt : BitVec 64) (d : LcDecl) (calleeRf : RcFrame) (σ : HState)
      (pvs : List PVal) (ws : List Word) (rem wr rcr : Nat) (P : PResPost) (E : PResXPost),
    d ∈ m.decls → calleeRf = entryRcFrame d pvs ws calleeRf.extH calleeRf.ghostH →
    pvs.length = d.params.length → ws.length = d.params.length →
    RcInvWith ct rt calleeRf σ → CleanVars calleeRf.ctx → ParentsOwned calleeRf.ctx →
    HandlesInHeap (calleeRf.extH ++ calleeRf.ghostH) σ.objs → ResStateInv σ rem wr rcr →
    Δr d.name pvs rem wr rcr P E →
    ∃ Ph Eh, Δh d.name ws σ Ph Eh ∧ (∀ rw σ', Ph rw σ' →
        CallPostOkHo ct rt d (calleeRf.extH ++ calleeRf.ghostH)
          (nonScalarWords d.params ws) σ σ' rw P) ∧
      (∀ c σ', Eh c σ' → CallExcOk rt σ' c E)) ∧
  (∀ f : String, HSpec.le (hPapSpec ct f) (Δh (papSym f))) ∧
  (∀ n : Nat, HSpec.le (hApplyResSpec m ct Δr n) (Δh (applySym n)))
theorem isolPreserve_after_call_ho {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    {ctx' : RcCtx} {rty : LcTy} {rw : Word} {nsWs : List Word}
    (hnodup : (σ.objs.map LcnfObj.addr).Nodup)
    (hhs_ret : HandlesRcSound (retHandles rty rw ++ (localHandles ctx' rf.envH ++ rf.extH) ++
      rf.ghostH) σ'.objs)
    (hcall : CallPreserve nsWs ((localHandles ctx' rf.envH ++ rf.extH) ++ rf.ghostH) σ σ')
    (hns_isol : ∀ a, (a &&& 1#64) = 0#64 →
      (∀ v ∈ rf.ctx.vars, v.isLive = true → !v.ty.isScalar = true →
        ∀ w, rf.envH v.id = some (v.ty, w) → w.toBV64? ≠ some a) →
      ∀ w ∈ nsWs, w.toBV64? ≠ some a) :
    let _ := rt
    IsolPreserve rf σ σ' := by
  intro _ a ha' hiso
  let ext := (localHandles ctx' rf.envH ++ rf.extH) ++ rf.ghostH
  rcases hiso with ⟨hlive_nl, hnp0, o, ho, hwf, hoa, hrc1⟩
  have ha_ext : a ∈ ext := List.mem_append.mpr (by
    rcases List.mem_append.mp ha' with h1 | h2
    · exact Or.inl (List.mem_append.mpr (Or.inr h1))
    · exact Or.inr h2)
  have hdisj : ∀ w ∈ nsWs, w.toBV64? ≠ some o.addr := hns_isol o.addr
    (obj_addr_and1_zero hwf) (fun v hm hl hns w hwe => hoa ▸ hlive_nl v hm hl hns w hwe)
  obtain ⟨o', ho', hdeq, hrc'⟩ := hcall.2 o ho hwf (hoa ▸ ha_ext) hrc1 (hoa ▸ hnp0) hdisj
  have hhs_ret' : HandlesRcSound (retHandles rty rw ++ ext) σ'.objs := by
    simpa [ext, List.append_assoc] using hhs_ret
  have hnp' : nonPersistRefs σ'.objs a = 0 := by
    have hs := hhs_ret'.2 o' ho' (by rw [hrc']; decide)
    have hcnt : 1 ≤ (retHandles rty rw ++ ext).count o'.addr :=
      List.count_pos_iff.mpr (List.mem_append.mpr (Or.inr (hdeq.1.trans hoa ▸ ha_ext)))
    rw [hrc', hdeq.1, hoa] at hs; rw [hdeq.1, hoa] at hcnt
    simp only [BitVec.toNat_ofNat] at hs; omega
  exact ⟨o', ho', hdeq.2.1, hdeq.1.trans hoa, hrc', hnp', fun o0 ho0 hoa0 => by
    have := obj_eq_of_addr_nodup hnodup ho0 ho (hoa0.trans hoa.symm); subst this; exact hdeq⟩
theorem var_ctx'_backed_of_rcInv {rf : RcFrame} {σ : HState} {ctx' : RcCtx}
    {rt : BitVec 64} (hinv' : RcInv rt { eraseCloFrame rf with ctx := ctx' } (eraseCloState σ))
    (hclean' : CleanVars ctx') :
    ∀ u ∈ ctx'.vars, u.isLive = true → ∀ bv : BitVec 64,
      ¬u.ty.isScalar → rf.envH u.id = some (u.ty, Word.i64 bv) → (bv &&& 1#64) = 0#64 →
      Backed σ.objs ((localHandles ctx' rf.envH ++ rf.extH) ++ rf.ghostH) bv := by
  intro u hum hul bv hns_u hw_u hev_u
  let ext := (localHandles ctx' rf.envH ++ rf.extH) ++ rf.ghostH
  have hhih_loc' := handlesInHeap_localHandles hinv' hclean'
  have hext_perm : ext.Perm (frameHandles { eraseCloFrame rf with ctx := ctx' }) :=
    List.perm_iff_count.mpr fun a => by simp [ext, frameHandles, eraseCloFrame, List.count_append]
  obtain ⟨_, wu, _, hwu, _, hnon_u⟩ := hinv'.2.2.2.1 u hum hul
  change rf.envH u.id = some (u.ty, wu) at hwu
  rw [hw_u] at hwu; cases hwu
  obtain ⟨bv', hweq, hno_u, hps_u, _, hbr_u⟩ := hnon_u hns_u; cases hweq
  have hcv_u := hclean' u hum
  rw [← backed_eraseCloObj_iff]
  by_cases hun : u.noRc = true
  · exact absurd hev_u (hno_u hun)
  · have hun0 : u.noRc = false := Bool.eq_false_iff.mpr hun
    by_cases hup : u.persistent = true
    · exact Or.inl (hps_u hup hev_u)
    · have hup0 : u.persistent = false := Bool.eq_false_iff.mpr hup
      by_cases hub : u.borrowed = true
      · exact backed_mono_roots (fun r hr => hext_perm.symm.subset hr)
          (hbr_u hun0 hup0 hub hev_u).1
      · have hub0 : u.borrowed = false := Bool.eq_false_iff.mpr hub
        have hu_own : 0 < u.owned := by
          have := hul; simp [RcVar.isLive, hun0, hup0, hub0, hcv_u.2.2.2.2] at this; exact this
        have hmem : bv ∈ localHandles ctx' rf.envH := by
          unfold localHandles
          refine List.mem_flatten.mpr ⟨varHandles rf.envH u, List.mem_map.mpr ⟨u, hum, rfl⟩, ?_⟩
          unfold varHandles
          rw [hun0, hup0, hcv_u.2.2.2.2, beq_false_of_ne (Nat.ne_of_gt hu_own), hw_u]
          simp only [Word.toBV64?, Word.i64, beq_iff_eq.mpr hev_u, ↓reduceIte]
          exact List.mem_replicate.mpr ⟨Nat.ne_of_gt hu_own, rfl⟩
        obtain ⟨o, ho, hoa⟩ := hhih_loc' bv hmem
        by_cases hrc0 : o.rc = 0#32
        · exact Or.inl ⟨o, ho, hoa, hrc0⟩
        · exact Or.inr ⟨bv, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hmem))),
            NonPersistReach.refl ⟨o, ho, hoa, hrc0⟩⟩
theorem except_bind_ok_ho {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = Except.ok b) : ∃ a, x = Except.ok a ∧ f a = Except.ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩
theorem checkVal_ho_static_invs {env : RcModEnv} {ct : CloTab} {ctx ctx' : RcCtx}
    {x : Nat} {ty : LcTy} {v : LcVal} (hs : CtxStaticInv ctx)
    (hwf : perceusHoValWf env ct ctx x ty v = true)
    (hcv : checkVal env ctx x ty v = Except.ok ctx') :
    CtxStaticInv ctx' ∧ (∀ id, (ctx.get? id).isSome = true → (ctx'.get? id).isSome = true) := by
  cases v with
  | pap f as =>
    unfold perceusHoValWf at hwf; simp only [Bool.and_eq_true] at hwf
    have hfr : binderFreshOwned ctx x = true := hwf.1.1.1.1
    unfold checkVal at hcv
    cases hfd : env.decls.find? (·.1 == f) with
    | none => simp [hfd] at hcv
    | some dinfo =>
      rcases dinfo with ⟨_, _, pts, _, _⟩
      simp only [hfd] at hcv
      by_cases hge : as.length ≥ pts.length
      · simp [hge, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hcv
      · simp only [hge, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hcv
        cases ha : ctx.applyArgs as (List.replicate as.length false) with
        | error _ => rw [ha] at hcv; cases hcv
        | ok ctx1 =>
          rw [ha] at hcv; cases hcv
          obtain ⟨hs1, hk1⟩ := ctxStaticInv_applyArgs hs ha
          have hfr1 := binderFreshOwned_applyArgs_nodup hfr hs.1 ha
          exact ⟨ctxStaticInv_bindOwned hs1 hfr1 ty true false false,
            fun id hid => get?_isSome_put _ _ id (hk1 id hid)⟩
  | ap f as =>
    unfold perceusHoValWf at hwf; simp only [Bool.and_eq_true] at hwf
    have hfr : binderFreshOwned ctx x = true := hwf.1.1.1.1.1.1.1
    have hcv_ap : (do
        let ctx1 ← ctx.applyArgs (.var f :: as) (List.replicate (1 + as.length) false)
        pure (ctx1.bindOwned x ty)) = Except.ok ctx' := by
      dsimp only [checkVal] at hcv
      simpa [RcCtx.applyArgs, RcCtx.consumeArg, Nat.add_comm 1 as.length,
        List.replicate_succ] using hcv
    obtain ⟨ctx2, ha2, hpure⟩ := except_bind_ok_ho hcv_ap
    simp only [pure, Except.pure, Except.ok.injEq] at hpure; subst hpure
    obtain ⟨hs2, hk2⟩ := ctxStaticInv_applyArgs hs ha2
    have hfr2 := binderFreshOwned_applyArgs_nodup hfr hs.1 ha2
    exact ⟨ctxStaticInv_bindOwned hs2 hfr2 ty false false false,
      fun id hid => get?_isSome_put _ _ id (hk2 id hid)⟩
  | _ => dsimp only [perceusHoValWf] at hwf; exact checkVal_static_invs hs hwf hcv
theorem checkVal_ho_step_agree {env : RcModEnv} {ct : CloTab} {ctx ctx' : RcCtx}
    {x : Nat} {ty : LcTy} {v : LcVal} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hcv : checkVal env ctx x ty v = Except.ok ctx')
    (hwf : perceusHoValWf env ct ctx x ty v = true) :
    (∀ z, z ≠ x → (ctx'.get? z).map (·.ty) = (ctx.get? z).map (·.ty) ∧
      ((ctx'.get? z).map RcVar.isLive = some true → (ctx.get? z).map RcVar.isLive = some true)) ∧
    (∀ p ∈ ctx'.sharedPreds, p.1 ≠ x → p ∈ ctx.sharedPreds ∧ p.2 ≠ x) := by
  cases v with
  | pap f as =>
    unfold perceusHoValWf at hwf; simp only [Bool.and_eq_true] at hwf
    have hfr : binderFreshOwned ctx x = true := hwf.1.1.1.1
    have hno_sp : ∀ p ∈ ctx.sharedPreds, p.2 ≠ x := fun p hp =>
      (binderFreshOwned_sharedPreds hfr hp).2
    unfold checkVal at hcv
    cases hfd : env.decls.find? (·.1 == f) with
    | none => simp [hfd] at hcv
    | some dinfo =>
      rcases dinfo with ⟨_, _, pts, _, _⟩
      simp only [hfd] at hcv
      by_cases hge : as.length ≥ pts.length
      · simp [hge, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hcv
      · simp only [hge, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hcv
        cases ha : ctx.applyArgs as (List.replicate as.length false) with
        | error _ => rw [ha] at hcv; cases hcv
        | ok ctx1 =>
          rw [ha] at hcv; cases hcv
          have hprops := applyArgs_ctx_props hnd ha
          refine ⟨fun z hne => ?_, fun p hp _ => ⟨hprops.2.1 p hp, hno_sp p (hprops.2.1 p hp)⟩⟩
          unfold RcCtx.bindOwned; rw [get?_put_ne ctx1 (applyArgs_nodup hnd ha) hne]
          exact hprops.1 z
  | ap f as =>
    unfold perceusHoValWf at hwf; simp only [Bool.and_eq_true] at hwf
    have hfr : binderFreshOwned ctx x = true := hwf.1.1.1.1.1.1.1
    have hno_sp : ∀ p ∈ ctx.sharedPreds, p.2 ≠ x := fun p hp =>
      (binderFreshOwned_sharedPreds hfr hp).2
    have hcv_ap : (do
        let ctx1 ← ctx.applyArgs (.var f :: as) (List.replicate (1 + as.length) false)
        pure (ctx1.bindOwned x ty)) = Except.ok ctx' := by
      dsimp only [checkVal] at hcv
      simpa [RcCtx.applyArgs, RcCtx.consumeArg, Nat.add_comm 1 as.length,
        List.replicate_succ] using hcv
    obtain ⟨ctx2, ha2, hpure⟩ := except_bind_ok_ho hcv_ap
    simp only [pure, Except.pure, Except.ok.injEq] at hpure; subst hpure
    have hprops := applyArgs_ctx_props hnd ha2
    refine ⟨fun z hne => ?_, fun p hp _ => ⟨hprops.2.1 p hp, hno_sp p (hprops.2.1 p hp)⟩⟩
    unfold RcCtx.bindOwned; rw [get?_put_ne ctx2 (applyArgs_nodup hnd ha2) hne]
    exact hprops.1 z
  | _ => dsimp only [perceusHoValWf] at hwf; exact checkVal_step_agree hnd hcv hwf
theorem PRValWpHo_mono {m : LcModule} {env : RcModEnv} {ct : CloTab} {Δr : PResEnv}
    {ρ : PValEnv} {ty : LcTy} {v : LcVal} {rem wr rcr : Nat} {K₁ K₂ : PResPost} {X : PResXPost}
    (hK : ∀ r rem' wr' rcr', K₁ r rem' wr' rcr' → K₂ r rem' wr' rcr') :
    PRValWpHo m env ct Δr ρ ty v rem wr rcr K₁ X →
    PRValWpHo m env ct Δr ρ ty v rem wr rcr K₂ X := by
  cases v with
  | pap f as =>
    dsimp only [PRValWpHo]
    cases ct.lookup f with
    | none => intro h; exact False.elim h
    | some fa =>
      cases ρ.evalArgs as with
      | none => intro h; exact False.elim h
      | some vs =>
        rintro ⟨h1, h2, h3, h4, hk⟩
        exact ⟨h1, h2, h3, h4, hK _ _ _ _ hk⟩
  | ap f as =>
    dsimp only [PRValWpHo]
    cases ρ f with
    | none => intro h; exact False.elim h
    | some fn =>
      cases ρ.evalArgs as with
      | none => intro h; exact False.elim h
      | some vs =>
        exact PRApply_conseq (fun _ _ _ _ _ _ _ h => h) fn vs hK (fun _ _ _ _ h => h)
  | _ => dsimp only [PRValWpHo]; exact PRValWp_mono hK
theorem applyArgsHandles_envP (rf : RcFrame) (envP' : PValEnv) (as : List LcArg)
    (bs : List Bool) :
    applyArgsHandles { rf with envP := envP' } as bs = applyArgsHandles rf as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [applyArgsHandles]
  | cons a as ih =>
    cases bs with
    | nil => simp [applyArgsHandles]
    | cons b bs =>
      simp only [applyArgsHandles, consumeVarHandles]
      split <;> simp [ih bs]
theorem count_bvs_le_applyArgsHandles {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt (eraseCloFrame rf) (eraseCloState σ)) (hcl : CleanVars rf.ctx)
    {as : List LcArg} (hans : argsNonScalar rf.ctx as = true) {ctx1 : RcCtx}
    (ha : rf.ctx.applyArgs as (List.replicate as.length false) = .ok ctx1)
    {bvs : List (BitVec 64)} (hbvs : rf.envH.evalObjArgs as = some bvs) :
    (∀ y ∈ σ.objs, y.Wf → 0 < y.rc.toInt →
      bvs.count y.addr = (applyArgsHandles rf as (List.replicate as.length false)).count y.addr) ∧
    (∀ a ∈ bvs, a = 1#64 ∨ ∃ vz ∈ rf.ctx.vars, vz.isLive = true ∧ !vz.ty.isScalar = true ∧
      rf.envH vz.id = some (vz.ty, Word.i64 a)) := by
  have hclean_vars : ∀ v ∈ rf.ctx.vars, v.isLive = true → !v.ty.isScalar = true →
      ∀ bv, rf.envH v.id = some (v.ty, Word.i64 bv) → (v.noRc = true → (bv &&& 1#64) ≠ 0#64) ∧
        (v.persistent = true → (bv &&& 1#64) = 0#64 → ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32) := by
    intro v hv hl hns bv hev
    have hns' : ¬v.ty.isScalar = true := by simpa using hns
    obtain ⟨_, w, _, hw, _, hnon⟩ := hinv.2.2.2.1 v hv hl
    change rf.envH v.id = some (v.ty, w) at hw; rw [hev] at hw; cases hw
    obtain ⟨bv', hweq, hno, hps, _, _⟩ := hnon hns'; cases hweq
    exact ⟨hno, fun hp hb0 => mem_eraseCloObj_addr_rc_eq_iff.mp (hps hp hb0)⟩
  have hnodup_objs : (σ.objs.map LcnfObj.addr).Nodup := by
    have := hinv.1.2; dsimp only [eraseCloState] at this; rwa [map_addr_eraseCloObj] at this
  have hlive_all := applyArgs_var_live (ctx := rf.ctx) hinv.2.1 hcl ha
  clear ha
  induction as generalizing bvs with
  | nil =>
    simp only [HValEnv.evalObjArgs, Option.some.injEq] at hbvs; subst hbvs
    exact ⟨fun _ _ _ _ => rfl, fun _ h => nomatch h⟩
  | cons a as ih =>
    simp only [argsNonScalar, List.all_cons, Bool.and_eq_true] at hans
    simp only [HValEnv.evalObjArgs] at hbvs
    cases h1 : (rf.envH.evalArgAt a .tobject).bind Word.toBV64? with
    | none => simp [h1] at hbvs
    | some b =>
      cases h2 : rf.envH.evalObjArgs as with
      | none => simp [h1, h2] at hbvs
      | some bs =>
        simp only [h1, h2, Option.some.injEq] at hbvs; subst hbvs
        obtain ⟨ih_cnt, ih_mem⟩ :=
          ih hans.2 h2 (fun u hu => hlive_all u (List.mem_cons_of_mem _ hu))
        have ha_info : b = 1#64 ∧ (a = .erased ∨ True) ∨
            ∃ z vz, a = .var z ∧ rf.ctx.get? z = some vz ∧ vz.isLive = true ∧
              !vz.ty.isScalar = true ∧ rf.envH vz.id = some (vz.ty, Word.i64 b) := by
          rcases hlive_all a List.mem_cons_self with rfl | ⟨z, vz, rfl, hgz, hzl⟩
          · simp only [HValEnv.evalArgAt, LcTy.isScalar, LcTy.toTTy, LcTy.width, Option.bind_some,
              Word.toBV64?, Option.some.injEq] at h1
            exact Or.inl ⟨h1.symm, Or.inl rfl⟩
          · dsimp only at hans
            have hns_z : !vz.ty.isScalar = true := by rw [hgz] at hans; exact hans.1
            simp only [HValEnv.evalArgAt] at h1
            cases hhz : rf.envH z with
            | none => simp [hhz] at h1
            | some tw =>
              rcases tw with ⟨tz, wz⟩; simp only [hhz] at h1
              by_cases hteq : wz.1 = LcTy.tobject.toTTy
              · simp only [hteq, ↓reduceIte, Option.bind_some] at h1
                rcases wz with ⟨t_wz, v_wz⟩
                dsimp only [LcTy.toTTy, LcTy.width] at hteq; subst hteq
                simp only [Word.toBV64?, Option.some.injEq] at h1; subst h1
                obtain ⟨_, w_inv, _, hw_inv, _, _⟩ := hinv.2.2.2.1 vz (RcCtx.get?_mem hgz).1 hzl
                change rf.envH vz.id = some (vz.ty, w_inv) at hw_inv
                rw [(RcCtx.get?_mem hgz).2, hhz] at hw_inv; cases hw_inv
                exact Or.inr ⟨z, vz, rfl, hgz, hzl, hns_z,
                  by rw [(RcCtx.get?_mem hgz).2]; exact hhz⟩
              · simp [hteq] at h1
        refine ⟨fun y hy hywf hypos => ?_, fun u hu => ?_⟩
        · simp only [List.length_cons, List.replicate_succ, applyArgsHandles, ↓reduceIte,
            Bool.false_eq_true, List.count_cons, List.count_append]
          have htail := ih_cnt y hy hywf hypos
          have hy_even : (y.addr &&& 1#64) = 0#64 := obj_addr_and1_zero hywf
          cases a with
          | erased =>
            rcases ha_info with ⟨rfl, _⟩ | ⟨_, _, h, _⟩
            · have hne : (1#64 == y.addr) = false := beq_false_of_ne fun heq => by
                rw [← heq] at hy_even; revert hy_even; decide
              dsimp only
              simp only [hne, Bool.false_eq_true, ↓reduceIte, List.count_nil, Nat.zero_add,
                Nat.add_zero]
              exact htail
            · cases h
          | var z =>
            rcases ha_info with ⟨rfl, _⟩ | ⟨z', vz, heqz, hgz, hzl, hnsz, hhz⟩
            · cases h : rf.ctx.get? z with
              | none =>
                have hne : (1#64 == y.addr) = false := beq_false_of_ne fun heq => by
                  rw [← heq] at hy_even; revert hy_even; decide
                dsimp only; simp [consumeVarHandles, h, hne, htail]
              | some vz0 =>
                rcases hlive_all (.var z) List.mem_cons_self with h0 | ⟨_, vz1, heq1, hg1, hl1⟩
                · cases h0
                · cases heq1
                  obtain ⟨_, w1, _, hw1, _, _⟩ := hinv.2.2.2.1 vz1 (RcCtx.get?_mem hg1).1 hl1
                  change rf.envH vz1.id = some (vz1.ty, w1) at hw1
                  rw [(RcCtx.get?_mem hg1).2] at hw1
                  have hb1 : w1 = Word.i64 1#64 := by
                    simp only [HValEnv.evalArgAt, hw1] at h1
                    split at h1
                    · rcases w1 with ⟨tw1, vw1⟩
                      dsimp only [LcTy.toTTy, LcTy.width] at *; subst ‹tw1 = _›
                      simp only [Option.bind_some, Word.toBV64?, Option.some.injEq] at h1
                      subst h1; rfl
                    · simp at h1
                  rw [hb1] at hw1
                  have hne : (1#64 == y.addr) = false := beq_false_of_ne fun heq => by
                    rw [← heq] at hy_even; revert hy_even; decide
                  have hc0 : (consumeVarHandles rf z 1).count y.addr = 0 := by
                    unfold consumeVarHandles; rw [hg1, hw1]
                    simp only [Word.toBV64?, Word.i64]
                    split
                    · rfl
                    · have hodd : (1#64 &&& 1#64 == 0#64) = false := by decide
                      rw [hodd]; rfl
                  dsimp only
                  simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hc0, Nat.zero_add]
                  exact htail
            · cases heqz
              have hzm := (RcCtx.get?_mem hgz).1
              have hzid := (RcCtx.get?_mem hgz).2
              obtain ⟨hno_z, hps_z⟩ := hclean_vars vz hzm hzl hnsz b hhz
              by_cases hby : y.addr = b
              · subst hby
                have hzn0 : vz.noRc = false := by
                  cases h : vz.noRc with
                  | false => rfl
                  | true => exact absurd hy_even (hno_z h)
                have hzp0 : vz.persistent = false := by
                  cases h : vz.persistent with
                  | false => rfl
                  | true =>
                    obtain ⟨o0, ho0, hoa0, hrc0⟩ := hps_z h hy_even
                    have := obj_eq_of_addr_nodup hnodup_objs hy ho0 hoa0.symm
                    subst this; rw [hrc0] at hypos; simp at hypos
                have hch : consumeVarHandles rf z 1 = [y.addr] := by
                  rw [hzid] at hhz
                  simp [consumeVarHandles, hgz, hzn0, hzp0, hhz, Word.toBV64?, Word.i64, hy_even]
                dsimp only; rw [hch]
                simp only [beq_self_eq_true, ↓reduceIte, List.count_cons_self, List.count_nil]
                omega
              · have hne_b : (b == y.addr) = false := beq_false_of_ne (Ne.symm hby)
                have hc0 : (consumeVarHandles rf z 1).count y.addr = 0 := by
                  rw [hzid] at hhz
                  unfold consumeVarHandles; rw [hgz, hhz]
                  simp only [Word.toBV64?, Word.i64]
                  split
                  · rfl
                  · split
                    · dsimp only [List.replicate]; simp [List.count_cons, hne_b]
                    · rfl
                dsimp only
                simp only [hne_b, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hc0, Nat.zero_add]
                exact htail
        · rcases List.mem_cons.mp hu with rfl | hus
          · rcases ha_info with ⟨rfl, _⟩ | ⟨z, vz, _, hgz, hzl, hnsz, hhz⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨vz, (RcCtx.get?_mem hgz).1, hzl, hnsz, hhz⟩
          · exact ih_mem u hus
theorem nonPersistRefs_eq_zero_of_all_ho {objs : List LcnfObj} {a : BitVec 64}
    (h : ∀ q ∈ objs, q.rc ≠ 0#32 → ¬a ∈ q.childFields) : nonPersistRefs objs a = 0 := by
  induction objs with
  | nil => simp [nonPersistRefs]
  | cons q rest ih =>
    rw [nonPersistRefs_cons, ih (fun r hr => h r (List.mem_cons_of_mem q hr))]
    by_cases hq : q.rc = 0#32
    · simp [hq]
    · simp [hq, List.count_eq_zero.mpr (h q List.mem_cons_self hq)]
theorem mem_frameHandles_put_fresh_ho {ctx : RcCtx} {envH : HValEnv}
    {extH ghostH : List (BitVec 64)} {x : Nat} {vx : RcVar} {w : Word}
    (hnd : (ctx.vars.map RcVar.id).Nodup) (hfr : binderFreshOwned ctx x = true)
    (hxid : vx.id = x) {r : BitVec 64} (hr : r ∈ localHandles ctx envH ++ extH ++ ghostH) :
    r ∈ localHandles (ctx.put vx) (envH.set x vx.ty w) ++ extH ++ ghostH := by
  simp only [List.mem_append] at hr ⊢
  rcases hr with (h1 | h2) | h3
  · left; left
    have hperm := (localHandles_put_perm hnd (envH.set x vx.ty w) vx).count_eq r
    have hlex : localHandlesExcept ctx (envH.set x vx.ty w) x =
        localHandlesExcept ctx envH x :=
      localHandlesExcept_congr_env x (fun y hy => by simp [HValEnv.set, hy])
    have hfr_p := (localHandlesExcept_fresh_perm (envH := envH) hnd hfr).count_eq r
    rw [← List.count_pos_iff] at h1 ⊢
    rw [List.count_append, hxid, hlex] at hperm
    omega
  · left; right; exact h2
  · right; exact h3
theorem count_localHandlesExcept_put_fresh_ne_ho {ctx : RcCtx}
    (hnd : (ctx.vars.map RcVar.id).Nodup)
    {envH : HValEnv} {x : Nat} (hfr : binderFreshOwned ctx x = true)
    {vx : RcVar} (hxid : vx.id = x)
    {w : Word} {p : BitVec 64} (hw_p : varHandles (envH.set x vx.ty w) vx = [p])
    {s : Nat} (hne : s ≠ x) {vt : RcVar} (hgs : ctx.get? s = some vt)
    {a : BitVec 64} (hne_p : a ≠ p) :
    List.count a (localHandlesExcept (ctx.put vx) (envH.set x vx.ty w) s) =
      List.count a (localHandlesExcept ctx envH s) := by
  let envH' := envH.set x vx.ty w
  have hnd' : ((ctx.put vx).vars.map RcVar.id).Nodup := RcCtx.put_nodup hnd vx
  have hvt_mem := (RcCtx.get?_mem hgs).1
  have hvt_id := (RcCtx.get?_mem hgs).2
  have hvt_mem' : vt ∈ (ctx.put vx).vars :=
    (RcCtx.put_mem_iff hnd).mpr (Or.inr ⟨hvt_mem, by simpa [hxid, hvt_id] using hne⟩)
  have hc_all' := localHandles_count_eq_add hnd' envH' hvt_mem' a
  have hc_all := localHandles_count_eq_add hnd envH hvt_mem a
  have hc_put := localHandles_put_perm hnd envH' vx
  have hvh_vt : varHandles envH' vt = varHandles envH vt := by
    simp only [varHandles, envH', HValEnv.set, hvt_id, hne, ↓reduceIte]
  have hlex_x : List.count a (localHandlesExcept ctx envH' x) =
      List.count a (localHandles ctx envH) := by
    rw [localHandlesExcept_congr_env (envH := envH) (envH' := envH') x
      (fun y hy => by simp [envH', HValEnv.set, hy])]
    exact (localHandlesExcept_fresh_perm hnd hfr).count_eq a
  have hvh_vx : List.count a (varHandles envH' vx) = 0 := by
    simp [envH', hw_p, hne_p.symm]
  have hc_p := hc_put.count_eq a
  rw [List.count_append, hxid, hvh_vx, Nat.zero_add, hlex_x] at hc_p
  rw [hvt_id] at hc_all' hc_all
  rw [hvh_vt] at hc_all'
  change List.count a (localHandlesExcept (ctx.put vx) envH' s) =
    List.count a (localHandlesExcept ctx envH s)
  omega
theorem sharedPredInv_pap_alloc {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hrc : RcInvWith ct rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    {as : List LcArg} {ctx1 : RcCtx}
    (ha : rf.ctx.applyArgs as (List.replicate as.length false) = Except.ok ctx1)
    (hsh_as : argsNoSharedTarget rf.ctx as (List.replicate as.length false) = true)
    (hns : argsNonScalar rf.ctx as = true) {x : Nat} (hfr : binderFreshOwned rf.ctx x = true)
    {vx : RcVar} (hxid : vx.id = x) {p : BitVec 64} (hp_fr : ∀ o ∈ σ.objs, o.addr ≠ p)
    {newObj : LcnfObj} (hnrc : newObj.rc = 1#32) {bvs : List (BitVec 64)}
    (hncf : newObj.childFields = bvs) (hev : rf.envH.evalObjArgs as = some bvs)
    (hvh_x : varHandles (rf.envH.set x vx.ty (Word.i64 p)) vx = [p]) {pv_h : PVal} :
    let rf' : RcFrame :=
      { ctx := ctx1.put vx, envP := rf.envP.set x pv_h,
        envH := rf.envH.set x vx.ty (Word.i64 p), extH := rf.extH, ghostH := rf.ghostH }
    SharedPredInv rf' (newObj :: σ.objs) := by
  intro rf' pr hpr vb vt hgb hgt hbl hsno hsps
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  have hstep1 := rcInv_applyArgs_step hinv_e hclean hpo ha hsh_as
  have hperm1 := hstep1.1
  have hspi1 := (sharedPredInv_eraseClo_iff (rf := { rf with ctx := ctx1 })
    (objs := σ.objs)).mp hstep1.2.1.2.2.2.2
  have hfr1 := binderFreshOwned_applyArgs_nodup hfr hrc_iff.2.1 ha
  have hne_pr : pr.1 ≠ x ∧ pr.2 ≠ x := by
    have ha' := hfr1
    simp only [binderFreshOwned, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at ha'
    exact ha'.1.2 pr hpr
  have hnd1 : (ctx1.vars.map RcVar.id).Nodup := hstep1.2.1.2.1
  have hgb1 : ctx1.get? pr.1 = some vb := by
    rw [RcCtx.put_get? hnd1] at hgb
    simpa [hxid, beq_false_of_ne hne_pr.1] using hgb
  have hgt1 : ctx1.get? pr.2 = some vt := by
    rw [RcCtx.put_get? hnd1] at hgt
    simpa [hxid, beq_false_of_ne hne_pr.2] using hgt
  have hsp1 := hspi1 pr hpr vb vt hgb1 hgt1 hbl hsno hsps
  have hpenv_eq : (rf'.envP pr.1).bind PVal.tag? = (rf.envP pr.1).bind PVal.tag? := by
    simp [rf', PValEnv.set, hne_pr.1]
  have hhenv_eq : rf'.envH pr.2 = rf.envH pr.2 := by
    simp [rf', HValEnv.set, hne_pr.2]
  rw [hpenv_eq, hhenv_eq]
  obtain ⟨hle_bvs, _⟩ := count_bvs_le_applyArgsHandles hinv_e hclean hns ha hev
  refine ⟨fun htag => ?_, fun htag hspos => ?_⟩
  · obtain ⟨bvs_t, henvt, hevt, hrest⟩ := hsp1.1 htag
    refine ⟨bvs_t, henvt, hevt, fun hspos => ?_⟩
    obtain ⟨hc0, o_s, ho_s, ho_sa, ho_src⟩ := hrest hspos
    have hne_p : bvs_t ≠ p := by rw [← ho_sa]; exact hp_fr o_s ho_s
    have hc_lex := count_localHandlesExcept_put_fresh_ne_ho hnd1 hfr1 hxid hvh_x
      hne_pr.2 hgt1 hne_p
    have hwf_all := hrc_iff.1.1.2.1
    have ho_pos : 0 < o_s.rc.toInt :=
      rc_toInt_pos_of_ne_zero (hwf_all o_s ho_s).2.2.1
        (fun h0 => by rw [h0] at ho_src; simp at ho_src; omega)
    have hprops := applyArgs_ctx_props hrc_iff.2.1 ha
    have hpr_orig : pr ∈ rf.ctx.sharedPreds := hprops.2.1 pr hpr
    have hno_sh_tgt : (as.zip (List.replicate as.length false)).all (fun p =>
        if p.2 = true then true else
          match p.1 with | .erased => true | .var z => (z != pr.2)) = true := by
      simp only [argsNoSharedTarget, List.all_eq_true] at hsh_as ⊢
      intro q hq
      have hq' := hsh_as q hq
      cases hq2 : q.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [hq2, Bool.false_eq_true, ↓reduceIte] at hq'
        cases hq1 : q.1 with
        | erased => simp
        | var z =>
          simp only [hq1, List.all_eq_true] at hq'
          have hq_pr := hq' pr hpr_orig
          simp only [bne_iff_ne] at hq_pr ⊢
          exact Ne.symm hq_pr
      · simp
    obtain ⟨vb0, hvb0_m, hid1, _, hl1, _, _, _, _⟩ := hprops.2.2.2 vb (RcCtx.get?_mem hgb1).1
    have hgb0 : rf.ctx.get? pr.1 = some vb0 := by
      have h := (RcCtx.mem_get?_iff hrc_iff.2.1).mpr hvb0_m
      rwa [← hid1, (RcCtx.get?_mem hgb1).2] at h
    obtain ⟨vt0, hvt0_m, hid2, _, _, _, _, _, _⟩ := hprops.2.2.2 vt (RcCtx.get?_mem hgt1).1
    have hgt0 : rf.ctx.get? pr.2 = some vt0 := by
      have h := (RcCtx.mem_get?_iff hrc_iff.2.1).mpr hvt0_m
      rwa [← hid2, (RcCtx.get?_mem hgt1).2] at h
    have hsame_vt := applyArgs_unconsumed_var_same hrc_iff.2.1 hno_sh_tgt ha hgt0 hgt1
    have hvh_vt_eq : varHandles rf.envH vt = varHandles rf.envH vt0 := by
      simp only [varHandles, (RcCtx.get?_mem hgt1).2, (RcCtx.get?_mem hgt0).2,
        hsame_vt.1, hsame_vt.2.1, hsame_vt.2.2.1, hsame_vt.2.2.2.1]
    have hc_orig := (hrc_iff.2.2.2.2 pr hpr_orig vb0 vt0 hgb0 hgt0 (hl1 hbl)
      (hsame_vt.2.1 ▸ hsno) (hsame_vt.2.2.1 ▸ hsps)).1 htag
    obtain ⟨bvs_t0, henvt0, _, hrest0⟩ := hc_orig
    rw [henvt] at henvt0; injection henvt0 with htv0
    have hbvs_eq : bvs_t0 = bvs_t := by
      have h := congrArg Prod.snd htv0; cases h; rfl
    rw [hbvs_eq] at hrest0
    obtain ⟨hc0_orig, _⟩ := hrest0 (hsame_vt.1 ▸ hspos)
    have hc_perm := hperm1.count_eq bvs_t
    dsimp only [eraseCloFrame] at hc_perm
    rw [applyArgsHandles_envP] at hc_perm
    have hc_add0 := localHandles_count_eq_add hrc_iff.2.1 rf.envH (RcCtx.get?_mem hgt0).1 bvs_t
    have hc_add1 := localHandles_count_eq_add hnd1 rf.envH (RcCtx.get?_mem hgt1).1 bvs_t
    rw [(RcCtx.get?_mem hgt0).2] at hc_add0
    rw [(RcCtx.get?_mem hgt1).2, hvh_vt_eq] at hc_add1
    have hc_app0 :
        List.count bvs_t (applyArgsHandles rf as (List.replicate as.length false)) = 0 := by
      simp only [List.count_append] at hc0_orig hc_perm ⊢; omega
    have hc_bvs : List.count bvs_t bvs = 0 := by
      have hle := hle_bvs o_s ho_s (hwf_all o_s ho_s) ho_pos
      rw [ho_sa] at hle; omega
    have hnpre_cons : nonPersistRefs (newObj :: σ.objs) bvs_t =
        nonPersistRefs σ.objs bvs_t + List.count bvs_t bvs := by
      have hrc_ne : ¬newObj.rc = 0#32 := by rw [hnrc]; decide
      rw [nonPersistRefs_cons]; simp only [hrc_ne, ↓reduceIte, hncf]; omega
    refine ⟨?_, o_s, List.mem_cons_of_mem newObj ho_s, ho_sa, ho_src⟩
    simp only [rf', List.count_append] at hc0 ⊢; rw [hc_lex, hnpre_cons, hc_bvs]
    omega
  · obtain ⟨bvs_t, henvt, hevt, o_s, ho_s, ho_sa, horc⟩ := hsp1.2 htag hspos
    exact ⟨bvs_t, henvt, hevt, o_s, List.mem_cons_of_mem newObj ho_s, ho_sa, horc⟩
/-- Step simulation for `LcVal.pap f as` under `RcInvWith ct`. -/
theorem pap_step {m : LcModule} {ct : CloTab} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {ty : LcTy}
    {f : String} {as : List LcArg} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpapCompat : ∀ g : String, HSpec.le (hPapSpec ct g) (Δh (papSym g)))
    (hpvwf : perceusHoValWf (mkRcModEnv m) ct rf.ctx x ty (.pap f as) = true)
    (hsv : valScalarWfHo sm ty (.pap f as) = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.pap f as) = .ok ctx')
    (hpr : PRValWpHo m (mkRcModEnv m) ct Δr ρP ty (.pap f as) rem wr rcr K Xp)
    (hrc : RcInvWith ct rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbp : SharedBoolPreds rf.ctx) (hex : ExclCtorHeap rf)
    (hsh : ShadowOk sm rf.ctx ρP rf.envP) (hsmwf : ShadowSmWf sm)
    (hres : ResStateInv σ rem wr rcr)
    (hcont : ∀ {rf' : RcFrame} {σ' : HState} {sm' : List (Nat × Nat × List Bool)}
      {ρP' : PValEnv} {rem' wr' rcr' : Nat} {pv : PVal} {rw : Word}, K pv rem' wr' rcr' →
      rf'.ctx = ctx' → rf'.extH = rf.extH → rf'.envH = rf.envH.set x ty rw → ρP' = ρP.set x pv →
      (∀ z, z ≠ x → rf'.envP z = rf.envP z ∧ rf'.envH z = rf.envH z ∧ ρP' z = ρP z) →
      sm' = sm.filter (·.1 != x) →
      RcInvWith ct rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem' wr' rcr' → Kh rw σ') :
    HVal.wp Δh rt rf.envH ty (.pap f as) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hnd0 := hrc_iff.2.1
  have hwf_all := hrc_iff.1.1.2.1
  have hrc_e := rcInv_erased_of_rcInvWith hrc
  unfold perceusHoValWf at hpvwf; simp only [Bool.and_eq_true] at hpvwf
  rcases hpvwf with ⟨⟨⟨⟨hfr, htynrc⟩, hlu_m⟩, hans⟩, hnost⟩
  cases hlu : ct.lookup f with
  | none => simp [hlu] at hlu_m
  | some fa =>
    rcases fa with ⟨fid, arity⟩
    cases hfd : (mkRcModEnv m).decls.find? (·.1 == f) with
    | none => simp [hlu, hfd] at hlu_m
    | some dinfo =>
      rcases dinfo with ⟨_, _, pts, _, _⟩
      simp only [hlu, hfd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlu_m
      rcases hlu_m with ⟨⟨hpts_ar, has_lt⟩, har_max⟩
      have hge_f : ¬(as.length ≥ pts.length) := by omega
      unfold checkVal at hcv
      simp only [hfd, hge_f, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hcv
      cases happ : rf.ctx.applyArgs as (List.replicate as.length false) with
      | error _ => rw [happ] at hcv; cases hcv
      | ok ctx1 =>
        rw [happ] at hcv; cases hcv
        dsimp only [PRValWpHo] at hpr
        rw [hlu] at hpr
        cases hevp : ρP.evalArgs as with
        | none => simp [hevp] at hpr
        | some pvs =>
          simp only [hevp] at hpr
          rcases hpr with ⟨hpvs_lt, _, hbytes, h1wr, hK⟩
          have hlive := applyArgs_var_live hnd0 hcl happ
          have hl_eval : ∀ a ∈ as, argIsLiveHo rf.ctx a := by
            intro a ha
            rcases hlive a ha with rfl | ⟨z, v, rfl, hgz, hlv⟩
            · trivial
            · exact ⟨v, hgz, hlv⟩
          have hinit : ∀ a ∈ as, argScalarInit sm a = true :=
            List.all_eq_true.mp (by simpa [valScalarWfHo] using hsv)
          have hevp_rf : rf.envP.evalArgs as = some pvs := by
            rw [← shadowOk_evalArgs_init hsh hinit hl_eval]; exact hevp
          obtain ⟨bvs, hev_obj, hev_own, hfrep⟩ :=
            evalObjArgs_sim_ho hrc_iff.2.2.2.1 hans hl_eval hevp_rf
          have hbvs_len : bvs.length = pvs.length := (objFieldsRepWith_length hfrep).symm
          let sz := 24 + 8 * bvs.length
          have hsz_eq : 24 + 8 * pvs.length = sz := by simp [sz, hbvs_len]
          have hcan : canAllocBytes σ.st sz := Or.inr (Nat.le_trans (hsz_eq ▸ hbytes) hres.1)
          dsimp only [HVal.wp]; simp only [hev_own]
          refine ⟨Kh, Xh, hpapCompat f _ σ Kh Xh ⟨fid, arity, bvs, hlu, rfl,
            hbvs_len ▸ hpvs_lt, har_max, hcan, ?_⟩, fun _ _ h => h, fun _ _ h => h⟩
          intro p st' hpne hpmod hpfresh hpmeta _ hprem
          let newObj : LcnfObj :=
            { addr := p, rc := 1#32, csSz := sz, other := 0, tag := closureTag,
              funId := BitVec.ofNat 64 fid, arity := arity, fields := bvs }
          let σ' : HState := { σ with st := st', objs := newObj :: σ.objs }
          let pv_clo := PVal.clo f arity pvs
          let vx : RcVar :=
            { id := x, ty := ty, noRc := !ty.needsRc,
              persistent := if (!ty.needsRc) = true then false else false,
              owned := if (!ty.needsRc || false) = true then 0 else 1,
              excl := if (!ty.needsRc || false) = true then false else true,
              resetTok := if (!ty.needsRc || false) = true then false else false }
          have hput_eq : ctx1.bindOwned x ty true = ctx1.put vx := by
            simp [RcCtx.bindOwned, vx, htynrc]
          let rf' : RcFrame :=
            { ctx := ctx1.put vx, envP := rf.envP.set x pv_clo,
              envH := rf.envH.set x vx.ty (Word.i64 p), extH := rf.extH, ghostH := rf.ghostH }
          have hnew_wf : newObj.Wf := by
            have htot : newObj.totalBytes = sz := by
              simp [newObj, LcnfObj.totalBytes, closureTag, arrayTag, sarrayTag, stringTag, mpzTag]
            unfold LcnfObj.Wf; rw [htot]; dsimp only [newObj]; simp only [↓reduceIte]
            refine ⟨hpne, hpmod, by decide, by omega, by decide, by decide, ?_, ?_, ?_,
              by omega, by omega, Nat.le_refl _, by omega⟩
            · simp [rtMinObjBytes]; omega
            · simp [rtMaxObjBytes]; omega
            · omega
          have hnew_cf : newObj.childFields = bvs := by
            simp [newObj, LcnfObj.childFields]
          have hch_mem :
              ∀ fld ∈ newObj.childFields, fld &&& 1#64 = 0#64 → ∃ q ∈ σ.objs, q.addr = fld := by
            intro fld hfld hev
            rw [hnew_cf] at hfld
            obtain ⟨idx_f, hidx_f, hget_f⟩ := List.mem_iff_getElem.mp hfld
            have hrep_f := objFieldsRepWith_getElem hfrep
              (hi := by rw [← hbvs_len]; exact hidx_f) (hb := hidx_f)
            rw [← hget_f]
            exact objRepWith_even_mem hrep_f (hget_f ▸ hev)
          have hres' : ResStateInv σ' (rem - (24 + 8 * pvs.length)) (wr - 1) rcr := by
            rw [hsz_eq]
            exact resStateInv_fresh_alloc hres (hsz_eq ▸ hbytes) h1wr (newObj := newObj) rfl hprem
              (scrLimbs' := σ.scrLimbs) (by simp [RtC0State.workCap, hpmeta.2.2.2.2.2.1])
          have hbn := bigNumRtWf_of_preservesMeta hrc_iff.1.1.1 hpmeta
          have hheap' : HeapClean rt σ' :=
            heapClean_fresh_alloc hrc_iff.1 hbn hnew_wf
              (show newObj.rc.toNat < 2 ^ 31 - 1 from by dsimp only [newObj]; decide) hpfresh
              (Nat.le_trans (Nat.le_add_right _ _) hres'.2.1) hch_mem
          obtain ⟨hperm1, hinv1_e, hclean1, hpo1⟩ := rcInv_applyArgs_step hrc_e hcl hpo happ hnost
          have hinv1 : RcInvWith ct rt { rf with ctx := ctx1 } σ :=
            rcInvWith_of_rcInv_erased hrc_iff.1 hinv1_e fun u hu hlu_u => by
              have hprops := applyArgs_ctx_props hnd0 happ
              have hl0 := (hprops.1 u.id).2 (by
                rw [rcCtx_get?_of_mem (applyArgs_nodup hnd0 happ) hu]; simp [hlu_u])
              cases hg0 : rf.ctx.get? u.id with
              | none => simp [hg0] at hl0
              | some u0 =>
                simp only [hg0, Option.map_some, Option.some.injEq] at hl0
                have hty_eq : u.ty = u0.ty := by
                  have ht := (hprops.1 u.id).1
                  rw [rcCtx_get?_of_mem (applyArgs_nodup hnd0 happ) hu, hg0] at ht
                  exact Option.some.inj ht
                obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
                  (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0
                rw [(RcCtx.get?_mem hg0).2] at hPu hHu
                exact ⟨pu, wu, hPu, hty_eq ▸ hHu, hty_eq ▸ hvru⟩
          have hnd1 := (rcInvWith_iff.mp hinv1).2.1
          have hfr1 := binderFreshOwned_applyArgs_nodup hfr hnd0 happ
          have hfrep' : objFieldsRepWith ct pvs bvs σ'.objs :=
            objFieldsRepWith_mono_pred
              (fun o ho howf _ => ⟨o, List.mem_cons_of_mem newObj ho, objDataEq_refl o howf⟩)
              (fun _ _ _ _ _ _ _ => trivial) hfrep (fun _ _ _ => trivial)
          have hev_p : p &&& 1#64 = 0#64 := bv64_and1_zero_of_mod8_val hpmod
          have hty_ns : ty.isScalar = false := by
            cases ty <;> simp_all [LcTy.isScalar, LcTy.needsRc]
          have hty_nt : ty ≠ .tagged := (ty_needsRc_ne_tagged htynrc).1
          have hct_ne : ct.isEmpty = false := by
            cases ct with | nil => simp at hlu | cons _ _ => rfl
          have hobj_clo : ObjRepWith ct pv_clo p σ'.objs := by
            dsimp only [pv_clo, ObjRepWith]
            rw [ite_eq_right (by simp [hct_ne])]
            exact ⟨fid, hlu, hpvs_lt, har_max, newObj, List.mem_cons_self, rfl, hnew_wf,
              rfl, rfl, rfl, hfrep'⟩
          have hvr_clo : ValRepWith ct ty pv_clo (Word.i64 p) σ'.objs := by
            rw [valRepWith_iff]; simp only [hty_ns, Bool.false_eq_true, ↓reduceIte]
            exact ⟨p, rfl, hobj_clo, fun _ => hev_p, fun h => absurd h hty_nt⟩
          have hcv_vx : CleanVar vx := by simpa [vx] using cleanVar_bindOwned x ty true false
          have hvh_vx : varHandles (rf.envH.set x vx.ty (Word.i64 p)) vx = [p] := by
            simp [varHandles, vx, htynrc, HValEnv.set, hev_p, Word.toBV64?, Word.i64]
          have hvarX : VarInvWith ct vx rf' σ'.objs := by
            rw [varInvWith_iff]
            intro _
            refine ⟨pv_clo, Word.i64 p, by dsimp only [rf']; simp [vx, PValEnv.set],
              by dsimp only [rf']; simp [vx, HValEnv.set], hvr_clo, fun _ => ?_⟩
            refine ⟨p, rfl, fun h => by simp [vx, htynrc] at h,
              fun h => by simp [vx, htynrc] at h,
              fun _ => ⟨by simp [vx, htynrc], by simp [vx, htynrc], by simp [vx, htynrc],
                fun _ => ⟨newObj, List.mem_cons_self, rfl, rfl⟩⟩,
              fun _ _ h => by simp [vx] at h⟩
          obtain ⟨hle_bvs, hbvs_vars⟩ := count_bvs_le_applyArgsHandles hrc_e hcl hans happ hev_obj
          have hnotSelf : p ∉ newObj.childFields := by
            rw [hnew_cf]
            intro hm
            obtain ⟨q, hq, hqa⟩ := hch_mem p (by rw [hnew_cf]; exact hm) hev_p
            exact hpfresh q hq hqa
          have hhs1 : HandlesRcSound
              (localHandles ctx1 rf.envH ++ rf.extH ++ rf.ghostH) σ.objs :=
            (rcInvWith_iff.mp hinv1).2.2.1
          have hhs' : HandlesRcSound
              (varHandles (rf.envH.set x vx.ty (Word.i64 p)) vx ++
                localHandles ctx1 rf.envH ++ rf.extH ++ rf.ghostH) σ'.objs := by
            refine ⟨?_, ?_⟩
            · intro q hq hq0 fld hfld hevf
              rcases List.mem_cons.mp hq with rfl | hq_old
              · cases hq0
              · obtain ⟨t, ht, hta, htrc0⟩ := hrc_iff.2.2.1.1 q hq_old hq0 fld hfld hevf
                exact ⟨t, List.mem_cons_of_mem newObj ht, hta, htrc0⟩
            · intro y hy hypos
              rcases List.mem_cons.mp hy with rfl | hy_old
              · have hno_in_old :
                    List.count p (localHandles ctx1 rf.envH ++ rf.extH ++ rf.ghostH) = 0 := by
                  rw [List.count_eq_zero]
                  intro hmem
                  simp only [List.mem_append] at hmem
                  rcases hmem with (h1 | h2) | h3
                  · obtain ⟨q_e, hq_e, hqa_e⟩ := handlesInHeap_localHandles hinv1_e hclean1 p h1
                    obtain ⟨q, hq, hqa⟩ := mem_eraseCloObj_addr_iff.mp ⟨q_e, hq_e, hqa_e⟩
                    exact hpfresh q hq hqa
                  · obtain ⟨q, hq, hqa⟩ := hhih p (List.mem_append.mpr (Or.inl h2))
                    exact hpfresh q hq hqa
                  · obtain ⟨q, hq, hqa⟩ := hhih p (List.mem_append.mpr (Or.inr h3))
                    exact hpfresh q hq hqa
                have hno_in_objs : ∀ q ∈ σ.objs, q.rc ≠ 0#32 → ¬p ∈ q.childFields := by
                  intro q hq _ hmem
                  obtain ⟨t, ht, hta⟩ := hrc_iff.1.1.2.2.1 q hq p hmem hev_p
                  exact hpfresh t ht hta
                have hnew_rc_ne : newObj.rc ≠ 0#32 := by dsimp only [newObj]; decide
                have hnpre_new : nonPersistRefs (newObj :: σ.objs) p = 0 := by
                  rw [nonPersistRefs_cons]
                  split
                  · exact absurd ‹_› hnew_rc_ne
                  · simp [List.count_eq_zero.mpr hnotSelf,
                      nonPersistRefs_eq_zero_of_all_ho hno_in_objs]
                have hc_vh :
                    List.count p (varHandles (rf.envH.set x vx.ty (Word.i64 p)) vx) = 1 := by
                  rw [hvh_vx]; simp
                have hrc1_nat : newObj.rc.toNat = 1 := rfl
                have hna : newObj.addr = p := rfl
                simp only [List.count_append] at hno_in_old ⊢
                rw [hna, hrc1_nat, hc_vh, hnpre_new]; omega
              · have hne_p : y.addr ≠ p := hpfresh y hy_old
                have hc_vh :
                    List.count y.addr (varHandles (rf.envH.set x vx.ty (Word.i64 p)) vx) = 0 := by
                  rw [hvh_vx, List.count_eq_zero]
                  intro hm; simp only [List.mem_singleton] at hm; exact hne_p hm
                have hnew_rc_ne : newObj.rc ≠ 0#32 := by dsimp only [newObj]; decide
                have hnpre_y : nonPersistRefs (newObj :: σ.objs) y.addr =
                    List.count y.addr bvs + nonPersistRefs σ.objs y.addr := by
                  rw [nonPersistRefs_cons]
                  split
                  · exact absurd ‹_› hnew_rc_ne
                  · rw [hnew_cf]
                have horig := hrc_iff.2.2.1.2 y hy_old hypos
                have hperm_c := hperm1.count_eq y.addr
                dsimp only [eraseCloFrame] at hperm_c
                rw [applyArgsHandles_envP] at hperm_c
                have heq_bvs := hle_bvs y hy_old (hwf_all y hy_old) hypos
                simp only [frameHandles, List.count_append] at horig hperm_c ⊢
                rw [hc_vh, hnpre_y]
                omega
          let rf1 : RcFrame :=
            { ctx := ctx1, envP := rf.envP, envH := rf.envH, extH := rf.extH, ghostH := rf.ghostH }
          have hbk_frame :
              ∀ bv, Backed σ.objs (frameHandles rf1) bv → Backed σ'.objs (frameHandles rf') bv := by
            intro bv hbv
            refine backed_mono_rc_pos
              (fun o ho _ => ⟨o, List.mem_cons_of_mem newObj ho, rfl, rfl, id,
                fun h0 h => by rw [h] at h0; simp at h0⟩) hwf_all
              (fun r hr => mem_frameHandles_put_fresh_ho hnd1 hfr1 rfl hr) hbv
          have hbk_ext :
              ∀ bv, Backed σ.objs (rf1.extH ++ rf1.ghostH) bv →
                Backed σ'.objs (rf1.extH ++ rf1.ghostH) bv := by
            intro bv hbv
            exact backed_mono_rc_pos
              (fun o ho _ => ⟨o, List.mem_cons_of_mem newObj ho, rfl, rfl, id,
                fun h0 h => by rw [h] at h0; simp at h0⟩) hwf_all (fun _ hr => hr) hbv
          have hspi' : SharedPredInv rf' σ'.objs :=
            sharedPredInv_pap_alloc hrc hcl hpo happ hnost hans hfr rfl hpfresh
              (newObj := newObj) rfl hnew_cf hev_obj hvh_vx
          have hrc_post := rcInvWith_put_fresh hinv1 hclean1 hfr1 rfl hcv_vx hheap'
            (fun o ho howf => ⟨o, List.mem_cons_of_mem newObj ho, objDataEq_refl o howf, rfl⟩)
            hvarX hhs' hbk_frame hbk_ext hspi'
          have hpo' : ParentsOwned rf'.ctx := by
            dsimp only [rf']; rw [← hput_eq]
            exact parentsOwned_bindOwned hnd1 hpo1 hfr1 ty true false false
          have hno1 := noRcCorrect_applyArgs hnd0 hno as (List.replicate as.length false) happ
          have hno' : NoRcCorrect rf'.ctx := by
            dsimp only [rf']; rw [← hput_eq]
            exact noRcCorrect_bindOwned hnd1 hno1 x ty true false false
          have hpcb1 := parentChildBacked_applyArgs hnd0 hcl happ hpcb
          have hpcb' : ParentChildBacked rf' σ'.objs := by
            refine parentChildBacked_eraseClo_iff.mp
              (parentChildBacked_bindFreshOwned (rf := { eraseCloFrame rf with ctx := ctx1 })
                (σ := eraseCloState σ) (σ' := eraseCloState σ') (pv := eraseCloPVal pv_clo)
                hnd1 hclean1 (heapClean_eraseCloState hrc_iff.1).1.2.1
                hinv1_e.2.2.2.1 hpo1 (parentChildBacked_eraseClo_iff.mpr hpcb1) hfr1 rfl rfl
                (roots := localHandles ctx1 rf.envH) ?_ ?_ ?_)
            · intro pv0 hpv0 hno0 hps0 hown0 bp hbp hev_bp
              have hc := localHandles_count_eq_add hnd1 rf.envH hpv0 bp
              have hrt0 : pv0.resetTok = false := (hclean1 pv0 hpv0).2.2.2.2
              have hown0_ne : (pv0.owned == 0) = false := by simp; omega
              have hvh : varHandles rf.envH pv0 = List.replicate pv0.owned bp := by
                dsimp only [eraseCloFrame] at hbp
                simp [varHandles, hno0, hps0, hrt0, hown0_ne, hbp, Word.toBV64?, Word.i64, hev_bp]
              rw [← List.count_pos_iff, hc, hvh, List.count_replicate]
              simp only [beq_self_eq_true, ↓reduceIte]; omega
            · intro o_e ho_e howf_e _
              exact ⟨o_e, List.mem_cons_of_mem (eraseCloObj newObj) ho_e,
                objDataEq_refl o_e howf_e, id⟩
            · intro a ha_ext
              exact backed_eraseCloObj_iff.mpr (hbk_ext a (backed_eraseCloObj_iff.mp ha_ext))
          have hsth1 := sharedTargetsHeap_applyArgs hnd0 hsth happ
          have hsth' : SharedTargetsHeap rf' :=
            sharedTargetsHeap_put_fresh hnd1 hsth1 hfr1 rfl (fun q hq => hq)
          have hhih' : HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs :=
            fun a ha => let ⟨o, ho, hoa⟩ := hhih a ha; ⟨o, List.mem_cons_of_mem newObj ho, hoa⟩
          have hep1 := entryPres_applyArgs hnd0 hcl happ hep
          have hisol_cf : ∀ a, a ∈ rf0.extH ++ rf0.ghostH → IsolatedAddr a rf0 σ0.objs →
              ¬a ∈ newObj.childFields := by
            intro a ha_mem hisol0 ha_cf
            have hisol := (hep.2.1 a ha_mem hisol0).1
            obtain ⟨o_s, _, howf_s, haddr_s, _⟩ := hisol.2.2
            rw [hnew_cf] at ha_cf
            rcases hbvs_vars a ha_cf with h1 | ⟨vz, hvz_m, hvz_live, hvz_ns, hvz_h⟩
            · have hmod := howf_s.2.1; rw [haddr_s, h1] at hmod; simp at hmod
            · exact hisol.1 vz hvz_m hvz_live hvz_ns (Word.i64 a) hvz_h
                (by simp [Word.toBV64?, Word.i64])
          have hep' : EntryPres rf0 σ0 rf' σ' :=
            entryPres_freshAlloc hnd1 hwf_all hwf_all hnew_wf rfl hpfresh hisol_cf hpmeta rfl
              (pv := pv_clo) (fun _ h => h) (fun _ => Nat.le_refl _) hep1
          have hsbp1 : SharedBoolPreds ctx1 :=
            (sharedBool_applyArgs hnd0 (sharedBoolPreds_vars hsbp) hsbp happ).2
          have hfr1_p1 : ∀ pr ∈ ctx1.sharedPreds, pr.1 ≠ vx.id := by
            intro pr hprm
            have ha := hfr1
            simp only [binderFreshOwned, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at ha
            exact (ha.1.2 pr hprm).1
          have hsbp' : SharedBoolPreds rf'.ctx := sharedBoolPreds_put_fresh hnd1 hsbp1 hfr1_p1
          have hsbv' : SharedBoolVars rf'.ctx := sharedBoolPreds_vars hsbp'
          have hex1 := exclCtorHeap_applyArgs hnd0 hex happ
          have hex' : ExclCtorHeap rf' :=
            exclCtorHeap_put_notCtor hnd1 hex1 rfl (fun _ _ _ h => nomatch h)
          have hsh1 := shadowOk_applyArgs hnd0 hsh happ
          have hsh' : ShadowOk (sm.filter (·.1 != x)) rf'.ctx (ρP.set x pv_clo) rf'.envP :=
            shadowOk_put_same hnd1 hsh1 rfl
          exact hcont (rf' := rf') (σ' := σ') (ρP' := ρP.set x pv_clo) (pv := pv_clo)
            (rw := Word.i64 p) hK hput_eq.symm rfl rfl rfl
            (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
            hrc_post.1 hrc_post.2 hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex'
            (shadowSmWf_filter_ne hsmwf) hsh' hres'
theorem rcInvWith_after_call_lift {ct : CloTab} {rt : BitVec 64} {rf : RcFrame}
    {σ σ' : HState} {as : List LcArg} {borrows : List Bool} {ctx1 : RcCtx}
    {x : Nat} {ty : LcTy} {pv : PVal} {rw : Word} {nsWs : List Word} (hrc : RcInvWith ct rt rf σ)
    (happ : rf.ctx.applyArgs as borrows = .ok ctx1)
    (hinv1_e : RcInv rt { eraseCloFrame rf with ctx := ctx1 } (eraseCloState σ))
    (hcl1 : CleanVars ctx1)
    (hcln' : HeapClean rt σ')
    (hvr_p : ValRepWith ct ty pv rw σ'.objs)
    (hcpres : CallPreserve nsWs ((localHandles ctx1 rf.envH ++ rf.extH) ++ rf.ghostH) σ σ')
    (hrc_p_e : RcInv rt ⟨ctx1.bindOwned x ty, (eraseCloFrame rf).envP.set x (eraseCloPVal pv),
      rf.envH.set x ty rw, rf.extH, rf.ghostH⟩ (eraseCloState σ')) :
    RcInvWith ct rt ⟨ctx1.bindOwned x ty, rf.envP.set x pv, rf.envH.set x ty rw,
      rf.extH, rf.ghostH⟩ σ' := by
  have hrc_iff := rcInvWith_iff.mp hrc
  let rf_p : RcFrame :=
    ⟨ctx1.bindOwned x ty, rf.envP.set x pv, rf.envH.set x ty rw, rf.extH, rf.ghostH⟩
  have her_rfp : eraseCloFrame rf_p =
      ⟨ctx1.bindOwned x ty, (eraseCloFrame rf).envP.set x (eraseCloPVal pv),
        rf.envH.set x ty rw, rf.extH, rf.ghostH⟩ := by
    simp [rf_p, eraseCloFrame, eraseCloEnvP_set]
  have hback_u := var_ctx'_backed_of_rcInv hinv1_e hcl1
  have hnd1 := hinv1_e.2.1
  refine rcInvWith_of_rcInv_erased hcln' (her_rfp.symm ▸ hrc_p_e) fun u hu hlu => ?_
  have hbind_eq : ctx1.bindOwned x ty = ctx1.put
      { id := x, ty := ty, noRc := !ty.needsRc, persistent := false,
        owned := if !ty.needsRc then 0 else 1, borrowed := false, parent? := none,
        excl := false, resetTok := false } := by
    cases h : ty.needsRc <;> simp [RcCtx.bindOwned, h]
  dsimp only [rf_p] at hu; rw [hbind_eq] at hu
  rcases (RcCtx.put_mem_iff hnd1).mp hu with rfl | ⟨hum, hne_ux⟩
  · exact ⟨pv, rw, by simp [PValEnv.set], by simp [HValEnv.set], hvr_p⟩
  · dsimp only at hne_ux
    have hprops := applyArgs_ctx_props hrc_iff.2.1 happ
    have hl0 := (hprops.1 u.id).2 (by rw [rcCtx_get?_of_mem hnd1 hum]; simp [hlu])
    cases hg0 : rf.ctx.get? u.id with
    | none => simp [hg0] at hl0
    | some u0 =>
      simp only [hg0, Option.map_some, Option.some.injEq] at hl0
      have hty_eq : u.ty = u0.ty := Option.some.inj (by
        have ht := (hprops.1 u.id).1; rwa [rcCtx_get?_of_mem hnd1 hum, hg0] at ht)
      obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
        (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0
      rw [(RcCtx.get?_mem hg0).2] at hPu hHu
      have hvru' : ValRepWith ct u.ty pu wu σ'.objs :=
        valRepWith_mono_pred
          (P := Backed σ.objs ((localHandles ctx1 rf.envH ++ rf.extH) ++ rf.ghostH))
          (fun o ho howf hbk =>
            let ⟨o', ho', hdeq, _⟩ := hcpres.1.2.2.2.1 o ho howf hbk; ⟨o', ho', hdeq⟩)
          (fun o ho _ hbk fld hfld hevf =>
            backed_trans_child_simple hrc_iff.1.2 hrc_iff.1.1.2.2.1
              (handlesRcSound_eraseCloObj_iff.mp hinv1_e.2.2.1) hbk ho rfl hfld hevf)
          (hty_eq ▸ hvru)
          (fun hns bv hweq hev => hback_u u hum hlu bv hns (hweq ▸ hty_eq ▸ hHu) hev)
      exact ⟨pu, wu, by simp [PValEnv.set, hne_ux, hPu],
        by simp [HValEnv.set, hne_ux, hty_eq, hHu], hvru'⟩
theorem bindParams_bindAll_mem_iff_ho (ps : List LcParam) (pvs : List PVal) (ws : List Word)
    (hpv : pvs.length = ps.length) (hws : ws.length = ps.length) (hndP : (ps.map (·.id)).Nodup) :
    ∀ (ctx : RcCtx) (envP : PValEnv) (envH : HValEnv), (ctx.vars.map RcVar.id).Nodup →
      (∀ u ∈ ctx.vars, ∀ p ∈ ps, u.id ≠ p.id) → ∀ v ∈ (ctx.bindParams ps).vars,
        (v ∈ ctx.vars ∧ ∀ p ∈ ps, v.id ≠ p.id) ∨ ∃ i, ∃ hi : i < ps.length,
          let p := ps[i]
          v = paramRcVar p ∧
          (envP.bindAll ps pvs) v.id = some (pvs[i]'(by omega)) ∧
          (envH.bindAll ps ws) v.id = some (p.ty, ws[i]'(by omega)) := by
  induction ps generalizing pvs ws with
  | nil =>
    cases pvs <;> cases ws <;> try (simp at hpv hws; done)
    intro ctx envP envH _ _ v hv
    exact Or.inl ⟨hv, fun _ h => by cases h⟩
  | cons p ps ih =>
    cases pvs with
    | nil => simp at hpv
    | cons pv pvs =>
      cases ws with
      | nil => simp at hws
      | cons w ws =>
        intro ctx envP envH hndC hdisj v hv
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndP
        simp only [RcCtx.bindParams, List.foldl_cons, PValEnv.bindAll, HValEnv.bindAll] at hv ⊢
        let vp := paramRcVar p
        have hctx_step : (if p.borrow then ctx.bindBorrowed p.id p.ty none false
            else ctx.bindOwned p.id p.ty false false false) = ctx.put vp := by
          by_cases hb : p.borrow = true <;> cases hn : p.ty.needsRc <;>
            simp [hb, hn, RcCtx.bindBorrowed, RcCtx.bindOwned, vp, paramRcVar]
        rw [hctx_step] at hv
        have hnd1 := ctx.put_nodup hndC vp
        have hvp_id : vp.id = p.id := by by_cases hb : p.borrow <;> simp [hb, vp, paramRcVar]
        have hdisj1 : ∀ u ∈ (ctx.put vp).vars, ∀ q ∈ ps, u.id ≠ q.id := by
          intro u hu q hq
          rcases (RcCtx.put_mem_iff hndC).mp hu with rfl | ⟨hum, _⟩
          · exact fun heq => hndP.1 ⟨q, hq, heq.symm.trans hvp_id⟩
          · exact hdisj u hum q (List.mem_cons_of_mem _ hq)
        rcases ih pvs ws (by simp at hpv; exact hpv) (by simp at hws; exact hws) hndP.2
            (ctx.put vp) (envP.set p.id pv) (envH.set p.id p.ty w) hnd1 hdisj1 v hv with
            ⟨hvc, hvne⟩ | ⟨i, hi, hveq, hep, heh⟩
        · rcases (RcCtx.put_mem_iff hndC).mp hvc with rfl | ⟨hvm, _⟩
          · have hnotin : ∀ q ∈ ps, p.id ≠ q.id := fun q hq heq => hndP.1 ⟨q, hq, heq.symm⟩
            refine Or.inr ⟨0, Nat.zero_lt_succ _, rfl, ?_, ?_⟩
            · have hnb : ∀ (l : List LcParam) (ys : List PVal) (ep : PValEnv),
                  (∀ q ∈ l, p.id ≠ q.id) → (ep.bindAll l ys) p.id = ep p.id := by
                intro l; induction l with
                | nil => intro ys _ _; cases ys <;> rfl
                | cons q qs ihq =>
                  intro ys ep hk; cases ys with | nil => rfl | cons y ys =>
                    rw [PValEnv.bindAll, ihq ys _ (fun r hr => hk r (List.mem_cons_of_mem _ hr))]
                    simp [PValEnv.set, hk q List.mem_cons_self]
              rw [hvp_id, hnb ps pvs _ hnotin]; simp [PValEnv.set]
            · have hnb : ∀ (l : List LcParam) (ys : List Word) (eh : HValEnv),
                  (∀ q ∈ l, p.id ≠ q.id) → (eh.bindAll l ys) p.id = eh p.id := by
                intro l; induction l with
                | nil => intro ys _ _; cases ys <;> rfl
                | cons q qs ihq =>
                  intro ys eh hk; cases ys with | nil => rfl | cons y ys =>
                    rw [HValEnv.bindAll, ihq ys _ (fun r hr => hk r (List.mem_cons_of_mem _ hr))]
                    simp [HValEnv.set, hk q List.mem_cons_self]
              rw [hvp_id, hnb ps ws _ hnotin]; simp [HValEnv.set]
          · refine Or.inl ⟨hvm, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hqs
            · exact hdisj v hvm q List.mem_cons_self
            · exact hvne q hqs
        · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hi, hveq, hep, heh⟩
/-- Step simulation for `LcVal.fap f as` (module declarations) under `RcInvWith ct`. -/
theorem fap_decl_step_ho {m : LcModule} {ct : CloTab} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {rem wr rcr x : Nat} {ty : LcTy} {f : String} {as : List LcArg}
    {nm : String} {borrows : List Bool} {pts : List LcTy} {rty : LcTy} {isConst : Bool}
    {ctx' : RcCtx} {K : PResPost} {Xp : PResXPost} {Kh : HPost} {Xh : HXPost}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (hcompat : PRCallCompatHo m ct Δr Δh)
    (hfind : (mkRcModEnv m).decls.find? (·.1 == f) = some (nm, borrows, pts, rty, isConst))
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty (.fap f as) = true)
    (hinit : ∀ a ∈ as, argScalarInit sm a = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.fap f as) = .ok ctx')
    (hpr : PRValWp (mkRcModEnv m) Δr ρP ty (.fap f as) rem wr rcr K Xp)
    (hrc : RcInvWith ct rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv} {rem' wr' rcr' : Nat}
      {pv : PVal} {rw : Word}, K pv rem' wr' rcr' → rf'.ctx = ctx' → rf'.extH = rf.extH →
      rf'.envH = rf.envH.set x ty rw → ρP' = ρP.set x pv →
      (∀ z, z ≠ x → rf'.envP z = rf.envP z ∧ rf'.envH z = rf.envH z ∧ ρP' z = ρP z) →
      RcInvWith ct rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowOk (sm.filter (·.1 != x)) rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem' wr' rcr' → Kh rw σ')
    (hx : ∀ {c : Nat} {rem' wr' rcr' : Nat} {σ' : HState},
      Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ') :
    HVal.wp Δh rt rf.envH ty (.fap f as) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hrc_e := rcInv_erased_of_rcInvWith hrc
  obtain ⟨d, hd, rfl, hbrs, hpts, hrty, _⟩ := mkRcModEnv_find_decl hfind
  have hd_props := hmwf d hd
  have hpvwf' := hpvwf
  unfold perceusValWf at hpvwf'; simp only [Bool.and_eq_true, hfind] at hpvwf'
  rcases hpvwf' with ⟨hfr, hwf_rest⟩
  simp only [beq_iff_eq, decide_eq_true_eq] at hwf_rest
  rcases hwf_rest with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hncst, hmt⟩, hnost⟩, hnoex⟩, happw⟩, hshpreds⟩, hsc_eq⟩,
    hw_eq⟩, hnr_eq⟩, hobj_imp⟩, htag_imp⟩
  have hncst_b : (isConst && as.isEmpty) = false := by
    cases h : isConst && as.isEmpty <;> simp_all
  cases happ : rf.ctx.applyArgs as borrows with
  | error e => simp [happ] at happw
  | ok ctx1 =>
    simp only [happ, Bool.and_eq_true] at happw
    rcases happw with ⟨hbsurv, hex_excl⟩
    have hctx'_eq : ctx' = ctx1.bindOwned x ty := by
      unfold checkVal at hcv
      simp [hfind, hncst_b, happ, Functor.map, Except.map] at hcv
      exact hcv.symm
    subst hctx'_eq; unfold PRValWp at hpr
    have hnoob : (d.name == "outOfBounds._redArg") = false := by
      rw [Bool.eq_false_iff]; intro h
      have heq : d.name = "outOfBounds._redArg" := by simpa using h
      have hp := hd_props.1; rw [heq] at hp; exact absurd hp (by decide)
    have hfind_isSome :
        (List.find? (fun x => x.fst == d.name) (mkRcModEnv m).decls).isSome = true := by
      rw [hfind]; rfl
    cases hevp : ρP.evalArgs as with
    | none => simp [hevp] at hpr
    | some pvs =>
      simp only [hevp, hnoob, hfind_isSome, Bool.false_eq_true, ↓reduceIte] at hpr
      rcases hpr with ⟨P, E, hspec, hPK, hEX⟩
      have hlive_as := applyArgs_var_live hrc_iff.2.1 hcl happ
      have hl_eval : ∀ a ∈ as, match a with
          | .erased => True
          | .var z => ∃ v, rf.ctx.get? z = some v ∧ v.isLive = true := by
        intro a ha
        rcases hlive_as a ha with rfl | ⟨z, v, rfl, hgz, hlv⟩
        · trivial
        · exact ⟨v, hgz, hlv⟩
      have hevp_rf : rf.envP.evalArgs as = some pvs := by
        rw [← shadowOk_evalArgs_init hsh hinit hl_eval]; exact hevp
      have hevp_rf_e : (eraseCloFrame rf).envP.evalArgs as = some (pvs.map eraseCloPVal) := by
        dsimp only [eraseCloFrame]; rw [eraseCloEnvP_evalArgs, hevp_rf]; rfl
      obtain ⟨ws, hevh, _⟩ := evalArgsOwn_sim hrc_e.2.2.2.1 hl_eval hevp_rf_e
      change rf.envH.evalArgsOwn as = some ws at hevh
      have hfok := entryRcFrame_fap_ok hrc_e hcl hpo (handlesInHeap_eraseCloObj_iff.mpr hhih)
        d hd_props.2 (hbrs ▸ happ) (hpts ▸ hmt) (hbrs ▸ hnost) (hbrs ▸ hbsurv) hevp_rf_e hevh
      rcases hfok with ⟨hpvs_e_len, hws_len, hrc_c_e, hcl_c, hpo_c, hhih_c_e, hrc1_e, hcl1, hpo1⟩
      have hpvs_len : pvs.length = d.params.length := by simpa using hpvs_e_len
      let calleeExtH := localHandles ctx1 rf.envH ++ rf.extH
      let calleeRf := entryRcFrame d pvs ws calleeExtH rf.ghostH
      have her_callee : eraseCloFrame calleeRf =
          entryRcFrame d (pvs.map eraseCloPVal) ws calleeExtH rf.ghostH := by
        have h0 : eraseCloEnvP PValEnv.empty = PValEnv.empty := funext fun _ => rfl
        simp [calleeRf, eraseCloFrame, entryRcFrame, eraseCloEnvP_bindAll, h0]
      have hrc_c : RcInvWith ct rt calleeRf σ := by
        refine rcInvWith_of_rcInv_erased hrc_iff.1 (her_callee ▸ hrc_c_e) fun v hv hlv => ?_
        have hmem_p := bindParams_bindAll_mem_iff_ho d.params pvs ws hpvs_len hws_len hd_props.2
          (RcCtx.mk [] []) PValEnv.empty HValEnv.empty List.nodup_nil
          (fun _ h => nomatch h) v hv
        rcases hmem_p with ⟨h0, _⟩ | ⟨i, hi, rfl, hep_i, heh_i⟩
        · cases h0
        · have hpty : (paramRcVar d.params[i]).ty = d.params[i].ty := by
            by_cases hb : d.params[i].borrow <;> simp [hb, paramRcVar]
          refine ⟨pvs[i]'(by omega), ws[i]'(by omega), hep_i,
            by dsimp only [calleeRf, entryRcFrame]; rw [hpty]; exact heh_i, ?_⟩
          have hia : i < as.length := by
            have := hmt; simp only [argsMatchTys, Bool.and_eq_true, beq_iff_eq] at this
            rw [← hpts, List.length_map] at this; omega
          have hap : (as[i]'hia, d.params[i].ty) ∈ as.zip (d.params.map (·.ty)) := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨hia, hi⟩,
              by simp⟩
          have hm_i := List.all_eq_true.mp
            ((Bool.and_eq_true _ _).mp (hpts ▸ hmt)).2 _ hap
          have hev_arg_p := evalArgs_getElem_ho hevp_rf hia (by omega)
          have hev_arg_h := evalArgsOwn_getElem_ho hevh hia (by omega)
          rw [hpty]
          cases ha_i : as[i]'hia with
          | erased =>
            rw [ha_i] at hev_arg_p hev_arg_h hm_i; dsimp only at hm_i
            simp only [PValEnv.evalArg, Option.some.injEq] at hev_arg_p
            simp only [HValEnv.evalArgOwn, Option.some.injEq] at hev_arg_h
            rw [← hev_arg_p, ← hev_arg_h, valRepWith_iff]
            have hns_p : d.params[i].ty.isScalar = false := by
              cases h : d.params[i].ty.isScalar <;> simp_all
            have hno_o : d.params[i].ty ≠ .object := fun h => by rw [h] at hm_i; cases hm_i
            have hno_t : d.params[i].ty ≠ .tagged := fun h => by rw [h] at hm_i; cases hm_i
            simp only [hns_p, Bool.false_eq_true, ↓reduceIte]
            exact ⟨1#64, rfl, rfl, fun h => absurd h hno_o, fun h => absurd h hno_t⟩
          | var z =>
            rw [ha_i] at hev_arg_p hev_arg_h hm_i
            rcases hlive_as (.var z) (ha_i ▸ List.getElem_mem hia) with
              h0 | ⟨z', vz, heqz, hgz, hlz⟩
            · cases h0
            · cases heqz
              obtain ⟨pvz, wz, hPz, hHz, hvrz, _⟩ :=
                (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz (RcCtx.get?_mem hgz).1)) hlz
              rw [(RcCtx.get?_mem hgz).2] at hPz hHz
              simp only [PValEnv.evalArg, hPz, Option.some.injEq] at hev_arg_p
              simp only [HValEnv.evalArgOwn, hHz, Option.map_some, Option.some.injEq] at hev_arg_h
              rw [← hev_arg_p, ← hev_arg_h]
              dsimp only at hm_i; rw [hgz] at hm_i
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm_i
              exact valRepWith_cast hvrz hm_i.1.1.1.1 hm_i.1.1.1.2 hm_i.1.1.2 hm_i.1.2
      have hhih_c : HandlesInHeap (calleeRf.extH ++ calleeRf.ghostH) σ.objs :=
        handlesInHeap_eraseCloObj_iff.mp hhih_c_e
      have hprim_f : isPrimName d.name = false := by cases h : isPrimName d.name <;> simp_all
      have hbody : ∀ (σ_call : HState),
          RcInvWith ct rt calleeRf σ_call →
          HandlesInHeap (calleeRf.extH ++ calleeRf.ghostH) σ_call.objs →
          ResStateInv σ_call rem wr rcr →
          (∀ σ', CallPreserve (nonScalarWords d.params ws) (calleeExtH ++ rf.ghostH) σ_call σ' →
            CallPreserve (nonScalarWords d.params ws) (calleeExtH ++ rf.ghostH) σ σ') →
          ∃ (Ph : HPost) (Eh : HXPost),
            Δh d.name ws σ_call Ph Eh ∧
            (∀ r σ', Ph r σ' → ∃ r', r.toWidth ty.width = some r' ∧ Kh r' σ') ∧
            (∀ c σ', Eh c σ' → Xh c σ') := by
        intro σ_call hrc_call hhih_call hres_call hcpres_to
        obtain ⟨Ph, Eh, hcall_spec, hPh, hEh⟩ := hcompat.1 rt d calleeRf σ_call pvs ws rem wr rcr
          P E hd rfl hpvs_len hws_len hrc_call hcl_c hpo_c hhih_call hres_call hspec
        refine ⟨Ph, Eh, hcall_spec, fun rw σ' hph => ?_, fun c σ' heh => ?_⟩
        · obtain ⟨pv, rem', wr', rcr', hP, hcln', hvr_d, hnrc_d, hhrs', hcpres, hres'⟩ :=
            hPh rw σ' hph
          have hcpres0 := hcpres_to σ' hcpres
          have hns_disj : ∀ a, a &&& 1#64 = 0#64 →
              (∀ v ∈ rf.ctx.vars, v.isLive = true → !v.ty.isScalar = true →
                ∀ w, rf.envH v.id = some (v.ty, w) → w.toBV64? ≠ some a) →
              ∀ w ∈ nonScalarWords d.params ws, w.toBV64? ≠ some a := by
            intro a heven hall w hw
            unfold nonScalarWords at hw
            obtain ⟨⟨p, w'⟩, hzip, hfm⟩ := List.mem_filterMap.mp hw
            by_cases hns_p : (!p.ty.isScalar) = true
            · simp only [hns_p, ↓reduceIte, Option.some.injEq] at hfm; subst hfm
              obtain ⟨i, hi_zip, hget_zip⟩ := List.mem_iff_getElem.mp hzip
              rw [List.length_zip] at hi_zip
              have hip : i < d.params.length := Nat.lt_of_lt_of_le hi_zip (Nat.min_le_left _ _)
              have hiw : i < ws.length := Nat.lt_of_lt_of_le hi_zip (Nat.min_le_right _ _)
              have hia : i < as.length := by
                have := hmt; simp only [argsMatchTys, Bool.and_eq_true, beq_iff_eq] at this
                rw [← hpts, List.length_map] at this; omega
              simp only [List.getElem_zip, Prod.mk.injEq] at hget_zip
              rcases hget_zip with ⟨rfl, rfl⟩
              have hev_i := evalArgsOwn_getElem_ho hevh hia hiw
              have hap : (as[i]'hia, d.params[i].ty) ∈ as.zip (d.params.map (·.ty)) := by
                rw [List.mem_iff_getElem]
                exact ⟨i, by rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨hia, hip⟩,
                  by simp⟩
              have hm_i := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (hpts ▸ hmt)).2 _ hap
              cases ha_i : as[i]'hia with
              | erased =>
                rw [ha_i] at hev_i
                simp only [HValEnv.evalArgOwn, Option.some.injEq] at hev_i
                rw [← hev_i]; simp only [Word.toBV64?, Word.i64]
                intro h1; cases h1; revert heven; decide
              | var z =>
                rw [ha_i] at hev_i hm_i
                rcases hlive_as (.var z) (ha_i ▸ List.getElem_mem hia) with
                  h0 | ⟨_, vz, heqz, hgz, hlz⟩
                · cases h0
                · cases heqz
                  dsimp only at hm_i; rw [hgz] at hm_i
                  simp only [Bool.and_eq_true, beq_iff_eq] at hm_i
                  have hns_z : !vz.ty.isScalar = true := by rw [hm_i.1.1.1.1]; exact hns_p
                  cases hhz : rf.envH z with
                  | none => simp [HValEnv.evalArgOwn, hhz] at hev_i
                  | some tw =>
                    simp only [HValEnv.evalArgOwn, hhz, Option.map_some, Option.some.injEq] at hev_i
                    obtain ⟨_, w_i, _, hw_i, _, _⟩ := hrc_e.2.2.2.1 vz (RcCtx.get?_mem hgz).1 hlz
                    change rf.envH vz.id = some (vz.ty, w_i) at hw_i
                    have hw_z := hw_i; rw [(RcCtx.get?_mem hgz).2, hhz] at hw_z; cases hw_z
                    rw [← hev_i]
                    exact hall vz (RcCtx.get?_mem hgz).1 hlz hns_z w_i hw_i
            · simp [hns_p] at hfm
          have hsh_p : ∀ p ∈ rf.ctx.sharedPreds, match rf.ctx.get? p.1, rf.ctx.get? p.2 with
              | some vb, some vt =>
                (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 ||
                  vt.excl && as.all fun x => x != .var p.2) = true
              | _, _ => true = true := by
            intro p hp
            have hm := List.all_eq_true.mp hshpreds p hp
            cases hb : rf.ctx.get? p.1 <;> cases ht : rf.ctx.get? p.2 <;> simp_all
          have hex_u : ∀ u ∈ ctx1.vars, u.excl = true → ∀ a ∈ as, match a with
              | .erased => True
              | .var z => match rf.ctx.get? z with
                | some vz => vz.parent? ≠ some u.id ∧ ¬(vz.ty.isScalar = true ∧ vz.ty.width = 64)
                | none => True := by
            intro u hu huex a ha
            have hu_b := List.all_eq_true.mp hex_excl u hu
            simp only [huex, Bool.not_true, Bool.false_or, List.all_eq_true] at hu_b
            have ha_b := hu_b a ha
            cases a with
            | erased => trivial
            | var z =>
              dsimp only at ha_b ⊢
              cases hgz : rf.ctx.get? z with
              | none => simp
              | some vz =>
                simp only [hgz, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at ha_b
                exact ⟨ha_b.1, fun ⟨hsc, hw⟩ => by simp [hsc, hw] at ha_b⟩
          have hty_compat : ty.isScalar = d.retTy.isScalar ∧ ty.width = d.retTy.width ∧
              (ty.needsRc = d.retTy.needsRc ∨ ty = .tobject ∧ d.retTy = .tagged) ∧
              (ty = .object → d.retTy = .object) ∧ (ty = .tagged → d.retTy = .tagged) := by
            rw [← hrty] at hnr_eq hobj_imp htag_imp hw_eq hsc_eq
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
              at hnr_eq hobj_imp htag_imp
            exact ⟨hsc_eq, hw_eq, hnr_eq, hobj_imp, htag_imp⟩
          have hhrs_norm : HandlesRcSound
              (retHandles d.retTy rw ++ (localHandles ctx1 rf.envH ++ rf.extH) ++ rf.ghostH)
              σ'.objs := by
            simpa [calleeRf, calleeExtH, entryRcFrame, List.append_assoc] using hhrs'
          have hcpres_norm : CallPreserve (nonScalarWords d.params ws)
              ((localHandles ctx1 rf.envH ++ rf.extH) ++ rf.ghostH) σ σ' := by
            simpa [calleeRf, calleeExtH, entryRcFrame, List.append_assoc] using hcpres0
          have hpost_e := rcInv_after_call (rty := d.retTy) (pv := eraseCloPVal pv)
            hrc_e hcl hpo (handlesInHeap_eraseCloObj_iff.mpr hhih) (hbrs ▸ happ) hfr
            (hbrs ▸ hnost) (hbrs ▸ hnoex) hsh_p hex_u hty_compat
            hevh (nonScalarWords_subset (ps := d.params) (ws := ws)) hns_disj
            (heapClean_eraseCloState hcln') (valRep_eraseClo hvr_d) hnrc_d
            (handlesRcSound_eraseCloObj_iff.mpr hhrs_norm)
            (callPreserve_eraseCloState hrc_iff.1.1.2.1 hcpres_norm)
          rcases hpost_e with ⟨hrc_p_e, hcl_p, hpo_p, hhih_p_e, _, _⟩
          have hvr_p : ValRepWith ct ty pv rw σ'.objs :=
            valRepWith_cast hvr_d hty_compat.1.symm hty_compat.2.1.symm
              hty_compat.2.2.2.1 hty_compat.2.2.2.2
          let rf_p : RcFrame :=
            ⟨ctx1.bindOwned x ty, rf.envP.set x pv, rf.envH.set x ty rw, rf.extH, rf.ghostH⟩
          have hrc_p : RcInvWith ct rt rf_p σ' :=
            rcInvWith_after_call_lift hrc (hbrs ▸ happ) hrc1_e hcl1 hcln' hvr_p hcpres_norm hrc_p_e
          have hisol_p := isolPreserve_after_call_ho (rt := rt) hrc_iff.1.2 hhrs_norm
            hcpres_norm hns_disj
          have hep_p := entryPres_afterCall (rty := d.retTy) (pv := pv) (rw := rw)
            hrc_iff.2.1 hcl hrc_iff.1.1.2.1 hcln'.1.2.1 happ hfr hty_compat.1 hnrc_d
            hhrs_norm hcpres_norm.1 hisol_p hep
          have hpcb_p := parentChildBacked_after_call (ty := ty) (pv := pv) (rw := rw)
            hrc_iff.2.1 hcl hpcb happ hpo1 hcl1 hfr hrc_iff.1 hcpres_norm.1
          have hno_p := noRcCorrect_bindOwned (applyArgs_nodup hrc_iff.2.1 happ)
            (noRcCorrect_applyArgs hrc_iff.2.1 hno as borrows happ) x ty false false false
          have hsb_p := sharedBool_applyArgs_bindOwned hrc_iff.2.1 hsbv hsbp happ hfr ty
          have hex_p := exclCtorHeap_applyArgs_bindOwned (x := x) (ty := ty) (pv := pv) (w := rw)
            hrc_iff.2.1 hex happ
          have hsth_p := sharedTargetsHeap_applyArgs_bindOwned (ty := ty) (pv := pv) (w := rw)
            hrc_iff.2.1 hcl hsth happ hfr
          have hsh_p' := shadowOk_applyArgs_bindOwned (x := x) (ty := ty) (pv := pv)
            hrc_iff.2.1 hsh happ
          have hj_rw : Word.toWidth ty.width rw = some rw :=
            word_toWidth_eq_self (valRep_eraseClo hvr_p)
          refine ⟨rw, hj_rw, hk (rf' := rf_p) (ρP' := ρP.set x pv) (pv := pv) (rw := rw)
            (hPK pv rem' wr' rcr' hP) rfl rfl rfl rfl
            (fun z hz => by simp [rf_p, PValEnv.set, HValEnv.set, hz])
            hrc_p hcl_p hpo_p hno_p hpcb_p hsth_p
            (handlesInHeap_eraseCloObj_iff.mp hhih_p_e) hep_p hsb_p.1 hsb_p.2 hex_p hsh_p' hres'⟩
        · obtain ⟨cn, rem', wr', rcr', hE, rfl⟩ := hEh c σ' heh
          exact hx (hEX cn rem' wr' rcr' hE)
      by_cases hle : as.length ≤ regArgs
      · dsimp only [HVal.wp]; simp only [hevh, hprim_f, Bool.false_eq_true, ↓reduceIte, hle]
        exact hbody σ hrc_c hhih_c hres (fun _ h => h)
      · dsimp only [HVal.wp]; simp only [hevh, hprim_f, Bool.false_eq_true, ↓reduceIte, hle]
        intro extraArgs' hlen
        let σ_call : HState :=
          { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen } }
        have hrc_c_iff := rcInvWith_iff.mp hrc_c
        have hrc_call : RcInvWith ct rt calleeRf σ_call :=
          rcInvWith_iff.mpr ⟨⟨⟨HInv.withExtraArgs hrc_c_iff.1.1.1 extraArgs' hlen,
            hrc_c_iff.1.1.2⟩, hrc_c_iff.1.2⟩, hrc_c_iff.2⟩
        exact hbody σ_call hrc_call hhih_c hres fun σ' hc =>
          ⟨⟨RtC0State.PreservesCallMeta.trans (RtC0State.PreservesCallMeta.refl σ.st) hc.1.1,
            hc.1.2⟩, hc.2⟩
/-- Step simulation for `LcVal.ap f as` under `RcInvWith ct` (handling both register-only
`1 + as.length ≤ regArgs` and spilled `1 + as.length > regArgs` `extraArgs'` applications). -/
theorem ap_step {m : LcModule} {ct : CloTab} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {rem wr rcr x : Nat} {ty : LcTy} {f : Nat} {as : List LcArg}
    {ctx' : RcCtx} {K : PResPost} {Xp : PResXPost} {Kh : HPost} {Xh : HXPost}
    (hapCompat : ∀ n : Nat, HSpec.le (hApplyResSpec m ct Δr n) (Δh (applySym n)))
    (hpvwf : perceusHoValWf (mkRcModEnv m) ct rf.ctx x ty (.ap f as) = true)
    (hsv : valScalarWfHo sm ty (.ap f as) = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.ap f as) = .ok ctx')
    (hpr : PRValWpHo m (mkRcModEnv m) ct Δr ρP ty (.ap f as) rem wr rcr K Xp)
    (hrc : RcInvWith ct rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsh : ShadowOk sm rf.ctx ρP rf.envP) (hsmwf : ShadowSmWf sm)
    (hres : ResStateInv σ rem wr rcr)
    (hcont : ∀ {rf' : RcFrame} {σ' : HState} {sm' : List (Nat × Nat × List Bool)}
      {ρP' : PValEnv} {rem' wr' rcr' : Nat} {pv : PVal} {rw : Word}, K pv rem' wr' rcr' →
      rf'.ctx = ctx' → rf'.extH = rf.extH → rf'.envH = rf.envH.set x ty rw → ρP' = ρP.set x pv →
      (∀ z, z ≠ x → rf'.envP z = rf.envP z ∧ rf'.envH z = rf.envH z ∧ ρP' z = ρP z) →
      sm' = sm.filter (·.1 != x) →
      RcInvWith ct rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem' wr' rcr' → Kh rw σ')
    (hx : ∀ {c : Nat} {rem' wr' rcr' : Nat} {σ' : HState},
      Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ') :
    HVal.wp Δh rt rf.envH ty (.ap f as) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hrc_e := rcInv_erased_of_rcInvWith hrc
  let allArgs := LcArg.var f :: as
  let borrows := List.replicate (1 + as.length) false
  have hlen_all : allArgs.length = 1 + as.length := by simp [allArgs, Nat.add_comm]
  unfold perceusHoValWf at hpvwf
  simp only [Bool.and_eq_true, lcTy_beq_iff, decide_eq_true_eq] at hpvwf
  rcases hpvwf with ⟨⟨⟨⟨⟨⟨⟨hfr, rfl⟩, hne_as⟩, hmax_as⟩, hans⟩, hnost⟩, happw⟩, hshpreds⟩
  cases happ : rf.ctx.applyArgs allArgs borrows with
  | error _ => simp [allArgs, borrows, happ] at happw
  | ok ctx2 =>
    simp only [allArgs, borrows, happ] at happw
    have hcv_ap : (do
        let c1 ← rf.ctx.applyArgs allArgs borrows
        pure (c1.bindOwned x .tobject)) = Except.ok ctx' := by
      dsimp only [checkVal] at hcv
      simpa [allArgs, borrows, RcCtx.applyArgs, RcCtx.consumeArg,
        Nat.add_comm 1 as.length, List.replicate_succ] using hcv
    rw [happ] at hcv_ap
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hcv_ap; subst hcv_ap
    dsimp only [PRValWpHo] at hpr
    cases hρf : ρP f with
    | none => simp [hρf] at hpr
    | some fn =>
      cases hevp : ρP.evalArgs as with
      | none => simp [hρf, hevp] at hpr
      | some pvs =>
        simp only [hρf, hevp] at hpr
        have hevp_all : ρP.evalArgs allArgs = some (fn :: pvs) := by
          simp [allArgs, PValEnv.evalArgs, PValEnv.evalArg, hρf, hevp]
        have hlive_all := applyArgs_var_live hrc_iff.2.1 hcl happ
        have hl_eval : ∀ a ∈ allArgs, argIsLiveHo rf.ctx a := by
          intro a ha
          rcases hlive_all a ha with rfl | ⟨z, v, rfl, hgz, hlv⟩
          · trivial
          · exact ⟨v, hgz, hlv⟩
        have hinit_all : ∀ a ∈ allArgs, argScalarInit sm a = true := by
          have hsv' := hsv; simp only [valScalarWfHo, Bool.and_eq_true, List.all_eq_true] at hsv'
          intro a ha
          rcases List.mem_cons.mp ha with rfl | has'
          · exact hsv'.1
          · exact hsv'.2 a has'
        have hevp_rf : rf.envP.evalArgs allArgs = some (fn :: pvs) := by
          rw [← shadowOk_evalArgs_init hsh hinit_all hl_eval]; exact hevp_all
        obtain ⟨allBvs, hev_obj_all, hev_own_all, hfrep_all⟩ :=
          evalObjArgs_sim_ho hrc_iff.2.2.2.1 hans hl_eval hevp_rf
        cases allBvs with
        | nil => exact False.elim hfrep_all
        | cons fbv bvs =>
          dsimp only [objFieldsRepWith] at hfrep_all
          rcases hfrep_all with ⟨hfn_rep, hbvs_rep⟩
          have hev_all' : rf.envH.evalArgsOwn allArgs = some ((fbv :: bvs).map Word.i64) :=
            hev_own_all
          have hev_f_own : rf.envH.evalArgOwn (.var f) = some (Word.i64 fbv) := by
            change rf.envH.evalArgsOwn (.var f :: as) = some (Word.i64 fbv :: bvs.map Word.i64)
              at hev_own_all
            simp only [HValEnv.evalArgsOwn] at hev_own_all
            cases h1 : rf.envH.evalArgOwn (.var f) <;> cases h2 : rf.envH.evalArgsOwn as <;>
              simp [h1, h2] at hev_own_all
            rw [← hev_own_all.1]
          have hev_as_own : rf.envH.evalArgsOwn as = some (bvs.map Word.i64) := by
            change rf.envH.evalArgsOwn (.var f :: as) = some (Word.i64 fbv :: bvs.map Word.i64)
              at hev_own_all
            simp only [HValEnv.evalArgsOwn, hev_f_own] at hev_own_all
            cases h2 : rf.envH.evalArgsOwn as <;> simp [h2] at hev_own_all
            rw [← hev_own_all]
          have hpvs_len : pvs.length = as.length := evalArgs_length_ho hevp
          have hbvs_len : bvs.length = as.length :=
            (objFieldsRepWith_length hbvs_rep).symm.trans hpvs_len
          obtain ⟨hperm2, hinv2_e, hclean2, hpo2⟩ := rcInv_applyArgs_step hrc_e hcl hpo happ hnost
          let extH := (localHandles ctx2 rf.envH ++ rf.extH) ++ rf.ghostH
          have hhih_ext : HandlesInHeap extH σ.objs := by
            have hhih_loc := handlesInHeap_localHandles hinv2_e hclean2
            intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact mem_eraseCloObj_addr_iff.mp (hhih_loc a h1a)
              · exact hhih a (List.mem_append.mpr (Or.inl h1b))
            · exact hhih a (List.mem_append.mpr (Or.inr h2))
          have hbor_eq : borrows = List.replicate allArgs.length false := by
            simp [borrows, allArgs, Nat.add_comm]
          obtain ⟨hle_allBvs, _⟩ :=
            count_bvs_le_applyArgsHandles hrc_e hcl hans (hbor_eq ▸ happ) hev_obj_all
          have hsnd_call : HandlesRcSound
              (((fbv :: bvs).filter (fun b => b &&& 1#64 == 0#64)) ++ extH) σ.objs := by
            refine ⟨hrc_iff.2.2.1.1, fun y hy hypos => ?_⟩
            have hywf := hrc_iff.1.1.2.1 y hy
            have hy_ev : (y.addr &&& 1#64 == 0#64) = true :=
              beq_iff_eq.mpr (obj_addr_and1_zero hywf)
            have hflt_cnt : ∀ (l : List (BitVec 64)),
                (l.filter (fun b => b &&& 1#64 == 0#64)).count y.addr = l.count y.addr := by
              intro l
              induction l with
              | nil => rfl
              | cons b bs ih =>
                simp only [List.filter_cons]
                by_cases hb : (b &&& 1#64 == 0#64) = true
                · simp [hb, List.count_cons, ih]
                · have hne : (b == y.addr) = false := beq_false_of_ne fun heq => hb (heq ▸ hy_ev)
                  simp [hb, List.count_cons, hne, ih]
            have horig := hrc_iff.2.2.1.2 y hy hypos
            have hpc := hperm2.count_eq y.addr
            dsimp only [eraseCloFrame] at hpc
            rw [applyArgsHandles_envP] at hpc
            dsimp only [allArgs] at hpc
            have hle_y := hle_allBvs y hy hywf hypos
            rw [← hbor_eq] at hle_y
            simp only [extH, frameHandles, List.count_append] at horig hpc ⊢
            rw [hflt_cnt (fbv :: bvs), hle_y]
            omega
          have hn1 : 1 ≤ as.length := by
            cases as with
            | nil => simp at hne_as
            | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
          have hnmax : as.length + 1 ≤ regArgs + rtExtraSlots :=
            Nat.add_comm 1 as.length ▸ hmax_as
          have hbody : ∀ (σ_call : HState),
              HeapClean rt σ_call →
              σ_call.objs = σ.objs →
              ResStateInv σ_call rem wr rcr →
              (∀ σ', CallPreserve ((fbv :: bvs).map Word.i64) extH σ_call σ' →
                CallPreserve ((fbv :: bvs).map Word.i64) extH σ σ') →
              ∃ (Ph : HPost) (Eh : HXPost),
                Δh (applySym as.length) (Word.i64 fbv :: bvs.map Word.i64) σ_call Ph Eh ∧
                (∀ r σ', Ph r σ' → Kh r σ') ∧
                (∀ c σ', Eh c σ' → Xh c σ') := by
            intro σ_call hc_call hobjs_eq hres_call hcpres_to
            refine ⟨Kh, Xh, hapCompat as.length _ σ_call Kh Xh
              ⟨rt, fn, pvs, fbv, bvs, extH, rem, wr, rcr, K, Xp,
                hn1, hnmax, hpvs_len, hbvs_len, rfl, hc_call,
                hobjs_eq ▸ hhih_ext, hres_call, hobjs_eq ▸ hfn_rep, hobjs_eq ▸ hbvs_rep,
                hobjs_eq ▸ hsnd_call, hpr, ?_, fun c rem' wr' rcr' _ hE => hx hE⟩,
              fun _ _ h => h, fun _ _ h => h⟩
            intro pv rw σ' rem' wr' rcr' hK hcln' hres' hvr_ret hhrs' hcpres
            have hcpres0 := hcpres_to σ' hcpres
            have hnoex_all : argsNoExclBorrow rf.ctx allArgs borrows = true := by
              unfold argsNoExclBorrow; rw [List.all_eq_true]
              intro ⟨a, br⟩ hmem
              have hbr_f : br = false := (List.mem_replicate.mp (List.of_mem_zip hmem).2).2
              simp [hbr_f]
            have hsh_p : ∀ p ∈ rf.ctx.sharedPreds, match rf.ctx.get? p.1, rf.ctx.get? p.2 with
                | some vb, some vt =>
                  (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 ||
                    vt.excl && allArgs.all fun x => x != .var p.2) = true
                | _, _ => true = true := by
              intro p hp
              have hm := List.all_eq_true.mp hshpreds p hp
              dsimp only [allArgs]
              cases hb : rf.ctx.get? p.1 <;> cases ht : rf.ctx.get? p.2 <;> simp_all
            have hex_u : ∀ u ∈ ctx2.vars, u.excl = true → ∀ a ∈ allArgs, match a with
                | .erased => True
                | .var z => match rf.ctx.get? z with
                  | some vz => vz.parent? ≠ some u.id ∧ ¬(vz.ty.isScalar = true ∧ vz.ty.width = 64)
                  | none => True := by
              intro u hu huex a ha
              have hu_b := List.all_eq_true.mp happw u hu
              simp only [huex, Bool.not_true, Bool.false_or, List.all_eq_true] at hu_b
              have ha_b := hu_b a ha
              cases a with
              | erased => trivial
              | var z =>
                dsimp only at ha_b ⊢
                cases hgz : rf.ctx.get? z with
                | none => simp
                | some vz =>
                  simp only [hgz, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at ha_b
                  exact ⟨ha_b.1, fun ⟨hsc, hw⟩ => by simp [hsc, hw] at ha_b⟩
            have hns_disj : ∀ a, a &&& 1#64 = 0#64 →
                (∀ v ∈ rf.ctx.vars, v.isLive = true → !v.ty.isScalar = true →
                  ∀ w, rf.envH v.id = some (v.ty, w) → w.toBV64? ≠ some a) →
                ∀ w ∈ ((fbv :: bvs).map Word.i64), w.toBV64? ≠ some a := by
              intro a heven hall w hw
              obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hw
              obtain ⟨idx_b, hidx_b, rfl⟩ := List.mem_iff_getElem.mp hb_mem
              have hlen_bvs : (fbv :: bvs).length = allArgs.length := by
                simp [allArgs, hbvs_len]
              have hidx_a : idx_b < allArgs.length := hlen_bvs ▸ hidx_b
              have hev_i : rf.envH.evalArgOwn (allArgs[idx_b]'hidx_a) =
                  some (Word.i64 ((fbv :: bvs)[idx_b]'hidx_b)) := by
                have hg := evalArgsOwn_getElem_ho hev_all' hidx_a (by simp; exact hidx_b)
                cases idx_b <;> simpa [List.getElem_map] using hg
              cases ha_i : allArgs[idx_b]'hidx_a with
              | erased =>
                rw [ha_i] at hev_i
                simp only [HValEnv.evalArgOwn, Option.some.injEq] at hev_i; rw [← hev_i]
                simp only [Word.toBV64?, Word.i64]
                intro h1; cases h1; revert heven; decide
              | var z =>
                rw [ha_i] at hev_i
                rcases hlive_all (.var z) (ha_i ▸ List.getElem_mem hidx_a) with
                  h0 | ⟨z', vz, heqz, hgz, hlz⟩
                · cases h0
                · cases heqz
                  have hns_z : !vz.ty.isScalar = true := by
                    have h1 := List.all_eq_true.mp hans (.var z) (ha_i ▸ List.getElem_mem hidx_a)
                    dsimp only at h1; rwa [hgz] at h1
                  cases hhz : rf.envH z with
                  | none => simp [HValEnv.evalArgOwn, hhz] at hev_i
                  | some tw =>
                    simp only [HValEnv.evalArgOwn, hhz, Option.map_some, Option.some.injEq]
                      at hev_i
                    have hhz' : rf.envH vz.id = some (vz.ty, tw.2) := by
                      obtain ⟨_, w_i, _, hw_i, _, _⟩ :=
                        hrc_e.2.2.2.1 vz (RcCtx.get?_mem hgz).1 hlz
                      change rf.envH vz.id = some (vz.ty, w_i) at hw_i
                      have hw_z := hw_i
                      rw [(RcCtx.get?_mem hgz).2, hhz] at hw_z
                      cases hw_z
                      exact hw_i
                    rw [← hev_i]
                    exact hall vz (RcCtx.get?_mem hgz).1 hlz hns_z tw.2 hhz'
            have hty_compat : LcTy.tobject.isScalar = LcTy.tobject.isScalar ∧
                LcTy.tobject.width = LcTy.tobject.width ∧
                (LcTy.tobject.needsRc = LcTy.tobject.needsRc ∨
                  LcTy.tobject = .tobject ∧ LcTy.tobject = .tagged) ∧
                (LcTy.tobject = .object → LcTy.tobject = .object) ∧
                (LcTy.tobject = .tagged → LcTy.tobject = .tagged) :=
              ⟨rfl, rfl, Or.inl rfl, id, id⟩
            have hnrc_tobj : ¬LcTy.tobject.isScalar = true → ¬LcTy.tobject.needsRc = true →
                ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64 :=
              fun _ h => absurd rfl h
            have hhrs_norm : HandlesRcSound
                (retHandles .tobject rw ++ (localHandles ctx2 rf.envH ++ rf.extH) ++ rf.ghostH)
                σ'.objs := by
              simpa [extH, List.append_assoc] using hhrs'
            have hpost_e := rcInv_after_call (rty := .tobject) (ty := .tobject)
              (pv := eraseCloPVal pv) hrc_e hcl hpo
              (handlesInHeap_eraseCloObj_iff.mpr hhih) happ hfr hnost hnoex_all hsh_p hex_u
              hty_compat hev_own_all (fun _ h => h) hns_disj
              (heapClean_eraseCloState hcln') (valRep_eraseClo hvr_ret) hnrc_tobj
              (handlesRcSound_eraseCloObj_iff.mpr hhrs_norm)
              (callPreserve_eraseCloState hrc_iff.1.1.2.1 hcpres0)
            rcases hpost_e with ⟨hrc_p_e, hcl_p, hpo_p, hhih_p_e, _, _⟩
            let rf_p : RcFrame :=
              ⟨ctx2.bindOwned x .tobject, rf.envP.set x pv, rf.envH.set x .tobject rw,
                rf.extH, rf.ghostH⟩
            have hrc_p : RcInvWith ct rt rf_p σ' :=
              rcInvWith_after_call_lift hrc happ hinv2_e hclean2 hcln' hvr_ret hcpres0 hrc_p_e
            have hisol_p := isolPreserve_after_call_ho (rt := rt) hrc_iff.1.2 hhrs_norm
              hcpres0 hns_disj
            have hep_p := entryPres_afterCall (rty := .tobject) (ty := .tobject)
              (pv := pv) (rw := rw) hrc_iff.2.1 hcl hrc_iff.1.1.2.1 hcln'.1.2.1 happ hfr
              rfl hnrc_tobj hhrs_norm hcpres0.1 hisol_p hep
            have hpcb_p := parentChildBacked_after_call (ty := .tobject) (pv := pv) (rw := rw)
              hrc_iff.2.1 hcl hpcb happ hpo2 hclean2 hfr hrc_iff.1 hcpres0.1
            have hno_p := noRcCorrect_bindOwned (applyArgs_nodup hrc_iff.2.1 happ)
              (noRcCorrect_applyArgs hrc_iff.2.1 hno allArgs borrows happ)
              x .tobject false false false
            have hsb_p := sharedBool_applyArgs_bindOwned hrc_iff.2.1 hsbv hsbp happ hfr .tobject
            have hex_p := exclCtorHeap_applyArgs_bindOwned (x := x) (ty := .tobject)
              (pv := pv) (w := rw) hrc_iff.2.1 hex happ
            have hsth_p := sharedTargetsHeap_applyArgs_bindOwned (ty := .tobject)
              (pv := pv) (w := rw) hrc_iff.2.1 hcl hsth happ hfr
            have hsh_p' := shadowOk_applyArgs_bindOwned (x := x) (ty := .tobject) (pv := pv)
              hrc_iff.2.1 hsh happ
            exact hcont (rf' := rf_p) (σ' := σ') (ρP' := ρP.set x pv) (pv := pv) (rw := rw)
              hK rfl rfl rfl rfl (fun z hz => by simp [rf_p, PValEnv.set, HValEnv.set, hz]) rfl
              hrc_p hcl_p hpo_p hno_p hpcb_p hsth_p
              (handlesInHeap_eraseCloObj_iff.mp hhih_p_e) hep_p hsb_p.1 hsb_p.2 hex_p
              (shadowSmWf_filter_ne hsmwf) hsh_p' hres'
          dsimp only [HVal.wp]; simp only [hev_f_own, hev_as_own]
          by_cases hle : 1 + as.length ≤ regArgs
          · rw [ite_eq_left hle]
            exact hbody σ hrc_iff.1 rfl hres (fun _ h => h)
          · rw [ite_eq_right hle]
            intro extraArgs' hlen
            let σ_call : HState :=
              { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen } }
            have hc_call : HeapClean rt σ_call :=
              ⟨⟨HInv.withExtraArgs hrc_iff.1.1.1 extraArgs' hlen, hrc_iff.1.1.2⟩, hrc_iff.1.2⟩
            exact hbody σ_call hc_call rfl hres fun σ' hc =>
              ⟨⟨RtC0State.PreservesCallMeta.trans (RtC0State.PreservesCallMeta.refl σ.st) hc.1.1,
                hc.1.2⟩, hc.2⟩
theorem entryPres_of_erased_mono {rf0 rf rf' : RcFrame} {σ0 σ σ' : HState}
    (hep : EntryPres rf0 σ0 rf σ) (hep_e : EntryPres (eraseCloFrame rf0) (eraseCloState σ0)
      (eraseCloFrame rf') (eraseCloState σ'))
    (hwf' : ∀ o ∈ σ'.objs, o.Wf) (hmono : ∀ o ∈ σ.objs, o ∈ σ'.objs) :
    EntryPres rf0 σ0 rf' σ' := by
  have hiso0_iff : ∀ a, IsolatedAddr a rf0 σ0.objs →
      IsolatedAddr a (eraseCloFrame rf0) (eraseCloState σ0).objs := by
    intro a ⟨hl, hnp, o, ho, howf, hoa, hrc1⟩
    exact ⟨hl, by dsimp only [eraseCloState]; rwa [nonPersistRefs_eraseCloObj],
      eraseCloObj o, List.mem_map_of_mem ho, eraseCloObj_wf howf,
      (eraseCloObj_addr o).trans hoa, (eraseCloObj_rc o).trans hrc1⟩
  refine ⟨⟨hep_e.1.1, hep_e.1.2.1, hep_e.1.2.2.1, fun o0 ho0 howf0 hbk0 => ?_,
    fun a hbk => backed_eraseCloObj_iff.mp
      (hep_e.1.2.2.2.2 a (backed_eraseCloObj_iff.mpr hbk))⟩,
    fun a ha hiso0 => ?_, hep_e.2.2⟩
  · obtain ⟨o1, ho1, hdeq1, hr0, hrp⟩ := hep.1.2.2.2.1 o0 ho0 howf0 hbk0
    exact ⟨o1, hmono o1 ho1, hdeq1, hr0, hrp⟩
  · obtain ⟨hiso_e', _⟩ := hep_e.2.1 a ha (hiso0_iff a hiso0)
    obtain ⟨_, hop⟩ := hep.2.1 a ha hiso0
    rcases hiso_e' with ⟨hl', hnp_e', o_e', ho_e', _, hoa_e', hrc_e'⟩
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho_e'
    rw [eraseCloObj_addr] at hoa_e'; rw [eraseCloObj_rc] at hrc_e'
    dsimp only [eraseCloState] at hnp_e'; rw [nonPersistRefs_eraseCloObj] at hnp_e'
    exact ⟨⟨hl', hnp_e', o', ho', hwf' o' ho', hoa_e', hrc_e'⟩,
      fun o0 ho0 hoa0 =>
        let ⟨o1, ho1, hd1, hr1⟩ := hop o0 ho0 hoa0; ⟨o1, hmono o1 ho1, hd1, hr1⟩⟩
theorem entryPres_trans {rf0 rf1 rf2 : RcFrame} {σ0 σ1 σ2 : HState}
    (hwf1 : ∀ o ∈ σ1.objs, o.Wf) (hnd1 : (σ1.objs.map LcnfObj.addr).Nodup)
    (h01 : EntryPres rf0 σ0 rf1 σ1) (h12 : EntryPres rf1 σ1 rf2 σ2) :
    EntryPres rf0 σ0 rf2 σ2 := by
  have hext_sub : ∀ r, r ∈ rf0.extH ++ rf0.ghostH → r ∈ rf1.extH ++ rf1.ghostH := by
    intro r hr; rcases List.mem_append.mp hr with h1 | h2
    · exact List.mem_append.mpr (Or.inl (h01.2.2.1.symm ▸ h1))
    · exact List.mem_append.mpr (Or.inr (h01.2.2.2.1 r h2))
  have hstep12 : HeapStepRel (rf0.extH ++ rf0.ghostH) σ1 σ2 :=
    ⟨h12.1.1, h12.1.2.1, h12.1.2.2.1,
      fun o ho howf hbk => h12.1.2.2.2.1 o ho howf (backed_mono_roots hext_sub hbk),
      fun a hbk => by
        rcases hbk with ⟨o, ho, hoa, horc0⟩ | ⟨r, hr, hreach⟩
        · obtain ⟨o', ho', hd, h0, _⟩ :=
            h12.1.2.2.2.1 o ho (hwf1 o ho) (Or.inl ⟨o, ho, rfl, horc0⟩)
          exact Or.inl ⟨o', ho', hd.1.trans hoa, h0 horc0⟩
        · exact Or.inr ⟨r, hr,
            (nonPersistReach_lift_stepRel h12.1 hwf1 hnd1 (hext_sub r hr) hreach).1⟩⟩
  refine ⟨heapStepRel_trans h01.1 hstep12, fun a ha hiso0 => ?_,
    h12.2.2.1.trans h01.2.2.1,
    fun b hb => h12.2.2.2.1 b (h01.2.2.2.1 b hb),
    fun b => Nat.le_trans (h01.2.2.2.2 b) (h12.2.2.2.2 b)⟩
  obtain ⟨hiso1, hop1⟩ := h01.2.1 a ha hiso0
  obtain ⟨hiso2, hop2⟩ := h12.2.1 a (hext_sub a ha) hiso1
  refine ⟨hiso2, fun o0 ho0 hoa0 => ?_⟩
  obtain ⟨o1, ho1, hd01, _⟩ := hop1 o0 ho0 hoa0
  obtain ⟨o2, ho2, hd12, hrc2⟩ := hop2 o1 ho1 (hd01.1.trans hoa0)
  exact ⟨o2, ho2, objDataEq_trans hd01 hd12, hrc2⟩
@[simp] private theorem lcTy_beq_eq {t1 t2 : LcTy} : (t1 == t2) = true ↔ t1 = t2 := by
  cases t1 <;> cases t2 <;> decide
theorem entryPres_of_erased_step {rf rf' : RcFrame} {σ σ' : HState}
    (hwf : ∀ o ∈ σ.objs, o.Wf) (hwf' : ∀ o' ∈ σ'.objs, o'.Wf)
    (hdeq_lift : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
      ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q')
    (hep_e : EntryPres (eraseCloFrame rf) (eraseCloState σ)
      (eraseCloFrame rf') (eraseCloState σ')) :
    EntryPres rf σ rf' σ' := by
  have hiso_to_e : ∀ a, IsolatedAddr a rf σ.objs →
      IsolatedAddr a (eraseCloFrame rf) (eraseCloState σ).objs := by
    intro a ⟨hl, hnp, o, ho, howf, hoa, hrc1⟩
    exact ⟨hl, by dsimp only [eraseCloState]; rwa [nonPersistRefs_eraseCloObj],
      eraseCloObj o, List.mem_map_of_mem ho, eraseCloObj_wf howf,
      (eraseCloObj_addr o).trans hoa, (eraseCloObj_rc o).trans hrc1⟩
  refine ⟨⟨hep_e.1.1, hep_e.1.2.1, hep_e.1.2.2.1, fun o0 ho0 howf0 hbk0 => ?_,
    fun a hbk => backed_eraseCloObj_iff.mp
      (hep_e.1.2.2.2.2 a (backed_eraseCloObj_iff.mpr hbk))⟩,
    fun a ha hiso0 => ?_, hep_e.2.2⟩
  · obtain ⟨o1_e, ho1_e, hdeq_e, hr0, hrp⟩ :=
      hep_e.1.2.2.2.1 (eraseCloObj o0) (List.mem_map_of_mem ho0)
        (eraseCloObj_wf howf0) (backed_eraseCloObj_iff.mpr ((eraseCloObj_addr o0).symm ▸ hbk0))
    obtain ⟨o1, ho1, rfl⟩ := List.mem_map.mp ho1_e
    rw [eraseCloObj_rc, eraseCloObj_rc] at hr0 hrp
    exact ⟨o1, ho1, hdeq_lift o0 ho0 o1 ho1 hdeq_e, hr0, hrp⟩
  · obtain ⟨hiso_e', hop_e⟩ := hep_e.2.1 a ha (hiso_to_e a hiso0)
    rcases hiso_e' with ⟨hl', hnp_e', o_e', ho_e', _, hoa_e', hrc_e'⟩
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho_e'
    rw [eraseCloObj_addr] at hoa_e'; rw [eraseCloObj_rc] at hrc_e'
    dsimp only [eraseCloState] at hnp_e'; rw [nonPersistRefs_eraseCloObj] at hnp_e'
    refine ⟨⟨hl', hnp_e', o', ho', hwf' o' ho', hoa_e', hrc_e'⟩, fun o0 ho0 hoa0 => ?_⟩
    have _ := hwf o0 ho0
    obtain ⟨o1_e, ho1_e, hd_e, hr1_e⟩ :=
      hop_e (eraseCloObj o0) (List.mem_map_of_mem ho0) ((eraseCloObj_addr o0).trans hoa0)
    obtain ⟨o1, ho1, rfl⟩ := List.mem_map.mp ho1_e
    rw [eraseCloObj_rc] at hr1_e
    exact ⟨o1, ho1, hdeq_lift o0 ho0 o1 ho1 hd_e, hr1_e⟩
theorem lift_rcInvWith_preserve_data {ct : CloTab} {rt : BitVec 64} {rf rf' : RcFrame}
    {σ σ' : HState} (hrc : RcInvWith ct rt rf σ) (hcln' : HeapClean rt σ')
    (hpres : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs, ObjDataEq q q')
    (hrc_e' : RcInv rt (eraseCloFrame rf') (eraseCloState σ'))
    (henv : rf'.envP = rf.envP ∧ rf'.envH = rf.envH)
    (hctx : ∀ z, (rf'.ctx.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((rf'.ctx.get? z).map RcVar.isLive = some true →
        (rf.ctx.get? z).map RcVar.isLive = some true)) :
    RcInvWith ct rt rf' σ' := by
  have hrc_iff := rcInvWith_iff.mp hrc
  refine rcInvWith_of_rcInv_erased hcln' hrc_e' fun u hu hlu => ?_
  have hgu' : rf'.ctx.get? u.id = some u := rcCtx_get?_of_mem hrc_e'.2.1 hu
  have hl0 := (hctx u.id).2 (by rw [hgu']; simp [hlu])
  cases hg0 : rf.ctx.get? u.id with
  | none => simp [hg0] at hl0
  | some u0 =>
    simp only [hg0, Option.map_some, Option.some.injEq] at hl0
    have hty_eq : u.ty = u0.ty := Option.some.inj (by
      have ht := (hctx u.id).1; rwa [hgu', hg0] at ht)
    obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
      (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0
    rw [(RcCtx.get?_mem hg0).2] at hPu hHu
    have hvru' : ValRepWith ct u.ty pu wu σ'.objs :=
      valRepWith_mono_pred (fun q hq hqwf _ => hpres q hq hqwf)
        (fun _ _ _ _ _ _ _ => trivial) (hty_eq ▸ hvru) (fun _ _ _ _ => trivial)
    exact ⟨pu, wu, (congrFun henv.1 u.id).trans hPu,
      (congrFun henv.2 u.id).trans (hty_eq ▸ hHu), hvru'⟩
theorem hval_wp_lit_unerase {ct : CloTab} {Δh : HEnv} {rt : BitVec 64}
    {rf : RcFrame} {σ : HState} {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv}
    {x : Nat} {ty : LcTy} {l : LcLit} {ctx' : RcCtx} {Kh_e Kh : HPost} {Xh : HXPost}
    (hrc : RcInvWith ct rt rf σ) (hKe : ∀ rw σ'_e, Kh_e rw σ'_e → ∀ (σ' : HState),
        σ'_e = eraseCloState σ' → (∀ o ∈ σ.objs, o ∈ σ'.objs) →
        (∀ o' ∈ σ'.objs, o' ∈ σ.objs ∨ o'.tag ≠ closureTag) →
        (∀ pv, (∀ o_e ∈ (eraseCloState σ').objs, o_e.Wf) → nondeclValTag ρP ty (.lit l) pv →
          (noCloRec pv = true ∧ ∀ ci as, LcVal.lit l = .ctor ci as → ci.isScalar = true) ∨
          ∃ pv_h, ValRepWith ct ty pv_h rw σ'.objs ∧
            ShadowOk (letNextMask x (.lit l) sm) ctx' (ρP.set x pv) (rf.envP.set x pv_h)) →
        Kh rw σ')
    (hwp : HVal.wp HEnv.bot rt rf.envH ty (.lit l) Kh_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HVal.wp Δh rt rf.envH ty (.lit l) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  cases l with
  | scalar _ =>
    exact hKe _ _ hwp σ rfl (fun _ h => h) (fun _ h => Or.inl h)
      fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩
  | nat n =>
    dsimp only [HVal.wp] at hwp ⊢
    by_cases hn : n < 2 ^ 63
    · simp only [hn, ↓reduceIte] at hwp ⊢
      exact hKe _ _ hwp σ rfl (fun _ h => h) (fun _ h => Or.inl h)
        fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩
    · simp only [hn, ↓reduceIte] at hwp ⊢
      rcases hwp with ⟨h1, h2, h3, _, _, hk⟩
      refine ⟨h1, h2, by simpa [eraseCloState] using h3, hrc_iff.1.1.2.1, hrc_iff.1.1.2.2.1,
        fun p st' objs' hmeta hwc hle hlb hnatRep hp_obj hor => ?_⟩
      have hnat_e : natRep p n (objs'.map eraseCloObj) := by
        unfold natRep at hnatRep ⊢; simp only [hn, ↓reduceIte] at hnatRep ⊢
        rcases hnatRep with ⟨hp0, o, ho, hoa, hc⟩
        have hne_c : o.tag ≠ closureTag := by rw [hc.2.1]; decide
        exact ⟨hp0, o, eraseCloObj_eq_self hne_c ▸ List.mem_map_of_mem ho, hoa, hc⟩
      obtain ⟨op, hop, hopa, hopwf, hoprc0⟩ := hp_obj
      have hop_ne_c : op.tag ≠ closureTag := by
        unfold natRep at hnatRep; simp only [hn, ↓reduceIte] at hnatRep
        rcases hnatRep with ⟨_, o1, ho1, hoa1, hc1⟩
        rcases hor with ⟨rfl, _⟩ | ⟨newObj, rfl, _, _, _, _, hfr⟩
        · have := obj_eq_of_addr_nodup hrc_iff.1.2 hop ho1 (hopa.trans hoa1.symm)
          rw [this, hc1.2.1]; decide
        · have heq1 : op = newObj := by
            rcases List.mem_cons.mp hop with rfl | hold
            · rfl
            · exact absurd hopa (hfr op hold)
          have heq2 : o1 = newObj := by
            rcases List.mem_cons.mp ho1 with rfl | hold
            · rfl
            · exact absurd hoa1 (hfr o1 hold)
          rw [heq1, ← heq2, hc1.2.1]; decide
      have hp_obj_e : ∃ o_e ∈ objs'.map eraseCloObj,
          o_e.addr = p ∧ o_e.Wf ∧ o_e.rc = 0#32 :=
        ⟨op, eraseCloObj_eq_self hop_ne_c ▸ List.mem_map_of_mem hop, hopa, hopwf, hoprc0⟩
      have hor_e : objs'.map eraseCloObj = (eraseCloState σ).objs ∧ st' = σ.st ∨
          ∃ newObj, objs'.map eraseCloObj = newObj :: (eraseCloState σ).objs ∧
            newObj.addr = p ∧ newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧
            (∀ o_e ∈ (eraseCloState σ).objs, o_e.addr ≠ p) := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨newObj, rfl, hna, hnw, hnrc, hncf, hfr⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · have hpeq : op = newObj := by
            rcases List.mem_cons.mp hop with rfl | hold
            · rfl
            · exact absurd hopa (hfr op hold)
          have hne_new : newObj.tag ≠ closureTag := hpeq ▸ hop_ne_c
          refine Or.inr ⟨newObj, ?_, hna, hnw, hnrc, hncf, ?_⟩
          · simp [eraseCloState, eraseCloObj_eq_self hne_new]
          · intro o_e ho_e; obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho_e
            rw [eraseCloObj_addr]; exact hfr o0 ho0
      have hk_res := hk p st' (objs'.map eraseCloObj) hmeta hwc hle hlb hnat_e hp_obj_e hor_e
      exact hKe _ _ hk_res { σ with st := st', objs := objs' } rfl
        (fun o ho => by
          rcases hor with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
          · exact ho
          · exact List.mem_cons_of_mem _ ho)
        (fun o' ho' => by
          rcases hor with ⟨rfl, _⟩ | ⟨_, rfl, _, _, _, _, hfr⟩
          · exact Or.inl ho'
          · rcases List.mem_cons.mp ho' with rfl | hold
            · have hpeq : op = o' := by
                rcases List.mem_cons.mp hop with rfl | hold0
                · rfl
                · exact absurd hopa (hfr op hold0)
              exact Or.inr (hpeq ▸ hop_ne_c)
            · exact Or.inl hold)
        (fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩)
  | str s =>
    dsimp only [HVal.wp] at hwp ⊢
    rcases hwp with ⟨h1, h2, h3, h4, _, _, hk⟩
    refine ⟨h1, h2, h3, by simpa [eraseCloState] using h4, hrc_iff.1.1.2.1, hrc_iff.1.1.2.2.1,
      fun p st' objs' hmeta hwc hle hlb hstr hor => ?_⟩
    rcases hstr with ⟨op, hop, hopa, hopwf, hcan, hoprc0, hpay, hslen⟩
    have hop_ne_c : op.tag ≠ closureTag := by rw [hcan.2.2.2.2.2.1]; decide
    have hstr_e : ∃ o_e ∈ objs'.map eraseCloObj, o_e.addr = p ∧ o_e.Wf ∧ StrCanon o_e ∧
        o_e.rc = 0#32 ∧ strPayload o_e = s.toUTF8.toList ∧ o_e.strLen = s.length :=
      ⟨op, eraseCloObj_eq_self hop_ne_c ▸ List.mem_map_of_mem hop, hopa, hopwf, hcan,
        hoprc0, hpay, hslen⟩
    have hor_e : objs'.map eraseCloObj = (eraseCloState σ).objs ∧ st' = σ.st ∨
        ∃ newObj, objs'.map eraseCloObj = newObj :: (eraseCloState σ).objs ∧
          newObj.addr = p ∧ newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧
          (∀ o_e ∈ (eraseCloState σ).objs, o_e.addr ≠ p) := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨newObj, rfl, hna, hnw, hnrc, hncf, hfr⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · have hpeq : op = newObj := by
          rcases List.mem_cons.mp hop with rfl | hold
          · rfl
          · exact absurd hopa (hfr op hold)
        have hne_new : newObj.tag ≠ closureTag := hpeq ▸ hop_ne_c
        refine Or.inr ⟨newObj, ?_, hna, hnw, hnrc, hncf, ?_⟩
        · simp [eraseCloState, eraseCloObj_eq_self hne_new]
        · intro o_e ho_e; obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho_e
          rw [eraseCloObj_addr]; exact hfr o0 ho0
    have hk_res := hk p st' (objs'.map eraseCloObj) hmeta hwc hle hlb hstr_e hor_e
    exact hKe _ _ hk_res { σ with st := st', objs := objs' } rfl
      (fun o ho => by
        rcases hor with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
        · exact ho
        · exact List.mem_cons_of_mem _ ho)
      (fun o' ho' => by
        rcases hor with ⟨rfl, _⟩ | ⟨_, rfl, _, _, _, _, hfr⟩
        · exact Or.inl ho'
        · rcases List.mem_cons.mp ho' with rfl | hold
          · have hpeq : op = o' := by
              rcases List.mem_cons.mp hop with rfl | hold0
              · rfl
              · exact absurd hopa (hfr op hold0)
            exact Or.inr (hpeq ▸ hop_ne_c)
          · exact Or.inl hold)
      (fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩)
theorem inc_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x n : Nat}
    {chk : Bool} {k : LcCode}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.inc x n chk k) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.inc x n chk k))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hres : ResStateInv σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState} {rcr' : Nat},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx sm k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP rem wr rcr' Q Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      ResStateInv σ' rem wr rcr' → rf'.envH = rf.envH ∧ rf'.envP = rf.envP ∧ rf'.extH = rf.extH ∧
        ((∃ v, rf.ctx.get? x = some v ∧ (v.noRc || v.persistent || n == 0) = true ∧
            rf'.ctx = rf.ctx) ∨
         (∃ v, rf.ctx.get? x = some v ∧ (v.noRc || v.persistent || n == 0) = false ∧
            rf'.ctx = rf.ctx.put { v with owned := v.owned + n, excl := false })) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.inc x n chk k) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  have hwf0 := hwf; rw [perceusHoCodeWf.eq_def] at hwf0
  rw [PRWpHo.eq_11] at hpr
  cases hgx : rf.ctx.get? x with
  | none => simp [hgx] at hwf0
  | some v0 =>
    simp only [hgx, Bool.and_eq_true] at hwf0 hpr
    let ctx_next := if v0.noRc || v0.persistent || n == 0 then rf.ctx
      else rf.ctx.put { v0 with owned := v0.owned + n, excl := false }
    have hwf_u : perceusCodeWf (mkRcModEnv m) retTy jps rf.ctx sm
        (.inc x n chk .unreach) = true := by
      rw [perceusCodeWf.eq_15]; simp only [hgx, Bool.and_eq_true]
      refine ⟨hwf0.1, hwf0.2.1, ?_⟩
      by_cases hsk : (v0.noRc || v0.persistent || n == 0) = true
      · simp [hsk, perceusCodeWf]
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hwf0 ⊢
        exact ⟨hwf0.2.2.1, rfl⟩
    let Xp_u : PResXPost := fun _ rem' wr' rcr' =>
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps ctx_next Jp ρP rem' wr' rcr' Q Xp k
    have hpr_u : PRWp m (mkRcModEnv m) retTy PResEnv.bot jps rf.ctx PResJEnv.empty
        (eraseCloEnvP ρP) rem wr rcr (fun _ _ _ _ => False) Xp_u
        (.inc x n chk .unreach) := by
      rw [PRWp.eq_11]; simp only [hgx]
      by_cases hsk : (v0.noRc || v0.persistent || n == 0) = true
      · simp only [hsk, ↓reduceIte] at hpr ⊢
        rw [PRWp.eq_6]; dsimp only [Xp_u, ctx_next]; simpa [hsk] using hpr
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hpr ⊢
        refine ⟨hpr.1, ?_⟩
        rw [PRWp.eq_6]; dsimp only [Xp_u, ctx_next]; simpa [hsk] using hpr.2
    let P_cont : HState → Prop := fun σ'_e =>
      ∀ (σ' : HState),
        σ'_e = eraseCloState σ' →
        (∀ o' ∈ σ'.objs, o'.Wf) →
        (∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs, ObjDataEq q q') →
        (∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
          ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q') →
        HWp Δh rt retTy J rf.envH Qh Xh k σ'
    have hwp_e := inc_step_ctx (Δh := HEnv.bot) (J := HJEnv.empty)
      (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
      (σ := eraseCloState σ) (σ0 := eraseCloState σ)
      (Qh := fun _ _ => False) (Xh := fun _ σ'_e => P_cont σ'_e)
      hwf_u hpr_u hinv_e hclean hpo hnorc
      (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
      (handlesInHeap_eraseCloObj_iff.mpr hhih)
      (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hinv_e.1.1.2.1 hinv_e.1.2)
      (resStateInv_eraseCloState_iff.mpr hres)
      (fun {rf'_e} {σ'_e} {rcr'} _ hpr_k_u hrc_e' hcl' hpo' hno' hpcb_e' hsth' hhih_e' hep_e'
          hres_e' _ hrel => by
        rw [HWp.eq_6]
        intro σ' hσ'_eq hwf_σ' hpres hdeq_lift
        subst hσ'_eq
        rw [PRWp.eq_6] at hpr_k_u
        rcases rf'_e with ⟨ctx', envP_e', envH', extH', ghostH'⟩
        rcases hrel with ⟨henvH_eq, henvP_eq, hext_eq, hctx_rel⟩
        dsimp only [eraseCloFrame] at henvH_eq henvP_eq hext_eq hctx_rel
        subst henvH_eq; subst henvP_eq; subst hext_eq
        let rf' : RcFrame := {
          ctx := ctx', envP := rf.envP, envH := rf.envH, extH := rf.extH, ghostH := ghostH' }
        have hcln' : HeapClean rt σ' := heapClean_of_erased_wf hwf_σ' hrc_e'.1
        have hctx_eq_next : ctx' = ctx_next := by
          rcases hctx_rel with ⟨v, hgv, hsk, hce⟩ | ⟨v, hgv, hnsk, hce⟩ <;> (
            rw [hgx] at hgv; injection hgv with hv; subst hv
            dsimp only [ctx_next]; simp [*])
        have hctx_p : ∀ z, (ctx'.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
            ((ctx'.get? z).map RcVar.isLive = some true →
              (rf.ctx.get? z).map RcVar.isLive = some true) := by
          rcases hctx_rel with ⟨_, _, _, rfl⟩ | ⟨v, hgv, _, rfl⟩
          · exact fun _ => ⟨rfl, id⟩
          · intro z
            rw [hgx] at hgv; injection hgv with hv; subst hv
            by_cases hzx : z = v0.id
            · rw [hzx, get?_put_self rf.ctx hrc_iff.2.1 _,
                rcCtx_get?_of_mem hrc_iff.2.1 (RcCtx.get?_mem hgx).1]
              exact ⟨rfl, fun _ => by simp [hwf0.2.1.1.1]⟩
            · have hput_ne := get?_put_ne rf.ctx hrc_iff.2.1
                (v := { v0 with owned := v0.owned + n, excl := false }) hzx
              exact ⟨by rw [hput_ne], by rw [hput_ne]; exact id⟩
        have hrc' : RcInvWith (modCloTab m) rt rf' σ' :=
          lift_rcInvWith_preserve_data hrc hcln' hpres hrc_e' ⟨rfl, rfl⟩ hctx_p
        have hep_step : EntryPres rf σ rf' σ' :=
          entryPres_of_erased_step hrc_iff.1.1.2.1 hwf_σ' hdeq_lift hep_e'
        have hep' : EntryPres rf0 σ0 rf' σ' :=
          entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hepres hep_step
        have hwf_k : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps ctx' sm k = true := by
          rw [hctx_eq_next]; dsimp only [ctx_next]
          by_cases hsk : (v0.noRc || v0.persistent || n == 0) = true
          · simpa [hsk] using hwf0.2.2
          · simp only [hsk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hwf0 ⊢
            exact hwf0.2.2.2
        dsimp only [Xp_u] at hpr_k_u
        have hpr_k' : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP
            rem wr rcr' Q Xp k := by
          dsimp only [rf']; rwa [hctx_eq_next]
        exact hk (rf' := rf') hwf_k hpr_k' hrc' hcl' hpo' hno'
          (parentChildBacked_eraseClo_iff.mp hpcb_e') hsth'
          (handlesInHeap_eraseCloObj_iff.mp hhih_e') hep'
          (resStateInv_eraseCloState_iff.mp hres_e') ⟨rfl, rfl, rfl, hctx_rel⟩)
    rw [HWp.eq_11] at hwp_e ⊢
    dsimp only [eraseCloFrame] at hwp_e
    cases htbv : rf.envH.getTypedBV64? x with
    | none => simp [htbv] at hwp_e
    | some ta =>
      rcases ta with ⟨ty, addr⟩
      simp only [htbv] at hwp_e ⊢
      have hsame_σ : P_cont (eraseCloState σ) → HWp Δh rt retTy J rf.envH Qh Xh k σ :=
        fun hp => hp σ rfl hrc_iff.1.1.2.1
          (fun q hq hqwf => ⟨q, hq, objDataEq_refl q hqwf⟩)
          (fun q hq q' hq' hdeq_e => by
            have hqa : q'.addr = q.addr := by
              have := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at this
            have hqq' := obj_eq_of_addr_nodup hrc_iff.1.2 hq' hq hqa
            rw [hqq']; exact objDataEq_refl q (hrc_iff.1.1.2.1 q hq))
      by_cases hsk1 : (!ty.needsRc || n == 0) = true
      · simp only [hsk1, ↓reduceIte] at hwp_e ⊢
        rw [HWp.eq_6] at hwp_e; exact hsame_σ hwp_e
      · simp only [hsk1, Bool.false_eq_true, ↓reduceIte] at hwp_e ⊢
        by_cases hodd : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hodd] at hwp_e ⊢
          rw [HWp.eq_6] at hwp_e
          exact ⟨hwp_e.1, hwp_e.2.1, hsame_σ hwp_e.2.2⟩
        · rw [ite_eq_right hodd] at hwp_e ⊢
          rcases hwp_e with ⟨idx, hidx_e, hoa_e, _, hbd_e, hk_e⟩
          rw [HWp.eq_6] at hk_e
          have hidx : idx < σ.objs.length := by simpa [eraseCloState] using hidx_e
          let o := σ.objs[idx]'hidx
          have ho_eq : (eraseCloState σ).objs[idx]'hidx_e = eraseCloObj o := by
            simp [eraseCloState, o]
          have hoa : o.addr = addr := by rw [ho_eq, eraseCloObj_addr] at hoa_e; exact hoa_e
          have howf : o.Wf := hrc_iff.1.1.2.1 o (List.getElem_mem hidx)
          have horc_eq : ((eraseCloState σ).objs[idx]'hidx_e).rc = o.rc := by
            rw [ho_eq, eraseCloObj_rc]
          have hbd : 0 < o.rc.toInt → o.rc.toNat + n < 2 ^ 31 - 1 := by
            simpa [horc_eq] using hbd_e
          let rc' := if 0 < o.rc.toInt then o.rc + BitVec.ofNat 32 n else o.rc
          let σ' : HState := { σ with objs := σ.objs.set idx (o.withRc rc') }
          have her_σ' : {
              eraseCloState σ with
              objs := (eraseCloState σ).objs.set idx
                (((eraseCloState σ).objs[idx]'hidx_e).withRc
                  (if 0 < ((eraseCloState σ).objs[idx]'hidx_e).rc.toInt then
                    ((eraseCloState σ).objs[idx]'hidx_e).rc + BitVec.ofNat 32 n
                   else ((eraseCloState σ).objs[idx]'hidx_e).rc)) } = eraseCloState σ' := by
            have hrc'_eq : (if 0 < ((eraseCloState σ).objs[idx]'hidx_e).rc.toInt then
                ((eraseCloState σ).objs[idx]'hidx_e).rc + BitVec.ofNat 32 n
               else ((eraseCloState σ).objs[idx]'hidx_e).rc) = rc' := by
              simp [rc', horc_eq]
            rw [hrc'_eq, ho_eq, ← eraseCloObj_withRc]
            simp [σ', eraseCloState]
          have hrc'_nn : 0 ≤ rc'.toInt := by
            by_cases hpos : 0 < o.rc.toInt
            · have hlt31 := hbd hpos
              have hval : (o.rc + BitVec.ofNat 32 n).toNat = o.rc.toNat + n := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
                  Nat.mod_eq_of_lt (by omega : o.rc.toNat + n < 2 ^ 32)]
              dsimp only [rc']; rw [ite_eq_left hpos, BitVec.toInt_eq_toNat_cond, hval]
              split <;> omega
            · dsimp only [rc']; rw [ite_eq_right hpos]; exact howf.2.2.1
          have hwf_σ' : ∀ o' ∈ σ'.objs, o'.Wf := by
            intro o' ho'; dsimp only [σ'] at ho'; rw [list_mem_set_iff hidx] at ho'
            rcases ho' with rfl | ⟨j, hj, _, rfl⟩
            · exact lcnfObj_wf_withRc howf hrc'_nn
            · exact hrc_iff.1.1.2.1 _ (List.getElem_mem hj)
          have hpres : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs, ObjDataEq q q' := by
            intro q hq hqwf
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
            by_cases hji : j = idx
            · subst hji
              exact ⟨o.withRc rc', (list_mem_set_iff hidx).mpr (Or.inl rfl),
                objDataEq_withRc hqwf rc' hrc'_nn⟩
            · exact ⟨σ.objs[j], (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, hji, rfl⟩),
                objDataEq_refl _ hqwf⟩
          have hdeq_lift : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
              ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
            intro q hq q' hq' hdeq_e
            have hqa : q'.addr = q.addr := by
              have := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at this
            dsimp only [σ'] at hq'; rw [list_mem_set_iff hidx] at hq'
            rcases hq' with rfl | ⟨j, hj, _, rfl⟩
            · have hqo : q = o := obj_eq_of_addr_nodup hrc_iff.1.2 hq (List.getElem_mem hidx)
                hqa.symm
              subst hqo; exact objDataEq_withRc howf rc' hrc'_nn
            · have hqj : q = σ.objs[j] := obj_eq_of_addr_nodup hrc_iff.1.2 hq
                (List.getElem_mem hj) hqa.symm
              rw [← hqj]; exact objDataEq_refl q (hrc_iff.1.1.2.1 q hq)
          exact ⟨idx, hidx, hoa, howf, hbd, hk_e σ' her_σ' hwf_σ' hpres hdeq_lift⟩
theorem del_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x : Nat} {k : LcCode}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm (.del x k) = true)
    (hchk : rf.ctx.checkExcl x "del" = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.del x k))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hres : ResStateInv σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx
        (sm.filter (·.1 != x)) k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP rem wr rcr Q Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      ResStateInv σ' rem wr rcr → rf'.envH = rf.envH ∧ rf'.envP = rf.envP ∧ rf'.extH = rf.extH ∧
        rf.ctx.consumeVar x = .ok rf'.ctx → HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.del x k) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  have hwf0 := hwf; rw [perceusHoCodeWf.eq_def] at hwf0
  rw [PRWpHo.eq_13] at hpr
  cases hcons : rf.ctx.consumeVar x with
  | error _ => simp [hcons] at hwf0
  | ok ctx1 =>
    simp only [hcons] at hwf0 hpr
    have hwf_u : perceusCodeWf (mkRcModEnv m) retTy jps rf.ctx sm (.del x .unreach) = true := by
      rw [perceusCodeWf.eq_17]; simp [hcons, perceusCodeWf]
    have hpr_u : PRWp m (mkRcModEnv m) retTy PResEnv.bot jps rf.ctx PResJEnv.empty
        (eraseCloEnvP ρP) rem wr rcr (fun _ _ _ _ => False) (fun _ _ _ _ => True)
        (.del x .unreach) := by
      rw [PRWp.eq_13]; simp [hcons, PRWp]
    let P_cont : HState → Prop := fun σ'_e =>
      ∀ (σ' : HState),
        σ'_e = eraseCloState σ' →
        (σ' = σ ∨ ∃ (idx : Nat) (_ : idx < σ.objs.length) (st' : RtC0State),
          σ' = { σ with st := st', objs := σ.objs.eraseIdx idx }) →
        HWp Δh rt retTy J rf.envH Qh Xh k σ'
    have hwp_e := del_step_ctx (Δh := HEnv.bot) (J := HJEnv.empty)
      (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
      (σ := eraseCloState σ) (σ0 := eraseCloState σ)
      (Qh := fun _ _ => False) (Xh := fun _ σ'_e => P_cont σ'_e)
      hwf_u hchk hpr_u hinv_e hclean hpo hnorc
      (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
      (handlesInHeap_eraseCloObj_iff.mpr hhih)
      (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hinv_e.1.1.2.1 hinv_e.1.2)
      (resStateInv_eraseCloState_iff.mpr hres)
      (fun {rf'_e} {σ'_e} _ _ hrc_e' hcl' hpo' hno' hpcb_e' hsth' hhih_e' hep_e'
          hres_e' _ hrel => by
        rw [HWp.eq_6]
        intro σ' hσ'_eq hσ'_cases
        subst hσ'_eq
        rcases rf'_e with ⟨ctx', envP_e', envH', extH', ghostH'⟩
        rcases hrel with ⟨henvH_eq, henvP_eq, hext_eq, hcons'⟩
        dsimp only [eraseCloFrame] at henvH_eq henvP_eq hext_eq hcons'
        subst henvH_eq; subst henvP_eq; subst hext_eq
        rw [hcons] at hcons'; injection hcons' with hce; subst hce
        let rf' : RcFrame := {
          ctx := ctx1, envP := rf.envP, envH := rf.envH, extH := rf.extH, ghostH := ghostH' }
        have hsub_objs : ∀ o' ∈ σ'.objs, o' ∈ σ.objs := by
          rcases hσ'_cases with rfl | ⟨idx, hidx, _, rfl⟩
          · exact fun _ h => h
          · exact fun o' ho' => (mem_of_mem_eraseIdx_nodup hrc_iff.1.2 hidx ho').1
        have hwf_σ' : ∀ o' ∈ σ'.objs, o'.Wf := fun o' ho' => hrc_iff.1.1.2.1 o' (hsub_objs o' ho')
        have hcln' : HeapClean rt σ' := heapClean_of_erased_wf hwf_σ' hrc_e'.1
        have hcp := consumeVar_ctx_props hrc_iff.2.1 hcons
        have hrc' : RcInvWith (modCloTab m) rt rf' σ' := by
          rcases hσ'_cases with rfl | ⟨idx, hidx, st', rfl⟩
          · exact lift_rcInvWith_preserve_data hrc hcln'
              (fun q hq hqwf => ⟨q, hq, objDataEq_refl q hqwf⟩) hrc_e' ⟨rfl, rfl⟩ hcp.1
          · refine rcInvWith_of_rcInv_erased hcln' hrc_e' fun u hu hlu => ?_
            have hgu' : ctx1.get? u.id = some u := rcCtx_get?_of_mem hrc_e'.2.1 hu
            have hl0 := (hcp.1 u.id).2 (by rw [hgu']; simp [hlu])
            cases hg0 : rf.ctx.get? u.id with
            | none => simp [hg0] at hl0
            | some u0 =>
              simp only [hg0, Option.map_some, Option.some.injEq] at hl0
              have hty_eq : u.ty = u0.ty := Option.some.inj (by
                have ht := (hcp.1 u.id).1; rwa [hgu', hg0] at ht)
              obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
                (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0
              rw [(RcCtx.get?_mem hg0).2] at hPu hHu
              refine ⟨pu, wu, hPu, hty_eq ▸ hHu, ?_⟩
              refine valRepWith_mono_pred (P := fun a => a ≠ (σ.objs[idx]'hidx).addr)
                (fun q hq hqwf hne =>
                  ⟨q, mem_eraseIdx_of_addr_ne hidx hq hne, objDataEq_refl q hqwf⟩)
                (fun q hq _ hne fld hfld hevf => by
                  have hqm := mem_eraseIdx_of_addr_ne hidx hq hne
                  obtain ⟨t, ht, hta⟩ := hcln'.1.2.2.1 q hqm fld hfld hevf
                  exact hta ▸ (mem_of_mem_eraseIdx_nodup hrc_iff.1.2 hidx ht).2)
                (hty_eq ▸ hvru)
                (fun hns bvu hwu hevu => by
                  obtain ⟨_, wu_e, _, hHu_e, hvru_e, _⟩ := hrc_e'.2.2.2.1 u hu hlu
                  dsimp only [rf'] at hHu_e
                  rw [hHu] at hHu_e; injection hHu_e with h1
                  have hweq : wu_e = Word.i64 bvu := (Prod.mk.inj h1).2.symm.trans hwu
                  obtain ⟨o_e, ho_e, hoa_e⟩ := valRep_even_mem (hweq ▸ hvru_e) hns hevu
                  obtain ⟨o, ho, hoa⟩ := mem_eraseCloObj_addr_iff.mp ⟨o_e, ho_e, hoa_e⟩
                  exact hoa ▸ (mem_of_mem_eraseIdx_nodup hrc_iff.1.2 hidx ho).2)
        have hdeq_lift : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
            ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
          intro q hq q' hq' hdeq_e
          have hqa : q'.addr = q.addr := by
            have := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at this
          have hqq' := obj_eq_of_addr_nodup hrc_iff.1.2 (hsub_objs q' hq') hq hqa
          rw [hqq']; exact objDataEq_refl q (hrc_iff.1.1.2.1 q hq)
        have hep_step : EntryPres rf σ rf' σ' :=
          entryPres_of_erased_step hrc_iff.1.1.2.1 hwf_σ' hdeq_lift hep_e'
        have hep' : EntryPres rf0 σ0 rf' σ' :=
          entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hepres hep_step
        exact hk (rf' := rf') hwf0 hpr hrc' hcl' hpo' hno'
          (parentChildBacked_eraseClo_iff.mp hpcb_e') hsth'
          (handlesInHeap_eraseCloObj_iff.mp hhih_e') hep'
          (resStateInv_eraseCloState_iff.mp hres_e') ⟨rfl, rfl, rfl, hcons⟩)
    rw [HWp.eq_13] at hwp_e ⊢
    dsimp only [eraseCloFrame] at hwp_e
    cases hgbv : rf.envH.getBV64? x with
    | none => simp [hgbv] at hwp_e
    | some addr =>
      simp only [hgbv] at hwp_e ⊢
      by_cases hodd : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hodd] at hwp_e ⊢
        rw [HWp.eq_6] at hwp_e
        exact hwp_e σ rfl (Or.inl rfl)
      · rw [ite_eq_right hodd] at hwp_e ⊢
        rcases hwp_e with ⟨idx, hidx_e, hoa_e, hk_e⟩
        have hidx : idx < σ.objs.length := by simpa [eraseCloState] using hidx_e
        have hoa : (σ.objs[idx]'hidx).addr = addr := by
          have hget_e : (eraseCloState σ).objs[idx]'hidx_e = eraseCloObj (σ.objs[idx]'hidx) := by
            simp [eraseCloState]
          rw [hget_e, eraseCloObj_addr] at hoa_e; exact hoa_e
        refine ⟨idx, hidx, hoa, fun st' hmeta hrem hwb => ?_⟩
        have hk_st := hk_e st' hmeta hrem hwb
        rw [HWp.eq_6] at hk_st
        let σ' : HState := { σ with st := st', objs := σ.objs.eraseIdx idx }
        have her_σ' : ({
            eraseCloState σ with
            st := st'
            objs := (eraseCloState σ).objs.eraseIdx idx } : HState) = eraseCloState σ' := by
          simp [σ', eraseCloState, map_eraseCloObj_eraseIdx]
        exact hk_st σ' her_σ' (Or.inr ⟨idx, hidx, st', rfl⟩)
theorem ctor_excl_obj_facts_ho {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hrc : RcInvWith ct rt rf σ) (_hclean : CleanVars rf.ctx)
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hexcl : ExclCtorHeap rf) {x : Nat} {vx : RcVar} (hgx : rf.ctx.get? x = some vx)
    (hno : vx.noRc = false) (hpers : vx.persistent = false) (_hrt : vx.resetTok = false)
    (_hown1 : vx.owned = 1) (hex : vx.excl = true) (hlx : vx.isLive = true)
    (hvx_ns : vx.ty.isScalar = false) {cidx : Nat} {fs : List PVal} {pscal : List UInt8}
    (hρx : ρP x = some (.ctor cidx fs pscal)) : ∃ hscal addr idx, ∃ hidx : idx < σ.objs.length,
      rf.envP x = some (.ctor cidx fs hscal) ∧ hscal.length = pscal.length ∧
      rf.envH x = some (vx.ty, .i64 addr) ∧ rf.envH.getBV64? x = some addr ∧
      addr &&& 1#64 = 0#64 ∧
      let o := σ.objs[idx]
      o.addr = addr ∧ o.Wf ∧ o.tag = cidx ∧ o.tag ≤ 244 ∧
      o.fields.length = fs.length ∧ o.scalarData = hscal ∧ o.rc = 1#32 ∧
      objFieldsRepWith ct fs o.fields σ.objs := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have ⟨hvx_m, hxid⟩ := RcCtx.get?_mem hgx
  have hx_shd := hshd vx hvx_m hlx; rw [hxid] at hx_shd
  obtain ⟨hscal, hE_x, hlen_eq⟩ :
      ∃ hscal, rf.envP x = some (.ctor cidx fs hscal) ∧ hscal.length = pscal.length := by
    cases hxi : isVarScalarInit sm x
    · simp only [hxi, Bool.false_eq_true, ↓reduceIte] at hx_shd
      obtain ⟨_, _, _, _, _, _, hs0, hρ0, hE0, hl1, hl2, _⟩ := hx_shd
      rw [hρx] at hρ0; cases hρ0; exact ⟨hs0, hE0, hl2.trans hl1.symm⟩
    · simp only [hxi, ↓reduceIte] at hx_shd; exact ⟨pscal, hx_shd ▸ hρx, rfl⟩
  obtain ⟨_, wx, hpx, hwx, hrx, hnon⟩ := (varInvWith_iff.mp (hrc_iff.2.2.2.1 vx hvx_m)) hlx
  rw [hxid, hE_x] at hpx; cases hpx
  have hnonsc : ¬vx.ty.isScalar = true := by simp [hvx_ns]
  have hrx' := valRepWith_iff.mp hrx
  simp only [hvx_ns, Bool.false_eq_true, ↓reduceIte] at hrx'
  obtain ⟨addr, hw_x, hobj_x, _⟩ := hrx'
  have hev : addr &&& 1#64 = 0#64 := by
    obtain ⟨bv0, hbv0, hev0⟩ := hexcl vx hvx_m hlx hex hno hpers cidx fs hscal (hxid ▸ hE_x)
    have h := (hw_x ▸ hwx).symm.trans hbv0; cases h; exact hev0
  rcases hobj_x with ⟨_, _, _, htag_bv⟩ | ⟨_, o, ho, hoa, howf, hotag, hotle, hosc, hof⟩
  · rw [htag_bv] at hev; exact absurd hev (boxNat_and1_ne_zero cidx)
  · obtain ⟨idx, hidx, hget_idx⟩ := obj_mem_idx ho
    have haddr : σ.objs[idx].addr = addr := hget_idx ▸ hoa
    have henvh_x : rf.envH x = some (vx.ty, .i64 addr) := hxid ▸ hw_x ▸ hwx
    have horc1 : σ.objs[idx].rc = 1#32 := by
      obtain ⟨bv0, hwb0, _, _, hex0, _⟩ := hnon hnonsc
      have heqbv : addr = bv0 := by
        have h := henvh_x.symm.trans (hxid ▸ hwb0 ▸ hwx); cases h; rfl
      obtain ⟨q, hq, hqa, hqrc1⟩ := (hex0 hex).2.2.2 (heqbv ▸ hev)
      have hqeq := obj_eq_of_addr_nodup hrc_iff.1.2 hq (List.getElem_mem hidx)
        (hqa.trans (heqbv ▸ haddr).symm)
      exact hqeq ▸ hqrc1
    have hgbv_x : rf.envH.getBV64? x = some addr := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, henvh_x, Word.toBV64?, Word.i64]
    refine ⟨hscal, addr, idx, hidx, hE_x, hlen_eq, henvh_x, hgbv_x, hev, haddr,
      hget_idx ▸ howf, hget_idx ▸ hotag, hget_idx ▸ hotle,
      hget_idx ▸ (objFieldsRepWith_length hof).symm, hget_idx ▸ hosc, horc1, hget_idx ▸ hof⟩
theorem exclDataTagMut_lift_ho {ct : CloTab} {rt : BitVec 64} {rf0 rf : RcFrame}
    {σ0 σ : HState} {x : Nat} {vx : RcVar}
    (hrc : RcInvWith ct rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hexcl : ExclCtorHeap rf)
    (hgx : rf.ctx.get? x = some vx) (hno : vx.noRc = false) (hpers : vx.persistent = false)
    (hrt : vx.resetTok = false) (hown1 : vx.owned = 1) (hex : vx.excl = true)
    (hvx_ns : vx.ty.isScalar = false) (hvx_nt : vx.ty ≠ .tagged)
    {addr : BitVec 64} (henvh_x : rf.envH x = some (vx.ty, .i64 addr))
    (hev : addr &&& 1#64 = 0#64) {idx : Nat} (hidx : idx < σ.objs.length)
    (haddr : (σ.objs[idx]'hidx).addr = addr) (horc1 : (σ.objs[idx]'hidx).rc = 1#32)
    (hotle : (σ.objs[idx]'hidx).tag ≤ 244)
    {fs : List PVal} (hof : objFieldsRepWith ct fs (σ.objs[idx]'hidx).fields σ.objs)
    (o' : LcnfObj) (ho'w : o'.Wf) (ho'a : o'.addr = addr) (ho'rc : o'.rc = 1#32)
    (ho'tle : o'.tag ≤ 244) (ho'f : o'.fields = (σ.objs[idx]'hidx).fields)
    (hne_pair : ¬(fs = [] ∧ o'.scalarData = [])) :
    let σ' : HState := { σ with objs := σ.objs.set idx o' }
    let pv_h := PVal.ctor o'.tag fs o'.scalarData
    let rf' : RcFrame := { rf with envP := rf.envP.set x pv_h }
    RcInvWith ct rt rf' σ' ∧ CleanVars rf'.ctx ∧ ParentsOwned rf'.ctx ∧ NoRcCorrect rf'.ctx ∧
      ParentChildBacked rf' σ'.objs ∧ SharedTargetsHeap rf' ∧
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs ∧ EntryPres rf0 σ0 rf' σ' ∧
      SharedBoolVars rf'.ctx ∧ ExclCtorHeap rf' := by
  intro σ' pv_h rf'
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  have hvm := (RcCtx.get?_mem hgx).1
  have hxid := (RcCtx.get?_mem hgx).2
  have hidx_e : idx < (eraseCloState σ).objs.length := by simpa [eraseCloState] using hidx
  have hne_clo_old : (σ.objs[idx]'hidx).tag ≠ closureTag := by unfold closureTag; omega
  have hne_clo_new : o'.tag ≠ closureTag := by unfold closureTag; omega
  have hget_e : (eraseCloState σ).objs[idx]'hidx_e = σ.objs[idx]'hidx := by
    simp [eraseCloState, eraseCloObj_eq_self hne_clo_old]
  have ho'ch : o'.childFields = (σ.objs[idx]'hidx).childFields := by
    simp [LcnfObj.childFields, hotle, ho'tle, ho'f]
  have hdisj := excl_disjoint_facts hinv_e hclean hpo
    (parentChildBacked_eraseClo_iff.mpr hpcb) hvm hno hpers hrt hown1
    (hxid ▸ henvh_x) (List.getElem_mem hidx_e) (hget_e ▸ hrc_iff.1.1.2.1 _ (List.getElem_mem hidx))
    (hget_e ▸ haddr) (hget_e ▸ horc1)
  obtain ⟨_, _, hnot_self_e, hlive_ne, hchild_ne_e, _⟩ := hdisj
  have hpres_p : ∀ q ∈ σ.objs, q.Wf → q.addr ≠ addr → ∃ q' ∈ σ'.objs, ObjDataEq q q' := by
    intro q hq hqwf hqne
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hjne : j ≠ idx := fun h => by subst h; exact hqne haddr
    exact ⟨σ.objs[j], (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, hjne, rfl⟩),
      objDataEq_refl _ hqwf⟩
  have hchild_ne : ∀ q ∈ σ.objs, q.Wf → q.addr ≠ addr →
      ∀ f ∈ q.childFields, f &&& 1#64 = 0#64 → f ≠ addr := by
    intro q hq hqwf hqne f hf hevf
    exact hchild_ne_e (eraseCloObj q) (List.mem_map_of_mem hq) (eraseCloObj_wf hqwf)
      (by rwa [eraseCloObj_addr]) f ((eraseCloObj_childFields q).symm ▸ hf) hevf
  have hvr_h : ValRepWith ct vx.ty pv_h (Word.i64 addr) σ'.objs := by
    rw [valRepWith_iff]; simp only [hvx_ns, Bool.false_eq_true, ↓reduceIte]
    refine ⟨addr, rfl, Or.inr ⟨hne_pair, o', (list_mem_set_iff hidx).mpr (Or.inl rfl),
      ho'a, ho'w, rfl, ho'tle, rfl, ?_⟩, fun _ => hev, fun ht => absurd ht hvx_nt⟩
    rw [ho'f]
    refine objFieldsRepWith_mono_pred (P := fun a => a ≠ addr) hpres_p hchild_ne hof
      fun f hf _ heq => hnot_self_e ?_
    rw [hget_e]; simp only [LcnfObj.childFields, hotle]; exact heq ▸ hf
  have her_σ' : (eraseCloState σ).objs.set idx o' = (eraseCloState σ').objs := by
    simp [σ', eraseCloState, eraseCloObj_eq_self hne_clo_new]
  have hrep_e' : ValRep vx.ty (eraseCloPVal pv_h) (Word.i64 addr)
      ((eraseCloState σ).objs.set idx o') := by
    rw [her_σ']; exact valRep_eraseClo hvr_h
  have hcore_e := exclDataTagMut_rcInv
    (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
    (σ := eraseCloState σ) (σ0 := eraseCloState σ)
    hinv_e hclean hpo hnorc (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
    (handlesInHeap_eraseCloObj_iff.mpr hhih)
    (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hinv_e.1.1.2.1 hinv_e.1.2)
    hsbv (exclCtorHeap_eraseCloFrame_iff.mpr hexcl)
    hgx hno hpers hrt hown1 hex henvh_x hev hidx_e (hget_e ▸ haddr) (hget_e ▸ horc1)
    o' ho'w ho'a ho'rc (hget_e ▸ ho'ch) (eraseCloPVal pv_h) hrep_e'
  obtain ⟨hinv_e', hclean', hpo', hnorc', hpcb_e', hsth', hhih_e', hep_e', hsbv', hexcl_e'⟩ :=
    hcore_e
  have her_rf' :
      { eraseCloFrame rf with envP := (eraseCloFrame rf).envP.set x (eraseCloPVal pv_h) } =
      eraseCloFrame rf' := by
    simp [rf', eraseCloFrame, eraseCloEnvP_set]
  have her_st' : { eraseCloState σ with objs := (eraseCloState σ).objs.set idx o' } =
      eraseCloState σ' := by
    simp [σ', eraseCloState, eraseCloObj_eq_self hne_clo_new]
  rw [her_rf', her_st'] at hinv_e' hep_e'
  rw [her_rf'] at hpcb_e' hexcl_e'
  rw [her_st'] at hpcb_e' hhih_e'
  have hwf_σ' : ∀ q' ∈ σ'.objs, q'.Wf := by
    intro q' hq'; dsimp only [σ'] at hq'; rw [list_mem_set_iff hidx] at hq'
    rcases hq' with rfl | ⟨j, hj, _, rfl⟩
    · exact ho'w
    · exact hrc_iff.1.1.2.1 _ (List.getElem_mem hj)
  have hcln' : HeapClean rt σ' := heapClean_of_erased_wf hwf_σ' hinv_e'.1
  have hrc' : RcInvWith ct rt rf' σ' := by
    refine rcInvWith_of_rcInv_erased hcln' hinv_e' fun u hu hlu => ?_
    by_cases hux : u.id = x
    · have hueq : u = vx := rcVar_eq_of_mem_nodup hrc_iff.2.1 hu hvm (hux.trans hxid.symm)
      subst hueq
      exact ⟨pv_h, .i64 addr, by simp [rf', PValEnv.set, hxid], hxid ▸ henvh_x, hvr_h⟩
    · obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ := (varInvWith_iff.mp (hrc_iff.2.2.2.1 u hu)) hlu
      have hvru' : ValRepWith ct u.ty pu wu σ'.objs :=
        valRepWith_mono_pred (P := fun a => a ≠ addr) hpres_p hchild_ne hvru
          fun hns bvu hwu _ =>
            hlive_ne u hu (fun h => hux (h.trans hxid)) hlu
              (Bool.not_eq_true' u.ty.isScalar |>.mpr (Bool.eq_false_iff.mpr hns)) bvu (hwu ▸ hHu)
      exact ⟨pu, wu, by simp [rf', PValEnv.set, hux, hPu], hHu, hvru'⟩
  have hdeq_lift : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
      ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
    intro q hq q' hq' hdeq_e
    have hqa : q'.addr = q.addr := by
      have := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at this
    dsimp only [σ'] at hq'; rw [list_mem_set_iff hidx] at hq'
    rcases hq' with rfl | ⟨j, hj, _, rfl⟩
    · have hqo := obj_eq_of_addr_nodup hrc_iff.1.2 hq (List.getElem_mem hidx)
        (hqa.symm.trans (ho'a.trans haddr.symm))
      rw [hqo, eraseCloObj_eq_self hne_clo_old, eraseCloObj_eq_self hne_clo_new] at hdeq_e
      rwa [hqo]
    · have hqj := obj_eq_of_addr_nodup hrc_iff.1.2 hq (List.getElem_mem hj) hqa.symm
      rw [hqj]; exact objDataEq_refl _ (hrc_iff.1.1.2.1 _ (List.getElem_mem hj))
  have hep_step : EntryPres rf σ rf' σ' :=
    entryPres_of_erased_step hrc_iff.1.1.2.1 hwf_σ' hdeq_lift hep_e'
  exact ⟨hrc', hclean', hpo', hnorc', parentChildBacked_eraseClo_iff.mp hpcb_e', hsth',
    handlesInHeap_eraseCloObj_iff.mp hhih_e',
    entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hepres hep_step,
    hsbv', exclCtorHeap_eraseCloFrame_iff.mp hexcl_e'⟩
end
end LeanQbe.T.LeanLCNF.Sem
