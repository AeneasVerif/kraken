module
public import LeanQbe.T.LeanLCNF.Sem.PLemmas
public import LeanQbe.T.LeanLCNF.Sem.PerceusSim
set_option autoImplicit false
namespace LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
public section
theorem handlesRcSound_shrink {h1 h2 : List (BitVec 64)} {objs : List LcnfObj}
    (hle : ∀ a, h2.count a ≤ h1.count a) (hs : HandlesRcSound h1 objs) :
    HandlesRcSound h2 objs :=
  ⟨hs.1, fun q hq hrc => Nat.le_trans (Nat.add_le_add_left (hle q.addr) _) (hs.2 q hq hrc)⟩
/-- Prove Tier-H `HWp` for a single declaration `d ∈ m.decls` from `PRWp` and entry `RcInv`. -/
theorem perceus_decl_ok_res {m : LcModule} {Δr : PResEnv} {Δh : HEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hcompat : PRCallCompat m Δr Δh)
    {d : LcDecl} (hd : d ∈ m.decls) {rt0 rt : BitVec 64} {pvs : List PVal} {as : List Word}
    {extH ghostH : List (BitVec 64)} {σ : HState} {rem wr rcr : Nat}
    {Pr : PResPost} {Er : PResXPost} {Q : HPost} {X : HXPost}
    (h_len : pvs.length = d.params.length) (h_match : paramsMatch d.params as)
    (h_rc : RcInv rt0 (entryRcFrame d pvs as extH ghostH) σ)
    (h_hih : HandlesInHeap (extH ++ ghostH) σ.objs)
    (h_res : ResStateInv σ rem wr rcr) (h_inv : HInv rt σ)
    (h_pr : PRWp m (mkRcModEnv m) d.retTy Δr [] (RcCtx.mk [] [] |>.bindParams d.params)
      PResJEnv.empty (PValEnv.empty.bindAll d.params pvs) rem wr rcr Pr Er d.body)
    (hq : ∀ r rw σ' rem' wr' rcr',
      Pr r rem' wr' rcr' → HeapClean rt0 σ' → ResStateInv σ' rem' wr' rcr' →
      ValRep d.retTy r rw σ'.objs → (¬d.retTy.isScalar = true → ¬d.retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
      HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
      CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' → Q rw σ')
    (hx : ∀ c rem' wr' rcr' σ', Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ') :
    HWp Δh rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ := by
  have _ := h_len
  obtain ⟨_, hmod⟩ := perceusModWf_facts hmwf
  have hd_f := hmod d hd
  have hmwf' : ∀ d0 ∈ m.decls,
      !isPrimName d0.name = true ∧ (d0.params.map LcParam.id).Nodup :=
    fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.1⟩
  obtain ⟨jumps, hcc⟩ := rcCheck_decl_checkCode hrc hd
  let rf0 := entryRcFrame d pvs as extH ghostH
  have hrc' : RcInv rt rf0 σ := rcInv_swap_rt h_rc h_inv
  have hclean0 := entryRcFrame_clean d
  have hsbv0 : SharedBoolVars rf0.ctx := fun p hp => by
    simp only [rf0, entryRcFrame, bindParams_sharedPreds] at hp; cases hp
  exact perceus_code_sim hmwf' hcompat d.body (rf0 := rf0) (rf := rf0) (σ0 := σ) (σ := σ)
    (sm := []) (jpsOk := []) hcc hd_f.2.2 h_pr hrc' hclean0.1
    (parentsOwned_entry d.params hd_f.2.1) (noRcCorrect_init d.params)
    (parentChildBacked_init d pvs as extH ghostH)
    (sharedTargetsHeap_init d.params rf0.envP rf0.envH extH ghostH) h_hih
    (entryPres_refl rf0 σ hrc'.1.1.2.1 hrc'.1.2) hsbv0 (sharedBoolPreds_init d.params)
    (exclCtorHeap_init d.params rf0.envP rf0.envH extH ghostH) List.nodup_nil
    (fun _ _ _ => rfl) h_res ⟨List.nodup_nil, fun _ h => nomatch h⟩
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun hPr hc' hres' hvr hno hsnd hep' =>
      hq _ _ _ _ _ _ hPr (heapClean_swap_rt hc' h_rc.1.1.1.2.1) hres' hvr hno
        (handlesRcSound_shrink (fun a => by
          simp only [List.count_append, hep'.2.2.1]
          exact Nat.add_le_add_left (hep'.2.2.2.2 a) _) hsnd)
        (entryPres_to_callPreserve hd_f.2.1 h_match hep'))
    (fun hEr => hx _ _ _ _ _ hEr)
theorem prCallCompat_of_hOfPR {m : LcModule} {Δr : PResEnv} :
    PRCallCompat m Δr (hOfPR m Δr) := by
  unfold PRCallCompat
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs hws hrc _ _ hhih hres hΔr
  have _ := hws
  let Ph : HPost := fun rw σ' =>
    CallPostOk rt d (calleeRf.extH ++ calleeRf.ghostH) (nonScalarWords d.params ws) σ σ' rw P
  let Eh : HXPost := fun c σ' => CallExcOk rt σ' c E
  refine ⟨Ph, Eh, ?_, fun _ _ h => h, fun _ _ h => h⟩
  exact ⟨rt, d, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, P, E,
    hd, rfl, hrf ▸ hrc, hhih, hres, hpvs, hΔr,
    fun r rw σ' rem' wr' rcr' hP hc' hres' hvr hno hsnd hcpres =>
      ⟨r, rem', wr', rcr', hP, hc', hvr, hno, List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
    fun c rem' wr' rcr' σ' hE => ⟨c, rem', wr', rcr', hE, rfl⟩⟩
theorem prCallCompat_of_hOfPRIdx {m : LcModule} {Δr : Nat → PResEnv} (k : Nat) :
    PRCallCompat m (match k with | 0 => PResEnv.bot | k' + 1 => Δr k')
      (match k with | 0 => HEnv.bot | k' + 1 => hOfPRIdx m Δr k') := by
  unfold PRCallCompat
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs hws hrc _ _ hhih hres hΔr
  have _ := hws
  cases k with
  | zero => exact False.elim hΔr
  | succ k' =>
    let Ph : HPost := fun rw σ' =>
      CallPostOk rt d (calleeRf.extH ++ calleeRf.ghostH) (nonScalarWords d.params ws) σ σ' rw P
    let Eh : HXPost := fun c σ' => CallExcOk rt σ' c E
    refine ⟨Ph, Eh, ?_, fun _ _ h => h, fun _ _ h => h⟩
    exact ⟨rt, d, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, P, E,
      hd, rfl, hrf ▸ hrc, hhih, hres, hpvs, hΔr,
      fun r rw σ' rem' wr' rcr' hP hc' hres' hvr hno hsnd hcpres =>
        ⟨r, rem', wr', rcr', hP, hc', hvr, hno, List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
      fun c rem' wr' rcr' σ' hE => ⟨c, rem', wr', rcr', hE, rfl⟩⟩
/-- Resource-aware Perceus soundness for acyclic / fixed-contract modules. -/
theorem perceus_sound_res {m : LcModule} {Δr : PResEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpres : PResOk Δr m) :
    HModuleOk (hOfPR m Δr) m := by
  unfold HModuleOk
  intro d hd rt as σ Q X hinv hmatch hspec
  obtain ⟨rt0, d', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er,
    hd', hnm, hrc0, hhih, hres, hlen, hdr, hq, hx⟩ := hspec
  obtain ⟨hnd, _⟩ := perceusModWf_facts hmwf
  obtain rfl : d = d' := (mod_decl_unique hnd hd hd' hnm).symm
  have hpr := hpres d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen hdr
  exact perceus_decl_ok_res hrc hmwf prCallCompat_of_hOfPR hd hlen hmatch hrc0 hhih hres hinv hpr
    hq hx
/-- Resource-aware Perceus soundness for measure-indexed / self-tail / recursive modules. -/
theorem perceus_sound_res_idx {m : LcModule} {Δr : Nat → PResEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpres : PResOkIdx Δr m) :
    HModuleOkIdx (hOfPRIdx m Δr) m := by
  unfold HModuleOkIdx
  refine ⟨hOfPRIdx_le hpres.1, fun k d hd rt as σ Q X hinv hmatch hspec => ?_⟩
  obtain ⟨rt0, d', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er,
    hd', hnm, hrc0, hhih, hres, hlen, hdr, hq, hx⟩ := hspec
  obtain ⟨hnd, _⟩ := perceusModWf_facts hmwf
  obtain rfl : d = d' := (mod_decl_unique hnd hd hd' hnm).symm
  have hpr := hpres.2 k d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen hdr
  exact perceus_decl_ok_res hrc hmwf (prCallCompat_of_hOfPRIdx k) hd hlen hmatch
    hrc0 hhih hres hinv hpr hq hx
theorem prCallCompat_of_hOfP {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hpres : PResOk Δr m) :
    PRCallCompat m (combinedPRes Δp Δr) (hOfP m Δp) := by
  unfold PRCallCompat
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs hws hrc _ _ hhih hres hcomb
  have _ := hws
  rcases hcomb with ⟨Qp, Xp, Pr, Er, hdp, hdr, hP, hE⟩
  let Ph : HPost := fun rw σ' =>
    CallPostOk rt d (calleeRf.extH ++ calleeRf.ghostH) (nonScalarWords d.params ws) σ σ' rw P
  let Eh : HXPost := fun c σ' => CallExcOk rt σ' c E
  refine ⟨Ph, Eh, ?_, fun _ _ h => h, fun _ _ h => h⟩
  exact ⟨rt, d, Δr, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, Qp, Xp, Pr, Er,
    hd, rfl, hpres, hrf ▸ hrc, hhih, hres, hpvs, hdp, hdr,
    fun r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcpres =>
      ⟨r, rem', wr', rcr', hP r rem' wr' rcr' hqp hpr, hc', hvr, hno,
        List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
    fun c rem' wr' rcr' σ' hxp her => ⟨c, rem', wr', rcr', hE c rem' wr' rcr' hxp her, rfl⟩⟩
theorem prCallCompat_of_hOfPIdx {m : LcModule} {Δp : Nat → PEnv} {Δr : Nat → PResEnv}
    (hpres : PResOkIdx Δr m) (k : Nat) : PRCallCompat m
      (combinedPRes (match k with | 0 => PEnv.bot | k' + 1 => Δp k')
        (match k with | 0 => PResEnv.bot | k' + 1 => Δr k'))
      (match k with | 0 => HEnv.bot | k' + 1 => hOfPIdx m Δp k') := by
  unfold PRCallCompat
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs hws hrc _ _ hhih hres hcomb
  have _ := hws
  rcases hcomb with ⟨Qp, Xp, Pr, Er, hdp, hdr, hP, hE⟩
  cases k with
  | zero => exact False.elim hdp
  | succ k' =>
    let Ph : HPost := fun rw σ' =>
      CallPostOk rt d (calleeRf.extH ++ calleeRf.ghostH) (nonScalarWords d.params ws) σ σ' rw P
    let Eh : HXPost := fun c σ' => CallExcOk rt σ' c E
    refine ⟨Ph, Eh, ?_, fun _ _ h => h, fun _ _ h => h⟩
    exact ⟨rt, d, Δr, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, Qp, Xp, Pr, Er,
      hd, rfl, hpres, hrf ▸ hrc, hhih, hres, hpvs, hdp, hdr,
      fun r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcpres =>
        ⟨r, rem', wr', rcr', hP r rem' wr' rcr' hqp hpr, hc', hvr, hno,
          List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
      fun c rem' wr' rcr' σ' hxp her => ⟨c, rem', wr', rcr', hE c rem' wr' rcr' hxp her, rfl⟩⟩
/-- **Top-level Perceus Soundness (`perceus_sound`)**:
if `m` passes `RcCheck`, `perceusModWf`, and pure `PModuleOk Δp m`,
then `m` satisfies Tier-H `HModuleOk (hOfP m Δp) m`. -/
theorem perceus_sound {m : LcModule} {Δp : PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpure : PModuleOk Δp m) :
    HModuleOk (hOfP m Δp) m := by
  unfold HModuleOk
  intro d hd rt as σ Q X hinv hmatch hspec
  obtain ⟨rt0, d', Δr', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
    hd', hnm, hres', hrc0, hhih, hres_s, hlen, hdp, hdr, hq, hx⟩ := hspec
  obtain ⟨hnd, hmod⟩ := perceusModWf_facts hmwf
  obtain rfl : d = d' := (mod_decl_unique hnd hd hd' hnm).symm
  have hmwf' : ∀ d0 ∈ m.decls,
      !isPrimName d0.name = true ∧ (d0.params.map LcParam.id).Nodup :=
    fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.1⟩
  obtain ⟨jumps, hcc⟩ := rcCheck_decl_checkCode hrc hd
  have hw := hpure d hd pvs Qp Xp hlen hdp
  have hr := hres' d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen hdr
  have hpr := PWp_PRWp_combine hmwf' d.body (Jc := PResJEnv.empty) hcc (hmod d hd).2.2
    (fun _ h => nomatch h) hw hr
  exact perceus_decl_ok_res hrc hmwf (prCallCompat_of_hOfP hres') hd hlen hmatch hrc0 hhih hres_s
    hinv hpr
    (fun r rw σ' rem' wr' rcr' ⟨hqp, hpr_ok⟩ =>
      hq r rw σ' rem' wr' rcr' hqp hpr_ok)
    (fun c rem' wr' rcr' σ' ⟨hxp, her⟩ => hx c rem' wr' rcr' σ' hxp her)
/-- **Top-level Indexed Perceus Soundness (`perceus_sound_idx`)**:
measure-indexed soundness for recursive / self-tail modules `PModuleOkIdx Δp m`. -/
theorem perceus_sound_idx {m : LcModule} {Δp : Nat → PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpure : PModuleOkIdx Δp m) :
    HModuleOkIdx (hOfPIdx m Δp) m := by
  unfold HModuleOkIdx
  refine ⟨hOfPIdx_le hpure.1, fun k d hd rt as σ Q X hinv hmatch hspec => ?_⟩
  obtain ⟨rt0, d', Δr', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
    hd', hnm, hres', hrc0, hhih, hres_s, hlen, hdp, hdr, hq, hx⟩ := hspec
  obtain ⟨hnd, hmod⟩ := perceusModWf_facts hmwf
  obtain rfl : d = d' := (mod_decl_unique hnd hd hd' hnm).symm
  have hmwf' : ∀ d0 ∈ m.decls,
      !isPrimName d0.name = true ∧ (d0.params.map LcParam.id).Nodup :=
    fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.1⟩
  obtain ⟨jumps, hcc⟩ := rcCheck_decl_checkCode hrc hd
  have hw := hpure.2 k d hd pvs Qp Xp hlen hdp
  have hr := hres'.2 k d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen hdr
  have hpr := PWp_PRWp_combine hmwf' d.body (Jc := PResJEnv.empty) hcc (hmod d hd).2.2
    (fun _ h => nomatch h) hw hr
  exact perceus_decl_ok_res hrc hmwf
    (prCallCompat_of_hOfPIdx hres' k) hd hlen hmatch hrc0 hhih hres_s hinv hpr
    (fun r rw σ' rem' wr' rcr' ⟨hqp, hpr_ok⟩ =>
      hq r rw σ' rem' wr' rcr' hqp hpr_ok)
    (fun c rem' wr' rcr' σ' ⟨hxp, her⟩ => hx c rem' wr' rcr' σ' hxp her)
@[simp] private theorem lcTy_beq_eq {t1 t2 : LcTy} : (t1 == t2) = true ↔ t1 = t2 := by
  cases t1 <;> cases t2 <;> decide
theorem jmp_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {Jp : PResJEnv} {Jh : HJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jpsOk : List JpEntry} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr j : Nat} {as : List LcArg}
    {jumps : List (Nat × RcCtx)}
    (hchk : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx (.jmp j as) =
      .ok jumps)
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
      (.jmp j as) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP
      rem wr rcr Q Xp (.jmp j as))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hst : SharedTargetsHeap rf) (hheap : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hexcl : ExclCtorHeap rf) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hrs : ResStateInv σ rem wr rcr)
    (hjps : JpsOkWith (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf ρP jumps) (hjlnm : ∀ e ∈ jpsOk,
      jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars (.jmp j as) = true)
    (hpw_j : ∀ e ∈ jpsOk, e.info.id = j → ∀ pvs, ρP.evalArgs as = some pvs → e.PBody pvs) :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.jmp j as) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  dsimp only [checkCode] at hchk
  cases hfd : (jpsOk.map JpEntry.info).find? (fun x => x.id == j) with
  | none => rw [hfd] at hchk; cases hchk
  | some info =>
    rw [hfd] at hchk
    obtain ⟨ctx1, ha1, hrest⟩ := except_bind_ok hchk
    obtain ⟨⟨⟩, hleaks, hjumps⟩ := except_bind_ok hrest
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hjumps
    obtain ⟨e, he_mem, rfl, heid⟩ := jpsOk_find?_mem hfd
    obtain ⟨hok, hlive, hjmp_w⟩ := hjps e he_mem
    have hw_base : CtxWeakens e.baseCtx (ctx1.restrict e.info.scopeIds) :=
      hjmp_w (j, ctx1.restrict e.info.scopeIds)
        (by rw [← hjumps]; exact List.mem_singleton.mpr rfl) heid.symm
    have hwf_fo : perceusCodeWf (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
        (.jmp j as) = true := hwf
    dsimp only [perceusCodeWf] at hwf_fo
    simp only [Bool.and_eq_true, hfd, ha1] at hwf_fo
    rcases hwf_fo with ⟨harg_sc, ⟨hmatch, hnoSh⟩, hbext⟩
    have hall_live := applyArgs_var_live hinv_e.2.1 hclean ha1
    obtain ⟨pvs_rf, hpvs_rf, hlen_pvs⟩ := evalArgs_some_live hall_live fun v hv hvl => by
      obtain ⟨pv, _, hP, _⟩ := (varInvWith_iff.mp (hrc_iff.2.2.2.1 v hv)) hvl
      exact ⟨pv, hP⟩
    obtain ⟨ws, hws, hlen_ws⟩ := evalArgsOwn_some hinv_e hall_live
    have hpvs_eq : ρP.evalArgs as = rf.envP.evalArgs as :=
      evalArgs_of_shadowOk hsh harg_sc hall_live
    dsimp only [PRWpHo] at hpr; rw [hpvs_eq, hpvs_rf] at hpr
    have hpb := hpw_j e he_mem heid pvs_rf (hpvs_eq.trans hpvs_rf)
    obtain ⟨hlen_p, hk_e⟩ := hok.2.2.2.2.2.2.2 pvs_rf rem wr rcr (heid ▸ hpr) hpb
    have hlen3 : as.length = e.info.params.length := hlen_pvs.symm.trans hlen_p
    have hlen2 : ws.length = e.info.params.length := hlen_ws.trans hlen3
    have hpvs_rf_e : (eraseCloFrame rf).envP.evalArgs as = some (pvs_rf.map eraseCloPVal) := by
      dsimp only [eraseCloFrame]; rw [eraseCloEnvP_evalArgs, hpvs_rf]; rfl
    have hpm : paramsMatch e.info.params ws :=
      paramsMatch_of_argsMatchTys hinv_e e.info.params as (pvs_rf.map eraseCloPVal) ws
        hmatch hpvs_rf_e hws hall_live
    have hnoMut : ∀ id ∈ baseCtxLiveIds e.baseCtx, id ∉ e.mutVars := by
      have hj0 := hjlnm e he_mem
      dsimp only [jpLiveNoMut] at hj0
      simp only [heid, beq_self_eq_true, ↓reduceIte] at hj0
      intro id hid hin
      have h1 : e.mutVars.any (baseCtxLiveIds e.baseCtx).contains = true :=
        List.any_eq_true.mpr ⟨id, hin, List.contains_iff_mem.mpr hid⟩
      simp [h1] at hj0
    let e_er : JpEntry := { e with envPJp := eraseCloEnvP e.envPJp }
    have hok_er : JpEntryOk rt (eraseCloFrame rf) (eraseCloState σ)
        PResJEnv.empty (fun _ _ _ => True) e_er :=
      ⟨hok.1, hok.2.1.trans hep.2.2.1.symm, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1,
        hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, fun _ _ _ _ hf => False.elim hf⟩
    have hlive_er : JpEntryLiveAgree e_er (eraseCloFrame rf) (eraseCloEnvP ρP) :=
      ⟨fun id hid hnot hl => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hlive.1 id hid hnot hl
        exact ⟨congrArg (Option.map eraseCloPVal) h1, h2,
          congrArg (Option.map eraseCloPVal) h3, h4, h5⟩,
       fun p hp h1 hnot => hlive.2 p hp h1 hnot⟩
    have hbp_e := jmp_bindParams_invs hinv_e hclean hpo hnorc
      (parentChildBacked_eraseClo_iff.mpr hpcb) hst
      (handlesInHeap_eraseCloObj_iff.mpr hheap)
      (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hinv_e.1.1.2.1 hinv_e.1.2)
      hsbv hsbp (exclCtorHeap_eraseCloFrame_iff.mpr hexcl)
      hok_er hlive_er ha1 hleaks hmatch hnoSh hbext hw_base hnoMut
      hpvs_rf_e hws (by simpa using hlen_p) hlen2 hlen3 hall_live
    rcases hbp_e with ⟨hinvB_e, hcleanB, hpoB, hnorcB, hpcbB_e, hstB, hheapB_e, hepB_e,
      hsbvB, hsbpB, hexclB_e⟩
    let rfB : RcFrame := {
      ctx := e.baseCtx.bindParams e.info.params, envP := e.envPJp.bindAll e.info.params pvs_rf,
      envH := e.envHJp.bindAll e.info.params ws, extH := e.extH, ghostH := rf.ghostH }
    have her_rfB : eraseCloFrame rfB = {
        ctx := e.baseCtx.bindParams e.info.params,
        envP := e_er.envPJp.bindAll e.info.params (pvs_rf.map eraseCloPVal),
        envH := e.envHJp.bindAll e.info.params ws, extH := e.extH, ghostH := rf.ghostH } := by
      simp [rfB, e_er, eraseCloFrame, eraseCloEnvP_bindAll]
    have hinvB : RcInvWith (modCloTab m) rt rfB σ := by
      refine rcInvWith_of_rcInv_erased hrc_iff.1 (her_rfB.symm ▸ hinvB_e) fun u hu hlu => ?_
      have hsB := hok.2.2.2.2.1
      have hndP := hok.2.2.1
      rcases bindParams_mem_cases hsB.1 hndP hu with ⟨hu_base, hnotP⟩ | ⟨p, hp_mem, huid, huty⟩
      · have hid_live : u.id ∈ baseCtxLiveIds e.baseCtx :=
          List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu_base, hlu⟩, rfl⟩
        obtain ⟨vS, hvS_mem, hvS_id, _, _, hvS_no, hvS_ps, hvS_ow, hvS_br, _, hvS_rt⟩ :=
          hw_base.2.2.1 u hu_base
        have hvS_live : vS.isLive = true := by
          by_cases hrt : vS.resetTok = true
          · simp [RcVar.isLive, hrt]
          · have hrtF : vS.resetTok = false := Bool.eq_false_iff.mpr hrt
            have hurtF : u.resetTok = false := hvS_rt hrtF
            simp only [RcVar.isLive, hurtF, Bool.or_false, Bool.or_eq_true] at hlu
            rcases hlu with ((h1 | h2) | h3) | h4
            · simp [RcVar.isLive, ← hvS_no, h1]
            · simp [RcVar.isLive, ← hvS_ps, h2]
            · simp [RcVar.isLive, ← hvS_ow, h3]
            · simp [RcVar.isLive, (hvS_br h4).1]
        have hv1_mem : vS ∈ ctx1.vars := (restrict_mem_iff.mp hvS_mem).1
        have hnd1 := applyArgs_nodup hrc_iff.2.1 ha1
        have hgv1 := rcCtx_get?_of_mem hnd1 hv1_mem
        have hl_rf := ((applyArgs_ctx_props hrc_iff.2.1 ha1).1 u.id).2
          (by rw [hvS_id, hgv1]; simp [hvS_live])
        obtain ⟨heP, heH, _, hty_rf_jp, _⟩ := hlive.1 u.id hid_live (hnoMut u.id hid_live) hl_rf
        have hguB := rcCtx_get?_of_mem hsB.1 hu_base
        have hty_jp_B := (hok.2.2.2.2.2.2.1.1 u.id hid_live (by rw [hguB]; simp [hlu])).2
        cases hgrf : rf.ctx.get? u.id with
        | none => simp [hgrf] at hl_rf
        | some urf =>
          simp only [hgrf, Option.map_some, Option.some.injEq] at hl_rf
          have hty_eq : u.ty = urf.ty := Option.some.inj (by
            have h0 := hty_rf_jp.trans hty_jp_B
            rw [hgrf, hguB] at h0; exact h0.symm)
          obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
            (varInvWith_iff.mp (hrc_iff.2.2.2.1 urf (RcCtx.get?_mem hgrf).1)) hl_rf
          rw [(RcCtx.get?_mem hgrf).2] at hPu hHu
          exact ⟨pu, wu,
            by dsimp only [rfB]; rw [bindAllP_of_not_mem _ _ _ hnotP, ← heP]; exact hPu,
            by dsimp only [rfB]; rw [bindAllH_of_not_mem _ _ _ hnotP, ← heH, hty_eq]; exact hHu,
            hty_eq ▸ hvru⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_mem
        have huty' : u.ty = e.info.params[i].ty := by rw [huty]; split <;> rfl
        have hbindP_i : ∀ (ps0 : List LcParam) (vs0 : List PVal) (ρ0 : PValEnv)
            (hlen0 : vs0.length = ps0.length) (_hnd0 : (ps0.map (·.id)).Nodup)
            (idx : Nat) (hidx : idx < ps0.length),
            (ρ0.bindAll ps0 vs0) ps0[idx].id = some (vs0[idx]'(hlen0.symm ▸ hidx)) := by
          intro ps0; induction ps0 with
          | nil => intro _ _ _ _ _ h; cases h
          | cons p0 tl ih =>
            intro vs0 ρ0 hlen0 hnd0 idx hidx
            cases vs0 with
            | nil => cases hlen0
            | cons v0 vtl =>
              simp only [List.map_cons, List.nodup_cons] at hnd0
              cases idx with
              | zero =>
                simp only [List.getElem_cons_zero]
                rw [PValEnv.bindAll.eq_1, bindAllP_of_not_mem tl _ vtl
                  (fun q hq heq => hnd0.1 (List.mem_map.mpr ⟨q, hq, heq⟩))]
                simp [PValEnv.set]
              | succ idx' =>
                simp only [List.getElem_cons_succ]; rw [PValEnv.bindAll.eq_1]
                exact ih vtl _ (Nat.succ.inj hlen0) hnd0.2 idx' (Nat.lt_of_succ_lt_succ hidx)
        have hbindH_i : ∀ (ps0 : List LcParam) (ws0 : List Word) (ρ0 : HValEnv)
            (hlen0 : ws0.length = ps0.length) (_hnd0 : (ps0.map (·.id)).Nodup)
            (idx : Nat) (hidx : idx < ps0.length),
            (ρ0.bindAll ps0 ws0) ps0[idx].id =
              some (ps0[idx].ty, ws0[idx]'(hlen0.symm ▸ hidx)) := by
          intro ps0; induction ps0 with
          | nil => intro _ _ _ _ _ h; cases h
          | cons p0 tl ih =>
            intro ws0 ρ0 hlen0 hnd0 idx hidx
            cases ws0 with
            | nil => cases hlen0
            | cons w0 wtl =>
              simp only [List.map_cons, List.nodup_cons] at hnd0
              cases idx with
              | zero =>
                simp only [List.getElem_cons_zero]
                rw [HValEnv.bindAll.eq_1, bindAllH_of_not_mem tl _ wtl
                  (fun q hq heq => hnd0.1 (List.mem_map.mpr ⟨q, hq, heq⟩))]
                simp [HValEnv.set]
              | succ idx' =>
                simp only [List.getElem_cons_succ]; rw [HValEnv.bindAll.eq_1]
                exact ih wtl _ (Nat.succ.inj hlen0) hnd0.2 idx' (Nat.lt_of_succ_lt_succ hidx)
        have hia : i < as.length := hlen3.symm ▸ hi
        have hap : (as[i]'hia, e.info.params[i].ty) ∈ as.zip (e.info.params.map (·.ty)) := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨hia, hi⟩,
            by simp⟩
        have hm_i := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hmatch).2 _ hap
        dsimp only [eraseCloFrame] at hws
        obtain ⟨hip, hiw, hep_i, hew_i⟩ := evalArgs_getElem_pair hpvs_rf hws hia
        refine ⟨pvs_rf[i]'hip, ws[i]'hiw,
          by dsimp only [rfB]; rw [huid]; exact hbindP_i _ _ _ hlen_p hndP i hi,
          by dsimp only [rfB]; rw [huid, huty']; exact hbindH_i _ _ _ hlen2 hndP i hi, ?_⟩
        rw [huty']
        cases ha_i : as[i]'hia with
        | erased =>
          rw [ha_i] at hep_i hew_i hm_i; dsimp only at hm_i
          simp only [PValEnv.evalArg, Option.some.injEq] at hep_i
          simp only [HValEnv.evalArgOwn, Option.some.injEq] at hew_i
          rw [← hep_i, ← hew_i, valRepWith_iff]
          have hns_p : e.info.params[i].ty.isScalar = false := by
            cases h : e.info.params[i].ty.isScalar <;> simp_all
          simp only [hns_p, Bool.false_eq_true, ↓reduceIte]
          exact ⟨1#64, rfl, rfl,
            (fun h => by rw [h] at hm_i; cases hm_i),
            (fun h => by rw [h] at hm_i; cases hm_i)⟩
        | var z =>
          rw [ha_i] at hep_i hew_i hm_i
          rcases hall_live (.var z) (ha_i ▸ List.getElem_mem hia) with
            h0 | ⟨_, vz, heqz, hgz, hlz⟩
          · cases h0
          · cases heqz
            obtain ⟨pvz, wz, hPz, hHz, hvrz, _⟩ :=
              (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz (RcCtx.get?_mem hgz).1)) hlz
            rw [(RcCtx.get?_mem hgz).2] at hPz hHz
            simp only [PValEnv.evalArg, hPz, Option.some.injEq] at hep_i
            simp only [HValEnv.evalArgOwn, hHz, Option.map_some, Option.some.injEq] at hew_i
            rw [← hep_i, ← hew_i]; dsimp only [eraseCloFrame] at hgz
            dsimp only at hm_i; rw [hgz] at hm_i
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm_i
            exact valRepWith_cast hvrz hm_i.1.1.1.1 hm_i.1.1.1.2 hm_i.1.1.2 hm_i.1.2
    have hepB_step : EntryPres rf σ rfB σ :=
      entryPres_of_erased_mono (entryPres_refl rf σ hrc_iff.1.1.2.1 hrc_iff.1.2)
        (her_rfB.symm ▸ hepB_e) hrc_iff.1.1.2.1 (fun _ h => h)
    have hepB : EntryPres rf0 σ0 rfB σ :=
      entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hep hepB_step
    have hJh := hk_e ws σ rf.ghostH hpm hinvB hcleanB hpoB hnorcB
      (parentChildBacked_eraseClo_iff.mp (her_rfB.symm ▸ hpcbB_e)) hstB
      (handlesInHeap_eraseCloObj_iff.mp hheapB_e) hepB hsbvB hsbpB
      (exclCtorHeap_eraseCloFrame_iff.mp (her_rfB.symm ▸ hexclB_e)) hrs
    change rf.envH.evalArgsOwn as = some ws at hws
    dsimp only [HWp]; rw [hws]
    exact heid ▸ hJh
theorem jp_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {Jp : PResJEnv} {Jh : HJEnv} {Qp : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jpsOk : List JpEntry} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr j : Nat}
    {ps : List LcParam} {body k : LcCode} {jumps : List (Nat × RcCtx)}
    (hchk : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx (.jp j ps body k) =
      .ok jumps)
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
      (.jp j ps body k) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP
      rem wr rcr Qp Xp (.jp j ps body k)) (hrc : RcInvWith (modCloTab m) rt rf σ)
    (hep : EntryPres rf0 σ0 rf σ) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hstatic : CtxStaticInv rf.ctx) (hscope : JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx)
    (hjps : JpsOkWith (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf ρP jumps) (hjlnm : ∀ e ∈ jpsOk,
      jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars (.jp j ps body k) = true)
    (hpb : ∀ e ∈ jpsOk, ∀ pvs, e.PBody pvs)
    (hbody : ∀ (Jp' : PResJEnv) (Jh' : HJEnv) (jpsOk' : List JpEntry) (rf' : RcFrame)
        (σ' : HState) (sm' : List (Nat × Nat × List Bool)) (ρP' : PValEnv)
        (rem' wr' rcr' : Nat) (jumps' : List (Nat × RcCtx)),
      checkCode (mkRcModEnv m) retTy (jpsOk'.map JpEntry.info) rf'.ctx body = .ok jumps' →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk'.map JpEntry.info) rf'.ctx
        sm' body = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk'.map JpEntry.info) rf'.ctx Jp' ρP'
        rem' wr' rcr' Qp Xp body →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP → ResStateInv σ' rem' wr' rcr' →
      JpsScopeIn (jpsOk'.map JpEntry.info) rf'.ctx →
      JpsOkWith (modCloTab m) rt rf0 σ0 Jp' Jh' jpsOk' rf' ρP' jumps' →
      (∀ e ∈ jpsOk', jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars body = true) →
      (∀ e ∈ jpsOk', ∀ pvs, e.PBody pvs) → HWp Δh rt retTy Jh' rf'.envH Qh Xh body σ')
    (hk : ∀ (Jp' : PResJEnv) (Jh' : HJEnv) (jpsOk' : List JpEntry) (jumps' : List (Nat × RcCtx)),
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk'.map JpEntry.info) rf.ctx Jp' ρP
        rem wr rcr Qp Xp k →
      checkCode (mkRcModEnv m) retTy (jpsOk'.map JpEntry.info) rf.ctx k = .ok jumps' →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk'.map JpEntry.info) rf.ctx
        sm k = true → JpsScopeIn (jpsOk'.map JpEntry.info) rf.ctx →
      JpsOkWith (modCloTab m) rt rf0 σ0 Jp' Jh' jpsOk' rf ρP jumps' →
      (∀ e ∈ jpsOk', jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true) →
      (∀ e ∈ jpsOk', ∀ pvs, e.PBody pvs) → HWp Δh rt retTy Jh' rf.envH Qh Xh k σ) :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.jp j ps body k) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  obtain ⟨hchk_syn, hwf_syn⟩ := synErase_ok (.jp j ps body k) (jpsOk.map JpEntry.info) rf.ctx sm
    jumps hstatic hscope hchk hwf
  have hchk0 := hchk
  dsimp only [checkCode] at hchk0
  obtain ⟨jumpsK, hckK, hrest⟩ := except_bind_ok hchk0
  obtain ⟨optC, hmg, hrest2⟩ := except_bind_ok hrest
  let baseCtx := optC.getD rf.ctx
  have hbase_eq : jpBaseCtx (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx j ps k =
      baseCtx :=
    jpBaseCtx_eq_of_check hckK hmg
  have hckB_ex : ∃ jumpsBody,
      checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) (baseCtx.bindParams ps) body =
        .ok jumpsBody ∧
      jumps = jumpsK.filter (·.1 != j) ++ jumpsBody := by
    cases optC <;> (
      simp only [baseCtx, Option.getD_none, Option.getD_some, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at hrest2 ⊢
      obtain ⟨jb, hB, hp⟩ := except_bind_ok hrest2
      simp only [Except.ok.injEq] at hp
      exact ⟨jb, hB, hp.symm⟩)
  obtain ⟨jumpsBody, hckB, hjumps_eq⟩ := hckB_ex
  have hwf0 := hwf
  dsimp only [perceusHoCodeWf] at hwf0
  rw [hbase_eq] at hwf0
  simp only [Bool.and_eq_true] at hwf0
  obtain ⟨⟨⟨⟨⟨⟨hall_ne, hndP_b⟩, hfrB⟩, hall_sc⟩, hjlnm_k⟩, hwfK⟩, hwfB⟩ := hwf0
  have hndP : (ps.map (·.id)).Nodup := of_decide_eq_true hndP_b
  have hneJ : ∀ e ∈ jpsOk, e.info.id ≠ j := by
    intro e he heq
    have h1 := List.all_eq_true.mp hall_ne e.info (List.mem_map.mpr ⟨e, he, rfl⟩)
    simp [heq] at h1
  let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := rf.ctx.vars.map (·.id) }
  have hscopeK : JpsScopeIn (jInfo :: jpsOk.map JpEntry.info) rf.ctx := by
    refine ⟨List.nodup_cons.mpr ⟨fun hin => ?_, hscope.1⟩, fun info hinfo => ?_⟩
    · obtain ⟨info, hinfo, hid⟩ := List.mem_map.mp hin
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hinfo
      exact absurd hid (hneJ e he)
    · rcases List.mem_cons.mp hinfo with rfl | hmem
      · exact ⟨hndP, hrc_iff.2.1, fun id hid => (get?_isSome_iff_mem_map_id rf.ctx id).mpr hid⟩
      · exact hscope.2 info hmem
  obtain ⟨hckK_syn, _⟩ := synErase_ok k (jInfo :: jpsOk.map JpEntry.info) rf.ctx sm jumpsK
    hstatic hscopeK hckK hwfK
  dsimp only [synEraseCode] at hwf_syn
  obtain ⟨hsB, hpermB, hsomeB, hweakB, _⟩ :=
    jpBaseCtx_static_invs hstatic hscope hckK_syn hmg hwf_syn
  have hagree_base : StaticAgree (baseCtxLiveIds baseCtx) rf.ctx baseCtx :=
    jpBaseCtx_static_agree hstatic hscope hckK_syn hmg hwf_syn
  have hscopeB : JpsScopeIn (jpsOk.map JpEntry.info) (baseCtx.bindParams ps) :=
    ⟨hscope.1, fun info hinfo =>
      let ⟨h1, h2, h3⟩ := hscope.2 info hinfo
      ⟨h1, h2, fun id hid => (bindParams_static_invs hsB hndP hfrB).2 id (hsomeB id (h3 id hid))⟩⟩
  let Jp_j : List PVal → Nat → Nat → Nat → Prop := fun pvs rem' wr' rcr' =>
    pvs.length = ps.length ∧
    PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info)
      (baseCtx.bindParams ps) Jp (ρP.bindAll ps pvs) rem' wr' rcr' Qp Xp body
  have hpr_k : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr
      (jInfo :: jpsOk.map JpEntry.info) rf.ctx (Jp.set j Jp_j) ρP rem wr rcr Qp Xp k := by
    dsimp only [PRWpHo] at hpr; rw [hbase_eq] at hpr
    refine hpr Jp_j fun as rem' wr' rcr' hlen hbody_pr => ⟨hlen, ?_⟩
    refine PRWpHo_jp_congr_of_check body (jpsOk.map JpEntry.info) (baseCtx.bindParams ps)
      (Jp.set j Jp_j) Jp (fun id hid => ?_) jumpsBody hckB _ _ _ _ hbody_pr
    rcases hid with ⟨info, hinfo, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hinfo
    funext a r' w' rc'; simp [PResJEnv.set, hneJ e he]
  dsimp only [HWp]
  intro Jh_j hJh_j
  let e_new : JpEntry := {
    info := jInfo, ctxJp := rf.ctx, envPJp := rf.envP, envHJp := rf.envH,
    extH := rf.extH, baseCtx := baseCtx, mutVars := [], PBody := fun _ => True }
  have hok_new : JpEntryOkWith (modCloTab m) rt rf0 σ0 (Jp.set j Jp_j) (Jh.set j Jh_j) e_new := by
    refine ⟨rfl, hep.2.2.1, hndP, hfrB, hsB, hpermB, hagree_base,
      fun pvs rem' wr' rcr' hJpj _ => ?_⟩
    simp only [PResJEnv.set, ↓reduceIte, e_new, jInfo] at hJpj
    obtain ⟨hlen_pvs, hpr_body⟩ := hJpj
    refine ⟨hlen_pvs, fun ws σ' ghostH' hpm hinvB hcleanB hpoB hnorcB hpcbB hstB
        hheapB hepB hsbvB hsbpB hexclB hrsB => ?_⟩
    simp only [HJEnv.set, e_new, jInfo, ↓reduceIte]
    refine hJh_j ws σ' hpm ?_
    let jpsOk_body : List JpEntry := jpsOk.map fun e =>
      { e with mutVars := ps.map (·.id) ++ e.mutVars }
    have hmap_body : jpsOk_body.map JpEntry.info = jpsOk.map JpEntry.info := by
      simp [jpsOk_body, List.map_map, Function.comp_def]
    have hjps_dummy : JpsOk rt rf0 σ0 PResJEnv.empty (fun _ _ _ => True) jpsOk rf ρP
        (jumpsK.filter (·.1 != j) ++ jumpsBody) := by
      intro e he
      obtain ⟨hok_e, hlive_e, hw_e⟩ := (hjumps_eq ▸ hjps) e he
      exact ⟨⟨hok_e.1, hok_e.2.1, hok_e.2.2.1, hok_e.2.2.2.1, hok_e.2.2.2.2.1,
        hok_e.2.2.2.2.2.1, hok_e.2.2.2.2.2.2.1, fun _ _ _ _ hf => False.elim hf⟩,
        hlive_e, hw_e⟩
    have hjps_eb := jpsOk_enter_body hstatic hscope hckK_syn hmg hwf_syn hneJ hjps_dummy
      (Jh_j := Jh_j) (pvs := pvs) (ws := ws) (ghostH' := ghostH')
    have hjps_set_jh := jpsOkWith_set_jh_of_ne (Jh_j := Jh_j) hneJ hjps
    have hjps_body : JpsOkWith (modCloTab m) rt rf0 σ0 Jp (Jh.set j Jh_j) jpsOk_body
        { ctx := baseCtx.bindParams ps, envP := rf.envP.bindAll ps pvs,
          envH := rf.envH.bindAll ps ws, extH := rf.extH, ghostH := ghostH' }
        (ρP.bindAll ps pvs) jumpsBody := by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      have heb := hjps_eb { e with mutVars := ps.map (·.id) ++ e.mutVars }
        (List.mem_map_of_mem he)
      have hok_s := (hjps_set_jh e he).1
      exact ⟨hok_s, heb.2.1, heb.2.2⟩
    have hjlnm_body : ∀ e ∈ jpsOk_body,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars body = true := by
      intro e he; obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have h0 := hjlnm e0 he0; dsimp only [jpLiveNoMut] at h0
      exact (Bool.and_eq_true _ _ |>.mp h0).1
    have hpb_body : ∀ e ∈ jpsOk_body, ∀ pvs, e.PBody pvs := by
      intro e he pvs0; obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he; exact hpb e0 he0 pvs0
    have hsh_body : ShadowOk [] (baseCtx.bindParams ps) (ρP.bindAll ps pvs)
        (rf.envP.bindAll ps pvs) := by
      refine shadowOk_bindParams_empty hsB hndP hlen_pvs hall_sc hsh fun v hv_b hvl => ?_
      have hid_live : v.id ∈ baseCtxLiveIds baseCtx :=
        List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv_b, hvl⟩, rfl⟩
      have hgb_b := (RcCtx.mem_get?_iff hsB.1).mpr hv_b
      have hlive_rf := (hagree_base.1 v.id hid_live (by rw [hgb_b]; simp [hvl])).1
      cases hgf : rf.ctx.get? v.id with
      | none => simp [hgf] at hlive_rf
      | some v_rf =>
        simp only [hgf, Option.map_some, Option.some.injEq] at hlive_rf
        exact ⟨v_rf, (RcCtx.get?_mem hgf).1, (RcCtx.get?_mem hgf).2, hlive_rf⟩
    exact hbody Jp (Jh.set j Jh_j) jpsOk_body
      { ctx := baseCtx.bindParams ps, envP := rf.envP.bindAll ps pvs,
        envH := rf.envH.bindAll ps ws, extH := rf.extH, ghostH := ghostH' }
      σ' [] (ρP.bindAll ps pvs) rem' wr' rcr' jumpsBody
      (hmap_body ▸ hckB) (hmap_body ▸ hwfB) (hmap_body ▸ hpr_body)
      hinvB hcleanB hpoB hnorcB hpcbB hstB hheapB hepB hsbvB hsbpB hexclB
      List.nodup_nil hsh_body hrsB (hmap_body ▸ hscopeB) hjps_body hjlnm_body hpb_body
  have hlive_new : JpEntryLiveAgree e_new rf ρP := by
    refine ⟨fun id hid _ hgf => ?_, fun p hp _ _ => ⟨hp, rfl, rfl⟩⟩
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hid
    have hmem_u := (List.mem_filter.mp hu).1
    have hlive_u := (List.mem_filter.mp hu).2
    have hinit : isVarScalarInit sm id = true := by
      have h1 := List.all_eq_true.mp hall_sc u hmem_u
      rw [← heq]; simpa [hlive_u] using h1
    cases hg : rf.ctx.get? id with
    | none => simp [hg] at hgf
    | some v_rf =>
      simp only [hg, Option.map_some, Option.some.injEq] at hgf
      have hsh_v := hsh v_rf (RcCtx.get?_mem hg).1 hgf
      simp only [(RcCtx.get?_mem hg).2, hinit, ↓reduceIte] at hsh_v
      exact ⟨rfl, rfl, hsh_v, rfl, by simp [hgf]⟩
  have hjps_k : JpsOkWith (modCloTab m) rt rf0 σ0 (Jp.set j Jp_j) (Jh.set j Jh_j)
      (e_new :: jpsOk) rf ρP jumpsK := by
    have hjps_out := jpsOkWith_set_jh_of_ne (Jh_j := Jh_j) hneJ
      (jpsOkWith_set_jp_of_ne (Jp_j := Jp_j) hneJ hjps)
    intro e he
    rcases List.mem_cons.mp he with rfl | he_tail
    · refine ⟨hok_new, hlive_new, fun jc hjc hjeq => ?_⟩
      exact hweakB jc.2 (List.mem_map.mpr ⟨jc, List.mem_filter.mpr ⟨hjc, beq_iff_eq.mpr hjeq⟩, rfl⟩)
    · obtain ⟨hok_e, hlive_e, hjmp_e⟩ := hjps_out e he_tail
      refine ⟨hok_e, hlive_e, fun jc hjc hjeq => ?_⟩
      have hne_ej : jc.1 ≠ j := hjeq ▸ hneJ e he_tail
      exact hjmp_e jc (hjumps_eq ▸ List.mem_append.mpr
        (Or.inl (List.mem_filter.mpr ⟨hjc, bne_iff_ne.mpr hne_ej⟩))) hjeq
  have hjlnm_k_all : ∀ e ∈ (e_new :: jpsOk),
      jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he_tail
    · exact hjlnm_k
    · have h0 := hjlnm e he_tail; dsimp only [jpLiveNoMut] at h0
      exact (Bool.and_eq_true _ _ |>.mp h0).2
  have hpb_k_all : ∀ e ∈ (e_new :: jpsOk), ∀ pvs, e.PBody pvs := by
    intro e he pvs0
    rcases List.mem_cons.mp he with rfl | he_tail
    · trivial
    · exact hpb e he_tail pvs0
  exact hk (Jp.set j Jp_j) (Jh.set j Jh_j) (e_new :: jpsOk) jumpsK
    hpr_k hckK hwfK hscopeK hjps_k hjlnm_k_all hpb_k_all
theorem cases_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x : Nat}
    {alts : List (LcPat × LcCode)}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.cases x alts) = true) (hchk : rf.ctx.checkLive x = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.cases x alts))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hsbp : SharedBoolPreds rf.ctx) (hexcl : ExclCtorHeap rf) (hsw : ShadowSmWf sm)
    (hshd : ShadowOk sm rf.ctx ρP rf.envP) (hrs : ResStateInv σ rem wr rcr)
    (hbody : ∀ {b : LcCode} (ctx' : RcCtx), let rf' : RcFrame := { rf with ctx := ctx' }
      (∃ pat, (pat, b) ∈ alts ∧
        ctx' = casesBranchCtx (mkRcModEnv m) ((rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd)
          pat x rf.ctx) →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps ctx' sm b = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps ctx' Jp ρP rem wr rcr Q Xp b →
      RcInvWith (modCloTab m) rt rf' σ → CleanVars ctx' → ParentsOwned ctx' → NoRcCorrect ctx' →
      ParentChildBacked rf' σ.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ.objs → EntryPres rf0 σ0 rf' σ →
      SharedBoolVars ctx' → SharedBoolPreds ctx' → ExclCtorHeap rf' →
      ShadowSmWf sm → ShadowOk sm ctx' ρP rf'.envP → ResStateInv σ rem wr rcr →
      HWp Δh rt retTy J rf.envH Qh Xh b σ) :
    HWp Δh rt retTy J rf.envH Qh Xh (.cases x alts) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  obtain ⟨vx, hgx, hlx⟩ := checkLive_facts hchk
  dsimp only [perceusHoCodeWf] at hwf; rw [hgx] at hwf
  dsimp only [PRWpHo] at hpr; rw [hgx] at hpr
  cases hρx : ρP x with
  | none => simp [hρx] at hpr
  | some pv =>
    cases htag : pv.tag? with
    | none => simp [hρx, htag] at hpr
    | some tag =>
      simp only [hρx, Option.bind_some, htag] at hpr
      rcases hpr with ⟨hsafe, hpr_alts⟩
      have hsafe_e : casesResSafe vx.ty (eraseCloPVal pv) := by
        cases pv <;> first | exact hsafe | (simp [PVal.tag?] at htag)
      have hctag : σ.casesTag rf.envH x tag := by
        let env0 : RcModEnv := { (mkRcModEnv m) with scalarCtors := [] }
        have hwf_tag : perceusCodeWf env0 retTy jps rf.ctx sm
            (.cases x [(.ctor tag "_dummy", .unreach)]) = true := by
          dsimp only [perceusCodeWf]; simp only [hgx]
          cases (rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd <;> cases tag <;>
            cases vx.ty <;> rfl
        have hpr_tag : PRWp m env0 retTy PResEnv.bot jps rf.ctx PResJEnv.empty (eraseCloEnvP ρP)
            rem wr rcr (fun _ _ _ _ => False) (fun _ _ _ _ => True)
            (.cases x [(.ctor tag "_dummy", .unreach)]) := by
          dsimp only [PRWp]
          have he_x : (eraseCloEnvP ρP) x = some (eraseCloPVal pv) := by
            simp [eraseCloEnvP, hρx]
          have he_t : (eraseCloPVal pv).tag? = some tag :=
            (eraseCloPVal_tag? pv).trans htag
          simp only [hgx, he_x, Option.bind_some, he_t]
          refine ⟨hsafe_e, ?_⟩
          cases (rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd <;> cases tag <;>
            (dsimp only [PRWpCtorAlts, env0, PRWp]; rw [ite_eq_left rfl]
             exact ⟨(fun h => nomatch h), trivial⟩)
        have hwp_tag := cases_branch_step (Δh := HEnv.bot) (J := HJEnv.empty)
          (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
          (σ := eraseCloState σ) (σ0 := eraseCloState σ)
          (Qh := fun _ _ => False) (Xh := fun _ _ => True)
          hwf_tag hchk hpr_tag hinv_e hclean hpo hnorc
          (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
          (handlesInHeap_eraseCloObj_iff.mpr hih)
          (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hinv_e.1.1.2.1 hinv_e.1.2)
          hsbv hsbp (exclCtorHeap_eraseCloFrame_iff.mpr hexcl) hsw
          (shadowOk_eraseClo hshd) (resStateInv_eraseCloState_iff.mpr hrs)
          (fun hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
            rcases hm with ⟨_, hm⟩; simp only [List.mem_singleton, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; trivial)
        dsimp only [HWp] at hwp_tag
        rcases hwp_tag with ⟨tag', hct_e, hca_e⟩
        dsimp only [HWpCtorAlts, HWpDfltAlts, HWp] at hca_e
        by_cases hteq : tag = tag'
        · subst hteq
          unfold HState.casesTag at hct_e ⊢; dsimp only [eraseCloFrame] at hct_e
          cases hhx : rf.envH x with
          | none => rw [hhx] at hct_e; exact False.elim hct_e
          | some tw =>
            rw [hhx] at hct_e
            rcases tw with ⟨tyx, ⟨twt, twv⟩⟩
            cases twt with
            | bits w =>
              dsimp only at hct_e ⊢
              refine ⟨hct_e.1, ?_⟩
              have hct2 := hct_e.2
              by_cases hsc_t : tyx.isScalar = true
              · simp only [hsc_t, ↓reduceIte] at hct2 ⊢; exact hct2
              · simp only [hsc_t, Bool.false_eq_true, ↓reduceIte] at hct2 ⊢
                have hlty : ∀ {o_e : LcnfObj}, o_e ∈ (eraseCloState σ).objs →
                    o_e.addr = twv.setWidth 64 → (twv.setWidth 64 &&& 1#64) = 0#64 →
                    o_e ∈ σ.objs := by
                  intro o_e hm_e hoa hev_a
                  obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
                    (varInvWith_iff.mp (hrc_iff.2.2.2.1 vx (RcCtx.get?_mem hgx).1)) hlx
                  rw [(RcCtx.get?_mem hgx).2] at hP0 hH0
                  rw [hhx] at hH0; cases hH0
                  have hvr0' := valRepWith_iff.mp hvr0
                  simp only [hsc_t, Bool.false_eq_true, ↓reduceIte] at hvr0'
                  rcases hvr0' with ⟨bv0, hw0_eq, hobj0, _⟩
                  cases hw0_eq
                  have htag0 : (rf.envP x).bind PVal.tag? = some tag := by
                    rw [← (RcCtx.get?_mem hgx).2,
                      ← shadow_tag?_eq hshd (RcCtx.get?_mem hgx).1 hlx,
                      (RcCtx.get?_mem hgx).2, hρx, Option.bind_some, htag]
                  rw [hP0] at htag0
                  exact obj_in_orig_of_erased_addr hrc hobj0 (by simpa using hev_a)
                    (fun _ _ _ hc => by subst hc; simp [PVal.tag?] at htag0) hm_e
                    (by simpa using hoa)
                by_cases hto : tyx = .object
                · simp only [hto, ↓reduceIte] at hct2 ⊢
                  rcases hct2 with ⟨hw64, o_e, hm_e, hoa, howf, htg⟩
                  exact ⟨hw64, o_e, hlty hm_e hoa (hoa ▸ obj_addr_and1_zero howf), hoa, howf, htg⟩
                · simp only [hto, ↓reduceIte] at hct2 ⊢
                  by_cases htt : tyx = .tagged
                  · simp only [htt, ↓reduceIte] at hct2 ⊢; exact hct2
                  · simp only [htt, ↓reduceIte] at hct2 ⊢
                    refine ⟨hct2.1, ?_⟩
                    by_cases hodd_v : (twv.setWidth 64 &&& 1#64) ≠ 0#64
                    · rw [ite_eq_left hodd_v] at hct2 ⊢; exact hct2.2
                    · rw [ite_eq_right hodd_v] at hct2 ⊢
                      rcases hct2.2 with ⟨o_e, hm_e, hoa, howf, htg⟩
                      exact ⟨o_e, hlty hm_e hoa (Classical.not_not.mp hodd_v), hoa, howf, htg⟩
            | _ => exact False.elim hct_e
        · simp [hteq] at hca_e
      dsimp only [HWp]
      refine ⟨tag, hctag, ?_⟩
      let tgt? := (rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd
      have hwf_a_step : ∀ (t0 : Option Nat) (pat : LcPat) (b : LcCode)
          (rest : List (LcPat × LcCode)),
          perceusHoAltsWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
            x vx.ty t0 ((pat, b) :: rest) =
            ((match pat with
              | .ctor _ cname => vx.ty == .object → !(mkRcModEnv m).scalarCtors.contains cname
              | .dflt => true) &&
              perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps
                (casesBranchCtx (mkRcModEnv m) t0 pat x rf.ctx) sm b &&
              perceusHoAltsWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
                x vx.ty t0 rest) := by
        intro t0 pat b rest
        cases pat with
        | dflt => cases t0 <;> rfl
        | ctor ci _ => cases ci <;> cases t0 <;> rfl
      have hdflt : ∀ alts1, (∀ a ∈ alts1, a ∈ alts) →
          perceusHoAltsWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm x vx.ty tgt? alts1 =
            true →
          PRWpHoDfltAlts m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr
            Q Xp alts1 →
          HWpDfltAlts Δh rt retTy J rf.envH Qh Xh alts1 σ := by
        intro alts1 hsub hwf1 hpr1
        induction alts1 with
        | nil => exact False.elim hpr1
        | cons a rest ih =>
          rcases a with ⟨pat, b⟩
          rw [hwf_a_step tgt? pat b rest, Bool.and_eq_true, Bool.and_eq_true] at hwf1
          cases pat with
          | dflt =>
            dsimp only [PRWpHoDfltAlts] at hpr1
            dsimp only [HWpDfltAlts]
            have hd_ctx : ∀ t0, casesBranchCtx (mkRcModEnv m) t0 .dflt x rf.ctx = rf.ctx := by
              intro t0; cases t0 <;> rfl
            rw [hd_ctx tgt?] at hwf1
            have hrfe : ({ rf with ctx := rf.ctx } : RcFrame) = rf := by cases rf; rfl
            exact hbody rf.ctx ⟨.dflt, hsub _ List.mem_cons_self, (hd_ctx tgt?).symm⟩
              hwf1.1.2 hpr1
              (hrfe ▸ hrc) hclean hpo hnorc (hrfe ▸ hpcb) (hrfe ▸ hsth) hih (hrfe ▸ hepres)
              hsbv hsbp (hrfe ▸ hexcl) hsw (hrfe ▸ hshd) hrs
          | ctor ci cname =>
            dsimp only [PRWpHoDfltAlts] at hpr1; dsimp only [HWpDfltAlts]
            exact ih (fun e he => hsub e (List.mem_cons_of_mem _ he)) hwf1.2 hpr1
      have hctor : ∀ alts1, (∀ a ∈ alts1, a ∈ alts) →
          perceusHoAltsWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm x vx.ty tgt? alts1 =
            true →
          ∀ (Fp : Prop) (Fh : HState → Prop), (Fp → Fh σ) →
          PRWpHoCtorAlts m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx x tgt? pv Jp ρP tag
            rem wr rcr Q Xp alts1 Fp →
          HWpCtorAlts Δh rt retTy J rf.envH Qh Xh tag alts1 Fh σ := by
        intro alts1 hsub hwf1 Fp Fh hF hpr1
        induction alts1 with
        | nil => dsimp only [HWpCtorAlts]; exact hF hpr1
        | cons a rest ih =>
          rcases a with ⟨pat, b⟩
          rw [hwf_a_step tgt? pat b rest, Bool.and_eq_true, Bool.and_eq_true] at hwf1
          cases pat with
          | dflt =>
            have hd_pr : ∀ t0, PRWpHoCtorAlts m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx
                x t0 pv Jp ρP tag rem wr rcr Q Xp ((.dflt, b) :: rest) Fp =
                PRWpHoCtorAlts m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx
                x t0 pv Jp ρP tag rem wr rcr Q Xp rest Fp := by
              intro t0; cases t0 <;> rfl
            rw [hd_pr tgt?] at hpr1; dsimp only [HWpCtorAlts]
            exact ih (fun e he => hsub e (List.mem_cons_of_mem _ he)) hwf1.2 hpr1
          | ctor ci cname =>
            have hc_pr : ∀ t0, PRWpHoCtorAlts m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx
                x t0 pv Jp ρP tag rem wr rcr Q Xp ((.ctor ci cname, b) :: rest) Fp =
                if ci = tag then
                  ((mkRcModEnv m).scalarCtors.contains cname = true → isTaggedPVal pv = true) ∧
                    PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps
                      (casesBranchCtx (mkRcModEnv m) t0 (.ctor ci cname) x rf.ctx)
                      Jp ρP rem wr rcr Q Xp b
                else
                  PRWpHoCtorAlts m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx
                    x t0 pv Jp ρP tag rem wr rcr Q Xp rest Fp := by
              intro t0; cases ci <;> cases t0 <;> rfl
            rw [hc_pr tgt?] at hpr1; dsimp only [HWpCtorAlts]
            by_cases hhit : ci = tag
            · subst hhit; simp only [↓reduceIte] at hpr1 ⊢
              let ctxB := casesBranchCtx (mkRcModEnv m) tgt? (.ctor ci cname) x rf.ctx
              have hwf_1 : perceusCodeWf (mkRcModEnv m) retTy jps rf.ctx sm
                  (.cases x [(.ctor ci cname, .unreach)]) = true := by
                dsimp only [perceusCodeWf]; simp only [hgx]
                have hpat := hwf1.1.1
                cases ht0 : (rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd <;> cases ci <;>
                  (dsimp only [perceusAltsWf, perceusCodeWf]; simpa using hpat)
              have hpr_1 : PRWp m (mkRcModEnv m) retTy PResEnv.bot jps rf.ctx PResJEnv.empty
                  (eraseCloEnvP ρP) rem wr rcr (fun _ _ _ _ => False) (fun _ _ _ _ => True)
                  (.cases x [(.ctor ci cname, .unreach)]) := by
                dsimp only [PRWp]
                have he_x : (eraseCloEnvP ρP) x = some (eraseCloPVal pv) := by
                  simp [eraseCloEnvP, hρx]
                have he_t : (eraseCloPVal pv).tag? = some ci :=
                  (eraseCloPVal_tag? pv).trans htag
                simp only [hgx, he_x, Option.bind_some, he_t]
                refine ⟨hsafe_e, ?_⟩
                have hsc_e : (mkRcModEnv m).scalarCtors.contains cname = true →
                    isTaggedPVal (eraseCloPVal pv) = true :=
                  fun h => (isTaggedPVal_eraseCloPVal pv).trans (hpr1.1 h)
                cases (rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd <;> cases ci <;>
                  (dsimp only [PRWpCtorAlts, PRWp]; rw [ite_eq_left rfl]
                   exact ⟨hsc_e, trivial⟩)
              let P_goal := HWp Δh rt retTy J rf.envH Qh Xh b σ
              have hwp_1 := cases_branch_step (Δh := HEnv.bot) (J := HJEnv.empty)
                (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
                (σ := eraseCloState σ) (σ0 := eraseCloState σ)
                (Qh := fun _ _ => False) (Xh := fun _ _ => P_goal)
                hwf_1 hchk hpr_1 hinv_e hclean hpo hnorc
                (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
                (handlesInHeap_eraseCloObj_iff.mpr hih)
                (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hinv_e.1.1.2.1 hinv_e.1.2)
                hsbv hsbp (exclCtorHeap_eraseCloFrame_iff.mpr hexcl) hsw
                (shadowOk_eraseClo hshd) (resStateInv_eraseCloState_iff.mpr hrs)
                (fun _ ctx' ⟨pat', hmem', hctx'_eq⟩ _ _ hrc_e' hcl' hpo' hno' hpcb_e' hsth'
                    hhih_e' hep_e' hsbv' hsbp' hex_e' _ _ _ => by
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
                  rcases hmem' with ⟨hpat_eq, rfl⟩
                  subst hpat_eq; subst hctx'_eq
                  have hcb := casesBranchCtx_props (env := mkRcModEnv m) hrc_iff.2.1
                    (fun v hv => by rw [hgx] at hv; injection hv with hv; rwa [← hv])
                    tgt? (.ctor ci cname)
                  have hrc' : RcInvWith (modCloTab m) rt { rf with ctx := ctxB } σ :=
                    lift_rcInvWith_preserve_data hrc hrc_iff.1
                      (fun q hq hqwf => ⟨q, hq, objDataEq_refl q hqwf⟩)
                      hrc_e' ⟨rfl, rfl⟩ hcb.1.1
                  have hep_step : EntryPres rf σ { rf with ctx := ctxB } σ :=
                    entryPres_of_erased_mono (entryPres_refl rf σ hrc_iff.1.1.2.1 hrc_iff.1.2)
                      hep_e' hrc_iff.1.1.2.1 (fun _ h => h)
                  have hep' : EntryPres rf0 σ0 { rf with ctx := ctxB } σ :=
                    entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hepres hep_step
                  have hsh' : ShadowOk sm ctxB ρP rf.envP := by
                    intro u hu hlu
                    have hgu_B : ctxB.get? u.id = some u := rcCtx_get?_of_mem hrc_e'.2.1 hu
                    have hl0 := (hcb.1.1 u.id).2 (by rw [hgu_B]; simp [hlu])
                    cases hg0 : rf.ctx.get? u.id with
                    | none => simp [hg0] at hl0
                    | some u0 =>
                      simp only [hg0, Option.map_some, Option.some.injEq] at hl0
                      have h0 := hshd u0 (RcCtx.get?_mem hg0).1 hl0
                      rwa [(RcCtx.get?_mem hg0).2] at h0
                  exact hbody ctxB ⟨.ctor ci cname, hsub _ List.mem_cons_self, rfl⟩
                    hwf1.1.2 hpr1.2 hrc' hcl' hpo' hno'
                    (parentChildBacked_eraseClo_iff.mp hpcb_e') hsth'
                    (handlesInHeap_eraseCloObj_iff.mp hhih_e') hep' hsbv' hsbp'
                    (exclCtorHeap_eraseCloFrame_iff.mp hex_e') hsw hsh' hrs)
              dsimp only [HWp] at hwp_1
              rcases hwp_1 with ⟨tag', _, hca_e'⟩
              dsimp only [HWpCtorAlts, HWpDfltAlts, HWp] at hca_e'
              by_cases hteq' : ci = tag'
              · simp only [hteq', ↓reduceIte] at hca_e'; exact hca_e'
              · simp [hteq'] at hca_e'
            · simp only [hhit, ↓reduceIte] at hpr1 ⊢
              exact ih (fun e he => hsub e (List.mem_cons_of_mem _ he)) hwf1.2 hpr1
      exact hctor alts (fun _ h => h) hwf _ _
        (hdflt alts (fun _ h => h) hwf) hpr_alts
theorem dec_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x n : Nat}
    {chk : Bool} {k : LcCode}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.dec x n chk k) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.dec x n chk k))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hsbp : SharedBoolPreds rf.ctx) (hexcl : ExclCtorHeap rf)
    (hsm : ShadowSmWf sm) (hshd : ShadowOk sm rf.ctx ρP rf.envP) (hres : ResStateInv σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx sm k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP rem wr rcr Q Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm → ShadowOk sm rf'.ctx ρP rf'.envP → ResStateInv σ' rem wr rcr →
      rf'.envH = rf.envH ∧ rf'.envP = rf.envP ∧ rf'.extH = rf.extH ∧
        rf.ctx.consumeVar x n = .ok rf'.ctx → HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.dec x n chk k) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  have hwf0 := hwf; dsimp only [perceusHoCodeWf] at hwf0
  dsimp only [PRWpHo] at hpr
  cases hgx : rf.ctx.get? x with
  | none => simp [hgx] at hwf0
  | some v0 =>
    cases hcons : rf.ctx.consumeVar x n with
    | error _ => simp [hgx, hcons] at hwf0
    | ok ctx1 =>
      simp only [hgx, hcons, Bool.and_eq_true] at hwf0 hpr
      rcases hpr with ⟨hsafe, hpr_k⟩
      have hsafe_e : safeNonColdDec rf.ctx (eraseCloEnvP ρP) x n := by
        unfold safeNonColdDec at hsafe ⊢; simp only [hgx] at hsafe ⊢
        cases hρx : ρP x with
        | none => simp [hρx] at hsafe
        | some pv =>
          simp only [hρx, eraseCloEnvP, Option.map_some, isTaggedPVal_eraseCloPVal] at hsafe ⊢
          rcases hsafe with h1 | h2 | h3 | h4 | ⟨b, hbx, hbt⟩ | h6
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hbx, ?_⟩))))
            cases hρb : ρP b with
            | none => simp [hρb] at hbt
            | some pb => rw [hρb, Option.bind_some] at hbt; simpa [eraseCloPVal_tag?] using hbt
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
      have hwf_u : perceusCodeWf (mkRcModEnv m) retTy jps rf.ctx sm
          (.dec x n chk .unreach) = true := by
        dsimp only [perceusCodeWf]; simp only [hgx, hcons, Bool.and_eq_true]
        exact ⟨⟨⟨⟨hwf0.1.1.1.1, hwf0.1.1.1.2⟩, hwf0.1.1.2⟩, hwf0.1.2⟩, trivial⟩
      have hpr_u : PRWp m (mkRcModEnv m) retTy PResEnv.bot jps rf.ctx PResJEnv.empty
          (eraseCloEnvP ρP) rem wr rcr (fun _ _ _ _ => False) (fun _ _ _ _ => True)
          (.dec x n chk .unreach) := by
        dsimp only [PRWp]; rw [hcons]; exact ⟨hsafe_e, trivial⟩
      let P_cont : HState → Prop := fun σ'_e =>
        ∀ (σ' : HState),
          σ'_e = eraseCloState σ' →
          (∀ o' ∈ σ'.objs, o'.Wf) →
          (∀ q' ∈ σ'.objs, ∃ q ∈ σ.objs, ObjDataEq q q') →
          (∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
            ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q') →
          HWp Δh rt retTy J rf.envH Qh Xh k σ'
      have hwp_e := dec_step_ctx (Δh := HEnv.bot) (J := HJEnv.empty)
        (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
        (σ := eraseCloState σ) (σ0 := eraseCloState σ)
        (Qh := fun _ _ => False) (Xh := fun _ σ'_e => P_cont σ'_e)
        hwf_u hpr_u hinv_e hclean hpo hnorc
        (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
        (handlesInHeap_eraseCloObj_iff.mpr hhih)
        (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hinv_e.1.1.2.1 hinv_e.1.2)
        hsbv hsbp (exclCtorHeap_eraseCloFrame_iff.mpr hexcl) hsm
        (shadowOk_eraseClo hshd) (resStateInv_eraseCloState_iff.mpr hres)
        (fun {rf'_e} {σ'_e} _ _ hrc_e' hcl' hpo' hno' hpcb_e' hsth' hhih_e' hep_e'
            hsbv' hsbp' hex_e' _ _ hres_e' hrel => by
          dsimp only [HWp]
          intro σ' hσ'_eq hwf_σ' hsub hdeq_lift
          subst hσ'_eq
          rcases rf'_e with ⟨ctx', envP_e', envH', extH', ghostH'⟩
          rcases hrel with ⟨henvH_eq, henvP_eq, hext_eq, hcons'⟩
          dsimp only [eraseCloFrame] at henvH_eq henvP_eq hext_eq hcons'
          subst henvH_eq; subst henvP_eq; subst hext_eq
          rw [hcons] at hcons'; injection hcons' with hce; subst hce
          let rf' : RcFrame := {
            ctx := ctx1, envP := rf.envP, envH := rf.envH, extH := rf.extH, ghostH := ghostH' }
          have hcln' : HeapClean rt σ' := heapClean_of_erased_wf hwf_σ' hrc_e'.1
          have hcp := consumeVar_ctx_props hrc_iff.2.1 hcons
          have hrc' : RcInvWith (modCloTab m) rt rf' σ' :=
            lift_rcInvWith_sub_data hrc hcln' hsub hrc_e' ⟨rfl, rfl⟩ hcp.1
          have hep_step : EntryPres rf σ rf' σ' :=
            entryPres_of_erased_step hrc_iff.1.1.2.1 hwf_σ' hdeq_lift hep_e'
          have hep' : EntryPres rf0 σ0 rf' σ' :=
            entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hepres hep_step
          have hsh' := shadowOk_consumeVar hrc_iff.2.1 hclean hcons hshd
          exact hk (rf' := rf') hwf0.2 hpr_k hrc' hcl' hpo' hno'
            (parentChildBacked_eraseClo_iff.mp hpcb_e') hsth'
            (handlesInHeap_eraseCloObj_iff.mp hhih_e') hep' hsbv' hsbp'
            (exclCtorHeap_eraseCloFrame_iff.mp hex_e') hsm hsh'
            (resStateInv_eraseCloState_iff.mp hres_e') ⟨rfl, rfl, rfl, hcons⟩)
      dsimp only [HWp] at hwp_e ⊢
      dsimp only [eraseCloFrame] at hwp_e
      cases htbv : rf.envH.getTypedBV64? x with
      | none => simp [htbv] at hwp_e
      | some ta =>
        rcases ta with ⟨ty, bv⟩
        simp only [htbv] at hwp_e ⊢
        have hty_v0 : ty = v0.ty ∧ rf.envH x = some (v0.ty, Word.i64 bv) := by
          obtain ⟨_, w0, _, hH0, _, _⟩ :=
            (varInvWith_iff.mp (hrc_iff.2.2.2.1 v0 (RcCtx.get?_mem hgx).1)) hwf0.1.1.1.1
          rw [(RcCtx.get?_mem hgx).2] at hH0
          simp only [HValEnv.getTypedBV64?, hH0] at htbv
          cases hwb : w0.toBV64? with
          | none => simp [hwb] at htbv
          | some bv' =>
            simp only [hwb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at htbv
            rcases htbv with ⟨rfl, rfl⟩
            rcases w0 with ⟨tw0, vw0⟩
            cases tw0 with
            | bits w_b =>
              dsimp only [Word.toBV64?] at hwb
              by_cases hw64_b : w_b = 64
              · subst hw64_b; simp only [Option.some.injEq] at hwb
                subst hwb; exact ⟨rfl, hH0⟩
              · simp [hw64_b] at hwb
            | _ => simp [Word.toBV64?] at hwb
        rcases hty_v0 with ⟨rfl, henvh_x⟩
        have hcond : n = 0 ∨ ¬v0.ty.needsRc = true ∨ (bv &&& 1#64) ≠ 0#64 ∨
            ∃ (idx : Nat) (hidx : idx < σ.objs.length),
              (σ.objs[idx]'hidx).addr = bv ∧
              ((σ.objs[idx]'hidx).rc = 0#32 ∨ n ≤ (σ.objs[idx]'hidx).rc.toNat) := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · right
            by_cases hnr : v0.ty.needsRc = true
            · right
              by_cases hev : (bv &&& 1#64) = 0#64
              · right
                have hnonsc : ¬v0.ty.isScalar = true := by
                  cases h : v0.ty <;> simp_all [LcTy.needsRc, LcTy.isScalar]
                obtain ⟨pv_e, w_e, hE_e, hH_e, hrep_e, hnon_e⟩ :=
                  hinv_e.2.2.2.1 v0 (RcCtx.get?_mem hgx).1 hwf0.1.1.1.1
                dsimp only [eraseCloFrame] at hH_e
                rw [(RcCtx.get?_mem hgx).2] at hE_e hH_e
                rw [henvh_x] at hH_e; cases hH_e
                obtain ⟨bv0, hw0, hno_r, hpers_r, _⟩ := hnon_e hnonsc
                cases hw0
                have hown_bound : n ≤ v0.owned →
                    ∃ (idx : Nat) (hidx : idx < σ.objs.length), (σ.objs[idx]'hidx).addr = bv ∧
                      ((σ.objs[idx]'hidx).rc = 0#32 ∨ n ≤ (σ.objs[idx]'hidx).rc.toNat) := by
                  intro hnle
                  obtain ⟨o_e, ho_e, hoa_e⟩ := valRep_even_mem hrep_e hnonsc hev
                  obtain ⟨o, ho, hoa⟩ := mem_eraseCloObj_addr_iff.mp ⟨o_e, ho_e, hoa_e⟩
                  obtain ⟨idx, hidx, hget_i⟩ := obj_mem_idx ho
                  by_cases hrc0 : (σ.objs[idx]'hidx).rc = 0#32
                  · exact ⟨idx, hidx, hget_i ▸ hoa, Or.inl hrc0⟩
                  · have hno_f : v0.noRc = false := by
                      cases h : v0.noRc
                      · rfl
                      · exact absurd hev (hno_r h)
                    have hps_f : v0.persistent = false := by
                      cases h : v0.persistent
                      · rfl
                      · obtain ⟨oz, hoz, hoza, hozr⟩ := mem_eraseCloObj_addr_rc_eq_iff.mp
                          (hpers_r h hev)
                        have := obj_eq_of_addr_nodup hrc_iff.1.2 (List.getElem_mem hidx) hoz
                          ((hget_i ▸ hoa).trans hoza.symm)
                        rw [this, hozr] at hrc0; exact absurd rfl hrc0
                    have hrt_v := (hclean v0 (RcCtx.get?_mem hgx).1).2.2.2.2
                    have hpos := rc_toInt_pos_of_ne_zero
                      (hrc_iff.1.1.2.1 _ (List.getElem_mem hidx)).2.2.1 hrc0
                    have hvh : (varHandles rf.envH v0).count bv = v0.owned := by
                      have hown_ne : (v0.owned == 0) = false := beq_false_of_ne (by omega)
                      simp [varHandles, hno_f, hps_f, hrt_v, hown_ne,
                        (RcCtx.get?_mem hgx).2 ▸ henvh_x, Word.i64, Word.toBV64?,
                        beq_iff_eq.mpr hev]
                    have hle_lh := localHandles_count_eq_add hrc_iff.2.1 rf.envH
                      (RcCtx.get?_mem hgx).1 bv
                    rw [(RcCtx.get?_mem hgx).2, hvh] at hle_lh
                    have hs := hrc_iff.2.2.1.2 _ (List.getElem_mem hidx) hpos
                    simp only [frameHandles, List.count_append, hget_i ▸ hoa] at hs
                    exact ⟨idx, hidx, hget_i ▸ hoa, Or.inr (by omega)⟩
                unfold safeNonColdDec at hsafe_e; simp only [hgx] at hsafe_e
                cases hρx_e : (eraseCloEnvP ρP) x with
                | none => simp [hρx_e] at hsafe_e
                | some pv0_e =>
                  simp only [hρx_e] at hsafe_e
                  rcases hsafe_e with h1 | h2 | h3 | h4 | ⟨b, hbx, hbt⟩ | ⟨_, h6⟩
                  · exact absurd hev (hno_r h1)
                  · obtain ⟨oz, hoz, hoza, hozr⟩ := mem_eraseCloObj_addr_rc_eq_iff.mp
                      (hpers_r h2 hev)
                    obtain ⟨idx, hidx, hget_i⟩ := obj_mem_idx hoz
                    exact ⟨idx, hidx, hget_i ▸ hoza, Or.inl (hget_i ▸ hozr)⟩
                  · obtain ⟨pv_t, hEt, htag_t⟩ :=
                      shadow_isTaggedPVal (shadowOk_eraseClo hshd) (RcCtx.get?_mem hgx).1
                        hwf0.1.1.1.1 ((RcCtx.get?_mem hgx).2 ▸ hρx_e) h3
                    change (eraseCloFrame rf).envP v0.id = _ at hEt
                    rw [(RcCtx.get?_mem hgx).2, hE_e] at hEt; cases hEt
                    exact absurd hev (isTaggedPVal_odd hnonsc htag_t hrep_e)
                  · exact hown_bound (Nat.le_of_lt h4)
                  · by_cases hno_t : v0.noRc = true
                    · exact absurd hev (hno_r hno_t)
                    · by_cases hps_t : v0.persistent = true
                      · obtain ⟨oz, hoz, hoza, hozr⟩ := mem_eraseCloObj_addr_rc_eq_iff.mp
                          (hpers_r hps_t hev)
                        obtain ⟨idx, hidx, hget_i⟩ := obj_mem_idx hoz
                        exact ⟨idx, hidx, hget_i ▸ hoza, Or.inl (hget_i ▸ hozr)⟩
                      · have hno_f : v0.noRc = false := Bool.eq_false_iff.mpr hno_t
                        have hps_f : v0.persistent = false := Bool.eq_false_iff.mpr hps_t
                        have hown_ge : ¬v0.owned < n := by
                          intro hlt; unfold RcCtx.consumeVar at hcons
                          simp [hgx, hno_f, hps_f, beq_false_of_ne hn0, hlt] at hcons
                        obtain ⟨vb, hgb, hvb_no⟩ := hsbp (b, x) hbx
                        have hvb_live : vb.isLive = true := by simp [RcVar.isLive, hvb_no]
                        have htag_b : (rf.envP b).bind PVal.tag? = some 1 := by
                          have heq_t := shadow_tag?_eq (shadowOk_eraseClo hshd)
                            (RcCtx.get?_mem hgb).1 hvb_live
                          rw [(RcCtx.get?_mem hgb).2, hbt] at heq_t
                          dsimp only [eraseCloEnvP] at heq_t
                          cases hEb : rf.envP b with
                          | none => simp [hEb] at heq_t
                          | some pb =>
                            simp only [hEb, Option.map_some, Option.bind_some,
                              eraseCloPVal_tag?] at heq_t
                            exact heq_t.symm
                        obtain ⟨bvs, henvs, _, o_s, ho_s, ho_sa, horc⟩ :=
                          (hrc_iff.2.2.2.2 (b, x) hbx vb v0 hgb hgx hvb_live hno_f hps_f).2
                            htag_b (by omega)
                        have hb_eq : bvs = bv := by
                          have h := henvs.symm.trans henvh_x; cases h; rfl
                        obtain ⟨idx, hidx, hget_i⟩ := obj_mem_idx ho_s
                        rcases horc with hrc0 | hlt
                        · exact ⟨idx, hidx, hget_i ▸ ho_sa.trans hb_eq, Or.inl (hget_i ▸ hrc0)⟩
                        · exact ⟨idx, hidx, hget_i ▸ ho_sa.trans hb_eq,
                            Or.inr (by rw [hget_i]; omega)⟩
                  · exact hown_bound h6
              · exact Or.inl hev
            · exact Or.inl hnr
        exact hdecN_lift_ho hrc_iff.1.2
          (fun σ1 hwf1 hsub1 hdeq1 h0 => h0 σ1 rfl hwf1 hsub1 hdeq1)
          n σ hrc_iff.1.2 hrc_iff.1.1.2.1
          (fun q hq => ⟨q, hq, objDataEq_refl q (hrc_iff.1.1.2.1 q hq)⟩)
          (fun q hq q' hq' hdeq_e => by
            have hqa : q'.addr = q.addr := by
              have := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at this
            have hqq' := obj_eq_of_addr_nodup hrc_iff.1.2 hq' hq hqa
            rw [hqq']; exact objDataEq_refl q (hrc_iff.1.1.2.1 q hq))
          hcond hwp_e
theorem sset_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x n off y : Nat}
    {ty : LcTy} {k : LcCode}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.sset x n off y ty k) = true)
    (hchk : rf.ctx.checkExcl x "sset" = .ok ()) (hly : rf.ctx.checkLive y = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.sset x n off y ty k))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hexcl : ExclCtorHeap rf) (hsm : ShadowSmWf sm) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr) (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx
        (initScalarBytes sm x n off ty.toTTy.bytes) k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf (initScalarBytes sm x n off ty.toTTy.bytes) →
      ShadowOk (initScalarBytes sm x n off ty.toTTy.bytes) rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem wr rcr → rf'.ctx = rf.ctx ∧ rf'.extH = rf.extH ∧
        rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.sset x n off y ty k) σ := by
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  dsimp only [perceusHoCodeWf] at hwf; dsimp only [PRWpHo] at hpr; dsimp only [HWp]
  obtain ⟨vx, hgx, _, _, _, _, _, _⟩ := checkExcl_facts hchk
  obtain ⟨vy, hgy, hly_live⟩ := checkLive_facts hly
  simp only [Bool.and_eq_true, hgx, hgy, Bool.not_eq_true', beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨hty_sc, _⟩, hy_init⟩, ⟨⟨hvx_ns, hvx_nt_b⟩, hvy_sc⟩, hvy_w⟩, hwf_k⟩
  have hvx_nt : vx.ty ≠ .tagged := fun h => by rw [h] at hvx_nt_b; cases hvx_nt_b
  cases hρx : ρP x with
  | none => simp [hρx] at hpr
  | some xv =>
    cases hρy : ρP y with
    | none => simp [hρx, hρy] at hpr
    | some yv =>
      simp only [hρx, hρy] at hpr
      cases hset : xv.setScalar n off ty yv with
      | none => simp [hset] at hpr
      | some xv' =>
        simp only [hset] at hpr
        cases xv with
        | ctor cidx fs pscal =>
          cases hynat : yv.toNat? with
          | none => dsimp only [PVal.setScalar] at hset; rw [hynat] at hset; cases hset
          | some yNat =>
            dsimp only [PVal.setScalar] at hset; rw [hynat] at hset; dsimp only at hset
            by_cases hfs_le : fs.length ≤ n
            · simp only [hfs_le, ↓reduceIte] at hset
              by_cases hbd_p : 8 * (n - fs.length) + off + ty.toTTy.bytes ≤ pscal.length
              · simp only [hbd_p, ↓reduceIte, Option.some.injEq] at hset; subst hset
                have ⟨hvy_m, hyid⟩ := RcCtx.get?_mem hgy
                have hy_shd := hshd vy hvy_m hly_live
                simp only [hyid, hy_init, ↓reduceIte] at hy_shd
                have hE_y : rf.envP y = some yv := hy_shd ▸ hρy
                have hy_nc : noCloRec yv = true := by
                  cases yv <;> try (cases hynat; done)
                  case ctor c0 fs0 sc0 =>
                    cases fs0 <;> cases sc0 <;> first | rfl | cases hynat
                  all_goals rfl
                obtain ⟨py0, wy0, hpy0, hwy0, hrep_y, _⟩ := hinv_e.2.2.2.1 vy hvy_m hly_live
                dsimp only [eraseCloFrame, eraseCloEnvP] at hpy0 hwy0
                rw [hyid, hE_y, Option.map_some, eraseCloPVal_of_noCloRec hy_nc,
                  Option.some.injEq] at hpy0
                subst py0; simp only [ValRep, hvy_sc, ↓reduceIte, hvy_w] at hrep_y
                have heval_y : (rf.envH.evalArgAt (.var y) ty).bind Word.toNat? = some yNat := by
                  have hty_bits : ∀ {t : LcTy}, t.isScalar = true → t.toTTy = Ty.bits t.width := by
                    intro t ht; cases t <;> simp [LcTy.isScalar, LcTy.toTTy, LcTy.width] at ht ⊢
                  rcases hrep_y with ⟨bv0, hbv0, rfl⟩ | ⟨c0, h1, hlt_c0, rfl⟩ | ⟨rfl, rfl⟩
                  · subst hbv0; dsimp only [PVal.toNat?] at hynat
                    simp [HValEnv.evalArgAt, hyid ▸ hwy0, hty_bits hty_sc,
                      Word.toNat?] at hynat ⊢; exact hynat
                  · subst h1; dsimp only [PVal.toNat?] at hynat
                    simp [HValEnv.evalArgAt, hyid ▸ hwy0, hty_bits hty_sc,
                      Word.toNat?, Nat.mod_eq_of_lt hlt_c0] at hynat ⊢; exact hynat
                  · dsimp only [PVal.toNat?] at hynat
                    simp [HValEnv.evalArgAt, hyid ▸ hwy0, hty_bits hty_sc,
                      Word.toNat?] at hynat ⊢; exact hynat
                let nbytes := ty.toTTy.bytes
                let patch := writeNatLE yNat nbytes
                have hpat_len : patch.length = nbytes := writeNatLE_length _ nbytes
                have hnb_pos : 0 < nbytes := by
                  cases ty <;>
                    simp [nbytes, LcTy.isScalar, LcTy.toTTy, LcTy.width, Ty.bytes] at hty_sc ⊢
                have hstep := scalarMut_step_ho (Δh := Δh) (J := J) (Qh := Qh) (Xh := Xh)
                  (x := x) (n := n) (off := off) (patch := patch)
                  (by simpa only [hpat_len, nbytes] using hwf_k) hchk
                  (by simpa only [writeNatLE_eq_pval, writeBytesAt_eq_pval, patch, nbytes]
                      using hpr)
                  hrc hclean hpo hnorc hpcb hsth hhih hepres hsbv hexcl hsm hshd hres
                  hgx hvx_ns hvx_nt hρx hfs_le (hpat_len ▸ hnb_pos)
                  (by simpa [hpat_len, nbytes] using hbd_p)
                  (fun hw' hp' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
                    have hpat_eq : patch.length = ty.toTTy.bytes := hpat_len
                    rw [hpat_eq] at hw' h11 h12
                    exact hk hw' hp' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14)
                obtain ⟨addr, idx, hidx, hgx_bv, haddr, hotle, hflen_le, hbd_o, hwp_k⟩ := hstep
                rw [hgx_bv, heval_y]
                refine ⟨idx, hidx, haddr, hotle, hflen_le, ?_, ?_⟩
                · simpa [patch, hpat_len, nbytes] using hbd_o
                · simpa [patch, nbytes] using hwp_k
              · simp [hbd_p] at hset
            · simp [hfs_le] at hset
        | _ => cases yv.toNat? <;> cases hset
theorem setTag_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x cidx : Nat} {k : LcCode}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.setTag x cidx k) = true) (hchk : rf.ctx.checkExcl x "setTag" = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.setTag x cidx k))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hexcl : ExclCtorHeap rf) (hsm : ShadowSmWf sm) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr) (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx sm k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → ExclCtorHeap rf' → ShadowSmWf sm →
      ShadowOk sm rf'.ctx ρP' rf'.envP → ResStateInv σ' rem wr rcr →
      rf'.ctx = rf.ctx ∧ rf'.extH = rf.extH ∧
        rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.setTag x cidx k) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  dsimp only [perceusHoCodeWf] at hwf; dsimp only [PRWpHo] at hpr; dsimp only [HWp]
  obtain ⟨vx, hgx, hno, hpers, hrt, hown1, hex, hlx⟩ := checkExcl_facts hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, hgx, Bool.not_eq_true'] at hwf
  rcases hwf with ⟨⟨hcidx_le, hvx_ns, hvx_nt_b⟩, hwf_k⟩
  have hvx_nt : vx.ty ≠ .tagged := fun h => by rw [h] at hvx_nt_b; cases hvx_nt_b
  cases hρx : ρP x with
  | none => simp [hρx] at hpr
  | some xv =>
    cases xv with
    | ctor oldTag fs pscal =>
      simp only [hρx, Option.bind_some, PVal.setTag] at hpr
      obtain ⟨hscal, addr, idx, hidx, hE_x, _, henvh_x, hgbv_x, hev, haddr, howf, _,
        hotle, _, hosc, horc1, hof⟩ := ctor_excl_obj_facts_ho hrc hclean hshd hexcl hgx
        hno hpers hrt hown1 hex hlx hvx_ns hρx
      let o' : LcnfObj := { σ.objs[idx] with tag := cidx }
      have ho'w : o'.Wf := lcnfObj_wf_set_tag howf hotle hcidx_le
      have hvx_m := (RcCtx.get?_mem hgx).1
      have hne_pair : ¬(fs = [] ∧ o'.scalarData = []) := by
        obtain ⟨_, _, hpx, hwx, hrx, _⟩ := (varInvWith_iff.mp (hrc_iff.2.2.2.1 vx hvx_m)) hlx
        have h1 := ((RcCtx.get?_mem hgx).2 ▸ henvh_x).symm.trans hwx; cases h1
        have h2 := ((RcCtx.get?_mem hgx).2 ▸ hE_x).symm.trans hpx; cases h2
        have hrx' := valRepWith_iff.mp hrx
        simp only [hvx_ns, Bool.false_eq_true, ↓reduceIte] at hrx'
        rcases hrx' with ⟨_, hwbp, hox, _⟩; cases hwbp
        dsimp only [ObjRepWith] at hox
        rcases hox with ⟨_, _, _, htb⟩ | ⟨hne, _⟩
        · rw [htb] at hev; exact absurd hev (boxNat_and1_ne_zero _)
        · simpa [o', hosc] using hne
      have hcore := exclDataTagMut_lift_ho hrc hclean hpo hnorc hpcb hsth hhih hepres hsbv hexcl
        hgx hno hpers hrt hown1 hex hvx_ns hvx_nt henvh_x hev hidx haddr horc1 hotle hof
        o' ho'w haddr horc1 hcidx_le rfl hne_pair
      obtain ⟨hrc', hclean', hpo', hnorc', hpcb', hsth', hhih', hepres', hsbv', hexcl'⟩ := hcore
      let σ' : HState := { σ with objs := σ.objs.set idx o' }
      have hres' : ResStateInv σ' rem wr rcr :=
        resStateInv_set_le_rc hres hidx (by simp [o', horc1])
      have hshd' : ShadowOk sm rf.ctx (ρP.set x (.ctor cidx fs pscal))
          (rf.envP.set x (.ctor cidx fs hscal)) := by
        refine shadowOk_update_same_shape hshd ?_ ?_
        · intro hi
          have hx := hshd vx hvx_m hlx
          simp only [(RcCtx.get?_mem hgx).2, hi, ↓reduceIte] at hx
          rw [hρx, hE_x] at hx; cases hx; rfl
        · intro sz m0 hf
          have hx := hshd vx hvx_m hlx
          have hni : isVarScalarInit sm x = false := by
            cases h : isVarScalarInit sm x
            · rfl
            · rw [isVarScalarInit_iff_find_none] at h; rw [h] at hf; cases hf
          simp only [(RcCtx.get?_mem hgx).2, hni, Bool.false_eq_true, ↓reduceIte] at hx
          obtain ⟨_, _, hf0, _, _, _, _, hρ0, hE0, hl1, hl2, hsz, hag⟩ := hx
          rw [hf] at hf0; cases hf0; rw [hρx] at hρ0; cases hρ0; rw [hE_x] at hE0; cases hE0
          exact ⟨cidx, fs, pscal, hscal, rfl, rfl, hl1, hl2, hsz, hag⟩
      rw [hgbv_x]
      refine ⟨idx, hidx, haddr, hotle, hcidx_le, ?_⟩
      exact hk
        (rf' := { rf with envP := rf.envP.set x (.ctor o'.tag fs o'.scalarData) }) (σ' := σ')
        (ρP' := ρP.set x (.ctor cidx fs pscal))
        hwf_k hpr hrc' hclean' hpo' hnorc' hpcb' hsth' hhih' hepres' hsbv' hexcl' hsm
        (by dsimp only [o']; rw [hosc]; exact hshd') hres'
        ⟨rfl, rfl, rfl, fun z hzx => ⟨by simp [PValEnv.set, hzx], by simp [PValEnv.set, hzx]⟩⟩
    | _ => simp [hρx, PVal.setTag] at hpr
theorem oset_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x i : Nat}
    {y : LcArg} {k : LcCode}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.oset x i y k) = true) (hchk : rf.ctx.checkExcl x "oset" = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.oset x i y k))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hexcl : ExclCtorHeap rf) (hsm : ShadowSmWf sm) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr) (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx sm k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → ExclCtorHeap rf' → ShadowSmWf sm →
      ShadowOk sm rf'.ctx ρP' rf'.envP → ResStateInv σ' rem wr rcr →
      rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) ∧
        rf'.extH = rf.extH ∧ rf.ctx.consumeArg y = .ok rf'.ctx →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.oset x i y k) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  dsimp only [perceusHoCodeWf] at hwf; dsimp only [PRWpHo] at hpr; dsimp only [HWp]
  obtain ⟨vx, hgx, hno, hpers, hrt, hown1, hex, hlx⟩ := checkExcl_facts hchk
  cases hcons : rf.ctx.consumeArg y with
  | error _ => simp [hcons] at hwf
  | ok ctx1 =>
    simp only [hcons, Bool.and_eq_true] at hwf hpr
    rcases hwf with ⟨⟨hy_init, hxy_ok⟩, hwf_k⟩
    have hvx_ns : vx.ty.isScalar = false := by
      cases y with
      | erased => simp only [hgx, Bool.and_eq_true, Bool.not_eq_true'] at hxy_ok; exact hxy_ok.1
      | var yid =>
        cases hgy : rf.ctx.get? yid with
        | none => simp [hgx, hgy] at hxy_ok
        | some _ =>
          simp only [hgx, hgy, Bool.and_eq_true, Bool.not_eq_true'] at hxy_ok; exact hxy_ok.1.1
    have hvx_nt : vx.ty ≠ .tagged := by
      cases y with
      | erased =>
        simp only [hgx, Bool.and_eq_true] at hxy_ok
        intro h; rw [h] at hxy_ok; exact absurd hxy_ok.2 (by decide)
      | var yid =>
        cases hgy : rf.ctx.get? yid with
        | none => simp [hgx, hgy] at hxy_ok
        | some _ =>
          simp only [hgx, hgy, Bool.and_eq_true] at hxy_ok
          intro h; rw [h] at hxy_ok; exact absurd hxy_ok.1.2 (by decide)
    cases hρx : ρP x with
    | none => simp [hρx] at hpr
    | some xv =>
      cases hρy : ρP.evalArg y with
      | none => simp [hρx, hρy] at hpr
      | some py =>
        simp only [hρx, hρy] at hpr
        cases xv with
        | ctor cidx fs pscal =>
          simp only [PVal.setObj] at hpr
          by_cases hi_p : i < fs.length
          · simp only [hi_p, ↓reduceIte] at hpr
            have hy_eval : ∃ newF : BitVec 64,
                (rf.envH.evalArgAt y .tobject).bind Word.toBV64? = some newF ∧
                ObjRepWith (modCloTab m) py newF σ.objs ∧
                (y = .erased → newF = 1#64 ∧ eraseCloPVal py = .erased) ∧
                (∀ yid, y = .var yid → ∃ vy, rf.ctx.get? yid = some vy ∧ vy.isLive = true ∧
                  vy.ty.isScalar = false ∧ rf.envH yid = some (vy.ty, .i64 newF) ∧
                  (rf.ctx.sharedPreds.all (·.2 != yid)) = true) := by
              cases y with
              | erased =>
                simp only [PValEnv.evalArg, Option.some.injEq] at hρy; subst py
                exact ⟨1#64, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
              | var yid =>
                cases hgy : rf.ctx.get? yid with
                | none => simp [hgx, hgy] at hxy_ok
                | some vy =>
                  simp only [hgx, hgy, Bool.and_eq_true, Bool.not_eq_true'] at hxy_ok
                  have hly : vy.isLive = true := by
                    by_cases h1 : vy.noRc = true
                    · simp [RcVar.isLive, h1]
                    · by_cases h2 : vy.persistent = true
                      · simp [RcVar.isLive, h2]
                      · have h1f := Bool.eq_false_iff.mpr h1
                        have h2f := Bool.eq_false_iff.mpr h2
                        have hpos : ¬vy.owned < 1 := by
                          intro hlt; unfold RcCtx.consumeArg RcCtx.consumeVar at hcons
                          simp [hgy, h1f, h2f, hlt] at hcons
                        simp [RcVar.isLive]; omega
                  have hy_sh := hshd vy (RcCtx.get?_mem hgy).1 hly
                  dsimp only [argScalarInit] at hy_init
                  simp only [(RcCtx.get?_mem hgy).2, hy_init, ↓reduceIte] at hy_sh
                  obtain ⟨py0, wy0, hP0, hH0, hvr0, _⟩ :=
                    (varInvWith_iff.mp (hrc_iff.2.2.2.1 vy (RcCtx.get?_mem hgy).1)) hly
                  rw [(RcCtx.get?_mem hgy).2] at hP0 hH0
                  dsimp only [PValEnv.evalArg] at hρy
                  rw [← hy_sh, hρy] at hP0; injection hP0 with hp_eq; subst py0
                  have hvr0' := valRepWith_iff.mp hvr0
                  simp only [hxy_ok.2.1, Bool.false_eq_true, ↓reduceIte] at hvr0'
                  rcases hvr0' with ⟨newF, rfl, hobj_y, _⟩
                  exact ⟨newF,
                    by simp [HValEnv.evalArgAt, hH0, Word.i64, LcTy.toTTy, LcTy.width,
                        Word.toBV64?],
                    hobj_y, (fun h => by cases h),
                    fun _ h => by
                      injection h with h; subst h
                      exact ⟨vy, hgy, hly, hxy_ok.2.1, hH0, hxy_ok.2.2⟩⟩
            obtain ⟨newF, hnewF_ev, hobj_y, hy_er, hy_var⟩ := hy_eval
            obtain ⟨hscal, addr, idx, hidx, hE_x, _, henvh_x, hgbv_x, hev, haddr, howf,
              hotag, hotle, hflen, hosc, horc1, hof⟩ :=
              ctor_excl_obj_facts_ho hrc hclean hshd hexcl hgx hno hpers hrt hown1 hex
                hlx hvx_ns hρx
            have hi_o : i < (σ.objs[idx]'hidx).fields.length := hflen ▸ hi_p
            have hidx_e : idx < (eraseCloState σ).objs.length := by
              simpa [eraseCloState] using hidx
            have hne_clo : (σ.objs[idx]'hidx).tag ≠ closureTag := by unfold closureTag; omega
            have hget_e : (eraseCloState σ).objs[idx]'hidx_e = σ.objs[idx]'hidx := by
              simp [eraseCloState, eraseCloObj_eq_self hne_clo]
            have hrc_st_e := oset_heap_rcInv
              (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
              (σ := eraseCloState σ) (σ0 := eraseCloState σ)
              (fs := eraseCloPVals fs) (hscal := hscal) (py := eraseCloPVal py)
              hinv_e hclean hpo hnorc (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
              (handlesInHeap_eraseCloObj_iff.mpr hhih)
              (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hinv_e.1.1.2.1 hinv_e.1.2)
              hsbv (exclCtorHeap_eraseCloFrame_iff.mpr hexcl)
              hgx hno hpers hrt hown1 hex hvx_ns hvx_nt henvh_x hev hidx_e
              (hget_e ▸ haddr) (hget_e ▸ horc1) (hget_e ▸ hotle) (hget_e ▸ hotag)
              (hget_e ▸ hi_o) (hget_e ▸ hosc) (hget_e ▸ objFieldsRep_eraseClo _ _ _ hof)
              hcons (objRep_eraseClo py newF σ.objs hobj_y) ⟨hy_er, hy_var⟩
            obtain ⟨hinv_e', hclean', hpo', hnorc', hpcb_e', hsth', hhih_e', hep_e',
              hsbv', hexcl_e'⟩ := hrc_st_e
            let o := σ.objs[idx]'hidx
            let oldF := o.fields[i]'hi_o
            let o' : LcnfObj := { o with fields := o.fields.set i newF }
            let σ' : HState := { σ with objs := σ.objs.set idx o' }
            let ghostH' := if oldF &&& 1#64 == 0#64 then oldF :: rf.ghostH else rf.ghostH
            let pv_h := PVal.ctor cidx (fs.set i py) hscal
            let rf' : RcFrame := {
              ctx := ctx1, envP := rf.envP.set x pv_h, envH := rf.envH,
              extH := rf.extH, ghostH := ghostH' }
            have hne_clo_new : o'.tag ≠ closureTag := hne_clo
            have her_st' : { eraseCloState σ with
                objs := (eraseCloState σ).objs.set idx
                  { (eraseCloState σ).objs[idx]'hidx_e with
                    fields := ((eraseCloState σ).objs[idx]'hidx_e).fields.set i newF } } =
                eraseCloState σ' := by
              simp only [hget_e]
              change { eraseCloState σ with objs := (eraseCloState σ).objs.set idx o' } = _
              simp [σ', eraseCloState, eraseCloObj_eq_self hne_clo_new]
            have hset_er_fs : (eraseCloPVals fs).set i (eraseCloPVal py) =
                eraseCloPVals (fs.set i py) := by
              simp [eraseCloPVals_eq_map, List.map_set]
            have her_rf' : {
                ctx := ctx1,
                envP := (eraseCloFrame rf).envP.set x
                  (.ctor cidx ((eraseCloPVals fs).set i (eraseCloPVal py)) hscal),
                envH := (eraseCloFrame rf).envH,
                extH := (eraseCloFrame rf).extH,
                ghostH := if (((eraseCloState σ).objs[idx]'hidx_e).fields[i]'(hget_e ▸ hi_o) &&&
                    1#64 == 0#64) = true
                  then ((eraseCloState σ).objs[idx]'hidx_e).fields[i]'(hget_e ▸ hi_o) ::
                    (eraseCloFrame rf).ghostH
                  else (eraseCloFrame rf).ghostH } = eraseCloFrame rf' := by
              have holdF_eq : ((eraseCloState σ).objs[idx]'hidx_e).fields[i]'(hget_e ▸ hi_o) =
                  oldF := by
                simp [oldF, o, hget_e]
              rw [holdF_eq, hset_er_fs]
              simp [rf', pv_h, ghostH', eraseCloFrame, eraseCloEnvP_set, eraseCloPVal]
            rw [her_rf', her_st'] at hinv_e' hep_e' hpcb_e' hhih_e'
            rw [her_rf'] at hexcl_e'
            have ho'w : o'.Wf := lcnfObj_wf_set_fields howf hotle hi_o newF
            have hwf_σ' : ∀ q' ∈ σ'.objs, q'.Wf := by
              intro q' hq'; dsimp only [σ'] at hq'; rw [list_mem_set_iff hidx] at hq'
              rcases hq' with rfl | ⟨j, hj, _, rfl⟩
              · exact ho'w
              · exact hrc_iff.1.1.2.1 _ (List.getElem_mem hj)
            have hcln' : HeapClean rt σ' := heapClean_of_erased_wf hwf_σ' hinv_e'.1
            have hvm := (RcCtx.get?_mem hgx).1
            have hxid := (RcCtx.get?_mem hgx).2
            have hdisj := excl_disjoint_facts hinv_e hclean hpo
              (parentChildBacked_eraseClo_iff.mpr hpcb) hvm hno hpers hrt hown1
              (hxid ▸ henvh_x) (List.getElem_mem hidx_e) (hget_e ▸ howf)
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
            have hcp_y := consumeArg_ctx_props hrc_iff.2.1 hclean hcons
            have hrc' : RcInvWith (modCloTab m) rt rf' σ' := by
              refine rcInvWith_of_rcInv_erased hcln' hinv_e' fun u hu hlu => ?_
              have hgu' : ctx1.get? u.id = some u := rcCtx_get?_of_mem hinv_e'.2.1 hu
              have hl0 := (hcp_y.1 u.id).2 (by rw [hgu']; simp [hlu])
              cases hg0 : rf.ctx.get? u.id with
              | none => simp [hg0] at hl0
              | some u0 =>
                simp only [hg0, Option.map_some, Option.some.injEq] at hl0
                have hty_eq : u.ty = u0.ty := Option.some.inj (by
                  have ht := (hcp_y.1 u.id).1; rwa [hgu', hg0] at ht)
                by_cases hux : u.id = x
                · rw [hux, hgx] at hg0; injection hg0 with hu0_eq; subst hu0_eq
                  have hnewF_ne : newF ≠ addr := by
                    cases y with
                    | erased =>
                      rw [(hy_er rfl).1]; intro h1; rw [← h1] at hev; revert hev; decide
                    | var yid =>
                      by_cases hyx : yid = x
                      · have hvbor : vx.borrowed = false := by
                          cases hb : vx.borrowed
                          · rfl
                          · exfalso; have := (hclean vx hvm).2.2.1 hb; rw [hex] at this
                            cases this.2.2
                        unfold RcCtx.consumeArg RcCtx.consumeVar at hcons
                        rw [hyx] at hcons; dsimp only at hcons; rw [hgx] at hcons
                        dsimp only at hcons; rw [hno, hpers, hown1, hvbor] at hcons
                        simp only [Bool.false_or, Nat.lt_irrefl, ↓reduceIte,
                          beq_false_of_ne (by decide : (1 : Nat) ≠ 0),
                          Nat.sub_self, beq_self_eq_true, Bool.not_false, Bool.and_self,
                          Except.pure, Pure.pure] at hcons
                        injection hcons with hcons_eq
                        let vx_dead : RcVar := {
                          id := vx.id, ty := vx.ty, noRc := false, persistent := false,
                          owned := 0, borrowed := false, parent? := vx.parent?,
                          excl := false, resetTok := false }
                        have hnd_put := rf.ctx.put_nodup hrc_iff.2.1 vx_dead
                        have hgv_dead : (rf.ctx.put vx_dead).get? x = some vx_dead := by
                          rw [← hxid]; exact get?_put_self rf.ctx hrc_iff.2.1 vx_dead
                        have hm_u : u ∈ ((rf.ctx.put vx_dead).invalidateChildren x).vars :=
                          hcons_eq ▸ hu
                        obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp hm_u
                        have hw_id : w.id = x := by
                          have : (if w.parent? == some x then
                              { w with borrowed := false, parent? := none } else w).id = u.id := by
                            rw [hw_eq]
                          rw [hux] at this; split at this <;> exact this
                        have hwg := rcCtx_get?_of_mem hnd_put hw
                        rw [hw_id, hgv_dead] at hwg; injection hwg with hweq; subst hweq
                        rw [← hw_eq] at hlu
                        split at hlu <;> simp [vx_dead, RcVar.isLive] at hlu
                      · obtain ⟨vy, hgy, hly, hvy_ns, hHy, _⟩ := hy_var yid rfl
                        exact hlive_ne vy (RcCtx.get?_mem hgy).1
                          (fun h => hyx ((RcCtx.get?_mem hgy).2.symm.trans (h.trans hxid)))
                          hly (by simp [hvy_ns]) newF ((RcCtx.get?_mem hgy).2 ▸ hHy)
                  have hobj_y' : ObjRepWith (modCloTab m) py newF σ'.objs :=
                    objRepWith_mono_pred (P := fun a => a ≠ addr) hpres_p hchild_ne py newF hobj_y
                      (fun _ => hnewF_ne)
                  have hof' : objFieldsRepWith (modCloTab m) fs o.fields σ'.objs := by
                    refine objFieldsRepWith_mono_pred (P := fun a => a ≠ addr) hpres_p hchild_ne hof
                      fun f hf _ heq => hnot_self_e ?_
                    rw [hget_e]; simp only [LcnfObj.childFields, hotle]; exact heq ▸ hf
                  have hof_set : ∀ (ps0 : List PVal) (bs0 : List (BitVec 64)) (k0 : Nat),
                      objFieldsRepWith (modCloTab m) ps0 bs0 σ'.objs →
                      objFieldsRepWith (modCloTab m) (ps0.set k0 py) (bs0.set k0 newF) σ'.objs := by
                    intro ps0; induction ps0 with
                    | nil =>
                      intro bs0 k0 hf0
                      cases bs0 with
                      | nil => trivial
                      | cons _ _ => exact False.elim hf0
                    | cons p0 ptl ih =>
                      intro bs0 k0 hf0
                      cases bs0 with
                      | nil => exact False.elim hf0
                      | cons b0 btl =>
                        cases k0 with
                        | zero => exact ⟨hobj_y', hf0.2⟩
                        | succ k' => exact ⟨hf0.1, ih btl k' hf0.2⟩
                  have hvr_x : ValRepWith (modCloTab m) u.ty pv_h (Word.i64 addr) σ'.objs := by
                    rw [hty_eq, valRepWith_iff]; simp only [hvx_ns, Bool.false_eq_true, ↓reduceIte]
                    have hne_set : ¬(fs.set i py = [] ∧ hscal = []) := fun ⟨h0, _⟩ => by
                      have : (fs.set i py).length = 0 := by rw [h0]; rfl
                      rw [List.length_set] at this; omega
                    exact ⟨addr, rfl, Or.inr ⟨hne_set, o',
                      (list_mem_set_iff hidx).mpr (Or.inl rfl), haddr, ho'w, hotag, hotle, hosc,
                      hof_set fs o.fields i hof'⟩,
                      fun _ => hev, fun ht => absurd ht hvx_nt⟩
                  exact ⟨pv_h, .i64 addr, by simp [rf', PValEnv.set, hux],
                    by dsimp only [rf']; rw [hux, hty_eq]; exact henvh_x, hvr_x⟩
                · obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
                    (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0
                  rw [(RcCtx.get?_mem hg0).2] at hPu hHu
                  have hvru' : ValRepWith (modCloTab m) u.ty pu wu σ'.objs :=
                    valRepWith_mono_pred (P := fun a => a ≠ addr) hpres_p hchild_ne
                      (hty_eq ▸ hvru)
                      fun hns bvu hwu _ =>
                        hlive_ne u0 (RcCtx.get?_mem hg0).1
                          (fun h => hux ((RcCtx.get?_mem hg0).2.symm.trans (h.trans hxid)))
                          hl0 (Bool.not_eq_true' u0.ty.isScalar |>.mpr
                            (Bool.eq_false_iff.mpr (hty_eq ▸ hns)))
                          bvu ((RcCtx.get?_mem hg0).2 ▸ hwu ▸ hHu)
                  exact ⟨pu, wu, by simp [rf', PValEnv.set, hux, hPu], hty_eq ▸ hHu, hvru'⟩
            have hdeq_lift : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
                ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
              intro q hq q' hq' hdeq_e
              have hqa : q'.addr = q.addr := by
                have := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at this
              dsimp only [σ'] at hq'; rw [list_mem_set_iff hidx] at hq'
              rcases hq' with rfl | ⟨j, hj, _, rfl⟩
              · have hqo := obj_eq_of_addr_nodup hrc_iff.1.2 hq (List.getElem_mem hidx) hqa.symm
                rw [hqo, eraseCloObj_eq_self hne_clo, eraseCloObj_eq_self hne_clo_new] at hdeq_e
                rwa [hqo]
              · have hqj := obj_eq_of_addr_nodup hrc_iff.1.2 hq (List.getElem_mem hj) hqa.symm
                rw [hqj]; exact objDataEq_refl _ (hrc_iff.1.1.2.1 _ (List.getElem_mem hj))
            have hep_step : EntryPres rf σ rf' σ' :=
              entryPres_of_erased_step hrc_iff.1.1.2.1 hwf_σ' hdeq_lift hep_e'
            have hres' : ResStateInv σ' rem wr rcr :=
              resStateInv_set_le_rc hres hidx (by simp [o', o, horc1])
            have hshd0 := shadowOk_consumeArg hrc_iff.2.1 hclean hcons hshd
            have hshd' : ShadowOk sm ctx1 (ρP.set x (.ctor cidx (fs.set i py) pscal)) rf'.envP := by
              refine shadowOk_update_same_shape hshd0 ?_ ?_
              · intro hinit
                have hxs := hshd vx hvm hlx
                simp only [hxid, hinit, ↓reduceIte] at hxs
                rw [hρx, hE_x] at hxs; cases hxs; rfl
              · intro sz m0 hf
                have hxs := hshd vx hvm hlx
                have hni : isVarScalarInit sm x = false := by
                  cases hi0 : isVarScalarInit sm x
                  · rfl
                  · rw [isVarScalarInit_iff_find_none] at hi0; rw [hf] at hi0; cases hi0
                simp only [hxid, hni, Bool.false_eq_true, ↓reduceIte] at hxs
                obtain ⟨_, _, hf0, _, _, _, _, hρ0, hE0, hl1, hl2, hsz, hagr⟩ := hxs
                rw [hf] at hf0; cases hf0; rw [hρx] at hρ0; cases hρ0; rw [hE_x] at hE0; cases hE0
                exact ⟨cidx, fs.set i py, pscal, hscal, rfl, rfl, hl1, hl2,
                  by simpa using hsz, hagr⟩
            rw [hgbv_x, hnewF_ev]
            refine ⟨idx, hidx, haddr, hotle, hi_o, ?_⟩
            exact hk (rf' := rf') (σ' := σ')
              hwf_k hpr hrc' hclean' hpo' hnorc'
              (parentChildBacked_eraseClo_iff.mp hpcb_e') hsth'
              (handlesInHeap_eraseCloObj_iff.mp hhih_e')
              (entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hepres hep_step)
              hsbv' (exclCtorHeap_eraseCloFrame_iff.mp hexcl_e') hsm hshd' hres'
              ⟨rfl, fun z hzx => ⟨by simp [PValEnv.set, hzx], by simp [rf', PValEnv.set, hzx]⟩,
                rfl, hcons⟩
          · simp [hi_p] at hpr
        | _ => simp [PVal.setObj] at hpr
theorem perceus_code_sim_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (hcompat : PRCallCompatHo m (modCloTab m) Δr Δh) :
    ∀ (c : LcCode) {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
      {Qh : HPost} {Xh : HXPost} {jpsOk : List JpEntry} {rf0 rf : RcFrame} {σ0 σ : HState}
      {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr : Nat}
      {jumps : List (Nat × RcCtx)},
      checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx c = .ok jumps →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf.ctx sm c =
        true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP
        rem wr rcr Qp Xp c →
      RcInvWith (modCloTab m) rt rf σ → CleanVars rf.ctx → ParentsOwned rf.ctx →
      NoRcCorrect rf.ctx → ParentChildBacked rf σ.objs → SharedTargetsHeap rf →
      HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs → EntryPres rf0 σ0 rf σ →
      SharedBoolVars rf.ctx → SharedBoolPreds rf.ctx → ExclCtorHeap rf →
      ShadowSmWf sm → ShadowOk sm rf.ctx ρP rf.envP → ResStateInv σ rem wr rcr →
      JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx →
      JpsOkWith (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf ρP jumps →
      (∀ e ∈ jpsOk, jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars c = true) →
      (∀ e ∈ jpsOk, ∀ pvs, e.PBody pvs) →
      (∀ {r : PVal} {rw : Word} {σ' : HState} {rf' : RcFrame} {rem' wr' rcr' : Nat},
        Qp r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRepWith (modCloTab m) retTy r rw σ'.objs →
        (¬retTy.isScalar = true → ¬retTy.needsRc = true →
          ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
        HandlesRcSound (retHandles retTy rw ++ rf'.extH ++ rf'.ghostH) σ'.objs →
        EntryPres rf0 σ0 rf' σ' → Qh rw σ') → (∀ {c rem' wr' rcr' : Nat} {σ' : HState},
        Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ') →
      HWp Δh rt retTy Jh rf.envH Qh Xh c σ := by
  intro c
  match c with
  | .unreach =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx
    dsimp only [PRWpHo] at hpr; dsimp only [HWp]; exact hx hpr
  | .ret a =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hrc hcl hpo hno _ _ _ hep _ _ _ _
      hsh hres _ _ _ _ hq _
    exact ret_step_ho hcc hwf hpr hrc hcl hpo hno hep hsh hres hq
  | .jmp j as =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep
      hsbv hsbp hex _ hsh hres _ hjok hjmut hpb _ _
    exact jmp_step_ho hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsh hres
      hjok hjmut (fun e he _ pvs _ => hpb e he pvs)
  | .let_ x ty v k =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep
      hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    exact let_step_ho hmwf hcompat hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp
      hex hsmwf hsh hres hjsc hjok hjmut hpb hx
      (fun hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex'
          hsmwf' hsh' hres' hjsc' hjok' hjmut' hpb' =>
        perceus_code_sim_ho hmwf hcompat k hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih'
          hep' hsbv' hsbp' hex' hsmwf' hsh' hres' hjsc' hjok' hjmut' hpb' hq hx)
  | .jp j ps body k =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep
      hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    exact jp_step_ho hcc hwf hpr hrc hep hsh
      (ctxStaticInv_of (rcInvWith_iff.mp hrc).2.1 hcl hno hsbp) hjsc hjok hjmut hpb
      (fun _ _ _ _ _ _ _ _ _ _ _ hccB hwfB hprB hrcB hclB hpoB hnoB hpcbB hsthB hhihB
          hepB hsbvB hsbpB hexB hsmwfB hshB hresB hjscB hjokB hjmutB hpbB =>
        perceus_code_sim_ho hmwf hcompat body hccB hwfB hprB hrcB hclB hpoB hnoB hpcbB hsthB
          hhihB hepB hsbvB hsbpB hexB hsmwfB hshB hresB hjscB hjokB hjmutB hpbB hq hx)
      (fun _ _ _ _ hprK hccK hwfK hjscK hjokK hjmutK hpbK =>
        perceus_code_sim_ho hmwf hcompat k hccK hwfK hprK hrc hcl hpo hno hpcb hsth hhih hep
          hsbv hsbp hex hsmwf hsh hres hjscK hjokK hjmutK hpbK hq hx)
  | .cases x alts =>
    intro _ _ _ _ _ _ jpsOk _ rf _ σ _ _ _ _ _ _ hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep
      hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    have hclv_x : rf.ctx.checkLive x = .ok () := by
      dsimp only [checkCode] at hcc
      cases hclv : rf.ctx.checkLive x with
      | error _ => rw [hclv] at hcc; cases hcc
      | ok _ => rfl
    refine cases_step_ho hwf hclv_x hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex
      hsmwf hsh hres ?_
    intro b ctx' rf' ⟨pat, hmem, hctx_eq⟩ hbw hbp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hres'
    obtain ⟨jb, hjb_ok, hjb_sub⟩ := checkCode_cases_branch hcc hmem
    have hcb := casesBranchCtx_props (env := mkRcModEnv m) (rcInvWith_iff.mp hrc).2.1
      (fun v hv => by
        obtain ⟨v0, hg0, hl0⟩ := checkLive_facts hclv_x
        rw [hv] at hg0; cases hg0; exact hl0)
      ((rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) pat
    have hjsc' : JpsScopeIn (jpsOk.map JpEntry.info) ctx' :=
      hctx_eq ▸ jpsScopeIn_mono hjsc hcb.2
    have hjok' := jpsOkWith_ctx_step (ghostH' := rf.ghostH) hjok (hctx_eq ▸ hcb.1) hjb_sub
    have hjmut' : ∀ e ∈ jpsOk,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars b = true :=
      fun e he => by
        have h0 := hjmut e he; dsimp only [jpLiveNoMut] at h0
        exact jpAltsLiveNoMut_mem h0 hmem
    have hlt_b : sizeOf b < 1 + x + sizeOf alts := by
      have := List.sizeOf_lt_of_mem hmem; simp_all; omega
    exact perceus_code_sim_ho hmwf hcompat b (rf := rf') (by simpa only [← hctx_eq] using hjb_ok)
      hbw hbp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hres' hjsc' hjok' hjmut' hpb hq hx
  | .inc x n chk k =>
    intro _ _ _ _ _ _ jpsOk _ rf _ _ sm ρP _ _ _ jumps hcc hwf hpr hrc hcl hpo hno hpcb hsth
      hhih hep hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    have hnd0 := (rcInvWith_iff.mp hrc).2.1
    obtain ⟨v0, hgx0, hvl0, hcc0⟩ := checkCode_inc_ctx hcc
    refine inc_step_ho hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hres ?_
    intro rf' σ' rcr' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, rfl, hctx_rel⟩
    dsimp only at hctx_rel
    have hjmut' : ∀ e ∈ jpsOk,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true :=
      fun e he => by simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e he
    rcases hctx_rel with ⟨v, hgx, hskip, hctx_eq⟩ | ⟨v, hgx, hnskip, hput⟩
    · rw [hgx0] at hgx; cases hgx
      have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx k = .ok jumps := by
        simpa [hskip] using hcc0
      exact perceus_code_sim_ho hmwf hcompat k (hctx_eq ▸ hcc') hwf' hpr' hrc' hcl' hpo' hno'
        hpcb' hsth' hhih' hep' (hctx_eq ▸ hsbv) (hctx_eq ▸ hsbp) (hctx_eq ▸ hex) hsmwf
        (hctx_eq ▸ hsh) hres' (hctx_eq ▸ hjsc)
        (jpsOkWith_ctx_step hjok (hctx_eq ▸ ⟨fun _ => ⟨rfl, id⟩, fun _ h => h⟩) (fun _ h => h))
        hjmut' hpb hq hx
    · rw [hgx0] at hgx; cases hgx
      have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
        simpa [hnskip, hput] using hcc0
      have hv_mem := (RcCtx.get?_mem hgx0).1
      have hsbv' : SharedBoolVars ctx' :=
        hput ▸ sharedBoolVars_put_eq_noRc hnd0 hsbv hv_mem rfl rfl
      have hsbp' : SharedBoolPreds ctx' :=
        hput ▸ sharedBoolPreds_put_eq_noRc hnd0 hsbp hv_mem rfl rfl
      have hex' : ExclCtorHeap (RcFrame.mk ctx' rf.envP rf.envH rf.extH ghostH') :=
        hput ▸ exclCtorHeap_put_exclFalse hnd0 hex rfl
      have hsh' : ShadowOk sm ctx' ρP rf.envP :=
        hput ▸ shadowOk_put_live hnd0 hsh hv_mem rfl (fun _ => hvl0)
      have hjsc' : JpsScopeIn (jpsOk.map JpEntry.info) ctx' := hput ▸ jpsScopeIn_put hnd0 hjsc
      have hctx_props :
          (∀ z, Option.map RcVar.ty (ctx'.get? z) = Option.map RcVar.ty (rf.ctx.get? z) ∧
            (Option.map RcVar.isLive (ctx'.get? z) = some true →
              Option.map RcVar.isLive (rf.ctx.get? z) = some true)) ∧
          (∀ p, p ∈ ctx'.sharedPreds → p ∈ rf.ctx.sharedPreds) := by
        refine ⟨fun z => ?_, fun p hp => by rw [hput] at hp; simpa [RcCtx.put] using hp⟩
        rw [hput]
        by_cases hzx : z = v0.id
        · rw [hzx, get?_put_self rf.ctx hnd0 _, rcCtx_get?_of_mem hnd0 hv_mem]
          exact ⟨rfl, fun _ => by simp [hvl0]⟩
        · have hne := get?_put_ne rf.ctx hnd0
            (v := { v0 with owned := v0.owned + n, excl := false }) hzx
          exact ⟨by rw [hne], by rw [hne]; exact id⟩
      exact perceus_code_sim_ho hmwf hcompat k hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth'
        hhih' hep' hsbv' hsbp' hex' hsmwf hsh' hres' hjsc'
        (jpsOkWith_ctx_step hjok hctx_props fun _ h => h) hjmut' hpb hq hx
  | .dec x n chk k =>
    intro _ _ _ _ _ _ jpsOk _ rf _ _ _ _ _ _ _ jumps hcc hwf hpr hrc hcl hpo hno hpcb hsth
      hhih hep hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    have hnd0 := (rcInvWith_iff.mp hrc).2.1
    dsimp only [checkCode] at hcc
    obtain ⟨ctx0, hcons0, hcc0⟩ := except_bind_ok hcc
    refine dec_step_ho hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres ?_
    intro rf' σ' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex'
      hsmwf' hsh' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, rfl, hcons⟩
    dsimp only at hcons
    have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
      rw [hcons0] at hcons; cases hcons; exact hcc0
    have hjsc' := jpsScopeIn_consumeVar hnd0 hcons hjsc
    have hcp := consumeVar_ctx_props hnd0 hcons
    have hjok' := jpsOkWith_ctx_step (ghostH' := ghostH') hjok ⟨hcp.1, hcp.2.1⟩ (fun _ h => h)
    have hjmut' : ∀ e ∈ jpsOk,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true :=
      fun e he => by simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e he
    exact perceus_code_sim_ho hmwf hcompat k hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih'
      hep' hsbv' hsbp' hex' hsmwf' hsh' hres' hjsc' hjok' hjmut' hpb hq hx
  | .del x k =>
    intro _ _ _ _ _ _ jpsOk _ rf _ _ sm _ _ _ _ jumps hcc hwf hpr hrc hcl hpo hno hpcb hsth
      hhih hep hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    have hnd0 := (rcInvWith_iff.mp hrc).2.1
    dsimp only [checkCode] at hcc
    obtain ⟨_, hchk, hrest⟩ := except_bind_ok hcc
    obtain ⟨ctx0, hcons0, hcc0⟩ := except_bind_ok hrest
    refine del_step_ho hwf hchk hpr hrc hcl hpo hno hpcb hsth hhih hep hres ?_
    intro rf' σ' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, rfl, hcons⟩
    dsimp only at hcons
    have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
      rw [hcons0] at hcons; cases hcons; exact hcc0
    have hsbv' := sharedBoolVars_consumeVar hnd0 hsbv hcons
    have hsbp' := sharedBoolPreds_consumeVar hnd0 hsbp hcons
    have hex' := exclCtorHeap_consumeVar hnd0 hcl hcons hex
    have hsmwf' : ShadowSmWf (sm.filter (·.1 != x)) := shadowSmWf_filter_ne hsmwf
    have hsh' := shadowOk_filter_del hnd0 hcl hchk hcons hsh
    have hjsc' := jpsScopeIn_consumeVar hnd0 hcons hjsc
    have hcp := consumeVar_ctx_props hnd0 hcons
    have hjok' := jpsOkWith_ctx_step (ghostH' := ghostH') hjok ⟨hcp.1, hcp.2.1⟩ (fun _ h => h)
    have hjmut' : ∀ e ∈ jpsOk,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true :=
      fun e he => by simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e he
    exact perceus_code_sim_ho hmwf hcompat k hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih'
      hep' hsbv' hsbp' hex' hsmwf' hsh' hres' hjsc' hjok' hjmut' hpb hq hx
  | .oset x i y k =>
    intro _ _ _ _ _ _ jpsOk _ rf _ _ _ _ _ _ _ jumps hcc hwf hpr hrc hcl hpo hno hpcb hsth
      hhih hep hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    have hnd0 := (rcInvWith_iff.mp hrc).2.1
    dsimp only [checkCode] at hcc
    obtain ⟨_, hchk, hrest⟩ := except_bind_ok hcc
    obtain ⟨ctx1, hcons1, hcc1⟩ := except_bind_ok hrest
    refine oset_step_ho hwf hchk hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hex hsmwf hsh hres ?_
    intro rf' σ' ρP' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hex'
      hsmwf' hsh' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨henvH, hrho_eq, rfl, hcons⟩
    dsimp only at henvH hcons
    have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
      rw [hcons1] at hcons; cases hcons; exact hcc1
    have hsbp' := consumeArg_sharedBoolPreds hnd0 hsbp hcons
    have hjsc' := jpsScopeIn_consumeArg hnd0 hcons hjsc
    have hjok' := jpsOkWith_mut_step_sameEnvH (ghostH' := ghostH') hjok
      (consumeArg_ctx_props hnd0 hcl hcons) henvH
      (fun z hz => ⟨(hrho_eq z hz).2, (hrho_eq z hz).1⟩) (fun _ h => h)
    have hmap_info :
        (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map JpEntry.info =
          jpsOk.map JpEntry.info := by simp [List.map_map, Function.comp_def]
    have hjmut' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := fun e he => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0
    have hpb' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        ∀ pvs, e.PBody pvs := fun e he pvs => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hpb e0 he0 pvs
    exact perceus_code_sim_ho hmwf hcompat k (hmap_info ▸ hcc') (hmap_info ▸ hwf')
      (hmap_info ▸ hpr') hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex'
      hsmwf' hsh' hres' (hmap_info ▸ hjsc') hjok' hjmut' hpb' hq hx
  | .uset x i y k =>
    intro _ _ _ _ _ _ jpsOk _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hrc hcl hpo hno hpcb hsth
      hhih hep hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    obtain ⟨hchk, hclv, hcc1⟩ := checkCode_uset_unwrap hcc
    refine uset_step_ho hwf hchk hclv hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hex hsmwf hsh
      hres ?_
    intro rf' σ' ρP' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hex'
      hsmwf' hsh' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, henvH, hrho_eq⟩
    dsimp only at henvH
    have hjok' := jpsOkWith_mut_step_sameEnvH (ghostH' := ghostH') hjok
      ⟨fun _ => ⟨rfl, id⟩, fun _ h => h⟩ henvH
      (fun z hz => ⟨(hrho_eq z hz).2, (hrho_eq z hz).1⟩) (fun _ h => h)
    have hmap_info :
        (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map JpEntry.info =
          jpsOk.map JpEntry.info := by simp [List.map_map, Function.comp_def]
    have hjmut' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := fun e he => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0
    have hpb' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        ∀ pvs, e.PBody pvs := fun e he pvs => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hpb e0 he0 pvs
    exact perceus_code_sim_ho hmwf hcompat k (hmap_info ▸ hcc1) (hmap_info ▸ hwf')
      (hmap_info ▸ hpr') hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp hex'
      hsmwf' hsh' hres' (hmap_info ▸ hjsc) hjok' hjmut' hpb' hq hx
  | .sset x n off y ty k =>
    intro _ _ _ _ _ _ jpsOk _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hrc hcl hpo hno hpcb hsth
      hhih hep hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    obtain ⟨hchk, hclv, hcc1⟩ := checkCode_sset_unwrap hcc
    refine sset_step_ho hwf hchk hclv hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hex hsmwf hsh
      hres ?_
    intro rf' σ' ρP' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hex'
      hsmwf' hsh' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, henvH, hrho_eq⟩
    dsimp only at henvH
    have hjok' := jpsOkWith_mut_step_sameEnvH (ghostH' := ghostH') hjok
      ⟨fun _ => ⟨rfl, id⟩, fun _ h => h⟩ henvH
      (fun z hz => ⟨(hrho_eq z hz).2, (hrho_eq z hz).1⟩) (fun _ h => h)
    have hmap_info :
        (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map JpEntry.info =
          jpsOk.map JpEntry.info := by simp [List.map_map, Function.comp_def]
    have hjmut' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := fun e he => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0
    have hpb' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        ∀ pvs, e.PBody pvs := fun e he pvs => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hpb e0 he0 pvs
    exact perceus_code_sim_ho hmwf hcompat k (hmap_info ▸ hcc1) (hmap_info ▸ hwf')
      (hmap_info ▸ hpr') hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp hex'
      hsmwf' hsh' hres' (hmap_info ▸ hjsc) hjok' hjmut' hpb' hq hx
  | .setTag x cidx k =>
    intro _ _ _ _ _ _ jpsOk _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hrc hcl hpo hno hpcb hsth
      hhih hep hsbv hsbp hex hsmwf hsh hres hjsc hjok hjmut hpb hq hx
    obtain ⟨hchk, hcc1⟩ := checkCode_setTag_unwrap hcc
    refine setTag_step_ho hwf hchk hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hex hsmwf hsh
      hres ?_
    intro rf' σ' ρP' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hex'
      hsmwf' hsh' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, henvH, hrho_eq⟩
    dsimp only at henvH
    have hjok' := jpsOkWith_mut_step_sameEnvH (ghostH' := ghostH') hjok
      ⟨fun _ => ⟨rfl, id⟩, fun _ h => h⟩ henvH
      (fun z hz => ⟨(hrho_eq z hz).2, (hrho_eq z hz).1⟩) (fun _ h => h)
    have hmap_info :
        (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map JpEntry.info =
          jpsOk.map JpEntry.info := by simp [List.map_map, Function.comp_def]
    have hjmut' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := fun e he => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0
    have hpb' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        ∀ pvs, e.PBody pvs := fun e he pvs => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hpb e0 he0 pvs
    exact perceus_code_sim_ho hmwf hcompat k (hmap_info ▸ hcc1) (hmap_info ▸ hwf')
      (hmap_info ▸ hpr') hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp hex'
      hsmwf' hsh' hres' (hmap_info ▸ hjsc) hjok' hjmut' hpb' hq hx
termination_by c => sizeOf c
decreasing_by all_goals (simp; try (first | exact hlt_b | omega))
/-- Prove Tier-H `HWp` for one declaration `d ∈ m.decls` from `PRWpHo` and entry `RcInvWith`. -/
theorem perceus_decl_ok_res_ho {m : LcModule} {Δr : PResEnv} {Δh : HEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true)
    (hcompat : PRCallCompatHo m (modCloTab m) Δr Δh)
    {d : LcDecl} (hd : d ∈ m.decls) {rt0 rt : BitVec 64} {pvs : List PVal} {as : List Word}
    {extH ghostH : List (BitVec 64)} {σ : HState} {rem wr rcr : Nat}
    {Pr : PResPost} {Er : PResXPost} {Q : HPost} {X : HXPost}
    (h_len : pvs.length = d.params.length) (h_match : paramsMatch d.params as)
    (h_rc : RcInvWith (modCloTab m) rt0 (entryRcFrame d pvs as extH ghostH) σ)
    (h_hih : HandlesInHeap (extH ++ ghostH) σ.objs)
    (h_res : ResStateInv σ rem wr rcr) (h_inv : HInv rt σ)
    (h_pr : PRWpHo m (mkRcModEnv m) (modCloTab m) d.retTy Δr []
      (RcCtx.mk [] [] |>.bindParams d.params) PResJEnv.empty
      (PValEnv.empty.bindAll d.params pvs) rem wr rcr Pr Er d.body) (hq : ∀ r rw σ' rem' wr' rcr',
      Pr r rem' wr' rcr' → HeapClean rt0 σ' → ResStateInv σ' rem' wr' rcr' →
      ValRepWith (modCloTab m) d.retTy r rw σ'.objs →
      (¬d.retTy.isScalar = true → ¬d.retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
      HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
      CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' → Q rw σ')
    (hx : ∀ c rem' wr' rcr' σ', Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ') :
    HWp Δh rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ := by
  have _ := h_len
  obtain ⟨_, _, _, hmod⟩ := perceusHoModWf_facts hmwf
  have hd_f := hmod d hd
  have hmwf' : ∀ d0 ∈ m.decls,
      !isPrimName d0.name = true ∧ (d0.params.map LcParam.id).Nodup :=
    fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.2.1⟩
  obtain ⟨jumps, hcc⟩ := rcCheck_decl_checkCode hrc hd
  let rf0 := entryRcFrame d pvs as extH ghostH
  have hrc' : RcInvWith (modCloTab m) rt rf0 σ := rcInvWith_swap_rt h_rc h_inv
  have hrc'_iff := rcInvWith_iff.mp hrc'
  have hclean0 := entryRcFrame_clean d
  have hsbv0 : SharedBoolVars rf0.ctx := fun p hp => by
    simp only [rf0, entryRcFrame, bindParams_sharedPreds] at hp; cases hp
  exact perceus_code_sim_ho hmwf' hcompat d.body (rf0 := rf0) (rf := rf0) (σ0 := σ) (σ := σ)
    (sm := []) (jpsOk := []) hcc hd_f.2.2.2 h_pr hrc' hclean0.1
    (parentsOwned_entry d.params hd_f.2.2.1) (noRcCorrect_init d.params)
    (parentChildBacked_init d pvs as extH ghostH)
    (sharedTargetsHeap_init d.params rf0.envP rf0.envH extH ghostH) h_hih
    (entryPres_refl rf0 σ hrc'_iff.1.1.2.1 hrc'_iff.1.2) hsbv0 (sharedBoolPreds_init d.params)
    (exclCtorHeap_init d.params rf0.envP rf0.envH extH ghostH) List.nodup_nil
    (fun _ _ _ => rfl) h_res ⟨List.nodup_nil, fun _ h => nomatch h⟩
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun hPr hc' hres' hvr hno hsnd hep' =>
      hq _ _ _ _ _ _ hPr (heapClean_swap_rt hc' (rcInvWith_iff.mp h_rc).1.1.1.2.1) hres' hvr hno
        (handlesRcSound_shrink (fun a => by
          simp only [List.count_append, hep'.2.2.1]
          exact Nat.add_le_add_left (hep'.2.2.2.2 a) _) hsnd)
        (entryPres_to_callPreserve hd_f.2.2.1 h_match hep'))
    (fun hEr => hx _ _ _ _ _ hEr)
theorem prCallCompatHo_of_hOfPRHo {m : LcModule} {Δr : PResEnv} :
    PRCallCompatHo m (modCloTab m) Δr (hOfPRHo m Δr) := by
  refine ⟨?_, fun f as σ Q X h => Or.inr (Or.inl ⟨f, rfl, h⟩),
    fun n as σ Q X h => Or.inr (Or.inr ⟨n, rfl, h⟩)⟩
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hΔr
  let Ph : HPost := fun rw σ' =>
    CallPostOkHo (modCloTab m) rt d (calleeRf.extH ++ calleeRf.ghostH)
      (nonScalarWords d.params ws) σ σ' rw P
  let Eh : HXPost := fun c σ' => CallExcOk rt σ' c E
  refine ⟨Ph, Eh, Or.inl ?_, fun _ _ h => h, fun _ _ h => h⟩
  exact ⟨rt, d, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, P, E,
    hd, rfl, hrf ▸ hrc, hhih, hres, hpvs, hΔr,
    fun r rw σ' rem' wr' rcr' hP hc' hres' hvr hno hsnd hcpres =>
      ⟨r, rem', wr', rcr', hP, hc', hvr, hno, List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
    fun c rem' wr' rcr' _ hE => ⟨c, rem', wr', rcr', hE, rfl⟩⟩
theorem prCallCompatHo_of_hOfPRHoIdx {m : LcModule} {Δr : Nat → PResEnv} (k' : Nat) :
    PRCallCompatHo m (modCloTab m) (match k' with | 0 => PResEnv.bot | k'' + 1 => Δr k'')
      (hOfPRHoIdx m Δr k') := by
  refine ⟨?_, fun f as σ Q X h => Or.inr (Or.inl ⟨f, rfl, h⟩),
    fun n as σ Q X h => Or.inr (Or.inr ⟨n, rfl, h⟩)⟩
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hΔr
  cases k' with
  | zero => exact False.elim hΔr
  | succ k'' =>
    let Ph : HPost := fun rw σ' =>
      CallPostOkHo (modCloTab m) rt d (calleeRf.extH ++ calleeRf.ghostH)
        (nonScalarWords d.params ws) σ σ' rw P
    let Eh : HXPost := fun c σ' => CallExcOk rt σ' c E
    refine ⟨Ph, Eh, Or.inl ?_, fun _ _ h => h, fun _ _ h => h⟩
    exact ⟨rt, d, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, P, E,
      hd, rfl, hrf ▸ hrc, hhih, hres, hpvs, hΔr,
      fun r rw σ' rem' wr' rcr' hP hc' hres' hvr hno hsnd hcpres =>
        ⟨r, rem', wr', rcr', hP, hc', hvr, hno, List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
      fun c rem' wr' rcr' _ hE => ⟨c, rem', wr', rcr', hE, rfl⟩⟩
/-- Higher-order resource-aware Perceus soundness for acyclic / fixed-contract modules. -/
theorem perceus_sound_res_ho {m : LcModule} {Δr : PResEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true) (hpres : PResOkHo Δr m) :
    HModuleOk (hOfPRHo m Δr) m := by
  unfold HModuleOk
  intro d hd rt as σ Q X hinv hmatch hspec
  obtain ⟨hnd, _, _, hmod⟩ := perceusHoModWf_facts hmwf
  have hnotRes := not_isReservedHoSym_ne (hmod d hd).2.1
  rcases hspec with hdecl | ⟨f, hbad, _⟩ | ⟨n, hbad, _⟩
  · obtain ⟨rt0, d', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er,
      hd', hnm, hrc0, hhih, hres, hlen, hdr, hq, hx⟩ := hdecl
    obtain rfl : d = d' := (mod_decl_unique hnd hd hd' hnm).symm
    have hpr := hpres d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen hdr
    exact perceus_decl_ok_res_ho hrc hmwf prCallCompatHo_of_hOfPRHo hd hlen hmatch hrc0 hhih hres
      hinv hpr hq hx
  · exact False.elim (hnotRes.2 f hbad)
  · exact False.elim (hnotRes.1 n hbad)
/-- Higher-order resource-aware Perceus soundness for measure-indexed / recursive modules. -/
theorem perceus_sound_res_ho_idx {m : LcModule} {Δr : Nat → PResEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true) (hpres : PResOkHoIdx Δr m) :
    HModuleOkIdx (hOfPRHoIdx m Δr) m := by
  unfold HModuleOkIdx
  refine ⟨hOfPRHoIdx_le hpres.1, fun k d hd rt as σ Q X hinv hmatch hspec => ?_⟩
  obtain ⟨hnd, _, _, hmod⟩ := perceusHoModWf_facts hmwf
  have hnotRes := not_isReservedHoSym_ne (hmod d hd).2.1
  rcases hspec with hdecl | ⟨f, hbad, _⟩ | ⟨n, hbad, _⟩
  · cases k with
    | zero => exact False.elim hdecl
    | succ k' =>
      obtain ⟨rt0, d', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er,
        hd', hnm, hrc0, hhih, hres, hlen, hdr, hq, hx⟩ := hdecl
      obtain rfl : d = d' := (mod_decl_unique hnd hd hd' hnm).symm
      have hpr := hpres.2 k' d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen hdr
      exact perceus_decl_ok_res_ho hrc hmwf (prCallCompatHo_of_hOfPRHoIdx k') hd hlen hmatch
        hrc0 hhih hres hinv hpr hq hx
  · exact False.elim (hnotRes.2 f hbad)
  · exact False.elim (hnotRes.1 n hbad)
theorem prCallCompatHo_of_hOfPHo {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hpres : PResOkHo Δr m) :
    PRCallCompatHo m (modCloTab m) (combinedPRes Δp Δr) (hOfPHo m Δp) := by
  refine ⟨?_, fun f as σ Q X h => Or.inr (Or.inl ⟨f, rfl, h⟩),
    fun n as σ Q X h => Or.inr (Or.inr ⟨n, Δr, rfl, hpres, h⟩)⟩
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hcomb
  rcases hcomb with ⟨Qp, Xp, Pr, Er, hdp, hdr, hP, hE⟩
  let Ph : HPost := fun rw σ' =>
    CallPostOkHo (modCloTab m) rt d (calleeRf.extH ++ calleeRf.ghostH)
      (nonScalarWords d.params ws) σ σ' rw P
  let Eh : HXPost := fun c σ' => CallExcOk rt σ' c E
  refine ⟨Ph, Eh, Or.inl ?_, fun _ _ h => h, fun _ _ h => h⟩
  exact ⟨rt, d, Δr, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, Qp, Xp, Pr, Er,
    hd, rfl, hpres, hrf ▸ hrc, hhih, hres, hpvs, hdp, hdr,
    fun r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcpres =>
      ⟨r, rem', wr', rcr', hP r rem' wr' rcr' hqp hpr, hc', hvr, hno,
        List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
    fun c rem' wr' rcr' _ hxp her => ⟨c, rem', wr', rcr', hE c rem' wr' rcr' hxp her, rfl⟩⟩
theorem prCallCompatHo_of_hOfPHoIdx {m : LcModule} {Δp : Nat → PEnv} {Δr : Nat → PResEnv}
    (hpres : PResOkHoIdx Δr m) (k' : Nat) : PRCallCompatHo m (modCloTab m)
      (combinedPRes (match k' with | 0 => PEnv.bot | k'' + 1 => Δp k'')
        (match k' with | 0 => PResEnv.bot | k'' + 1 => Δr k''))
      (hOfPHoIdx m Δp k') := by
  refine ⟨?_, fun f as σ Q X h => Or.inr (Or.inl ⟨f, rfl, h⟩),
    fun n as σ Q X h => Or.inr (Or.inr ⟨n, Δr, rfl, hpres, h⟩)⟩
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hcomb
  rcases hcomb with ⟨Qp, Xp, Pr, Er, hdp, hdr, hP, hE⟩
  cases k' with
  | zero => exact False.elim hdp
  | succ k'' =>
    let Ph : HPost := fun rw σ' =>
      CallPostOkHo (modCloTab m) rt d (calleeRf.extH ++ calleeRf.ghostH)
        (nonScalarWords d.params ws) σ σ' rw P
    let Eh : HXPost := fun c σ' => CallExcOk rt σ' c E
    refine ⟨Ph, Eh, Or.inl ?_, fun _ _ h => h, fun _ _ h => h⟩
    exact ⟨rt, d, Δr, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, Qp, Xp, Pr, Er,
      hd, rfl, hpres, hrf ▸ hrc, hhih, hres, hpvs, hdp, hdr,
      fun r rw σ' rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcpres =>
        ⟨r, rem', wr', rcr', hP r rem' wr' rcr' hqp hpr, hc', hvr, hno,
          List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
      fun c rem' wr' rcr' _ hxp her => ⟨c, rem', wr', rcr', hE c rem' wr' rcr' hxp her, rfl⟩⟩
/-- **Top-level Higher-Order Perceus Soundness (`perceus_sound_ho`)**:
if `m` passes `RcCheck`, `perceusHoModWf`, and pure `PModuleOk Δp m`,
then `m` satisfies Tier-H `HModuleOk (hOfPHo m Δp) m` (supporting `.pap`, `.ap`, and closures). -/
theorem perceus_sound_ho {m : LcModule} {Δp : PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true) (hpure : PModuleOk Δp m) :
    HModuleOk (hOfPHo m Δp) m := by
  unfold HModuleOk
  intro d hd rt as σ Q X hinv hmatch hspec
  obtain ⟨hnd, _, _, hmod⟩ := perceusHoModWf_facts hmwf
  have hnotRes := not_isReservedHoSym_ne (hmod d hd).2.1
  rcases hspec with hdecl | ⟨f, hbad, _⟩ | ⟨n, _, hbad, _⟩
  · obtain ⟨rt0, d', Δr', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
      hd', hnm, hres', hrc0, hhih, hres_s, hlen, hdp, hdr, hq, hx⟩ := hdecl
    obtain rfl : d = d' := (mod_decl_unique hnd hd hd' hnm).symm
    have hmwf' : ∀ d0 ∈ m.decls,
        !isPrimName d0.name = true ∧ (d0.params.map LcParam.id).Nodup :=
      fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.2.1⟩
    obtain ⟨jumps, hcc⟩ := rcCheck_decl_checkCode hrc hd
    have hw := hpure d hd pvs Qp Xp hlen hdp
    have hr := hres' d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen hdr
    have hpr := PWp_PRWpHo_combine hmwf' d.body (Jc := PResJEnv.empty) hcc (hmod d hd).2.2.2
      (fun _ h => nomatch h) hw hr
    exact perceus_decl_ok_res_ho hrc hmwf (prCallCompatHo_of_hOfPHo hres') hd hlen hmatch hrc0
      hhih hres_s hinv hpr
      (fun r rw σ' rem' wr' rcr' ⟨hqp, hpr_ok⟩ => hq r rw σ' rem' wr' rcr' hqp hpr_ok)
      (fun c rem' wr' rcr' σ' ⟨hxp, her⟩ => hx c rem' wr' rcr' σ' hxp her)
  · exact False.elim (hnotRes.2 f hbad)
  · exact False.elim (hnotRes.1 n hbad)
/-- **Top-level Indexed Higher-Order Perceus Soundness (`perceus_sound_ho_idx`)**:
measure-indexed soundness for recursive higher-order modules `PModuleOkIdx Δp m`. -/
theorem perceus_sound_ho_idx {m : LcModule} {Δp : Nat → PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true) (hpure : PModuleOkIdx Δp m) :
    HModuleOkIdx (hOfPHoIdx m Δp) m := by
  unfold HModuleOkIdx
  refine ⟨hOfPHoIdx_le hpure.1, fun k d hd rt as σ Q X hinv hmatch hspec => ?_⟩
  obtain ⟨hnd, _, _, hmod⟩ := perceusHoModWf_facts hmwf
  have hnotRes := not_isReservedHoSym_ne (hmod d hd).2.1
  rcases hspec with hdecl | ⟨f, hbad, _⟩ | ⟨n, _, hbad, _⟩
  · cases k with
    | zero => exact False.elim hdecl
    | succ k' =>
      obtain ⟨rt0, d', Δr', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
        hd', hnm, hres', hrc0, hhih, hres_s, hlen, hdp, hdr, hq, hx⟩ := hdecl
      obtain rfl : d = d' := (mod_decl_unique hnd hd hd' hnm).symm
      have hmwf' : ∀ d0 ∈ m.decls,
          !isPrimName d0.name = true ∧ (d0.params.map LcParam.id).Nodup :=
        fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.2.1⟩
      obtain ⟨jumps, hcc⟩ := rcCheck_decl_checkCode hrc hd
      have hw := hpure.2 k' d hd pvs Qp Xp hlen hdp
      have hr := hres'.2 k' d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen hdr
      have hpr := PWp_PRWpHo_combine hmwf' d.body (Jc := PResJEnv.empty) hcc (hmod d hd).2.2.2
        (fun _ h => nomatch h) hw hr
      exact perceus_decl_ok_res_ho hrc hmwf (prCallCompatHo_of_hOfPHoIdx hres' k') hd hlen hmatch
        hrc0 hhih hres_s hinv hpr
        (fun r rw σ' rem' wr' rcr' ⟨hqp, hpr_ok⟩ => hq r rw σ' rem' wr' rcr' hqp hpr_ok)
        (fun c rem' wr' rcr' σ' ⟨hxp, her⟩ => hx c rem' wr' rcr' σ' hxp her)
  · exact False.elim (hnotRes.2 f hbad)
  · exact False.elim (hnotRes.1 n hbad)
end
end LeanQbe.T.LeanLCNF.Sem
