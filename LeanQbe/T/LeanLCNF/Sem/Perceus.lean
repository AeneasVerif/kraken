module
public import LeanQbe.T.LeanLCNF.Sem.PLemmas
public import LeanQbe.T.LeanLCNF.Sem.PerceusSim
set_option autoImplicit false
namespace LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
private theorem band_l {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true a b).mp h).1
private theorem band_r {a b : Bool} (h : (a && b) = true) : b = true :=
  ((Bool.and_eq_true a b).mp h).2
private theorem handlesRcSound_shrink {h1 h2 : List (BitVec 64)} {objs : List LcnfObj}
    (hle : ∀ a, h2.count a ≤ h1.count a) (hs : HandlesRcSound h1 objs) :
    HandlesRcSound h2 objs :=
  ⟨hs.1, fun q hq hrc => Nat.le_trans (Nat.add_le_add_left (hle q.addr) _) (hs.2 q hq hrc)⟩
private theorem handlesRcSound_entryPres_shrink {retTy rw rf0 rf' σ0 σ'}
    (hep : EntryPres rf0 σ0 rf' σ')
    (hsnd : HandlesRcSound (retHandles retTy rw ++ rf'.extH ++ rf'.ghostH) σ'.objs) :
    HandlesRcSound (retHandles retTy rw ++ rf0.extH ++ rf0.ghostH) σ'.objs :=
  handlesRcSound_shrink (fun a => by
    rw [List.count_append, List.count_append, List.count_append, List.count_append, hep.2.2.1]
    exact Nat.add_le_add_left (hep.2.2.2.2 a) _) hsnd
private theorem perceus_decl_ok_res {m Δr Δh} (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true) (hcompat : PRCallCompat m Δr Δh) {d} (hd : d ∈ m.decls)
    {rt0 rt pvs as extH ghostH σ rem wr rcr Pr Er Q X}
    (_h_len : pvs.length = d.params.length) (h_match : paramsMatch d.params as)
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
  obtain ⟨_, hmod⟩ := perceusModWf_facts hmwf; have hd_f := hmod d hd
  have hmwf' : ∀ d0 ∈ m.decls, !isPrimName d0.name = true ∧ (d0.params.map LcParam.id).Nodup :=
    fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.1⟩
  obtain ⟨jumps, hcc⟩ := rcCheck_decl_checkCode hrc hd
  let rf0 := entryRcFrame d pvs as extH ghostH
  have hrc' : RcInv rt rf0 σ := rcInv_swap_rt h_rc h_inv
  exact perceus_code_sim hmwf' hcompat d.body (rf0 := rf0) (rf := rf0) (σ0 := σ) (σ := σ)
    (sm := []) (jpsOk := []) hcc hd_f.2.2 h_pr
    ⟨⟨⟨hrc', (entryRcFrame_clean d).1, parentsOwned_entry d.params hd_f.2.1,
       noRcCorrect_init d.params, parentChildBacked_init d pvs as extH ghostH,
       sharedTargetsHeap_init d.params rf0.envP rf0.envH extH ghostH, h_hih,
       entryPres_refl rf0 σ hrc'.1.1.2.1 hrc'.1.2⟩,
      sharedBoolPreds_init d.params, exclCtorHeap_init d.params rf0.envP rf0.envH extH ghostH,
      List.nodup_nil, fun _ _ _ => rfl⟩, h_res⟩
    ⟨⟨List.nodup_nil, fun _ h => nomatch h⟩, (fun _ h => nomatch h),
     (fun _ h => nomatch h), fun _ h => nomatch h⟩
    (fun hPr hc' hres' hvr hno hsnd hep' =>
      hq _ _ _ _ _ _ hPr (heapClean_swap_rt hc' h_rc.1.1.1.2.1) hres' hvr hno
        (handlesRcSound_entryPres_shrink hep' hsnd)
        (entryPres_to_callPreserve hd_f.2.1 h_match hep'))
    (fun hEr => hx _ _ _ _ _ hEr)
private theorem prCallCompat_of_hOfPR {m : LcModule} {Δr : PResEnv} :
    PRCallCompat m Δr (hOfPR m Δr) :=
  fun rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hΔr =>
  ⟨fun rw σ' => CallPostOk rt d (calleeRf.extH ++ calleeRf.ghostH)
      (nonScalarWords d.params ws) σ σ' rw P,
   fun c σ' => CallExcOk rt σ' c E,
   ⟨rt, d, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, P, E,
    hd, rfl, hrf ▸ hrc, hhih, hres, hpvs, hΔr,
    fun r _ _ rem' wr' rcr' hP hc' hres' hvr hno hsnd hcpres =>
      ⟨r, rem', wr', rcr', hP, hc', hvr, hno, List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
    fun c rem' wr' rcr' _ hE => ⟨c, rem', wr', rcr', hE, rfl⟩⟩,
   fun _ _ h => h, fun _ _ h => h⟩
private theorem prCallCompat_of_hOfPRIdx {m : LcModule} {Δr : Nat → PResEnv} :
    ∀ (k : Nat), PRCallCompat m (match k with | 0 => PResEnv.bot | k' + 1 => Δr k')
      (match k with | 0 => HEnv.bot | k' + 1 => hOfPRIdx m Δr k')
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
  | _ + 1 => prCallCompat_of_hOfPR
private theorem prCallCompat_of_hOfP {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hpres : PResOk Δr m) : PRCallCompat m (combinedPRes Δp Δr) (hOfP m Δp) := by
  intro rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hcomb
  rcases hcomb with ⟨Qp, Xp, Pr, Er, h⟩
  exact ⟨fun rw σ' => CallPostOk rt d (calleeRf.extH ++ calleeRf.ghostH)
      (nonScalarWords d.params ws) σ σ' rw P,
    fun c σ' => CallExcOk rt σ' c E,
    ⟨rt, d, Δr, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, Qp, Xp, Pr, Er,
     hd, rfl, hpres, hrf ▸ hrc, hhih, hres, hpvs, h.1, h.2.1,
     fun r _ _ rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcpres =>
       ⟨r, rem', wr', rcr', h.2.2.1 r rem' wr' rcr' hqp hpr, hc', hvr, hno,
        List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
     fun c rem' wr' rcr' _ hxp her => ⟨c, rem', wr', rcr', h.2.2.2 c rem' wr' rcr' hxp her, rfl⟩⟩,
    fun _ _ h => h, fun _ _ h => h⟩
private theorem prCallCompat_of_hOfPIdx {m : LcModule} {Δp : Nat → PEnv} {Δr : Nat → PResEnv}
    (hpres : PResOkIdx Δr m) : ∀ (k : Nat), PRCallCompat m
      (combinedPRes (match k with | 0 => PEnv.bot | k' + 1 => Δp k')
        (match k with | 0 => PResEnv.bot | k' + 1 => Δr k'))
      (match k with | 0 => HEnv.bot | k' + 1 => hOfPIdx m Δp k')
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcomb =>
      hcomb.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => False.elim h.1
  | _ + 1 => fun rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hcomb =>
      hcomb.elim fun Qp h => h.elim fun Xp h => h.elim fun Pr h => h.elim fun Er h =>
        ⟨fun rw σ' => CallPostOk rt d (calleeRf.extH ++ calleeRf.ghostH)
            (nonScalarWords d.params ws) σ σ' rw P,
         fun c σ' => CallExcOk rt σ' c E,
         ⟨rt, d, Δr, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, Qp, Xp, Pr, Er,
          hd, rfl, hpres, hrf ▸ hrc, hhih, hres, hpvs, h.1, h.2.1,
          fun r _ _ rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcpres =>
            ⟨r, rem', wr', rcr', h.2.2.1 r rem' wr' rcr' hqp hpr, hc', hvr, hno,
             List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
          fun c rem' wr' rcr' _ hxp her =>
            ⟨c, rem', wr', rcr', h.2.2.2 c rem' wr' rcr' hxp her, rfl⟩⟩,
         fun _ _ h => h, fun _ _ h => h⟩
private theorem perceus_sound_res_core {m Δr_in Δr_cal Δh}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hcompat : PRCallCompat m Δr_cal Δh)
    {d} (hd : d ∈ m.decls)
    (hpres_d : ∀ pvs rem₀ wr₀ rcr₀ Pr Er, pvs.length = d.params.length →
      Δr_in d.name pvs rem₀ wr₀ rcr₀ Pr Er →
      PRWp m (mkRcModEnv m) d.retTy Δr_cal [] (RcCtx.mk [] [] |>.bindParams d.params)
        PResJEnv.empty (PValEnv.empty.bindAll d.params pvs) rem₀ wr₀ rcr₀ Pr Er d.body)
    {rt as σ Q X} (hinv : HInv rt σ) (hmatch : paramsMatch d.params as)
    (hspec : hOfPR m Δr_in d.name as σ Q X) :
    HWp Δh rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ := by
  rcases hspec with ⟨rt0, d', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er, h⟩
  obtain rfl : d = d' := (mod_decl_unique (perceusModWf_facts hmwf).1 hd h.1 h.2.1).symm
  exact perceus_decl_ok_res hrc hmwf hcompat hd h.2.2.2.2.2.1 hmatch h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 hinv (hpres_d pvs rem₀ wr₀ rcr₀ Pr Er h.2.2.2.2.2.1 h.2.2.2.2.2.2.1)
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

/-- Resource-aware Perceus soundness for acyclic / fixed-contract modules. -/
public theorem perceus_sound_res {m : LcModule} {Δr : PResEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpres : PResOk Δr m) :
    HModuleOk (hOfPR m Δr) m :=
  fun d hd _ _ _ _ _ hinv hmatch hspec =>
    perceus_sound_res_core hrc hmwf prCallCompat_of_hOfPR hd (hpres d hd) hinv hmatch hspec

/-- Resource-aware Perceus soundness for measure-indexed / self-tail / recursive modules. -/
public theorem perceus_sound_res_idx {m : LcModule} {Δr : Nat → PResEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpres : PResOkIdx Δr m) :
    HModuleOkIdx (hOfPRIdx m Δr) m :=
  ⟨hOfPRIdx_le hpres.1, fun k d hd _ _ _ _ _ hinv hmatch hspec =>
    perceus_sound_res_core hrc hmwf (prCallCompat_of_hOfPRIdx k) hd (hpres.2 k d hd)
      hinv hmatch hspec⟩

/-- **Top-level Perceus Soundness (`perceus_sound`)**:
if `m` passes `RcCheck`, `perceusModWf`, and pure `PModuleOk Δp m`,
then `m` satisfies Tier-H `HModuleOk (hOfP m Δp) m`. -/
public theorem perceus_sound {m : LcModule} {Δp : PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpure : PModuleOk Δp m) :
    HModuleOk (hOfP m Δp) m := by
  intro d hd rt as σ Q X hinv hmatch hspec
  rcases hspec with ⟨rt0, d', Δr', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er, h⟩
  obtain ⟨hnd, hmod⟩ := perceusModWf_facts hmwf
  obtain rfl : d = d' := (mod_decl_unique hnd hd h.1 h.2.1).symm
  obtain ⟨_, hcc⟩ := rcCheck_decl_checkCode hrc hd
  have hlen := h.2.2.2.2.2.2.1
  have hpr := PWp_PRWp_combine (fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.1⟩)
    d.body (Jc := PResJEnv.empty) hcc (hmod d hd).2.2 (fun _ h0 => nomatch h0)
    (hpure d hd pvs Qp Xp hlen h.2.2.2.2.2.2.2.1)
    (h.2.2.1 d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen h.2.2.2.2.2.2.2.2.1)
  exact perceus_decl_ok_res hrc hmwf (prCallCompat_of_hOfP h.2.2.1) hd hlen hmatch
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 hinv hpr
    (fun r rw σ' rem' wr' rcr' ⟨hqp, hpr_ok⟩ =>
      h.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' hqp hpr_ok)
    (fun c rem' wr' rcr' σ' ⟨hxp, her⟩ => h.2.2.2.2.2.2.2.2.2.2 c rem' wr' rcr' σ' hxp her)

/-- **Top-level Indexed Perceus Soundness (`perceus_sound_idx`)**:
measure-indexed soundness for recursive / self-tail modules `PModuleOkIdx Δp m`. -/
public theorem perceus_sound_idx {m : LcModule} {Δp : Nat → PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusModWf m = true) (hpure : PModuleOkIdx Δp m) :
    HModuleOkIdx (hOfPIdx m Δp) m := by
  refine ⟨hOfPIdx_le hpure.1, fun k d hd rt as σ Q X hinv hmatch hspec => ?_⟩
  rcases hspec with ⟨rt0, d', Δr', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er, h⟩
  obtain ⟨hnd, hmod⟩ := perceusModWf_facts hmwf
  obtain rfl : d = d' := (mod_decl_unique hnd hd h.1 h.2.1).symm
  obtain ⟨_, hcc⟩ := rcCheck_decl_checkCode hrc hd
  have hlen := h.2.2.2.2.2.2.1
  have hpr := PWp_PRWp_combine (fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.1⟩)
    d.body (Jc := PResJEnv.empty) hcc (hmod d hd).2.2 (fun _ h0 => nomatch h0)
    (hpure.2 k d hd pvs Qp Xp hlen h.2.2.2.2.2.2.2.1)
    (h.2.2.1.2 k d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen h.2.2.2.2.2.2.2.2.1)
  exact perceus_decl_ok_res hrc hmwf (prCallCompat_of_hOfPIdx h.2.2.1 k) hd hlen hmatch
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 hinv hpr
    (fun r rw σ' rem' wr' rcr' ⟨hqp, hpr_ok⟩ =>
      h.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' hqp hpr_ok)
    (fun c rem' wr' rcr' σ' ⟨hxp, her⟩ => h.2.2.2.2.2.2.2.2.2.2 c rem' wr' rcr' σ' hxp her)
private theorem bindAllP_getElem :
    ∀ (ps0 : List LcParam) (vs0 : List PVal) (ρ0 : PValEnv) (hlen0 : vs0.length = ps0.length),
      (ps0.map (·.id)).Nodup → ∀ (idx : Nat) (hidx : idx < ps0.length),
      (ρ0.bindAll ps0 vs0) ps0[idx].id = some (vs0[idx]'(hlen0.symm ▸ hidx))
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, hlen0, _, _, _ => nomatch hlen0
  | _ :: tl, _ :: vtl, _, _, hnd0, 0, _ => by
    simp only [List.map_cons, List.nodup_cons] at hnd0; simp only [List.getElem_cons_zero]
    rw [PValEnv.bindAll.eq_1,
      bindAllP_of_not_mem tl _ vtl (fun q hq heq => hnd0.1 (List.mem_map.mpr ⟨q, hq, heq⟩))]
    simp [PValEnv.set]
  | _ :: tl, _ :: vtl, _, hlen0, hnd0, idx' + 1, hidx => by
    simp only [List.map_cons, List.nodup_cons] at hnd0
    simp only [List.getElem_cons_succ]; rw [PValEnv.bindAll.eq_1]
    exact bindAllP_getElem tl vtl _ (Nat.succ.inj hlen0) hnd0.2 idx' (Nat.lt_of_succ_lt_succ hidx)
private theorem bindAllH_getElem :
    ∀ (ps0 : List LcParam) (ws0 : List Word) (ρ0 : HValEnv) (hlen0 : ws0.length = ps0.length),
      (ps0.map (·.id)).Nodup → ∀ (idx : Nat) (hidx : idx < ps0.length),
      (ρ0.bindAll ps0 ws0) ps0[idx].id = some (ps0[idx].ty, ws0[idx]'(hlen0.symm ▸ hidx))
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, hlen0, _, _, _ => nomatch hlen0
  | _ :: tl, _ :: wtl, _, _, hnd0, 0, _ => by
    simp only [List.map_cons, List.nodup_cons] at hnd0; simp only [List.getElem_cons_zero]
    rw [HValEnv.bindAll.eq_1,
      bindAllH_of_not_mem tl _ wtl (fun q hq heq => hnd0.1 (List.mem_map.mpr ⟨q, hq, heq⟩))]
    simp [HValEnv.set]
  | _ :: tl, _ :: wtl, _, hlen0, hnd0, idx' + 1, hidx => by
    simp only [List.map_cons, List.nodup_cons] at hnd0
    simp only [List.getElem_cons_succ]; rw [HValEnv.bindAll.eq_1]
    exact bindAllH_getElem tl wtl _ (Nat.succ.inj hlen0) hnd0.2 idx' (Nat.lt_of_succ_lt_succ hidx)
private theorem rcVar_isLive_of_ctxWeakens {u vS : RcVar} (hlu : u.isLive = true)
    (hno : u.noRc = vS.noRc) (hps : u.persistent = vS.persistent)
    (how : u.owned = vS.owned) (hbr : u.borrowed = true → vS.borrowed = true)
    (hrt : vS.resetTok = false → u.resetTok = false) : vS.isLive = true := by
  unfold RcVar.isLive at hlu ⊢
  cases hrtv : vS.resetTok
  · rw [hrt hrtv, Bool.or_false] at hlu; rw [Bool.or_false, ← hno, ← hps, ← how]
    rcases (Bool.or_eq_true _ _).mp hlu with h1 | h4
    · exact (Bool.or_eq_true _ _).mpr (Or.inl h1)
    · exact (Bool.or_eq_true _ _).mpr (Or.inr (hbr h4))
  · rw [Bool.or_true]
private theorem jmp_rcInvWith_param {ct rt rf σ} {e : JpEntry} {as pvs_rf ws i}
    (hrc : RcInvWith ct rt rf σ)
    (hmatch : argsMatchTys rf.ctx as (e.info.params.map (·.ty)) = true)
    (hpvs_rf : rf.envP.evalArgs as = some pvs_rf) (hws : rf.envH.evalArgsOwn as = some ws)
    (hlen3 : as.length = e.info.params.length)
    (hall_live : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧
      v.isLive = true) (hi : i < e.info.params.length) :
    ∃ (hip : i < pvs_rf.length) (hiw : i < ws.length),
      ValRepWith ct e.info.params[i].ty (pvs_rf[i]'hip) (ws[i]'hiw) σ.objs := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hia : i < as.length := hlen3.symm ▸ hi
  have hzip_lt : i < (as.zip (e.info.params.map (·.ty))).length := by
    rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨hia, hi⟩
  have hap : (as[i]'hia, e.info.params[i].ty) ∈ as.zip (e.info.params.map (·.ty)) :=
    List.mem_iff_getElem.mpr ⟨i, hzip_lt, by rw [List.getElem_zip, List.getElem_map]⟩
  have hm_i := List.all_eq_true.mp (band_r hmatch) _ hap
  obtain ⟨hip, hiw, hepw⟩ := evalArgs_getElem_pair hpvs_rf hws hia
  have hep_i := hepw.1; have hew_i := hepw.2
  refine ⟨hip, hiw, ?_⟩
  cases ha_i : as[i]'hia with
  | erased =>
    rw [ha_i] at hep_i hew_i hm_i; dsimp only at hm_i
    dsimp only [PValEnv.evalArg] at hep_i; dsimp only [HValEnv.evalArgOwn] at hew_i
    rw [← Option.some.inj hep_i, ← Option.some.inj hew_i, valRepWith_iff]
    have hns_p : e.info.params[i].ty.isScalar = false := by
      cases hsc : e.info.params[i].ty.isScalar
      · rfl
      · rw [hsc] at hm_i; cases hm_i
    rw [ite_eq_right (by rw [hns_p]; exact Bool.false_ne_true)]
    exact ⟨1#64, rfl, rfl,
      (fun h => by rw [h] at hm_i; cases hm_i), (fun h => by rw [h] at hm_i; cases hm_i)⟩
  | var z =>
    rw [ha_i] at hep_i hew_i hm_i
    rcases hall_live (.var z) (ha_i ▸ List.getElem_mem hia) with h0 | ⟨_, vz, hvz⟩
    · cases h0
    · cases hvz.1
      have hgz := hvz.2.1
      obtain ⟨pvz, wz, hz⟩ :=
        (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz (RcCtx.get?_mem hgz).1)) hvz.2.2
      have hPz := hz.1; have hHz := hz.2.1
      rw [(RcCtx.get?_mem hgz).2] at hPz hHz
      dsimp only [PValEnv.evalArg] at hep_i; rw [hPz] at hep_i
      dsimp only [HValEnv.evalArgOwn] at hew_i; rw [hHz] at hew_i
      rw [← Option.some.inj hep_i, ← Option.some.inj hew_i]
      dsimp only at hm_i; rw [hgz] at hm_i
      have hm1 := band_l hm_i; have hm2 := band_l hm1; have hm3 := band_l hm2
      exact valRepWith_cast hz.2.2.1 (beq_iff_eq.mp (band_l hm3)) (beq_iff_eq.mp (band_r hm3))
        (fun h => beq_iff_eq.mp (of_decide_eq_true (band_r hm2) (beq_iff_eq.mpr h)))
        (fun h => beq_iff_eq.mp (of_decide_eq_true (band_r hm1) (beq_iff_eq.mpr h)))
private theorem jmp_rcInvWith_body {ct rt rf σ ctx1 e ρP as pvs_rf ws}
    (hrc : RcInvWith ct rt rf σ)
    (ha1 : rf.ctx.applyArgs as (e.info.params.map (·.borrow)) = .ok ctx1)
    (hmatch : argsMatchTys rf.ctx as (e.info.params.map (·.ty)) = true)
    (hw_base : CtxWeakens e.baseCtx (ctx1.restrict e.info.scopeIds))
    (hndP : (e.info.params.map (·.id)).Nodup) (hsB : CtxStaticInv e.baseCtx)
    (hagreeB : StaticAgree (baseCtxLiveIds e.baseCtx) e.ctxJp e.baseCtx)
    (hlive : JpEntryLiveAgree e rf ρP)
    (hnoMut : ∀ id ∈ baseCtxLiveIds e.baseCtx, id ∉ e.mutVars)
    (hpvs_rf : rf.envP.evalArgs as = some pvs_rf) (hws : rf.envH.evalArgsOwn as = some ws)
    (hlen_p : pvs_rf.length = e.info.params.length) (hlen2 : ws.length = e.info.params.length)
    (hlen3 : as.length = e.info.params.length)
    (hall_live : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧
      v.isLive = true)
    (hinvB_e : RcInv rt (eraseCloFrame {
      ctx := e.baseCtx.bindParams e.info.params, envP := e.envPJp.bindAll e.info.params pvs_rf,
      envH := e.envHJp.bindAll e.info.params ws, extH := e.extH, ghostH := rf.ghostH })
      (eraseCloState σ)) :
    RcInvWith ct rt {
      ctx := e.baseCtx.bindParams e.info.params, envP := e.envPJp.bindAll e.info.params pvs_rf,
      envH := e.envHJp.bindAll e.info.params ws, extH := e.extH, ghostH := rf.ghostH } σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  refine rcInvWith_of_rcInv_erased hrc_iff.1 hinvB_e fun u hu hlu => ?_
  rcases bindParams_mem_cases hsB.1 hndP hu with ⟨hu_base, hnotP⟩ | ⟨p, hp_mem, huid, huty⟩
  · have hid_live : u.id ∈ baseCtxLiveIds e.baseCtx :=
      List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu_base, hlu⟩, rfl⟩
    obtain ⟨vS, hvS⟩ := hw_base.2.2.1 u hu_base
    have hvS_live : vS.isLive = true := rcVar_isLive_of_ctxWeakens hlu
      hvS.2.2.2.2.1 hvS.2.2.2.2.2.1 hvS.2.2.2.2.2.2.1
      (fun h => (hvS.2.2.2.2.2.2.2.1 h).1) hvS.2.2.2.2.2.2.2.2.2
    have hgv1 := rcCtx_get?_of_mem (applyArgs_nodup hrc_iff.2.1 ha1) (restrict_mem_iff.mp hvS.1).1
    have hl_rf := ((applyArgs_ctx_props hrc_iff.2.1 ha1).1 u.id).2
      (by rw [hvS.2.1, hgv1]; exact congrArg some hvS_live)
    have hlv := hlive.1 u.id hid_live (hnoMut u.id hid_live) hl_rf
    have hguB := rcCtx_get?_of_mem hsB.1 hu_base
    have hty_jp_B := (hagreeB.1 u.id hid_live (by rw [hguB]; exact congrArg some hlu)).2
    cases hgrf : rf.ctx.get? u.id with
    | none => rw [hgrf] at hl_rf; cases hl_rf
    | some urf =>
      rw [hgrf] at hl_rf; have hvl_rf : urf.isLive = true := Option.some.inj hl_rf
      have hty_eq : u.ty = urf.ty := Option.some.inj (by
        have h0 := hlv.2.2.2.1.trans hty_jp_B; rw [hgrf, hguB] at h0; exact h0.symm)
      obtain ⟨pu, wu, hu0⟩ :=
        (varInvWith_iff.mp (hrc_iff.2.2.2.1 urf (RcCtx.get?_mem hgrf).1)) hvl_rf
      have hPu := hu0.1; have hHu := hu0.2.1
      rw [(RcCtx.get?_mem hgrf).2] at hPu hHu
      exact ⟨pu, wu,
        by dsimp only; rw [bindAllP_of_not_mem _ _ _ hnotP, ← hlv.1]; exact hPu,
        by dsimp only; rw [bindAllH_of_not_mem _ _ _ hnotP, ← hlv.2.1, hty_eq]; exact hHu,
        hty_eq ▸ hu0.2.2.1⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_mem
    have huty' : u.ty = e.info.params[i].ty := by rw [huty]; split <;> rfl
    obtain ⟨hip, hiw, hvr⟩ := jmp_rcInvWith_param hrc hmatch hpvs_rf hws hlen3 hall_live hi
    exact ⟨pvs_rf[i]'hip, ws[i]'hiw,
      by dsimp only; rw [huid]; exact bindAllP_getElem _ _ _ hlen_p hndP i hi,
      by dsimp only; rw [huid, huty']; exact bindAllH_getElem _ _ _ hlen2 hndP i hi,
      huty'.symm ▸ hvr⟩
private theorem jmp_step_ho {m retTy Δr Δh rt Jp Jh Q Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr
    j as jumps}
    (hchk : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx (.jmp j as) = .ok jumps)
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
      (.jmp j as) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP
      rem wr rcr Q Xp (.jmp j as))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hjp : JpHoCtxInv (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf ρP jumps (.jmp j as)) :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.jmp j as) σ := by
  have hrc_iff := rcInvWith_iff.mp hinv.rcInv
  have her := hinv.erased
  have hinv_e := her.inv.rcInv
  dsimp only [checkCode] at hchk
  cases hfd : (jpsOk.map JpEntry.info).find? (fun x => x.id == j) with
  | none => rw [hfd] at hchk; cases hchk
  | some info =>
    rw [hfd] at hchk
    obtain ⟨ctx1, ha1, hrest⟩ := except_bind_ok hchk
    obtain ⟨⟨⟩, hleaks, hjumps⟩ := except_bind_ok hrest
    dsimp only [Pure.pure, Except.pure] at hjumps; cases hjumps
    obtain ⟨e, he_mem, rfl, heid⟩ := jpsOk_find?_mem hfd
    have hok_all := hjp.ok e he_mem
    have hok := hok_all.1; have hlive := hok_all.2.1
    have hw_base : CtxWeakens e.baseCtx (ctx1.restrict e.info.scopeIds) :=
      hok_all.2.2 (j, ctx1.restrict e.info.scopeIds) (List.mem_singleton.mpr rfl) heid.symm
    have hwf_fo : perceusCodeWf (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
        (.jmp j as) = true := hwf
    dsimp only [perceusCodeWf] at hwf_fo
    rw [hfd] at hwf_fo; dsimp only at hwf_fo; rw [ha1] at hwf_fo; dsimp only at hwf_fo
    have harg_sc := band_l hwf_fo
    have hmatch := band_l (band_l (band_r hwf_fo))
    have hnoSh := band_r (band_l (band_r hwf_fo))
    have hbext := band_r (band_r hwf_fo)
    have hall_live := applyArgs_var_live hinv_e.2.1 hinv.clean ha1
    obtain ⟨pvs_rf, hpvs_f⟩ := evalArgs_some_live hall_live fun v hv hvl => by
      obtain ⟨pv, _, hp⟩ := (varInvWith_iff.mp (hrc_iff.2.2.2.1 v hv)) hvl
      exact ⟨pv, hp.1⟩
    obtain ⟨ws, hws_f⟩ := evalArgsOwn_some hinv_e hall_live
    have hpvs_eq : ρP.evalArgs as = rf.envP.evalArgs as :=
      evalArgs_of_shadowOk hinv.shadow harg_sc hall_live
    dsimp only [PRWpHo] at hpr; rw [hpvs_eq, hpvs_f.1] at hpr
    have hke := hok.2.2.2.2.2.2.2 pvs_rf rem wr rcr (heid ▸ hpr) (hjp.pbody e he_mem pvs_rf)
    have hlen3 : as.length = e.info.params.length := hpvs_f.2.symm.trans hke.1
    have hlen2 : ws.length = e.info.params.length := hws_f.2.trans hlen3
    have hpvs_rf_e : (eraseCloFrame rf).envP.evalArgs as = some (pvs_rf.map eraseCloPVal) := by
      change (eraseCloEnvP rf.envP).evalArgs as = _; rw [eraseCloEnvP_evalArgs, hpvs_f.1]; rfl
    have hpm : paramsMatch e.info.params ws :=
      paramsMatch_of_argsMatchTys hinv_e e.info.params as (pvs_rf.map eraseCloPVal) ws
        hmatch hpvs_rf_e hws_f.1 hall_live
    have hnoMut : ∀ id ∈ baseCtxLiveIds e.baseCtx, id ∉ e.mutVars := by
      have hj0 := hjp.noMut e he_mem
      dsimp only [jpLiveNoMut] at hj0
      rw [heid, beq_self_eq_true, ite_eq_left rfl] at hj0
      intro id hid hin
      have h1 : e.mutVars.any (baseCtxLiveIds e.baseCtx).contains = true :=
        List.any_eq_true.mpr ⟨id, hin, List.contains_iff_mem.mpr hid⟩
      rw [h1] at hj0; cases hj0
    let e_er : JpEntry := { e with envPJp := eraseCloEnvP e.envPJp }
    have hok_er : JpEntryOk rt (eraseCloFrame rf) (eraseCloState σ)
        PResJEnv.empty (fun _ _ _ => True) e_er :=
      ⟨hok.1, hok.2.1.trans hinv.epres.2.2.1.symm, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1,
       hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, fun _ _ _ _ hf => False.elim hf⟩
    have hlive_er : JpEntryLiveAgree e_er (eraseCloFrame rf) (eraseCloEnvP ρP) :=
      ⟨fun id hid hnot hl =>
        let h := hlive.1 id hid hnot hl
        ⟨congrArg (Option.map eraseCloPVal) h.1, h.2.1,
         congrArg (Option.map eraseCloPVal) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
       fun p hp h1 hnot => hlive.2 p hp h1 hnot⟩
    have hbp := jmp_bindParams_invs her.inv.rcInv her.inv.clean her.inv.po her.inv.norc
      her.inv.pcb her.inv.sth her.inv.hih her.inv.epres her.inv.sbv her.inv.sbp her.inv.excl
      hok_er hlive_er ha1 hleaks hmatch hnoSh hbext hw_base hnoMut
      hpvs_rf_e hws_f.1 ((List.length_map (f := eraseCloPVal)).trans hke.1) hlen2 hlen3 hall_live
    let rfB : RcFrame := {
      ctx := e.baseCtx.bindParams e.info.params, envP := e.envPJp.bindAll e.info.params pvs_rf,
      envH := e.envHJp.bindAll e.info.params ws, extH := e.extH, ghostH := rf.ghostH }
    have her_rfB : eraseCloFrame rfB = {
        ctx := e.baseCtx.bindParams e.info.params,
        envP := e_er.envPJp.bindAll e.info.params (pvs_rf.map eraseCloPVal),
        envH := e.envHJp.bindAll e.info.params ws, extH := e.extH, ghostH := rf.ghostH } := by
      dsimp only [rfB, e_er, eraseCloFrame]; rw [eraseCloEnvP_bindAll]
    have hinvB : RcInvWith (modCloTab m) rt rfB σ :=
      jmp_rcInvWith_body hinv.rcInv ha1 hmatch hw_base hok.2.2.1 hok.2.2.2.2.1
        hok.2.2.2.2.2.2.1 hlive hnoMut hpvs_f.1 hws_f.1 hke.1 hlen2 hlen3 hall_live
        (her_rfB.symm ▸ hbp.1)
    have hepB_step : EntryPres rf σ rfB σ :=
      entryPres_of_erased_mono (entryPres_refl rf σ hrc_iff.1.1.2.1 hrc_iff.1.2)
        (her_rfB.symm ▸ hbp.2.2.2.2.2.2.2.1) hrc_iff.1.1.2.1 (fun _ h => h)
    have hJh := hke.2 ws σ rf.ghostH hpm hinvB hbp.2.1 hbp.2.2.1 hbp.2.2.2.1
      (parentChildBacked_eraseClo_iff.mp (her_rfB.symm ▸ hbp.2.2.2.2.1)) hbp.2.2.2.2.2.1
      (handlesInHeap_eraseCloObj_iff.mp hbp.2.2.2.2.2.2.1)
      (entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hinv.epres hepB_step)
      hbp.2.2.2.2.2.2.2.2.1 hbp.2.2.2.2.2.2.2.2.2.1
      (exclCtorHeap_eraseCloFrame_iff.mp (her_rfB.symm ▸ hbp.2.2.2.2.2.2.2.2.2.2)) hinv.res
    have hws : rf.envH.evalArgsOwn as = some ws := hws_f.1
    dsimp only [HWp]; rw [hws]; exact heid ▸ hJh
private theorem jp_checkCode_body_ok {env retTy jps} {ctx : RcCtx} {j ps body}
    {jumpsK jumps : List (Nat × RcCtx)} {optC : Option RcCtx}
    (hrest : (do
        let baseCtx ← match optC with | some c => pure c | none => pure ctx
        let jumpsBody ← checkCode env retTy jps (baseCtx.bindParams ps) body
        pure (jumpsK.filter (fun p : Nat × RcCtx => p.1 != j) ++ jumpsBody)) = .ok jumps) :
    ∃ jumpsBody, checkCode env retTy jps ((optC.getD ctx).bindParams ps) body = .ok jumpsBody ∧
      jumps = jumpsK.filter (fun p : Nat × RcCtx => p.1 != j) ++ jumpsBody := by
  cases optC <;> (
    obtain ⟨_, hbase, hrest'⟩ := except_bind_ok hrest
    dsimp only [Pure.pure, Except.pure] at hbase; cases hbase
    obtain ⟨jb, hB, hp⟩ := except_bind_ok hrest'
    dsimp only [Pure.pure, Except.pure] at hp; exact ⟨jb, hB, (Except.ok.inj hp).symm⟩)
private theorem jp_shadow_body {sm ctx baseCtx ps pvs ρP envP}
    (hsB : CtxStaticInv baseCtx) (hndP : (ps.map (·.id)).Nodup) (hlen : pvs.length = ps.length)
    (hall_sc : baseCtx.vars.all (fun v => !v.isLive || isVarScalarInit sm v.id) = true)
    (hsh : ShadowOk sm ctx ρP envP)
    (hagree : StaticAgree (baseCtxLiveIds baseCtx) ctx baseCtx) :
    ShadowOk [] (baseCtx.bindParams ps) (ρP.bindAll ps pvs) (envP.bindAll ps pvs) := by
  refine shadowOk_bindParams_empty hsB hndP hlen hall_sc hsh fun v hv_b hvl => ?_
  have hid_live : v.id ∈ baseCtxLiveIds baseCtx :=
    List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv_b, hvl⟩, rfl⟩
  have hgb_b := (RcCtx.mem_get?_iff hsB.1).mpr hv_b
  have hlive_rf := (hagree.1 v.id hid_live (by rw [hgb_b]; exact congrArg some hvl)).1
  cases hgf : ctx.get? v.id with
  | none => rw [hgf] at hlive_rf; cases hlive_rf
  | some v_rf =>
    rw [hgf] at hlive_rf
    exact ⟨v_rf, (RcCtx.get?_mem hgf).1, (RcCtx.get?_mem hgf).2, Option.some.inj hlive_rf⟩
private theorem jp_live_new {sm rf ρP e_new} (hctx : e_new.ctxJp = rf.ctx)
    (heP : e_new.envPJp = rf.envP) (heH : e_new.envHJp = rf.envH)
    (hall_sc : e_new.baseCtx.vars.all (fun v => !v.isLive || isVarScalarInit sm v.id) = true)
    (hsh : ShadowOk sm rf.ctx ρP rf.envP) : JpEntryLiveAgree e_new rf ρP := by
  rcases e_new with ⟨info, ctxJp, envPJp, envHJp, extH, baseCtx, mutVars, PBody⟩
  dsimp only at hctx heP heH hall_sc; subst hctx; subst heP; subst heH
  refine ⟨fun id hid _ hgf => ?_, fun p hp _ _ => ⟨hp, rfl, rfl⟩⟩
  obtain ⟨u, hu, heq⟩ := List.mem_map.mp hid
  have hu' := List.mem_filter.mp hu
  have hinit : isVarScalarInit sm id = true := by
    have h1 := List.all_eq_true.mp hall_sc u hu'.1
    rw [hu'.2, Bool.not_true, Bool.false_or] at h1; exact heq ▸ h1
  cases hg : rf.ctx.get? id with
  | none => rw [hg] at hgf; cases hgf
  | some v_rf =>
    rw [hg] at hgf; have hvl := Option.some.inj hgf
    have hsh_v := hsh v_rf (RcCtx.get?_mem hg).1 hvl
    rw [(RcCtx.get?_mem hg).2, ite_eq_left hinit] at hsh_v
    exact ⟨rfl, rfl, hsh_v, rfl, hgf⟩
private theorem jp_step_ho {m retTy Δr Δh rt Jp Jh Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr
    j ps body k jumps}
    (hchk : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx (.jp j ps body k) =
      .ok jumps)
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
      (.jp j ps body k) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP
      rem wr rcr Qp Xp (.jp j ps body k))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hjp : JpHoCtxInv (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf ρP jumps (.jp j ps body k))
    (hbody : ∀ {Jp' Jh' jpsOk' rf' σ' sm' ρP' rem' wr' rcr' jumps'},
      checkCode (mkRcModEnv m) retTy (jpsOk'.map JpEntry.info) rf'.ctx body = .ok jumps' →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk'.map JpEntry.info) rf'.ctx
        sm' body = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk'.map JpEntry.info) rf'.ctx Jp' ρP'
        rem' wr' rcr' Qp Xp body →
      PerceusHoInv (modCloTab m) rt rf0 σ0 sm' ρP' rf' σ' rem' wr' rcr' →
      JpHoCtxInv (modCloTab m) rt rf0 σ0 Jp' Jh' jpsOk' rf' ρP' jumps' body →
      HWp Δh rt retTy Jh' rf'.envH Qh Xh body σ')
    (hk : ∀ {Jp' Jh' jpsOk' jumps'},
      checkCode (mkRcModEnv m) retTy (jpsOk'.map JpEntry.info) rf.ctx k = .ok jumps' →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk'.map JpEntry.info) rf.ctx
        sm k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk'.map JpEntry.info) rf.ctx Jp' ρP
        rem wr rcr Qp Xp k →
      JpHoCtxInv (modCloTab m) rt rf0 σ0 Jp' Jh' jpsOk' rf ρP jumps' k →
      HWp Δh rt retTy Jh' rf.envH Qh Xh k σ) :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.jp j ps body k) σ := by
  have hrc_iff := rcInvWith_iff.mp hinv.rcInv; have hstatic := hinv.staticInv
  have hsyn := synErase_ok (.jp j ps body k) (jpsOk.map JpEntry.info) rf.ctx sm
    jumps hstatic hjp.scope hchk hwf
  have hchk0 := hchk; dsimp only [checkCode] at hchk0
  obtain ⟨jumpsK, hckK, hrest⟩ := except_bind_ok hchk0
  obtain ⟨optC, hmg, hrest2⟩ := except_bind_ok hrest
  let baseCtx := optC.getD rf.ctx
  have hbase_eq : jpBaseCtx (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx j ps k =
      baseCtx := jpBaseCtx_eq_of_check hckK hmg
  obtain ⟨jumpsBody, hckB, hjumps_eq⟩ := jp_checkCode_body_ok hrest2
  have hwf0 := hwf; dsimp only [perceusHoCodeWf] at hwf0; rw [hbase_eq] at hwf0
  have hwfB := band_r hwf0; have hwf1 := band_l hwf0
  have hwfK := band_r hwf1; have hwf2 := band_l hwf1
  have hjlnm_k := band_r hwf2; have hwf3 := band_l hwf2
  have hall_sc := band_r hwf3; have hwf4 := band_l hwf3
  have hfrB := band_r hwf4; have hwf5 := band_l hwf4
  have hndP : (ps.map (·.id)).Nodup := of_decide_eq_true (band_r hwf5)
  have hneJ : ∀ e ∈ jpsOk, e.info.id ≠ j := fun e he heq => by
    have h1 := List.all_eq_true.mp (band_l hwf5) e.info (List.mem_map.mpr ⟨e, he, rfl⟩)
    rw [heq, bne_self_eq_false] at h1; cases h1
  let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := rf.ctx.vars.map (·.id) }
  have hscopeK : JpsScopeIn (jInfo :: jpsOk.map JpEntry.info) rf.ctx := by
    refine ⟨List.nodup_cons.mpr ⟨fun hin => ?_, hjp.scope.1⟩, fun info hinfo => ?_⟩
    · obtain ⟨info, hinfo, hid⟩ := List.mem_map.mp hin
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hinfo
      exact absurd hid (hneJ e he)
    · rcases List.mem_cons.mp hinfo with rfl | hmem
      · exact ⟨hndP, hrc_iff.2.1, fun id hid => (get?_isSome_iff_mem_map_id rf.ctx id).mpr hid⟩
      · exact hjp.scope.2 info hmem
  have hckK_syn := (synErase_ok k (jInfo :: jpsOk.map JpEntry.info) rf.ctx sm jumpsK
    hstatic hscopeK hckK hwfK).1
  have hwf_syn := hsyn.2; dsimp only [synEraseCode] at hwf_syn
  have hsb := jpBaseCtx_static_invs hstatic hjp.scope hckK_syn hmg hwf_syn
  have hsB := hsb.1; have hpermB := hsb.2.1; have hsomeB := hsb.2.2.1; have hweakB := hsb.2.2.2.1
  have hagree_base : StaticAgree (baseCtxLiveIds baseCtx) rf.ctx baseCtx :=
    jpBaseCtx_static_agree hstatic hjp.scope hckK_syn hmg hwf_syn
  have hscopeB : JpsScopeIn (jpsOk.map JpEntry.info) (baseCtx.bindParams ps) :=
    ⟨hjp.scope.1, fun info hinfo =>
      let ⟨h1, h2, h3⟩ := hjp.scope.2 info hinfo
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
      (Jp.set j Jp_j) Jp (by
        rintro _ ⟨info, hinfo, rfl⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hinfo
        funext a r' w' rc'; unfold PResJEnv.set; rw [ite_eq_right (hneJ e he)])
      jumpsBody hckB _ _ _ _ hbody_pr
  dsimp only [HWp]; intro Jh_j hJh_j
  let e_new : JpEntry := {
    info := jInfo, ctxJp := rf.ctx, envPJp := rf.envP, envHJp := rf.envH,
    extH := rf.extH, baseCtx := baseCtx, mutVars := [], PBody := fun _ => True }
  have hok_new : JpEntryOkWith (modCloTab m) rt rf0 σ0 (Jp.set j Jp_j) (Jh.set j Jh_j) e_new := by
    refine ⟨rfl, hinv.epres.2.2.1, hndP, hfrB, hsB, hpermB, hagree_base,
      fun pvs rem' wr' rcr' hJpj _ => ?_⟩
    dsimp only [PResJEnv.set, e_new, jInfo] at hJpj; rw [ite_eq_left rfl] at hJpj
    obtain ⟨hlen_pvs, hpr_body⟩ := hJpj
    refine ⟨hlen_pvs, fun ws σ' ghostH' hpm hinvB hcleanB hpoB hnorcB hpcbB hstB
        hheapB hepB _ hsbpB hexclB hrsB => ?_⟩
    dsimp only [HJEnv.set, e_new, jInfo]; rw [ite_eq_left rfl]
    refine hJh_j ws σ' hpm ?_
    let jpsOk_body : List JpEntry := jpsOk.map fun e =>
      { e with mutVars := ps.map (·.id) ++ e.mutVars }
    have hmap_body : jpsOk_body.map JpEntry.info = jpsOk.map JpEntry.info := by
      dsimp only [jpsOk_body]; rw [List.map_map]; rfl
    have hjps_dummy : JpsOk rt rf0 σ0 PResJEnv.empty (fun _ _ _ => True) jpsOk rf ρP
        (jumpsK.filter (·.1 != j) ++ jumpsBody) := fun e he => by
      obtain ⟨hok_e, hlive_e, hw_e⟩ := (hjumps_eq ▸ hjp.ok) e he
      exact ⟨⟨hok_e.1, hok_e.2.1, hok_e.2.2.1, hok_e.2.2.2.1, hok_e.2.2.2.2.1,
        hok_e.2.2.2.2.2.1, hok_e.2.2.2.2.2.2.1, fun _ _ _ _ hf => False.elim hf⟩,
        hlive_e, hw_e⟩
    have hjps_eb := jpsOk_enter_body hstatic hjp.scope hckK_syn hmg hwf_syn hneJ hjps_dummy
      (Jh_j := Jh_j) (pvs := pvs) (ws := ws) (ghostH' := ghostH')
    have hjps_set_jh := jpsOkWith_set_jh_of_ne (Jh_j := Jh_j) hneJ hjp.ok
    have hjps_body : JpsOkWith (modCloTab m) rt rf0 σ0 Jp (Jh.set j Jh_j) jpsOk_body
        { ctx := baseCtx.bindParams ps, envP := rf.envP.bindAll ps pvs,
          envH := rf.envH.bindAll ps ws, extH := rf.extH, ghostH := ghostH' }
        (ρP.bindAll ps pvs) jumpsBody := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      have heb := hjps_eb { e with mutVars := ps.map (·.id) ++ e.mutVars } (List.mem_map_of_mem he)
      exact ⟨(hjps_set_jh e he).1, heb.2.1, heb.2.2⟩
    exact hbody (jpsOk' := jpsOk_body) (sm' := [])
      (hmap_body ▸ hckB) (hmap_body ▸ hwfB) (hmap_body ▸ hpr_body)
      ⟨hinvB, hcleanB, hpoB, hnorcB, hpcbB, hstB, hheapB, hepB, hsbpB, hexclB,
       List.nodup_nil, jp_shadow_body hsB hndP hlen_pvs hall_sc hinv.shadow hagree_base, hrsB⟩
      ⟨hmap_body ▸ hscopeB, hjps_body,
       fun e he => by
         obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
         exact ((Bool.and_eq_true _ _).mp (hjp.noMut e0 he0)).1,
       fun e he pvs0 => by
         obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he; exact hjp.pbody e0 he0 pvs0⟩
  have hlive_new : JpEntryLiveAgree e_new rf ρP :=
    jp_live_new rfl rfl rfl hall_sc hinv.shadow
  have hjps_k : JpsOkWith (modCloTab m) rt rf0 σ0 (Jp.set j Jp_j) (Jh.set j Jh_j)
      (e_new :: jpsOk) rf ρP jumpsK := by
    have hjps_out := jpsOkWith_set_jh_of_ne (Jh_j := Jh_j) hneJ
      (jpsOkWith_set_jp_of_ne (Jp_j := Jp_j) hneJ hjp.ok)
    intro e he
    rcases List.mem_cons.mp he with rfl | he_tail
    · exact ⟨hok_new, hlive_new, fun jc hjc hjeq =>
        hweakB jc.2 (List.mem_map.mpr ⟨jc, List.mem_filter.mpr ⟨hjc, beq_iff_eq.mpr hjeq⟩, rfl⟩)⟩
    · obtain ⟨hok_e, hlive_e, hjmp_e⟩ := hjps_out e he_tail
      refine ⟨hok_e, hlive_e, fun jc hjc hjeq => ?_⟩
      have hne_ej : jc.1 ≠ j := hjeq ▸ hneJ e he_tail
      exact hjmp_e jc (hjumps_eq ▸ List.mem_append.mpr
        (Or.inl (List.mem_filter.mpr ⟨hjc, bne_iff_ne.mpr hne_ej⟩))) hjeq
  exact hk (jpsOk' := e_new :: jpsOk) hckK hwfK hpr_k
    ⟨hscopeK, hjps_k,
     fun e he => by
       rcases List.mem_cons.mp he with rfl | he_tail
       · exact hjlnm_k
       · exact ((Bool.and_eq_true _ _).mp (hjp.noMut e he_tail)).2,
     fun e he pvs0 => by
       rcases List.mem_cons.mp he with rfl | he_tail
       · trivial
       · exact hjp.pbody e he_tail pvs0⟩
private theorem perceusHoAltsWf_cons (env ct retTy jps ctx sm x ty t0 pat b rest) :
    perceusHoAltsWf env ct retTy jps ctx sm x ty t0 ((pat, b) :: rest) =
      ((match pat with
        | .ctor _ cname => ty == .object → !env.scalarCtors.contains cname
        | .dflt => true) &&
        perceusHoCodeWf env ct retTy jps (casesBranchCtx env t0 pat x ctx) sm b &&
        perceusHoAltsWf env ct retTy jps ctx sm x ty t0 rest) := by
  cases pat with | dflt => cases t0 <;> rfl | ctor ci _ => cases ci <;> cases t0 <;> rfl
private theorem casesBranchCtx_dflt (env t0 x ctx) :
    casesBranchCtx env t0 .dflt x ctx = ctx := by cases t0 <;> rfl
private theorem prWpHoCtorAlts_dflt (m env ct retTy Δr jps ctx x t0 pv Jp ρP tag rem wr rcr Q Xp b
    rest Fp) :
    PRWpHoCtorAlts m env ct retTy Δr jps ctx x t0 pv Jp ρP tag rem wr rcr Q Xp
      ((.dflt, b) :: rest) Fp =
    PRWpHoCtorAlts m env ct retTy Δr jps ctx x t0 pv Jp ρP tag rem wr rcr Q Xp rest Fp := by
  cases t0 <;> rfl
private theorem prWpHoCtorAlts_ctor (m env ct retTy Δr jps ctx x t0 pv Jp ρP tag rem wr rcr Q Xp ci
    cname b rest Fp) :
    PRWpHoCtorAlts m env ct retTy Δr jps ctx x t0 pv Jp ρP tag rem wr rcr Q Xp
      ((.ctor ci cname, b) :: rest) Fp =
    if ci = tag then
      (env.scalarCtors.contains cname = true → isTaggedPVal pv = true) ∧
        PRWpHo m env ct retTy Δr jps (casesBranchCtx env t0 (.ctor ci cname) x ctx)
          Jp ρP rem wr rcr Q Xp b
    else
      PRWpHoCtorAlts m env ct retTy Δr jps ctx x t0 pv Jp ρP tag rem wr rcr Q Xp rest Fp := by
  cases ci <;> cases t0 <;> rfl
private theorem perceusAltsWf_single_ctor (env retTy jps ctx sm x ty t0 ci cname) :
    perceusAltsWf env retTy jps ctx sm x ty t0 [(.ctor ci cname, .unreach)] =
      ((ty == .object → !env.scalarCtors.contains cname) && true && true) := by
  cases t0 <;> cases ci <;> rfl
private theorem prWpCtorAlts_single_ctor (m env retTy Δr jps ctx x t0 pv Jp ρP tag rem wr rcr Q Xp
    cname Fp) :
    PRWpCtorAlts m env retTy Δr jps ctx x t0 pv Jp ρP tag rem wr rcr Q Xp
      [(.ctor tag cname, .unreach)] Fp =
    ((env.scalarCtors.contains cname = true → isTaggedPVal pv = true) ∧
      PRWp m env retTy Δr jps (casesBranchCtx env t0 (.ctor tag cname) x ctx)
        Jp ρP rem wr rcr Q Xp .unreach) := by
  cases t0 <;> cases tag <;> (dsimp only [PRWpCtorAlts, casesBranchCtx]; rw [ite_eq_left rfl])
  all_goals rfl
private theorem casesTag_obj_mem {ct rt rf σ sm ρP x tag w vx pv tyx} {twv : BitVec w} {o_e}
    (hrc : RcInvWith ct rt rf σ) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hgx : rf.ctx.get? x = some vx) (hlx : vx.isLive = true)
    (hρx : ρP x = some pv) (htag : pv.tag? = some tag)
    (hhx : rf.envH x = some (tyx, ⟨.bits w, twv⟩)) (hsc_t : ¬tyx.isScalar = true)
    (hm_e : o_e ∈ (eraseCloState σ).objs) (hoa : o_e.addr = twv.setWidth 64)
    (hev_a : (twv.setWidth 64 &&& 1#64) = 0#64) : o_e ∈ σ.objs := by
  obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
    (varInvWith_iff.mp ((rcInvWith_iff.mp hrc).2.2.2.1 vx (RcCtx.get?_mem hgx).1)) hlx
  rw [(RcCtx.get?_mem hgx).2] at hP0 hH0; rw [hhx] at hH0; cases hH0
  have hvr0' := valRepWith_iff.mp hvr0; rw [ite_eq_right hsc_t] at hvr0'
  rcases hvr0' with ⟨bv0, hw0_eq, hobj0, _⟩; cases hw0_eq
  have htag0 : (rf.envP x).bind PVal.tag? = some tag := by
    rw [← (RcCtx.get?_mem hgx).2, ← shadow_tag?_eq hshd (RcCtx.get?_mem hgx).1 hlx,
      (RcCtx.get?_mem hgx).2, hρx, Option.bind_some, htag]
  rw [hP0] at htag0
  have hsw : bv0.setWidth 64 = bv0 := BitVec.setWidth_eq bv0
  exact obj_in_orig_of_erased_addr hrc hobj0 (hsw ▸ hev_a)
    (fun _ _ _ hc => by subst hc; cases htag0) hm_e (hsw ▸ hoa)
private theorem casesTag_bits_unerase {σ : HState} {tyx : LcTy} {w tag : Nat} {twv : BitVec w}
    (hlty : ∀ {o_e : LcnfObj}, ¬tyx.isScalar = true → o_e ∈ (eraseCloState σ).objs →
      o_e.addr = twv.setWidth 64 → (twv.setWidth 64 &&& 1#64) = 0#64 → o_e ∈ σ.objs)
    (hct_e : w = tyx.width ∧
      if tyx.isScalar = true then tag = twv.toNat
      else if tyx = .object then
        w = 64 ∧ ∃ o ∈ (eraseCloState σ).objs, o.addr = twv.setWidth 64 ∧ o.Wf ∧ tag = o.tag
      else if tyx = .tagged then w = 64 ∧ tag = (twv.setWidth 64 >>> 1).toNat
      else w = 64 ∧ if (twv.setWidth 64 &&& 1#64) ≠ 0#64 then tag = (twv.setWidth 64 >>> 1).toNat
        else ∃ o ∈ (eraseCloState σ).objs, o.addr = twv.setWidth 64 ∧ o.Wf ∧ tag = o.tag) :
    w = tyx.width ∧
      if tyx.isScalar = true then tag = twv.toNat
      else if tyx = .object then
        w = 64 ∧ ∃ o ∈ σ.objs, o.addr = twv.setWidth 64 ∧ o.Wf ∧ tag = o.tag
      else if tyx = .tagged then w = 64 ∧ tag = (twv.setWidth 64 >>> 1).toNat
      else w = 64 ∧ if (twv.setWidth 64 &&& 1#64) ≠ 0#64 then tag = (twv.setWidth 64 >>> 1).toNat
        else ∃ o ∈ σ.objs, o.addr = twv.setWidth 64 ∧ o.Wf ∧ tag = o.tag := by
  refine ⟨hct_e.1, ?_⟩; have hct2 := hct_e.2
  by_cases hsc_t : tyx.isScalar = true
  · rw [ite_eq_left hsc_t] at hct2 ⊢; exact hct2
  · rw [ite_eq_right hsc_t] at hct2 ⊢
    by_cases hto : tyx = .object
    · rw [ite_eq_left hto] at hct2 ⊢
      rcases hct2 with ⟨hw64, o_e, hm_e, hoa, howf, htg⟩
      exact ⟨hw64, o_e, hlty hsc_t hm_e hoa (hoa ▸ obj_addr_and1_zero howf), hoa, howf, htg⟩
    · rw [ite_eq_right hto] at hct2 ⊢
      by_cases htt : tyx = .tagged
      · rw [ite_eq_left htt] at hct2 ⊢; exact hct2
      · rw [ite_eq_right htt] at hct2 ⊢
        refine ⟨hct2.1, ?_⟩
        by_cases hodd_v : (twv.setWidth 64 &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hodd_v] at hct2 ⊢; exact hct2.2
        · rw [ite_eq_right hodd_v] at hct2 ⊢
          rcases hct2.2 with ⟨o_e, hm_e, hoa, howf, htg⟩
          exact ⟨o_e, hlty hsc_t hm_e hoa (Classical.not_not.mp hodd_v), hoa, howf, htg⟩
private theorem casesTag_unerase {ct rt rf σ sm ρP x tag vx pv}
    (hrc : RcInvWith ct rt rf σ) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hgx : rf.ctx.get? x = some vx) (hlx : vx.isLive = true)
    (hρx : ρP x = some pv) (htag : pv.tag? = some tag)
    (hct_e : (eraseCloState σ).casesTag (eraseCloFrame rf).envH x tag) :
    σ.casesTag rf.envH x tag := by
  unfold HState.casesTag at hct_e ⊢; dsimp only [eraseCloFrame] at hct_e
  cases hhx : rf.envH x with
  | none => rw [hhx] at hct_e; exact False.elim hct_e
  | some tw =>
    rw [hhx] at hct_e; rcases tw with ⟨tyx, ⟨twt, twv⟩⟩
    cases twt with
    | bits w =>
      exact casesTag_bits_unerase (fun hsc_t hm_e hoa hev_a =>
        casesTag_obj_mem hrc hshd hgx hlx hρx htag hhx hsc_t hm_e hoa hev_a) hct_e
    | _ => exact False.elim hct_e
private theorem cases_tag_ho {m rt rf0 rf σ0 σ sm ρP rem wr rcr x tag vx pv}
    (hchk : rf.ctx.checkLive x = .ok ()) (hgx : rf.ctx.get? x = some vx) (hlx : vx.isLive = true)
    (hρx : ρP x = some pv) (htag : pv.tag? = some tag)
    (hsafe_e : casesResSafe vx.ty (eraseCloPVal pv))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr) :
    σ.casesTag rf.envH x tag := by
  have her := hinv.erased
  let env0 : RcModEnv := { (mkRcModEnv m) with scalarCtors := [] }
  have hwf_tag : perceusCodeWf env0 .object [] rf.ctx sm
      (.cases x [(.ctor tag "_dummy", .unreach)]) = true := by
    dsimp only [perceusCodeWf]; rw [hgx]; dsimp only
    rw [perceusAltsWf_single_ctor]; dsimp only [env0]; cases vx.ty == .object <;> rfl
  have hpr_tag : PRWp m env0 .object PResEnv.bot [] rf.ctx PResJEnv.empty (eraseCloEnvP ρP)
      rem wr rcr (fun _ _ _ _ => False) (fun _ _ _ _ => True)
      (.cases x [(.ctor tag "_dummy", .unreach)]) := by
    dsimp only [PRWp]
    have he_x : (eraseCloEnvP ρP) x = some (eraseCloPVal pv) := by
      unfold eraseCloEnvP; rw [hρx]; rfl
    rw [hgx, he_x, Option.bind_some, (eraseCloPVal_tag? pv).trans htag]
    refine ⟨hsafe_e, ?_⟩; rw [prWpCtorAlts_single_ctor]; exact ⟨(fun h => nomatch h), trivial⟩
  have hwp_tag := cases_branch_step (Δh := HEnv.bot) (J := HJEnv.empty)
    (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf) (σ := eraseCloState σ)
    (σ0 := eraseCloState σ) (Qh := fun _ _ => False) (Xh := fun _ _ => True)
    hwf_tag hchk hpr_tag her.inv.rcInv her.inv.clean her.inv.po her.inv.norc
    her.inv.pcb her.inv.sth her.inv.hih her.inv.epres her.inv.sbv her.inv.sbp
    her.inv.excl her.inv.smWf her.inv.shadow her.res
    (fun hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      rcases hm with ⟨_, hm⟩; rcases Prod.mk.inj (List.mem_singleton.mp hm) with ⟨_, rfl⟩; trivial)
  dsimp only [HWp] at hwp_tag; rcases hwp_tag with ⟨tag', hct_e, hca_e⟩
  dsimp only [HWpCtorAlts, HWpDfltAlts, HWp] at hca_e
  by_cases hteq : tag = tag'
  · subst hteq; exact casesTag_unerase hinv.rcInv hinv.shadow hgx hlx hρx htag hct_e
  · rw [ite_eq_right hteq] at hca_e; exact False.elim hca_e
private theorem cases_ctor_branch_ho {m rt rf0 rf σ0 σ sm ρP rem wr rcr x ci cname vx pv}
    {P_goal : Prop}
    (hchk : rf.ctx.checkLive x = .ok ()) (hgx : rf.ctx.get? x = some vx) (hlx : vx.isLive = true)
    (hρx : ρP x = some pv) (htag : pv.tag? = some ci)
    (hsafe_e : casesResSafe vx.ty (eraseCloPVal pv))
    (hpat : decide ((vx.ty == .object) = true →
      (!(mkRcModEnv m).scalarCtors.contains cname) = true) = true)
    (hsc : (mkRcModEnv m).scalarCtors.contains cname = true → isTaggedPVal pv = true)
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hcont : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP
      { rf with
        ctx := casesBranchCtx (mkRcModEnv m)
          ((rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) (.ctor ci cname) x rf.ctx }
      σ rem wr rcr → P_goal) : P_goal := by
  have hrc_iff := rcInvWith_iff.mp hinv.rcInv; have her := hinv.erased
  let tgt? := (rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd
  let ctxB := casesBranchCtx (mkRcModEnv m) tgt? (.ctor ci cname) x rf.ctx
  have hwf_1 : perceusCodeWf (mkRcModEnv m) .object [] rf.ctx sm
      (.cases x [(.ctor ci cname, .unreach)]) = true := by
    dsimp only [perceusCodeWf]; rw [hgx]; dsimp only
    rw [perceusAltsWf_single_ctor, Bool.and_true, Bool.and_true]; exact hpat
  have hpr_1 : PRWp m (mkRcModEnv m) .object PResEnv.bot [] rf.ctx PResJEnv.empty
      (eraseCloEnvP ρP) rem wr rcr (fun _ _ _ _ => False) (fun _ _ _ _ => True)
      (.cases x [(.ctor ci cname, .unreach)]) := by
    dsimp only [PRWp]
    have he_x : (eraseCloEnvP ρP) x = some (eraseCloPVal pv) := by
      unfold eraseCloEnvP; rw [hρx]; rfl
    rw [hgx, he_x, Option.bind_some, (eraseCloPVal_tag? pv).trans htag]
    refine ⟨hsafe_e, ?_⟩; rw [prWpCtorAlts_single_ctor]
    exact ⟨(fun h => (isTaggedPVal_eraseCloPVal pv).trans (hsc h)), trivial⟩
  have hwp_1 := cases_branch_step (Δh := HEnv.bot) (J := HJEnv.empty)
    (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf) (σ := eraseCloState σ)
    (σ0 := eraseCloState σ) (Qh := fun _ _ => False) (Xh := fun _ _ => P_goal)
    hwf_1 hchk hpr_1 her.inv.rcInv her.inv.clean her.inv.po her.inv.norc
    her.inv.pcb her.inv.sth her.inv.hih her.inv.epres her.inv.sbv her.inv.sbp
    her.inv.excl her.inv.smWf her.inv.shadow her.res
    (fun _ ctx' ⟨pat', hmem', hctx'_eq⟩ _ _ hrc_e' hcl' hpo' hno' hpcb_e' hsth'
        hhih_e' hep_e' _ hsbp' hex_e' _ _ _ => by
      rcases Prod.mk.inj (List.mem_singleton.mp hmem') with ⟨hpat_eq, rfl⟩
      subst hpat_eq; subst hctx'_eq
      have hcb := casesBranchCtx_props (env := mkRcModEnv m) hrc_iff.2.1
        (fun v hv => by rw [hgx] at hv; injection hv with hv; rwa [← hv]) tgt? (.ctor ci cname)
      have hrc' : RcInvWith (modCloTab m) rt { rf with ctx := ctxB } σ :=
        lift_rcInvWith_preserve_data hinv.rcInv hrc_iff.1
          (fun q hq hqwf => ⟨q, hq, objDataEq_refl q hqwf⟩) hrc_e' ⟨rfl, rfl⟩ hcb.1.1
      have hep_step : EntryPres rf σ { rf with ctx := ctxB } σ :=
        entryPres_of_erased_mono (entryPres_refl rf σ hrc_iff.1.1.2.1 hrc_iff.1.2)
          hep_e' hrc_iff.1.1.2.1 (fun _ h => h)
      have hsh' : ShadowOk sm ctxB ρP rf.envP := by
        intro u hu hlu
        have hgu_B : ctxB.get? u.id = some u := rcCtx_get?_of_mem hrc_e'.2.1 hu
        have hl0 := (hcb.1.1 u.id).2 (by rw [hgu_B]; exact congrArg some hlu)
        cases hg0 : rf.ctx.get? u.id with
        | none => rw [hg0] at hl0; cases hl0
        | some u0 =>
          rw [hg0] at hl0
          have h0 := hinv.shadow u0 (RcCtx.get?_mem hg0).1 (Option.some.inj hl0)
          rwa [(RcCtx.get?_mem hg0).2] at h0
      exact hcont ⟨hrc', hcl', hpo', hno', parentChildBacked_eraseClo_iff.mp hpcb_e', hsth',
        handlesInHeap_eraseCloObj_iff.mp hhih_e',
        entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hinv.epres hep_step, hsbp',
        exclCtorHeap_eraseCloFrame_iff.mp hex_e', hinv.smWf, hsh', hinv.res⟩)
  dsimp only [HWp] at hwp_1; rcases hwp_1 with ⟨tag', _, hca_e'⟩
  dsimp only [HWpCtorAlts, HWpDfltAlts, HWp] at hca_e'
  by_cases hteq' : ci = tag'
  · rw [ite_eq_left hteq'] at hca_e'; exact hca_e'
  · rw [ite_eq_right hteq'] at hca_e'; exact False.elim hca_e'
private theorem cases_step_ho {m retTy Δr Δh rt J Jp Q Xp Qh Xh jps rf0 rf σ0 σ sm ρP rem wr rcr
    x alts}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.cases x alts) = true) (hchk : rf.ctx.checkLive x = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.cases x alts))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hbody : ∀ {b : LcCode} (ctx' : RcCtx), let rf' : RcFrame := { rf with ctx := ctx' }
      (∃ pat, (pat, b) ∈ alts ∧
        ctx' = casesBranchCtx (mkRcModEnv m) ((rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd)
          pat x rf.ctx) →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps ctx' sm b = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps ctx' Jp ρP rem wr rcr Q Xp b →
      PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf' σ rem wr rcr →
      HWp Δh rt retTy J rf.envH Qh Xh b σ) :
    HWp Δh rt retTy J rf.envH Qh Xh (.cases x alts) σ := by
  obtain ⟨vx, hgx, hlx⟩ := checkLive_facts hchk
  dsimp only [perceusHoCodeWf] at hwf; rw [hgx] at hwf
  dsimp only [PRWpHo] at hpr; rw [hgx] at hpr
  cases hρx : ρP x with
  | none => rw [hρx] at hpr; exact False.elim hpr
  | some pv =>
    rw [hρx, Option.bind_some] at hpr
    cases htag : pv.tag? with
    | none => rw [htag] at hpr; exact False.elim hpr
    | some tag =>
      rw [htag] at hpr
      rcases hpr with ⟨hsafe, hpr_alts⟩
      have hsafe_e : casesResSafe vx.ty (eraseCloPVal pv) := by
        cases pv <;> first | exact hsafe | (cases htag)
      dsimp only [HWp]
      refine ⟨tag, cases_tag_ho hchk hgx hlx hρx htag hsafe_e hinv, ?_⟩
      let tgt? := (rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd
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
          rw [perceusHoAltsWf_cons, Bool.and_eq_true, Bool.and_eq_true] at hwf1
          cases pat with
          | dflt =>
            dsimp only [PRWpHoDfltAlts] at hpr1; dsimp only [HWpDfltAlts]
            rw [casesBranchCtx_dflt] at hwf1
            exact hbody rf.ctx
              ⟨.dflt, hsub _ List.mem_cons_self, (casesBranchCtx_dflt _ _ _ _).symm⟩
              hwf1.1.2 hpr1 hinv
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
          rw [perceusHoAltsWf_cons, Bool.and_eq_true, Bool.and_eq_true] at hwf1
          cases pat with
          | dflt =>
            rw [prWpHoCtorAlts_dflt] at hpr1; dsimp only [HWpCtorAlts]
            exact ih (fun e he => hsub e (List.mem_cons_of_mem _ he)) hwf1.2 hpr1
          | ctor ci cname =>
            rw [prWpHoCtorAlts_ctor] at hpr1; dsimp only [HWpCtorAlts]
            by_cases hhit : ci = tag
            · subst hhit; rw [ite_eq_left rfl] at hpr1 ⊢
              exact cases_ctor_branch_ho hchk hgx hlx hρx htag hsafe_e hwf1.1.1 hpr1.1 hinv
                fun hinv' =>
                  hbody (casesBranchCtx (mkRcModEnv m) tgt? (.ctor ci cname) x rf.ctx)
                    ⟨.ctor ci cname, hsub _ List.mem_cons_self, rfl⟩ hwf1.1.2 hpr1.2 hinv'
            · rw [ite_eq_right hhit] at hpr1 ⊢
              exact ih (fun e he => hsub e (List.mem_cons_of_mem _ he)) hwf1.2 hpr1
      exact hctor alts (fun _ h => h) hwf _ _ (hdflt alts (fun _ h => h) hwf) hpr_alts
private theorem pvalEnv_set_ne (ρ : PValEnv) {x z : Nat} (v : PVal) (hne : z ≠ x) :
    (ρ.set x v) z = ρ z := by unfold PValEnv.set; rw [ite_eq_right hne]
private theorem safeNonColdDec_eraseClo {ctx ρP x n v0}
    (hgx : ctx.get? x = some v0) (hsafe : safeNonColdDec ctx ρP x n) :
    safeNonColdDec ctx (eraseCloEnvP ρP) x n := by
  unfold safeNonColdDec at hsafe ⊢; rw [hgx] at hsafe ⊢
  cases hρx : ρP x with
  | none => rw [hρx] at hsafe; exact False.elim hsafe
  | some pv =>
    have he : eraseCloEnvP ρP x = some (eraseCloPVal pv) := by unfold eraseCloEnvP; rw [hρx]; rfl
    rw [hρx] at hsafe; rw [he]; dsimp only at hsafe ⊢
    rcases hsafe with h1 | h2 | h3 | h4 | ⟨b, hbx, hbt⟩ | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ((isTaggedPVal_eraseCloPVal pv).trans h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hbx, ?_⟩))))
      cases hρb : ρP b with
      | none => rw [hρb] at hbt; cases hbt
      | some pb =>
        have heb : eraseCloEnvP ρP b = some (eraseCloPVal pb) := by
          unfold eraseCloEnvP; rw [hρb]; rfl
        rw [hρb, Option.bind_some] at hbt
        rw [heb, Option.bind_some, eraseCloPVal_tag? pb]; exact hbt
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
private theorem word_toBV64?_eq_some {w : Word} {bv : BitVec 64} (h : w.toBV64? = some bv) :
    w = Word.i64 bv := by
  unfold Word.toBV64? at h; split at h
  · cases Option.some.inj h; rfl
  · cases h
private theorem getTypedBV64?_eq_some_varInv {ct rt rf σ x v0 ty bv}
    (hrc : RcInvWith ct rt rf σ) (hgx : rf.ctx.get? x = some v0) (hl0 : v0.isLive = true)
    (htbv : rf.envH.getTypedBV64? x = some (ty, bv)) :
    ty = v0.ty ∧ rf.envH x = some (v0.ty, Word.i64 bv) := by
  obtain ⟨_, w0, h0⟩ :=
    (varInvWith_iff.mp ((rcInvWith_iff.mp hrc).2.2.2.1 v0 (RcCtx.get?_mem hgx).1)) hl0
  have hH0 := h0.2.1; rw [(RcCtx.get?_mem hgx).2] at hH0
  unfold HValEnv.getTypedBV64? at htbv; rw [hH0] at htbv; dsimp only at htbv
  cases hwb : w0.toBV64? with
  | none => rw [hwb] at htbv; cases htbv
  | some bv' =>
    rw [hwb, Option.map_some] at htbv
    rcases Prod.mk.inj (Option.some.inj htbv) with ⟨rfl, rfl⟩
    exact ⟨rfl, word_toBV64?_eq_some hwb ▸ hH0⟩
private theorem dec_ho_hown_bound {ct rt rf σ x n v0 bv pv_e}
    (hrc : RcInvWith ct rt rf σ) (hclean : CleanVars rf.ctx) (hgx : rf.ctx.get? x = some v0)
    (henvh_x : rf.envH x = some (v0.ty, Word.i64 bv)) (hn0 : n ≠ 0)
    (hnonsc : ¬v0.ty.isScalar = true) (hev : (bv &&& 1#64) = 0#64)
    (hrep_e : ValRep v0.ty pv_e (Word.i64 bv) (eraseCloState σ).objs)
    (hno_r : v0.noRc = true → (bv &&& 1#64) ≠ 0#64)
    (hpers_r : v0.persistent = true → (bv &&& 1#64) = 0#64 →
      ∃ o ∈ (eraseCloState σ).objs, o.addr = bv ∧ o.rc = 0#32)
    (hnle : n ≤ v0.owned) :
    ∃ (idx : Nat) (hidx : idx < σ.objs.length), (σ.objs[idx]'hidx).addr = bv ∧
      ((σ.objs[idx]'hidx).rc = 0#32 ∨ n ≤ (σ.objs[idx]'hidx).rc.toNat) := by
  have hrc_iff := rcInvWith_iff.mp hrc
  obtain ⟨o_e, ho_e, hoa_e⟩ := valRep_even_mem hrep_e hnonsc hev
  obtain ⟨o, ho, hoa⟩ := mem_eraseCloObj_addr_iff.mp ⟨o_e, ho_e, hoa_e⟩
  obtain ⟨idx, hidx, hget_i⟩ := obj_mem_idx ho
  by_cases hrc0 : (σ.objs[idx]'hidx).rc = 0#32
  · exact ⟨idx, hidx, hget_i ▸ hoa, Or.inl hrc0⟩
  · have hno_f : v0.noRc = false := by cases h : v0.noRc; rfl; exact absurd hev (hno_r h)
    have hps_f : v0.persistent = false := by
      cases h : v0.persistent
      · rfl
      · obtain ⟨oz, hoz, hoza, hozr⟩ := mem_eraseCloObj_addr_rc_eq_iff.mp (hpers_r h hev)
        have hq := obj_eq_of_addr_nodup hrc_iff.1.2 (List.getElem_mem hidx) hoz
          ((hget_i ▸ hoa).trans hoza.symm)
        rw [hq, hozr] at hrc0; exact absurd rfl hrc0
    have hrt_v := (hclean v0 (RcCtx.get?_mem hgx).1).2.2.2.2
    have hpos := rc_toInt_pos_of_ne_zero (hrc_iff.1.1.2.1 _ (List.getElem_mem hidx)).2.2.1 hrc0
    have hvh : (varHandles rf.envH v0).count bv = v0.owned := by
      have hown_ne : (v0.owned == 0) = false :=
        beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) hnle))
      have henvh_v0 : rf.envH v0.id = some (v0.ty, Word.i64 bv) := (RcCtx.get?_mem hgx).2 ▸ henvh_x
      have htb : (Word.i64 bv).toBV64? = some bv := rfl
      unfold varHandles
      rw [hno_f, hps_f, hrt_v, hown_ne, Bool.false_or, Bool.false_or, Bool.false_or,
        ite_eq_right Bool.false_ne_true, henvh_v0]
      dsimp only; rw [htb]; dsimp only
      rw [beq_iff_eq.mpr hev, ite_eq_left rfl, List.count_replicate_self]
    have hle_lh := localHandles_count_eq_add hrc_iff.2.1 rf.envH (RcCtx.get?_mem hgx).1 bv
    rw [(RcCtx.get?_mem hgx).2, hvh] at hle_lh
    have hs := hrc_iff.2.2.1.2 _ (List.getElem_mem hidx) hpos
    have hle_f : v0.owned ≤ (frameHandles rf).count bv := by
      unfold frameHandles; rw [List.count_append, List.count_append, hle_lh]
      exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hs_bv : (frameHandles rf).count bv ≤ (σ.objs[idx]'hidx).rc.toNat :=
      Nat.le_trans (Nat.le_add_left _ _) ((hget_i ▸ hoa) ▸ hs)
    exact ⟨idx, hidx, hget_i ▸ hoa, Or.inr (Nat.le_trans hnle (Nat.le_trans hle_f hs_bv))⟩
private theorem dec_ho_hcond {ct rt rf σ sm ρP x n v0 ctx1 bv}
    (hrc : RcInvWith ct rt rf σ) (hclean : CleanVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hshd : ShadowOk sm rf.ctx ρP rf.envP) (hgx : rf.ctx.get? x = some v0)
    (hl0 : v0.isLive = true) (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hsafe_e : safeNonColdDec rf.ctx (eraseCloEnvP ρP) x n)
    (henvh_x : rf.envH x = some (v0.ty, Word.i64 bv)) :
    n = 0 ∨ ¬v0.ty.needsRc = true ∨ (bv &&& 1#64) ≠ 0#64 ∨
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        (σ.objs[idx]'hidx).addr = bv ∧
        ((σ.objs[idx]'hidx).rc = 0#32 ∨ n ≤ (σ.objs[idx]'hidx).rc.toNat) := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  by_cases hn0 : n = 0
  · exact Or.inl hn0
  · right
    by_cases hnr : v0.ty.needsRc = true
    · right
      by_cases hev : (bv &&& 1#64) = 0#64
      · right
        have hnonsc : ¬v0.ty.isScalar = true := by
          rw [lcTy_isScalar_false_of_needsRc hnr]; exact Bool.false_ne_true
        obtain ⟨pv_e, w_e, hv0e⟩ := hinv_e.2.2.2.1 v0 (RcCtx.get?_mem hgx).1 hl0
        have hE_e := hv0e.1; have hH_e := hv0e.2.1; have hrep_e := hv0e.2.2.1
        dsimp only [eraseCloFrame] at hH_e
        rw [(RcCtx.get?_mem hgx).2] at hE_e hH_e; rw [henvh_x] at hH_e; cases hH_e
        obtain ⟨bv0, hne⟩ := hv0e.2.2.2 hnonsc
        have hno_r := hne.2.1; have hpers_r := hne.2.2.1; cases hne.1
        unfold safeNonColdDec at hsafe_e; rw [hgx] at hsafe_e
        cases hρx_e : (eraseCloEnvP ρP) x with
        | none => rw [hρx_e] at hsafe_e; exact False.elim hsafe_e
        | some pv0_e =>
          rw [hρx_e] at hsafe_e; dsimp only at hsafe_e
          rcases hsafe_e with h1 | h2 | h3 | h4 | ⟨b, hbx, hbt⟩ | ⟨_, h6⟩
          · exact absurd hev (hno_r h1)
          · obtain ⟨oz, hoz⟩ := mem_eraseCloObj_addr_rc_eq_iff.mp (hpers_r h2 hev)
            obtain ⟨idx, hidx, hget_i⟩ := obj_mem_idx hoz.1
            exact ⟨idx, hidx, hget_i ▸ hoz.2.1, Or.inl (hget_i ▸ hoz.2.2)⟩
          · obtain ⟨pv_t, hEt, htag_t⟩ :=
              shadow_isTaggedPVal (shadowOk_eraseClo hshd) (RcCtx.get?_mem hgx).1
                hl0 ((RcCtx.get?_mem hgx).2 ▸ hρx_e) h3
            change (eraseCloFrame rf).envP v0.id = _ at hEt
            rw [(RcCtx.get?_mem hgx).2, hE_e] at hEt; cases hEt
            exact absurd hev (isTaggedPVal_odd hnonsc htag_t hrep_e)
          · exact dec_ho_hown_bound hrc hclean hgx henvh_x hn0 hnonsc hev hrep_e hno_r hpers_r
              (Nat.le_of_lt h4)
          · by_cases hno_t : v0.noRc = true
            · exact absurd hev (hno_r hno_t)
            · by_cases hps_t : v0.persistent = true
              · obtain ⟨oz, hoz⟩ := mem_eraseCloObj_addr_rc_eq_iff.mp (hpers_r hps_t hev)
                obtain ⟨idx, hidx, hget_i⟩ := obj_mem_idx hoz.1
                exact ⟨idx, hidx, hget_i ▸ hoz.2.1, Or.inl (hget_i ▸ hoz.2.2)⟩
              · have hno_f : v0.noRc = false := Bool.eq_false_iff.mpr hno_t
                have hps_f : v0.persistent = false := Bool.eq_false_iff.mpr hps_t
                have hown_ge : ¬v0.owned < n := by
                  intro hlt; unfold RcCtx.consumeVar at hcons
                  rw [hgx] at hcons; dsimp only at hcons
                  rw [hno_f, hps_f, beq_false_of_ne hn0, Bool.false_or,
                    ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
                    ite_eq_left hlt] at hcons; cases hcons
                obtain ⟨vb, hgb, hvb_no⟩ := hsbp (b, x) hbx
                have hvb_live : vb.isLive = true := by unfold RcVar.isLive; rw [hvb_no]; rfl
                have htag_b : (rf.envP b).bind PVal.tag? = some 1 := by
                  have heq_t := shadow_tag?_eq (shadowOk_eraseClo hshd)
                    (RcCtx.get?_mem hgb).1 hvb_live
                  rw [(RcCtx.get?_mem hgb).2, hbt] at heq_t; dsimp only [eraseCloEnvP] at heq_t
                  cases hEb : rf.envP b with
                  | none => rw [hEb] at heq_t; cases heq_t
                  | some pb =>
                    rw [hEb, Option.map_some, Option.bind_some, eraseCloPVal_tag? pb] at heq_t
                    exact heq_t.symm
                have hown_pos : 0 < v0.owned :=
                  Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) (Nat.not_lt.mp hown_ge)
                obtain ⟨bvs, hsh⟩ :=
                  (hrc_iff.2.2.2.2 (b, x) hbx vb v0 hgb hgx hvb_live hno_f hps_f).2 htag_b hown_pos
                have hb_eq : bvs = bv := by have h := hsh.1.symm.trans henvh_x; cases h; rfl
                obtain ⟨o_s, ho_s⟩ := hsh.2.2
                obtain ⟨idx, hidx, hget_i⟩ := obj_mem_idx ho_s.1
                rcases ho_s.2.2 with hrc0 | hlt
                · exact ⟨idx, hidx, hget_i ▸ ho_s.2.1.trans hb_eq, Or.inl (hget_i ▸ hrc0)⟩
                · exact ⟨idx, hidx, hget_i ▸ ho_s.2.1.trans hb_eq,
                    Or.inr (hget_i ▸ Nat.le_trans (Nat.not_lt.mp hown_ge) (Nat.le_of_lt hlt))⟩
          · exact dec_ho_hown_bound hrc hclean hgx henvh_x hn0 hnonsc hev hrep_e hno_r hpers_r h6
      · exact Or.inl hev
    · exact Or.inl hnr
private theorem dec_step_ho {m retTy Δr Δh rt J Jp Q Xp Qh Xh jps rf0 rf σ0 σ sm ρP rem wr rcr x n
    chk k}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.dec x n chk k) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.dec x n chk k))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx sm k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP rem wr rcr Q Xp k →
      PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf' σ' rem wr rcr →
      rf'.envH = rf.envH ∧ rf'.envP = rf.envP ∧ rf'.extH = rf.extH ∧
        rf.ctx.consumeVar x n = .ok rf'.ctx → HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.dec x n chk k) σ := by
  have hrc_iff := rcInvWith_iff.mp hinv.rcInv
  have her := hinv.erased
  have hwf0 := hwf; dsimp only [perceusHoCodeWf] at hwf0
  dsimp only [PRWpHo] at hpr
  cases hgx : rf.ctx.get? x with
  | none => rw [hgx] at hwf0; cases hwf0
  | some v0 =>
    cases hcons : rf.ctx.consumeVar x n with
    | error _ =>
      rw [hgx, hcons] at hwf0; dsimp only at hwf0; rw [Bool.and_false] at hwf0; cases hwf0
    | ok ctx1 =>
      rw [hgx, hcons] at hwf0; dsimp only at hwf0
      rw [hcons] at hpr; dsimp only at hpr
      have hwf_k := band_r hwf0
      have hwf_pre := band_l hwf0
      have hl0 := band_l (band_l (band_l hwf_pre))
      have hsafe_e := safeNonColdDec_eraseClo hgx hpr.1
      have hwf_u : perceusCodeWf (mkRcModEnv m) retTy jps rf.ctx sm
          (.dec x n chk .unreach) = true := by
        dsimp only [perceusCodeWf]; rw [hgx, hcons]; dsimp only
        rw [hl0, band_r (band_l (band_l hwf_pre)), band_r (band_l hwf_pre), band_r hwf_pre]; rfl
      have hpr_u : PRWp m (mkRcModEnv m) retTy PResEnv.bot jps rf.ctx PResJEnv.empty
          (eraseCloEnvP ρP) rem wr rcr (fun _ _ _ _ => False) (fun _ _ _ _ => True)
          (.dec x n chk .unreach) := by
        dsimp only [PRWp]; rw [hcons]; exact ⟨hsafe_e, trivial⟩
      let P_cont : HState → Prop := fun σ'_e =>
        ∀ (σ' : HState), σ'_e = eraseCloState σ' → (∀ o' ∈ σ'.objs, o'.Wf) →
          (∀ q' ∈ σ'.objs, ∃ q ∈ σ.objs, ObjDataEq q q') →
          (∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
            ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q') →
          HWp Δh rt retTy J rf.envH Qh Xh k σ'
      have hwp_e := dec_step_ctx (Δh := HEnv.bot) (J := HJEnv.empty)
        (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
        (σ := eraseCloState σ) (σ0 := eraseCloState σ)
        (Qh := fun _ _ => False) (Xh := fun _ σ'_e => P_cont σ'_e)
        hwf_u hpr_u her.inv.rcInv her.inv.clean her.inv.po her.inv.norc
        her.inv.pcb her.inv.sth her.inv.hih her.inv.epres her.inv.sbv her.inv.sbp
        her.inv.excl her.inv.smWf her.inv.shadow her.res
        (fun {rf'_e} {σ'_e} _ _ hrc_e' hcl' hpo' hno' hpcb_e' hsth' hhih_e' hep_e'
            _ hsbp' hex_e' _ _ hres_e' hrel => by
          dsimp only [HWp]
          intro σ' hσ'_eq hwf_σ' hsub hdeq_lift
          subst hσ'_eq
          rcases rf'_e with ⟨ctx', envP_e', envH', extH', ghostH'⟩
          dsimp only [eraseCloFrame] at hrel
          have henvH_eq : envH' = rf.envH := hrel.1
          have henvP_eq : envP_e' = eraseCloEnvP rf.envP := hrel.2.1
          have hext_eq : extH' = rf.extH := hrel.2.2.1
          have hce : ctx' = ctx1 := (Except.ok.inj (hcons.symm.trans hrel.2.2.2)).symm
          subst henvH_eq; subst henvP_eq; subst hext_eq; subst ctx'
          let rf' : RcFrame := {
            ctx := ctx1, envP := rf.envP, envH := rf.envH, extH := rf.extH, ghostH := ghostH' }
          have hcln' : HeapClean rt σ' := heapClean_of_erased_wf hwf_σ' hrc_e'.1
          have hcp := consumeVar_ctx_props hrc_iff.2.1 hcons
          have hrc' : RcInvWith (modCloTab m) rt rf' σ' :=
            lift_rcInvWith_sub_data hinv.rcInv hcln' hsub hrc_e' ⟨rfl, rfl⟩ hcp.1
          have hep_step : EntryPres rf σ rf' σ' :=
            entryPres_of_erased_step hrc_iff.1.1.2.1 hwf_σ' hdeq_lift hep_e'
          exact hk (rf' := rf') hwf_k hpr.2
            ⟨hrc', hcl', hpo', hno', parentChildBacked_eraseClo_iff.mp hpcb_e', hsth',
             handlesInHeap_eraseCloObj_iff.mp hhih_e',
             entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hinv.epres hep_step, hsbp',
             exclCtorHeap_eraseCloFrame_iff.mp hex_e', hinv.smWf,
             shadowOk_consumeVar hrc_iff.2.1 hinv.clean hcons hinv.shadow,
             resStateInv_eraseCloState_iff.mp hres_e'⟩ ⟨rfl, rfl, rfl, hcons⟩)
      dsimp only [HWp] at hwp_e ⊢; dsimp only [eraseCloFrame] at hwp_e
      cases htbv : rf.envH.getTypedBV64? x with
      | none => rw [htbv] at hwp_e; exact False.elim hwp_e
      | some ta =>
        rcases ta with ⟨ty, bv⟩
        rw [htbv] at hwp_e; dsimp only at hwp_e ⊢
        obtain ⟨rfl, henvh_x⟩ := getTypedBV64?_eq_some_varInv hinv.rcInv hgx hl0 htbv
        have hcond := dec_ho_hcond hinv.rcInv hinv.clean hinv.sbp hinv.shadow hgx hl0 hcons
          hsafe_e henvh_x
        exact hdecN_lift_ho hrc_iff.1.2
          (fun σ1 hwf1 hsub1 hdeq1 h0 => h0 σ1 rfl hwf1 hsub1 hdeq1)
          n σ hrc_iff.1.2 hrc_iff.1.1.2.1
          (fun q hq => ⟨q, hq, objDataEq_refl q (hrc_iff.1.1.2.1 q hq)⟩)
          (fun q hq q' hq' hdeq_e => by
            have hqa : q'.addr = q.addr := by
              have h := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at h
            rw [obj_eq_of_addr_nodup hrc_iff.1.2 hq' hq hqa]
            exact objDataEq_refl q (hrc_iff.1.1.2.1 q hq))
          hcond hwp_e
private theorem scalarMut_step_ho {m retTy Δr Δh rt J Jp Q Xp Qh Xh jps rf0 rf σ0 σ sm ρP rem wr
    rcr x n off cidx fs pscal patch op k}
    (hwf_k : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx
      (initScalarBytes sm x n off patch.length) k = true) (hchk : rf.ctx.checkExcl x op = .ok ())
    (hpr_k : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp
      (ρP.set x (.ctor cidx fs (writeBytesAt pscal (8 * (n - fs.length) + off) patch)))
      rem wr rcr Q Xp k)
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    {vx : RcVar} (hgx : rf.ctx.get? x = some vx) (hvx_ns : vx.ty.isScalar = false)
    (hvx_nt : vx.ty ≠ .tagged) (hρx : ρP x = some (.ctor cidx fs pscal)) (hfs_le : fs.length ≤ n)
    (hpat_pos : 0 < patch.length)
    (hbd_p : 8 * (n - fs.length) + off + patch.length ≤ pscal.length)
    (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx
        (initScalarBytes sm x n off patch.length) k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      PerceusHoInv (modCloTab m) rt rf0 σ0 (initScalarBytes sm x n off patch.length)
        ρP' rf' σ' rem wr rcr →
      rf'.ctx = rf.ctx ∧ rf'.extH = rf.extH ∧
        rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    ∃ addr, ∃ (idx : Nat) (hidx : idx < σ.objs.length),
      let o := σ.objs[idx]
      rf.envH.getBV64? x = some addr ∧
      o.addr = addr ∧ o.tag ≤ 244 ∧ o.fields.length ≤ n ∧
      let bOff := 8 * (n - o.fields.length) + off
      bOff + patch.length ≤ o.scalarData.length ∧
      let scal' := writeBytesAt o.scalarData bOff patch
      HWp Δh rt retTy J rf.envH Qh Xh k
        { σ with objs := σ.objs.set idx { o with scalarData := scal' } } := by
  obtain ⟨vx', hvx⟩ := checkExcl_facts hchk
  have hgx' : rf.ctx.get? x = some vx' := hvx.1
  rw [hgx'] at hgx; cases hgx
  have hno := hvx.2.1; have hpers := hvx.2.2.1; have hrt := hvx.2.2.2.1
  have hown1 := hvx.2.2.2.2.1; have hex := hvx.2.2.2.2.2.1; have hlx := hvx.2.2.2.2.2.2
  obtain ⟨hscal, addr, idx, hidx, hcf⟩ := ctor_excl_obj_facts_ho hinv.rcInv hinv.clean hinv.shadow
    hinv.excl hgx' hno hpers hrt hown1 hex hlx hvx_ns hρx
  have hE_x := hcf.1; have hlen_eq := hcf.2.1; have henvh_x := hcf.2.2.1
  have hgbv_x := hcf.2.2.2.1; have hev := hcf.2.2.2.2.1; have haddr := hcf.2.2.2.2.2.1
  have howf := hcf.2.2.2.2.2.2.1; have hotag := hcf.2.2.2.2.2.2.2.1
  have hotle := hcf.2.2.2.2.2.2.2.2.1; have hflen := hcf.2.2.2.2.2.2.2.2.2.1
  have hosc := hcf.2.2.2.2.2.2.2.2.2.2.1; have horc1 := hcf.2.2.2.2.2.2.2.2.2.2.2.1
  have hof := hcf.2.2.2.2.2.2.2.2.2.2.2.2
  have hbd_h : 8 * (n - fs.length) + off + patch.length ≤ hscal.length := hlen_eq ▸ hbd_p
  let bOff := 8 * (n - fs.length) + off
  let scal' := writeBytesAt hscal bOff patch
  let o' : LcnfObj := { σ.objs[idx] with scalarData := scal' }
  have hsc_len : scal'.length = σ.objs[idx].scalarData.length := by
    rw [hosc]; exact writeBytesAt_length hbd_h
  have ho'w : o'.Wf := lcnfObj_wf_set_scalar howf hotle hsc_len
  have hne_pair : ¬(fs = [] ∧ o'.scalarData = []) := fun ⟨_, hs0⟩ => by
    have h0 : 0 = hscal.length := by
      have h := hsc_len; dsimp only [o'] at hs0; rw [hs0, hosc] at h; exact h
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hpat_pos (Nat.le_add_left _ _)) (h0 ▸ hbd_h)
  have hcore := exclDataTagMut_lift_ho hinv.rcInv hinv.clean hinv.po hinv.norc hinv.pcb hinv.sth
    hinv.hih hinv.epres hinv.sbv hinv.excl hgx' hno hpers hrt hown1 hex hvx_ns hvx_nt henvh_x hev
    hidx haddr horc1 hotle hof o' ho'w haddr horc1 hotle rfl hne_pair
  let σ' : HState := { σ with objs := σ.objs.set idx o' }
  have hres' : ResStateInv σ' rem wr rcr := resStateInv_set_le_rc hinv.res hidx (Nat.le_refl _)
  have hsm' := shadowSmWf_initScalarBytes hinv.smWf x n off patch.length
  have hshd' := shadowOk_update_scalarBytes hinv.smWf hinv.shadow hgx' hlx hρx hE_x hbd_p hbd_h
  have hotag_o' : o'.tag = cidx := hotag
  have hstep_k := hk
    (rf' := { rf with envP := rf.envP.set x (.ctor o'.tag fs o'.scalarData) }) (σ' := σ')
    (ρP' := ρP.set x (.ctor cidx fs (writeBytesAt pscal bOff patch))) hwf_k hpr_k
    ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1,
     hcore.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1, hinv.sbp, hcore.2.2.2.2.2.2.2.2.2, hsm',
     by dsimp only [o'] at hotag_o' ⊢; rwa [hotag_o'], hres'⟩
    ⟨rfl, rfl, rfl, fun z hzx => ⟨pvalEnv_set_ne ρP _ hzx, pvalEnv_set_ne rf.envP _ hzx⟩⟩
  refine ⟨addr, idx, hidx, hgbv_x, haddr, hotle, hflen ▸ hfs_le, ?_, ?_⟩
  · rw [hflen, hosc]; exact hbd_h
  · dsimp only [σ', o', bOff, scal'] at hstep_k; rw [hflen, hosc]; exact hstep_k
private theorem pval_setUsize_eq_some {xv yv xv' : PVal} {i : Nat}
    (h : xv.setUsize i yv = some xv') :
    ∃ cidx fs pscal bv_y, xv = .ctor cidx fs pscal ∧ yv = .bits 64 bv_y ∧
      fs.length ≤ i ∧ 8 * (i - fs.length) + 8 ≤ pscal.length ∧
      xv' = .ctor cidx fs (writeBytesAt pscal (8 * (i - fs.length))
        (writeNatLE bv_y.toNat 8)) := by
  have hct : ∃ cidx fs pscal, xv = .ctor cidx fs pscal := by
    cases xv with | ctor c f s => exact ⟨c, f, s, rfl⟩ | _ => cases h
  obtain ⟨cidx, fs, pscal, rfl⟩ := hct
  have hbt : ∃ bv_y, yv = .bits 64 bv_y := by
    cases yv with
    | bits w bv_y =>
      by_cases hw64 : w = 64
      · subst hw64; exact ⟨bv_y, rfl⟩
      · dsimp only [PVal.setUsize, PVal.toBits?] at h; rw [dite_eq_right hw64] at h; cases h
    | _ => cases h
  obtain ⟨bv_y, rfl⟩ := hbt
  dsimp only [PVal.setUsize, PVal.toBits?] at h; rw [dite_eq_left rfl] at h; dsimp only at h
  by_cases hfs : fs.length ≤ i
  · rw [ite_eq_left hfs] at h
    by_cases hbd : 8 * (i - fs.length) + 8 ≤ pscal.length
    · rw [ite_eq_left hbd, writeNatLE_eq_pval, writeBytesAt_eq_pval] at h
      exact ⟨cidx, fs, pscal, bv_y, rfl, rfl, hfs, hbd, (Option.some.inj h).symm⟩
    · rw [ite_eq_right hbd] at h; cases h
  · rw [ite_eq_right hfs] at h; cases h
private theorem pval_setScalar_eq_some {xv yv xv' : PVal} {n off : Nat} {ty : LcTy}
    (h : xv.setScalar n off ty yv = some xv') :
    ∃ cidx fs pscal yNat, xv = .ctor cidx fs pscal ∧ yv.toNat? = some yNat ∧
      fs.length ≤ n ∧ 8 * (n - fs.length) + off + ty.toTTy.bytes ≤ pscal.length ∧
      xv' = .ctor cidx fs (writeBytesAt pscal (8 * (n - fs.length) + off)
        (writeNatLE yNat ty.toTTy.bytes)) := by
  have hct : ∃ cidx fs pscal, xv = .ctor cidx fs pscal := by
    cases xv with | ctor c f s => exact ⟨c, f, s, rfl⟩ | _ => cases yv.toNat? <;> cases h
  obtain ⟨cidx, fs, pscal, rfl⟩ := hct
  cases hyn : yv.toNat? with
  | none => dsimp only [PVal.setScalar] at h; rw [hyn] at h; cases h
  | some yNat =>
    dsimp only [PVal.setScalar] at h; rw [hyn] at h; dsimp only at h
    by_cases hfs : fs.length ≤ n
    · rw [ite_eq_left hfs] at h
      by_cases hbd : 8 * (n - fs.length) + off + ty.toTTy.bytes ≤ pscal.length
      · rw [ite_eq_left hbd, writeNatLE_eq_pval, writeBytesAt_eq_pval] at h
        exact ⟨cidx, fs, pscal, yNat, rfl, rfl, hfs, hbd, (Option.some.inj h).symm⟩
      · rw [ite_eq_right hbd] at h; cases h
    · rw [ite_eq_right hfs] at h; cases h
private theorem prWpHo_uset_elim {m env ct retTy Δr jps ctx Jp ρP rem wr rcr x i y Q Xp k}
    (hpr : PRWpHo m env ct retTy Δr jps ctx Jp ρP rem wr rcr Q Xp (.uset x i y k)) :
    ∃ cidx fs pscal bv_y, ρP x = some (.ctor cidx fs pscal) ∧ ρP y = some (.bits 64 bv_y) ∧
      fs.length ≤ i ∧ 8 * (i - fs.length) + 8 ≤ pscal.length ∧
      PRWpHo m env ct retTy Δr jps ctx Jp
        (ρP.set x (.ctor cidx fs (writeBytesAt pscal (8 * (i - fs.length))
          (writeNatLE bv_y.toNat 8)))) rem wr rcr Q Xp k := by
  dsimp only [PRWpHo] at hpr
  cases hρx : ρP x with
  | none => rw [hρx] at hpr; exact False.elim hpr
  | some xv =>
    cases hρy : ρP y with
    | none => rw [hρx, hρy] at hpr; exact False.elim hpr
    | some yv =>
      rw [hρx, hρy] at hpr; dsimp only at hpr
      cases hset : xv.setUsize i yv with
      | none => rw [hset] at hpr; exact False.elim hpr
      | some xv' =>
        rw [hset] at hpr; dsimp only at hpr
        obtain ⟨cidx, fs, pscal, bv_y, h⟩ := pval_setUsize_eq_some hset
        exact ⟨cidx, fs, pscal, bv_y, h.1 ▸ rfl, h.2.1 ▸ rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2 ▸ hpr⟩
private theorem prWpHo_sset_elim {m env ct retTy Δr jps ctx Jp ρP rem wr rcr x n off y ty Q Xp k}
    (hpr : PRWpHo m env ct retTy Δr jps ctx Jp ρP rem wr rcr Q Xp (.sset x n off y ty k)) :
    ∃ cidx fs pscal yv yNat, ρP x = some (.ctor cidx fs pscal) ∧ ρP y = some yv ∧
      yv.toNat? = some yNat ∧ fs.length ≤ n ∧
      8 * (n - fs.length) + off + ty.toTTy.bytes ≤ pscal.length ∧
      PRWpHo m env ct retTy Δr jps ctx Jp
        (ρP.set x (.ctor cidx fs (writeBytesAt pscal (8 * (n - fs.length) + off)
          (writeNatLE yNat ty.toTTy.bytes)))) rem wr rcr Q Xp k := by
  dsimp only [PRWpHo] at hpr
  cases hρx : ρP x with
  | none => rw [hρx] at hpr; exact False.elim hpr
  | some xv =>
    cases hρy : ρP y with
    | none => rw [hρx, hρy] at hpr; exact False.elim hpr
    | some yv =>
      rw [hρx, hρy] at hpr; dsimp only at hpr
      cases hset : xv.setScalar n off ty yv with
      | none => rw [hset] at hpr; exact False.elim hpr
      | some xv' =>
        rw [hset] at hpr; dsimp only at hpr
        obtain ⟨cidx, fs, pscal, yNat, h⟩ := pval_setScalar_eq_some hset
        exact ⟨cidx, fs, pscal, yv, yNat, h.1 ▸ rfl, rfl, h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2 ▸ hpr⟩
private theorem prWpHo_setTag_elim {m env ct retTy Δr jps ctx Jp ρP rem wr rcr x cidx Q Xp k}
    (hpr : PRWpHo m env ct retTy Δr jps ctx Jp ρP rem wr rcr Q Xp (.setTag x cidx k)) :
    ∃ oldTag fs pscal, ρP x = some (.ctor oldTag fs pscal) ∧
      PRWpHo m env ct retTy Δr jps ctx Jp (ρP.set x (.ctor cidx fs pscal)) rem wr rcr Q Xp k := by
  dsimp only [PRWpHo] at hpr
  cases hρx : ρP x with
  | none => rw [hρx] at hpr; exact False.elim hpr
  | some xv =>
    rw [hρx, Option.bind_some] at hpr
    cases xv with
    | ctor oldTag fs pscal => exact ⟨oldTag, fs, pscal, rfl, hpr⟩
    | _ => exact False.elim hpr
private theorem prWpHo_oset_elim {m env ct retTy Δr jps ctx ctx1 Jp ρP rem wr rcr x i y Q Xp k}
    (hcons : ctx.consumeArg y = .ok ctx1)
    (hpr : PRWpHo m env ct retTy Δr jps ctx Jp ρP rem wr rcr Q Xp (.oset x i y k)) :
    ∃ cidx fs pscal py, ρP x = some (.ctor cidx fs pscal) ∧ ρP.evalArg y = some py ∧
      i < fs.length ∧
      PRWpHo m env ct retTy Δr jps ctx1 Jp (ρP.set x (.ctor cidx (fs.set i py) pscal))
        rem wr rcr Q Xp k := by
  dsimp only [PRWpHo] at hpr; rw [hcons] at hpr
  cases hρx : ρP x with
  | none => rw [hρx] at hpr; exact False.elim hpr
  | some xv =>
    cases hρy : ρP.evalArg y with
    | none => rw [hρx, hρy] at hpr; exact False.elim hpr
    | some py =>
      rw [hρx, hρy] at hpr; dsimp only at hpr
      cases xv with
      | ctor cidx fs pscal =>
        dsimp only [PVal.setObj] at hpr
        by_cases hi : i < fs.length
        · rw [ite_eq_left hi] at hpr; exact ⟨cidx, fs, pscal, py, rfl, rfl, hi, hpr⟩
        · rw [ite_eq_right hi] at hpr; exact False.elim hpr
      | _ => exact False.elim hpr
private theorem hwp_uset_intro {Δh rt retTy J envH Qh Xh x i y k σ addr bv_y}
    (idx : Nat) (hidx : idx < σ.objs.length)
    (hx : envH.getBV64? x = some addr) (hy : envH.getBV64? y = some bv_y)
    (haddr : (σ.objs[idx]'hidx).addr = addr) (htag : (σ.objs[idx]'hidx).tag ≤ 244)
    (hfl : (σ.objs[idx]'hidx).fields.length ≤ i)
    (hbd : 8 * (i - (σ.objs[idx]'hidx).fields.length) + 8 ≤ (σ.objs[idx]'hidx).scalarData.length)
    (hk : HWp Δh rt retTy J envH Qh Xh k
      { σ with objs := σ.objs.set idx { σ.objs[idx]'hidx with
          scalarData := writeBytesAt (σ.objs[idx]'hidx).scalarData
            (8 * (i - (σ.objs[idx]'hidx).fields.length)) (writeNatLE bv_y.toNat 8) } }) :
    HWp Δh rt retTy J envH Qh Xh (.uset x i y k) σ := by
  dsimp only [HWp]; rw [hx, hy]; exact ⟨idx, hidx, haddr, htag, hfl, hbd, hk⟩
private theorem hwp_sset_intro {Δh rt retTy J envH Qh Xh x n off y yNat ty k σ addr}
    (idx : Nat) (hidx : idx < σ.objs.length)
    (hx : envH.getBV64? x = some addr)
    (hy : (envH.evalArgAt (.var y) ty).bind Word.toNat? = some yNat)
    (haddr : (σ.objs[idx]'hidx).addr = addr) (htag : (σ.objs[idx]'hidx).tag ≤ 244)
    (hfl : (σ.objs[idx]'hidx).fields.length ≤ n)
    (hbd : 8 * (n - (σ.objs[idx]'hidx).fields.length) + off + ty.toTTy.bytes ≤
      (σ.objs[idx]'hidx).scalarData.length)
    (hk : HWp Δh rt retTy J envH Qh Xh k
      { σ with objs := σ.objs.set idx { σ.objs[idx]'hidx with
          scalarData := writeBytesAt (σ.objs[idx]'hidx).scalarData
            (8 * (n - (σ.objs[idx]'hidx).fields.length) + off)
            (writeNatLE yNat ty.toTTy.bytes) } }) :
    HWp Δh rt retTy J envH Qh Xh (.sset x n off y ty k) σ := by
  dsimp only [HWp]; rw [hx, hy]; exact ⟨idx, hidx, haddr, htag, hfl, hbd, hk⟩
private theorem hwp_setTag_intro {Δh rt retTy J envH Qh Xh x cidx k σ addr}
    (idx : Nat) (hidx : idx < σ.objs.length)
    (hx : envH.getBV64? x = some addr)
    (haddr : (σ.objs[idx]'hidx).addr = addr) (htag : (σ.objs[idx]'hidx).tag ≤ 244)
    (hcidx : cidx ≤ 244)
    (hk : HWp Δh rt retTy J envH Qh Xh k
      { σ with objs := σ.objs.set idx { σ.objs[idx]'hidx with tag := cidx } }) :
    HWp Δh rt retTy J envH Qh Xh (.setTag x cidx k) σ := by
  dsimp only [HWp]; rw [hx]; exact ⟨idx, hidx, haddr, htag, hcidx, hk⟩
private theorem hwp_oset_intro {Δh rt retTy J envH Qh Xh x i y k σ addr newF}
    (idx : Nat) (hidx : idx < σ.objs.length)
    (hx : envH.getBV64? x = some addr)
    (hy : (envH.evalArgAt y .tobject).bind Word.toBV64? = some newF)
    (haddr : (σ.objs[idx]'hidx).addr = addr) (htag : (σ.objs[idx]'hidx).tag ≤ 244)
    (hi : i < (σ.objs[idx]'hidx).fields.length)
    (hk : let o := σ.objs[idx]'hidx
      HWp Δh rt retTy J envH Qh Xh k
        { σ with objs := σ.objs.set idx { o with fields := o.fields.set i newF } }) :
    HWp Δh rt retTy J envH Qh Xh (.oset x i y k) σ := by
  dsimp only [HWp]; rw [hx, hy]; exact ⟨idx, hidx, haddr, htag, hi, hk⟩
private theorem pval_toNat?_noCloRec {yv : PVal} {yNat : Nat} (h : yv.toNat? = some yNat) :
    noCloRec yv = true := by
  cases yv with
  | ctor _ fs sc => cases fs <;> cases sc <;> first | rfl | cases h
  | bits _ _ | nat _ | erased => rfl
  | _ => cases h
private theorem lcTy_isScalar_toTTy {t : LcTy} (ht : t.isScalar = true) :
    t.toTTy = Ty.bits t.width := by cases t <;> first | rfl | cases ht
private theorem lcTy_isScalar_bytes_pos {t : LcTy} (ht : t.isScalar = true) :
    0 < t.toTTy.bytes := by cases t <;> first | decide | cases ht
private theorem shadowOk_set_same_shape {sm ctx ctx0 ρP envP x cidx oldTag fs fs' pscal hscal vx}
    (hshd : ShadowOk sm ctx ρP envP) (hshd0 : ShadowOk sm ctx0 ρP envP)
    (hgx : ctx.get? x = some vx) (hlx : vx.isLive = true)
    (hρx : ρP x = some (.ctor oldTag fs pscal)) (hE_x : envP x = some (.ctor oldTag fs hscal))
    (hlen : fs'.length = fs.length) :
    ShadowOk sm ctx0 (ρP.set x (.ctor cidx fs' pscal)) (envP.set x (.ctor cidx fs' hscal)) := by
  have hvm := (RcCtx.get?_mem hgx).1; have hxid := (RcCtx.get?_mem hgx).2
  refine shadowOk_update_same_shape hshd0 ?_ ?_
  · intro hi
    have hx := hshd vx hvm hlx; rw [hxid, ite_eq_left hi, hρx, hE_x] at hx
    exact congrArg (PVal.ctor cidx fs') (PVal.ctor.inj (Option.some.inj hx)).2.2
  · intro sz m0 hf
    have hx := hshd vx hvm hlx
    have hni : isVarScalarInit sm x = false := by
      cases h : isVarScalarInit sm x
      · rfl
      · rw [isVarScalarInit_iff_find_none] at h; rw [h] at hf; cases hf
    rw [hxid, ite_eq_right (by rw [hni]; exact Bool.false_ne_true)] at hx
    obtain ⟨_, _, hf0, _, _, _, _, hρ0, hE0, hl1, hl2, hsz, hag⟩ := hx
    have h1 := Prod.mk.inj (Prod.mk.inj (Option.some.inj (hf.symm.trans hf0))).2
    have h2 := PVal.ctor.inj (Option.some.inj (hρx.symm.trans hρ0))
    have h3 := PVal.ctor.inj (Option.some.inj (hE_x.symm.trans hE0))
    exact ⟨cidx, fs', pscal, hscal, rfl, rfl,
      h2.2.2 ▸ h1.2 ▸ hl1, h3.2.2 ▸ h1.2 ▸ hl2, hlen.symm ▸ h2.2.1 ▸ h1.1 ▸ hsz,
      fun k hkl hmk => h2.2.2 ▸ h3.2.2 ▸ hag k (h1.2 ▸ hkl) (h1.2 ▸ hmk)⟩
private theorem uset_eval_y {ct rt rf σ sm ρP y vy bv_y}
    (hrc : RcInvWith ct rt rf σ) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hgy : rf.ctx.get? y = some vy) (hly : vy.isLive = true)
    (hy_init : isVarScalarInit sm y = true) (hvy_sc : vy.ty.isScalar = true)
    (hvy_w : vy.ty.width = 64) (hρy : ρP y = some (.bits 64 bv_y)) :
    rf.envH.getBV64? y = some bv_y := by
  have ⟨hvy_m, hyid⟩ := RcCtx.get?_mem hgy
  have hy_shd := hshd vy hvy_m hly; rw [hyid, ite_eq_left hy_init] at hy_shd
  have hE_y : rf.envP y = some (.bits 64 bv_y) := hy_shd ▸ hρy
  obtain ⟨py0, wy0, hy0⟩ := (rcInv_erased_of_rcInvWith hrc).2.2.2.1 vy hvy_m hly
  have hpy0 := hy0.1; have hwy0 := hy0.2.1; have hrep_y := hy0.2.2.1
  dsimp only [eraseCloFrame, eraseCloEnvP] at hpy0 hwy0
  rw [hyid] at hpy0 hwy0; rw [hE_y] at hpy0; cases hpy0
  unfold ValRep at hrep_y; rw [ite_eq_left hvy_sc, hvy_w] at hrep_y
  rcases hrep_y with ⟨bv0, hbv0, rfl⟩ | ⟨_, hc0, _⟩ | ⟨hc0, _⟩
  · cases hbv0; dsimp only [HValEnv.getBV64?, HValEnv.evalArgOwn]; rw [hwy0]; rfl
  · cases hc0
  · cases hc0
private theorem sset_eval_y {ct rt rf σ sm ρP y yNat vy ty yv}
    (hrc : RcInvWith ct rt rf σ) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hgy : rf.ctx.get? y = some vy) (hly : vy.isLive = true)
    (hy_init : isVarScalarInit sm y = true) (hty_sc : ty.isScalar = true)
    (hvy_sc : vy.ty.isScalar = true) (hvy_w : vy.ty.width = ty.width)
    (hρy : ρP y = some yv) (hynat : yv.toNat? = some yNat) :
    (rf.envH.evalArgAt (.var y) ty).bind Word.toNat? = some yNat := by
  have ⟨hvy_m, hyid⟩ := RcCtx.get?_mem hgy
  have hy_shd := hshd vy hvy_m hly; rw [hyid, ite_eq_left hy_init] at hy_shd
  have hE_y : rf.envP y = some yv := hy_shd ▸ hρy
  obtain ⟨py0, wy0, hy0⟩ := (rcInv_erased_of_rcInvWith hrc).2.2.2.1 vy hvy_m hly
  have hpy0 := hy0.1; have hwy0 := hy0.2.1; have hrep_y := hy0.2.2.1
  dsimp only [eraseCloFrame, eraseCloEnvP] at hpy0 hwy0; rw [hyid] at hpy0 hwy0
  rw [hE_y, Option.map_some, eraseCloPVal_of_noCloRec (pval_toNat?_noCloRec hynat)] at hpy0
  cases Option.some.inj hpy0
  unfold ValRep at hrep_y; rw [ite_eq_left hvy_sc, hvy_w] at hrep_y
  rcases hrep_y with ⟨bv0, hbv0, rfl⟩ | ⟨c0, h1, hlt_c0, rfl⟩ | ⟨rfl, rfl⟩
  · subst hbv0; dsimp only [PVal.toNat?] at hynat
    dsimp only [HValEnv.evalArgAt]; rw [hwy0, lcTy_isScalar_toTTy hty_sc]
    dsimp only [Word.toWidth]; rw [ite_eq_left rfl]; exact hynat
  · subst h1; dsimp only [PVal.toNat?] at hynat
    dsimp only [HValEnv.evalArgAt]; rw [hwy0, lcTy_isScalar_toTTy hty_sc]
    dsimp only [Word.toWidth]; rw [ite_eq_left rfl]
    dsimp only [Option.bind, Word.toNat?]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_c0]; exact hynat
  · dsimp only [PVal.toNat?] at hynat
    dsimp only [HValEnv.evalArgAt]; rw [hwy0, lcTy_isScalar_toTTy hty_sc]
    dsimp only [Word.toWidth]; rw [ite_eq_left rfl]; exact hynat
private theorem uset_step_ho {m retTy Δr Δh rt J Jp Q Xp Qh Xh jps rf0 rf σ0 σ sm ρP rem wr rcr
    x i y k}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.uset x i y k) = true)
    (hchk : rf.ctx.checkExcl x "uset" = .ok ()) (hly : rf.ctx.checkLive y = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.uset x i y k))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx
        (initScalarBytes sm x i 0 8) k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      PerceusHoInv (modCloTab m) rt rf0 σ0 (initScalarBytes sm x i 0 8)
        ρP' rf' σ' rem wr rcr →
      rf'.ctx = rf.ctx ∧ rf'.extH = rf.extH ∧
        rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.uset x i y k) σ := by
  obtain ⟨vx, hvx⟩ := checkExcl_facts hchk
  obtain ⟨vy, hvy⟩ := checkLive_facts hly
  dsimp only [perceusHoCodeWf] at hwf; rw [hvx.1, hvy.1] at hwf; dsimp only at hwf
  have hwf_k := band_r hwf; have hwf1 := band_l hwf
  have hy_init := band_r (band_l hwf1); have hwf_t := band_r hwf1
  have hvy_w := band_r hwf_t; have hvy_sc := band_r (band_l hwf_t)
  have hwf_x := band_l (band_l hwf_t)
  have hvx_ns : vx.ty.isScalar = false := (Bool.not_eq_true' _).mp (band_l hwf_x)
  have hvx_nt : vx.ty ≠ .tagged := fun h => by have h0 := band_r hwf_x; rw [h] at h0; cases h0
  obtain ⟨cidx, fs, pscal, bv_y, hpr'⟩ := prWpHo_uset_elim hpr
  have hgbv_y := uset_eval_y hinv.rcInv hinv.shadow hvy.1 hvy.2 hy_init hvy_sc
    (beq_iff_eq.mp hvy_w) hpr'.2.1
  let patch := writeNatLE bv_y.toNat 8
  have hpat_len : patch.length = 8 := writeNatLE_length _ 8
  obtain ⟨addr, idx, hidx, hsm⟩ := scalarMut_step_ho (Δh := Δh) (J := J) (Qh := Qh) (Xh := Xh)
    (x := x) (n := i) (off := 0) (patch := patch)
    (hpat_len.symm ▸ hwf_k) hchk (by rw [Nat.add_zero]; exact hpr'.2.2.2.2)
    hinv hvx.1 hvx_ns hvx_nt hpr'.1 hpr'.2.2.1 (hpat_len.symm ▸ (by decide : 0 < 8))
    (by rw [Nat.add_zero, hpat_len]; exact hpr'.2.2.2.1)
    (fun hw' hp' hinv' hrel => by rw [hpat_len] at hw' hinv'; exact hk hw' hp' hinv' hrel)
  exact hwp_uset_intro idx hidx hsm.1 hgbv_y hsm.2.1 hsm.2.2.1 hsm.2.2.2.1
    (by have h := hsm.2.2.2.2.1; rw [Nat.add_zero, hpat_len] at h; exact h)
    (by have h := hsm.2.2.2.2.2; dsimp only at h; rw [Nat.add_zero] at h; exact h)
private theorem sset_step_ho {m retTy Δr Δh rt J Jp Q Xp Qh Xh jps rf0 rf σ0 σ sm ρP rem wr rcr
    x n off y ty k}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.sset x n off y ty k) = true)
    (hchk : rf.ctx.checkExcl x "sset" = .ok ()) (hly : rf.ctx.checkLive y = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.sset x n off y ty k))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx
        (initScalarBytes sm x n off ty.toTTy.bytes) k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      PerceusHoInv (modCloTab m) rt rf0 σ0 (initScalarBytes sm x n off ty.toTTy.bytes)
        ρP' rf' σ' rem wr rcr →
      rf'.ctx = rf.ctx ∧ rf'.extH = rf.extH ∧
        rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.sset x n off y ty k) σ := by
  obtain ⟨vx, hvx⟩ := checkExcl_facts hchk
  obtain ⟨vy, hvy⟩ := checkLive_facts hly
  dsimp only [perceusHoCodeWf] at hwf; rw [hvx.1, hvy.1] at hwf; dsimp only at hwf
  have hwf_k := band_r hwf; have hwf1 := band_l hwf
  have hy_init := band_r (band_l hwf1); have hty_sc := band_l (band_l (band_l hwf1))
  have hwf_t := band_r hwf1; have hvy_w := band_r hwf_t
  have hvy_sc := band_r (band_l hwf_t); have hwf_x := band_l (band_l hwf_t)
  have hvx_ns : vx.ty.isScalar = false := (Bool.not_eq_true' _).mp (band_l hwf_x)
  have hvx_nt : vx.ty ≠ .tagged := fun h => by have h0 := band_r hwf_x; rw [h] at h0; cases h0
  obtain ⟨cidx, fs, pscal, yv, yNat, hpr'⟩ := prWpHo_sset_elim hpr
  have heval_y := sset_eval_y hinv.rcInv hinv.shadow hvy.1 hvy.2 hy_init hty_sc hvy_sc
    (beq_iff_eq.mp hvy_w) hpr'.2.1 hpr'.2.2.1
  let nbytes := ty.toTTy.bytes
  let patch := writeNatLE yNat nbytes
  have hpat_len : patch.length = ty.toTTy.bytes := writeNatLE_length _ nbytes
  obtain ⟨addr, idx, hidx, hsm⟩ := scalarMut_step_ho (Δh := Δh) (J := J) (Qh := Qh) (Xh := Xh)
    (x := x) (n := n) (off := off) (patch := patch)
    (hpat_len.symm ▸ hwf_k) hchk hpr'.2.2.2.2.2 hinv hvx.1 hvx_ns hvx_nt hpr'.1 hpr'.2.2.2.1
    (hpat_len.symm ▸ lcTy_isScalar_bytes_pos hty_sc) (hpat_len.symm ▸ hpr'.2.2.2.2.1)
    (fun hw' hp' hinv' hrel => by rw [hpat_len] at hw' hinv'; exact hk hw' hp' hinv' hrel)
  exact hwp_sset_intro idx hidx hsm.1 heval_y hsm.2.1 hsm.2.2.1 hsm.2.2.2.1
    (by have h := hsm.2.2.2.2.1; rw [hpat_len] at h; exact h) hsm.2.2.2.2.2
private theorem setTag_ne_empty_pair {ct rt rf σ x oldTag vx fs hscal addr}
    (hrc : RcInvWith ct rt rf σ) (hgx : rf.ctx.get? x = some vx) (hlx : vx.isLive = true)
    (hvx_ns : vx.ty.isScalar = false) (hE_x : rf.envP x = some (.ctor oldTag fs hscal))
    (henvh_x : rf.envH x = some (vx.ty, Word.i64 addr)) (hev : (addr &&& 1#64) = 0#64) :
    ¬(fs = [] ∧ hscal = []) := by
  obtain ⟨_, _, hpx, hwx, hrx, _⟩ :=
    (varInvWith_iff.mp ((rcInvWith_iff.mp hrc).2.2.2.1 vx (RcCtx.get?_mem hgx).1)) hlx
  have h1 := ((RcCtx.get?_mem hgx).2 ▸ henvh_x).symm.trans hwx; cases h1
  have h2 := ((RcCtx.get?_mem hgx).2 ▸ hE_x).symm.trans hpx; cases h2
  have hrx' := valRepWith_iff.mp hrx
  rw [ite_eq_right (by rw [hvx_ns]; exact Bool.false_ne_true)] at hrx'
  rcases hrx' with ⟨_, hwbp, hox, _⟩; cases hwbp
  dsimp only [ObjRepWith] at hox
  rcases hox with ⟨_, _, _, htb⟩ | ⟨hne, _⟩
  · rw [htb] at hev; exact absurd hev (boxNat_and1_ne_zero _)
  · exact hne
private theorem setTag_step_ho {m retTy Δr Δh rt J Jp Q Xp Qh Xh jps rf0 rf σ0 σ sm ρP rem wr rcr
    x cidx k}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.setTag x cidx k) = true) (hchk : rf.ctx.checkExcl x "setTag" = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.setTag x cidx k))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx sm k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP' rf' σ' rem wr rcr →
      rf'.ctx = rf.ctx ∧ rf'.extH = rf.extH ∧
        rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.setTag x cidx k) σ := by
  obtain ⟨vx, hvx⟩ := checkExcl_facts hchk
  have hgx := hvx.1; have hno := hvx.2.1; have hpers := hvx.2.2.1; have hrt := hvx.2.2.2.1
  have hown1 := hvx.2.2.2.2.1; have hex := hvx.2.2.2.2.2.1; have hlx := hvx.2.2.2.2.2.2
  dsimp only [perceusHoCodeWf] at hwf; rw [hgx] at hwf; dsimp only at hwf
  have hwf_k := band_r hwf; have hwf1 := band_l hwf
  have hcidx_le : cidx ≤ 244 := of_decide_eq_true (band_l hwf1)
  have hwf2 := band_r hwf1
  have hvx_ns : vx.ty.isScalar = false := (Bool.not_eq_true' _).mp (band_l hwf2)
  have hvx_nt : vx.ty ≠ .tagged := fun h => by have h0 := band_r hwf2; rw [h] at h0; cases h0
  obtain ⟨oldTag, fs, pscal, hpr'⟩ := prWpHo_setTag_elim hpr
  obtain ⟨hscal, addr, idx, hidx, hcf⟩ := ctor_excl_obj_facts_ho hinv.rcInv hinv.clean hinv.shadow
    hinv.excl hgx hno hpers hrt hown1 hex hlx hvx_ns hpr'.1
  have hE_x := hcf.1; have henvh_x := hcf.2.2.1; have hgbv_x := hcf.2.2.2.1
  have hev := hcf.2.2.2.2.1; have haddr := hcf.2.2.2.2.2.1; have howf := hcf.2.2.2.2.2.2.1
  have hotle := hcf.2.2.2.2.2.2.2.2.1; have hosc := hcf.2.2.2.2.2.2.2.2.2.2.1
  have horc1 := hcf.2.2.2.2.2.2.2.2.2.2.2.1; have hof := hcf.2.2.2.2.2.2.2.2.2.2.2.2
  let o' : LcnfObj := { σ.objs[idx] with tag := cidx }
  have ho'w : o'.Wf := lcnfObj_wf_set_tag howf hotle hcidx_le
  have hne_pair : ¬(fs = [] ∧ o'.scalarData = []) :=
    hosc.symm ▸ setTag_ne_empty_pair hinv.rcInv hgx hlx hvx_ns hE_x henvh_x hev
  have hcore := exclDataTagMut_lift_ho hinv.rcInv hinv.clean hinv.po hinv.norc hinv.pcb hinv.sth
    hinv.hih hinv.epres hinv.sbv hinv.excl hgx hno hpers hrt hown1 hex hvx_ns hvx_nt henvh_x hev
    hidx haddr horc1 hotle hof o' ho'w haddr horc1 hcidx_le rfl hne_pair
  let σ' : HState := { σ with objs := σ.objs.set idx o' }
  have hres' : ResStateInv σ' rem wr rcr := resStateInv_set_le_rc hinv.res hidx (Nat.le_refl _)
  have hshd' :=
    shadowOk_set_same_shape (cidx := cidx) hinv.shadow hinv.shadow hgx hlx hpr'.1 hE_x rfl
  exact hwp_setTag_intro idx hidx hgbv_x haddr hotle hcidx_le
    (hk (rf' := { rf with envP := rf.envP.set x (.ctor o'.tag fs o'.scalarData) }) (σ' := σ')
      (ρP' := ρP.set x (.ctor cidx fs pscal)) hwf_k hpr'.2
      ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1,
       hcore.2.2.2.2.2.2.1, hcore.2.2.2.2.2.2.2.1, hinv.sbp, hcore.2.2.2.2.2.2.2.2.2, hinv.smWf,
       by dsimp only [o']; rw [hosc]; exact hshd', hres'⟩
      ⟨rfl, rfl, rfl, fun z hzx => ⟨pvalEnv_set_ne ρP _ hzx, pvalEnv_set_ne rf.envP _ hzx⟩⟩)
private theorem oset_self_dead {ctx ctx1 x vx u}
    (hnd : (ctx.vars.map RcVar.id).Nodup) (hcl : CleanVars ctx) (hgx : ctx.get? x = some vx)
    (hno : vx.noRc = false) (hpers : vx.persistent = false) (hown1 : vx.owned = 1)
    (hex : vx.excl = true) (hcons : ctx.consumeArg (.var x) = .ok ctx1)
    (hu : u ∈ ctx1.vars) (hux : u.id = x) (hlu : u.isLive = true) : False := by
  have hvm := (RcCtx.get?_mem hgx).1; have hxid := (RcCtx.get?_mem hgx).2
  have hvbor : vx.borrowed = false := by
    cases hb : vx.borrowed
    · rfl
    · exfalso; have h := (hcl vx hvm).2.2.1 hb; rw [hex] at h; cases h.2.2
  dsimp only [RcCtx.consumeArg, RcCtx.consumeVar] at hcons; rw [hgx] at hcons; dsimp only at hcons
  rw [hno, hpers, hown1, hvbor, Bool.false_or, ite_eq_right Bool.false_ne_true,
    ite_eq_right (by decide : ¬(1 == 0) = true), ite_eq_right (Nat.lt_irrefl 1),
    Nat.sub_self, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_eq_left rfl] at hcons
  dsimp only [Pure.pure, Except.pure] at hcons; injection hcons with hcons_eq
  let vx_dead : RcVar := {
    id := vx.id, ty := vx.ty, noRc := false, persistent := false,
    owned := 0, borrowed := false, parent? := vx.parent?, excl := false, resetTok := false }
  have hgv_dead : (ctx.put vx_dead).get? x = some vx_dead := by
    rw [← hxid]; exact get?_put_self ctx hnd vx_dead
  obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp (hcons_eq ▸ hu)
  have hw_id : w.id = x := by
    have h0 : (if w.parent? == some x then
        { w with borrowed := false, parent? := none } else w).id = x :=
      (congrArg RcVar.id hw_eq).trans hux
    split at h0 <;> exact h0
  have hwg := rcCtx_get?_of_mem (ctx.put_nodup hnd vx_dead) hw
  rw [hw_id, hgv_dead] at hwg; cases Option.some.inj hwg
  rw [← hw_eq] at hlu; split at hlu <;> cases hlu
private theorem oset_eval_y {ct rt rf σ sm ρP y ctx1 py}
    (hrc : RcInvWith ct rt rf σ) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hcons : rf.ctx.consumeArg y = .ok ctx1) (hy_init : argScalarInit sm y = true)
    (hy_ok : ∀ yid, y = .var yid → ∃ vy, rf.ctx.get? yid = some vy ∧ vy.ty.isScalar = false ∧
      (rf.ctx.sharedPreds.all (·.2 != yid)) = true)
    (hρy : ρP.evalArg y = some py) :
    ∃ newF : BitVec 64,
      (rf.envH.evalArgAt y .tobject).bind Word.toBV64? = some newF ∧
      ObjRepWith ct py newF σ.objs ∧
      (y = .erased → newF = 1#64 ∧ eraseCloPVal py = .erased) ∧
      (∀ yid, y = .var yid → ∃ vy, rf.ctx.get? yid = some vy ∧ vy.isLive = true ∧
        vy.ty.isScalar = false ∧ rf.envH yid = some (vy.ty, .i64 newF) ∧
        (rf.ctx.sharedPreds.all (·.2 != yid)) = true) := by
  have hrc_iff := rcInvWith_iff.mp hrc
  cases y with
  | erased =>
    dsimp only [PValEnv.evalArg] at hρy; cases Option.some.inj hρy
    exact ⟨1#64, rfl, rfl, (fun _ => ⟨rfl, rfl⟩), fun _ h => nomatch h⟩
  | var yid =>
    obtain ⟨vy, hvy⟩ := hy_ok yid rfl
    have hgy := hvy.1; have hvy_ns := hvy.2.1; have hsp_y := hvy.2.2
    have hly : vy.isLive = true := by
      unfold RcVar.isLive
      cases h1 : vy.noRc
      · cases h2 : vy.persistent
        · have hpos : ¬vy.owned < 1 := by
            intro hlt; dsimp only [RcCtx.consumeArg, RcCtx.consumeVar] at hcons
            rw [hgy] at hcons; dsimp only at hcons
            rw [h1, h2, Bool.false_or, ite_eq_right Bool.false_ne_true,
              ite_eq_right (by decide : ¬(1 == 0) = true), ite_eq_left hlt] at hcons
            cases hcons
          rw [decide_eq_true (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.not_lt.mp hpos)),
            Bool.or_true, Bool.true_or, Bool.true_or]
        · rfl
      · rfl
    have hy_sh := hshd vy (RcCtx.get?_mem hgy).1 hly
    dsimp only [argScalarInit] at hy_init; rw [(RcCtx.get?_mem hgy).2, ite_eq_left hy_init] at hy_sh
    obtain ⟨py0, wy0, hy0⟩ :=
      (varInvWith_iff.mp (hrc_iff.2.2.2.1 vy (RcCtx.get?_mem hgy).1)) hly
    have hP0 := hy0.1; have hH0 := hy0.2.1; rw [(RcCtx.get?_mem hgy).2] at hP0 hH0
    dsimp only [PValEnv.evalArg] at hρy; rw [← hy_sh, hρy] at hP0; cases Option.some.inj hP0
    have hvr0' := valRepWith_iff.mp hy0.2.2.1
    rw [ite_eq_right (by rw [hvy_ns]; exact Bool.false_ne_true)] at hvr0'
    obtain ⟨newF, hnf⟩ := hvr0'
    have hH0' : rf.envH yid = some (vy.ty, .i64 newF) := hnf.1 ▸ hH0
    have hev_y : (rf.envH.evalArgAt (.var yid) .tobject).bind Word.toBV64? = some newF := by
      dsimp only [HValEnv.evalArgAt]; rw [hH0']; rfl
    exact ⟨newF, hev_y, hnf.2.1, (fun h => nomatch h),
      (fun _ h => by cases h; exact ⟨vy, hgy, hly, hvy_ns, hH0', hsp_y⟩)⟩
private theorem oset_rcInvWith_step {ct rt rf σ x i cidx idx y vx ctx1 fs hscal py addr newF
    ghostH'}
    (hidx : idx < σ.objs.length) (hi_o : i < (σ.objs[idx]'hidx).fields.length)
    (hi_p : i < fs.length) (hrc : RcInvWith ct rt rf σ) (hclean : CleanVars rf.ctx)
    (hpo : ParentsOwned rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hgx : rf.ctx.get? x = some vx) (hno : vx.noRc = false) (hpers : vx.persistent = false)
    (hrt : vx.resetTok = false) (hown1 : vx.owned = 1) (hex : vx.excl = true)
    (hvx_ns : vx.ty.isScalar = false) (hvx_nt : vx.ty ≠ .tagged)
    (henvh_x : rf.envH x = some (vx.ty, Word.i64 addr)) (hev : (addr &&& 1#64) = 0#64)
    (haddr : (σ.objs[idx]'hidx).addr = addr) (howf : (σ.objs[idx]'hidx).Wf)
    (hotag : (σ.objs[idx]'hidx).tag = cidx) (hotle : (σ.objs[idx]'hidx).tag ≤ 244)
    (hosc : (σ.objs[idx]'hidx).scalarData = hscal) (horc1 : (σ.objs[idx]'hidx).rc = 1#32)
    (hof : objFieldsRepWith ct fs (σ.objs[idx]'hidx).fields σ.objs)
    (hcons : rf.ctx.consumeArg y = .ok ctx1) (hobj_y : ObjRepWith ct py newF σ.objs)
    (hy_er : y = .erased → newF = 1#64 ∧ eraseCloPVal py = .erased)
    (hy_var : ∀ yid, y = .var yid → ∃ vy, rf.ctx.get? yid = some vy ∧ vy.isLive = true ∧
      vy.ty.isScalar = false ∧ rf.envH yid = some (vy.ty, .i64 newF) ∧
      (rf.ctx.sharedPreds.all (·.2 != yid)) = true)
    (hinv_e' : let o := σ.objs[idx]'hidx
      let o' : LcnfObj := { o with fields := o.fields.set i newF }
      RcInv rt (eraseCloFrame {
        ctx := ctx1, envP := rf.envP.set x (.ctor cidx (fs.set i py) hscal),
        envH := rf.envH, extH := rf.extH, ghostH := ghostH' })
        (eraseCloState { σ with objs := σ.objs.set idx o' })) :
    let o := σ.objs[idx]'hidx
    let σ' : HState := { σ with objs := σ.objs.set idx { o with fields := o.fields.set i newF } }
    (∀ q' ∈ σ'.objs, q'.Wf) ∧
    RcInvWith ct rt {
      ctx := ctx1, envP := rf.envP.set x (.ctor cidx (fs.set i py) hscal),
      envH := rf.envH, extH := rf.extH, ghostH := ghostH' } σ' := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  let o := σ.objs[idx]'hidx
  let o' : LcnfObj := { o with fields := o.fields.set i newF }
  let σ' : HState := { σ with objs := σ.objs.set idx o' }
  let pv_h := PVal.ctor cidx (fs.set i py) hscal
  let rf' : RcFrame := {
    ctx := ctx1, envP := rf.envP.set x pv_h, envH := rf.envH, extH := rf.extH, ghostH := ghostH' }
  have ho'w : o'.Wf := lcnfObj_wf_set_fields howf hotle hi_o newF
  have hwf_σ' : ∀ q' ∈ σ'.objs, q'.Wf := fun q' hq' => by
    dsimp only [σ'] at hq'; rw [list_mem_set_iff hidx] at hq'
    rcases hq' with rfl | ⟨j, hj, _, rfl⟩
    · exact ho'w
    · exact hrc_iff.1.1.2.1 _ (List.getElem_mem hj)
  refine ⟨hwf_σ', ?_⟩
  have hcln' : HeapClean rt σ' := heapClean_of_erased_wf hwf_σ' hinv_e'.1
  have hidx_e : idx < (eraseCloState σ).objs.length := by
    dsimp only [eraseCloState]; rw [List.length_map]; exact hidx
  have hne_clo : o.tag ≠ closureTag :=
    Nat.ne_of_lt (Nat.lt_of_le_of_lt hotle (by decide : 244 < closureTag))
  have hget_e : (eraseCloState σ).objs[idx]'hidx_e = o :=
    (List.getElem_map _).trans (eraseCloObj_eq_self hne_clo)
  have hvm := (RcCtx.get?_mem hgx).1; have hxid := (RcCtx.get?_mem hgx).2
  have hdj := excl_disjoint_facts hinv_e hclean hpo (parentChildBacked_eraseClo_iff.mpr hpcb)
    hvm hno hpers hrt hown1 (hxid ▸ henvh_x) (List.getElem_mem hidx_e) (hget_e ▸ howf)
    (hget_e ▸ haddr) (hget_e ▸ horc1)
  have hnot_self_e := hdj.2.2.1; have hlive_ne := hdj.2.2.2.1; have hchild_ne_e := hdj.2.2.2.2.1
  have hpres_p : ∀ q ∈ σ.objs, q.Wf → q.addr ≠ addr → ∃ q' ∈ σ'.objs, ObjDataEq q q' :=
    fun q hq hqwf hqne => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      exact ⟨σ.objs[j],
        (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, fun h => hqne (h ▸ haddr), rfl⟩),
        objDataEq_refl _ hqwf⟩
  have hchild_ne : ∀ q ∈ σ.objs, q.Wf → q.addr ≠ addr →
      ∀ f ∈ q.childFields, f &&& 1#64 = 0#64 → f ≠ addr := fun q hq hqwf hqne f hf hevf =>
    hchild_ne_e (eraseCloObj q) (List.mem_map_of_mem hq) (eraseCloObj_wf hqwf)
      (by rwa [eraseCloObj_addr]) f ((eraseCloObj_childFields q).symm ▸ hf) hevf
  have hcp_y := consumeArg_ctx_props hrc_iff.2.1 hclean hcons
  refine rcInvWith_of_rcInv_erased hcln' hinv_e' fun u hu hlu => ?_
  have hgu' : ctx1.get? u.id = some u := rcCtx_get?_of_mem hinv_e'.2.1 hu
  have hl0 := (hcp_y.1 u.id).2 (by rw [hgu']; exact congrArg some hlu)
  cases hg0 : rf.ctx.get? u.id with
  | none => rw [hg0] at hl0; cases hl0
  | some u0 =>
    rw [hg0] at hl0; have hl0' : u0.isLive = true := Option.some.inj hl0
    have hty_eq : u.ty = u0.ty := Option.some.inj (by
      have ht := (hcp_y.1 u.id).1; rwa [hgu', hg0] at ht)
    by_cases hux : u.id = x
    · rw [hux, hgx] at hg0; injection hg0 with hu0_eq; subst hu0_eq
      have hnewF_ne : newF ≠ addr := by
        cases y with
        | erased => rw [(hy_er rfl).1]; intro h1; rw [← h1] at hev; cases hev
        | var yid =>
          by_cases hyx : yid = x
          · exact False.elim (oset_self_dead hrc_iff.2.1 hclean hgx hno hpers hown1 hex
              (hyx ▸ hcons) hu hux hlu)
          · obtain ⟨vy, hvy⟩ := hy_var yid rfl
            exact hlive_ne vy (RcCtx.get?_mem hvy.1).1
              (fun h => hyx ((RcCtx.get?_mem hvy.1).2.symm.trans (h.trans hxid)))
              hvy.2.1 (by rw [hvy.2.2.1]; rfl) newF ((RcCtx.get?_mem hvy.1).2 ▸ hvy.2.2.2.1)
      have hobj_y' : ObjRepWith ct py newF σ'.objs :=
        objRepWith_mono_pred (P := fun a => a ≠ addr) hpres_p hchild_ne py newF hobj_y
          (fun _ => hnewF_ne)
      have hof' : objFieldsRepWith ct fs o.fields σ'.objs := by
        refine objFieldsRepWith_mono_pred (P := fun a => a ≠ addr) hpres_p hchild_ne hof
          fun f hf _ heq => hnot_self_e ?_
        rw [hget_e]; unfold LcnfObj.childFields; rw [ite_eq_left (Or.inl hotle)]; exact heq ▸ hf
      have hvr_x : ValRepWith ct u.ty pv_h (Word.i64 addr) σ'.objs := by
        rw [hty_eq, valRepWith_iff, ite_eq_right (by rw [hvx_ns]; exact Bool.false_ne_true)]
        have hne_set : ¬(fs.set i py = [] ∧ hscal = []) := fun ⟨h0, _⟩ => by
          have hlen0 : fs.length = 0 :=
            (List.length_set (as := fs)).symm.trans (congrArg List.length h0)
          exact Nat.not_lt_zero i (hlen0 ▸ hi_p)
        exact ⟨addr, rfl, Or.inr ⟨hne_set, o',
          (list_mem_set_iff hidx).mpr (Or.inl rfl), haddr, ho'w, hotag, hotle, hosc,
          objFieldsRepWith_set hof' i hobj_y'⟩, fun _ => hev, fun ht => absurd ht hvx_nt⟩
      exact ⟨pv_h, .i64 addr, by dsimp only [rf']; unfold PValEnv.set; rw [ite_eq_left hux],
        by dsimp only [rf']; rw [hux, hty_eq]; exact henvh_x, hvr_x⟩
    · obtain ⟨pu, wu, hu0⟩ :=
        (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0'
      have hPu := hu0.1; have hHu := hu0.2.1
      rw [(RcCtx.get?_mem hg0).2] at hPu hHu
      have hvru' : ValRepWith ct u.ty pu wu σ'.objs :=
        valRepWith_mono_pred (P := fun a => a ≠ addr) hpres_p hchild_ne (hty_eq ▸ hu0.2.2.1)
          fun hns bvu hwu _ =>
            hlive_ne u0 (RcCtx.get?_mem hg0).1
              (fun h => hux ((RcCtx.get?_mem hg0).2.symm.trans (h.trans hxid)))
              hl0' ((Bool.not_eq_true' u0.ty.isScalar).mpr (Bool.eq_false_iff.mpr (hty_eq ▸ hns)))
              bvu ((RcCtx.get?_mem hg0).2 ▸ hwu ▸ hHu)
      exact ⟨pu, wu, by dsimp only [rf']; rw [pvalEnv_set_ne _ _ hux]; exact hPu,
        hty_eq ▸ hHu, hvru'⟩
private theorem oset_frame_step_ho {ct rt rf0 rf σ0 σ sm ρP rem wr rcr x i cidx y fs pscal py vx
    ctx1}
    (hchk : rf.ctx.checkExcl x "oset" = .ok ()) (hgx : rf.ctx.get? x = some vx)
    (hcons : rf.ctx.consumeArg y = .ok ctx1) (hy_init : argScalarInit sm y = true)
    (hvx_ns : vx.ty.isScalar = false) (hvx_nt : vx.ty ≠ .tagged)
    (hy_ok : ∀ yid, y = .var yid → ∃ vy, rf.ctx.get? yid = some vy ∧ vy.ty.isScalar = false ∧
      (rf.ctx.sharedPreds.all (·.2 != yid)) = true)
    (hρx : ρP x = some (.ctor cidx fs pscal)) (hρy : ρP.evalArg y = some py)
    (hi_p : i < fs.length) (hinv : PerceusHoInv ct rt rf0 σ0 sm ρP rf σ rem wr rcr) :
    ∃ (addr newF : BitVec 64) (idx : Nat) (hidx : idx < σ.objs.length)
      (_ : i < (σ.objs[idx]'hidx).fields.length) (rf' : RcFrame),
      let o := σ.objs[idx]'hidx
      rf.envH.getBV64? x = some addr ∧
      (rf.envH.evalArgAt y .tobject).bind Word.toBV64? = some newF ∧
      o.addr = addr ∧ o.tag ≤ 244 ∧
      PerceusHoInv ct rt rf0 σ0 sm (ρP.set x (.ctor cidx (fs.set i py) pscal)) rf'
        { σ with objs := σ.objs.set idx { o with fields := o.fields.set i newF } }
        rem wr rcr ∧
      rf'.envH = rf.envH ∧
      (∀ z ≠ x, (ρP.set x (.ctor cidx (fs.set i py) pscal)) z = ρP z ∧ rf'.envP z = rf.envP z) ∧
      rf'.extH = rf.extH ∧ rf.ctx.consumeArg y = .ok rf'.ctx := by
  have hrc_iff := rcInvWith_iff.mp hinv.rcInv
  obtain ⟨vx', hvx⟩ := checkExcl_facts hchk
  have hgx' : rf.ctx.get? x = some vx' := hvx.1; rw [hgx'] at hgx; cases hgx
  have hno := hvx.2.1; have hpers := hvx.2.2.1; have hrt := hvx.2.2.2.1
  have hown1 := hvx.2.2.2.2.1; have hex := hvx.2.2.2.2.2.1; have hlx := hvx.2.2.2.2.2.2
  obtain ⟨newF, hy⟩ := oset_eval_y hinv.rcInv hinv.shadow hcons hy_init hy_ok hρy
  obtain ⟨hscal, addr, idx, hidx, hcf⟩ := ctor_excl_obj_facts_ho hinv.rcInv hinv.clean hinv.shadow
    hinv.excl hgx' hno hpers hrt hown1 hex hlx hvx_ns hρx
  have hE_x := hcf.1; have henvh_x := hcf.2.2.1; have hgbv_x := hcf.2.2.2.1
  have hev := hcf.2.2.2.2.1; have haddr := hcf.2.2.2.2.2.1; have howf := hcf.2.2.2.2.2.2.1
  have hotag := hcf.2.2.2.2.2.2.2.1; have hotle := hcf.2.2.2.2.2.2.2.2.1
  have hflen := hcf.2.2.2.2.2.2.2.2.2.1; have hosc := hcf.2.2.2.2.2.2.2.2.2.2.1
  have horc1 := hcf.2.2.2.2.2.2.2.2.2.2.2.1; have hof := hcf.2.2.2.2.2.2.2.2.2.2.2.2
  have hi_o : i < (σ.objs[idx]'hidx).fields.length := hflen ▸ hi_p
  have hidx_e : idx < (eraseCloState σ).objs.length := by
    dsimp only [eraseCloState]; rw [List.length_map]; exact hidx
  have hne_clo : (σ.objs[idx]'hidx).tag ≠ closureTag :=
    Nat.ne_of_lt (Nat.lt_of_le_of_lt hotle (by decide : 244 < closureTag))
  have hget_e : (eraseCloState σ).objs[idx]'hidx_e = σ.objs[idx]'hidx :=
    (List.getElem_map _).trans (eraseCloObj_eq_self hne_clo)
  have her := hinv.erased
  let o := σ.objs[idx]'hidx; let oldF := o.fields[i]'hi_o
  let o' : LcnfObj := { o with fields := o.fields.set i newF }
  let σ' : HState := { σ with objs := σ.objs.set idx o' }
  let ghostH' := if oldF &&& 1#64 == 0#64 then oldF :: rf.ghostH else rf.ghostH
  let pv_h := PVal.ctor cidx (fs.set i py) hscal
  let rf' : RcFrame := {
    ctx := ctx1, envP := rf.envP.set x pv_h, envH := rf.envH, extH := rf.extH, ghostH := ghostH' }
  have hne_clo_new : o'.tag ≠ closureTag := hne_clo
  have her_st' : { eraseCloState σ with
      objs := (eraseCloState σ).objs.set idx
        { (eraseCloState σ).objs[idx]'hidx_e with
          fields := ((eraseCloState σ).objs[idx]'hidx_e).fields.set i newF } } =
      eraseCloState σ' := by
    simp only [hget_e]
    change { eraseCloState σ with objs := (eraseCloState σ).objs.set idx o' } = _
    dsimp only [σ', eraseCloState]; rw [List.map_set, eraseCloObj_eq_self hne_clo_new]
  have her_rf' : {
      ctx := ctx1,
      envP := (eraseCloFrame rf).envP.set x
        (.ctor cidx ((eraseCloPVals fs).set i (eraseCloPVal py)) hscal),
      envH := (eraseCloFrame rf).envH, extH := (eraseCloFrame rf).extH,
      ghostH := if (((eraseCloState σ).objs[idx]'hidx_e).fields[i]'(hget_e ▸ hi_o) &&&
          1#64 == 0#64) = true
        then ((eraseCloState σ).objs[idx]'hidx_e).fields[i]'(hget_e ▸ hi_o) ::
          (eraseCloFrame rf).ghostH
        else (eraseCloFrame rf).ghostH } = eraseCloFrame rf' := by
    have holdF_eq : ((eraseCloState σ).objs[idx]'hidx_e).fields[i]'(hget_e ▸ hi_o) = oldF := by
      simp only [oldF, o, hget_e]
    have hset_er : (eraseCloPVals fs).set i (eraseCloPVal py) = eraseCloPVals (fs.set i py) := by
      rw [eraseCloPVals_eq_map, eraseCloPVals_eq_map, List.map_set]
    rw [holdF_eq, hset_er]
    dsimp only [rf', pv_h, ghostH', eraseCloFrame]; rw [eraseCloEnvP_set]; rfl
  have her_objs : (eraseCloState σ).objs.set idx
      { (eraseCloState σ).objs[idx]'hidx_e with
        fields := ((eraseCloState σ).objs[idx]'hidx_e).fields.set i newF } =
      (eraseCloState σ').objs := congrArg HState.objs her_st'
  have her_gh : (if (((eraseCloState σ).objs[idx]'hidx_e).fields[i]'(hget_e ▸ hi_o) &&&
        1#64 == 0#64) = true
      then ((eraseCloState σ).objs[idx]'hidx_e).fields[i]'(hget_e ▸ hi_o) ::
        (eraseCloFrame rf).ghostH
      else (eraseCloFrame rf).ghostH) = (eraseCloFrame rf').ghostH :=
    congrArg RcFrame.ghostH her_rf'
  have hrc_st_e := oset_heap_rcInv
    (rf := eraseCloFrame rf) (rf0 := eraseCloFrame rf)
    (σ := eraseCloState σ) (σ0 := eraseCloState σ)
    (fs := eraseCloPVals fs) (hscal := hscal) (py := eraseCloPVal py)
    her.inv.rcInv her.inv.clean her.inv.po her.inv.norc her.inv.pcb her.inv.sth her.inv.hih
    her.inv.epres her.inv.sbv her.inv.excl
    hgx' hno hpers hrt hown1 hex hvx_ns hvx_nt henvh_x hev hidx_e
    (hget_e ▸ haddr) (hget_e ▸ horc1) (hget_e ▸ hotle) (hget_e ▸ hotag)
    (hget_e ▸ hi_o) (hget_e ▸ hosc) (hget_e ▸ objFieldsRep_eraseClo _ _ _ hof)
    hcons (objRep_eraseClo py newF σ.objs hy.2.1) ⟨hy.2.2.1, hy.2.2.2⟩
  dsimp only at hrc_st_e; rw [her_rf', her_st', her_objs, her_gh] at hrc_st_e
  have hstep_rc := oset_rcInvWith_step hidx hi_o hi_p hinv.rcInv hinv.clean hinv.po hinv.pcb
    hgx' hno hpers hrt hown1 hex hvx_ns hvx_nt henvh_x hev haddr howf hotag hotle hosc horc1 hof
    hcons hy.2.1 hy.2.2.1 hy.2.2.2 hrc_st_e.1
  have hdeq_lift : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
      ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
    intro q hq q' hq' hdeq_e
    have hqa : q'.addr = q.addr := by
      have h := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at h
    dsimp only [σ'] at hq'; rw [list_mem_set_iff hidx] at hq'
    rcases hq' with rfl | ⟨j, hj, _, rfl⟩
    · have hqo := obj_eq_of_addr_nodup hrc_iff.1.2 hq (List.getElem_mem hidx) hqa.symm
      rw [hqo, eraseCloObj_eq_self hne_clo, eraseCloObj_eq_self hne_clo_new] at hdeq_e
      rwa [hqo]
    · have hqj := obj_eq_of_addr_nodup hrc_iff.1.2 hq (List.getElem_mem hj) hqa.symm
      rw [hqj]; exact objDataEq_refl _ (hrc_iff.1.1.2.1 _ (List.getElem_mem hj))
  have hep_step : EntryPres rf σ rf' σ' :=
    entryPres_of_erased_step hrc_iff.1.1.2.1 hstep_rc.1 hdeq_lift hrc_st_e.2.2.2.2.2.2.2.1
  have hres' : ResStateInv σ' rem wr rcr := resStateInv_set_le_rc hinv.res hidx (Nat.le_refl _)
  have hshd' := shadowOk_set_same_shape (cidx := cidx) (fs' := fs.set i py) hinv.shadow
    (shadowOk_consumeArg hrc_iff.2.1 hinv.clean hcons hinv.shadow) hgx' hlx hρx hE_x
    (List.length_set (as := fs))
  exact ⟨addr, newF, idx, hidx, hi_o, rf', hgbv_x, hy.1, haddr, hotle,
    ⟨hstep_rc.2, hrc_st_e.2.1, hrc_st_e.2.2.1, hrc_st_e.2.2.2.1,
     parentChildBacked_eraseClo_iff.mp hrc_st_e.2.2.2.2.1, hrc_st_e.2.2.2.2.2.1,
     handlesInHeap_eraseCloObj_iff.mp hrc_st_e.2.2.2.2.2.2.1,
     entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hinv.epres hep_step,
     consumeArg_sharedBoolPreds hrc_iff.2.1 hinv.sbp hcons,
     exclCtorHeap_eraseCloFrame_iff.mp hrc_st_e.2.2.2.2.2.2.2.2.2, hinv.smWf, hshd', hres'⟩,
    rfl, fun z hzx => ⟨pvalEnv_set_ne ρP _ hzx, pvalEnv_set_ne rf.envP _ hzx⟩, rfl, hcons⟩
private theorem oset_step_ho {m retTy Δr Δh rt J Jp Q Xp Qh Xh jps rf0 rf σ0 σ sm ρP rem wr rcr
    x i y k}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.oset x i y k) = true) (hchk : rf.ctx.checkExcl x "oset" = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.oset x i y k))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx sm k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP' rf' σ' rem wr rcr →
      rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) ∧
        rf'.extH = rf.extH ∧ rf.ctx.consumeArg y = .ok rf'.ctx →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.oset x i y k) σ := by
  dsimp only [perceusHoCodeWf] at hwf
  cases hcons : rf.ctx.consumeArg y with
  | error _ => rw [hcons] at hwf; dsimp only at hwf; rw [Bool.and_false] at hwf; cases hwf
  | ok ctx1 =>
    rw [hcons] at hwf; dsimp only at hwf
    have hwf_k := band_r hwf; have hy_init := band_l (band_l hwf)
    have hxy_ok := band_r (band_l hwf)
    obtain ⟨cidx, fs, pscal, py, hpr'⟩ := prWpHo_oset_elim hcons hpr
    obtain ⟨vx, hvx⟩ := checkExcl_facts hchk
    have hxy_f : vx.ty.isScalar = false ∧ vx.ty ≠ .tagged ∧
        ∀ yid, y = .var yid → ∃ vy, rf.ctx.get? yid = some vy ∧ vy.ty.isScalar = false ∧
          (rf.ctx.sharedPreds.all (·.2 != yid)) = true := by
      cases y with
      | erased =>
        rw [hvx.1] at hxy_ok; dsimp only at hxy_ok
        exact ⟨(Bool.not_eq_true' _).mp (band_l hxy_ok),
          (fun h => by have h0 := band_r hxy_ok; rw [h] at h0; cases h0), fun _ h => nomatch h⟩
      | var yid =>
        rw [hvx.1] at hxy_ok; dsimp only at hxy_ok
        cases hgy : rf.ctx.get? yid with
        | none =>
          rw [hgy] at hxy_ok; dsimp only at hxy_ok; rw [Bool.and_false] at hxy_ok; cases hxy_ok
        | some vy =>
          rw [hgy] at hxy_ok; dsimp only at hxy_ok
          have hx1 := band_l hxy_ok; have hy1 := band_r hxy_ok
          exact ⟨(Bool.not_eq_true' _).mp (band_l hx1),
            (fun h => by have h0 := band_r hx1; rw [h] at h0; cases h0),
            fun _ h => by
              cases h; exact ⟨vy, hgy, (Bool.not_eq_true' _).mp (band_l hy1), band_r hy1⟩⟩
    obtain ⟨addr, newF, idx, hidx, hi_o, rf', hst⟩ := oset_frame_step_ho hchk hvx.1 hcons hy_init
      hxy_f.1 hxy_f.2.1 hxy_f.2.2 hpr'.1 hpr'.2.1 hpr'.2.2.1 hinv
    have hrel4 := hst.2.2.2.2.2.2.2.2
    have hctx_eq : rf'.ctx = ctx1 := by rw [hcons] at hrel4; exact (Except.ok.inj hrel4).symm
    exact hwp_oset_intro idx hidx hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hi_o
      (hst.2.2.2.2.2.1 ▸ hk (rf' := rf') (hctx_eq.symm ▸ hwf_k) (hctx_eq.symm ▸ hpr'.2.2.2)
        hst.2.2.2.2.1 ⟨hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hrel4⟩)
private theorem lt_add_of_pos_l {a b : Nat} (h : 0 < a) : b < a + b := by
  have h1 := Nat.add_lt_add_right h b; rw [Nat.zero_add] at h1; exact h1
private theorem sizeOf_let_k_lt (x : Nat) (ty : LcTy) (v : LcVal) (k : LcCode) :
    sizeOf k < sizeOf (LcCode.let_ x ty v k) := LcCode.let_.sizeOf_spec x ty v k ▸ lt_add_of_pos_l
  (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _)
private theorem sizeOf_jp_body_lt (j : Nat) (ps : List LcParam) (body k : LcCode) :
    sizeOf body < sizeOf (LcCode.jp j ps body k) := LcCode.jp.sizeOf_spec j ps body k ▸
  Nat.lt_of_lt_of_le (lt_add_of_pos_l (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _))
    (Nat.le_add_right _ _)
private theorem sizeOf_jp_k_lt (j : Nat) (ps : List LcParam) (body k : LcCode) :
    sizeOf k < sizeOf (LcCode.jp j ps body k) := LcCode.jp.sizeOf_spec j ps body k ▸ lt_add_of_pos_l
  (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _)
private theorem sizeOf_cases_b_lt {x : Nat} {alts : List (LcPat × LcCode)} {pat : LcPat}
    {b : LcCode} (hmem : (pat, b) ∈ alts) : sizeOf b < sizeOf (LcCode.cases x alts) := by
  rw [LcCode.cases.sizeOf_spec]
  have h1 := List.sizeOf_lt_of_mem hmem; rw [Prod.mk.sizeOf_spec] at h1
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h1)
    (lt_add_of_pos_l (Nat.add_pos_left Nat.zero_lt_one _))
private theorem sizeOf_inc_k_lt (x n : Nat) (chk : Bool) (k : LcCode) :
    sizeOf k < sizeOf (LcCode.inc x n chk k) := LcCode.inc.sizeOf_spec x n chk k ▸ lt_add_of_pos_l
  (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _)
private theorem sizeOf_dec_k_lt (x n : Nat) (chk : Bool) (k : LcCode) :
    sizeOf k < sizeOf (LcCode.dec x n chk k) := LcCode.dec.sizeOf_spec x n chk k ▸ lt_add_of_pos_l
  (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _)
private theorem sizeOf_del_k_lt (x : Nat) (k : LcCode) :
    sizeOf k < sizeOf (LcCode.del x k) :=
  LcCode.del.sizeOf_spec x k ▸ lt_add_of_pos_l (Nat.add_pos_left Nat.zero_lt_one _)
private theorem sizeOf_oset_k_lt (x i : Nat) (y : LcArg) (k : LcCode) :
    sizeOf k < sizeOf (LcCode.oset x i y k) := LcCode.oset.sizeOf_spec x i y k ▸ lt_add_of_pos_l
  (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _)
private theorem sizeOf_uset_k_lt (x i y : Nat) (k : LcCode) :
    sizeOf k < sizeOf (LcCode.uset x i y k) := LcCode.uset.sizeOf_spec x i y k ▸ lt_add_of_pos_l
  (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _)
private theorem sizeOf_sset_k_lt (x n off y : Nat) (ty : LcTy) (k : LcCode) :
    sizeOf k < sizeOf (LcCode.sset x n off y ty k) := LcCode.sset.sizeOf_spec x n off y ty k ▸
  lt_add_of_pos_l (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left
    (Nat.add_pos_left Nat.zero_lt_one _) _) _) _) _)
private theorem sizeOf_setTag_k_lt (x cidx : Nat) (k : LcCode) :
    sizeOf k < sizeOf (LcCode.setTag x cidx k) := LcCode.setTag.sizeOf_spec x cidx k ▸
  lt_add_of_pos_l (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)
private theorem inc_step_ho_wrap {m retTy Δr Δh rt Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem
    wr rcr x n chk k jumps}
    (hcc : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx (.inc x n chk k) =
      .ok jumps)
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
      (.inc x n chk k) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP
      rem wr rcr Qp Xp (.inc x n chk k))
    (hinv : PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr)
    (hjp : JpHoCtxInv (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf ρP jumps (.inc x n chk k))
    (hrec : ∀ {rf' σ' rcr'},
      checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf'.ctx k = .ok jumps →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf'.ctx sm k =
        true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf'.ctx Jp ρP
        rem wr rcr' Qp Xp k →
      PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf' σ' rem wr rcr' →
      JpHoCtxInv (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf' ρP jumps k →
      HWp Δh rt retTy Jh rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.inc x n chk k) σ := by
  have hnd0 := hinv.nodup
  obtain ⟨v0, hgx0, hvl0, hcc0⟩ := checkCode_inc_ctx hcc
  refine inc_step_ho hwf hpr hinv.rcInv hinv.clean hinv.po hinv.norc hinv.pcb hinv.sth
    hinv.hih hinv.epres hinv.res ?_
  rintro ⟨ctx', envP', envH', extH', ghostH'⟩ σ' rcr' hwf' hpr'
    hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hres' ⟨rfl, rfl, rfl, hctx_rel⟩
  dsimp only at hctx_rel
  rcases hctx_rel with ⟨v, hgx, hskip, hctx_eq⟩ | ⟨v, hgx, hnskip, hput⟩
  · rw [hgx0] at hgx; cases hgx
    have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx k = .ok jumps := by
      rw [ite_eq_left hskip] at hcc0; exact hcc0
    exact hrec (hctx_eq ▸ hcc') hwf' hpr'
      ⟨hrc', hcl', hpo', hno', hpcb', hsth', hhih', hep', hctx_eq ▸ hinv.sbp,
       hctx_eq ▸ hinv.excl, hinv.smWf, hctx_eq ▸ hinv.shadow, hres'⟩
      ⟨hctx_eq ▸ hjp.scope,
       jpsOkWith_ctx_step hjp.ok (hctx_eq ▸ ⟨fun _ => ⟨rfl, id⟩, fun _ h => h⟩) (fun _ h => h),
       hjp.noMut, hjp.pbody⟩
  · rw [hgx0] at hgx; cases hgx
    have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
      rw [ite_eq_right (by rw [hnskip]; exact Bool.false_ne_true), ← hput] at hcc0; exact hcc0
    have hv_mem := (RcCtx.get?_mem hgx0).1
    have hctx_props :
        (∀ z, Option.map RcVar.ty (ctx'.get? z) = Option.map RcVar.ty (rf.ctx.get? z) ∧
          (Option.map RcVar.isLive (ctx'.get? z) = some true →
            Option.map RcVar.isLive (rf.ctx.get? z) = some true)) ∧
        (∀ p, p ∈ ctx'.sharedPreds → p ∈ rf.ctx.sharedPreds) := by
      refine ⟨fun z => ?_, fun p hp => by rw [hput] at hp; exact hp⟩
      rw [hput]
      by_cases hzx : z = v0.id
      · rw [hzx, get?_put_self rf.ctx hnd0 _, rcCtx_get?_of_mem hnd0 hv_mem]
        exact ⟨rfl, fun _ => by rw [Option.map_some, hvl0]⟩
      · have hne := get?_put_ne rf.ctx hnd0
          (v := { v0 with owned := v0.owned + n, excl := false }) hzx
        exact ⟨by rw [hne], by rw [hne]; exact id⟩
    exact hrec hcc' hwf' hpr'
      ⟨hrc', hcl', hpo', hno', hpcb', hsth', hhih', hep',
       hput ▸ sharedBoolPreds_put_eq_noRc hnd0 hinv.sbp hv_mem rfl rfl,
       hput ▸ exclCtorHeap_put_exclFalse hnd0 hinv.excl rfl, hinv.smWf,
       hput ▸ shadowOk_put_live hnd0 hinv.shadow hv_mem rfl (fun _ => hvl0), hres'⟩
      ⟨hput ▸ jpsScopeIn_put hnd0 hjp.scope,
       jpsOkWith_ctx_step hjp.ok hctx_props (fun _ h => h), hjp.noMut, hjp.pbody⟩
private theorem perceus_code_sim_ho {m retTy Δr Δh rt Qp Xp Qh Xh rf0 σ0}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (hcompat : PRCallCompatHo m (modCloTab m) Δr Δh)
    (hq : ∀ {r rw σ' rf' rem' wr' rcr'},
      Qp r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
      ValRepWith (modCloTab m) retTy r rw σ'.objs →
      (¬retTy.isScalar = true → ¬retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
      HandlesRcSound (retHandles retTy rw ++ rf'.extH ++ rf'.ghostH) σ'.objs →
      EntryPres rf0 σ0 rf' σ' → Qh rw σ')
    (hx : ∀ {c rem' wr' rcr' σ'}, Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ') :
    ∀ (sz : Nat) (c : LcCode), sizeOf c = sz →
      ∀ {Jh Jp jpsOk rf σ sm ρP rem wr rcr jumps},
        checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx c = .ok jumps →
        perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf.ctx sm c =
          true →
        PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP
          rem wr rcr Qp Xp c →
        PerceusHoInv (modCloTab m) rt rf0 σ0 sm ρP rf σ rem wr rcr →
        JpHoCtxInv (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf ρP jumps c →
        HWp Δh rt retTy Jh rf.envH Qh Xh c σ := by
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ih =>
    intro c hsz
    cases c with
    | unreach =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ hpr _ _
      dsimp only [PRWpHo] at hpr; dsimp only [HWp]; exact hx hpr
    | ret a =>
      intro _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hinv _
      exact ret_step_ho hcc hwf hpr hinv hq
    | jmp j as =>
      intro _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      exact jmp_step_ho hcc hwf hpr hinv hjp
    | let_ x ty v k =>
      intro _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      exact let_step_ho hmwf hcompat hcc hwf hpr hinv hjp hx
        fun hcc' hwf' hpr' hinv' hjp' =>
          ih (sizeOf k) (hsz ▸ sizeOf_let_k_lt x ty v k) k rfl hcc' hwf' hpr' hinv' hjp'
    | jp j ps body k =>
      intro _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      exact jp_step_ho hcc hwf hpr hinv hjp
        (fun hccB hwfB hprB hinvB hjpB =>
          ih (sizeOf body) (hsz ▸ sizeOf_jp_body_lt j ps body k) body rfl
            hccB hwfB hprB hinvB hjpB)
        (fun hccK hwfK hprK hjpK =>
          ih (sizeOf k) (hsz ▸ sizeOf_jp_k_lt j ps body k) k rfl hccK hwfK hprK hinv hjpK)
    | cases x alts =>
      intro _ _ _ rf _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      have hclv_x : rf.ctx.checkLive x = .ok () := by
        dsimp only [checkCode] at hcc
        cases hclv : rf.ctx.checkLive x with
        | error _ => rw [hclv] at hcc; cases hcc
        | ok _ => rfl
      refine cases_step_ho hwf hclv_x hpr hinv ?_
      intro b ctx' rf' ⟨pat, hmem, hctx_eq⟩ hbw hbp hinv'
      obtain ⟨jb, hjb_ok, hjb_sub⟩ := checkCode_cases_branch hcc hmem
      have hcb := casesBranchCtx_props (env := mkRcModEnv m) hinv.nodup
        (fun v hv => by
          obtain ⟨v0, hg0, hl0⟩ := checkLive_facts hclv_x
          rw [hv] at hg0; cases hg0; exact hl0)
        ((rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) pat
      exact ih (sizeOf b) (hsz ▸ sizeOf_cases_b_lt hmem) b rfl (rf := rf')
        (by dsimp only [rf']; rw [hctx_eq]; exact hjb_ok) hbw hbp hinv'
        ⟨by change JpsScopeIn _ ctx'; rw [hctx_eq]; exact jpsScopeIn_mono hjp.scope hcb.2,
         jpsOkWith_ctx_step (ghostH' := rf.ghostH) hjp.ok (hctx_eq ▸ hcb.1) hjb_sub,
         fun e he => jpAltsLiveNoMut_mem (hjp.noMut e he) hmem, hjp.pbody⟩
    | inc x n chk k =>
      intro _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      exact inc_step_ho_wrap hcc hwf hpr hinv hjp
        (ih (sizeOf k) (hsz ▸ sizeOf_inc_k_lt x n chk k) k rfl)
    | dec x n chk k =>
      intro _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      dsimp only [checkCode] at hcc
      obtain ⟨ctx0, hcons0, hcc0⟩ := except_bind_ok hcc
      refine dec_step_ho hwf hpr hinv ?_
      rintro ⟨ctx', envP', envH', extH', ghostH'⟩ σ' hwf' hpr' hinv' ⟨rfl, rfl, rfl, hcons⟩
      dsimp only at hcons
      exact ih (sizeOf k) (hsz ▸ sizeOf_dec_k_lt x n chk k) k rfl
        (by rw [hcons0] at hcons; cases hcons; exact hcc0) hwf' hpr' hinv'
        (hjp.consumeVarStep hinv.nodup hcons fun _ => rfl)
    | del x k =>
      intro _ _ _ _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      have hnd0 := hinv.nodup; dsimp only [checkCode] at hcc
      obtain ⟨_, hchk, hrest⟩ := except_bind_ok hcc
      obtain ⟨ctx0, hcons0, hcc0⟩ := except_bind_ok hrest
      refine del_step_ho hwf hchk hpr hinv.rcInv hinv.clean hinv.po hinv.norc hinv.pcb hinv.sth
        hinv.hih hinv.epres hinv.res ?_
      rintro ⟨ctx', envP', envH', extH', ghostH'⟩ σ' hwf' hpr'
        hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hres' ⟨rfl, rfl, rfl, hcons⟩
      dsimp only at hcons
      exact ih (sizeOf k) (hsz ▸ sizeOf_del_k_lt x k) k rfl
        (by rw [hcons0] at hcons; cases hcons; exact hcc0) hwf' hpr'
        ⟨hrc', hcl', hpo', hno', hpcb', hsth', hhih', hep',
         sharedBoolPreds_consumeVar hnd0 hinv.sbp hcons,
         exclCtorHeap_consumeVar hnd0 hinv.clean hcons hinv.excl, shadowSmWf_filter_ne hinv.smWf,
         shadowOk_filter_del hnd0 hinv.clean hchk hcons hinv.shadow, hres'⟩
        (hjp.consumeVarStep hnd0 hcons fun _ => rfl)
    | oset x i y k =>
      intro _ _ jpsOk _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      dsimp only [checkCode] at hcc
      obtain ⟨_, hchk, hrest⟩ := except_bind_ok hcc
      obtain ⟨ctx1, hcons1, hcc1⟩ := except_bind_ok hrest
      refine oset_step_ho hwf hchk hpr hinv ?_
      intro rf' σ' ρP' hwf' hpr' hinv' hrel
      have hmi := pushMutVar_info x jpsOk
      have hce : rf'.ctx = ctx1 := by
        have h0 := hrel.2.2.2; rw [hcons1] at h0; exact (Except.ok.inj h0).symm
      exact ih (sizeOf k) (hsz ▸ sizeOf_oset_k_lt x i y k) k rfl
        (hmi ▸ hce ▸ hcc1) (hmi ▸ hwf') (hmi ▸ hpr') hinv'
        (hjp.consumeArgMut hinv.nodup hinv.clean hrel fun _ => rfl)
    | uset x i y k =>
      intro _ _ jpsOk _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      obtain ⟨hchk, hclv, hcc1⟩ := checkCode_uset_unwrap hcc
      refine uset_step_ho hwf hchk hclv hpr hinv ?_
      intro rf' σ' ρP' hwf' hpr' hinv' hrel
      have hmi := pushMutVar_info x jpsOk
      exact ih (sizeOf k) (hsz ▸ sizeOf_uset_k_lt x i y k) k rfl
        (hmi ▸ hrel.1 ▸ hcc1) (hmi ▸ hwf') (hmi ▸ hpr') hinv' (hjp.sameCtxMut hrel fun _ => rfl)
    | sset x n off y ty k =>
      intro _ _ jpsOk _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      obtain ⟨hchk, hclv, hcc1⟩ := checkCode_sset_unwrap hcc
      refine sset_step_ho hwf hchk hclv hpr hinv ?_
      intro rf' σ' ρP' hwf' hpr' hinv' hrel
      have hmi := pushMutVar_info x jpsOk
      exact ih (sizeOf k) (hsz ▸ sizeOf_sset_k_lt x n off y ty k) k rfl
        (hmi ▸ hrel.1 ▸ hcc1) (hmi ▸ hwf') (hmi ▸ hpr') hinv' (hjp.sameCtxMut hrel fun _ => rfl)
    | setTag x cidx k =>
      intro _ _ jpsOk _ _ _ _ _ _ _ _ hcc hwf hpr hinv hjp
      obtain ⟨hchk, hcc1⟩ := checkCode_setTag_unwrap hcc
      refine setTag_step_ho hwf hchk hpr hinv ?_
      intro rf' σ' ρP' hwf' hpr' hinv' hrel
      have hmi := pushMutVar_info x jpsOk
      exact ih (sizeOf k) (hsz ▸ sizeOf_setTag_k_lt x cidx k) k rfl
        (hmi ▸ hrel.1 ▸ hcc1) (hmi ▸ hwf') (hmi ▸ hpr') hinv' (hjp.sameCtxMut hrel fun _ => rfl)
private theorem perceus_decl_ok_res_ho {m Δr Δh} (hrc : RcCheck m = true)
    (hmwf : perceusHoModWf m = true) (hcompat : PRCallCompatHo m (modCloTab m) Δr Δh)
    {d} (hd : d ∈ m.decls) {rt0 rt pvs as extH ghostH σ rem wr rcr Pr Er Q X}
    (_h_len : pvs.length = d.params.length) (h_match : paramsMatch d.params as)
    (h_rc : RcInvWith (modCloTab m) rt0 (entryRcFrame d pvs as extH ghostH) σ)
    (h_hih : HandlesInHeap (extH ++ ghostH) σ.objs)
    (h_res : ResStateInv σ rem wr rcr) (h_inv : HInv rt σ)
    (h_pr : PRWpHo m (mkRcModEnv m) (modCloTab m) d.retTy Δr []
      (RcCtx.mk [] [] |>.bindParams d.params) PResJEnv.empty
      (PValEnv.empty.bindAll d.params pvs) rem wr rcr Pr Er d.body)
    (hq : ∀ r rw σ' rem' wr' rcr',
      Pr r rem' wr' rcr' → HeapClean rt0 σ' → ResStateInv σ' rem' wr' rcr' →
      ValRepWith (modCloTab m) d.retTy r rw σ'.objs →
      (¬d.retTy.isScalar = true → ¬d.retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
      HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
      CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' → Q rw σ')
    (hx : ∀ c rem' wr' rcr' σ', Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ') :
    HWp Δh rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ := by
  obtain ⟨_, _, _, hmod⟩ := perceusHoModWf_facts hmwf; have hd_f := hmod d hd
  have hmwf' : ∀ d0 ∈ m.decls, !isPrimName d0.name = true ∧ (d0.params.map LcParam.id).Nodup :=
    fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.2.1⟩
  obtain ⟨jumps, hcc⟩ := rcCheck_decl_checkCode hrc hd
  let rf0 := entryRcFrame d pvs as extH ghostH
  have hrc' : RcInvWith (modCloTab m) rt rf0 σ := rcInvWith_swap_rt h_rc h_inv
  have hrc'_iff := rcInvWith_iff.mp hrc'
  exact perceus_code_sim_ho hmwf' hcompat (rf0 := rf0) (σ0 := σ)
    (fun hPr hc' hres' hvr hno hsnd hep' =>
      hq _ _ _ _ _ _ hPr (heapClean_swap_rt hc' (rcInvWith_iff.mp h_rc).1.1.1.2.1) hres' hvr hno
        (handlesRcSound_entryPres_shrink hep' hsnd)
        (entryPres_to_callPreserve hd_f.2.2.1 h_match hep'))
    (fun hEr => hx _ _ _ _ _ hEr) (sizeOf d.body) d.body rfl
    (rf := rf0) (σ := σ) (sm := []) (jpsOk := []) hcc hd_f.2.2.2 h_pr
    ⟨hrc', (entryRcFrame_clean d).1, parentsOwned_entry d.params hd_f.2.2.1,
     noRcCorrect_init d.params, parentChildBacked_init d pvs as extH ghostH,
     sharedTargetsHeap_init d.params rf0.envP rf0.envH extH ghostH, h_hih,
     entryPres_refl rf0 σ hrc'_iff.1.1.2.1 hrc'_iff.1.2, sharedBoolPreds_init d.params,
     exclCtorHeap_init d.params rf0.envP rf0.envH extH ghostH, List.nodup_nil,
     fun _ _ _ => rfl, h_res⟩
    ⟨⟨List.nodup_nil, fun _ h => nomatch h⟩, (fun _ h => nomatch h),
     (fun _ h => nomatch h), fun _ h => nomatch h⟩
private theorem prCallCompatHo_of_hOfPRHo {m : LcModule} {Δr : PResEnv} :
    PRCallCompatHo m (modCloTab m) Δr (hOfPRHo m Δr) :=
  ⟨fun rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hΔr =>
    ⟨fun rw σ' => CallPostOkHo (modCloTab m) rt d (calleeRf.extH ++ calleeRf.ghostH)
        (nonScalarWords d.params ws) σ σ' rw P,
     fun c σ' => CallExcOk rt σ' c E,
     Or.inl ⟨rt, d, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, P, E,
      hd, rfl, hrf ▸ hrc, hhih, hres, hpvs, hΔr,
      fun r _ _ rem' wr' rcr' hP hc' hres' hvr hno hsnd hcpres =>
        ⟨r, rem', wr', rcr', hP, hc', hvr, hno, List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
      fun c rem' wr' rcr' _ hE => ⟨c, rem', wr', rcr', hE, rfl⟩⟩,
     fun _ _ h => h, fun _ _ h => h⟩,
   fun f _ _ _ _ h => Or.inr (Or.inl ⟨f, rfl, h⟩),
   fun n _ _ _ _ h => Or.inr (Or.inr ⟨n, rfl, h⟩)⟩
private theorem prCallCompatHo_of_hOfPRHoIdx {m : LcModule} {Δr : Nat → PResEnv} :
    ∀ (k' : Nat), PRCallCompatHo m (modCloTab m)
      (match k' with | 0 => PResEnv.bot | k'' + 1 => Δr k'') (hOfPRHoIdx m Δr k')
  | 0 =>
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h,
     fun f _ _ _ _ h => Or.inr (Or.inl ⟨f, rfl, h⟩),
     fun n _ _ _ _ h => Or.inr (Or.inr ⟨n, rfl, h⟩)⟩
  | _ + 1 => prCallCompatHo_of_hOfPRHo
private theorem perceus_sound_res_ho_core {m Δr_in Δr_cal Δh}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true)
    (hcompat : PRCallCompatHo m (modCloTab m) Δr_cal Δh) {d} (hd : d ∈ m.decls)
    (hpres_d : ∀ pvs rem₀ wr₀ rcr₀ Pr Er, pvs.length = d.params.length →
      Δr_in d.name pvs rem₀ wr₀ rcr₀ Pr Er →
      PRWpHo m (mkRcModEnv m) (modCloTab m) d.retTy Δr_cal []
        (RcCtx.mk [] [] |>.bindParams d.params) PResJEnv.empty
        (PValEnv.empty.bindAll d.params pvs) rem₀ wr₀ rcr₀ Pr Er d.body)
    {rt as σ Q X} (hinv : HInv rt σ) (hmatch : paramsMatch d.params as)
    (hspec : hOfPRHo m Δr_in d.name as σ Q X) :
    HWp Δh rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ := by
  obtain ⟨hnd, _, _, hmod⟩ := perceusHoModWf_facts hmwf
  have hnotRes := not_isReservedHoSym_ne (hmod d hd).2.1
  rcases hspec with hdecl | ⟨f, hbad, _⟩ | ⟨n, hbad, _⟩
  · rcases hdecl with ⟨rt0, d', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er, h⟩
    obtain rfl : d = d' := (mod_decl_unique hnd hd h.1 h.2.1).symm
    exact perceus_decl_ok_res_ho hrc hmwf hcompat hd h.2.2.2.2.2.1 hmatch h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 hinv (hpres_d pvs rem₀ wr₀ rcr₀ Pr Er h.2.2.2.2.2.1 h.2.2.2.2.2.2.1)
      h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
  · exact False.elim (hnotRes.2 f hbad)
  · exact False.elim (hnotRes.1 n hbad)

/-- Higher-order resource-aware Perceus soundness for acyclic / fixed-contract modules. -/
public theorem perceus_sound_res_ho {m : LcModule} {Δr : PResEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true) (hpres : PResOkHo Δr m) :
    HModuleOk (hOfPRHo m Δr) m :=
  fun d hd _ _ _ _ _ hinv hmatch hspec =>
    perceus_sound_res_ho_core hrc hmwf prCallCompatHo_of_hOfPRHo hd (hpres d hd) hinv hmatch hspec

/-- Higher-order resource-aware Perceus soundness for measure-indexed / recursive modules. -/
public theorem perceus_sound_res_ho_idx {m : LcModule} {Δr : Nat → PResEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true) (hpres : PResOkHoIdx Δr m) :
    HModuleOkIdx (hOfPRHoIdx m Δr) m := by
  refine ⟨hOfPRHoIdx_le hpres.1, fun k d hd rt as σ Q X hinv hmatch hspec => ?_⟩
  cases k with
  | zero =>
    obtain ⟨_, _, _, hmod⟩ := perceusHoModWf_facts hmwf
    have hnotRes := not_isReservedHoSym_ne (hmod d hd).2.1
    rcases hspec with hdecl | ⟨f, hbad, _⟩ | ⟨n, hbad, _⟩
    · exact False.elim hdecl
    · exact False.elim (hnotRes.2 f hbad)
    · exact False.elim (hnotRes.1 n hbad)
  | succ k' =>
    exact perceus_sound_res_ho_core hrc hmwf (prCallCompatHo_of_hOfPRHoIdx k') hd
      (hpres.2 k' d hd) hinv hmatch hspec
private theorem prCallCompatHo_of_hOfPHo {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hpres : PResOkHo Δr m) :
    PRCallCompatHo m (modCloTab m) (combinedPRes Δp Δr) (hOfPHo m Δp) :=
  ⟨fun rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hcomb =>
    hcomb.elim fun Qp h => h.elim fun Xp h => h.elim fun Pr h => h.elim fun Er h =>
      ⟨fun rw σ' => CallPostOkHo (modCloTab m) rt d (calleeRf.extH ++ calleeRf.ghostH)
          (nonScalarWords d.params ws) σ σ' rw P,
       fun c σ' => CallExcOk rt σ' c E,
       Or.inl ⟨rt, d, Δr, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, Qp, Xp, Pr, Er,
        hd, rfl, hpres, hrf ▸ hrc, hhih, hres, hpvs, h.1, h.2.1,
        fun r _ _ rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcpres =>
          ⟨r, rem', wr', rcr', h.2.2.1 r rem' wr' rcr' hqp hpr, hc', hvr, hno,
           List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
        fun c rem' wr' rcr' _ hxp her =>
          ⟨c, rem', wr', rcr', h.2.2.2 c rem' wr' rcr' hxp her, rfl⟩⟩,
       fun _ _ h => h, fun _ _ h => h⟩,
   fun f _ _ _ _ h => Or.inr (Or.inl ⟨f, rfl, h⟩),
   fun n _ _ _ _ h => Or.inr (Or.inr ⟨n, Δr, rfl, hpres, h⟩)⟩
private theorem prCallCompatHo_of_hOfPHoIdx {m : LcModule} {Δp : Nat → PEnv} {Δr : Nat → PResEnv}
    (hpres : PResOkHoIdx Δr m) : ∀ (k' : Nat), PRCallCompatHo m (modCloTab m)
      (combinedPRes (match k' with | 0 => PEnv.bot | k'' + 1 => Δp k'')
        (match k' with | 0 => PResEnv.bot | k'' + 1 => Δr k''))
      (hOfPHoIdx m Δp k')
  | 0 =>
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcomb =>
      hcomb.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => False.elim h.1,
     fun f _ _ _ _ h => Or.inr (Or.inl ⟨f, rfl, h⟩),
     fun n _ _ _ _ h => Or.inr (Or.inr ⟨n, Δr, rfl, hpres, h⟩)⟩
  | _ + 1 =>
    ⟨fun rt d calleeRf σ pvs ws rem wr rcr P E hd hrf hpvs _ hrc _ _ hhih hres hcomb =>
      hcomb.elim fun Qp h => h.elim fun Xp h => h.elim fun Pr h => h.elim fun Er h =>
        ⟨fun rw σ' => CallPostOkHo (modCloTab m) rt d (calleeRf.extH ++ calleeRf.ghostH)
            (nonScalarWords d.params ws) σ σ' rw P,
         fun c σ' => CallExcOk rt σ' c E,
         Or.inl ⟨rt, d, Δr, pvs, calleeRf.extH, calleeRf.ghostH, rem, wr, rcr, Qp, Xp, Pr, Er,
          hd, rfl, hpres, hrf ▸ hrc, hhih, hres, hpvs, h.1, h.2.1,
          fun r _ _ rem' wr' rcr' hqp hpr hc' hres' hvr hno hsnd hcpres =>
            ⟨r, rem', wr', rcr', h.2.2.1 r rem' wr' rcr' hqp hpr, hc', hvr, hno,
             List.append_assoc _ _ _ ▸ hsnd, hcpres, hres'⟩,
          fun c rem' wr' rcr' _ hxp her =>
            ⟨c, rem', wr', rcr', h.2.2.2 c rem' wr' rcr' hxp her, rfl⟩⟩,
         fun _ _ h => h, fun _ _ h => h⟩,
     fun f _ _ _ _ h => Or.inr (Or.inl ⟨f, rfl, h⟩),
     fun n _ _ _ _ h => Or.inr (Or.inr ⟨n, Δr, rfl, hpres, h⟩)⟩

/-- **Top-level Higher-Order Perceus Soundness (`perceus_sound_ho`)**:
if `m` passes `RcCheck`, `perceusHoModWf`, and pure `PModuleOk Δp m`,
then `m` satisfies Tier-H `HModuleOk (hOfPHo m Δp) m` (supporting `.pap`, `.ap`, and closures). -/
public theorem perceus_sound_ho {m : LcModule} {Δp : PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true) (hpure : PModuleOk Δp m) :
    HModuleOk (hOfPHo m Δp) m := by
  intro d hd rt as σ Q X hinv hmatch hspec
  obtain ⟨hnd, _, _, hmod⟩ := perceusHoModWf_facts hmwf
  have hnotRes := not_isReservedHoSym_ne (hmod d hd).2.1
  rcases hspec with hdecl | ⟨f, hbad, _⟩ | ⟨n, _, hbad, _⟩
  · rcases hdecl with ⟨rt0, d', Δr', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er, h⟩
    obtain rfl : d = d' := (mod_decl_unique hnd hd h.1 h.2.1).symm
    obtain ⟨_, hcc⟩ := rcCheck_decl_checkCode hrc hd
    have hlen := h.2.2.2.2.2.2.1
    have hpr := PWp_PRWpHo_combine (fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.2.1⟩)
      d.body (Jc := PResJEnv.empty) hcc (hmod d hd).2.2.2 (fun _ h0 => nomatch h0)
      (hpure d hd pvs Qp Xp hlen h.2.2.2.2.2.2.2.1)
      (h.2.2.1 d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen h.2.2.2.2.2.2.2.2.1)
    exact perceus_decl_ok_res_ho hrc hmwf (prCallCompatHo_of_hOfPHo h.2.2.1) hd hlen hmatch
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 hinv hpr
      (fun r rw σ' rem' wr' rcr' ⟨hqp, hpr_ok⟩ =>
        h.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' hqp hpr_ok)
      (fun c rem' wr' rcr' σ' ⟨hxp, her⟩ => h.2.2.2.2.2.2.2.2.2.2 c rem' wr' rcr' σ' hxp her)
  · exact False.elim (hnotRes.2 f hbad)
  · exact False.elim (hnotRes.1 n hbad)

/-- **Top-level Indexed Higher-Order Perceus Soundness (`perceus_sound_ho_idx`)**:
measure-indexed soundness for recursive higher-order modules `PModuleOkIdx Δp m`. -/
public theorem perceus_sound_ho_idx {m : LcModule} {Δp : Nat → PEnv}
    (hrc : RcCheck m = true) (hmwf : perceusHoModWf m = true) (hpure : PModuleOkIdx Δp m) :
    HModuleOkIdx (hOfPHoIdx m Δp) m := by
  refine ⟨hOfPHoIdx_le hpure.1, fun k d hd rt as σ Q X hinv hmatch hspec => ?_⟩
  obtain ⟨hnd, _, _, hmod⟩ := perceusHoModWf_facts hmwf
  have hnotRes := not_isReservedHoSym_ne (hmod d hd).2.1
  rcases hspec with hdecl | ⟨f, hbad, _⟩ | ⟨n, _, hbad, _⟩
  · cases k with
    | zero => exact False.elim hdecl
    | succ k' =>
      rcases hdecl with ⟨rt0, d', Δr', pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er, h⟩
      obtain rfl : d = d' := (mod_decl_unique hnd hd h.1 h.2.1).symm
      obtain ⟨_, hcc⟩ := rcCheck_decl_checkCode hrc hd
      have hlen := h.2.2.2.2.2.2.1
      have hpr := PWp_PRWpHo_combine (fun d0 hd0 => ⟨(hmod d0 hd0).1, (hmod d0 hd0).2.2.1⟩)
        d.body (Jc := PResJEnv.empty) hcc (hmod d hd).2.2.2 (fun _ h0 => nomatch h0)
        (hpure.2 k' d hd pvs Qp Xp hlen h.2.2.2.2.2.2.2.1)
        (h.2.2.1.2 k' d hd pvs rem₀ wr₀ rcr₀ Pr Er hlen h.2.2.2.2.2.2.2.2.1)
      exact perceus_decl_ok_res_ho hrc hmwf (prCallCompatHo_of_hOfPHoIdx h.2.2.1 k') hd hlen
        hmatch h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 hinv hpr
        (fun r rw σ' rem' wr' rcr' ⟨hqp, hpr_ok⟩ =>
          h.2.2.2.2.2.2.2.2.2.1 r rw σ' rem' wr' rcr' hqp hpr_ok)
        (fun c rem' wr' rcr' σ' ⟨hxp, her⟩ => h.2.2.2.2.2.2.2.2.2.2 c rem' wr' rcr' σ' hxp her)
  · exact False.elim (hnotRes.2 f hbad)
  · exact False.elim (hnotRes.1 n hbad)

end LeanQbe.T.LeanLCNF.Sem
