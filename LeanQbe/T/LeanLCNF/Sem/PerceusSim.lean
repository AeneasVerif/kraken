module
public import LeanQbe.T.LeanLCNF.Sem.PerceusCases
public import LeanQbe.T.LeanLCNF.Sem.PerceusInc
public import LeanQbe.T.LeanLCNF.Sem.PerceusDec
public import LeanQbe.T.LeanLCNF.Sem.PerceusDel
public import LeanQbe.T.LeanLCNF.Sem.PerceusMut
public import LeanQbe.T.LeanLCNF.Sem.PerceusJp
public import LeanQbe.T.LeanLCNF.Sem.PerceusLet
public import LeanQbe.T.LeanLCNF.Sem.ClosuresAux
set_option autoImplicit false
namespace LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
public section
theorem localHandles_eq_nil_of_checkNoLeaks {ctx : RcCtx} {envH : HValEnv}
    (hnl : ctx.checkNoLeaks [] = .ok ()) : localHandles ctx envH = [] := by
  have hspec := checkNoLeaks_spec hnl
  have hvh : ∀ v ∈ ctx.vars, varHandles envH v = [] := fun v hv => by
    have hflg := hspec v hv (by simp)
    unfold varHandles
    rcases Bool.or_eq_true _ _ |>.mp hflg with h12 | hown0
    · rcases Bool.or_eq_true _ _ |>.mp h12 with hno | hpers
      · simp [hno]
      · simp [hpers]
    · simp [hown0]
  suffices h : ∀ l : List RcVar, (∀ v ∈ l, varHandles envH v = []) →
      (l.map (varHandles envH)).flatten = [] from
    h ctx.vars hvh
  intro l hl
  induction l with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.flatten_cons]; rw [hl v List.mem_cons_self, List.nil_append]
    exact ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
theorem checkCode_cases_branch {env : RcModEnv} {retTy : LcTy} {jps : List RcJpInfo}
    {ctx : RcCtx} {x : Nat} {alts : List (LcPat × LcCode)} {jumps : List (Nat × RcCtx)}
    (hcc : checkCode env retTy jps ctx (.cases x alts) = .ok jumps)
    {pat : LcPat} {b : LcCode} (hmem : (pat, b) ∈ alts) :
    let target? := (ctx.sharedPreds.find? (·.1 == x)).map Prod.snd
    ∃ j_b, checkCode env retTy jps (casesBranchCtx env target? pat x ctx) b = .ok j_b ∧
      ∀ jc ∈ j_b, jc ∈ jumps := by
  intro target?
  dsimp only [target?]
  rw [checkCode.eq_4] at hcc
  cases hcl : ctx.checkLive x with
  | error _ => simp [hcl, bind, Except.bind] at hcc
  | ok _ =>
    simp only [hcl, bind, Except.bind] at hcc
    induction alts generalizing jumps with
    | nil => cases hmem
    | cons a rest ih =>
      rcases a with ⟨p1, b1⟩
      have hca_eq : checkAlts env retTy jps ctx x
            ((ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) ((p1, b1) :: rest) =
          (do
            let j1 ← checkCode env retTy jps (casesBranchCtx env
              ((ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) p1 x ctx) b1
            let j2 ← checkAlts env retTy jps ctx x
              ((ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) rest
            pure (j1 ++ j2)) := by
        cases p1 with
        | dflt => cases (ctx.sharedPreds.find? (·.1 == x)).map Prod.snd <;> rfl
        | ctor ci cname =>
          cases ci <;> cases (ctx.sharedPreds.find? (·.1 == x)).map Prod.snd <;> rfl
      rw [hca_eq] at hcc
      cases h1 : checkCode env retTy jps
          (casesBranchCtx env ((ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) p1 x ctx) b1 with
      | error _ => simp [h1, bind, Except.bind] at hcc
      | ok j1 =>
        simp only [h1, bind, Except.bind] at hcc
        cases h2 : checkAlts env retTy jps ctx x
            ((ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) rest with
        | error _ => simp [h2] at hcc
        | ok j2 =>
          simp only [h2, pure, Except.pure, Except.ok.injEq] at hcc; subst hcc
          rcases List.mem_cons.mp hmem with hhead | hrest
          · cases hhead; exact ⟨j1, h1, fun jc hjc => List.mem_append.mpr (Or.inl hjc)⟩
          · obtain ⟨jb, hjb_ok, hjb_sub⟩ := ih hrest h2
            exact ⟨jb, hjb_ok, fun jc hjc => List.mem_append.mpr (Or.inr (hjb_sub jc hjc))⟩
theorem sharedBoolVars_put_eq_noRc {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hsbv : SharedBoolVars ctx) {v v' : RcVar}
    (hmem : v ∈ ctx.vars) (hid : v'.id = v.id) (hno : v'.noRc = v.noRc) :
    SharedBoolVars (ctx.put v') := by
  intro p hp vb hgb
  by_cases hpid : p.1 = v.id
  · rw [hpid, ← hid, get?_put_self ctx hnd v'] at hgb
    cases hgb
    have hvg := (RcCtx.mem_get?_iff hnd).mpr hmem
    rw [hno]
    exact hsbv p hp v (by simpa [hpid] using hvg)
  · rw [get?_put_ne ctx hnd (by simpa [hid] using hpid)] at hgb
    exact hsbv p hp vb hgb
theorem sharedBoolPreds_put_eq_noRc {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hsbp : SharedBoolPreds ctx) {v v' : RcVar}
    (hmem : v ∈ ctx.vars) (hid : v'.id = v.id) (hno : v'.noRc = v.noRc) :
    SharedBoolPreds (ctx.put v') := by
  intro p hp
  obtain ⟨vb, hgb, hvb_no⟩ := hsbp p hp
  by_cases hpid : p.1 = v.id
  · refine ⟨v', by rw [hpid, ← hid, get?_put_self ctx hnd v'], ?_⟩
    have hvg := (RcCtx.mem_get?_iff hnd).mpr hmem
    rw [hpid] at hgb
    rw [hvg] at hgb; cases hgb
    exact hno.trans hvb_no
  · refine ⟨vb, ?_, hvb_no⟩
    rw [get?_put_ne ctx hnd (by simpa [hid] using hpid)]
    exact hgb
theorem exclCtorHeap_put_exclFalse {rf : RcFrame}
    (hnd : (rf.ctx.vars.map RcVar.id).Nodup) (hex : ExclCtorHeap rf) {v' : RcVar}
    (hexcl_f : v'.excl = false) :
    ExclCtorHeap { rf with ctx := rf.ctx.put v' } := by
  intro u hu hl huex hnr hpr cidx fs sc hp
  have hgetu := get?_of_mem_nodup (rf.ctx.put_nodup hnd v') hu
  by_cases heq : u.id = v'.id
  · rw [heq, get?_put_self rf.ctx hnd v'] at hgetu
    have hu_eq := Option.some.inj hgetu
    rw [← hu_eq, hexcl_f] at huex
    cases huex
  · rw [get?_put_ne rf.ctx hnd heq] at hgetu
    exact hex u (RcCtx.get?_mem hgetu).1 hl huex hnr hpr cidx fs sc hp
theorem shadowOk_put_live {sm : List (Nat × Nat × List Bool)} {ctx : RcCtx}
    {ρP envP : PValEnv} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hsh : ShadowOk sm ctx ρP envP) {v v' : RcVar}
    (hmem : v ∈ ctx.vars) (hid : v'.id = v.id) (hlive_imp : v'.isLive = true → v.isLive = true) :
    ShadowOk sm (ctx.put v') ρP envP := by
  intro u hu hl
  have hgetu := get?_of_mem_nodup (ctx.put_nodup hnd v') hu
  by_cases heq : u.id = v'.id
  · rw [heq, get?_put_self ctx hnd v'] at hgetu
    have hu_eq := Option.some.inj hgetu
    have hv'_l : v'.isLive = true := hu_eq ▸ hl
    have hshv := hsh v hmem (hlive_imp hv'_l)
    rw [← hu_eq, hid]; exact hshv
  · rw [get?_put_ne ctx hnd heq] at hgetu
    exact hsh u (RcCtx.get?_mem hgetu).1 hl
theorem shadowOk_filter_del {sm : List (Nat × Nat × List Bool)} {ctx ctx1 : RcCtx}
    {ρP envP : PValEnv} {x : Nat} (hnd : (ctx.vars.map RcVar.id).Nodup) (hcl : CleanVars ctx)
    (hchk : ctx.checkExcl x "del" = .ok ()) (hcons : ctx.consumeVar x = .ok ctx1)
    (hsh : ShadowOk sm ctx ρP envP) :
    ShadowOk (sm.filter (·.1 != x)) ctx1 ρP envP := by
  have hsh1 := shadowOk_consumeVar hnd hcl hcons hsh
  have hnd1 := consumeVar_nodup hnd hcons
  have hcl1 := cleanVars_consumeVar hnd hcl hcons
  obtain ⟨vx, hgx, hno, hpers, hrt, hown1, hex, _⟩ := checkExcl_facts hchk
  intro u hu hl
  have hne : u.id ≠ x := fun heq => by
    have hgetu := get?_of_mem_nodup hnd1 hu
    rw [heq] at hgetu
    unfold RcCtx.consumeVar at hcons
    rw [hgx] at hcons
    dsimp only at hcons
    rw [hno, hpers] at hcons
    simp only [Bool.false_or] at hcons
    have hlt : ¬vx.owned < 1 := by omega
    simp only [hlt, ↓reduceIte, beq_false_of_ne (by decide : (1 : Nat) ≠ 0)] at hcons
    let v' : RcVar := {
      id := vx.id, ty := vx.ty, noRc := false, persistent := false, owned := 0,
      borrowed := false, parent? := vx.parent?, excl := false, resetTok := false }
    have hbor : vx.borrowed = false := by
      by_cases hb : vx.borrowed = true
      · exact absurd ((hcl vx (RcCtx.get?_mem hgx).1).2.2.1 hb).2.2 (by simp [hex])
      · exact Bool.eq_false_iff.mpr hb
    have hput : ctx1 = (ctx.put v').invalidateChildren x := by
      simp only [hown1, hbor, Nat.sub_self, beq_self_eq_true, Bool.not_false, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcons
      exact hcons.symm
    have hnd_put := ctx.put_nodup hnd v'
    have hgv' : (ctx.put v').get? x = some v' := by
      have hid' : v'.id = x := (RcCtx.get?_mem hgx).2
      rw [← hid', get?_put_self ctx hnd v']
    have hm_u : u ∈ ((ctx.put v').invalidateChildren x).vars := hput ▸ hu
    obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp hm_u
    have hw_id : w.id = x := by
      have : (if w.parent? == some x then { w with borrowed := false, parent? := none } else w).id =
          u.id := by rw [hw_eq]
      rw [heq] at this
      split at this <;> exact this
    have hwg : (ctx.put v').get? x = some w := by
      have := get?_of_mem_nodup hnd_put hw; rwa [hw_id] at this
    rw [hgv'] at hwg; cases hwg
    rw [← hw_eq] at hl
    split at hl <;> simp [v', RcVar.isLive] at hl
  have h0 := hsh1 u hu hl
  have his : isVarScalarInit (sm.filter (·.1 != x)) u.id = isVarScalarInit sm u.id := by
    simp only [isVarScalarInit, List.all_filter]
    congr 1; ext e
    by_cases hfx : e.1 = x
    · simp [hfx, hne.symm]
    · simp [hfx]
  rw [his]
  by_cases hisu : isVarScalarInit sm u.id = true
  · simp only [hisu, ↓reduceIte] at h0 ⊢; exact h0
  · simp only [hisu, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    rw [find?_filter_ne sm hne]; exact h0
theorem markScalarBranch_ctx_props {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    {x : Nat} (hx : ∀ v, ctx.get? x = some v → v.isLive = true) :
    (∀ z, Option.map RcVar.ty ((ctx.markScalarBranch x).get? z) = Option.map RcVar.ty (ctx.get? z) ∧
      (Option.map RcVar.isLive ((ctx.markScalarBranch x).get? z) = some true →
        Option.map RcVar.isLive (ctx.get? z) = some true)) ∧
    (∀ p, p ∈ (ctx.markScalarBranch x).sharedPreds → p ∈ ctx.sharedPreds) ∧
    (∀ id, (ctx.get? id).isSome = true → ((ctx.markScalarBranch x).get? id).isSome = true) := by
  unfold RcCtx.markScalarBranch
  cases hgx : ctx.get? x with
  | none => exact ⟨fun z => ⟨rfl, fun h => h⟩, fun _ h => h, fun _ h => h⟩
  | some v =>
    by_cases hty : (v.ty == LcTy.tobject || v.ty == LcTy.tagged) = true
    · simp only [hty, ↓reduceIte]
      let v' : RcVar := { id := v.id, ty := v.ty, noRc := true }
      have hnd1 := ctx.put_nodup hnd v'
      have hinv_c := fun z => invalidateChildren_live_ty_back (ctx.put v') hnd1 x z
      have hvl : v.isLive = true := hx v hgx
      refine ⟨fun z => ?_, fun p hp => ?_, fun id hid => ?_⟩
      · obtain ⟨_, hty_i, hlive_i, _⟩ := hinv_c z
        by_cases hzx : z = x
        · subst hzx
          have hgx_m := RcCtx.get?_mem hgx
          have hgx_id : ctx.get? v.id = some v := hgx_m.2 ▸ hgx
          have heq_p : (ctx.put v').get? v.id = some v' := get?_put_self ctx hnd v'
          constructor
          · rw [hty_i, ← hgx_m.2, heq_p, hgx_id]; rfl
          · intro _; rw [hgx]; simp [hvl]
        · have hne_v : z ≠ v'.id := by
            have := (RcCtx.get?_mem hgx).2; simp [v', this, hzx]
          refine ⟨hty_i.trans (congrArg (Option.map RcVar.ty) (get?_put_ne ctx hnd hne_v)),
            fun h => ?_⟩
          have h' := hlive_i h
          rw [get?_put_ne ctx hnd hne_v] at h'
          exact h'
      · exact (hinv_c 0).2.2.2 p hp
      · have hty_z := (hinv_c id).2.1
        have h1 : (((ctx.put v').invalidateChildren x).get? id).isSome =
            ((ctx.put v').get? id).isSome := by
          cases h : ((ctx.put v').invalidateChildren x).get? id <;>
            cases h' : (ctx.put v').get? id <;> simp_all
        rw [h1]
        exact get?_isSome_put ctx v' id hid
    · simp only [hty, Bool.false_eq_true, ↓reduceIte]
      simp
theorem markExcl_ctx_props {ctx : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup) (tgt : Nat) :
    (∀ z, Option.map RcVar.ty ((ctx.markExcl tgt).get? z) = Option.map RcVar.ty (ctx.get? z) ∧
      (Option.map RcVar.isLive ((ctx.markExcl tgt).get? z) = some true →
        Option.map RcVar.isLive (ctx.get? z) = some true)) ∧
    (∀ p, p ∈ (ctx.markExcl tgt).sharedPreds → p ∈ ctx.sharedPreds) ∧
    (∀ id, (ctx.get? id).isSome = true → ((ctx.markExcl tgt).get? id).isSome = true) := by
  unfold RcCtx.markExcl
  cases hgt : ctx.get? tgt with
  | none => exact ⟨fun _ => ⟨rfl, fun h => h⟩, fun _ h => h, fun _ h => h⟩
  | some vt =>
    by_cases hcond : (!vt.noRc && !vt.persistent && vt.owned == 1) = true
    · simp only [hcond, ↓reduceIte]
      let vt' := { vt with excl := true }
      refine ⟨fun z => ?_, fun p hp => hp, fun id hid => get?_isSome_put ctx vt' id hid⟩
      by_cases hzt : z = vt.id
      · have hid' : vt'.id = vt.id := rfl
        have hget_vt := (RcCtx.mem_get?_iff hnd).mpr (RcCtx.get?_mem hgt).1
        rw [hzt, ← hid', get?_put_self ctx hnd vt', hid', hget_vt]
        exact ⟨rfl, fun h => h⟩
      · have hne : z ≠ vt'.id := by simpa [vt'] using hzt
        exact ⟨by rw [get?_put_ne ctx hnd hne], fun h => by rwa [get?_put_ne ctx hnd hne] at h⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      simp
theorem ret_step_erased {m : LcModule} {env : RcModEnv} {retTy : LcTy} {Δr : PResEnv}
    {Δh : HEnv} {rt : BitVec 64} {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr : Nat}
    {jumps : List (Nat × RcCtx)} (hcc : checkCode env retTy jps rf.ctx (.ret .erased) = .ok jumps)
    (hpw : perceusCodeWf env retTy jps rf.ctx sm (.ret .erased) = true)
    (hpr : PRWp m env retTy Δr jps rf.ctx Jp ρP rem wr rcr Qp Xp (.ret .erased))
    (hrc : RcInv rt rf σ) (hep : EntryPres rf0 σ0 rf σ) (hres : ResStateInv σ rem wr rcr)
    (hq : ∀ {r : PVal} {rw : Word} {σ' : HState} {rem' wr' rcr' : Nat},
      Qp r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
      ValRep retTy r rw σ'.objs → (¬retTy.isScalar = true → ¬retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
      HandlesRcSound (retHandles retTy rw ++ rf.extH ++ rf.ghostH) σ'.objs →
      EntryPres rf0 σ0 rf σ' → Qh rw σ') :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.ret .erased) σ := by
  have hpw' : !retTy.isScalar = true ∧ (retTy != .object) = true ∧ (retTy != .tagged) = true := by
    have heq : perceusCodeWf env retTy jps rf.ctx sm (.ret .erased) =
        (argScalarInit sm .erased && !retTy.isScalar &&
          retTy != .object && retTy != .tagged) := rfl
    rw [heq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hpw
    exact ⟨hpw.1.1.2, hpw.1.2, hpw.2⟩
  have hns : retTy.isScalar = false := by simpa using hpw'.1
  have hne_obj : retTy ≠ .object := by
    intro h; subst h; cases hpw'.2.1
  have hne_tag : retTy ≠ .tagged := by
    intro h; subst h; cases hpw'.2.2
  have hw64 : retTy.width = 64 := ty_width_of_not_scalar hns
  have hnl : rf.ctx.checkNoLeaks [] = .ok () := by
    rw [checkCode.eq_5] at hcc
    cases hnr : retTy.needsRc <;>
      · simp only [hnr, Bool.false_eq_true, ↓reduceIte, RcCtx.checkArgLive, RcCtx.consumeArg,
          bind, Except.bind, pure, Except.pure] at hcc
        cases h0 : rf.ctx.checkNoLeaks with
        | error e => simp [h0] at hcc
        | ok u => cases u; rfl
  have hlh : localHandles rf.ctx rf.envH = [] := localHandles_eq_nil_of_checkNoLeaks hnl
  have hvr : ValRep retTy .erased (Word.i64 1#64) σ.objs := by
    simp only [ValRep, hns, Bool.false_eq_true, ↓reduceIte, ObjRep.eq_1]
    exact ⟨1#64, rfl, rfl, fun h => absurd h hne_obj, fun h => absurd h hne_tag⟩
  have hreth : retHandles retTy (Word.i64 1#64) = [] := by
    unfold retHandles
    cases hnr : retTy.needsRc <;> simp [hns, Word.toBV64?, Word.i64]
  have hsnd : HandlesRcSound (retHandles retTy (Word.i64 1#64) ++ rf.extH ++ rf.ghostH)
      σ.objs := by
    rw [hreth, List.nil_append]
    have hfrm : frameHandles rf = rf.extH ++ rf.ghostH := by
      simp [frameHandles, hlh]
    rw [← hfrm]; exact hrc.2.2.1
  have hev_at : rf.envH.evalArgAt .erased retTy = some (Word.i64 1#64) := by
    simp only [HValEnv.evalArgAt, hns, LcTy.toTTy]
    rw [hw64]; rfl
  have hpr' : Qp .erased rem wr rcr := hpr
  have hwp_eq : HWp Δh rt retTy Jh rf.envH Qh Xh (.ret .erased) σ =
      match rf.envH.evalArgAt .erased retTy with
      | some w => Qh w σ
      | none => False := rfl
  rw [hwp_eq, hev_at]
  exact hq hpr' hrc.1 hres hvr (fun _ _ => ⟨1#64, rfl, by decide⟩) hsnd hep
theorem ret_step_var {m : LcModule} {env : RcModEnv} {retTy : LcTy} {Δr : PResEnv}
    {Δh : HEnv} {rt : BitVec 64} {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr y : Nat}
    {jumps : List (Nat × RcCtx)}
    (hcc : checkCode env retTy jps rf.ctx (.ret (.var y)) = .ok jumps)
    (hpw : perceusCodeWf env retTy jps rf.ctx sm (.ret (.var y)) = true)
    (hpr : PRWp m env retTy Δr jps rf.ctx Jp ρP rem wr rcr Qp Xp (.ret (.var y)))
    (hrc : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hep : EntryPres rf0 σ0 rf σ) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr)
    (hq : ∀ {r : PVal} {rw : Word} {σ' : HState} {rem' wr' rcr' : Nat},
      Qp r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
      ValRep retTy r rw σ'.objs → (¬retTy.isScalar = true → ¬retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
      HandlesRcSound (retHandles retTy rw ++ rf.extH ++ rf.ghostH) σ'.objs →
      EntryPres rf0 σ0 rf σ' → Qh rw σ') :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.ret (.var y)) σ := by
  have hpw_eq : perceusCodeWf env retTy jps rf.ctx sm (.ret (.var y)) =
      (isVarScalarInit sm y &&
        match rf.ctx.get? y with
        | some vx =>
          (vx.ty.isScalar == retTy.isScalar) && (vx.ty.width == retTy.width) &&
            ((retTy.needsRc == vx.ty.needsRc) || (retTy == .tagged && vx.ty == .tobject) ||
              (retTy == .tobject && vx.ty == .tagged) ||
              (!retTy.isScalar && !retTy.needsRc && vx.noRc)) &&
            decide ((retTy == .object) = true → (vx.ty == .object) = true) &&
            decide ((retTy == .tagged) = true → (vx.ty == .tagged) = true)
        | none => false) := rfl
  rw [hpw_eq, Bool.and_eq_true] at hpw
  rcases hpw with ⟨hinit, hvy_chk⟩
  cases hgety : rf.ctx.get? y with
  | none => simp [hgety] at hvy_chk
  | some vy =>
    simp only [hgety, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hvy_chk
    rcases hvy_chk with ⟨⟨⟨⟨hsc_eq, hw_eq⟩, hnrc_chk⟩, hobj_imp⟩, htag_imp⟩
    have hpr' : ∃ pv, ρP y = some pv ∧ Qp pv rem wr rcr := by
      have heq : PRWp m env retTy Δr jps rf.ctx Jp ρP rem wr rcr Qp Xp (.ret (.var y)) =
          match ρP y with | some r => Qp r rem wr rcr | none => False := rfl
      rw [heq] at hpr
      cases hρ : ρP y with
      | none => rw [hρ] at hpr; exact False.elim hpr
      | some pv => rw [hρ] at hpr; exact ⟨pv, rfl, hpr⟩
    rcases hpr' with ⟨pv_y, hρy, hQp⟩
    have hcc_eq : checkCode env retTy jps rf.ctx (.ret (.var y)) =
        (if retTy.needsRc = true then
          rf.ctx.consumeVar y >>= fun ctx1 => ctx1.checkNoLeaks [] >>= fun _ => .ok []
         else
          rf.ctx.checkLive y >>= fun _ => rf.ctx.checkNoLeaks [] >>= fun _ => .ok []) := rfl
    rw [hcc_eq] at hcc
    have hlive_y : vy.isLive = true := by
      cases hnr : retTy.needsRc with
      | false =>
        simp only [hnr, Bool.false_eq_true, ↓reduceIte] at hcc
        cases hclv : rf.ctx.checkLive y with
        | error e => simp [hclv, bind, Except.bind] at hcc
        | ok _ =>
          obtain ⟨v0, hg0, hl0⟩ := checkLive_facts hclv
          rw [hg0] at hgety; cases hgety; exact hl0
      | true =>
        simp only [hnr, ↓reduceIte] at hcc
        cases hcons : rf.ctx.consumeVar y with
        | error e => simp [hcons, bind, Except.bind] at hcc
        | ok ctx1 =>
          unfold RcCtx.consumeVar at hcons
          rw [hgety] at hcons
          by_cases h1 : vy.noRc = true
          · simp [RcVar.isLive, h1]
          · by_cases h2 : vy.persistent = true
            · simp [RcVar.isLive, h2]
            · have h1f : vy.noRc = false := Bool.eq_false_iff.mpr h1
              have h2f : vy.persistent = false := Bool.eq_false_iff.mpr h2
              simp only [h1f, h2f, Bool.or_self,
                beq_false_of_ne (by decide : (1 : Nat) ≠ 0)] at hcons
              by_cases hlt : vy.owned < 1
              · simp [hlt] at hcons
              · simp [RcVar.isLive]; omega
    have hsh_y := hsh vy (RcCtx.get?_mem hgety).1 hlive_y
    rw [(RcCtx.get?_mem hgety).2, hinit] at hsh_y
    simp only [↓reduceIte] at hsh_y
    obtain ⟨pv_y', w_y, hev_py, hev_hy, hvr_y, hnorc_y⟩ :=
      hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
    rw [(RcCtx.get?_mem hgety).2] at hev_py hev_hy
    rw [← hsh_y, hρy] at hev_py; cases hev_py
    have hwt_y : w_y.fst = retTy.toTTy := by
      unfold ValRep at hvr_y
      by_cases hvy_s : vy.ty.isScalar = true
      · simp only [hvy_s, ↓reduceIte, ScalarRep] at hvr_y
        rcases hvr_y with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
          simp [LcTy.toTTy, hw_eq]
      · have hvy_ns : vy.ty.isScalar = false := Bool.eq_false_iff.mpr hvy_s
        simp only [hvy_ns, Bool.false_eq_true, ↓reduceIte] at hvr_y
        rcases hvr_y with ⟨bv, rfl, _⟩
        have hret_ns : retTy.isScalar = false := by rw [← hsc_eq, hvy_ns]
        have hret_w : retTy.width = 64 := ty_width_of_not_scalar hret_ns
        simp [Word.i64, LcTy.toTTy, hret_w]
    have hev_at : rf.envH.evalArgAt (.var y) retTy = some w_y := by
      simp [HValEnv.evalArgAt, hev_hy, hwt_y]
    have hvr_ret : ValRep retTy pv_y w_y σ.objs :=
      valRep_cast hvr_y hsc_eq hw_eq hobj_imp htag_imp
    have hno_ret : ¬retTy.isScalar = true → ¬retTy.needsRc = true →
        ∃ bv, w_y = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64 := by
      intro hns hnnr
      have hvy_ns : ¬vy.ty.isScalar = true := by rw [hsc_eq]; exact hns
      by_cases htag : retTy = .tagged
      · subst htag
        simp only [ValRep, LcTy.isScalar, Bool.false_eq_true, ↓reduceIte] at hvr_ret
        rcases hvr_ret with ⟨bv, hw_bv, _, _, htag_odd⟩
        exact ⟨bv, hw_bv, htag_odd trivial⟩
      · have hvy_no : vy.noRc = true := by
          have hnr_f : retTy.needsRc = false := Bool.eq_false_iff.mpr hnnr
          rcases hnrc_chk with ((h1 | h2) | h2') | h3
          · have hvy_nr : vy.ty.needsRc = false := h1.symm.trans hnr_f
            cases hvyno : vy.noRc with
            | true => rfl
            | false =>
              exact absurd (hno vy (RcCtx.get?_mem hgety).1 hvyno) (by simp [hvy_nr])
          · exact absurd h2.1 htag
          · exact absurd (h2'.1 ▸ rfl) hnnr
          · exact h3.2
        obtain ⟨bv, hw_bv, hno_bv, _⟩ := hnorc_y hvy_ns
        exact ⟨bv, hw_bv, hno_bv hvy_no⟩
    have hsnd : HandlesRcSound (retHandles retTy w_y ++ rf.extH ++ rf.ghostH) σ.objs := by
      cases hnr : retTy.needsRc with
      | false =>
        simp only [hnr, Bool.false_eq_true, ↓reduceIte] at hcc
        cases hclv : rf.ctx.checkLive y with
        | error e => simp [hclv, bind, Except.bind] at hcc
        | ok _ =>
          simp only [hclv, bind, Except.bind] at hcc
          cases hnl : rf.ctx.checkNoLeaks [] with
          | error e => simp [hnl] at hcc
          | ok _ =>
            have hlh := localHandles_eq_nil_of_checkNoLeaks (envH := rf.envH) hnl
            have hreth : retHandles retTy w_y = [] := by unfold retHandles; simp [hnr]
            rw [hreth, List.nil_append]
            have hfrm : frameHandles rf = rf.extH ++ rf.ghostH := by
              simp [frameHandles, hlh]
            rw [← hfrm]; exact hrc.2.2.1
      | true =>
        simp only [hnr, ↓reduceIte] at hcc
        cases hcons : rf.ctx.consumeVar y with
        | error e => simp [hcons, bind, Except.bind] at hcc
        | ok ctx1 =>
          simp only [hcons, bind, Except.bind] at hcc
          cases hnl : ctx1.checkNoLeaks [] with
          | error e => simp [hnl] at hcc
          | ok _ =>
            have hret_ns : retTy.isScalar = false := by
              cases retTy <;> simp_all [LcTy.needsRc, LcTy.isScalar]
            have hvy_ns : ¬vy.ty.isScalar = true := by rw [hsc_eq]; simp [hret_ns]
            obtain ⟨bv, hw_bv, hno_bv, hpers_bv, _, _⟩ := hnorc_y hvy_ns
            have hev_y_bv : rf.envH y = some (vy.ty, Word.i64 bv) := by
              rw [← hw_bv]; exact hev_hy
            have hlh1 : localHandles ctx1 rf.envH = [] := localHandles_eq_nil_of_checkNoLeaks hnl
            have hsh_tgt : ∀ p ∈ rf.ctx.sharedPreds, p.2 = y →
                ∀ v, rf.ctx.get? y = some v →
                  v.noRc = true ∨ v.persistent = true ∨ 1 = 0 ∨ v.owned ≤ 1 := by
              intro p _ _ v hgv
              rw [hgety] at hgv; cases hgv
              by_cases h1 : vy.noRc = true
              · exact Or.inl h1
              · by_cases h2 : vy.persistent = true
                · exact Or.inr (Or.inl h2)
                · have h1f : vy.noRc = false := Bool.eq_false_iff.mpr h1
                  have h2f : vy.persistent = false := Bool.eq_false_iff.mpr h2
                  have hcons' := hcons
                  unfold RcCtx.consumeVar at hcons'
                  rw [hgety] at hcons'
                  dsimp only at hcons'
                  rw [h1f, h2f] at hcons'
                  simp only [Bool.or_self, Bool.false_eq_true,
                    beq_false_of_ne (by decide : (1 : Nat) ≠ 0), ↓reduceIte] at hcons'
                  by_cases hlt : vy.owned < 1
                  · simp [hlt] at hcons'
                  · simp only [hlt, ↓reduceIte] at hcons'
                    let v' : RcVar := {
                      vy with
                      noRc := false
                      persistent := false
                      owned := vy.owned - 1
                      excl := if vy.owned - 1 == 0 then false else vy.excl
                      resetTok := if vy.owned - 1 == 0 then false else vy.resetTok }
                    have hw_ex : ∃ w ∈ ctx1.vars, w.id = y ∧ w.noRc = false ∧
                        w.persistent = false ∧ w.owned = vy.owned - 1 := by
                      have hv'm : v' ∈ (rf.ctx.put v').vars :=
                        (RcCtx.put_mem_iff hrc.2.1).mpr (Or.inl rfl)
                      have hv'id : v'.id = y := (RcCtx.get?_mem hgety).2
                      by_cases hinv : (vy.owned - 1 == 0 && !vy.borrowed) = true
                      · simp only [hinv, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcons'
                        let u' : RcVar :=
                          if v'.parent? == some y then
                            { v' with borrowed := false, parent? := none }
                          else v'
                        refine ⟨u', ?_, ?_⟩
                        · rw [← hcons']
                          exact List.mem_map.mpr ⟨v', hv'm, rfl⟩
                        · dsimp only [u']
                          by_cases hp : (v'.parent? == some y) = true <;>
                            simp [hp, v', hv'id]
                      · simp only [hinv, Bool.false_eq_true, ↓reduceIte,
                          pure, Except.pure, Except.ok.injEq] at hcons'
                        refine ⟨v', ?_, hv'id, rfl, rfl, rfl⟩
                        rw [← hcons']; exact hv'm
                    obtain ⟨w, hw_m, _, hw_no, hw_ps, hw_ow⟩ := hw_ex
                    have hchk_w := checkNoLeaks_spec hnl w hw_m (by simp)
                    simp only [hw_no, hw_ps, Bool.false_or, beq_iff_eq, hw_ow] at hchk_w
                    exact Or.inr (Or.inr (Or.inr (by omega)))
            obtain ⟨hperm, _⟩ := rcInv_consumeVar_step hrc hcl hpo hcons hsh_tgt
            rw [hlh1, List.nil_append] at hperm
            by_cases h1 : vy.noRc = true
            · have hodd := hno_bv h1
              have hreth : retHandles retTy w_y = [] := by
                rw [hw_bv]; simp [retHandles, hnr, hret_ns, Word.toBV64?, Word.i64, hodd]
              have hch : consumeVarHandles rf y 1 = [] := by
                simp [consumeVarHandles, hgety, h1]
              rw [hch] at hperm
              have hfrm : (frameHandles rf).Perm (rf.extH ++ rf.ghostH) := by
                unfold frameHandles
                simpa [List.nil_append] using (hperm.append_right rf.extH).append_right rf.ghostH
              rw [hreth, List.nil_append]
              exact handlesRcSound_of_perm hfrm hrc.2.2.1
            · by_cases h2 : vy.persistent = true
              · have hch : consumeVarHandles rf y 1 = [] := by
                  simp [consumeVarHandles, hgety, h2]
                rw [hch] at hperm
                have hfrm : (frameHandles rf).Perm (rf.extH ++ rf.ghostH) := by
                  unfold frameHandles
                  simpa [List.nil_append] using
                    (hperm.append_right rf.extH).append_right rf.ghostH
                have hsnd_ext := handlesRcSound_of_perm hfrm hrc.2.2.1
                by_cases heven : bv &&& 1#64 = 0#64
                · obtain ⟨o, ho, hoa, horc0⟩ := hpers_bv h2 heven
                  have hreth : retHandles retTy w_y = [bv] := by
                    rw [hw_bv]
                    simp [retHandles, hnr, hret_ns, Word.toBV64?, Word.i64, heven]
                  rw [hreth, List.singleton_append]
                  exact handlesRcSound_add_persist_ret hsnd_ext hrc.1.2 ho hoa horc0
                · have hreth : retHandles retTy w_y = [] := by
                    rw [hw_bv]
                    simp [retHandles, hnr, hret_ns, Word.toBV64?, Word.i64, heven]
                  rw [hreth, List.nil_append]; exact hsnd_ext
              · have h1f : vy.noRc = false := Bool.eq_false_iff.mpr h1
                have h2f : vy.persistent = false := Bool.eq_false_iff.mpr h2
                have hch : consumeVarHandles rf y 1 = retHandles retTy w_y := by
                  rw [hw_bv]
                  simp only [consumeVarHandles, hgety, h1f, h2f, Bool.or_self,
                    Bool.false_eq_true, beq_false_of_ne (by decide : (1 : Nat) ≠ 0),
                    ↓reduceIte, hev_y_bv, Word.toBV64?, Word.i64, List.replicate_one,
                    retHandles, hnr, hret_ns, Bool.true_and, Bool.not_false]
                rw [hch] at hperm
                have hfrm : (frameHandles rf).Perm
                    (retHandles retTy w_y ++ rf.extH ++ rf.ghostH) := by
                  unfold frameHandles
                  simpa [List.append_assoc] using
                    (hperm.append_right rf.extH).append_right rf.ghostH
                exact handlesRcSound_of_perm hfrm hrc.2.2.1
    have hwp_eq : HWp Δh rt retTy Jh rf.envH Qh Xh (.ret (.var y)) σ =
        match rf.envH.evalArgAt (.var y) retTy with
        | some w => Qh w σ
        | none => False := rfl
    rw [hwp_eq, hev_at]
    exact hq hQp hrc.1 hres hvr_ret hno_ret hsnd hep
/-- Terminal simulation for `LcCode.ret`. -/
theorem ret_step {m : LcModule} {env : RcModEnv} {retTy : LcTy} {Δr : PResEnv}
    {Δh : HEnv} {rt : BitVec 64} {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr : Nat} {a : LcArg}
    {jumps : List (Nat × RcCtx)} (hcc : checkCode env retTy jps rf.ctx (.ret a) = .ok jumps)
    (hpw : perceusCodeWf env retTy jps rf.ctx sm (.ret a) = true)
    (hpr : PRWp m env retTy Δr jps rf.ctx Jp ρP rem wr rcr Qp Xp (.ret a))
    (hrc : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hep : EntryPres rf0 σ0 rf σ) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr)
    (hq : ∀ {r : PVal} {rw : Word} {σ' : HState} {rem' wr' rcr' : Nat},
      Qp r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
      ValRep retTy r rw σ'.objs → (¬retTy.isScalar = true → ¬retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
      HandlesRcSound (retHandles retTy rw ++ rf.extH ++ rf.ghostH) σ'.objs →
      EntryPres rf0 σ0 rf σ' → Qh rw σ') :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.ret a) σ := by
  cases a with
  | erased => exact ret_step_erased hcc hpw hpr hrc hep hres hq
  | var y => exact ret_step_var hcc hpw hpr hrc hcl hpo hno hep hsh hres hq
theorem exclCtorHeap_init (ps : List LcParam) (envP : PValEnv) (envH : HValEnv)
    (extH ghostH : List (BitVec 64)) : ExclCtorHeap
      { ctx := (RcCtx.mk [] []).bindParams ps, envP := envP, envH := envH,
        extH := extH, ghostH := ghostH } := by
  suffices h : ∀ (ctx : RcCtx), (ctx.vars.map RcVar.id).Nodup →
      (∀ u ∈ ctx.vars, u.excl = false) → ∀ u ∈ (ctx.bindParams ps).vars, u.excl = false by
    intro u hu _ hexcl
    have h0 := h { vars := [], sharedPreds := [] } (by simp) (fun _ hm => nomatch hm) u hu
    rw [h0] at hexcl; cases hexcl
  intro ctx hnd hctx
  induction ps generalizing ctx with
  | nil => exact hctx
  | cons p ps ih =>
    simp only [RcCtx.bindParams, List.foldl_cons]
    cases hb : p.borrow with
    | true =>
      simp only [↓reduceIte]
      refine ih _ (ctx.put_nodup hnd _) (fun u hu => ?_)
      rcases (RcCtx.put_mem_iff hnd).mp hu with rfl | ⟨hm, _⟩
      · rfl
      · exact hctx u hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih _ (ctx.put_nodup hnd _) (fun u hu => ?_)
      rcases (RcCtx.put_mem_iff hnd).mp hu with rfl | ⟨hm, _⟩
      · dsimp only [RcCtx.bindOwned]; split <;> rfl
      · exact hctx u hm
theorem jpsScopeIn_consumeVar {jps : List RcJpInfo} {ctx ctx' : RcCtx}
    (hnd : (ctx.vars.map RcVar.id).Nodup) {x n : Nat}
    (hc : ctx.consumeVar x n = .ok ctx') (hs : JpsScopeIn jps ctx) : JpsScopeIn jps ctx' :=
  jpsScopeIn_mono hs (consumeVar_ctx_props hnd hc).2.2.1
theorem jpsScopeIn_consumeArg {jps : List RcJpInfo} {ctx ctx' : RcCtx}
    (hnd : (ctx.vars.map RcVar.id).Nodup) {a : LcArg}
    (hc : ctx.consumeArg a = .ok ctx') (hs : JpsScopeIn jps ctx) : JpsScopeIn jps ctx' := by
  cases a with
  | erased => simp [RcCtx.consumeArg, pure, Except.pure] at hc; subst hc; exact hs
  | var x => exact jpsScopeIn_consumeVar hnd hc hs
theorem consumeArg_ctx_props {ctx ctx' : RcCtx} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (_hcl : CleanVars ctx) {a : LcArg} (hc : ctx.consumeArg a = .ok ctx') :
    (∀ z, Option.map RcVar.ty (ctx'.get? z) = Option.map RcVar.ty (ctx.get? z) ∧
      (Option.map RcVar.isLive (ctx'.get? z) = some true →
        Option.map RcVar.isLive (ctx.get? z) = some true)) ∧
    (∀ p, p ∈ ctx'.sharedPreds → p ∈ ctx.sharedPreds) := by
  cases a with
  | erased =>
    simp [RcCtx.consumeArg, pure, Except.pure] at hc
    subst hc; exact ⟨fun _ => ⟨rfl, fun h => h⟩, fun _ h => h⟩
  | var x =>
    have hp := consumeVar_ctx_props hnd hc
    exact ⟨hp.1, hp.2.1⟩
theorem consumeArg_sharedBoolPreds {ctx ctx' : RcCtx}
    (hnd : (ctx.vars.map RcVar.id).Nodup) (hsbp : SharedBoolPreds ctx) {a : LcArg}
    (hc : ctx.consumeArg a = .ok ctx') : SharedBoolPreds ctx' := by
  cases a with
  | erased => simp [RcCtx.consumeArg, pure, Except.pure] at hc; subst hc; exact hsbp
  | var x => exact sharedBoolPreds_consumeVar hnd hsbp hc
theorem casesBranchCtx_props {env : RcModEnv} {ctx : RcCtx}
    (hnd : (ctx.vars.map RcVar.id).Nodup) {x : Nat}
    (hx : ∀ v, ctx.get? x = some v → v.isLive = true) (target? : Option Nat) (pat : LcPat) :
    ((∀ z, Option.map RcVar.ty ((casesBranchCtx env target? pat x ctx).get? z) =
        Option.map RcVar.ty (ctx.get? z) ∧
      (Option.map RcVar.isLive ((casesBranchCtx env target? pat x ctx).get? z) = some true →
        Option.map RcVar.isLive (ctx.get? z) = some true)) ∧
      (∀ p, p ∈ (casesBranchCtx env target? pat x ctx).sharedPreds → p ∈ ctx.sharedPreds)) ∧
    (∀ id, (ctx.get? id).isSome = true →
      ((casesBranchCtx env target? pat x ctx).get? id).isSome = true) := by
  let ctx1 := match pat with
    | .ctor _ cname => if env.scalarCtors.contains cname then ctx.markScalarBranch x else ctx
    | .dflt => ctx
  have h1 : ((∀ z, Option.map RcVar.ty (ctx1.get? z) = Option.map RcVar.ty (ctx.get? z) ∧
      (Option.map RcVar.isLive (ctx1.get? z) = some true →
        Option.map RcVar.isLive (ctx.get? z) = some true)) ∧
      (∀ p, p ∈ ctx1.sharedPreds → p ∈ ctx.sharedPreds)) ∧
      (∀ id, (ctx.get? id).isSome = true → (ctx1.get? id).isSome = true) := by
    cases pat with
    | dflt => exact ctx_props_refl ctx
    | ctor ci cname =>
      by_cases hsc : env.scalarCtors.contains cname = true
      · dsimp only [ctx1]; rw [ite_eq_left hsc]
        have hms := markScalarBranch_ctx_props hnd hx
        exact ⟨⟨hms.1, hms.2.1⟩, hms.2.2⟩
      · dsimp only [ctx1]; rw [ite_eq_right hsc]; exact ctx_props_refl ctx
  have hnd1 : (ctx1.vars.map RcVar.id).Nodup := by
    cases pat with
    | dflt => exact hnd
    | ctor ci cname =>
      by_cases hsc : env.scalarCtors.contains cname = true
      · dsimp only [ctx1]; rw [ite_eq_left hsc]
        unfold RcCtx.markScalarBranch
        cases hgx : ctx.get? x with
        | none => exact hnd
        | some v =>
          by_cases hty : (v.ty == .tobject || v.ty == .tagged) = true
          · simp only [hty, ↓reduceIte]
            exact (invalidateChildren_live_ty_back _ (ctx.put_nodup hnd _) x 0).1
          · simp only [hty, Bool.false_eq_true, ↓reduceIte]; exact hnd
      · dsimp only [ctx1]; rw [ite_eq_right hsc]; exact hnd
  have h2 : ((∀ z, Option.map RcVar.ty ((casesBranchCtx env target? pat x ctx).get? z) =
        Option.map RcVar.ty (ctx1.get? z) ∧
      (Option.map RcVar.isLive ((casesBranchCtx env target? pat x ctx).get? z) = some true →
        Option.map RcVar.isLive (ctx1.get? z) = some true)) ∧
      (∀ p, p ∈ (casesBranchCtx env target? pat x ctx).sharedPreds → p ∈ ctx1.sharedPreds)) ∧
      (∀ id, (ctx1.get? id).isSome = true →
        ((casesBranchCtx env target? pat x ctx).get? id).isSome = true) := by
    cases target? with
    | none =>
      have heq : casesBranchCtx env none pat x ctx = ctx1 := by
        cases pat with
        | dflt => rfl
        | ctor ci _ => cases ci <;> rfl
      rw [heq]; exact ctx_props_refl ctx1
    | some tgt =>
      cases pat with
      | dflt => exact ctx_props_refl ctx1
      | ctor ci cname =>
        cases ci with
        | zero =>
          have heq : casesBranchCtx env (some tgt) (.ctor 0 cname) x ctx = ctx1.markExcl tgt := rfl
          rw [heq]
          have hme := markExcl_ctx_props hnd1 tgt
          exact ⟨⟨hme.1, hme.2.1⟩, hme.2.2⟩
        | succ m0 =>
          have heq : casesBranchCtx env (some tgt) (.ctor (m0 + 1) cname) x ctx = ctx1 := rfl
          rw [heq]; exact ctx_props_refl ctx1
  exact ctx_props_trans h1 h2
theorem jpsOk_mut_step_sameEnvH {rt : BitVec 64} {rf0 : RcFrame} {σ0 : HState}
    {Jp : PResJEnv} {Jh : HJEnv} {jpsOk : List JpEntry} {rf : RcFrame} {ρP ρP' : PValEnv}
    {jumps jumps' : List (Nat × RcCtx)} {ctx' : RcCtx} {envP' : PValEnv} {envH' : HValEnv}
    {ghostH' : List (BitVec 64)} {x : Nat} (hjps : JpsOk rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hstep : (∀ z, Option.map RcVar.ty (ctx'.get? z) = Option.map RcVar.ty (rf.ctx.get? z) ∧
        (Option.map RcVar.isLive (ctx'.get? z) = some true →
          Option.map RcVar.isLive (rf.ctx.get? z) = some true)) ∧
      (∀ p, p ∈ ctx'.sharedPreds → p ∈ rf.ctx.sharedPreds)) (henvH : envH' = rf.envH)
    (henv : ∀ z ≠ x, envP' z = rf.envP z ∧ ρP' z = ρP z) (hjumps : ∀ jc ∈ jumps', jc ∈ jumps) :
    JpsOk rt rf0 σ0 Jp Jh
      (jpsOk.map fun e => { e with mutVars := x :: e.mutVars })
      { ctx := ctx', envP := envP', envH := envH', extH := rf.extH, ghostH := ghostH' }
      ρP' jumps' := by
  intro e' he'
  rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
  obtain ⟨hok, hlive, hw⟩ := hjps e he
  refine ⟨hok, ⟨fun id hid hnot hl => ?_, fun p hp h1 hnot => ?_⟩,
    fun jc hjc hjeq => hw jc (hjumps jc hjc) hjeq⟩
  · have hne : id ≠ x := fun hx => hnot (hx ▸ List.mem_cons_self)
    have hnot' : id ∉ e.mutVars := fun hm => hnot (List.mem_cons_of_mem x hm)
    obtain ⟨heP, heH, hrP, hty, hl0⟩ := hlive.1 id hid hnot' ((hstep.1 id).2 hl)
    obtain ⟨hnP, hnR⟩ := henv id hne
    exact ⟨hnP.trans heP, (congrFun henvH id).trans heH, hnR.trans hrP,
      (hstep.1 id).1.trans hty, hl0⟩
  · have hnot' : p.1 ∉ e.mutVars := fun hm => hnot (List.mem_cons_of_mem x hm)
    obtain ⟨hp0, heH, hty⟩ := hlive.2 p (hstep.2 p hp) h1 hnot'
    exact ⟨hp0, (congrFun henvH p.2).trans heH, (hstep.1 p.2).1.trans hty⟩
theorem perceus_code_sim {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (hcompat : PRCallCompat m Δr Δh) :
    ∀ (c : LcCode) {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
      {Qh : HPost} {Xh : HXPost} {jpsOk : List JpEntry} {rf0 rf : RcFrame} {σ0 σ : HState}
      {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr : Nat}
      {jumps : List (Nat × RcCtx)},
      checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx c = .ok jumps →
      perceusCodeWf (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx sm c = true →
      PRWp m (mkRcModEnv m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP rem wr rcr Qp Xp c →
      RcInv rt rf σ → CleanVars rf.ctx → ParentsOwned rf.ctx → NoRcCorrect rf.ctx →
      ParentChildBacked rf σ.objs → SharedTargetsHeap rf →
      HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs → EntryPres rf0 σ0 rf σ →
      SharedBoolVars rf.ctx → SharedBoolPreds rf.ctx → ExclCtorHeap rf →
      ShadowSmWf sm → ShadowOk sm rf.ctx ρP rf.envP → ResStateInv σ rem wr rcr →
      JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx → JpsOk rt rf0 σ0 Jp Jh jpsOk rf ρP jumps →
      (∀ e ∈ jpsOk, jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars c = true) →
      (∀ e ∈ jpsOk, ∀ pvs, e.PBody pvs) →
      (∀ {r : PVal} {rw : Word} {σ' : HState} {rf' : RcFrame} {rem' wr' rcr' : Nat},
        Qp r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRep retTy r rw σ'.objs → (¬retTy.isScalar = true → ¬retTy.needsRc = true →
          ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
        HandlesRcSound (retHandles retTy rw ++ rf'.extH ++ rf'.ghostH) σ'.objs →
        EntryPres rf0 σ0 rf' σ' → Qh rw σ') → (∀ {c rem' wr' rcr' : Nat} {σ' : HState},
        Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ') →
      HWp Δh rt retTy Jh rf.envH Qh Xh c σ := by
  intro c
  match c with
  | .unreach =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      _ _ hpr hrc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx
    exact unreach_step hpr hrc hx
  | .ret a =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno _ _ _ hep _ _ _ _ hsh hres _ _ _ _ hq _
    exact ret_step hcc hwf hpr hrc hcl hpo hno hep hsh hres
      (fun hQ hc' hres' hvr hodd hsnd hep' => hq hQ hc' hres' hvr hodd hsnd hep')
  | .jmp j as =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex _ hsh hres _ hjok hjmut hpb _ _
    exact jmp_step hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsh hres hjok
      hjmut (fun e he _ pvs _ => hpb e he pvs)
  | .let_ x ty v k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    exact let_step (fun d hd => ⟨by simpa using (hmwf d hd).1, (hmwf d hd).2⟩) hcompat
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hx
      (fun hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex'
        hsmwf' hsh' hres' hjsc' hjok' hjmut' hpb' =>
        perceus_code_sim hmwf hcompat k hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep'
          hsbv' hsbp' hex' hsmwf' hsh' hres' hjsc' hjok' hjmut' hpb' hq hx)
  | .jp j ps body k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    exact jp_step (PBody := fun _ => True) hcc hwf hpr hrc hep hsh
      (ctxStaticInv_of hrc.2.1 hcl hno hsbp) hjsc hjok hjmut hpb (fun _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ hccB hwfB hprB _ hrcB hclB hpoB hnoB hpcbB hsthB hhihB
          hepB hsbvB hsbpB hexB hshB hsmwfB hresB _ hjscB hjokB hjmutB hpbB =>
        perceus_code_sim hmwf hcompat body hccB hwfB hprB hrcB hclB hpoB hnoB hpcbB hsthB hhihB
          hepB hsbvB hsbpB hexB hsmwfB hshB hresB hjscB hjokB hjmutB hpbB hq hx)
      (fun _ _ _ _ hprK hccK hwfK hjscK hjokK hjmutK hpbK =>
        perceus_code_sim hmwf hcompat k hccK hwfK hprK hrc hcl hpo hno hpcb hsth hhih hep
          hsbv hsbp hex hsmwf hsh hres hjscK hjokK hjmutK hpbK hq hx)
  | .cases x alts =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    have hclv_x : rf.ctx.checkLive x = .ok () := by
      rw [checkCode.eq_4] at hcc
      cases hclv : rf.ctx.checkLive x with
      | error e => rw [hclv] at hcc; cases hcc
      | ok _ => rfl
    refine cases_branch_step hwf hclv_x hpr hrc hcl hpo hno hpcb hsth hhih hep
      hsbv hsbp hex hsmwf hsh hres ?_
    intro b _ ctx' rf' ⟨pat, hmem, hctx_eq⟩ hbw hbp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hres'
    have hmem' : (pat, b) ∈ alts := hmem
    obtain ⟨jb, hjb_ok, hjb_sub⟩ := checkCode_cases_branch hcc hmem'
    have hcb := casesBranchCtx_props (env := mkRcModEnv m) hrc.2.1 (fun v hv => by
      obtain ⟨v0, hg0, hl0⟩ := checkLive_facts hclv_x
      rw [hv] at hg0; cases hg0; exact hl0)
      ((rf.ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) pat
    have hjsc' : JpsScopeIn (jpsOk.map JpEntry.info) ctx' := by
      rw [hctx_eq]; exact jpsScopeIn_mono hjsc hcb.2
    have hjok' : JpsOk rt rf0 σ0 Jp Jh jpsOk rf' ρP jb :=
      jpsOk_ctx_step hjok (hctx_eq ▸ hcb.1) hjb_sub
    have hjmut' : ∀ e ∈ jpsOk,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars b = true :=
      fun e he => by
        have h0 := hjmut e he
        rw [jpLiveNoMut.eq_7] at h0
        exact jpAltsLiveNoMut_mem h0 hmem'
    have hlt_b : sizeOf b < 1 + x + sizeOf alts := by
      have := List.sizeOf_lt_of_mem hmem'; simp_all; omega
    exact perceus_code_sim hmwf hcompat b (rf := rf') (by simpa only [← hctx_eq] using hjb_ok)
      hbw hbp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hres' hjsc' hjok' hjmut' hpb hq hx
  | .inc x n chk k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    obtain ⟨v0, hgx0, hvl0, hcc0⟩ := checkCode_inc_ctx hcc
    refine inc_step_ctx hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hres ?_
    intro rf' σ' rcr' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hres' _ hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, rfl, hctx_rel⟩
    dsimp only at hctx_rel
    have hjmut' : ∀ e ∈ jpsOk,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true :=
      fun e he => by simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e he
    rcases hctx_rel with ⟨v, hgx, hskip, hctx_eq⟩ | ⟨v, hgx, hnskip, hput⟩
    · rw [hgx0] at hgx; cases hgx
      have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx k =
          .ok jumps := by
        simpa [hskip] using hcc0
      exact perceus_code_sim hmwf hcompat k (hctx_eq ▸ hcc') hwf' hpr' hrc' hcl' hpo' hno'
        hpcb' hsth' hhih' hep' (hctx_eq ▸ hsbv) (hctx_eq ▸ hsbp) (hctx_eq ▸ hex) hsmwf
        (hctx_eq ▸ hsh) hres' (hctx_eq ▸ hjsc)
        (jpsOk_ctx_step hjok (hctx_eq ▸ ⟨fun _ => ⟨rfl, fun h => h⟩, fun _ h => h⟩)
          (fun _ h => h)) hjmut' hpb hq hx
    · rw [hgx0] at hgx; cases hgx
      have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
        simpa [hnskip, hput] using hcc0
      have hv_mem := (RcCtx.get?_mem hgx0).1
      have hsbv' : SharedBoolVars ctx' :=
        hput ▸ sharedBoolVars_put_eq_noRc hrc.2.1 hsbv hv_mem rfl rfl
      have hsbp' : SharedBoolPreds ctx' :=
        hput ▸ sharedBoolPreds_put_eq_noRc hrc.2.1 hsbp hv_mem rfl rfl
      have hex' : ExclCtorHeap (RcFrame.mk ctx' rf.envP rf.envH rf.extH ghostH') :=
        hput ▸ exclCtorHeap_put_exclFalse hrc.2.1 hex rfl
      have hsh' : ShadowOk sm ctx' ρP rf.envP :=
        hput ▸ shadowOk_put_live hrc.2.1 hsh hv_mem rfl (fun _ => hvl0)
      have hjsc' : JpsScopeIn (jpsOk.map JpEntry.info) ctx' := hput ▸ jpsScopeIn_put hrc.2.1 hjsc
      have hctx_props :
          (∀ z, Option.map RcVar.ty (ctx'.get? z) = Option.map RcVar.ty (rf.ctx.get? z) ∧
            (Option.map RcVar.isLive (ctx'.get? z) = some true →
              Option.map RcVar.isLive (rf.ctx.get? z) = some true)) ∧
          (∀ p, p ∈ ctx'.sharedPreds → p ∈ rf.ctx.sharedPreds) := by
        refine ⟨fun z => ?_, fun p hp => by rw [hput] at hp; simpa [RcCtx.put] using hp⟩
        rw [hput]
        by_cases hzx : z = v0.id
        · rw [hzx, get?_put_self rf.ctx hrc.2.1 _, rcCtx_get?_of_mem hrc.2.1 hv_mem]
          exact ⟨rfl, fun _ => by simp [hvl0]⟩
        · have hne : z ≠ ({ v0 with owned := v0.owned + n, excl := false } : RcVar).id := hzx
          rw [get?_put_ne rf.ctx hrc.2.1 hne]
          exact ⟨rfl, fun h => h⟩
      exact perceus_code_sim hmwf hcompat k hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih'
        hep' hsbv' hsbp' hex' hsmwf hsh' hres' hjsc'
        (jpsOk_ctx_step hjok hctx_props fun _ h => h) hjmut' hpb hq hx
  | .dec x n chk k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    obtain ⟨ctx0, hcons0, hcc0, _⟩ := checkCode_dec_unwrap hcc hwf
    refine dec_step_ctx hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres ?_
    intro rf' σ' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex'
      hsmwf' hsh' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, rfl, hcons⟩
    dsimp only at hcons
    have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
      rw [hcons0] at hcons; cases hcons; exact hcc0
    have hjsc' := jpsScopeIn_consumeVar hrc.2.1 hcons hjsc
    have hcp := consumeVar_ctx_props hrc.2.1 hcons
    have hjok' := jpsOk_ctx_step (ghostH' := ghostH') hjok ⟨hcp.1, hcp.2.1⟩ (fun _ h => h)
    have hjmut' : ∀ e ∈ jpsOk,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true :=
      fun e he => by simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e he
    exact perceus_code_sim hmwf hcompat k hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih'
      hep' hsbv' hsbp' hex' hsmwf' hsh' hres' hjsc' hjok' hjmut' hpb hq hx
  | .del x k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    obtain ⟨ctx0, hchk, hcons0, hcc0, _⟩ := checkCode_del_unwrap hcc hwf
    refine del_step_ctx hwf hchk hpr hrc hcl hpo hno hpcb hsth hhih hep hres ?_
    intro rf' σ' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hres' _ hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨rfl, rfl, rfl, hcons⟩
    dsimp only at hcons
    have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
      rw [hcons0] at hcons; cases hcons; exact hcc0
    have hsbv' := sharedBoolVars_consumeVar hrc.2.1 hsbv hcons
    have hsbp' := sharedBoolPreds_consumeVar hrc.2.1 hsbp hcons
    have hex' := exclCtorHeap_consumeVar hrc.2.1 hcl hcons hex
    have hsmwf' := shadowSmWf_filter hsmwf x
    have hsh' := shadowOk_filter_del hrc.2.1 hcl hchk hcons hsh
    have hjsc' := jpsScopeIn_consumeVar hrc.2.1 hcons hjsc
    have hcp := consumeVar_ctx_props hrc.2.1 hcons
    have hjok' := jpsOk_ctx_step (ghostH' := ghostH') hjok ⟨hcp.1, hcp.2.1⟩ (fun _ h => h)
    have hjmut' : ∀ e ∈ jpsOk,
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true :=
      fun e he => by simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e he
    exact perceus_code_sim hmwf hcompat k hcc' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih'
      hep' hsbv' hsbp' hex' hsmwf' hsh' hres' hjsc' hjok' hjmut' hpb hq hx
  | .oset x i y k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    obtain ⟨ctx1, hchk, hcons1, hcc1, _⟩ := checkCode_oset_unwrap hcc hwf
    refine oset_step_ctx hwf hchk hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hex hsmwf hsh hres ?_
    intro rf' σ' ρP' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hex'
      hsmwf' hsh' hres' hrel
    rcases rf' with ⟨ctx', envP', envH', extH', ghostH'⟩
    rcases hrel with ⟨henvH, hrho_eq, rfl, hcons⟩
    dsimp only at henvH hcons
    have hcc' : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k = .ok jumps := by
      rw [hcons1] at hcons; cases hcons; exact hcc1
    have hsbp' := consumeArg_sharedBoolPreds hrc.2.1 hsbp hcons
    have hjsc' := jpsScopeIn_consumeArg hrc.2.1 hcons hjsc
    have hjok' := jpsOk_mut_step_sameEnvH (ghostH' := ghostH') hjok
      (consumeArg_ctx_props hrc.2.1 hcl hcons) henvH
      (fun z hz => ⟨(hrho_eq z hz).2, (hrho_eq z hz).1⟩) (fun _ h => h)
    have hmap_info :
        (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map JpEntry.info =
          jpsOk.map JpEntry.info := by
      simp [List.map_map, Function.comp_def]
    have hjmut' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := fun e he => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0
    have hpb' : ∀ e ∈ (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }),
        ∀ pvs, e.PBody pvs := fun e he pvs => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact hpb e0 he0 pvs
    exact perceus_code_sim hmwf hcompat k (hmap_info ▸ hcc') (hmap_info ▸ hwf') (hmap_info ▸ hpr')
      hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex' hsmwf' hsh' hres'
      (hmap_info ▸ hjsc') hjok' hjmut' hpb' hq hx
  | .uset x i y k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    obtain ⟨hchk, hclv, hcc1⟩ := checkCode_uset_unwrap hcc
    refine uset_step hwf hchk hclv hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hex hsmwf hsh hres ?_
    rintro ⟨ctx', envP', envH', extH', ghostH'⟩ σ' ρP' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth'
      hhih' hep' hsbv' hex' hsmwf' hsh' hres' ⟨rfl, rfl, henvH, hrho_eq⟩
    exact perceus_code_sim hmwf hcompat k
      (by simpa [List.map_map, Function.comp_def] using hcc1)
      (by simpa [List.map_map, Function.comp_def] using hwf')
      (by simpa [List.map_map, Function.comp_def] using hpr')
      hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp hex' hsmwf' hsh' hres'
      (by simpa [List.map_map, Function.comp_def] using hjsc)
      (jpsOk_mut_step_sameEnvH (ghostH' := ghostH') hjok ⟨fun _ => ⟨rfl, fun h => h⟩, fun _ h => h⟩
        henvH (fun z hz => ⟨(hrho_eq z hz).2, (hrho_eq z hz).1⟩) (fun _ h => h))
      (fun e he => by
        rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
        simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0)
      (fun e he pvs => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hpb e0 he0 pvs) hq hx
  | .sset x n off y ty k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    obtain ⟨hchk, hclv, hcc1⟩ := checkCode_sset_unwrap hcc
    refine sset_step hwf hchk hclv hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hex hsmwf hsh hres ?_
    rintro ⟨ctx', envP', envH', extH', ghostH'⟩ σ' ρP' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth'
      hhih' hep' hsbv' hex' hsmwf' hsh' hres' ⟨rfl, rfl, henvH, hrho_eq⟩
    exact perceus_code_sim hmwf hcompat k
      (by simpa [List.map_map, Function.comp_def] using hcc1)
      (by simpa [List.map_map, Function.comp_def] using hwf')
      (by simpa [List.map_map, Function.comp_def] using hpr')
      hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp hex' hsmwf' hsh' hres'
      (by simpa [List.map_map, Function.comp_def] using hjsc)
      (jpsOk_mut_step_sameEnvH (ghostH' := ghostH') hjok ⟨fun _ => ⟨rfl, fun h => h⟩, fun _ h => h⟩
        henvH (fun z hz => ⟨(hrho_eq z hz).2, (hrho_eq z hz).1⟩) (fun _ h => h))
      (fun e he => by
        rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
        simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0)
      (fun e he pvs => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hpb e0 he0 pvs) hq hx
  | .setTag x cidx k =>
    intro Jh Jp Qp Xp Qh Xh jpsOk rf0 rf σ0 σ sm ρP rem wr rcr jumps
      hcc hwf hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsmwf hsh hres
      hjsc hjok hjmut hpb hq hx
    obtain ⟨hchk, hcc1⟩ := checkCode_setTag_unwrap hcc
    refine setTag_step hwf hchk hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hex hsmwf hsh hres ?_
    rintro ⟨ctx', envP', envH', extH', ghostH'⟩ σ' ρP' hwf' hpr' hrc' hcl' hpo' hno' hpcb' hsth'
      hhih' hep' hsbv' hex' hsmwf' hsh' hres' ⟨rfl, rfl, henvH, hrho_eq⟩
    exact perceus_code_sim hmwf hcompat k
      (by simpa [List.map_map, Function.comp_def] using hcc1)
      (by simpa [List.map_map, Function.comp_def] using hwf')
      (by simpa [List.map_map, Function.comp_def] using hpr')
      hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp hex' hsmwf' hsh' hres'
      (by simpa [List.map_map, Function.comp_def] using hjsc)
      (jpsOk_mut_step_sameEnvH (ghostH' := ghostH') hjok ⟨fun _ => ⟨rfl, fun h => h⟩, fun _ h => h⟩
        henvH (fun z hz => ⟨(hrho_eq z hz).2, (hrho_eq z hz).1⟩) (fun _ h => h))
      (fun e he => by
        rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
        simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0)
      (fun e he pvs => by rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hpb e0 he0 pvs)
      hq hx
termination_by c => sizeOf c
decreasing_by all_goals (simp; try (first | exact hlt_b | omega))
theorem applyArgs_preserves_not_parent_sp {ctx ctx1 : RcCtx} {as : List LcArg}
    {bs : List Bool} {x : Nat} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hvars : ∀ v ∈ ctx.vars, v.parent? ≠ some x)
    (hpreds : ∀ p ∈ ctx.sharedPreds, p.1 ≠ x ∧ p.2 ≠ x) (ha : ctx.applyArgs as bs = .ok ctx1) :
    (∀ v ∈ ctx1.vars, v.parent? ≠ some x) ∧
    (∀ p ∈ ctx1.sharedPreds, p.1 ≠ x ∧ p.2 ≠ x) := by
  induction as generalizing ctx bs with
  | nil =>
    cases bs with
    | nil => simp [RcCtx.applyArgs, pure, Except.pure] at ha; subst ha; exact ⟨hvars, hpreds⟩
    | cons _ _ => simp [RcCtx.applyArgs] at ha
  | cons a rest ih =>
    cases bs with
    | nil => simp [RcCtx.applyArgs] at ha
    | cons b bs' =>
      simp only [RcCtx.applyArgs, bind, Except.bind] at ha
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte] at ha
        cases hc : ctx.checkArgLive a with
        | error _ => simp [hc] at ha
        | ok _ => simp only [hc] at ha; exact ih hnd hvars hpreds ha
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at ha
        cases hc : ctx.consumeArg a with
        | error _ => simp [hc] at ha
        | ok c' =>
          simp only [hc] at ha
          cases a with
          | erased =>
            simp [RcCtx.consumeArg, pure, Except.pure] at hc; subst hc
            exact ih hnd hvars hpreds ha
          | var z =>
            dsimp only [RcCtx.consumeArg] at hc
            have hnd' := consumeVar_nodup hnd hc
            have hsp' : ∀ p ∈ c'.sharedPreds, p.1 ≠ x ∧ p.2 ≠ x :=
              fun p hp => hpreds p (consumeVar_sharedPreds_sub hc p hp)
            have hvars' : ∀ v ∈ c'.vars, v.parent? ≠ some x := by
              unfold RcCtx.consumeVar at hc
              cases hgz : ctx.get? z with
              | none => simp [hgz] at hc
              | some vz =>
                rw [hgz] at hc; dsimp only at hc
                by_cases hs : (vz.noRc || vz.persistent) = true
                · simp [hs, pure, Except.pure] at hc; subst hc; exact hvars
                · simp only [hs, Bool.false_eq_true, ↓reduceIte,
                    beq_false_of_ne (by decide : (1 : Nat) ≠ 0)] at hc
                  by_cases hlt : vz.owned < 1
                  · simp [hlt] at hc
                  · simp only [hlt, ↓reduceIte] at hc
                    let vz' : RcVar := {
                      vz with
                      owned := vz.owned - 1
                      excl := if vz.owned - 1 == 0 then false else vz.excl
                      resetTok := if vz.owned - 1 == 0 then false else vz.resetTok }
                    have hv_put : ∀ v ∈ (ctx.put vz').vars, v.parent? ≠ some x := by
                      intro v hv
                      rcases (RcCtx.put_mem_iff hnd).mp hv with rfl | ⟨hm, _⟩
                      · exact hvars vz (RcCtx.get?_mem hgz).1
                      · exact hvars v hm
                    by_cases hinv : (vz.owned - 1 == 0 && !vz.borrowed) = true
                    · simp only [hinv, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
                      subst hc
                      intro v hv
                      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
                      by_cases hpw : (w.parent? == some z) = true <;> simp [hpw, hv_put w hw]
                    · simp only [hinv, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
                        Except.ok.injEq] at hc
                      subst hc; exact hv_put
            exact ih hnd' hvars' hsp' ha
theorem synErase_pap_val_ok {env : RcModEnv} {ct : CloTab} {ctx ctx' : RcCtx}
    {x : Nat} {ty : LcTy} {f : String} {as : List LcArg}
    (hcv : checkVal env ctx x ty (.pap f as) = .ok ctx')
    (hpvwf : perceusHoValWf env ct ctx x ty (.pap f as) = true) :
    checkVal env ctx x ty (.ctor synCtor as) = .ok ctx' ∧
    perceusValWf env ctx x ty (.ctor synCtor as) = true := by
  refine ⟨?_, ?_⟩
  · unfold checkVal at hcv ⊢
    cases hfd : env.decls.find? (·.1 == f) with
    | none => simp [hfd] at hcv
    | some di =>
      rcases di with ⟨_, _, pts, _, _⟩
      simp only [hfd] at hcv
      by_cases hge : as.length ≥ pts.length
      · simp [hge, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hcv
      · simp only [hge, ↓reduceIte] at hcv
        simpa [synCtor, LcCtor.isScalar] using hcv
  · dsimp only [perceusHoValWf] at hpvwf; simp only [Bool.and_eq_true] at hpvwf
    have h1 : synCtor.isScalar = false := rfl
    have h2 : decide (synCtor.cidx ≤ 244) = true := by decide
    have h3 : decide (synCtor.size < 256) = true := by decide
    have h4 : decide (rtMinObjBytes ≤ synCtor.byteSize) = true := by decide
    have h5 : decide (synCtor.byteSize < 65536) = true := by decide
    dsimp only [perceusValWf]
    simp [h1, h2, h3, h4, h5, hpvwf.1.1.1.1, hpvwf.1.1.1.2, hpvwf.1.2, hpvwf.2]
theorem synErase_ok {env : RcModEnv} {ct : CloTab} {retTy : LcTy} :
    ∀ (c : LcCode) (jps : List RcJpInfo) (ctx : RcCtx) (sm : List (Nat × Nat × List Bool))
      (jumps : List (Nat × RcCtx)), CtxStaticInv ctx → JpsScopeIn jps ctx →
      checkCode env retTy jps ctx c = .ok jumps →
      perceusHoCodeWf env ct retTy jps ctx sm c = true →
      checkCode env retTy jps ctx (synEraseCode c) = .ok jumps ∧
      perceusCodeWf env retTy jps ctx sm (synEraseCode c) = true := by
  let P1 : LcCode → Prop := fun c =>
    ∀ jps ctx sm jumps,
      CtxStaticInv ctx → JpsScopeIn jps ctx →
      checkCode env retTy jps ctx c = .ok jumps →
      perceusHoCodeWf env ct retTy jps ctx sm c = true →
      checkCode env retTy jps ctx (synEraseCode c) = .ok jumps ∧
      perceusCodeWf env retTy jps ctx sm (synEraseCode c) = true
  let P2 : List (LcPat × LcCode) → Prop := fun alts =>
    ∀ jps ctx sm scru scruTy tgt? jumps,
      CtxStaticInv ctx → JpsScopeIn jps ctx →
      checkAlts env retTy jps ctx scru tgt? alts = .ok jumps →
      perceusHoAltsWf env ct retTy jps ctx sm scru scruTy tgt? alts = true →
      checkAlts env retTy jps ctx scru tgt? (synEraseAlts alts) = .ok jumps ∧
      perceusAltsWf env retTy jps ctx sm scru scruTy tgt? (synEraseAlts alts) = true
  intro c
  refine @LcCode.rec P1 P2 (fun a => P1 a.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c
  · intro x ty v k ih jps ctx sm jumps hs hjps hcc hwf
    rw [checkCode.eq_1] at hcc
    cases hcv : checkVal env ctx x ty v with
    | error _ => simp [hcv, bind, Except.bind] at hcc
    | ok ctx' =>
      simp only [hcv, bind, Except.bind] at hcc
      have hwf_eq : perceusHoCodeWf env ct retTy jps ctx sm (.let_ x ty v k) =
          (perceusHoValWf env ct ctx x ty v && valScalarWfHo sm ty v &&
            match checkVal env ctx x ty v with
            | .ok ctx1 => perceusHoCodeWf env ct retTy jps ctx1
                (match v with | .ctor ci _ => ctorBindMask x ci sm | _ => sm.filter (·.1 != x)) k
            | .error _ => false) := by cases v <;> rfl
      rw [hwf_eq] at hwf
      simp only [hcv, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hpvwf, hsv⟩, hwfK⟩
      obtain ⟨hs', hkeep'⟩ := checkVal_ho_static_invs hs hpvwf hcv
      have hjps' := jpsScopeIn_mono hjps hkeep'
      cases v with
      | pap f as =>
        obtain ⟨hcv_syn, hpvwf_syn⟩ := synErase_pap_val_ok hcv hpvwf
        obtain ⟨hccK', hwfK'⟩ := ih jps ctx' (sm.filter (·.1 != x)) jumps hs' hjps' hcc hwfK
        dsimp only [synEraseCode]
        have hsv_syn : valScalarWf sm ty (.ctor synCtor as) = true := hsv
        have hsm_eq : ctorBindMask x synCtor sm = sm.filter (·.1 != x) := rfl
        refine ⟨?_, ?_⟩
        · rw [checkCode.eq_1]; simp [hcv_syn, bind, Except.bind, hccK']
        · rw [perceusCodeWf.eq_1]; simp [hpvwf_syn, hsv_syn, hcv_syn, hsm_eq, hwfK']
      | ap f as =>
        dsimp only [perceusHoValWf] at hpvwf; simp only [Bool.and_eq_true] at hpvwf
        have hfr : binderFreshOwned ctx x = true := hpvwf.1.1.1.1.1.1.1
        have hty : ty = .tobject := (lcTy_beq_iff ty .tobject).mp hpvwf.1.1.1.1.1.1.2
        subst hty
        have hans : argsNonScalar ctx (.var f :: as) = true := hpvwf.1.1.1.2
        have hnost : argsNoSharedTarget ctx (.var f :: as)
            (List.replicate (as.length + 1) false) = true := by
          rw [Nat.add_comm]; exact hpvwf.1.1.2
        unfold checkVal at hcv
        cases h1 : ctx.consumeVar f 1 with
        | error _ => simp [h1, bind, Except.bind] at hcv
        | ok c1 =>
          simp only [h1, bind, Except.bind] at hcv
          cases h2 : c1.applyArgs as (List.replicate as.length false) with
          | error _ => simp [h2] at hcv
          | ok ctx2 =>
            simp only [h2, pure, Except.pure, Except.ok.injEq] at hcv
            have ha_all : ctx.applyArgs (.var f :: as)
                (List.replicate (as.length + 1) false) = .ok ctx2 := by
              change (do
                  let c1 ← ctx.consumeVar f 1
                  c1.applyArgs as (List.replicate as.length false)) = .ok ctx2
              simp [h1, h2, Bind.bind, Except.bind]
            have hfr_p : (∀ v ∈ ctx.vars, v.parent? ≠ some x) ∧
                (∀ p ∈ ctx.sharedPreds, p.1 ≠ x ∧ p.2 ≠ x) := by
              have h0 := hfr
              simp only [binderFreshOwned, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h0
              exact ⟨h0.1.1, h0.1.2⟩
            obtain ⟨hpar2, hsp2⟩ := applyArgs_preserves_not_parent_sp hs.1 hfr_p.1 hfr_p.2 ha_all
            let ctxA := ctx2.bindOwned x .tobject (excl := true)
            have hnd2 := applyArgs_nodup hs.1 ha_all
            have hndA : (ctxA.vars.map RcVar.id).Nodup := ctx2.put_nodup hnd2 _
            let vxA : RcVar := {
              id := x, ty := .tobject, noRc := false, persistent := false,
              owned := 1, borrowed := false, parent? := none, excl := true, resetTok := false }
            have hctxA_eq : ctxA = ctx2.put vxA := rfl
            have hgetA : ctxA.get? x = some vxA := by
              rw [hctxA_eq]; simpa [vxA] using get?_put_self ctx2 hnd2 vxA
            have hexclA : ctxA.checkExcl x "del" = .ok () := by
              simp [RcCtx.checkExcl, hgetA, vxA, pure, Except.pure]
            let vx0 : RcVar := {
              id := x, ty := .tobject, noRc := false, persistent := false,
              owned := 0, borrowed := false, parent? := none, excl := false, resetTok := false }
            have hpar0 : ∀ v ∈ (ctxA.put vx0).vars, v.parent? ≠ some x := by
              intro v hv
              rw [hctxA_eq, put_put_same_id ctx2 vxA vx0 rfl] at hv
              rcases (RcCtx.put_mem_iff hnd2).mp hv with rfl | ⟨hm, _⟩
              · simp [vx0]
              · exact hpar2 v hm
            have hsp0 : ∀ p ∈ (ctxA.put vx0).sharedPreds, p.2 ≠ x := fun p hp => (hsp2 p hp).2
            have hconsA : ctxA.consumeVar x 1 = .ok (ctx2.put vx0) := by
              unfold RcCtx.consumeVar; rw [hgetA]; dsimp only [vxA]
              simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                beq_false_of_ne (by decide : (1 : Nat) ≠ 0), Nat.lt_irrefl, Nat.sub_self,
                beq_self_eq_true, Bool.not_false, Bool.and_self, pure, Except.pure,
                Except.ok.injEq]
              rw [invalidateChildren_noop hpar0 hsp0, hctxA_eq,
                put_put_same_id ctx2 vxA vx0 rfl]
            have hget0 : (ctx2.put vx0).get? x = some vx0 := by
              simpa [vx0] using get?_put_self ctx2 hnd2 vx0
            have hfr0 : binderFreshOwned (ctx2.put vx0) x = true := by
              unfold binderFreshOwned; rw [hget0]
              refine Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩, rfl⟩
              · refine List.all_eq_true.mpr fun u hu => bne_iff_ne.mpr ?_
                rcases (RcCtx.put_mem_iff hnd2).mp hu with rfl | ⟨hm, _⟩
                · simp [vx0]
                · exact hpar2 u hm
              · exact List.all_eq_true.mpr fun p hp =>
                  Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr (hsp2 p hp).1,
                    bne_iff_ne.mpr (hsp2 p hp).2⟩
            have hcv_lit : checkVal env (ctx2.put vx0) x .tobject (.lit (.nat 0)) = .ok ctx' := by
              unfold checkVal
              have hlt0 : (0 : Nat) < 2 ^ 63 := by decide
              simp only [LcTy.needsRc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt0,
                pure, Except.pure, Except.ok.injEq]
              unfold RcCtx.bindOwned at hcv ⊢; dsimp only at hcv ⊢
              let vx1 : RcVar := {
                id := x, ty := .tobject, noRc := !LcTy.tobject.needsRc,
                persistent := if (!LcTy.tobject.needsRc) = true then false else false,
                owned := if (!LcTy.tobject.needsRc || false) = true then 0 else 1,
                borrowed := false, parent? := none,
                excl := if (!LcTy.tobject.needsRc || false) = true then false else false,
                resetTok := if (!LcTy.tobject.needsRc || false) = true then false else false }
              exact (put_put_same_id ctx2 vx0 vx1 rfl).trans hcv
            have hcv_ctor : checkVal env ctx x .tobject (.ctor synCtor (.var f :: as)) =
                .ok ctxA := by
              unfold checkVal
              have hsc_f : synCtor.isScalar = false := rfl
              simp only [hsc_f, Bool.false_eq_true, ↓reduceIte, List.length_cons, ha_all,
                bind, Except.bind, pure, Except.pure, ctxA]
            have hpvwf_ctor : perceusValWf env ctx x .tobject (.ctor synCtor (.var f :: as)) =
                true := by
              have h1' : synCtor.isScalar = false := rfl
              have h2' : decide (synCtor.cidx ≤ 244) = true := by decide
              have h3' : decide (synCtor.size < 256) = true := by decide
              have h4' : decide (rtMinObjBytes ≤ synCtor.byteSize) = true := by decide
              have h5' : decide (synCtor.byteSize < 65536) = true := by decide
              dsimp only [perceusValWf]
              simp only [LcTy.needsRc, hfr, h1', Bool.false_eq_true, ↓reduceIte,
                h2', h3', h4', h5', hans, List.length_cons, hnost, Bool.and_self]
            have hsv_ctor : valScalarWf sm .tobject (.ctor synCtor (.var f :: as)) = true := by
              dsimp only [valScalarWfHo] at hsv
              simp only [valScalarWf, List.all_cons, argScalarInit]; exact hsv
            have hpvwf_lit : perceusValWf env (ctx2.put vx0) x .tobject (.lit (.nat 0)) = true := by
              have hne_o : (LcTy.tobject != LcTy.object) = true := rfl
              dsimp only [perceusValWf]; simp [hfr0, LcTy.isScalar, hne_o]
            have hsm_idem : ((sm.filter (·.1 != x)).filter (·.1 != x)).filter (·.1 != x) =
                sm.filter (·.1 != x) := by simp [List.filter_filter]
            obtain ⟨hccK', hwfK'⟩ := ih jps ctx' (sm.filter (·.1 != x)) jumps hs' hjps'
              (hcv ▸ hcc) (hcv ▸ hwfK)
            dsimp only [synEraseCode]
            refine ⟨?_, ?_⟩
            · rw [checkCode.eq_1]; simp only [hcv_ctor, bind, Except.bind]
              rw [checkCode.eq_13]; simp only [hexclA, hconsA, bind, Except.bind]
              rw [checkCode.eq_1]; simp only [hcv_lit, bind, Except.bind]; exact hccK'
            · rw [perceusCodeWf.eq_1]
              have hsm_c : ctorBindMask x synCtor sm = sm.filter (·.1 != x) := rfl
              simp only [hpvwf_ctor, hsv_ctor, hcv_ctor, hsm_c, Bool.true_and]
              rw [perceusCodeWf.eq_17]; simp only [hconsA]
              have hwf_lit_eq : perceusCodeWf env retTy jps (ctx2.put vx0)
                  ((sm.filter (·.1 != x)).filter (·.1 != x))
                  (.let_ x .tobject (.lit (.nat 0)) (synEraseCode k)) =
                  (perceusValWf env (ctx2.put vx0) x .tobject (.lit (.nat 0)) &&
                    valScalarWf ((sm.filter (·.1 != x)).filter (·.1 != x))
                      .tobject (.lit (.nat 0)) &&
                    match checkVal env (ctx2.put vx0) x .tobject (.lit (.nat 0)) with
                    | .ok ctx1 => perceusCodeWf env retTy jps ctx1
                        (((sm.filter (·.1 != x)).filter (·.1 != x)).filter (·.1 != x))
                        (synEraseCode k)
                    | .error _ => false) := rfl
              rw [hwf_lit_eq]
              have hsv_lit : valScalarWf ((sm.filter (·.1 != x)).filter (·.1 != x)) .tobject
                  (.lit (.nat 0)) = true := rfl
              simp only [hpvwf_lit, hsv_lit, hcv_lit, hsm_idem, Bool.true_and]; exact hwfK'
      | reset _ _ | reuse _ _ _ _ =>
        exact False.elim (Bool.false_ne_true (Bool.and_eq_true _ _ |>.mp hpvwf).2)
      | lit _ | erased | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
      | fap _ _ | box _ _ | unbox _ | isShared _ =>
        dsimp only [perceusHoValWf] at hpvwf; dsimp only [valScalarWfHo] at hsv
        obtain ⟨hccK', hwfK'⟩ := ih jps ctx' _ jumps hs' hjps' hcc hwfK
        dsimp only [synEraseCode]
        refine ⟨?_, ?_⟩
        · rw [checkCode.eq_1]; simp [hcv, Bind.bind, Except.bind, hccK']
        · first
          | (rw [perceusCodeWf.eq_1]; simp [hpvwf, hsv, hcv, hwfK'])
          | (rw [perceusCodeWf.eq_2 _ _ _ _ _ _ _ _ _ (by intro _ _ h; cases h)]
             simp [hpvwf, hsv, hcv, hwfK'])
  · intro j ps body k ihB ihK jps ctx sm jumps hs hjps hcc hwf
    rw [checkCode.eq_2] at hcc; dsimp only at hcc
    obtain ⟨jumpsK, hckK, hrest⟩ := except_bind_ok hcc
    obtain ⟨optC, hmg, hrest2⟩ := except_bind_ok hrest
    let baseCtx := optC.getD ctx
    have hbase_eq : jpBaseCtx env retTy jps ctx j ps k = baseCtx := jpBaseCtx_eq_of_check hckK hmg
    rw [perceusHoCodeWf.eq_def] at hwf; dsimp only at hwf
    rw [hbase_eq] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨⟨hall_ne, hndP_b⟩, hfrB⟩, hall_sc⟩, hjlnm_k⟩, hwfK⟩, hwfB⟩
    have hndP := of_decide_eq_true hndP_b
    let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := ctx.vars.map (·.id) }
    have hnotJ : j ∉ jps.map RcJpInfo.id := fun hmem => by
      obtain ⟨info, hi, hid⟩ := List.mem_map.mp hmem
      have hne := List.all_eq_true.mp hall_ne info hi
      simp [hid] at hne
    have hjpsK : JpsScopeIn (jInfo :: jps) ctx := by
      refine ⟨List.nodup_cons.mpr ⟨hnotJ, hjps.1⟩, fun info hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact ⟨hndP, hs.1, fun id hid => (get?_isSome_iff_mem_map_id ctx id).mpr hid⟩
      · exact hjps.2 info hi'
    obtain ⟨hckK_s, hwfK_s⟩ := ihK (jInfo :: jps) ctx sm jumpsK hs hjpsK hckK hwfK
    have hbase_syn : jpBaseCtx env retTy jps ctx j ps (synEraseCode k) = baseCtx :=
      jpBaseCtx_eq_of_check hckK_s hmg
    have hResK := checkCode_static_invs hs hjpsK hckK_s hwfK_s
    have hbase_invs := jpBaseCtx_invs_of_jumps hs hmg fun c hc => by
      obtain ⟨jc, hjc, rfl⟩ := List.mem_map.mp hc
      have hmem := (List.mem_filter.mp hjc).1
      have hjeq : jc.1 = j := beq_iff_eq.mp (List.mem_filter.mp hjc).2
      obtain ⟨hsc, info, hi, hid, hperm⟩ := hResK jc hmem
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact ⟨hsc, hperm⟩
      · exact absurd (hid.trans hjeq) fun heq => hnotJ (heq ▸ List.mem_map.mpr ⟨info, hi', rfl⟩)
    obtain ⟨hsBP, hkeepBP⟩ := bindParams_static_invs hbase_invs.1 hndP hfrB
    have hjpsB : JpsScopeIn jps (baseCtx.bindParams ps) :=
      jpsScopeIn_mono hjps fun id hid => hkeepBP id (hbase_invs.2.2.1 id hid)
    have hckB_ex : ∃ jumpsB, checkCode env retTy jps (baseCtx.bindParams ps) body = .ok jumpsB ∧
        jumps = jumpsK.filter (·.1 != j) ++ jumpsB := by
      cases optC <;> (
        simp only [baseCtx, Option.getD_none, Option.getD_some, bind, Except.bind,
          pure, Except.pure] at hrest2 ⊢
        obtain ⟨jb, hB, hp⟩ := except_bind_ok hrest2
        simp only [Except.ok.injEq] at hp
        exact ⟨jb, hB, hp.symm⟩)
    obtain ⟨jumpsB, hckB, rfl⟩ := hckB_ex
    obtain ⟨hckB_s, hwfB_s⟩ := ihB jps (baseCtx.bindParams ps) [] jumpsB hsBP hjpsB hckB hwfB
    dsimp only [jInfo] at hckK_s hwfK_s
    change checkCode env retTy jps ctx (.jp j ps (synEraseCode body) (synEraseCode k)) = _ ∧
      perceusCodeWf env retTy jps ctx sm (.jp j ps (synEraseCode body) (synEraseCode k)) = true
    refine ⟨?_, ?_⟩
    · rw [checkCode.eq_2]; dsimp only
      rw [hckK_s]; simp only [Bind.bind, Except.bind, hmg]
      have hbc : baseCtx = optC.getD ctx := rfl
      rw [hbc] at hckB_s
      cases optC with
      | none => dsimp only [Option.getD] at hckB_s; simp [hckB_s, pure, Except.pure]
      | some c' => dsimp only [Option.getD] at hckB_s; simp [hckB_s, pure, Except.pure]
    · rw [perceusCodeWf.eq_3]; dsimp only
      rw [hbase_syn, synErase_jpLiveNoMut]
      simp only [hall_ne, hndP_b, hfrB, hall_sc, hjlnm_k, hwfK_s, hwfB_s, Bool.and_self]
  · intro j as jps ctx sm jumps _ _ hcc hwf
    rw [perceusHoCodeWf.eq_def] at hwf; exact ⟨hcc, hwf⟩
  · intro x alts ihA jps ctx sm jumps hs hjps hcc hwf
    rw [checkCode.eq_4] at hcc; rw [perceusHoCodeWf.eq_def] at hwf; dsimp only at hwf
    obtain ⟨u, hclv, hca⟩ := except_bind_ok hcc; cases u
    cases hgx : ctx.get? x with
    | none => simp [hgx] at hwf
    | some vx =>
      rw [hgx] at hwf
      obtain ⟨hca_s, hwfA_s⟩ := ihA jps ctx sm x vx.ty _ jumps hs hjps hca hwf
      change checkCode env retTy jps ctx (.cases x (synEraseAlts alts)) = _ ∧
        perceusCodeWf env retTy jps ctx sm (.cases x (synEraseAlts alts)) = true
      refine ⟨?_, ?_⟩
      · rw [checkCode.eq_4]; simp [hclv, hca_s, bind, Except.bind]
      · rw [perceusCodeWf.eq_5]; simp [hgx, hwfA_s]
  · intro a _ _ _ _ _ _ hcc hwf; rw [perceusHoCodeWf.eq_def] at hwf; exact ⟨hcc, hwf⟩
  · intro _ _ _ _ _ _ hcc _; exact ⟨hcc, rfl⟩
  · intro x i y k ih jps ctx sm jumps hs hjps hcc hwf
    rw [checkCode.eq_7] at hcc; rw [perceusHoCodeWf.eq_def] at hwf
    obtain ⟨_, hchk, hrest⟩ := except_bind_ok hcc
    obtain ⟨ctx1, hca, hk⟩ := except_bind_ok hrest
    simp only [hca, Bool.and_eq_true] at hwf
    have hcons : CtxStaticInv ctx1 ∧
        (∀ id, (ctx.get? id).isSome = true → (ctx1.get? id).isSome = true) := by
      cases y with
      | erased =>
        simp [RcCtx.consumeArg, pure, Except.pure] at hca; subst hca
        exact ⟨hs, fun _ h => h⟩
      | var yid =>
        exact ⟨ctxStaticInv_consumeVar hs hca, fun id hid => get?_isSome_consumeVar hca id hid⟩
    obtain ⟨hk_s, hwfk_s⟩ := ih jps ctx1 sm jumps hcons.1 (jpsScopeIn_mono hjps hcons.2) hk hwf.2
    dsimp only [synEraseCode]
    refine ⟨?_, ?_⟩
    · rw [checkCode.eq_7]; simp [hchk, hca, hk_s, bind, Except.bind]
    · rw [perceusCodeWf.eq_def]; simp [hwf.1.1, hwf.1.2, hca, hwfk_s]
  · intro x i y k ih jps ctx sm jumps hs hjps hcc hwf
    obtain ⟨hchk, hly, hk⟩ := checkCode_uset_unwrap hcc
    rw [perceusHoCodeWf.eq_def] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨hk_s, hwfk_s⟩ := ih jps ctx _ jumps hs hjps hk hwf.2
    dsimp only [synEraseCode]
    refine ⟨?_, ?_⟩
    · rw [checkCode.eq_8]; simp [hchk, hly, hk_s, bind, Except.bind]
    · rw [perceusCodeWf.eq_12]; simp [hwf.1.1.1, hwf.1.1.2, hwf.1.2, hwfk_s]
  · intro x n off y ty k ih jps ctx sm jumps hs hjps hcc hwf
    obtain ⟨hchk, hly, hk⟩ := checkCode_sset_unwrap hcc
    rw [perceusHoCodeWf.eq_def] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨hk_s, hwfk_s⟩ := ih jps ctx _ jumps hs hjps hk hwf.2
    dsimp only [synEraseCode]
    refine ⟨?_, ?_⟩
    · rw [checkCode.eq_9]; simp [hchk, hly, hk_s, bind, Except.bind]
    · rw [perceusCodeWf.eq_13]; simp [hwf.1.1.1.1, hwf.1.1.1.2, hwf.1.1.2, hwf.1.2, hwfk_s]
  · intro x cidx k ih jps ctx sm jumps hs hjps hcc hwf
    obtain ⟨hchk, hk⟩ := checkCode_setTag_unwrap hcc
    rw [perceusHoCodeWf.eq_def] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨hk_s, hwfk_s⟩ := ih jps ctx sm jumps hs hjps hk hwf.2
    dsimp only [synEraseCode]
    refine ⟨?_, ?_⟩
    · rw [checkCode.eq_10]; simp [hchk, hk_s, bind, Except.bind]
    · rw [perceusCodeWf.eq_14]; simp [hwf.1.1, hwf.1.2, hwfk_s]
  · intro x n chk k ih jps ctx sm jumps hs hjps hcc hwf
    obtain ⟨v, hgx, hvl, hk⟩ := checkCode_inc_ctx hcc
    rw [perceusHoCodeWf.eq_def] at hwf
    simp only [hgx, Bool.and_eq_true] at hwf; dsimp only [synEraseCode]
    by_cases hsk : (v.noRc || v.persistent || n == 0) = true
    · simp only [hsk, ↓reduceIte] at hk hwf
      obtain ⟨hk_s, hwfk_s⟩ := ih jps ctx sm jumps hs hjps hk hwf.2.2
      refine ⟨?_, ?_⟩
      · rw [checkCode.eq_11]; simp [hgx, hvl, hsk, hk_s]
      · rw [perceusCodeWf.eq_15]; simp only [hgx, hsk, ↓reduceIte, Bool.and_eq_true]
        exact ⟨hwf.1, hwf.2.1, hwfk_s⟩
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk hwf
      obtain ⟨hs1, hk1⟩ := ctxStaticInv_inc hs hgx
      obtain ⟨hk_s, hwfk_s⟩ := ih jps _ sm jumps hs1 (jpsScopeIn_mono hjps hk1) hk hwf.2.2.2
      refine ⟨?_, ?_⟩
      · rw [checkCode.eq_11]; simp [hgx, hvl, hsk, hk_s]
      · rw [perceusCodeWf.eq_15]
        simp only [hgx, hsk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwfk_s⟩
  · intro x n chk k ih jps ctx sm jumps hs hjps hcc hwf
    rw [checkCode.eq_12] at hcc; rw [perceusHoCodeWf.eq_def] at hwf
    obtain ⟨ctx1, hcons, hk⟩ := except_bind_ok hcc
    cases hgx : ctx.get? x with
    | none => simp [hgx] at hwf
    | some v =>
      simp only [hgx, hcons, Bool.and_eq_true] at hwf
      have hs1 := ctxStaticInv_consumeVar hs hcons
      obtain ⟨hk_s, hwfk_s⟩ := ih jps ctx1 sm jumps hs1
        (jpsScopeIn_mono hjps (fun id hid => get?_isSome_consumeVar hcons id hid)) hk hwf.2
      dsimp only [synEraseCode]
      refine ⟨?_, ?_⟩
      · rw [checkCode.eq_12]; simp [hcons, hk_s, bind, Except.bind]
      · rw [perceusCodeWf.eq_16]; simp only [hgx, hcons, Bool.and_eq_true]
        exact ⟨hwf.1, hwfk_s⟩
  · intro x k ih jps ctx sm jumps hs hjps hcc hwf
    rw [checkCode.eq_13] at hcc; rw [perceusHoCodeWf.eq_def] at hwf
    obtain ⟨_, hchk, hrest⟩ := except_bind_ok hcc
    obtain ⟨ctx1, hcons, hk⟩ := except_bind_ok hrest
    simp only [hcons] at hwf
    have hs1 := ctxStaticInv_consumeVar hs hcons
    obtain ⟨hk_s, hwfk_s⟩ := ih jps ctx1 _ jumps hs1
      (jpsScopeIn_mono hjps (fun id hid => get?_isSome_consumeVar hcons id hid)) hk hwf
    dsimp only [synEraseCode]
    refine ⟨?_, ?_⟩
    · rw [checkCode.eq_13]; simp [hchk, hcons, hk_s, bind, Except.bind]
    · rw [perceusCodeWf.eq_17]; simp [hcons, hwfk_s]
  · intro _ _ _ _ _ _ jumps _ _ hca _; exact ⟨hca, rfl⟩
  · intro hd tl ihB ihR jps ctx sm scru scruTy tgt? jumps hs hjps hca hwf
    rcases hd with ⟨pat, b⟩
    have hca_eq : checkAlts env retTy jps ctx scru tgt? ((pat, b) :: tl) =
        (do let j1 ← checkCode env retTy jps (casesBranchCtx env tgt? pat scru ctx) b
            let j2 ← checkAlts env retTy jps ctx scru tgt? tl
            pure (j1 ++ j2)) := by
      cases pat with
      | dflt => cases tgt? <;> rfl
      | ctor ci _ => cases ci <;> cases tgt? <;> rfl
    rw [hca_eq] at hca
    obtain ⟨j1, h1, hrest⟩ := except_bind_ok hca
    obtain ⟨j2, h2, hj_eq⟩ := except_bind_ok hrest
    simp only [pure, Except.pure, Except.ok.injEq] at hj_eq; subst hj_eq
    have hwf_a_eq : perceusHoAltsWf env ct retTy jps ctx sm scru scruTy tgt? ((pat, b) :: tl) =
        ((match pat with
          | .ctor _ cname => scruTy == .object → !env.scalarCtors.contains cname
          | .dflt => true) &&
          perceusHoCodeWf env ct retTy jps (casesBranchCtx env tgt? pat scru ctx) sm b &&
          perceusHoAltsWf env ct retTy jps ctx sm scru scruTy tgt? tl) := by
      cases pat with
      | dflt => cases tgt? <;> rfl
      | ctor ci _ => cases ci <;> cases tgt? <;> rfl
    rw [hwf_a_eq] at hwf
    simp only [Bool.and_eq_true] at hwf
    have hBs : CtxStaticInv (casesBranchCtx env tgt? pat scru ctx) ∧
        (∀ id, (ctx.get? id).isSome = true →
          ((casesBranchCtx env tgt? pat scru ctx).get? id).isSome = true) := by
      cases pat with
      | dflt =>
        have hd0 : casesBranchCtx env tgt? .dflt scru ctx = ctx := by cases tgt? <;> rfl
        rw [hd0]; exact ⟨hs, fun _ h => h⟩
      | ctor ci cname =>
        let ctx1 := if env.scalarCtors.contains cname then ctx.markScalarBranch scru else ctx
        have h1s : CtxStaticInv ctx1 ∧
            (∀ id, (ctx.get? id).isSome = true → (ctx1.get? id).isSome = true) := by
          by_cases hsc : env.scalarCtors.contains cname = true
          · dsimp only [ctx1]; rw [ite_eq_left hsc]; exact ctxStaticInv_markScalarBranch hs scru
          · dsimp only [ctx1]; rw [ite_eq_right hsc]; exact ⟨hs, fun _ h => h⟩
        cases tgt? with
        | none =>
          have hn0 : casesBranchCtx env none (.ctor ci cname) scru ctx = ctx1 := by cases ci <;> rfl
          rw [hn0]; exact h1s
        | some tgt =>
          cases ci with
          | zero =>
            change CtxStaticInv (ctx1.markExcl tgt) ∧ _
            obtain ⟨hs2, hk2⟩ := ctxStaticInv_markExcl h1s.1 tgt
            exact ⟨hs2, fun id hid => hk2 id (h1s.2 id hid)⟩
          | succ _ => exact h1s
    change P1 b at ihB
    obtain ⟨h1_s, hwf1_s⟩ := ihB jps _ sm j1 hBs.1 (jpsScopeIn_mono hjps hBs.2) h1 hwf.1.2
    obtain ⟨h2_s, hwf2_s⟩ := ihR jps ctx sm scru scruTy tgt? j2 hs hjps h2 hwf.2
    dsimp only [synEraseAlts]
    have hca_s_eq : checkAlts env retTy jps ctx scru tgt?
        ((pat, synEraseCode b) :: synEraseAlts tl) =
        (do let j1 ← checkCode env retTy jps (casesBranchCtx env tgt? pat scru ctx) (synEraseCode b)
            let j2 ← checkAlts env retTy jps ctx scru tgt? (synEraseAlts tl)
            pure (j1 ++ j2)) := by
      cases pat with
      | dflt => cases tgt? <;> rfl
      | ctor ci _ => cases ci <;> cases tgt? <;> rfl
    have hwf_s_eq : perceusAltsWf env retTy jps ctx sm scru scruTy tgt?
        ((pat, synEraseCode b) :: synEraseAlts tl) =
        ((match pat with
          | .ctor _ cname => scruTy == .object → !env.scalarCtors.contains cname
          | .dflt => true) &&
          perceusCodeWf env retTy jps (casesBranchCtx env tgt? pat scru ctx) sm (synEraseCode b) &&
          perceusAltsWf env retTy jps ctx sm scru scruTy tgt? (synEraseAlts tl)) := by
      cases pat with
      | dflt => cases tgt? <;> rfl
      | ctor ci _ => cases ci <;> cases tgt? <;> rfl
    refine ⟨?_, ?_⟩
    · rw [hca_s_eq]; simp [h1_s, h2_s, bind, Except.bind, pure, Except.pure]
    · rw [hwf_s_eq]
      have hpat_ok := hwf.1.1
      cases pat <;> exact Bool.and_eq_true _ _ |>.mpr
        ⟨Bool.and_eq_true _ _ |>.mpr ⟨hpat_ok, hwf1_s⟩, hwf2_s⟩
  · intro _ _ ih; exact ih
@[expose] def JpEntryOkWith (ct : CloTab) (rt : BitVec 64) (rf0 : RcFrame) (σ0 : HState)
    (Jp : PResJEnv) (Jh : HJEnv) (e : JpEntry) : Prop :=
  e.info.scopeIds = e.ctxJp.vars.map (·.id) ∧
  e.extH = rf0.extH ∧
  (e.info.params.map (·.id)).Nodup ∧
  e.info.params.all (binderFreshOwned e.baseCtx ·.id) = true ∧
  CtxStaticInv e.baseCtx ∧
  (e.baseCtx.vars.map RcVar.id).Perm e.info.scopeIds ∧
  StaticAgree (baseCtxLiveIds e.baseCtx) e.ctxJp e.baseCtx ∧
  ∀ pvs rem wr rcr, Jp e.info.id pvs rem wr rcr → e.PBody pvs →
    pvs.length = e.info.params.length ∧
    ∀ ws σ' ghostH',
      let rfB : RcFrame := {
        ctx := e.baseCtx.bindParams e.info.params,
        envP := e.envPJp.bindAll e.info.params pvs,
        envH := e.envHJp.bindAll e.info.params ws,
        extH := e.extH, ghostH := ghostH' }
      paramsMatch e.info.params ws →
      RcInvWith ct rt rfB σ' → CleanVars rfB.ctx → ParentsOwned rfB.ctx → NoRcCorrect rfB.ctx →
      ParentChildBacked rfB σ'.objs → SharedTargetsHeap rfB →
      HandlesInHeap (rfB.extH ++ rfB.ghostH) σ'.objs →
      EntryPres rf0 σ0 rfB σ' → SharedBoolVars rfB.ctx → SharedBoolPreds rfB.ctx →
      ExclCtorHeap rfB → ResStateInv σ' rem wr rcr →
      Jh e.info.id ws σ'
@[expose] def JpsOkWith (ct : CloTab) (rt : BitVec 64) (rf0 : RcFrame) (σ0 : HState)
    (Jp : PResJEnv) (Jh : HJEnv) (jpsOk : List JpEntry) (rf : RcFrame) (ρP : PValEnv)
    (jumps : List (Nat × RcCtx)) : Prop :=
  ∀ e ∈ jpsOk, JpEntryOkWith ct rt rf0 σ0 Jp Jh e ∧ JpEntryLiveAgree e rf ρP ∧
    ∀ jc ∈ jumps, jc.1 = e.info.id → CtxWeakens e.baseCtx jc.2
theorem jpsOkWith_ctx_step {ct : CloTab} {rt : BitVec 64} {rf0 : RcFrame} {σ0 : HState}
    {Jp : PResJEnv} {Jh : HJEnv} {jpsOk : List JpEntry} {rf : RcFrame} {ρP : PValEnv}
    {jumps jumps' : List (Nat × RcCtx)} {ctx' : RcCtx} {ghostH' : List (BitVec 64)}
    (hjps : JpsOkWith ct rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hstep : (∀ z, (ctx'.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((ctx'.get? z).map RcVar.isLive = some true →
        (rf.ctx.get? z).map RcVar.isLive = some true)) ∧
      (∀ p, p ∈ ctx'.sharedPreds → p ∈ rf.ctx.sharedPreds)) (hjumps : ∀ jc ∈ jumps', jc ∈ jumps) :
    JpsOkWith ct rt rf0 σ0 Jp Jh jpsOk
      { ctx := ctx', envP := rf.envP, envH := rf.envH, extH := rf.extH, ghostH := ghostH' }
      ρP jumps' := by
  intro e he
  obtain ⟨hok, hlive, hw⟩ := hjps e he
  refine ⟨hok, ⟨fun id hid hnot hl => ?_, fun p hp h1 hnot => ?_⟩,
    fun jc hjc hjeq => hw jc (hjumps jc hjc) hjeq⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hlive.1 id hid hnot ((hstep.1 id).2 hl)
    exact ⟨h1, h2, h3, (hstep.1 id).1.trans h4, h5⟩
  · obtain ⟨hp0, heh, hty⟩ := hlive.2 p (hstep.2 p hp) h1 hnot
    exact ⟨hp0, heh, (hstep.1 p.2).1.trans hty⟩
theorem jpsOkWith_mut_step {ct : CloTab} {rt : BitVec 64} {rf0 : RcFrame} {σ0 : HState}
    {Jp : PResJEnv} {Jh : HJEnv} {jpsOk : List JpEntry} {rf : RcFrame} {ρP ρP' : PValEnv}
    {jumps jumps' : List (Nat × RcCtx)} {ctx' : RcCtx} {envP' : PValEnv} {envH' : HValEnv}
    {ghostH' : List (BitVec 64)} {x : Nat} (hjps : JpsOkWith ct rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hstep : (∀ z, z ≠ x → (ctx'.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((ctx'.get? z).map RcVar.isLive = some true →
        (rf.ctx.get? z).map RcVar.isLive = some true)) ∧
      (∀ p ∈ ctx'.sharedPreds, p.1 ≠ x → p ∈ rf.ctx.sharedPreds ∧ p.2 ≠ x))
    (henv : ∀ z, z ≠ x → envP' z = rf.envP z ∧ envH' z = rf.envH z ∧ ρP' z = ρP z)
    (hjumps : ∀ jc ∈ jumps', jc ∈ jumps) :
    JpsOkWith ct rt rf0 σ0 Jp Jh (jpsOk.map (fun e => { e with mutVars := x :: e.mutVars }))
      { ctx := ctx', envP := envP', envH := envH', extH := rf.extH, ghostH := ghostH' }
      ρP' jumps' := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  obtain ⟨hok, hlive, hw⟩ := hjps e he
  refine ⟨hok, ⟨fun id hid hnot hl => ?_, fun p hp h1 hnot => ?_⟩,
    fun jc hjc hjeq => hw jc (hjumps jc hjc) hjeq⟩
  · have hne : id ≠ x := fun hx => hnot (hx ▸ List.mem_cons_self)
    have hnot' : id ∉ e.mutVars := fun hm => hnot (List.mem_cons_of_mem _ hm)
    obtain ⟨heP, heH, hrP, hty, hl0⟩ := hlive.1 id hid hnot' ((hstep.1 id hne).2 hl)
    obtain ⟨hnP, hnH, hnR⟩ := henv id hne
    exact ⟨hnP.trans heP, hnH.trans heH, hnR.trans hrP, (hstep.1 id hne).1.trans hty, hl0⟩
  · have hne1 : p.1 ≠ x := fun hx => hnot (hx ▸ List.mem_cons_self)
    have hnot' : p.1 ∉ e.mutVars := fun hm => hnot (List.mem_cons_of_mem _ hm)
    obtain ⟨hpm, hne2⟩ := hstep.2 p hp hne1
    obtain ⟨hp0, heH, hty⟩ := hlive.2 p hpm h1 hnot'
    obtain ⟨_, hnH2, _⟩ := henv p.2 hne2
    exact ⟨hp0, hnH2.trans heH, (hstep.1 p.2 hne2).1.trans hty⟩
theorem jpsOkWith_mut_step_sameEnvH {ct : CloTab} {rt : BitVec 64} {rf0 : RcFrame}
    {σ0 : HState} {Jp : PResJEnv} {Jh : HJEnv} {jpsOk : List JpEntry} {rf : RcFrame}
    {ρP ρP' : PValEnv} {jumps jumps' : List (Nat × RcCtx)} {ctx' : RcCtx}
    {envP' : PValEnv} {envH' : HValEnv} {ghostH' : List (BitVec 64)} {x : Nat}
    (hjps : JpsOkWith ct rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hstep : (∀ z, Option.map RcVar.ty (ctx'.get? z) = Option.map RcVar.ty (rf.ctx.get? z) ∧
        (Option.map RcVar.isLive (ctx'.get? z) = some true →
          Option.map RcVar.isLive (rf.ctx.get? z) = some true)) ∧
      (∀ p, p ∈ ctx'.sharedPreds → p ∈ rf.ctx.sharedPreds)) (henvH : envH' = rf.envH)
    (henv : ∀ z ≠ x, envP' z = rf.envP z ∧ ρP' z = ρP z) (hjumps : ∀ jc ∈ jumps', jc ∈ jumps) :
    JpsOkWith ct rt rf0 σ0 Jp Jh
      (jpsOk.map fun e => { e with mutVars := x :: e.mutVars })
      { ctx := ctx', envP := envP', envH := envH', extH := rf.extH, ghostH := ghostH' }
      ρP' jumps' := by
  intro e' he'
  rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
  obtain ⟨hok, hlive, hw⟩ := hjps e he
  refine ⟨hok, ⟨fun id hid hnot hl => ?_, fun p hp h1 hnot => ?_⟩,
    fun jc hjc hjeq => hw jc (hjumps jc hjc) hjeq⟩
  · have hne : id ≠ x := fun hx => hnot (hx ▸ List.mem_cons_self)
    have hnot' : id ∉ e.mutVars := fun hm => hnot (List.mem_cons_of_mem x hm)
    obtain ⟨heP, heH, hrP, hty, hl0⟩ := hlive.1 id hid hnot' ((hstep.1 id).2 hl)
    obtain ⟨hnP, hnR⟩ := henv id hne
    exact ⟨hnP.trans heP, (congrFun henvH id).trans heH, hnR.trans hrP,
      (hstep.1 id).1.trans hty, hl0⟩
  · have hnot' : p.1 ∉ e.mutVars := fun hm => hnot (List.mem_cons_of_mem x hm)
    obtain ⟨hp0, heH, hty⟩ := hlive.2 p (hstep.2 p hp) h1 hnot'
    exact ⟨hp0, (congrFun henvH p.2).trans heH, (hstep.1 p.2).1.trans hty⟩
theorem jpsOkWith_set_jp_of_ne {ct : CloTab} {rt : BitVec 64} {rf0 rf : RcFrame}
    {σ0 : HState} {Jp : PResJEnv} {Jh : HJEnv} {jpsOk : List JpEntry} {ρP : PValEnv}
    {jumps : List (Nat × RcCtx)} {j : Nat} {Jp_j : List PVal → Nat → Nat → Nat → Prop}
    (hne : ∀ e ∈ jpsOk, e.info.id ≠ j) (h : JpsOkWith ct rt rf0 σ0 Jp Jh jpsOk rf ρP jumps) :
    JpsOkWith ct rt rf0 σ0 (Jp.set j Jp_j) Jh jpsOk rf ρP jumps := by
  intro e he
  obtain ⟨hok, hlive, hjmp⟩ := h e he
  refine ⟨⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1,
    hok.2.2.2.2.2.2.1, fun pvs rem wr rcr hJp hpb => ?_⟩, hlive, hjmp⟩
  have hne_e : e.info.id ≠ j := hne e he
  simp only [PResJEnv.set, hne_e, ↓reduceIte] at hJp
  exact hok.2.2.2.2.2.2.2 pvs rem wr rcr hJp hpb
theorem jpsOkWith_set_jh_of_ne {ct : CloTab} {rt : BitVec 64} {rf0 rf : RcFrame}
    {σ0 : HState} {Jp : PResJEnv} {Jh : HJEnv} {jpsOk : List JpEntry} {ρP : PValEnv}
    {jumps : List (Nat × RcCtx)} {j : Nat} {Jh_j : List Word → HState → Prop}
    (hne : ∀ e ∈ jpsOk, e.info.id ≠ j) (h : JpsOkWith ct rt rf0 σ0 Jp Jh jpsOk rf ρP jumps) :
    JpsOkWith ct rt rf0 σ0 Jp (Jh.set j Jh_j) jpsOk rf ρP jumps := by
  intro e he
  obtain ⟨hok, hlive, hjmp⟩ := h e he
  refine ⟨⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1,
    hok.2.2.2.2.2.2.1, fun pvs rem wr rcr hJp hpb => ?_⟩, hlive, hjmp⟩
  obtain ⟨hlen, hbody⟩ := hok.2.2.2.2.2.2.2 pvs rem wr rcr hJp hpb
  refine ⟨hlen, fun ws σ' ghostH' hpm hinv hcl hpo hnr hpcb hst hhh hep hsbv hsbp hex hrs => ?_⟩
  have hne_e : e.info.id ≠ j := hne e he
  simp only [HJEnv.set, hne_e, ↓reduceIte]
  exact hbody ws σ' ghostH' hpm hinv hcl hpo hnr hpcb hst hhh hep hsbv hsbp hex hrs
theorem PRWpHo_jp_congr_of_check {m : LcModule} {env : RcModEnv} {ct : CloTab}
    {retTy : LcTy} {Δr : PResEnv} {Q : PResPost} {X : PResXPost} (c : LcCode) :
    ∀ (jps : List RcJpInfo) (ctx : RcCtx) (J₁ J₂ : PResJEnv),
      (∀ id, (∃ info ∈ jps, info.id = id) → J₁ id = J₂ id) → ∀ (jumps : List (Nat × RcCtx)),
        checkCode env retTy jps ctx c = Except.ok jumps → ∀ (ρ : PValEnv) (rem wr rcr : Nat),
          PRWpHo m env ct retTy Δr jps ctx J₁ ρ rem wr rcr Q X c →
          PRWpHo m env ct retTy Δr jps ctx J₂ ρ rem wr rcr Q X c := by
  let P1 : LcCode → Prop := fun code =>
    ∀ (jps : List RcJpInfo) (ctx : RcCtx) (J₁ J₂ : PResJEnv),
      (∀ id, (∃ info ∈ jps, info.id = id) → J₁ id = J₂ id) →
      ∀ (jumps : List (Nat × RcCtx)),
        checkCode env retTy jps ctx code = Except.ok jumps →
        ∀ (ρ : PValEnv) (rem wr rcr : Nat),
          PRWpHo m env ct retTy Δr jps ctx J₁ ρ rem wr rcr Q X code →
          PRWpHo m env ct retTy Δr jps ctx J₂ ρ rem wr rcr Q X code
  let P2 : List (LcPat × LcCode) → Prop := fun alts =>
    ∀ (jps : List RcJpInfo) (ctx : RcCtx) (J₁ J₂ : PResJEnv),
      (∀ id, (∃ info ∈ jps, info.id = id) → J₁ id = J₂ id) →
      ∀ (scru : Nat) (target? : Option Nat) (jumps : List (Nat × RcCtx)),
        checkAlts env retTy jps ctx scru target? alts = Except.ok jumps →
        ∀ (ρ : PValEnv) (rem wr rcr : Nat),
          (PRWpHoDfltAlts m env ct retTy Δr jps ctx J₁ ρ rem wr rcr Q X alts →
            PRWpHoDfltAlts m env ct retTy Δr jps ctx J₂ ρ rem wr rcr Q X alts) ∧
          ∀ (pv : PVal) (tag : Nat) (F₁ F₂ : Prop),
            (F₁ → F₂) →
            PRWpHoCtorAlts m env ct retTy Δr jps ctx scru target? pv J₁ ρ tag rem wr rcr Q X
              alts F₁ →
            PRWpHoCtorAlts m env ct retTy Δr jps ctx scru target? pv J₂ ρ tag rem wr rcr Q X
              alts F₂
  let P3 : (LcPat × LcCode) → Prop := fun hd => P1 hd.2
  refine (@LcCode.rec P1 P2 P3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c)
  · intro x ty v k ih jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    rw [checkCode.eq_1] at hchk
    obtain ⟨ctx', hcv, hck⟩ := except_bind_ok hchk
    rw [PRWpHo.eq_1, hcv] at hpr ⊢
    exact PRValWpHo_mono (fun r rem' wr' rcr' hk => ih jps ctx' J₁ J₂ hJ jumps hck _ _ _ _ hk) hpr
  · intro j ps body k ih_body ih_k jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    rw [checkCode.eq_2] at hchk; dsimp only at hchk
    obtain ⟨jumpsK, hckK, hrest⟩ := except_bind_ok hchk
    obtain ⟨optC, hmg, hrest2⟩ := except_bind_ok hrest
    let baseCtx := optC.getD ctx
    have hckB : ∃ jumpsB, checkCode env retTy jps (baseCtx.bindParams ps) body = .ok jumpsB := by
      cases optC with
      | none =>
        simp only [bind, Except.bind, pure, Except.pure] at hrest2
        obtain ⟨jumpsB, hB, _⟩ := except_bind_ok hrest2
        exact ⟨jumpsB, hB⟩
      | some c' =>
        simp only [bind, Except.bind, pure, Except.pure] at hrest2
        obtain ⟨jumpsB, hB, _⟩ := except_bind_ok hrest2
        exact ⟨jumpsB, hB⟩
    obtain ⟨jumpsB, hB⟩ := hckB
    rw [PRWpHo.eq_2] at hpr ⊢; dsimp only at hpr ⊢
    have hbase_eq : jpBaseCtx env retTy jps ctx j ps k = baseCtx := jpBaseCtx_eq_of_check hckK hmg
    rw [hbase_eq] at hpr ⊢
    intro Jj hJj
    refine ih_k ({ id := j, params := ps, scopeIds := ctx.vars.map (·.id) } :: jps) ctx
      (J₁.set j Jj) (J₂.set j Jj)
      (fun id ⟨info, hinfo, hid⟩ => by
        funext a r' w' rc'; by_cases hjd : id = j
        · subst hjd; simp [PResJEnv.set]
        · simp only [PResJEnv.set, hjd, ↓reduceIte]
          rcases List.mem_cons.mp hinfo with rfl | hm
          · exact absurd hid.symm hjd
          · exact congrFun (congrFun (congrFun (congrFun (hJ id ⟨info, hm, hid⟩) a) r') w') rc')
      jumpsK hckK ρ rem wr rcr (hpr Jj fun as rem' wr' rcr' hlen hbody =>
        hJj as rem' wr' rcr' hlen (ih_body jps (baseCtx.bindParams ps) (J₁.set j Jj) (J₂.set j Jj)
          (fun id hid => by
            funext a r' w' rc'; by_cases hjd : id = j
            · subst hjd; simp [PResJEnv.set]
            · simp only [PResJEnv.set, hjd, ↓reduceIte]
              exact congrFun (congrFun (congrFun (congrFun (hJ id hid) a) r') w') rc')
          jumpsB hB _ _ _ _ hbody))
  · intro j as jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    rw [checkCode.eq_3] at hchk
    cases hfj : jps.find? (·.id == j) with
    | none => simp [hfj] at hchk
    | some info =>
      rw [PRWpHo.eq_3] at hpr ⊢
      cases he : ρ.evalArgs as with
      | none => simp [he] at hpr
      | some vs =>
        simp only [he] at hpr ⊢
        have hmem := List.mem_of_find?_eq_some hfj
        have hid : info.id = j :=
          beq_iff_eq.mp (List.find?_some (p := fun x : RcJpInfo => x.id == j) hfj)
        rwa [← hJ j ⟨info, hmem, hid⟩]
  · intro x alts ih_alts jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    rw [checkCode.eq_4] at hchk
    obtain ⟨_, _, hca⟩ := except_bind_ok hchk
    rw [PRWpHo.eq_4] at hpr ⊢
    cases hg : ctx.get? x with
    | none => simp [hg] at hpr
    | some vx =>
      cases hr : ρ x with
      | none => simp [hg, hr] at hpr
      | some pv =>
        cases ht : pv.tag? with
        | none => simp [hg, hr, ht] at hpr
        | some tag =>
          simp only [hg, hr, Option.bind_some, ht] at hpr ⊢
          have ha := ih_alts jps ctx J₁ J₂ hJ x _ jumps hca ρ rem wr rcr
          exact ⟨hpr.1, ha.2 _ _ _ _ ha.1 hpr.2⟩
  · intro a _ _ _ _ _ _ _ _ _ _ _ hpr; rw [PRWpHo.eq_5] at hpr ⊢; exact hpr
  · intro _ _ _ _ _ _ _ _ _ _ _ hpr; rw [PRWpHo.eq_6] at hpr ⊢; exact hpr
  · intro x i y k ih jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    rw [checkCode.eq_7] at hchk
    obtain ⟨_, _, hrest⟩ := except_bind_ok hchk
    obtain ⟨ctx1, hc1, hk⟩ := except_bind_ok hrest
    rw [PRWpHo.eq_7] at hpr ⊢
    cases h1 : ρ x with
    | none => simp [h1] at hpr
    | some xv =>
      cases h2 : ρ.evalArg y with
      | none => simp [h1, h2] at hpr
      | some yv =>
        simp only [h1, h2, hc1] at hpr ⊢
        cases hso : xv.setObj i yv with
        | none => simp [hso] at hpr
        | some r => simp only [hso] at hpr ⊢; exact ih jps ctx1 J₁ J₂ hJ jumps hk _ _ _ _ hpr
  · intro x i y k ih jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    obtain ⟨_, _, hk⟩ := checkCode_uset_unwrap hchk
    rw [PRWpHo.eq_8] at hpr ⊢
    cases h1 : ρ x with
    | none => simp [h1] at hpr
    | some xv =>
      cases h2 : ρ y with
      | none => simp [h1, h2] at hpr
      | some yv =>
        simp only [h1, h2] at hpr ⊢
        cases hs : xv.setUsize i yv with
        | none => simp [hs] at hpr
        | some xv' => simp only [hs] at hpr ⊢; exact ih jps ctx J₁ J₂ hJ jumps hk _ _ _ _ hpr
  · intro x n off y ty k ih jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    obtain ⟨_, _, hk⟩ := checkCode_sset_unwrap hchk
    rw [PRWpHo.eq_9] at hpr ⊢
    cases h1 : ρ x with
    | none => simp [h1] at hpr
    | some xv =>
      cases h2 : ρ y with
      | none => simp [h1, h2] at hpr
      | some yv =>
        simp only [h1, h2] at hpr ⊢
        cases hs : xv.setScalar n off ty yv with
        | none => simp [hs] at hpr
        | some xv' => simp only [hs] at hpr ⊢; exact ih jps ctx J₁ J₂ hJ jumps hk _ _ _ _ hpr
  · intro x cidx k ih jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    obtain ⟨_, hk⟩ := checkCode_setTag_unwrap hchk
    rw [PRWpHo.eq_10] at hpr ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => simp [hs] at hpr
    | some xv' => simp only [hs] at hpr ⊢; exact ih jps ctx J₁ J₂ hJ jumps hk _ _ _ _ hpr
  · intro x n chk k ih jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    obtain ⟨v, hgx, _, hk⟩ := checkCode_inc_ctx hchk
    rw [PRWpHo.eq_11] at hpr ⊢; simp only [hgx] at hpr ⊢
    by_cases hsk : (v.noRc || v.persistent || n == 0) = true
    · simp only [hsk, ↓reduceIte] at hk hpr ⊢
      exact ih jps ctx J₁ J₂ hJ jumps hk ρ rem wr rcr hpr
    · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hk hpr ⊢
      exact ⟨hpr.1, ih jps _ J₁ J₂ hJ jumps hk ρ rem wr (rcr - n) hpr.2⟩
  · intro x n chk k ih jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    rw [checkCode.eq_12] at hchk
    obtain ⟨ctx1, hc1, hk⟩ := except_bind_ok hchk
    rw [PRWpHo.eq_12, hc1] at hpr ⊢
    exact ⟨hpr.1, ih jps ctx1 J₁ J₂ hJ jumps hk ρ rem wr rcr hpr.2⟩
  · intro x k ih jps ctx J₁ J₂ hJ jumps hchk ρ rem wr rcr hpr
    rw [checkCode.eq_13] at hchk
    obtain ⟨_, _, hrest⟩ := except_bind_ok hchk
    obtain ⟨ctx1, hc1, hk⟩ := except_bind_ok hrest
    rw [PRWpHo.eq_13, hc1] at hpr ⊢
    exact ih jps ctx1 J₁ J₂ hJ jumps hk ρ rem wr rcr hpr
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨id, fun _ _ _ _ hF hpr => ?_⟩
    rw [PRWpHoCtorAlts.eq_1] at hpr ⊢; exact hF hpr
  · intro hd tail ih_hd ih_tail jps ctx J₁ J₂ hJ scru target? jumps hchk ρ rem wr rcr
    rcases hd with ⟨pat, b⟩
    dsimp only [P3, P1] at ih_hd
    have hca_eq : checkAlts env retTy jps ctx scru target? ((pat, b) :: tail) =
        (do let j1 ← checkCode env retTy jps (casesBranchCtx env target? pat scru ctx) b
            let j2 ← checkAlts env retTy jps ctx scru target? tail
            pure (j1 ++ j2)) := by
      cases pat with
      | dflt => cases target? <;> rfl
      | ctor ci _ => cases ci <;> cases target? <;> rfl
    rw [hca_eq] at hchk
    obtain ⟨j1, hck1, hrest⟩ := except_bind_ok hchk
    obtain ⟨j2, hck2, _⟩ := except_bind_ok hrest
    have htl := ih_tail jps ctx J₁ J₂ hJ scru target? j2 hck2 ρ rem wr rcr
    cases pat with
    | dflt =>
      have hd0 : casesBranchCtx env target? .dflt scru ctx = ctx := by cases target? <;> rfl
      rw [hd0] at hck1
      refine ⟨fun hd => ?_, fun pv tag F₁ F₂ hF hpr => ?_⟩
      · rw [PRWpHoDfltAlts.eq_2] at hd ⊢; exact ih_hd jps ctx J₁ J₂ hJ j1 hck1 ρ rem wr rcr hd
      · rw [PRWpHoCtorAlts.eq_def] at hpr ⊢; exact htl.2 pv tag F₁ F₂ hF hpr
    | ctor ci cname =>
      refine ⟨fun hd => ?_, fun pv tag F₁ F₂ hF hpr => ?_⟩
      · rw [PRWpHoDfltAlts.eq_3] at hd ⊢; exact htl.1 hd
      · have hctor_eq : ∀ (Ja : PResJEnv) (Fa : Prop) (pv : PVal) (tag : Nat),
            PRWpHoCtorAlts m env ct retTy Δr jps ctx scru target? pv Ja ρ tag rem wr rcr Q X
              ((.ctor ci cname, b) :: tail) Fa =
            if ci = tag then
              (env.scalarCtors.contains cname = true → isTaggedPVal pv = true) ∧
                PRWpHo m env ct retTy Δr jps
                  (casesBranchCtx env target? (.ctor ci cname) scru ctx)
                  Ja ρ rem wr rcr Q X b
            else
              PRWpHoCtorAlts m env ct retTy Δr jps ctx scru target? pv Ja ρ tag rem wr rcr Q X
                tail Fa := by
          intro Ja Fa pv tag; cases ci <;> cases target? <;> rfl
        rw [hctor_eq] at hpr ⊢
        by_cases hct : ci = tag
        · subst hct
          simp only [↓reduceIte] at hpr ⊢
          exact ⟨hpr.1, ih_hd jps _ J₁ J₂ hJ j1 hck1 ρ rem wr rcr hpr.2⟩
        · simp only [hct, ↓reduceIte] at hpr ⊢
          exact htl.2 pv tag F₁ F₂ hF hpr
  · intro _ _ ih; exact ih
@[simp] private theorem lcTy_beq_eq {t1 t2 : LcTy} : (t1 == t2) = true ↔ t1 = t2 := by
  cases t1 <;> cases t2 <;> decide
theorem let_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jpsOk : List JpEntry} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x : Nat}
    {ty : LcTy} {v : LcVal} {k : LcCode} {jumps : List (Nat × RcCtx)}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (hcompat : PRCallCompatHo m (modCloTab m) Δr Δh)
    (hcc : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx (.let_ x ty v k) =
      .ok jumps)
    (hpw : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
      (.let_ x ty v k) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP
      rem wr rcr Qp Xp (.let_ x ty v k))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsmwf : ShadowSmWf sm) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr) (hjsc : JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx)
    (hjok : JpsOkWith (modCloTab m) rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hjmut : ∀ e ∈ jpsOk, jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars
      (.let_ x ty v k) = true) (hpb : ∀ e ∈ jpsOk, ∀ pvs, e.PBody pvs)
    (hx : ∀ {c rem' wr' rcr' : Nat} {σ' : HState}, Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ')
    (hk : ∀ {jpsOk' : List JpEntry} {rf' : RcFrame} {σ' : HState}
      {sm' : List (Nat × Nat × List Bool)} {ρP' : PValEnv} {rem' wr' rcr' : Nat},
      checkCode (mkRcModEnv m) retTy (jpsOk'.map JpEntry.info) rf'.ctx k = .ok jumps →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk'.map JpEntry.info) rf'.ctx
        sm' k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk'.map JpEntry.info) rf'.ctx Jp ρP'
        rem' wr' rcr' Qp Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem' wr' rcr' → JpsScopeIn (jpsOk'.map JpEntry.info) rf'.ctx →
      JpsOkWith (modCloTab m) rt rf0 σ0 Jp Jh jpsOk' rf' ρP' jumps →
      (∀ e ∈ jpsOk', jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true) →
      (∀ e ∈ jpsOk', ∀ pvs, e.PBody pvs) → HWp Δh rt retTy Jh rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.let_ x ty v k) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  rw [checkCode.eq_1] at hcc
  obtain ⟨ctx', hcv, hcc_k⟩ := except_bind_ok hcc
  have hpw_eq : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy (jpsOk.map JpEntry.info)
      rf.ctx sm (.let_ x ty v k) =
      (perceusHoValWf (mkRcModEnv m) (modCloTab m) rf.ctx x ty v && valScalarWfHo sm ty v &&
        match checkVal (mkRcModEnv m) rf.ctx x ty v with
        | .ok ctx1 => perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy
            (jpsOk.map JpEntry.info) ctx1 (letNextMask x v sm) k
        | .error _ => false) := by
    cases v <;> rfl
  rw [hpw_eq, hcv, Bool.and_eq_true, Bool.and_eq_true] at hpw
  rcases hpw with ⟨⟨hpvwf, hsv⟩, hpw_k⟩
  rw [PRWpHo.eq_1, hcv] at hpr
  change HVal.wp Δh rt rf.envH ty v
    (fun r σ' => HWp Δh rt retTy Jh (rf.envH.set x ty r) Qh Xh k σ') Xh σ
  let jpsOk' := jpsOk.map fun e => { e with mutVars := x :: e.mutVars }
  have hjmp : jpsOk'.map JpEntry.info = jpsOk.map JpEntry.info := by simp [jpsOk']
  have hjmut' : ∀ e ∈ jpsOk',
      jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := by
    intro e he; obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0
  have hpb' : ∀ e ∈ jpsOk', ∀ pvs, e.PBody pvs := by
    intro e he pvs; obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he; exact hpb e0 he0 pvs
  have hs_ctx := ctxStaticInv_of hrc_iff.2.1 hcl hno hsbp
  have hst_invs := checkVal_ho_static_invs hs_ctx hpvwf hcv
  have hstep_ag := checkVal_ho_step_agree hrc_iff.2.1 hcv hpvwf
  have hfinish : ∀ {rf' : RcFrame} {σ' : HState} {pv : PVal} {rw : Word} {rem' wr' rcr' : Nat},
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) ctx' Jp
        (ρP.set x pv) rem' wr' rcr' Qp Xp k →
      rf'.ctx = ctx' → rf'.extH = rf.extH → rf'.envH = rf.envH.set x ty rw →
      (∀ z, z ≠ x → rf'.envP z = rf.envP z ∧ rf'.envH z = rf.envH z) →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf (letNextMask x v sm) →
      ShadowOk (letNextMask x v sm) rf'.ctx (ρP.set x pv) rf'.envP →
      ResStateInv σ' rem' wr' rcr' →
      HWp Δh rt retTy Jh (rf.envH.set x ty rw) Qh Xh k σ' := by
    intro rf' σ' pv rw rem' wr' rcr' hK hctx1 hext1 henvH1 henv_ne
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have hjsc' : JpsScopeIn (jpsOk'.map JpEntry.info) rf'.ctx := by
      rw [hjmp, hctx1]; exact jpsScopeIn_mono hjsc hst_invs.2
    have hjok' : JpsOkWith (modCloTab m) rt rf0 σ0 Jp Jh jpsOk' rf' (ρP.set x pv) jumps := by
      have hrf_eq : rf' = {
          ctx := ctx', envP := rf'.envP, envH := rf'.envH,
          extH := rf.extH, ghostH := rf'.ghostH } := by
        cases rf'; simp only at hctx1 hext1; subst hctx1; subst hext1; rfl
      rw [hrf_eq]
      exact jpsOkWith_mut_step hjok hstep_ag
        (fun z hz => ⟨(henv_ne z hz).1, (henv_ne z hz).2, by simp [PValEnv.set, hz]⟩)
        (fun _ h => h)
    rw [← henvH1]
    exact hk (hjmp ▸ hctx1 ▸ hcc_k) (hjmp ▸ hctx1 ▸ hpw_k) (hjmp ▸ hctx1 ▸ hK)
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hjsc' hjok' hjmut' hpb'
  have hnondecl_run :
      (∀ f as, v = .fap f as →
        (mkRcModEnv m).decls.find? (·.1 == f) = none ∧ f ≠ "outOfBounds._redArg") →
      perceusValWf (mkRcModEnv m) rf.ctx x ty v = true →
      valScalarWf sm ty v = true →
      PRValWp (mkRcModEnv m) Δr ρP ty v rem wr rcr
        (fun r rem' wr' rcr' =>
          PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr (jpsOk.map JpEntry.info) ctx' Jp
            (ρP.set x r) rem' wr' rcr' Qp Xp k) Xp →
      HVal.wp Δh rt rf.envH ty v
        (fun r σ' => HWp Δh rt retTy Jh (rf.envH.set x ty r) Qh Xh k σ') Xh σ := by
    intro hnondecl hpvwf_fo hsv_fo hpr_fo
    let Kh_e : HPost := fun rw σ'_e =>
      ∀ (σ' : HState),
        σ'_e = eraseCloState σ' →
        (∀ o ∈ σ.objs, o ∈ σ'.objs) →
        (∀ o' ∈ σ'.objs, o' ∈ σ.objs ∨ o'.tag ≠ closureTag) →
        (∀ pv, (∀ o_e ∈ (eraseCloState σ').objs, o_e.Wf) → nondeclValTag ρP ty v pv →
          (noCloRec pv = true ∧ ∀ ci as, v = .ctor ci as → ci.isScalar = true) ∨
          ∃ pv_h, ValRepWith (modCloTab m) ty pv_h rw σ'.objs ∧
            ShadowOk (letNextMask x v sm) ctx' (ρP.set x pv) (rf.envP.set x pv_h)) →
        HWp Δh rt retTy Jh (rf.envH.set x ty rw) Qh Xh k σ'
    have hrc_e := rcInv_erased_of_rcInvWith hrc
    have hwp_e : HVal.wp HEnv.bot rt rf.envH ty v Kh_e (fun c _ => Xh c σ) (eraseCloState σ) := by
      refine letVal_step (m := m) (Δr := PResEnv.bot) (Δh := HEnv.bot)
        (rf0 := eraseCloFrame rf) (rf := eraseCloFrame rf)
        (σ0 := eraseCloState σ) (σ := eraseCloState σ)
        (jpsOk := []) (Jp := PResJEnv.empty) (Jh := HJEnv.empty) (jumps := [])
        hmwf (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
        hpvwf_fo hsv_fo hcv (prValWp_nondecl_eraseClo hpvwf_fo hnondecl hpr_fo)
        (fun _ h => nomatch h) hrc_e hcl hpo hno
        (parentChildBacked_eraseClo_iff.mpr hpcb) hsth
        (handlesInHeap_eraseCloObj_iff.mpr hhih)
        (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hrc_e.1.1.2.1 hrc_e.1.2)
        hsbv hsbp
        (fun u hu hlu hexu hnou hpsu _ _ _ hPu => by
          dsimp only [eraseCloFrame, eraseCloEnvP] at hPu
          cases h0 : rf.envP u.id <;> simp [h0] at hPu
          rename_i p0; cases p0 <;> simp [eraseCloPVal] at hPu
          exact hex u hu hlu hexu hnou hpsu _ _ _ h0)
        (shadowOk_eraseClo hsh) hsmwf (resStateInv_eraseCloState_iff.mpr hres)
        ⟨List.nodup_nil, fun _ h => nomatch h⟩ ?_ (fun hE => hx hE)
      intro rf'_e σ'_e sm' ρP'_e rem' wr' rcr' _ pv_e rw
        ⟨pv, hpv_e, hK, htag⟩ hctx1 henvH1 hrho1 hsm1
        hrc_e' hcl' hpo' hno' hpcb_e' hsth_e' hhih_e' hep_e' hsbv' hsbp' hex_e'
        hsmwf' hsh_e' hres_e' _ _ _
      intro σ' hσ'_eq hmono hnonClo hextra
      subst hσ'_eq; subst hsm1; subst hrho1; subst hpv_e
      obtain ⟨vx0, hvx0_m, hvx0_id, hvx0_ty, hvx0_lv⟩ :=
        checkVal_nondecl_binds_x hrc_iff.2.1 hpvwf_fo hcv
      have hx_ty : ∀ vx ∈ rf'_e.ctx.vars, vx.id = x → vx.ty = ty := by
        intro vx hvx hvx_id
        have hg1 := rcCtx_get?_of_mem hrc_e'.2.1 hvx
        have hg0 := rcCtx_get?_of_mem (hctx1 ▸ hrc_e'.2.1) hvx0_m
        rw [hvx_id] at hg1; rw [hvx0_id, ← hctx1] at hg0
        rw [hg1] at hg0; injection hg0 with hveq; rw [hveq]; exact hvx0_ty
      have hvr_sh : ∃ pv_h, ValRepWith (modCloTab m) ty pv_h rw σ'.objs ∧
          ShadowOk (letNextMask x v sm) rf'_e.ctx (ρP.set x pv) (rf.envP.set x pv_h) := by
        rcases hextra pv hrc_e'.1.1.2.1 htag with ⟨hno_clo, hsc_ctor⟩ | ⟨pv_h, hvr_h, hsh'⟩
        · have hmask_flt : letNextMask x v sm = sm.filter (·.1 != x) := by
            by_cases hvc : ∃ ci args, v = .ctor ci args
            · rcases hvc with ⟨ci, args, rfl⟩
              have hsc := hsc_ctor ci args rfl
              simp only [LcCtor.isScalar, Bool.and_eq_true, beq_iff_eq] at hsc
              simp [letNextMask, ctorBindMask, hsc.1.2, hsc.2]
            · cases v <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hvc
          have his_x : isVarScalarInit (letNextMask x v sm) x = true := by
            rw [hmask_flt]; simp [isVarScalarInit]
          have hvx0_m' : vx0 ∈ rf'_e.ctx.vars := hctx1 ▸ hvx0_m
          have hsh_x := hsh_e' vx0 hvx0_m' hvx0_lv
          simp only [hvx0_id, his_x, ↓reduceIte, PValEnv.set] at hsh_x
          obtain ⟨pv_v, w_v, hP_v, hH_v, hvr_v, _⟩ := hrc_e'.2.2.2.1 vx0 hvx0_m' hvx0_lv
          rw [hvx0_id] at hP_v hH_v
          rw [← hsh_x] at hP_v; injection hP_v with hpv_eq; subst pv_v
          rw [henvH1] at hH_v; simp only [HValEnv.set, ↓reduceIte, Option.some.injEq] at hH_v
          have hrw_eq : rw = w_v := congrArg Prod.snd hH_v
          subst hrw_eq
          refine ⟨pv, valRepWith_of_noCloRec_erased hno_clo (hvx0_ty ▸ hvr_v), ?_⟩
          rw [hmask_flt, hctx1]
          exact shadowOk_filter_set_same (hctx1 ▸ hrc_e'.2.1) hsh
            fun z hz => (hstep_ag.1 z hz).2
        · exact ⟨pv_h, hvr_h, hctx1 ▸ hsh'⟩
      obtain ⟨pv_h, hvr_h, hsh'⟩ := hvr_sh
      have hcln_m := heapClean_of_erased_new_nonClo hrc_iff.1.1.2.1 hnonClo hrc_e'.1
      have hpres_m : ∀ o ∈ σ.objs, o.Wf → ∃ o' ∈ σ'.objs, ObjDataEq o o' :=
        fun o ho howf => ⟨o, hmono o ho, objDataEq_refl o howf⟩
      have hdeq_m : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
          ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q' := by
        intro q hq q' hq' hdeq_e
        have hqa : q'.addr = q.addr := by
          have h := hdeq_e.1; rwa [eraseCloObj_addr, eraseCloObj_addr] at h
        rw [obj_eq_of_addr_nodup hcln_m.2 hq' (hmono q hq) hqa]
        exact objDataEq_refl q (hrc_iff.1.1.2.1 q hq)
      obtain ⟨hext', hrc', hpcb', hsth', hhih', hep', hex', hsh_f, hres'⟩ :=
        unerase_let_frame hrc hep hcln_m.1.2.1 hpres_m hdeq_m (hctx1 ▸ hstep_ag.1) hx_ty henvH1
          hrc_e' hpcb_e' hsth_e' hhih_e' hep_e' hex_e' hsh_e' hres_e' hvr_h hsh'
      exact hfinish (rf' := { rf'_e with envP := rf.envP.set x pv_h })
        hK hctx1 hext' henvH1
        (fun z hz => ⟨by simp [PValEnv.set, hz],
          by dsimp only; rw [henvH1]; dsimp only [eraseCloFrame]; simp [HValEnv.set, hz]⟩)
        hrc' hcl' hpo' hno' hpcb' hsth' hhih' hep' hsbv' hsbp' hex' hsmwf' hsh_f hres'
    exact hval_wp_nondecl_unerase hpvwf_fo hsv_fo hcv hnondecl hpr_fo hrc hcl hno hsbp hsh
      (fun _ _ h => h) hwp_e
  cases v with
  | pap f as =>
    exact pap_step hcompat.2.1 hpvwf hsv hcv hpr hrc hcl hpo hno hpcb hsth hhih hep hsbp hex
      hsh hsmwf hres fun hK hctx1 hext1 henvH1 hrho1 hother1 hsm1
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
      subst hrho1; subst hsm1
      exact hfinish hK hctx1 hext1 henvH1
        (fun z hz => ⟨(hother1 z hz).1, (hother1 z hz).2.1⟩)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | ap f as =>
    exact ap_step hcompat.2.2 hpvwf hsv hcv hpr hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex
      hsh hsmwf hres (fun hK hctx1 hext1 henvH1 hrho1 hother1 hsm1
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
        subst hrho1; subst hsm1
        exact hfinish hK hctx1 hext1 henvH1
          (fun z hz => ⟨(hother1 z hz).1, (hother1 z hz).2.1⟩)
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14) hx
  | fap f as =>
    cases hfind : (mkRcModEnv m).decls.find? (·.1 == f) with
    | some entry =>
      rcases entry with ⟨nm, brs, pts, rty, isC⟩
      exact fap_decl_step_ho hmwf hcompat hfind hpvwf (List.all_eq_true.mp hsv) hcv hpr
        hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsh hres
        (fun hK hctx1 hext1 henvH1 hrho1 hother1
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
          subst hrho1
          exact hfinish hK hctx1 hext1 henvH1
            (fun z hz => ⟨(hother1 z hz).1, (hother1 z hz).2.1⟩)
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (shadowSmWf_filter_ne hsmwf) h12 h13) hx
    | none =>
      by_cases hoob : f = "outOfBounds._redArg"
      · subst hoob
        exact letVal_oob_step_ho hmwf hfind hpvwf hsv hcv (by simpa [PRValWpHo] using hpr)
          hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsh hsmwf hres
          fun hK hctx1 hext1 henvH1 henv_ne h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
            hfinish hK hctx1 hext1 henvH1 henv_ne h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      · exact hnondecl_run
          (fun _ _ h => by injection h with hf _; subst hf; exact ⟨hfind, hoob⟩)
          hpvwf hsv hpr
  | lit _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | erased => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | ctor _ _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | oproj _ _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | uproj _ _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | sproj _ _ _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | box _ _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | unbox _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | isShared _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | reset _ _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
  | reuse _ _ _ _ => exact hnondecl_run (fun _ _ h => by cases h) hpvwf hsv hpr
theorem ret_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr : Nat} {a : LcArg}
    {jumps : List (Nat × RcCtx)}
    (hcc : checkCode (mkRcModEnv m) retTy jps rf.ctx (.ret a) = .ok jumps)
    (hpw : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm (.ret a) = true)
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Qp Xp
      (.ret a))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hep : EntryPres rf0 σ0 rf σ) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr)
    (hq : ∀ {r : PVal} {rw : Word} {σ' : HState} {rf' : RcFrame} {rem' wr' rcr' : Nat},
      Qp r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
      ValRepWith (modCloTab m) retTy r rw σ'.objs →
      (¬retTy.isScalar = true → ¬retTy.needsRc = true →
        ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
      HandlesRcSound (retHandles retTy rw ++ rf'.extH ++ rf'.ghostH) σ'.objs →
      EntryPres rf0 σ0 rf' σ' → Qh rw σ') :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.ret a) σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hrc_e := rcInv_erased_of_rcInvWith hrc
  rw [PRWpHo.eq_5] at hpr
  cases hevp : ρP.evalArg a with
  | none => simp [hevp] at hpr
  | some r =>
    simp only [hevp] at hpr
    let Qp_e : PResPost := fun pv_e rem' wr' rcr' =>
      pv_e = eraseCloPVal r ∧ rem' = rem ∧ wr' = wr ∧ rcr' = rcr
    have hpr_e : PRWp m (mkRcModEnv m) retTy PResEnv.bot jps rf.ctx PResJEnv.empty
        (eraseCloEnvP ρP) rem wr rcr Qp_e Xp (.ret a) := by
      rw [PRWp.eq_5, eraseCloEnvP_evalArg, hevp]; exact ⟨rfl, rfl, rfl, rfl⟩
    let Qh_e : HPost := fun rw σ'_e =>
      σ'_e = eraseCloState σ → rf.envH.evalArgAt a retTy = some rw → Qh rw σ
    have hpw_fo : perceusCodeWf (mkRcModEnv m) retTy jps rf.ctx sm (.ret a) = true := hpw
    have hwp_e : HWp HEnv.bot rt retTy HJEnv.empty rf.envH Qh_e Xh (.ret a) (eraseCloState σ) := by
      refine ret_step (rf0 := eraseCloFrame rf) (rf := eraseCloFrame rf)
        (σ0 := eraseCloState σ) (σ := eraseCloState σ)
        hcc hpw_fo hpr_e hrc_e hcl hpo hno
        (entryPres_refl (eraseCloFrame rf) (eraseCloState σ) hrc_e.1.1.2.1 hrc_e.1.2)
        (shadowOk_eraseClo hsh) (resStateInv_eraseCloState_iff.mpr hres) ?_
      intro r_e rw σ'_e rem' wr' rcr' hQp_e _ _ hvr_e hodd hsnd_e _
      rcases hQp_e with ⟨rfl, rfl, rfl, rfl⟩
      intro hσ_eq hev_at; subst hσ_eq
      have hvr_w : ValRepWith (modCloTab m) retTy r rw σ.objs := by
        cases a with
        | erased =>
          simp only [PValEnv.evalArg, Option.some.injEq] at hevp; subst r
          exact valRepWith_of_noCloRec_erased rfl hvr_e
        | var y =>
          rw [perceusCodeWf.eq_def] at hpw_fo
          simp only [Bool.and_eq_true] at hpw_fo
          rcases hpw_fo with ⟨hinit, hvy_m⟩
          cases hgy : rf.ctx.get? y with
          | none => simp [hgy] at hvy_m
          | some vy =>
            simp only [hgy, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvy_m
            have hly : vy.isLive = true := by
              rw [checkCode.eq_5] at hcc
              by_cases hnr : retTy.needsRc = true
              · simp only [hnr, ↓reduceIte, Bind.bind, Except.bind] at hcc
                obtain ⟨c1, hcons, _⟩ := except_bind_ok hcc
                dsimp only [RcCtx.consumeArg] at hcons
                unfold RcCtx.consumeVar at hcons; rw [hgy] at hcons
                dsimp only at hcons
                by_cases hnp : (vy.noRc || vy.persistent) = true
                · rcases Bool.or_eq_true _ _ |>.mp hnp with h1 | h2 <;> simp [RcVar.isLive, *]
                · simp only [hnp, Bool.false_eq_true, ↓reduceIte,
                    beq_false_of_ne (by decide : (1 : Nat) ≠ 0)] at hcons
                  by_cases hlt : vy.owned < 1
                  · simp [hlt] at hcons
                  · simp [RcVar.isLive]; omega
              · simp only [hnr, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hcc
                obtain ⟨_, hclv, _⟩ := except_bind_ok hcc
                dsimp only [RcCtx.checkArgLive] at hclv
                unfold RcCtx.checkLive at hclv; rw [hgy] at hclv
                cases hly0 : vy.isLive <;> simp [hly0] at hclv; rfl
            have hsh_y := hsh vy (RcCtx.get?_mem hgy).1 hly
            rw [(RcCtx.get?_mem hgy).2] at hsh_y
            dsimp only [argScalarInit] at hinit; simp only [hinit, ↓reduceIte] at hsh_y
            obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
              (varInvWith_iff.mp (hrc_iff.2.2.2.1 vy (RcCtx.get?_mem hgy).1)) hly
            rw [(RcCtx.get?_mem hgy).2] at hP0 hH0
            dsimp only [PValEnv.evalArg] at hevp
            rw [← hsh_y, hevp] at hP0; injection hP0 with hp_eq; subst pv0
            simp only [HValEnv.evalArgAt, hH0] at hev_at
            split at hev_at
            · simp only [Option.some.injEq] at hev_at; subst w0
              exact valRepWith_cast hvr0 hvy_m.1.1.1.1 hvy_m.1.1.1.2 hvy_m.1.2 hvy_m.2
            · cases hev_at
      exact hq (rf' := rf) hpr hrc_iff.1 hres hvr_w hodd
        (handlesRcSound_eraseCloObj_iff.mp hsnd_e) hep
    rw [HWp.eq_5] at hwp_e ⊢
    cases ha_h : rf.envH.evalArgAt a retTy with
    | none => simp [ha_h] at hwp_e
    | some rw => simp only [ha_h] at hwp_e ⊢; exact hwp_e rfl ha_h
theorem scalarMut_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x n off cidx : Nat}
    {fs : List PVal} {pscal patch : List UInt8} {op : String} {k : LcCode}
    (hwf_k : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx
      (initScalarBytes sm x n off patch.length) k = true) (hchk : rf.ctx.checkExcl x op = .ok ())
    (hpr_k : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp
      (ρP.set x (.ctor cidx fs (writeBytesAt pscal (8 * (n - fs.length) + off) patch)))
      rem wr rcr Q Xp k)
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hexcl : ExclCtorHeap rf) (hsm : ShadowSmWf sm) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr)
    {vx : RcVar} (hgx : rf.ctx.get? x = some vx) (hvx_ns : vx.ty.isScalar = false)
    (hvx_nt : vx.ty ≠ .tagged) (hρx : ρP x = some (.ctor cidx fs pscal)) (hfs_le : fs.length ≤ n)
    (_hpat_pos : 0 < patch.length)
    (hbd_p : 8 * (n - fs.length) + off + patch.length ≤ pscal.length)
    (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx
        (initScalarBytes sm x n off patch.length) k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf (initScalarBytes sm x n off patch.length) →
      ShadowOk (initScalarBytes sm x n off patch.length) rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem wr rcr → rf'.ctx = rf.ctx ∧ rf'.extH = rf.extH ∧
        rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') : ∃ addr, ∃ (idx : Nat) (hidx : idx < σ.objs.length),
      let o := σ.objs[idx]
      rf.envH.getBV64? x = some addr ∧
      o.addr = addr ∧ o.tag ≤ 244 ∧ o.fields.length ≤ n ∧
      let bOff := 8 * (n - o.fields.length) + off
      bOff + patch.length ≤ o.scalarData.length ∧
      let scal' := writeBytesAt o.scalarData bOff patch
      HWp Δh rt retTy J rf.envH Qh Xh k
        { σ with objs := σ.objs.set idx { o with scalarData := scal' } } := by
  obtain ⟨vx', hgx', hno, hpers, hrt, hown1, hex, hlx⟩ := checkExcl_facts hchk
  rw [hgx'] at hgx; cases hgx
  obtain ⟨hscal, addr, idx, hidx, hE_x, hlen_eq, henvh_x, hgbv_x, hev, haddr, howf, hotag,
    hotle, hflen, hosc, horc1, hof⟩ := ctor_excl_obj_facts_ho hrc hclean hshd hexcl hgx'
    hno hpers hrt hown1 hex hlx hvx_ns hρx
  have hbd_h : 8 * (n - fs.length) + off + patch.length ≤ hscal.length := hlen_eq ▸ hbd_p
  let bOff := 8 * (n - fs.length) + off
  let scal' := writeBytesAt hscal bOff patch
  let o' : LcnfObj := { σ.objs[idx] with scalarData := scal' }
  have hsc_len : scal'.length = σ.objs[idx].scalarData.length := by
    rw [hosc]; exact writeBytesAt_length hbd_h
  have ho'w : o'.Wf := lcnfObj_wf_set_scalar howf hotle hsc_len
  have hne_pair : ¬(fs = [] ∧ o'.scalarData = []) := fun ⟨_, hs0⟩ => by
    have h := hsc_len; dsimp only [o'] at hs0; rw [hs0, hosc] at h; simp at h; omega
  have hcore := exclDataTagMut_lift_ho hrc hclean hpo hnorc hpcb hsth hhih hepres hsbv hexcl
    hgx' hno hpers hrt hown1 hex hvx_ns hvx_nt henvh_x hev hidx haddr horc1 hotle hof
    o' ho'w haddr horc1 hotle rfl hne_pair
  obtain ⟨hrc', hclean', hpo', hnorc', hpcb', hsth', hhih', hepres', hsbv', hexcl'⟩ := hcore
  let σ' : HState := { σ with objs := σ.objs.set idx o' }
  have hres' : ResStateInv σ' rem wr rcr :=
    resStateInv_set_le_rc hres hidx (by simp [o', horc1])
  have hsm' := shadowSmWf_initScalarBytes hsm x n off patch.length
  have hshd' := shadowOk_update_scalarBytes hsm hshd hgx' hlx hρx hE_x hbd_p hbd_h
  have hotag_o' : o'.tag = cidx := hotag
  have hstep_k := hk
    (rf' := { rf with envP := rf.envP.set x (.ctor o'.tag fs o'.scalarData) }) (σ' := σ')
    (ρP' := ρP.set x (.ctor cidx fs (writeBytesAt pscal bOff patch)))
    hwf_k hpr_k hrc' hclean' hpo' hnorc' hpcb' hsth' hhih' hepres' hsbv' hexcl'
    hsm' (by dsimp only [o'] at hotag_o' ⊢; rwa [hotag_o']) hres'
    ⟨rfl, rfl, rfl, fun z hzx => ⟨by simp [PValEnv.set, hzx], by simp [PValEnv.set, hzx]⟩⟩
  refine ⟨addr, idx, hidx, hgbv_x, haddr, hotle, hflen ▸ hfs_le,
    by simpa [bOff, hflen, hosc] using hbd_h, ?_⟩
  simpa [σ', o', bOff, scal', hflen, hosc] using hstep_k
theorem uset_step_ho {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv} {Q : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x i y : Nat} {k : LcCode}
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf.ctx sm
      (.uset x i y k) = true)
    (hchk : rf.ctx.checkExcl x "uset" = .ok ()) (hly : rf.ctx.checkLive y = .ok ())
    (hpr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp
      (.uset x i y k))
    (hrc : RcInvWith (modCloTab m) rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hexcl : ExclCtorHeap rf) (hsm : ShadowSmWf sm) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr) (hk : ∀ {rf' : RcFrame} {σ' : HState} {ρP' : PValEnv},
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps rf'.ctx
        (initScalarBytes sm x i 0 8) k = true →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps rf'.ctx Jp ρP' rem wr rcr Q Xp k →
      RcInvWith (modCloTab m) rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx →
      NoRcCorrect rf'.ctx → ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → ExclCtorHeap rf' → ShadowSmWf (initScalarBytes sm x i 0 8) →
      ShadowOk (initScalarBytes sm x i 0 8) rf'.ctx ρP' rf'.envP → ResStateInv σ' rem wr rcr →
      rf'.ctx = rf.ctx ∧ rf'.extH = rf.extH ∧
        rf'.envH = rf.envH ∧ (∀ z ≠ x, ρP' z = ρP z ∧ rf'.envP z = rf.envP z) →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (.uset x i y k) σ := by
  have hinv_e := rcInv_erased_of_rcInvWith hrc
  rw [perceusHoCodeWf.eq_def] at hwf; rw [PRWpHo.eq_8] at hpr; rw [HWp.eq_8]
  obtain ⟨vx, hgx, _, _, _, _, _, _⟩ := checkExcl_facts hchk
  obtain ⟨vy, hgy, hly_live⟩ := checkLive_facts hly
  simp only [Bool.and_eq_true, hgx, hgy, Bool.not_eq_true', beq_iff_eq] at hwf
  rcases hwf with ⟨⟨⟨_, hy_init⟩, ⟨⟨hvx_ns, hvx_nt_b⟩, hvy_sc⟩, hvy_w⟩, hwf_k⟩
  have hvx_nt : vx.ty ≠ .tagged := fun h => by rw [h] at hvx_nt_b; cases hvx_nt_b
  cases hρx : ρP x with
  | none => simp [hρx] at hpr
  | some xv =>
    cases hρy : ρP y with
    | none => simp [hρx, hρy] at hpr
    | some yv =>
      simp only [hρx, hρy] at hpr
      cases hset : xv.setUsize i yv with
      | none => simp [hset] at hpr
      | some xv' =>
        simp only [hset] at hpr
        cases yv with
        | bits w bv_y =>
          by_cases hw64 : w = 64
          · subst hw64
            cases xv with
            | ctor cidx fs pscal =>
              have hbits64 : PVal.toBits? 64 (PVal.bits 64 bv_y) = some bv_y := rfl
              simp only [PVal.setUsize, hbits64] at hset
              by_cases hfs_le : fs.length ≤ i
              · simp only [hfs_le, ↓reduceIte] at hset
                by_cases hbd_p : 8 * (i - fs.length) + 8 ≤ pscal.length
                · simp only [hbd_p, ↓reduceIte, Option.some.injEq] at hset; subst hset
                  have ⟨hvy_m, hyid⟩ := RcCtx.get?_mem hgy
                  have hy_shd := hshd vy hvy_m hly_live
                  simp only [hyid, hy_init, ↓reduceIte] at hy_shd
                  have hE_y : rf.envP y = some (.bits 64 bv_y) := hy_shd ▸ hρy
                  obtain ⟨py0, wy0, hpy0, hwy0, hrep_y, _⟩ := hinv_e.2.2.2.1 vy hvy_m hly_live
                  dsimp only [eraseCloFrame, eraseCloEnvP] at hpy0 hwy0
                  rw [hyid, hE_y] at hpy0; cases hpy0
                  simp only [ValRep, hvy_sc, ↓reduceIte, hvy_w] at hrep_y
                  rcases hrep_y with ⟨bv0, hbv0, rfl⟩ | ⟨_, hc0, _⟩ | ⟨hc0, _⟩
                  · cases hbv0
                    have hgbv_y : rf.envH.getBV64? y = some bv_y := by
                      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hyid ▸ hwy0]; rfl
                    let patch := writeNatLE bv_y.toNat 8
                    have hpat_len : patch.length = 8 := writeNatLE_length _ 8
                    have hstep := scalarMut_step_ho (Δh := Δh) (J := J) (Qh := Qh) (Xh := Xh)
                      (x := x) (n := i) (off := 0) (patch := patch)
                      (by simpa [hpat_len] using hwf_k) hchk
                      (by simpa [writeNatLE_eq_pval, writeBytesAt_eq_pval, patch] using hpr)
                      hrc hclean hpo hnorc hpcb hsth hhih hepres hsbv hexcl hsm hshd hres
                      hgx hvx_ns hvx_nt hρx hfs_le (by omega) (by simpa [hpat_len] using hbd_p)
                      (fun hw' hp' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
                        rw [hpat_len] at hw' h11 h12
                        exact hk hw' hp' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14)
                    obtain ⟨addr, idx, hidx, hgx_bv, haddr, hotle, hflen_le, hbd_o, hwp_k⟩ := hstep
                    rw [hgx_bv, hgbv_y]
                    refine ⟨idx, hidx, haddr, hotle, hflen_le, ?_, ?_⟩
                    · simpa [patch, hpat_len] using hbd_o
                    · simpa [patch] using hwp_k
                  · cases hc0
                  · cases hc0
                · simp [hbd_p] at hset
              · simp [hfs_le] at hset
            | _ => simp [PVal.setUsize] at hset
          · simp [PVal.setUsize, PVal.toBits?, hw64] at hset
        | _ => simp [PVal.setUsize, PVal.toBits?] at hset
end
end LeanQbe.T.LeanLCNF.Sem
