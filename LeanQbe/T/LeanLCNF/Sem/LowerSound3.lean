module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound0Bridge
public import LeanQbe.T.LeanLCNF.Sem.LowerSound2g
public import LeanQbe.T.LeanLCNF.Sem.LowerSound3aExt
public import LeanQbe.T.LeanLCNF.Sem.LowerSound3aOnce

/-!
# Call and Value Lowering Simulation (`LowerSound3`)

Stage 2 simulation theorems for calls (`lowerFap_sound`) and all Phase-1 `LcVal` expressions
(`lowerVal_sound`) on top of `LowerSound3a`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Frontend.C0
open Std.ExtHashMap

/-! ## 1. User & Primitive Call Simulation (`lowerFap_sound`) -/

private theorem mapM_length_ok {α β : Type} :
    ∀ {f : α → LM β} {xs : List α} {ys : List β} {n n' : Nat},
      (xs.mapM f).run n = .ok (ys, n') → ys.length = xs.length
  | _, [], ys, _, _, h => by
    simp only [List.mapM_nil, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; rfl
  | f, x :: xs, ys, n, n', h => by
    simp only [List.mapM_cons, lm_bind_run] at h
    rcases h with ⟨y, n1, _, ys', n2, htl, hp⟩
    rw [lm_pure_run] at hp
    injection hp with hpe
    have hys : y :: ys' = ys := congrArg Prod.fst hpe
    subst hys
    exact congrArg Nat.succ (mapM_length_ok htl)

private theorem m_decls_find?_of_mem {decls : List LcDecl}
    (hnd : symsNodup (decls.map (·.name)) = true) {d : LcDecl} (hm : d ∈ decls) :
    decls.find? (·.name == d.name) = some d := by
  induction decls with
  | nil => cases hm
  | cons d' ds ih =>
    simp only [List.map_cons, symsNodup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rcases hnd with ⟨hnot, hnd'⟩
    rcases List.mem_cons.mp hm with rfl | hmem
    · simp [List.find?]
    · have hne : (d'.name == d.name) = false := by
        cases he : (d'.name == d.name) with
        | false => rfl
        | true =>
          have heq : d'.name = d.name := beq_iff_eq.mp he
          have hmemName : d'.name ∈ ds.map (·.name) :=
            List.mem_map.mpr ⟨d, hmem, heq.symm⟩
          have hc : (ds.map (·.name)).contains d'.name = true :=
            List.contains_iff_mem.mpr hmemName
          rw [hc] at hnot
          cases hnot
      simp only [List.find?, hne]
      exact ih hnd' hmem

private theorem env_cast_args {Γ : Env} {sym : Sym} {ts₁ ts₂ : List Ty} {ret : Ty}
    (h : ts₁ = ts₂) {xs : Tup Val ts₁} {rt : BitVec 64} {m : Mem 64} {P : Post [ret]} {X : XPost}
    (hcall : Γ sym (i64 :: ts₂) [ret] (rt, h ▸ xs) m P X) :
    Γ sym (i64 :: ts₁) [ret] (rt, xs) m P X := by
  cases h; exact hcall

private theorem evalArgs_cast_tys {ρ : Frontend.C0.VEnv} {t₁ t₂ : List Ty} (h : t₁ = t₂)
    {as : List LArg} {xs : Tup Val t₁} (hev : evalArgs ρ t₁ as = some xs) :
    evalArgs ρ t₂ as = some (h ▸ xs) := by
  cases h; exact hev

private theorem wordsOfTup_cast_tys {t₁ t₂ : List Ty} (h : t₁ = t₂) (xs : Tup Val t₁) :
    wordsOfTup (h ▸ xs) = wordsOfTup xs := by
  cases h; rfl

private theorem liftCall_of_HCallEnvOk_any {m : LcModule} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {σ : HState} {mem : Mem 64}
    {d : LcDecl} {ts : List Ty} {regXs : Tup Val ts} {ws : List Word}
    {P : HPost} {E : HXPost}
    (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ) (hd : d ∈ m.decls)
    (hlen : d.params.length ≤ regArgs + rtExtraSlots)
    (htys : ts = (d.params.map (·.ty.toTTy)).take regArgs)
    (hws : wordsOfTup (htys ▸ regXs) ++
      spilledWords σ.st.extraArgs ((d.params.map (·.ty.toTTy)).drop regArgs) = ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hcall : Δ d.name ws σ P E) :
    let PT : Post [d.retTy.toTTy] := fun (rv, ()) m' =>
      ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ P ⟨d.retTy.toTTy, rv⟩ σ'
    let ET : XPost := fun g cs ys m' =>
      ∃ code σ', E code σ' ∧ g = "lcnf_panic" ∧ ∃ hcs : cs = [i64, i64],
        ys = hcs ▸ (rt, code, ()) ∧ (σ'.mem rt ⋆ R) m'
    Γ (mangleLc d.name) (i64 :: ts) [d.retTy.toTTy] (rt, regXs) mem PT ET := by
  subst htys
  dsimp only at hws
  let PT : Post [d.retTy.toTTy] := fun (rv, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ P ⟨d.retTy.toTTy, rv⟩ σ'
  let ET : XPost := fun g cs ys m' =>
    ∃ code σ', E code σ' ∧ g = "lcnf_panic" ∧ ∃ hcs : cs = [i64, i64],
      ys = hcs ▸ (rt, code, ()) ∧ (σ'.mem rt ⋆ R) m'
  have hspLen : ((d.params.map (·.ty.toTTy)).drop regArgs).length ≤ σ.st.extraArgs.length := by
    rw [List.length_drop, List.length_map, σ.st.extraLen]; omega
  have hdecl : liftDeclSpec (Δ d.name) d.params d.retTy (rt, regXs) mem PT ET := by
    refine ⟨σ, R, hspLen, hinv, hm, ?_⟩
    rw [hws]
    refine hret d hd ws σ _ _ _ _ ?_ ?_ hcall
    · intro r σ' hty hrP
      rcases r with ⟨rt1, rv1⟩
      dsimp only at hty
      subst hty
      refine ⟨rfl, fun m' hinv' hm' => ⟨σ', hinv', hm', hrP⟩⟩
    · intro c σ' hEc m' hm'
      exact ⟨c, σ', hEc, rfl, rfl, rfl, hm'⟩
  exact hΓ.1 (mangleLc d.name) (i64 :: (d.params.map (·.ty.toTTy)).take regArgs)
    [d.retTy.toTTy] (rt, regXs) mem PT ET (liftEnv_of_mem hd hdecl)

private theorem ty_bits_valid_of_mem_map {ps : List LcParam} {args : List (LArg × Ty)}
    (htys : args.map Prod.snd = ps.map (·.ty.toTTy)) :
    ∀ p ∈ args, ∃ w, p.2 = .bits w ∧ (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) := by
  intro p hp
  have hmem : p.2 ∈ ps.map (·.ty.toTTy) := htys ▸ List.mem_map_of_mem hp
  obtain ⟨q, _, hq⟩ := List.mem_map.mp hmem
  refine ⟨q.ty.width, hq.symm, ?_⟩
  cases q.ty <;> simp [LcTy.width]

public theorem lowerFap_sound_core {m : LcModule} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {f : String} {as : List LcArg} {ty : LcTy}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hndNames : symsNodup (m.decls.map (·.name)) = true)
    (hnoConst : ∀ d ∈ m.decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk m env)
    (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ)
    (hval : LcVal.inFirstOrder m.decls ty (.fap f as) = true)
    (hrun : (lowerFap env c f as ty k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hX : HXPostRel rt R X XT)
    (hwp : HVal.wp Δ rt ρH ty (.fap f as) K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [HVal.wp] at hwp
  cases hown : ρH.evalArgsOwn as with
  | none => simp [hown] at hwp
  | some ws =>
    simp only [hown] at hwp
    unfold lowerFap at hrun
    cases hlu : env.decls.lookup f with
    | none =>
      have hfindNone : m.decls.find? (·.name == f) = none := by
        cases hf : m.decls.find? (·.name == f) with
        | none => rfl
        | some d =>
          have hmem : d ∈ m.decls := List.mem_of_find?_eq_some hf
          have hnm : d.name = f :=
            beq_iff_eq.mp (List.find?_some (p := fun (d : LcDecl) => d.name == f) hf)
          have hlu' := (henv f d).mpr ⟨hmem, hnm⟩
          rw [hlu'] at hlu
          cases hlu
      simp only [LcVal.inFirstOrder, hfindNone] at hval
      have hprimName : isPrimName f = true := isPrimName_of_isPhase1Prim hval
      simp only [hprimName, ↓reduceIte] at hwp
      simp only [hlu, lm_bind_run] at hrun
      rcases hrun with ⟨args, n1, has, hrunExt⟩
      obtain ⟨hn1, hargIds, hwordArgs⟩ :=
        mapM_argOwn_spec hsim.idsOk hsim.varRel hown has
      subst n1
      have harLen : args.length = as.length := mapM_length_ok has
      have hvalArgs : isPhase1Prim f args.length ty = true := by rw [harLen]; exact hval
      have hvalWs : isPhase1Prim f ws.length ty = true := by rw [← hwordArgs.1]; exact hvalArgs
      have hwp' := hPrim_wp_retTy hvalWs hwp
      refine externPrim_sound hΓ hvalArgs hrunExt hkMono hsim.rtOk hsim.idsOk.1 hargIds
        hwordArgs hinv hm hX hwp' ?_
      intro r ek ρ' J' nr nk rw vr σ' m' hnr hek hrId hagr hJagr hrEv hinv' hm' ⟨hwty, hK⟩
      dsimp only at hwty
      have hw' : (⟨.bits rw, vr⟩ : Word).1 = ty.toTTy := hwty
      have hrEv' : LArg.eval ρ' ty.toTTy r = some (hw' ▸ vr) := by
        have : Ty.bits rw = ty.toTTy := hwty
        cases this
        exact hrEv
      exact hk r ek ρ' J' nr nk ⟨.bits rw, vr⟩ σ' m' hnr hek hrId hagr hJagr
        hw' hrEv' hinv' hm' hK
    | some d =>
      obtain ⟨hdMem, rfl⟩ := (henv f d).mp hlu
      have hfindSome := m_decls_find?_of_mem hndNames hdMem
      simp only [LcVal.inFirstOrder, hfindSome, Bool.and_eq_true] at hval
      rcases hval with ⟨⟨hnotPrim, hlenDec⟩, hargsOk⟩
      have hprimFalse : isPrimName d.name = false := by
        cases hp : isPrimName d.name <;> simp [hp] at hnotPrim ⊢
      have hlen : d.params.length ≤ regArgs + rtExtraSlots := decide_eq_true_eq.mp hlenDec
      have hnoC := hnoConst d hdMem
      have hnotConst : (d.params.isEmpty && !d.retTy.isScalar) = false := by
        cases hc : (d.params.isEmpty && !d.retTy.isScalar) <;>
          simp [hc] at hnoC ⊢
      have harLen : as.length = d.params.length := by
        simpa [List.length_map] using argsOkForTys_length hargsOk
      have harNe : (as.length != d.params.length) = false := by simp [harLen]
      simp only [hlu, hnotConst, harNe, Bool.false_eq_true, ↓reduceIte,
        lm_bind_run] at hrun
      simp only [hprimFalse, Bool.false_eq_true, ↓reduceIte] at hwp
      rcases hrun with ⟨args, n1, hmap, hrunCall⟩
      obtain ⟨hn1, htysZip, hmapTys⟩ := mapM_argAt_fap_run as d.params n n1 args hmap
      subst n1
      have htys : args.map Prod.snd = d.params.map (·.ty.toTTy) := by
        rw [htysZip]; exact map_snd_zip_map harLen
      obtain ⟨_, hargIds0, xsTys, hxsEv, hxsWs⟩ :=
        mapM_argAt_tys_spec hargsOk hown hsim.idsOk hsim.varRel hmapTys
      have hxsMap : (d.params.map (·.ty)).map LcTy.toTTy = d.params.map (·.ty.toTTy) :=
        List.map_map
      have hcastEq : (d.params.map (·.ty)).map LcTy.toTTy = args.map Prod.snd :=
        hxsMap.trans htys.symm
      have hxsEv' := evalArgs_cast_tys hcastEq hxsEv
      by_cases hreg : d.params.length ≤ regArgs
      · have hasLe : as.length ≤ regArgs := by omega
        rw [ite_eq_left hasLe] at hwp
        rcases hwp with ⟨P, E, hcall, hP, hE⟩
        have hlenArgs : args.length ≤ regArgs := by
          have : args.length = d.params.length := by
            have := congrArg List.length htys; simpa using this
          omega
        have htake : (d.params.map (·.ty.toTTy)).take regArgs = d.params.map (·.ty.toTTy) :=
          List.take_of_length_le (by simp [hreg])
        have hdrop : (d.params.map (·.ty.toTTy)).drop regArgs = [] :=
          List.drop_of_length_le (by simp [hreg])
        have hwsEq : wordsOfTup ((htys.trans htake.symm) ▸ (hcastEq ▸ xsTys)) ++
            spilledWords σ.st.extraArgs ((d.params.map (·.ty.toTTy)).drop regArgs) = ws := by
          rw [hdrop]
          simp only [spilledWords, List.append_nil]
          rw [wordsOfTup_cast_tys (htys.trans htake.symm), wordsOfTup_cast_tys hcastEq]
          exact hxsWs
        have hlift := liftCall_of_HCallEnvOk_any hΓ hret hdMem hlen
          (htys.trans htake.symm) hwsEq hinv hm hcall
        refine callFn_reg_wp hlenArgs hrunCall hsim.rtOk hxsEv' hlift ?_ ?_
        · intro g cs ys m' ⟨code, σ', hEc, hg, hcs, hys, hm'⟩
          cases hg
          cases hcs
          cases hys
          exact hX code σ' (hE code σ' hEc) m' hm'
        · intro r ek hek hrId rv m' ⟨σ', hinv', hm', hPrv⟩ hagr1 hrEv
          obtain ⟨r', hrw, hK⟩ := hP ⟨d.retTy.toTTy, rv⟩ σ' hPrv
          dsimp only [Word.toWidth, LcTy.toTTy] at hrw
          cases hrw
          refine convW_wp hek hrEv hrId ?_
          intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2Id hagr2 hr2Ev
          have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
            (hagr2.mono (Nat.le_succ n)).trans hagr1
          exact hk r2 ek2 ρ2 JL nr2 n' ⟨ty.toTTy, rv.setWidth ty.width⟩ σ' m'
            (Nat.le_trans (Nat.le_succ n) hnr2) hek2 hr2Id hagrAll
            (JEnvAgreeBelow.refl n JL) rfl hr2Ev hinv' hm' hK
      · have hasGt : ¬ (as.length ≤ regArgs) := by omega
        rw [ite_eq_right hasGt] at hwp
        have hlenArgs : args.length ≤ regArgs + rtExtraSlots := by
          have : args.length = d.params.length := by
            have := congrArg List.length htys; simpa using this
          omega
        have hargIds : ∀ p ∈ args, argIdsBelow p.1 n := fun p hp =>
          hargIds0 p.1 (List.mem_map_of_mem hp)
        have htakeTys : (args.take regArgs).map Prod.snd =
            (d.params.map (·.ty.toTTy)).take regArgs := by
          simpa only [List.map_take] using congrArg (List.take regArgs) htys
        have hdropTys : (args.drop regArgs).map Prod.snd =
            (d.params.map (·.ty.toTTy)).drop regArgs := by
          simpa only [List.map_drop] using congrArg (List.drop regArgs) htys
        refine callFn_wp hlenArgs hrunCall hsim.idsOk.1 hsim.rtOk hargIds
          (ty_bits_valid_of_mem_map htys) hxsEv' hinv hm ?_
        intro extraArgs' hlen' regXs m_call hinv1 hm1 hwsFin
        obtain ⟨P, E, hcall, hP, hE⟩ := hwp extraArgs' hlen'
        have hwsCall : wordsOfTup (htakeTys ▸ regXs) ++
            spilledWords extraArgs' ((d.params.map (·.ty.toTTy)).drop regArgs) = ws := by
          rw [wordsOfTup_cast_tys htakeTys, ← hdropTys, ← hwsFin,
            wordsOfTup_cast_tys hcastEq]
          exact hxsWs
        have hlift := liftCall_of_HCallEnvOk_any hΓ hret hdMem hlen htakeTys hwsCall
          hinv1 hm1 hcall
        refine ⟨_, _, hlift, ?_, ?_⟩
        · intro g cs ys m' ⟨code, σ', hEc, hg, hcs, hys, hm'⟩
          cases hg
          cases hcs
          cases hys
          exact hX code σ' (hE code σ' hEc) m' hm'
        · intro r ek nr ρ' rv m' hnr hek hrId ⟨σ', hinv', hm', hPrv⟩ hagr1 hrEv
          obtain ⟨r', hrw, hK⟩ := hP ⟨d.retTy.toTTy, rv⟩ σ' hPrv
          dsimp only [Word.toWidth, LcTy.toTTy] at hrw
          cases hrw
          refine convW_wp hek hrEv hrId ?_
          intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2Id hagr2 hr2Ev
          have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
            (hagr2.mono (Nat.le_of_succ_le hnr)).trans hagr1
          exact hk r2 ek2 ρ2 JL nr2 n' ⟨ty.toTTy, rv.setWidth ty.width⟩ σ' m'
            (Nat.le_trans (Nat.le_of_succ_le hnr) hnr2) hek2 hr2Id hagrAll
            (JEnvAgreeBelow.refl n JL) rfl hr2Ev hinv' hm' hK

theorem lowerFap_sound {m : LcModule} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {f : String} {as : List LcArg} {ty : LcTy}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hfrag : m.inFirstOrderFragment = true)
    (henv : LEnvOk m env)
    (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ)
    (hval : LcVal.inFirstOrder m.decls ty (.fap f as) = true)
    (hrun : (lowerFap env c f as ty k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hX : HXPostRel rt R X XT)
    (hwp : HVal.wp Δ rt ρH ty (.fap f as) K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  have hfrag' := hfrag
  simp only [LcModule.inFirstOrderFragment, Bool.and_eq_true, List.all_eq_true] at hfrag'
  refine lowerFap_sound_core hfrag'.1.1 (fun d hd => ?_) henv hΓ hret hval hrun hkMono
    hsim hinv hm hX hwp hk
  have hdi := hfrag'.2 d hd
  simp only [LcDecl.inFirstOrder, Bool.and_eq_true] at hdi
  exact hdi.1.1.2

/-! ## 2. Value-Level Simulation (`lowerVal_sound`) -/

theorem lowerVal_sound_core {m : LcModule} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {ty : LcTy} {v : LcVal}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hndNames : symsNodup (m.decls.map (·.name)) = true)
    (hnoConst : ∀ d ∈ m.decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk m env)
    (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ)
    (hval : LcVal.inFirstOrder m.decls ty v = true)
    (hrun : (lowerVal env c ty v k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hX : HXPostRel rt R X XT)
    (hwp : HVal.wp Δ rt ρH ty v K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  cases v with
  | lit l =>
    cases l with
    | nat natV =>
      simp only [LcVal.inFirstOrder, Bool.and_eq_true] at hval
      rcases hval with ⟨hltDec, hwDec⟩
      have hlt : natV < 2 ^ 63 := decide_eq_true_eq.mp hltDec
      have hw64 : ty.width = 64 := beq_iff_eq.mp hwDec
      have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
      simp only [lowerVal, hlt, ↓reduceIte] at hrun
      simp only [HVal.wp, hlt, ↓reduceIte] at hwp
      have hev := eval_cast_ty htt (LArg.eval_imm_self ρL i64 (BitVec.ofNat 64 (2 * natV + 1)))
      exact hk (imm64 (2 * natV + 1)) e ρL JL n n' (Word.i64 (BitVec.ofNat 64 (2 * natV + 1)))
        σ mem (Nat.le_refl n) hrun (argIdsBelow_imm _ _ _)
        (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) htt hev hinv hm hwp
    | scalar bvV =>
      dsimp only [lowerVal] at hrun
      dsimp only [HVal.wp] at hwp
      exact hk (imm ty.width bvV) e ρL JL n n' ⟨ty.toTTy, BitVec.ofNat ty.width bvV⟩
        σ mem (Nat.le_refl n) hrun (argIdsBelow_imm _ _ _)
        (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) rfl
        (LArg.eval_imm_self ρL ty.toTTy _) hinv hm hwp
    | str _ => cases hval
  | erased =>
    dsimp only [lowerVal] at hrun
    dsimp only [HVal.wp] at hwp
    exact hk (imm ty.width (if ty.isScalar then 0 else 1)) e ρL JL n n'
      ⟨ty.toTTy, BitVec.ofNat ty.width (if ty.isScalar then 0 else 1)⟩
      σ mem (Nat.le_refl n) hrun (argIdsBelow_imm _ _ _)
      (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) rfl
      (LArg.eval_imm_self ρL ty.toTTy _) hinv hm hwp
  | ap _ _ => cases hval
  | pap _ _ => cases hval
  | reset _ _ => cases hval
  | reuse _ _ _ _ => cases hval
  | isShared _ => cases hval
  | ctor ci as =>
    by_cases hsc : ci.isScalar = true
    · simp only [lowerVal, hsc, ↓reduceIte] at hrun
      simp only [HVal.wp, hsc, ↓reduceIte] at hwp
      let bv := BitVec.ofNat ty.width (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1)
      exact hk (imm ty.width (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1))
        e ρL JL n n' ⟨ty.toTTy, bv⟩ σ mem (Nat.le_refl n) hrun (argIdsBelow_imm _ _ _)
        (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) rfl
        (LArg.eval_imm_self ρL ty.toTTy bv) hinv hm hwp
    · simp only [LcVal.inFirstOrder, hsc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hval
      have hw64 : ty.width = 64 := beq_iff_eq.mp hval.1
      have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
      simp only [HVal.wp, hsc, Bool.false_eq_true, ↓reduceIte] at hwp
      cases hobj : ρH.evalObjArgs as with
      | none => simp [hobj] at hwp
      | some vs =>
        simp only [hobj] at hwp
        rcases hwp with ⟨hvslen, hci244, hci256, hmin, hmax, hcan, hK⟩
        simp only [lowerVal, hsc, Bool.false_eq_true, ↓reduceIte, lm_bind_run] at hrun
        rcases hrun with ⟨vsArgs, n1, hvs, hrunCtor⟩
        obtain ⟨hn1, hlenEq, hvsIds, hvsEv⟩ :=
          mapM_argAt_tobject_spec hsim.idsOk hsim.varRel hobj hvs
        subst n1
        refine ctor_alloc_store_wp hΓ hrunCtor hsim.rtOk hlenEq hvslen hci244 hci256
          hmin hmax hcan hvsIds hvsEv hinv hm ?_
        dsimp only
        intro p st' scal rp ek ρ' nr m' hp0 hp8 hfresh hpm hrem hremLo hscal hnr
          hinv' hm' hek hrpId hagr hrpEv
        have hrpEv' := eval_cast_ty htt hrpEv
        exact hk rp ek ρ' JL nr n' (Word.i64 p) _ m' (Nat.le_trans (Nat.le_succ n) hnr)
          hek hrpId hagr (JEnvAgreeBelow.refl n JL) htt hrpEv' hinv' hm'
          (hK p st' scal hp0 hp8 hfresh hpm hrem hremLo hscal)
  | oproj i x =>
    have hw64 : ty.width = 64 := beq_iff_eq.mp hval
    have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
    dsimp only [HVal.wp] at hwp
    cases hx : ρH.getBV64? x with
    | none => simp [hx] at hwp
    | some addr =>
      simp only [hx] at hwp
      rcases hwp with ⟨o, hmObj, haddr, htag, hi, hK⟩
      obtain ⟨la, ty', hlu, htyw, hEvLa⟩ := hsim.varRel.getBV64? hx
      have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
      simp only [lowerVal, lm_bind_run] at hrun
      rw [ctxVar_run_of_lookup hlu] at hrun
      rcases hrun with ⟨p, n1, hp, hrunLoad⟩
      injection hp with hpe
      have hp1 : (la, ty') = p := congrArg Prod.fst hpe
      have hn1 : n = n1 := congrArg Prod.snd hpe
      subst hp1; subst hn1
      have hload := mem_load_lcnfObj_field hmObj htag hi haddr hm
      refine lm_loadAt_wp hrunLoad hEvLa hlaId hload ?_
      intro r ek ρ' nr hnr hek hrId hagr hrEv
      have hrEv' := eval_cast_ty htt hrEv
      exact hk r ek ρ' JL nr n' (Word.i64 (o.fields[i]'hi)) σ mem
        (Nat.le_trans (Nat.le_succ n) hnr) hek hrId hagr (JEnvAgreeBelow.refl n JL)
        htt hrEv' hinv hm hK
  | uproj i x =>
    have hw64 : ty.width = 64 := beq_iff_eq.mp hval
    have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
    dsimp only [HVal.wp] at hwp
    cases hx : ρH.getBV64? x with
    | none => simp [hx] at hwp
    | some addr =>
      simp only [hx] at hwp
      rcases hwp with ⟨o, hmObj, haddr, hwf, htag, hfl, hboff, hK⟩
      obtain ⟨la, ty', hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
      have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
      simp only [lowerVal, lm_bind_run] at hrun
      rw [ctxVar_run_of_lookup hlu] at hrun
      rcases hrun with ⟨p, n1, hp, hrunLoad⟩
      injection hp with hpe
      have hp1 : (la, ty') = p := congrArg Prod.fst hpe
      have hn1 : n = n1 := congrArg Prod.snd hpe
      subst hp1; subst hn1
      have hoff : 8 * (i - o.fields.length) + (64 + 7) / 8 ≤ o.scalarData.length := hboff
      have hload := mem_load_lcnfObj_scalar hmObj hwf htag hoff haddr hm
      have hptr : addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + 8 * (i - o.fields.length)) =
          addr + BitVec.ofNat 64 (8 + 8 * i) := by
        congr 2; omega
      rw [hptr] at hload
      refine lm_loadAt_wp hrunLoad hEvLa hlaId hload ?_
      intro r ek ρ' nr hnr hek hrId hagr hrEv
      have hrEv' := eval_cast_ty htt hrEv
      exact hk r ek ρ' JL nr n' (Word.i64 (readBitsLE 64 o.scalarData (8 * (i - o.fields.length))))
        σ mem (Nat.le_trans (Nat.le_succ n) hnr) hek hrId hagr (JEnvAgreeBelow.refl n JL)
        htt hrEv' hinv hm hK
  | sproj nFld off x =>
    dsimp only [HVal.wp] at hwp
    cases hx : ρH.getBV64? x with
    | none => simp [hx] at hwp
    | some addr =>
      simp only [hx] at hwp
      rcases hwp with ⟨o, hmObj, haddr, hwf, htag, hfl, hboff, hK⟩
      obtain ⟨la, ty', hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
      have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
      simp only [lowerVal, lm_bind_run] at hrun
      rw [ctxVar_run_of_lookup hlu] at hrun
      rcases hrun with ⟨p, n1, hp, hrunLoad⟩
      injection hp with hpe
      have hp1 : (la, ty') = p := congrArg Prod.fst hpe
      have hn1 : n = n1 := congrArg Prod.snd hpe
      subst hp1; subst hn1
      have hoff :
          8 * (nFld - o.fields.length) + off + (ty.width + 7) / 8 ≤ o.scalarData.length := by
        rw [toTTy_bytes_eq ty]; exact hboff
      have hload := mem_load_lcnfObj_scalar hmObj hwf htag hoff haddr hm
      have hptr : addr + BitVec.ofNat 64
          (8 + 8 * o.fields.length + (8 * (nFld - o.fields.length) + off)) =
          addr + BitVec.ofNat 64 (8 + 8 * nFld + off) := by
        congr 2; omega
      rw [hptr] at hload
      refine lm_loadAt_wp hrunLoad hEvLa hlaId hload ?_
      intro r ek ρ' nr hnr hek hrId hagr hrEv
      exact hk r ek ρ' JL nr n'
        ⟨ty.toTTy, readBitsLE ty.width o.scalarData (8 * (nFld - o.fields.length) + off)⟩
        σ mem (Nat.le_trans (Nat.le_succ n) hnr) hek hrId hagr (JEnvAgreeBelow.refl n JL)
        (Eq.refl ty.toTTy) hrEv hinv hm hK
  | fap f as =>
    exact lowerFap_sound_core hndNames hnoConst henv hΓ hret hval hrun hkMono hsim hinv hm hX hwp hk
  | box t x =>
    dsimp only [HVal.wp] at hwp
    cases hevAt : ρH.evalArgAt (.var x) t with
    | none => simp [hevAt] at hwp
    | some w =>
      simp only [hevAt] at hwp
      simp only [HValEnv.evalArgAt] at hevAt
      cases hx : ρH x with
      | none => simp [hx] at hevAt
      | some px =>
        rcases px with ⟨tx, wx⟩
        simp only [hx] at hevAt
        by_cases hwt : wx.1 = t.toTTy
        · simp only [hwt, ↓reduceIte, Option.some.injEq] at hevAt
          subst hevAt
          obtain ⟨la, hwx, hlu, hEvLa⟩ := hsim.varRel x tx wx hx
          have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
          have htxEq : tx.toTTy = t.toTTy := hwx.symm.trans hwt
          have hEvT : LArg.eval ρL t.toTTy la = some (hwt ▸ wx.2) := by
            rw [← eqRec_trans hwx htxEq wx.2]
            exact eval_cast_ty htxEq hEvLa
          simp only [lowerVal, lm_bind_run] at hrun
          rw [ctxVar_run_of_lookup hlu] at hrun
          rcases hrun with ⟨p, n1, hp, hrunBox⟩
          injection hp with hpe
          have hp1 : (la, tx) = p := congrArg Prod.fst hpe
          have hn1 : n = n1 := congrArg Prod.snd hpe
          subst hp1; subst hn1
          cases t
          all_goals
            dsimp only [LcVal.inFirstOrder] at hval
            dsimp only at hwp hrunBox
          case uint64 | usize | float =>
            have hw64 : ty.width = 64 := beq_iff_eq.mp hval
            have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
            rcases wx with ⟨wt, wv⟩
            dsimp only at hwt hEvT hwp
            cases hwt
            cases hbv : Word.toBV64? ⟨_, wv⟩ with
            | none => simp [hbv] at hwp
            | some v64 =>
              simp only [hbv] at hwp
              have hvEq : wv = v64 := by
                dsimp only [Word.toBV64?] at hbv
                cases hbv
                rfl
              subst hvEq
              rcases hwp with ⟨hcan, hK⟩
              refine boxU64_wp hΓ hrunBox hsim.rtOk hEvT hlaId hcan hinv hm ?_
              dsimp only
              intro p st' rp ek ρ' nr m' hp0 hp8 hfresh hpm hrem hremLo hnr
                hinv' hm' hek hrpId hagr hrpEv
              have hrpEv' := eval_cast_ty htt hrpEv
              exact hk rp ek ρ' JL nr n' (Word.i64 p) _ m' (Nat.le_trans (Nat.le_succ n) hnr)
                hek hrpId hagr (JEnvAgreeBelow.refl n JL) htt hrpEv' hinv' hm'
                (hK p st' hp0 hp8 hfresh hpm hrem hremLo)
          case uint8 | uint16 | uint32 =>
            have hw64 : ty.width = 64 := beq_iff_eq.mp hval
            have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
            rcases wx with ⟨wt, wv⟩
            dsimp only at hwt hEvT hwp
            cases hwt
            cases hw64b : (Word.toWidth 64 ⟨_, wv⟩).bind Word.toBV64? with
            | none => simp [hw64b] at hwp
            | some x64 =>
              simp only [hw64b] at hwp
              have hx64 : wv.setWidth 64 = x64 := by
                dsimp only [Word.toWidth, Word.toBV64?, Option.bind] at hw64b
                cases hw64b
                rfl
              refine convW_wp hrunBox hEvT hlaId ?_
              intro r1 ek1 ρ1 nr1 hnr1 hek1 hr1Id hagr1 hr1Ev
              rw [hx64] at hr1Ev
              refine boxSmall_wp hek1 hr1Ev ?_
              intro r2 ek2 ρ2 hek2 hr2Id hagr2 hr2Ev
              have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
                (hagr2.mono hnr1).trans hagr1
              have hr2Ev' := eval_cast_ty htt hr2Ev
              exact hk r2 ek2 ρ2 JL (nr1 + 2) n' (Word.i64 (x64 <<< 1 ||| 1#64)) σ mem
                (by omega) hek2 hr2Id hagrAll (JEnvAgreeBelow.refl n JL) htt hr2Ev' hinv hm hwp
          all_goals
            have hweq : ty.width = _ := beq_iff_eq.mp hval
            have htyEq : _ = ty.toTTy := (congrArg Ty.bits hweq).symm
            have hEvTy : LArg.eval ρL ty.toTTy la = some ((hwt.trans htyEq) ▸ wx.2) := by
              rw [← eqRec_trans hwt htyEq wx.2]
              exact eval_cast_ty htyEq hEvT
            exact hk la e ρL JL n n' wx σ mem (Nat.le_refl n) hrunBox hlaId
              (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL)
              (hwt.trans htyEq) hEvTy hinv hm hwp
        · simp [hwt] at hevAt
  | unbox x =>
    dsimp only [HVal.wp] at hwp
    cases hx : ρH.getBV64? x with
    | none => simp [hx] at hwp
    | some addr =>
      simp only [hx] at hwp
      obtain ⟨la, ty', hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
      have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
      simp only [lowerVal, lm_bind_run] at hrun
      rw [ctxVar_run_of_lookup hlu] at hrun
      rcases hrun with ⟨p, n1, hp, hrunUnbox⟩
      injection hp with hpe
      have hp1 : (la, ty') = p := congrArg Prod.fst hpe
      have hn1 : n = n1 := congrArg Prod.snd hpe
      subst hp1; subst hn1
      cases ty
      case uint64 | usize | float =>
        rcases hwp with ⟨o, hmObj, haddr, hwf, htag0, hf0, hoff, hK⟩
        have htag : o.tag ≤ 244 := by rw [htag0]; decide
        have hoff' : 0 + (64 + 7) / 8 ≤ o.scalarData.length := by simpa using hoff
        have hload := mem_load_lcnfObj_scalar hmObj hwf htag hoff' haddr hm
        have hptr : addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + 0) =
            addr + BitVec.ofNat 64 8 := by
          rw [hf0]; rfl
        rw [hptr] at hload
        refine lm_loadAt_wp hrunUnbox hEvLa hlaId hload ?_
        intro r ek ρ' nr hnr hek hrId hagr hrEv
        exact hk r ek ρ' JL nr n' (Word.i64 (readBitsLE 64 o.scalarData 0)) σ mem
          (Nat.le_trans (Nat.le_succ n) hnr) hek hrId hagr (JEnvAgreeBelow.refl n JL)
          rfl hrEv hinv hm hK
      all_goals
        refine lshr64_wp hrunUnbox hEvLa (LArg.eval_imm_self ρL i64 1#64) ?_
        intro r1 ek1 ρ1 hek1 hr1Id hagr1 hr1Ev
        have h1Mod : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
        rw [h1Mod] at hr1Ev
        refine convW_wp hek1 hr1Ev hr1Id ?_
        intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2Id hagr2 hr2Ev
        have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
          (hagr2.mono (Nat.le_succ n)).trans hagr1
        dsimp only at hwp
        refine hk r2 ek2 ρ2 JL nr2 n' _ σ mem
          (Nat.le_trans (Nat.le_succ n) hnr2) hek2 hr2Id
          hagrAll (JEnvAgreeBelow.refl n JL) ?_ ?_ hinv hm hwp
        · rfl
        · exact hr2Ev

theorem lowerVal_sound {m : LcModule} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {ty : LcTy} {v : LcVal}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hfrag : m.inFirstOrderFragment = true)
    (henv : LEnvOk m env)
    (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ)
    (hval : LcVal.inFirstOrder m.decls ty v = true)
    (hrun : (lowerVal env c ty v k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hX : HXPostRel rt R X XT)
    (hwp : HVal.wp Δ rt ρH ty v K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  have hfrag' := hfrag
  simp only [LcModule.inFirstOrderFragment, Bool.and_eq_true, List.all_eq_true] at hfrag'
  refine lowerVal_sound_core hfrag'.1.1 (fun d hd => ?_) henv hΓ hret hval hrun hkMono
    hsim hinv hm hX hwp hk
  have hdi := hfrag'.2 d hd
  simp only [LcDecl.inFirstOrder, Bool.and_eq_true] at hdi
  exact hdi.1.1.2

/-! ## 3. `C0Extern` Dispatch and Big-Nat (`≥ 2^63`) Once-Cell Simulation -/

open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum in
private theorem nodup_snd_unique_lits : ∀ {lits : List (Nat × Nat)},
    (lits.map Prod.snd).Nodup → ∀ {b₁ b₂ s : Nat},
      (b₁, s) ∈ lits → (b₂, s) ∈ lits → b₁ = b₂
  | [], _, _, _, _, h1, _ => by cases h1
  | (b0, s0) :: ps, hnd, b₁, b₂, s, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1a | h1b <;> rcases List.mem_cons.mp h2 with h2a | h2b
    · rw [Prod.mk.injEq] at h1a h2a; exact h1a.1.trans h2a.1.symm
    · rw [Prod.mk.injEq] at h1a
      exact False.elim (hnd.1 (h1a.2 ▸ List.mem_map.mpr ⟨(b₂, s), h2b, rfl⟩))
    · rw [Prod.mk.injEq] at h2a
      exact False.elim (hnd.1 (h2a.2 ▸ List.mem_map.mpr ⟨(b₁, s), h1b, rfl⟩))
    · exact nodup_snd_unique_lits hnd.2 h1b h2b

private theorem onceCellGlobalsOk_withExtraArgs {lits : List (Nat × Nat)} {σ : HState}
    {extraArgs' : List (BitVec 64)} {hlen' : extraArgs'.length = rtExtraSlots}
    (h : OnceCellGlobalsOk lits σ) :
    OnceCellGlobalsOk lits
      { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen' } } :=
  h

private theorem hstate_withExtraArgs_self (σ : HState) :
    { σ with st := { σ.st with extraArgs := σ.st.extraArgs, extraLen := σ.st.extraLen } } = σ := by
  cases σ with
  | mk st scr scrLimbs objs =>
    cases st
    rfl

private theorem stripExts_idem (m : LcModule) (exts : List C0Extern) :
    (m.stripExts exts).stripExts exts = m.stripExts exts := by
  cases m
  simp only [LcModule.stripExts, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro d _
  exact Bool.and_self _

private theorem hval_wp_fap_sigma {Δ : HEnv} {rt : BitVec 64} {ρH : HValEnv}
    {ty : LcTy} {f : String} {as : List LcArg} {ws : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (hprim : isPrimName f = false)
    (hown : ρH.evalArgsOwn as = some ws)
    (hwp : HVal.wp Δ rt ρH ty (.fap f as) K X σ) :
    ∃ (P : HPost) (E : HXPost),
      Δ f ws σ P E ∧
      (∀ r σ', P r σ' → ∃ r', r.toWidth ty.width = some r' ∧ K r' σ') ∧
      (∀ c σ', E c σ' → X c σ') := by
  simp only [HVal.wp, hown, hprim, Bool.false_eq_true, ↓reduceIte] at hwp
  by_cases hreg : as.length ≤ regArgs
  · simp only [hreg, ↓reduceIte] at hwp
    exact hwp
  · simp only [hreg, ↓reduceIte] at hwp
    have hinst := hwp σ.st.extraArgs σ.st.extraLen
    rwa [hstate_withExtraArgs_self] at hinst

private theorem lcTy_width_ge8 : ∀ (t : LcTy), 8 ≤ t.width
  | .tobject | .object | .tagged | .erased | .uint64 | .usize | .float => by decide
  | .uint32 => by decide
  | .uint16 => by decide
  | .uint8 | .void => by decide

private theorem evalArgsOwn_cons_eq_some' {ρ : HValEnv} {a : LcArg} {as : List LcArg}
    {ws : List Word} (h : ρ.evalArgsOwn (a :: as) = some ws) :
    ∃ w ws', ws = w :: ws' ∧ ρ.evalArgOwn a = some w ∧ ρ.evalArgsOwn as = some ws' := by
  simp only [HValEnv.evalArgsOwn] at h
  cases ha : ρ.evalArgOwn a with
  | none => simp [ha] at h
  | some w =>
    cases has : ρ.evalArgsOwn as with
    | none => simp [ha, has] at h
    | some ws' =>
      simp only [ha, has, Option.some.injEq] at h
      exact ⟨w, ws', h.symm, rfl, rfl⟩

private theorem setWidth_void_const (t₁ t₂ : LcTy) (h : t₁.isScalar = t₂.isScalar) :
    (BitVec.ofNat t₂.width (if t₂.isScalar then 0 else 1)).setWidth t₁.width =
      BitVec.ofNat t₁.width (if t₁.isScalar then 0 else 1) := by
  have hw1 := lcTy_width_ge8 t₁
  have hw2 := lcTy_width_ge8 t₂
  rw [h]
  cases hsc : t₂.isScalar
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hp1 : 1 < 2 ^ t₁.width := Nat.one_lt_pow (by omega) (by decide)
    have hp2 : 1 < 2 ^ t₂.width := Nat.one_lt_pow (by omega) (by decide)
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hp1]
  · simp

private theorem lowerC0ExtArgs_eq_zip {c : LCtx} :
    ∀ {ts : List LcTy} {as : List LcArg} {n n' : Nat} {low : List (Ty × LArg)},
      (lowerC0ExtArgs c ts as).run n = .ok (low, n') →
      low.map Prod.fst = ts.map LcTy.toTTy ∧
      ((as.zip ts).mapM fun p => argAt c p.1 p.2).run n = .ok (low.map Prod.snd, n')
  | [], [], n, n', low, hrun => by
    simp only [lowerC0ExtArgs, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, hrun => by
    simp only [lowerC0ExtArgs] at hrun; cases hrun
  | _ :: _, [], _, _, _, hrun => by
    simp only [lowerC0ExtArgs] at hrun; cases hrun
  | t :: ts, a :: as, n, n', low, hrun => by
    simp only [lowerC0ExtArgs, lm_bind_run] at hrun
    rcases hrun with ⟨la, n1, ha, rest, n2, htl, hpure⟩
    rw [lm_pure_run] at hpure
    injection hpure with hp
    have hlowEq : (t.toTTy, la) :: rest = low := congrArg Prod.fst hp
    have hnEq : n2 = n' := congrArg Prod.snd hp
    subst hlowEq; subst hnEq
    obtain ⟨htys, hzip⟩ := lowerC0ExtArgs_eq_zip htl
    refine ⟨by simp [htys], ?_⟩
    simp only [List.zip_cons_cons, List.mapM_cons, lm_bind_run]
    refine ⟨la, n1, ha, rest.map Prod.snd, n2, hzip, ?_⟩
    rw [lm_pure_run]
    rfl

private theorem lowerC0ExtArgs_spec {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv}
    {ts : List LcTy} {as : List LcArg} {ws : List Word} {n n' : Nat} {low : List (Ty × LArg)}
    (hok : argsOkForTys as ts = true) (hown : ρH.evalArgsOwn as = some ws)
    (hc : ctxIdsBelow c n) (hrel : VarRel c ρH ρL)
    (hrun : (lowerC0ExtArgs c ts as).run n = .ok (low, n')) :
    n' = n ∧
    low.map Prod.fst = ts.map LcTy.toTTy ∧
    (∀ p ∈ low, argIdsBelow p.2 n) ∧
    ∃ xs : Tup Val (ts.map LcTy.toTTy),
      evalArgs ρL (ts.map LcTy.toTTy) (low.map Prod.snd) = some xs ∧ wordsOfTup xs = ws := by
  obtain ⟨htys, hzip⟩ := lowerC0ExtArgs_eq_zip hrun
  obtain ⟨rfl, hIds, xs, hev, hws⟩ := mapM_argAt_tys_spec hok hown hc hrel hzip
  refine ⟨rfl, htys, fun p hp => hIds p.2 (List.mem_map_of_mem hp), ⟨xs, hev, hws⟩⟩

private theorem evalArgs_eq_cast {ρ : Frontend.C0.VEnv} {ts₁ ts₂ : List Ty}
    (ht : ts₁ = ts₂) {as : List LArg} {xs₁ : Tup Val ts₁} {xs₂ : Tup Val ts₂}
    (hxs : ht ▸ xs₁ = xs₂) (hev : evalArgs ρ ts₁ as = some xs₁) :
    evalArgs ρ ts₂ as = some xs₂ := by
  subst ht; subst hxs; exact hev

private theorem c0ExtFullArgs_eval {c : LCtx} {ext : C0Extern}
    {ρL : Frontend.C0.VEnv} {rt : BitVec 64} {low : List (Ty × LArg)} {ws : List Word}
    (hrt : LArg.eval ρL i64 c.rt = some rt)
    (htys : low.map Prod.fst = ext.params.map LcTy.toTTy)
    (xs : Tup Val (ext.params.map LcTy.toTTy))
    (hev : evalArgs ρL (ext.params.map LcTy.toTTy) (low.map Prod.snd) = some xs)
    (hws : wordsOfTup xs = ws) :
    let fullArgs := if ext.passRt then (i64, c.rt) :: low else low
    ∃ (ha : ext.c0ArgTys = fullArgs.map Prod.fst) (fullXs : Tup Val ext.c0ArgTys),
      evalArgs ρL (fullArgs.map Prod.fst) (fullArgs.map Prod.snd) = some (ha ▸ fullXs) ∧
      (∀ rtp, (c0ExtUnpackArgs ext.passRt ext.params fullXs).1 = some rtp → rtp = rt) ∧
      (c0ExtUnpackArgs ext.passRt ext.params fullXs).2 = ws := by
  rcases ext with ⟨ln, cs, ps, bs, rtTy, passRt, c0Void⟩
  cases passRt with
  | false =>
    have ha : (C0Extern.mk ln cs ps bs rtTy false c0Void).c0ArgTys = low.map Prod.fst :=
      htys.symm
    have hev' : evalArgs ρL (low.map Prod.fst) (low.map Prod.snd) = some (ha ▸ xs) :=
      evalArgs_eq_cast ha rfl hev
    refine ⟨ha, xs, hev', ?_, ?_⟩
    · intro rtp hr; simp [c0ExtUnpackArgs] at hr
    · exact hws
  | true =>
    have ha : (C0Extern.mk ln cs ps bs rtTy true c0Void).c0ArgTys =
        ((i64, c.rt) :: low).map Prod.fst :=
      congrArg (i64 :: ·) htys.symm
    have hevCons : evalArgs ρL (i64 :: ps.map LcTy.toTTy) (c.rt :: low.map Prod.snd) =
        some (rt, xs) :=
      evalArgs_cons hrt hev
    have hev' : evalArgs ρL (((i64, c.rt) :: low).map Prod.fst)
        (((i64, c.rt) :: low).map Prod.snd) = some (ha ▸ (rt, xs)) :=
      evalArgs_eq_cast ha rfl hevCons
    refine ⟨ha, (rt, xs), hev', ?_, ?_⟩
    · intro rtp hr; simp [c0ExtUnpackArgs] at hr; exact hr.symm
    · exact hws

private def postIgnoreVoid (Q : Post []) : (rs : List Ty) → Post rs
  | [], _ => Q ()
  | _ :: _, _ => fun _ => False

private def postFirstVal (t : Ty) (Q : Post [t]) : (rs : List Ty) → Post rs
  | [r], x => if h : r = t then Q (h ▸ x.1, ()) else fun _ => False
  | _, _ => fun _ => False

private theorem postFirstVal_self {t : Ty} {Q : Post [t]} {v : Val t} {m : Mem 64} :
    postFirstVal t Q [t] (v, ()) m ↔ Q (v, ()) m := by
  dsimp only [postFirstVal]
  split
  · rfl
  · exact ⟨False.elim, fun _ => absurd rfl ‹_›⟩

private theorem c0ExtCall0_env {exts : List C0Extern} {lits : List (Nat × Nat)}
    {m : LcModule} {Δ : HEnv} {Γ : Env}
    (hΓ : HCallEnvOkExts exts lits (m.stripExts exts) Δ Γ)
    {ext : C0Extern} (hext : ext ∈ exts) {name : String} (hmatch : ext.matchesSym name = true)
    (hv : (ext.c0Void || ext.retTy == .void) = true)
    {as : List Ty} (ha : ext.c0ArgTys = as) (xs : Tup Val ext.c0ArgTys)
    (mem : Mem 64) (Q : Post []) (X : XPost)
    {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop}
    (hrt : ∀ rtp, (c0ExtUnpackArgs ext.passRt ext.params xs).1 = some rtp → rtp = rt)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hS : Δ name (c0ExtUnpackArgs ext.passRt ext.params xs).2 σ
      (fun r σ' => GlobalsPres σ σ' ∧
        r = ⟨ext.retTy.toTTy,
          BitVec.ofNat ext.retTy.width (if ext.retTy.isScalar then 0 else 1)⟩ ∧
        ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q () m')
      (fun c σ' => ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m')) :
    Γ ext.c0Sym as [] (ha ▸ xs) mem Q X := by
  subst ha
  have hc : Γ ext.c0Sym ext.c0ArgTys ext.c0RetTys xs mem (postIgnoreVoid Q ext.c0RetTys) X := by
    refine hΓ.c0Ext hext hmatch ⟨rt, σ, R, hrt, hinv, hm, ?_⟩
    dsimp only [C0Extern.c0RetTys] at *
    generalize hb : (ext.c0Void || ext.retTy == .void) = b
    rw [hv] at hb
    cases hb
    exact hS
  revert hc
  dsimp only [C0Extern.c0RetTys]
  rw [hv]
  exact id

private theorem c0ExtCall1_env {exts : List C0Extern} {lits : List (Nat × Nat)}
    {m : LcModule} {Δ : HEnv} {Γ : Env}
    (hΓ : HCallEnvOkExts exts lits (m.stripExts exts) Δ Γ)
    {ext : C0Extern} (hext : ext ∈ exts) {name : String} (hmatch : ext.matchesSym name = true)
    (hv : (ext.c0Void || ext.retTy == .void) = false)
    {as : List Ty} (ha : ext.c0ArgTys = as) (xs : Tup Val ext.c0ArgTys)
    (mem : Mem 64) (Q : Post [ext.retTy.toTTy]) (X : XPost)
    {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop}
    (hrt : ∀ rtp, (c0ExtUnpackArgs ext.passRt ext.params xs).1 = some rtp → rtp = rt)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hS : Δ name (c0ExtUnpackArgs ext.passRt ext.params xs).2 σ
      (fun r σ' => GlobalsPres σ σ' ∧
        ∃ h : r.1 = ext.retTy.toTTy,
          ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m')
      (fun c σ' => ∀ m', (σ'.mem rt ⋆ R) m' → X "lcnf_panic" [i64, i64] (rt, c, ()) m')) :
    Γ ext.c0Sym as [ext.retTy.toTTy] (ha ▸ xs) mem Q X := by
  subst ha
  have hc : Γ ext.c0Sym ext.c0ArgTys ext.c0RetTys xs mem
      (postFirstVal ext.retTy.toTTy Q ext.c0RetTys) X := by
    refine hΓ.c0Ext hext hmatch ⟨rt, σ, R, hrt, hinv, hm, ?_⟩
    have hpredEq : (fun r σ' => GlobalsPres σ σ' ∧
        c0ExtRetPred (ext.c0Void || ext.retTy == .void) ext.retTy
          (postFirstVal ext.retTy.toTTy Q ext.c0RetTys) rt R r σ') =
        (fun r σ' => GlobalsPres σ σ' ∧
          ∃ h : r.1 = ext.retTy.toTTy,
            ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q (h ▸ r.2, ()) m') := by
      funext r σ'
      rcases r with ⟨rt1, rv1⟩
      dsimp only [C0Extern.c0RetTys]
      generalize hb : (ext.c0Void || ext.retTy == .void) = b
      rw [hv] at hb
      cases hb
      apply propext
      refine and_congr_right fun _ => ?_
      change (c0ExtRetPred false ext.retTy
        (postFirstVal ext.retTy.toTTy Q [ext.retTy.toTTy]) rt R ⟨rt1, rv1⟩ σ' ↔ _)
      constructor
      · rintro ⟨h, hk⟩
        cases h
        exact ⟨rfl, fun m' hi hm' => postFirstVal_self.mp (hk m' hi hm')⟩
      · rintro ⟨h, hk⟩
        cases h
        exact ⟨rfl, fun m' hi hm' => postFirstVal_self.mpr (hk m' hi hm')⟩
    change Δ name (c0ExtUnpackArgs ext.passRt ext.params xs).2 σ
      (fun r σ' => GlobalsPres σ σ' ∧ c0ExtRetPred (ext.c0Void || ext.retTy == .void) ext.retTy
        (postFirstVal ext.retTy.toTTy Q ext.c0RetTys) rt R r σ') _
    rw [hpredEq]
    exact hS
  have hretEq : ext.c0RetTys = [ext.retTy.toTTy] := by simp [C0Extern.c0RetTys, hv]
  have hpostFin : postFirstVal ext.retTy.toTTy Q [ext.retTy.toTTy] = Q := by
    funext ⟨v, u⟩ m'; cases u
    dsimp only [postFirstVal]
    split
    · rfl
    · contradiction
  rw [hretEq, hpostFin] at hc
  exact hc

private theorem lowerC0ExternCall_sound {m : LcModule} {exts : List C0Extern}
    {lits : List (Nat × Nat)} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {ext : C0Extern} {f : String} {as : List LcArg} {ty : LcTy}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOkExts exts lits (m.stripExts exts) Δ Γ)
    (hexts : HEnv.ExtsOk exts Δ)
    (hext : ext ∈ exts) (hmatch : ext.matchesSym f = true)
    (hwfExt : ext.wf = true) (hnotPrim : isPrimName f = false)
    (hargsOk : argsOkForTys as ext.params = true)
    (hvoidTy : (!(ext.c0Void || ext.retTy == .void) || ty.isScalar == ext.retTy.isScalar) = true)
    (hrun : (lowerC0ExternCall c ty ext as k).run n = .ok (e, n'))
    (_hkMono : ∀ r, LMMono (k r))
    (hsim : HSimInvExts Δ lits rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk lits σ) (hm : (σ.mem rt ⋆ R) mem)
    (hX : HXPostRel rt R X XT)
    (hwp : HVal.wp Δ rt ρH ty (.fap f as) K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → OnceCellGlobalsOk lits σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [HVal.wp] at hwp
  cases hown : ρH.evalArgsOwn as with
  | none => simp [hown] at hwp
  | some ws =>
    have hwp0 : HVal.wp Δ rt ρH ty (.fap f as) K X σ := by
      simpa only [HVal.wp, hown] using hwp
    obtain ⟨P, E, hcall, hP, hE⟩ := hval_wp_fap_sigma hnotPrim hown hwp0
    have harLen : as.length = ext.params.length := argsOkForTys_length hargsOk
    have harNe : (as.length != ext.params.length) = false := by simp [harLen]
    unfold lowerC0ExternCall at hrun
    simp only [hwfExt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, harNe,
      lm_bind_run] at hrun
    rcases hrun with ⟨low, n1, hlow, hrest⟩
    obtain ⟨hn1, htys, _, xs, hev, hws⟩ :=
      lowerC0ExtArgs_spec hargsOk hown hsim.idsOk hsim.varRel hlow
    rw [hn1] at hrest
    let fullArgs := if ext.passRt then (i64, c.rt) :: low else low
    obtain ⟨ha, fullXs, hevFull, hrtUnp, hwsUnp⟩ :=
      c0ExtFullArgs_eval hsim.rtOk htys xs hev hws
    by_cases hvoid : (ext.c0Void || ext.retTy == .void) = true
    · simp only [hvoid, ↓reduceIte] at hrest
      have hscEq : ty.isScalar = ext.retTy.isScalar := by
        simp [hvoid] at hvoidTy; exact hvoidTy
      let rvWord : Word := ⟨ty.toTTy, BitVec.ofNat ty.width (if ty.isScalar then 0 else 1)⟩
      let PT : Post [] := fun () m' =>
        ∃ σ' : HState, HInv rt σ' ∧ OnceCellGlobalsOk lits σ' ∧ (σ'.mem rt ⋆ R) m' ∧
          K rvWord σ'
      have hS : Δ f (c0ExtUnpackArgs ext.passRt ext.params fullXs).2 σ
          (fun r σ' => GlobalsPres σ σ' ∧
            r = ⟨ext.retTy.toTTy,
              BitVec.ofNat ext.retTy.width (if ext.retTy.isScalar then 0 else 1)⟩ ∧
            ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → PT () m')
          (fun code σ' => ∀ m', (σ'.mem rt ⋆ R) m' →
            XT "lcnf_panic" [i64, i64] (rt, code, ()) m') := by
        rw [hwsUnp]
        refine hexts ext hext f hmatch ws σ _ _ _ _ ?_ ?_ hcall
        · intro r σ' hGP hrVoid hPr
          simp only [hvoid, ↓reduceIte] at hrVoid
          refine ⟨hGP, hrVoid, fun m' hinv' hm' => ?_⟩
          have honce' : OnceCellGlobalsOk lits σ' :=
            OnceCellGlobalsOk.of_globalsPres (hstate_mem_nodup_addr hm) hGP honce
          obtain ⟨r', hrw, hK⟩ := hP r σ' hPr
          subst hrVoid
          have htw : Word.toWidth ty.width ⟨ext.retTy.toTTy,
              BitVec.ofNat ext.retTy.width (if ext.retTy.isScalar then 0 else 1)⟩ =
              some rvWord := by
            dsimp only [Word.toWidth, LcTy.toTTy, rvWord]
            congr 2
            exact setWidth_void_const ty ext.retTy hscEq
          rw [htw, Option.some.injEq] at hrw
          subst hrw
          exact ⟨σ', hinv', honce', hm', hK⟩
        · intro code σ' hEc m' hm'
          exact hX code σ' (hE code σ' hEc) m' hm'
      have hΓcall : Γ ext.c0Sym (fullArgs.map Prod.fst) [] (ha ▸ fullXs) mem PT XT :=
        c0ExtCall0_env hΓ hext hmatch hvoid ha fullXs mem PT XT hrtUnp hinv hm hS
      refine call0_wp hrest hevFull hΓcall (fun _ _ _ _ h => h) ?_
      intro ek hek m' ⟨σ', hinv', honce', hm', hK⟩
      exact hk (imm ty.width (if ty.isScalar then 0 else 1)) ek ρL JL n n' rvWord σ' m'
        (Nat.le_refl n) hek (argIdsBelow_imm _ _ _)
        (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) rfl
        (LArg.eval_imm_self ρL ty.toTTy _) hinv' honce' hm' hK
    · have hvoidF : (ext.c0Void || ext.retTy == .void) = false :=
        Bool.eq_false_iff.mpr hvoid
      simp only [hvoidF, Bool.false_eq_true, ↓reduceIte] at hrest
      let PT : Post [ext.retTy.toTTy] := fun (rv, ()) m' =>
        ∃ σ' : HState, HInv rt σ' ∧ OnceCellGlobalsOk lits σ' ∧ (σ'.mem rt ⋆ R) m' ∧
          P ⟨ext.retTy.toTTy, rv⟩ σ'
      have hS : Δ f (c0ExtUnpackArgs ext.passRt ext.params fullXs).2 σ
          (fun r σ' => GlobalsPres σ σ' ∧
            ∃ h : r.1 = ext.retTy.toTTy,
              ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → PT (h ▸ r.2, ()) m')
          (fun code σ' => ∀ m', (σ'.mem rt ⋆ R) m' →
            XT "lcnf_panic" [i64, i64] (rt, code, ()) m') := by
        rw [hwsUnp]
        refine hexts ext hext f hmatch ws σ _ _ _ _ ?_ ?_ hcall
        · intro r σ' hGP hrTyp hPr
          simp only [hvoidF, Bool.false_eq_true, ↓reduceIte] at hrTyp
          rcases r with ⟨rt1, rv1⟩
          dsimp only at hrTyp
          subst hrTyp
          refine ⟨hGP, rfl, fun m' hinv' hm' => ?_⟩
          have honce' : OnceCellGlobalsOk lits σ' :=
            OnceCellGlobalsOk.of_globalsPres (hstate_mem_nodup_addr hm) hGP honce
          exact ⟨σ', hinv', honce', hm', hPr⟩
        · intro code σ' hEc m' hm'
          exact hX code σ' (hE code σ' hEc) m' hm'
      have hΓcall : Γ ext.c0Sym (fullArgs.map Prod.fst) [ext.retTy.toTTy]
          (ha ▸ fullXs) mem PT XT :=
        c0ExtCall1_env hΓ hext hmatch hvoidF ha fullXs mem PT XT hrtUnp hinv hm hS
      refine call1_wp hrest hevFull hΓcall (fun _ _ _ _ h => h) ?_
      intro r ek hek hrId rv m' ⟨σ', hinv', honce', hm', hPr⟩ hagr1 hrEv
      obtain ⟨r', hrw, hK⟩ := hP ⟨ext.retTy.toTTy, rv⟩ σ' hPr
      dsimp only [Word.toWidth, LcTy.toTTy] at hrw
      cases hrw
      refine convW_wp hek hrEv hrId ?_
      intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2Id hagr2 hr2Ev
      have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
        (hagr2.mono (Nat.le_succ n)).trans hagr1
      exact hk r2 ek2 ρ2 JL nr2 n' ⟨ty.toTTy, rv.setWidth ty.width⟩ σ' m'
        (Nat.le_trans (Nat.le_succ n) hnr2) hek2 hr2Id hagrAll
        (JEnvAgreeBelow.refl n JL) rfl hr2Ev hinv' honce' hm' hK

private theorem liftCall_of_HCallEnvOkExts {exts : List C0Extern} {lits : List (Nat × Nat)}
    {m : LcModule} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {σ : HState} {mem : Mem 64}
    {d : LcDecl} {ts : List Ty} {regXs : Tup Val ts} {ws : List Word}
    {P : HPost} {E : HXPost}
    (hΓ : HCallEnvOkExts exts lits (m.stripExts exts) Δ Γ)
    (hret : HEnv.RetTyped (m.stripExts exts) Δ)
    (hd : d ∈ (m.stripExts exts).decls)
    (hlen : d.params.length ≤ regArgs + rtExtraSlots)
    (htys : ts = (d.params.map (·.ty.toTTy)).take regArgs)
    (hws : wordsOfTup (htys ▸ regXs) ++
      spilledWords σ.st.extraArgs ((d.params.map (·.ty.toTTy)).drop regArgs) = ws)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk lits σ)
    (hm : (σ.mem rt ⋆ R) mem) (hcall : Δ d.name ws σ P E) :
    let PT : Post [d.retTy.toTTy] := fun (rv, ()) m' =>
      ∃ σ' : HState, HInv rt σ' ∧ OnceCellGlobalsOk lits σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        P ⟨d.retTy.toTTy, rv⟩ σ'
    let ET : XPost := fun g cs ys m' =>
      ∃ code σ', E code σ' ∧ g = "lcnf_panic" ∧ ∃ hcs : cs = [i64, i64],
        ys = hcs ▸ (rt, code, ()) ∧ (σ'.mem rt ⋆ R) m'
    Γ (mangleLc d.name) (i64 :: ts) [d.retTy.toTTy] (rt, regXs) mem PT ET := by
  subst htys
  dsimp only at hws
  let PT : Post [d.retTy.toTTy] := fun (rv, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ OnceCellGlobalsOk lits σ' ∧ (σ'.mem rt ⋆ R) m' ∧
      P ⟨d.retTy.toTTy, rv⟩ σ'
  let ET : XPost := fun g cs ys m' =>
    ∃ code σ', E code σ' ∧ g = "lcnf_panic" ∧ ∃ hcs : cs = [i64, i64],
      ys = hcs ▸ (rt, code, ()) ∧ (σ'.mem rt ⋆ R) m'
  have hspLen : ((d.params.map (·.ty.toTTy)).drop regArgs).length ≤ σ.st.extraArgs.length := by
    rw [List.length_drop, List.length_map, σ.st.extraLen]; omega
  have hdecl : liftDeclSpecWithLits lits (Δ d.name) d.params d.retTy (rt, regXs) mem PT ET := by
    refine ⟨σ, R, hspLen, hinv, honce, hm, ?_⟩
    rw [hws]
    refine hret d hd ws σ _ _ _ _ ?_ ?_ hcall
    · intro r σ' hty hrP
      rcases r with ⟨rt1, rv1⟩
      dsimp only at hty
      subst hty
      refine ⟨rfl, fun m' hinv' honce' hm' => ⟨σ', hinv', honce', hm', hrP⟩⟩
    · intro c σ' hEc m' hm'
      exact ⟨c, σ', hEc, rfl, rfl, rfl, hm'⟩
  exact hΓ.decl (by rw [stripExts_idem]; exact hd) hdecl

theorem lowerFapWithExts_sound_core {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {f : String} {as : List LcArg} {ty : LcTy}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hndNames : symsNodup ((m.stripExts exts).decls.map (·.name)) = true)
    (hnoConst : ∀ d ∈ (m.stripExts exts).decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk (m.stripExts exts) env)
    (hΓ : HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ Γ)
    (hret : HEnv.RetTyped (m.stripExts exts) Δ)
    (hexts : HEnv.ExtsOk exts Δ)
    (hbnEmpty : allowBigNat = false → env.bigNatLits = [])
    (hval : LcVal.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls ty (.fap f as) = true)
    (hrun : (lowerFapWithExts exts env c f as ty k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk env.bigNatLits σ) (hm : (σ.mem rt ⋆ R) mem)
    (hX : HXPostRel rt R X XT)
    (hwp : HVal.wp Δ rt ρH ty (.fap f as) K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → OnceCellGlobalsOk env.bigNatLits σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  unfold lowerFapWithExts at hrun
  cases hce : lookupC0Extern exts f with
  | some ext =>
    rw [hce] at hrun
    obtain ⟨hext, hmatch⟩ := lookupC0Extern_some hce
    simp only [LcVal.inFirstOrderExts, hce, Bool.and_eq_true] at hval
    rcases hval with ⟨⟨⟨hwfExt, hnp⟩, hargsOk⟩, hvoidTy⟩
    have hnotPrim : isPrimName f = false := by
      cases hp : isPrimName f <;> simp [hp] at hnp ⊢
    exact lowerC0ExternCall_sound hΓ hexts hext hmatch hwfExt hnotPrim hargsOk hvoidTy
      hrun hkMono hsim hinv honce hm hX hwp hk
  | none =>
    rw [hce] at hrun
    dsimp only [HVal.wp] at hwp
    cases hown : ρH.evalArgsOwn as with
    | none => simp [hown] at hwp
    | some ws =>
      simp only [hown] at hwp
      unfold lowerFap at hrun
      cases hlu : env.decls.lookup f with
      | none =>
        have hfindNone : (m.stripExts exts).decls.find? (·.name == f) = none := by
          cases hf : (m.stripExts exts).decls.find? (·.name == f) with
          | none => rfl
          | some d =>
            have hmem : d ∈ (m.stripExts exts).decls := List.mem_of_find?_eq_some hf
            have hnm : d.name = f :=
              beq_iff_eq.mp (List.find?_some (p := fun (d : LcDecl) => d.name == f) hf)
            have hlu' := (henv f d).mpr ⟨hmem, hnm⟩
            rw [hlu'] at hlu
            cases hlu
        simp only [LcVal.inFirstOrderExts, hce, hfindNone, Bool.and_eq_true] at hval
        rcases hval with ⟨hprimEq, hbigNot⟩
        have hprimName : isPrimName f = true := isPrimName_of_isPhase1Prim hprimEq
        simp only [hprimName, ↓reduceIte] at hwp
        simp only [hlu, lm_bind_run] at hrun
        rcases hrun with ⟨args, n1, has, hrunExt⟩
        obtain ⟨hn1, hargIds, hwordArgs⟩ :=
          mapM_argOwn_spec hsim.idsOk hsim.varRel hown has
        subst n1
        have harLen : args.length = as.length := mapM_length_ok has
        have hvalArgs : isPhase1Prim f args.length ty = true := by rw [harLen]; exact hprimEq
        have hvalWs : isPhase1Prim f ws.length ty = true := by
          rw [← hwordArgs.1]; exact hvalArgs
        have hwp1 := hPrim_wp_retTy hvalWs hwp
        cases hbn : allowBigNat with
        | false =>
          have hlits0 := hbnEmpty hbn
          refine externPrim_sound (HCallEnvOk_bot (m := m) hΓ.2.2) hvalArgs hrunExt hkMono
            hsim.rtOk hsim.idsOk.1 hargIds hwordArgs hinv hm hX hwp1 ?_
          intro r ek ρ' J' nr nk rw vr σ' m' hnr hek hrId hagr hJagr hrEv hinv' hm' ⟨hwty, hK⟩
          dsimp only at hwty
          have hw' : (⟨.bits rw, vr⟩ : Word).1 = ty.toTTy := hwty
          have hrEv' : LArg.eval ρ' ty.toTTy r = some (hw' ▸ vr) := by
            have : Ty.bits rw = ty.toTTy := hwty
            cases this
            exact hrEv
          have honce' : OnceCellGlobalsOk env.bigNatLits σ' := by
            rw [hlits0]; exact OnceCellGlobalsOk_nil σ'
          exact hk r ek ρ' J' nr nk ⟨.bits rw, vr⟩ σ' m' hnr hek hrId hagr hJagr
            hw' hrEv' hinv' honce' hm' hK
        | true =>
          rw [hbn] at hbigNot
          have hnotBig : f ≠ "Int.negSucc" ∧ f ≠ "UInt64.repr" ∧
              f ≠ "USize.repr" ∧ f ≠ "Nat.pow" := by
            simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
              beq_eq_false_iff_ne, ne_eq] at hbigNot
            exact ⟨hbigNot.1.1.1, hbigNot.1.1.2, hbigNot.1.2, hbigNot.2⟩
          have hwp2 := hPrim_wp_globalsPres hnotBig hwp1
          refine externPrim_sound (HCallEnvOk_bot (m := m) hΓ.2.2) hvalArgs hrunExt hkMono
            hsim.rtOk hsim.idsOk.1 hargIds hwordArgs hinv hm hX hwp2 ?_
          intro r ek ρ' J' nr nk rw vr σ' m' hnr hek hrId hagr hJagr hrEv hinv' hm'
            ⟨hGP, hwty, hK⟩
          dsimp only at hwty
          have hw' : (⟨.bits rw, vr⟩ : Word).1 = ty.toTTy := hwty
          have hrEv' : LArg.eval ρ' ty.toTTy r = some (hw' ▸ vr) := by
            have : Ty.bits rw = ty.toTTy := hwty
            cases this
            exact hrEv
          have honce' : OnceCellGlobalsOk env.bigNatLits σ' :=
            OnceCellGlobalsOk.of_globalsPres (hstate_mem_nodup_addr hm) hGP honce
          exact hk r ek ρ' J' nr nk ⟨.bits rw, vr⟩ σ' m' hnr hek hrId hagr hJagr
            hw' hrEv' hinv' honce' hm' hK
      | some d =>
        obtain ⟨hdMem, rfl⟩ := (henv f d).mp hlu
        have hfindSome := m_decls_find?_of_mem hndNames hdMem
        simp only [LcVal.inFirstOrderExts, hce, hfindSome, Bool.and_eq_true] at hval
        rcases hval with ⟨⟨hnotPrim, hlenDec⟩, hargsOk⟩
        have hprimFalse : isPrimName d.name = false := by
          cases hp : isPrimName d.name <;> simp [hp] at hnotPrim ⊢
        have hlen : d.params.length ≤ regArgs + rtExtraSlots := decide_eq_true_eq.mp hlenDec
        have hnoC := hnoConst d hdMem
        have hnotConst : (d.params.isEmpty && !d.retTy.isScalar) = false := by
          cases hc : (d.params.isEmpty && !d.retTy.isScalar) <;>
            simp [hc] at hnoC ⊢
        have harLen : as.length = d.params.length := by
          simpa [List.length_map] using argsOkForTys_length hargsOk
        have harNe : (as.length != d.params.length) = false := by simp [harLen]
        simp only [hlu, hnotConst, harNe, Bool.false_eq_true, ↓reduceIte,
          lm_bind_run] at hrun
        simp only [hprimFalse, Bool.false_eq_true, ↓reduceIte] at hwp
        rcases hrun with ⟨args, n1, hmap, hrunCall⟩
        obtain ⟨hn1, htysZip, hmapTys⟩ := mapM_argAt_fap_run as d.params n n1 args hmap
        subst n1
        have htys : args.map Prod.snd = d.params.map (·.ty.toTTy) := by
          rw [htysZip]; exact map_snd_zip_map harLen
        obtain ⟨_, hargIds0, xsTys, hxsEv, hxsWs⟩ :=
          mapM_argAt_tys_spec hargsOk hown hsim.idsOk hsim.varRel hmapTys
        have hxsMap : (d.params.map (·.ty)).map LcTy.toTTy = d.params.map (·.ty.toTTy) :=
          List.map_map
        have hcastEq : (d.params.map (·.ty)).map LcTy.toTTy = args.map Prod.snd :=
          hxsMap.trans htys.symm
        have hxsEv' := evalArgs_cast_tys hcastEq hxsEv
        by_cases hreg : d.params.length ≤ regArgs
        · have hasLe : as.length ≤ regArgs := by omega
          rw [ite_eq_left hasLe] at hwp
          rcases hwp with ⟨P, E, hcall, hP, hE⟩
          have hlenArgs : args.length ≤ regArgs := by
            have : args.length = d.params.length := by
              have := congrArg List.length htys; simpa using this
            omega
          have htake : (d.params.map (·.ty.toTTy)).take regArgs = d.params.map (·.ty.toTTy) :=
            List.take_of_length_le (by simp [hreg])
          have hdrop : (d.params.map (·.ty.toTTy)).drop regArgs = [] :=
            List.drop_of_length_le (by simp [hreg])
          have hwsEq : wordsOfTup ((htys.trans htake.symm) ▸ (hcastEq ▸ xsTys)) ++
              spilledWords σ.st.extraArgs ((d.params.map (·.ty.toTTy)).drop regArgs) = ws := by
            rw [hdrop]
            simp only [spilledWords, List.append_nil]
            rw [wordsOfTup_cast_tys (htys.trans htake.symm), wordsOfTup_cast_tys hcastEq]
            exact hxsWs
          have hlift := liftCall_of_HCallEnvOkExts hΓ hret hdMem hlen
            (htys.trans htake.symm) hwsEq hinv honce hm hcall
          refine callFn_reg_wp hlenArgs hrunCall hsim.rtOk hxsEv' hlift ?_ ?_
          · intro g cs ys m' ⟨code, σ', hEc, hg, hcs, hys, hm'⟩
            cases hg
            cases hcs
            cases hys
            exact hX code σ' (hE code σ' hEc) m' hm'
          · intro r ek hek hrId rv m' ⟨σ', hinv', honce', hm', hPrv⟩ hagr1 hrEv
            obtain ⟨r', hrw, hK⟩ := hP ⟨d.retTy.toTTy, rv⟩ σ' hPrv
            dsimp only [Word.toWidth, LcTy.toTTy] at hrw
            cases hrw
            refine convW_wp hek hrEv hrId ?_
            intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2Id hagr2 hr2Ev
            have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
              (hagr2.mono (Nat.le_succ n)).trans hagr1
            exact hk r2 ek2 ρ2 JL nr2 n' ⟨ty.toTTy, rv.setWidth ty.width⟩ σ' m'
              (Nat.le_trans (Nat.le_succ n) hnr2) hek2 hr2Id hagrAll
              (JEnvAgreeBelow.refl n JL) rfl hr2Ev hinv' honce' hm' hK
        · have hasGt : ¬ (as.length ≤ regArgs) := by omega
          rw [ite_eq_right hasGt] at hwp
          have hlenArgs : args.length ≤ regArgs + rtExtraSlots := by
            have : args.length = d.params.length := by
              have := congrArg List.length htys; simpa using this
            omega
          have hargIds : ∀ p ∈ args, argIdsBelow p.1 n := fun p hp =>
            hargIds0 p.1 (List.mem_map_of_mem hp)
          have htakeTys : (args.take regArgs).map Prod.snd =
              (d.params.map (·.ty.toTTy)).take regArgs := by
            simpa only [List.map_take] using congrArg (List.take regArgs) htys
          have hdropTys : (args.drop regArgs).map Prod.snd =
              (d.params.map (·.ty.toTTy)).drop regArgs := by
            simpa only [List.map_drop] using congrArg (List.drop regArgs) htys
          refine callFn_wp hlenArgs hrunCall hsim.idsOk.1 hsim.rtOk hargIds
            (ty_bits_valid_of_mem_map htys) hxsEv' hinv hm ?_
          intro extraArgs' hlen' regXs m_call hinv1 hm1 hwsFin
          obtain ⟨P, E, hcall, hP, hE⟩ := hwp extraArgs' hlen'
          have hwsCall : wordsOfTup (htakeTys ▸ regXs) ++
              spilledWords extraArgs' ((d.params.map (·.ty.toTTy)).drop regArgs) = ws := by
            rw [wordsOfTup_cast_tys htakeTys, ← hdropTys, ← hwsFin,
              wordsOfTup_cast_tys hcastEq]
            exact hxsWs
          have honce1 := @onceCellGlobalsOk_withExtraArgs env.bigNatLits σ extraArgs' hlen' honce
          have hlift := liftCall_of_HCallEnvOkExts hΓ hret hdMem hlen htakeTys hwsCall
            hinv1 honce1 hm1 hcall
          refine ⟨_, _, hlift, ?_, ?_⟩
          · intro g cs ys m' ⟨code, σ', hEc, hg, hcs, hys, hm'⟩
            cases hg
            cases hcs
            cases hys
            exact hX code σ' (hE code σ' hEc) m' hm'
          · intro r ek nr ρ' rv m' hnr hek hrId ⟨σ', hinv', honce', hm', hPrv⟩ hagr1 hrEv
            obtain ⟨r', hrw, hK⟩ := hP ⟨d.retTy.toTTy, rv⟩ σ' hPrv
            dsimp only [Word.toWidth, LcTy.toTTy] at hrw
            cases hrw
            refine convW_wp hek hrEv hrId ?_
            intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2Id hagr2 hr2Ev
            have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
              (hagr2.mono (Nat.le_of_succ_le hnr)).trans hagr1
            exact hk r2 ek2 ρ2 JL nr2 n' ⟨ty.toTTy, rv.setWidth ty.width⟩ σ' m'
              (Nat.le_trans (Nat.le_of_succ_le hnr) hnr2) hek2 hr2Id hagrAll
              (JEnvAgreeBelow.refl n JL) rfl hr2Ev hinv' honce' hm' hK

open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum in
theorem lowerValWithExts_sound_core {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {ty : LcTy} {v : LcVal}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hndNames : symsNodup ((m.stripExts exts).decls.map (·.name)) = true)
    (hnoConst : ∀ d ∈ (m.stripExts exts).decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk (m.stripExts exts) env)
    (hΓ : HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ Γ)
    (hret : HEnv.RetTyped (m.stripExts exts) Δ)
    (hexts : HEnv.ExtsOk exts Δ)
    (hbnEmpty : allowBigNat = false → env.bigNatLits = [])
    (hlitsOk : (∀ b s, (b, s) ∈ env.bigNatLits → s < rtGlobalSlots) ∧
      (env.bigNatLits.map Prod.snd).Nodup ∧
      (∀ b s, env.bigNatLits.lookup b = some s → (b, s) ∈ env.bigNatLits))
    (hvalLits : ∀ natV, v = .lit (.nat natV) → ¬ (natV < 2 ^ 63) →
      ∃ slot, env.bigNatLits.lookup natV = some slot)
    (hval : LcVal.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls ty v = true)
    (hrun : (lowerValWithExts exts env c ty v k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk env.bigNatLits σ) (hm : (σ.mem rt ⋆ R) mem)
    (hX : HXPostRel rt R X XT)
    (hwp : HVal.wp Δ rt ρH ty v K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → OnceCellGlobalsOk env.bigNatLits σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  cases v with
  | lit l =>
    cases l with
    | nat natV =>
      simp only [LcVal.inFirstOrderExts, Bool.and_eq_true] at hval
      rcases hval with ⟨hor, hwDec⟩
      have hw64 : ty.width = 64 := beq_iff_eq.mp hwDec
      have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
      by_cases hlt : natV < 2 ^ 63
      · simp only [lowerValWithExts, lowerVal, hlt, ↓reduceIte] at hrun
        simp only [HVal.wp, hlt, ↓reduceIte] at hwp
        have hev :=
          eval_cast_ty htt (LArg.eval_imm_self ρL i64 (BitVec.ofNat 64 (2 * natV + 1)))
        exact hk (imm64 (2 * natV + 1)) e ρL JL n n' (Word.i64 (BitVec.ofNat 64 (2 * natV + 1)))
          σ mem (Nat.le_refl n) hrun (argIdsBelow_imm _ _ _)
          (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) htt hev hinv honce hm hwp
      · have hlimbsMax : (natToLimbs natV).length ≤ mpzMaxLimbs := by
          rcases Bool.or_eq_true_iff.mp hor with hltD | hbnD
          · exact absurd (decide_eq_true_eq.mp hltD) hlt
          · exact decide_eq_true_eq.mp (Bool.and_eq_true .. |>.mp hbnD).2
        obtain ⟨slot, hlu⟩ := hvalLits natV rfl hlt
        have hmem : (natV, slot) ∈ env.bigNatLits := hlitsOk.2.2 natV slot hlu
        have hslot : slot < rtGlobalSlots := hlitsOk.1 natV slot hmem
        have hcell := fun hlen hnz => honce.to_cell hmem hlen hnz
        simp only [lowerValWithExts, lowerVal, hlt, ↓reduceIte, hlu] at hrun
        simp only [HVal.wp, hlt, ↓reduceIte] at hwp
        rcases hwp with ⟨_, hcan, hwork, hwfObjs, hclosed, hK⟩
        refine readBigNatLit_wp (HCallEnvOk_bot (m := m) hΓ.2.2) hrun hkMono
          hsim.idsOk.1 hsim.rtOk hslot hlt hlimbsMax hcan hwork hwfObjs hclosed hcell hinv hm ?_
        intro rv st' objs' r ek ρ' J' nr nk m' hpm hwc hle hlo hrep hobj horState
          hnr hek hrId hagr hJagr hrEv hinv' hm'
        have honce' : OnceCellGlobalsOk env.bigNatLits { σ with st := st', objs := objs' } := by
          rcases horState with ⟨rfl, rfl⟩ | ⟨newObj, rfl, had, hwf, hrc, _, hdisj, h0, _, hset⟩
          · exact honce
          · exact honce.set_once (fun b hb => nodup_snd_unique_lits hlitsOk.2.1 hb hmem)
              hlt h0 hset had hwf hrc hdisj hrep
        have hor' : objs' = σ.objs ∧ st' = σ.st ∨
            ∃ newObj : LcnfObj, objs' = newObj :: σ.objs ∧ newObj.addr = rv ∧
              newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧
              (∀ o ∈ σ.objs, o.addr ≠ rv) := by
          rcases horState with hsame | ⟨newObj, a1, a2, a3, a4, a5, a6, _⟩
          · exact Or.inl hsame
          · exact Or.inr ⟨newObj, a1, a2, a3, a4, a5, a6⟩
        have hrEv' := eval_cast_ty htt hrEv
        exact hk r ek ρ' J' nr nk (Word.i64 rv) _ m' (Nat.le_trans (by omega) hnr) hek hrId
          hagr hJagr htt hrEv' hinv' honce' hm' (hK rv st' objs' hpm hwc hle hlo hrep hobj hor')
    | scalar bvV =>
      dsimp only [lowerValWithExts, lowerVal] at hrun
      dsimp only [HVal.wp] at hwp
      exact hk (imm ty.width bvV) e ρL JL n n' ⟨ty.toTTy, BitVec.ofNat ty.width bvV⟩
        σ mem (Nat.le_refl n) hrun (argIdsBelow_imm _ _ _)
        (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) rfl
        (LArg.eval_imm_self ρL ty.toTTy _) hinv honce hm hwp
    | str _ => cases hval
  | erased =>
    dsimp only [lowerValWithExts, lowerVal] at hrun
    dsimp only [HVal.wp] at hwp
    exact hk (imm ty.width (if ty.isScalar then 0 else 1)) e ρL JL n n'
      ⟨ty.toTTy, BitVec.ofNat ty.width (if ty.isScalar then 0 else 1)⟩
      σ mem (Nat.le_refl n) hrun (argIdsBelow_imm _ _ _)
      (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) rfl
      (LArg.eval_imm_self ρL ty.toTTy _) hinv honce hm hwp
  | ap _ _ => cases hval
  | pap _ _ => cases hval
  | reset _ _ => cases hval
  | reuse _ _ _ _ => cases hval
  | isShared _ => cases hval
  | ctor ci as =>
    by_cases hsc : ci.isScalar = true
    · simp only [lowerValWithExts, lowerVal, hsc, ↓reduceIte] at hrun
      simp only [HVal.wp, hsc, ↓reduceIte] at hwp
      let bv := BitVec.ofNat ty.width (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1)
      exact hk (imm ty.width (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1))
        e ρL JL n n' ⟨ty.toTTy, bv⟩ σ mem (Nat.le_refl n) hrun (argIdsBelow_imm _ _ _)
        (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL) rfl
        (LArg.eval_imm_self ρL ty.toTTy bv) hinv honce hm hwp
    · simp only [LcVal.inFirstOrderExts, hsc, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hval
      have hw64 : ty.width = 64 := beq_iff_eq.mp hval.1
      have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
      simp only [HVal.wp, hsc, Bool.false_eq_true, ↓reduceIte] at hwp
      cases hobj : ρH.evalObjArgs as with
      | none => simp [hobj] at hwp
      | some vs =>
        simp only [hobj] at hwp
        rcases hwp with ⟨hvslen, hci244, hci256, hmin, hmax, hcan, hK⟩
        simp only [lowerValWithExts, lowerVal, hsc, Bool.false_eq_true, ↓reduceIte,
          lm_bind_run] at hrun
        rcases hrun with ⟨vsArgs, n1, hvs, hrunCtor⟩
        obtain ⟨hn1, hlenEq, hvsIds, hvsEv⟩ :=
          mapM_argAt_tobject_spec hsim.idsOk hsim.varRel hobj hvs
        subst n1
        refine ctor_alloc_store_wp (HCallEnvOk_bot (m := m) hΓ.2.2) hrunCtor hsim.rtOk hlenEq
          hvslen hci244 hci256 hmin hmax hcan hvsIds hvsEv hinv hm ?_
        dsimp only
        intro p st' scal rp ek ρ' nr m' hp0 hp8 hfresh hpm hrem hremLo hscal hnr
          hinv' hm' hek hrpId hagr hrpEv
        have hrpEv' := eval_cast_ty htt hrpEv
        exact hk rp ek ρ' JL nr n' (Word.i64 p) _ m' (Nat.le_trans (Nat.le_succ n) hnr)
          hek hrpId hagr (JEnvAgreeBelow.refl n JL) htt hrpEv' hinv'
          (OnceCellGlobalsOk.of_globalsPres (hstate_mem_nodup_addr hm)
            (GlobalsPres.of_preservesMeta_cons hpm) honce)
          hm' (hK p st' scal hp0 hp8 hfresh hpm hrem hremLo hscal)
  | oproj i x =>
    have hw64 : ty.width = 64 := beq_iff_eq.mp hval
    have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
    dsimp only [HVal.wp] at hwp
    cases hx : ρH.getBV64? x with
    | none => simp [hx] at hwp
    | some addr =>
      simp only [hx] at hwp
      rcases hwp with ⟨o, hmObj, haddr, htag, hi, hK⟩
      obtain ⟨la, ty', hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
      have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
      simp only [lowerValWithExts, lowerVal, lm_bind_run] at hrun
      rw [ctxVar_run_of_lookup hlu] at hrun
      rcases hrun with ⟨p, n1, hp, hrunLoad⟩
      injection hp with hpe
      have hp1 : (la, ty') = p := congrArg Prod.fst hpe
      have hn1 : n = n1 := congrArg Prod.snd hpe
      subst hp1; subst hn1
      have hload := mem_load_lcnfObj_field hmObj htag hi haddr hm
      refine lm_loadAt_wp hrunLoad hEvLa hlaId hload ?_
      intro r ek ρ' nr hnr hek hrId hagr hrEv
      have hrEv' := eval_cast_ty htt hrEv
      exact hk r ek ρ' JL nr n' (Word.i64 (o.fields[i]'hi)) σ mem
        (Nat.le_trans (Nat.le_succ n) hnr) hek hrId hagr (JEnvAgreeBelow.refl n JL)
        htt hrEv' hinv honce hm hK
  | uproj i x =>
    have hw64 : ty.width = 64 := beq_iff_eq.mp hval
    have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
    dsimp only [HVal.wp] at hwp
    cases hx : ρH.getBV64? x with
    | none => simp [hx] at hwp
    | some addr =>
      simp only [hx] at hwp
      rcases hwp with ⟨o, hmObj, haddr, hwf, htag, hfl, hboff, hK⟩
      obtain ⟨la, ty', hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
      have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
      simp only [lowerValWithExts, lowerVal, lm_bind_run] at hrun
      rw [ctxVar_run_of_lookup hlu] at hrun
      rcases hrun with ⟨p, n1, hp, hrunLoad⟩
      injection hp with hpe
      have hp1 : (la, ty') = p := congrArg Prod.fst hpe
      have hn1 : n = n1 := congrArg Prod.snd hpe
      subst hp1; subst hn1
      have hoff : 8 * (i - o.fields.length) + (64 + 7) / 8 ≤ o.scalarData.length := hboff
      have hload := mem_load_lcnfObj_scalar hmObj hwf htag hoff haddr hm
      have hptr : addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + 8 * (i - o.fields.length)) =
          addr + BitVec.ofNat 64 (8 + 8 * i) := by
        congr 2; omega
      rw [hptr] at hload
      refine lm_loadAt_wp hrunLoad hEvLa hlaId hload ?_
      intro r ek ρ' nr hnr hek hrId hagr hrEv
      have hrEv' := eval_cast_ty htt hrEv
      exact hk r ek ρ' JL nr n' (Word.i64 (readBitsLE 64 o.scalarData (8 * (i - o.fields.length))))
        σ mem (Nat.le_trans (Nat.le_succ n) hnr) hek hrId hagr (JEnvAgreeBelow.refl n JL)
        htt hrEv' hinv honce hm hK
  | sproj nFld off x =>
    dsimp only [HVal.wp] at hwp
    cases hx : ρH.getBV64? x with
    | none => simp [hx] at hwp
    | some addr =>
      simp only [hx] at hwp
      rcases hwp with ⟨o, hmObj, haddr, hwf, htag, hfl, hboff, hK⟩
      obtain ⟨la, ty', hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
      have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
      simp only [lowerValWithExts, lowerVal, lm_bind_run] at hrun
      rw [ctxVar_run_of_lookup hlu] at hrun
      rcases hrun with ⟨p, n1, hp, hrunLoad⟩
      injection hp with hpe
      have hp1 : (la, ty') = p := congrArg Prod.fst hpe
      have hn1 : n = n1 := congrArg Prod.snd hpe
      subst hp1; subst hn1
      have hoff :
          8 * (nFld - o.fields.length) + off + (ty.width + 7) / 8 ≤ o.scalarData.length := by
        rw [toTTy_bytes_eq ty]; exact hboff
      have hload := mem_load_lcnfObj_scalar hmObj hwf htag hoff haddr hm
      have hptr : addr + BitVec.ofNat 64
          (8 + 8 * o.fields.length + (8 * (nFld - o.fields.length) + off)) =
          addr + BitVec.ofNat 64 (8 + 8 * nFld + off) := by
        congr 2; omega
      rw [hptr] at hload
      refine lm_loadAt_wp hrunLoad hEvLa hlaId hload ?_
      intro r ek ρ' nr hnr hek hrId hagr hrEv
      exact hk r ek ρ' JL nr n'
        ⟨ty.toTTy, readBitsLE ty.width o.scalarData (8 * (nFld - o.fields.length) + off)⟩
        σ mem (Nat.le_trans (Nat.le_succ n) hnr) hek hrId hagr (JEnvAgreeBelow.refl n JL)
        (Eq.refl ty.toTTy) hrEv hinv honce hm hK
  | fap f as =>
    exact lowerFapWithExts_sound_core hndNames hnoConst henv hΓ hret hexts hbnEmpty hval hrun
      hkMono hsim hinv honce hm hX hwp hk
  | box t x =>
    dsimp only [HVal.wp] at hwp
    cases hevAt : ρH.evalArgAt (.var x) t with
    | none => simp [hevAt] at hwp
    | some w =>
      simp only [hevAt] at hwp
      simp only [HValEnv.evalArgAt] at hevAt
      cases hx : ρH x with
      | none => simp [hx] at hevAt
      | some px =>
        rcases px with ⟨tx, wx⟩
        simp only [hx] at hevAt
        by_cases hwt : wx.1 = t.toTTy
        · simp only [hwt, ↓reduceIte, Option.some.injEq] at hevAt
          subst hevAt
          obtain ⟨la, hwx, hlu, hEvLa⟩ := hsim.varRel x tx wx hx
          have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
          have htxEq : tx.toTTy = t.toTTy := hwx.symm.trans hwt
          have hEvT : LArg.eval ρL t.toTTy la = some (hwt ▸ wx.2) := by
            rw [← eqRec_trans hwx htxEq wx.2]
            exact eval_cast_ty htxEq hEvLa
          simp only [lowerValWithExts, lowerVal, lm_bind_run] at hrun
          rw [ctxVar_run_of_lookup hlu] at hrun
          rcases hrun with ⟨p, n1, hp, hrunBox⟩
          injection hp with hpe
          have hp1 : (la, tx) = p := congrArg Prod.fst hpe
          have hn1 : n = n1 := congrArg Prod.snd hpe
          subst hp1; subst hn1
          cases t
          all_goals
            dsimp only [LcVal.inFirstOrderExts] at hval
            dsimp only at hwp hrunBox
          case uint64 | usize | float =>
            have hw64 : ty.width = 64 := beq_iff_eq.mp hval
            have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
            rcases wx with ⟨wt, wv⟩
            dsimp only at hwt hEvT hwp
            cases hwt
            cases hbv : Word.toBV64? ⟨_, wv⟩ with
            | none => simp [hbv] at hwp
            | some v64 =>
              simp only [hbv] at hwp
              have hvEq : wv = v64 := by
                dsimp only [Word.toBV64?] at hbv
                cases hbv
                rfl
              subst hvEq
              rcases hwp with ⟨hcan, hK⟩
              refine boxU64_wp (HCallEnvOk_bot (m := m) hΓ.2.2) hrunBox hsim.rtOk hEvT hlaId
                hcan hinv hm ?_
              dsimp only
              intro p st' rp ek ρ' nr m' hp0 hp8 hfresh hpm hrem hremLo hnr
                hinv' hm' hek hrpId hagr hrpEv
              have hrpEv' := eval_cast_ty htt hrpEv
              exact hk rp ek ρ' JL nr n' (Word.i64 p) _ m' (Nat.le_trans (Nat.le_succ n) hnr)
                hek hrpId hagr (JEnvAgreeBelow.refl n JL) htt hrpEv' hinv'
                (OnceCellGlobalsOk.of_globalsPres (hstate_mem_nodup_addr hm)
                  (GlobalsPres.of_preservesMeta_cons hpm) honce)
                hm' (hK p st' hp0 hp8 hfresh hpm hrem hremLo)
          case uint8 | uint16 | uint32 =>
            have hw64 : ty.width = 64 := beq_iff_eq.mp hval
            have htt : i64 = ty.toTTy := by simp [LcTy.toTTy, hw64, i64]
            rcases wx with ⟨wt, wv⟩
            dsimp only at hwt hEvT hwp
            cases hwt
            cases hw64b : (Word.toWidth 64 ⟨_, wv⟩).bind Word.toBV64? with
            | none => simp [hw64b] at hwp
            | some x64 =>
              simp only [hw64b] at hwp
              have hx64 : wv.setWidth 64 = x64 := by
                dsimp only [Word.toWidth, Word.toBV64?, Option.bind] at hw64b
                cases hw64b
                rfl
              refine convW_wp hrunBox hEvT hlaId ?_
              intro r1 ek1 ρ1 nr1 hnr1 hek1 hr1Id hagr1 hr1Ev
              rw [hx64] at hr1Ev
              refine boxSmall_wp hek1 hr1Ev ?_
              intro r2 ek2 ρ2 hek2 hr2Id hagr2 hr2Ev
              have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
                (hagr2.mono hnr1).trans hagr1
              have hr2Ev' := eval_cast_ty htt hr2Ev
              exact hk r2 ek2 ρ2 JL (nr1 + 2) n' (Word.i64 (x64 <<< 1 ||| 1#64)) σ mem
                (by omega) hek2 hr2Id hagrAll (JEnvAgreeBelow.refl n JL) htt hr2Ev' hinv honce
                hm hwp
          all_goals
            have hweq : ty.width = _ := beq_iff_eq.mp hval
            have htyEq : _ = ty.toTTy := (congrArg Ty.bits hweq).symm
            have hEvTy : LArg.eval ρL ty.toTTy la = some ((hwt.trans htyEq) ▸ wx.2) := by
              rw [← eqRec_trans hwt htyEq wx.2]
              exact eval_cast_ty htyEq hEvT
            exact hk la e ρL JL n n' wx σ mem (Nat.le_refl n) hrunBox hlaId
              (VEnvAgreeBelow.refl n ρL) (JEnvAgreeBelow.refl n JL)
              (hwt.trans htyEq) hEvTy hinv honce hm hwp
        · simp [hwt] at hevAt
  | unbox x =>
    dsimp only [HVal.wp] at hwp
    cases hx : ρH.getBV64? x with
    | none => simp [hx] at hwp
    | some addr =>
      simp only [hx] at hwp
      obtain ⟨la, ty', hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
      have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
      simp only [lowerValWithExts, lowerVal, lm_bind_run] at hrun
      rw [ctxVar_run_of_lookup hlu] at hrun
      rcases hrun with ⟨p, n1, hp, hrunUnbox⟩
      injection hp with hpe
      have hp1 : (la, ty') = p := congrArg Prod.fst hpe
      have hn1 : n = n1 := congrArg Prod.snd hpe
      subst hp1; subst hn1
      cases ty
      case uint64 | usize | float =>
        rcases hwp with ⟨o, hmObj, haddr, hwf, htag0, hf0, hoff, hK⟩
        have htag : o.tag ≤ 244 := by rw [htag0]; decide
        have hoff' : 0 + (64 + 7) / 8 ≤ o.scalarData.length := by simpa using hoff
        have hload := mem_load_lcnfObj_scalar hmObj hwf htag hoff' haddr hm
        have hptr : addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + 0) =
            addr + BitVec.ofNat 64 8 := by
          rw [hf0]; rfl
        rw [hptr] at hload
        refine lm_loadAt_wp hrunUnbox hEvLa hlaId hload ?_
        intro r ek ρ' nr hnr hek hrId hagr hrEv
        exact hk r ek ρ' JL nr n' (Word.i64 (readBitsLE 64 o.scalarData 0)) σ mem
          (Nat.le_trans (Nat.le_succ n) hnr) hek hrId hagr (JEnvAgreeBelow.refl n JL)
          rfl hrEv hinv honce hm hK
      all_goals
        refine lshr64_wp hrunUnbox hEvLa (LArg.eval_imm_self ρL i64 1#64) ?_
        intro r1 ek1 ρ1 hek1 hr1Id hagr1 hr1Ev
        have h1Mod : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
        rw [h1Mod] at hr1Ev
        refine convW_wp hek1 hr1Ev hr1Id ?_
        intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2Id hagr2 hr2Ev
        have hagrAll : VEnvAgreeBelow n ρ2 ρL :=
          (hagr2.mono (Nat.le_succ n)).trans hagr1
        dsimp only at hwp
        refine hk r2 ek2 ρ2 JL nr2 n' _ σ mem
          (Nat.le_trans (Nat.le_succ n) hnr2) hek2 hr2Id
          hagrAll (JEnvAgreeBelow.refl n JL) ?_ ?_ hinv honce hm hwp
        · rfl
        · exact hr2Ev

end LeanQbe.T.LeanLCNF.Sem
