module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound3
public import LeanQbe.T.LeanLCNF.Sem.LowerSound3Cases

/-!
# Soundness of `lowerCode` (`Lower1.lean`)

Proves `lowerCode_sound : m.inFirstOrderFragment = true → HCodeSim m (firstOrderLEnv m)`
for all Phase-1 first-order `LcCode` constructs (`.let_` including self-tail calls, `.jp`, `.jmp`,
`.cases`, `.ret`, `.unreach`, `.inc`, `.dec`), parametric in any `Γ` satisfying `HCallEnvOk m Δ Γ`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF

private theorem evalArgAt_selfTail_ret {ρH : HValEnv} {x : Nat} {ty retTy : LcTy}
    {r r' w : Word}
    (htoW : Word.toWidth ty.width r = some r')
    (hev : (ρH.set x ty r').evalArgAt (.var x) retTy = some w) :
    ∃ rw, Word.toWidth retTy.width r = some rw ∧ rw = w := by
  have hset : (ρH.set x ty r') x = some (ty, r') := by simp [HValEnv.set]
  dsimp only [HValEnv.evalArgAt] at hev
  rw [hset] at hev
  dsimp only at hev
  by_cases heq : r'.1 = retTy.toTTy
  · rw [ite_eq_left heq] at hev
    injection hev with hw
    subst hw
    cases r with
    | mk rt0 rv0 =>
      cases rt0 with
      | bits n0 =>
        dsimp only [Word.toWidth] at htoW
        injection htoW with hr'
        subst hr'
        dsimp only [LcTy.toTTy] at heq
        have hwid : ty.width = retTy.width := Ty.bits.inj heq
        exact ⟨⟨Ty.bits retTy.width, BitVec.setWidth retTy.width rv0⟩, rfl, by
          have hset : ∀ {n0 w1 w2 : Nat} (h : w1 = w2) (b : BitVec n0),
              (⟨Ty.bits w2, b.setWidth w2⟩ : Word) = ⟨Ty.bits w1, b.setWidth w1⟩ := by
            intro n0 w1 w2 h b; cases h; rfl
          exact hset hwid rv0⟩
      | bool => simp [Word.toWidth] at htoW
      | float _ => simp [Word.toWidth] at htoW
      | pair _ _ => simp [Word.toWidth] at htoW
  · rw [ite_eq_right heq] at hev
    cases hev

private theorem bindAll_fields (ps : List LcParam) (as : List LArg) (c : LCtx) :
    (c.bindAll ps as).jps = c.jps ∧
      (c.bindAll ps as).loop? = c.loop? ∧
      (c.bindAll ps as).fn = c.fn ∧
      (c.bindAll ps as).params = c.params ∧
      (c.bindAll ps as).retTy = c.retTy ∧
      (c.bindAll ps as).rt = c.rt := by
  dsimp only [LCtx.bindAll]
  induction ps.zip as generalizing c with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons x xs ih => simp only [List.foldl_cons]; exact ih _

private theorem post_cast_wp {Γ : Env} {t1 t2 : LcTy} (h : t1 = t2)
    {Q : Post [t2.toTTy]} {X : XPost} {e : LExpr} {ρ : Frontend.C0.VEnv}
    {J : JEnv} {m : Mem 64} :
    LExpr.wp Γ (h.symm ▸ Q) X e ρ J m → LExpr.wp Γ Q X e ρ J m := by
  subst h; exact id

private theorem jenv_set_cast_eq (JL : JEnv) (n : Nat) {ts1 ts2 : List Ty}
    (h : ts1 = ts2) (k : Cont ts1) :
    JL.set n ts1 k = JL.set n ts2 (h ▸ k) := by
  cases h; rfl

private theorem tup_apply_cast {ts1 ts2 : List Ty} (h : ts1 = ts2) (k : Cont ts1)
    (xs : Tup Val ts2) (m : Mem 64) : k (h.symm ▸ xs) m → (h ▸ k) xs m := by
  cases h; exact id

private theorem mkFreshVars_id_ge (ts : List Ty) (m1 : Nat) (x1 : Frontend.C0.LVar)
    (hx : x1 ∈ mkFreshVars ts m1) : m1 ≤ x1.id := by
  induction ts generalizing m1 with
  | nil => simp [mkFreshVars] at hx
  | cons _ _ ih =>
    simp only [mkFreshVars, List.mem_cons] at hx
    rcases hx with hEq | hx'
    · subst hEq; exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih _ hx')

private theorem list_mapM_map {α β γ : Type} (f : α → β) (g : β → LM γ) (xs : List α) :
    xs.mapM (fun x => g (f x)) = (xs.map f).mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons, List.map_cons, ih]

private theorem lookup_map_jps_none (j : Nat) :
    ∀ (jps : List (Nat × Nat × List LcTy)),
      jps.lookup j = none → (jps.map fun p => (p.1, p.2.2)).lookup j = none
  | [], _ => rfl
  | (k, _, _) :: rest, h => by
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hbeq : (j == k)
    · simp only [hbeq] at h; exact lookup_map_jps_none j rest h
    · simp only [hbeq] at h; cases h

private theorem lookup_map_jps_some (j lbl : Nat) (ts : List LcTy) :
    ∀ (jps : List (Nat × Nat × List LcTy)),
      jps.lookup j = some (lbl, ts) → (jps.map fun p => (p.1, p.2.2)).lookup j = some ts
  | [], h => by cases h
  | (k, l, ts') :: rest, h => by
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hbeq : (j == k)
    · simp only [hbeq] at h; exact lookup_map_jps_some j lbl ts rest h
    · simp only [hbeq] at h; injection h with hp; cases hp; rfl

/-! ## 2. `C0Extern` + Big-`Nat` Simulation (`lowerCodeWithExts_sound`) -/

private theorem LcVal.inFirstOrderExts_fap_of_find {exts : List C0Extern} {allowBigNat : Bool}
    {decls : List LcDecl} {ty : LcTy} {f : String} {as : List LcArg} {d : LcDecl}
    (hf : LcVal.inFirstOrderExts exts allowBigNat decls ty (.fap f as) = true)
    (hExtNone : lookupC0Extern exts f = none)
    (hfind : decls.find? (·.name == f) = some d) :
    !Sem.isPrimName f = true ∧ d.params.length ≤ regArgs + rtExtraSlots ∧
      argsOkForTys as (d.params.map (·.ty)) = true := by
  dsimp only [LcVal.inFirstOrderExts] at hf
  rw [hExtNone, hfind] at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  exact ⟨hf.1.1, hf.1.2, hf.2⟩

private theorem bigNatLitsOk_sub {lits : List (Nat × Nat)} {c1 c2 : LcCode}
    (h : BigNatLitsOk lits c2) (hsub : ∀ n ∈ c1.lits.2, n ∈ c2.lits.2) :
    BigNatLitsOk lits c1 :=
  ⟨h.1, h.2.1, h.2.2.1, fun n hn => h.2.2.2 n (hsub n hn)⟩

private theorem bigNatLitsOk_let_k {lits : List (Nat × Nat)} {x : Nat} {ty : LcTy}
    {v : LcVal} {k : LcCode} (h : BigNatLitsOk lits (.let_ x ty v k)) :
    BigNatLitsOk lits k := by
  refine bigNatLitsOk_sub h (fun n hn => ?_)
  cases v with
  | lit l =>
    cases l with
    | nat natV =>
      dsimp only [LcCode.lits]
      by_cases hlt : natV < 2 ^ 63
      · rw [ite_eq_left hlt]; exact hn
      · rw [ite_eq_right hlt]; exact List.mem_cons_of_mem _ hn
    | _ => exact hn
  | _ => exact hn

private theorem bigNatLitsOk_let_nat {lits : List (Nat × Nat)} {x : Nat} {ty : LcTy}
    {v : LcVal} {k : LcCode} (h : BigNatLitsOk lits (.let_ x ty v k))
    {natV : Nat} (hv : v = .lit (.nat natV)) (hbig : ¬ (natV < 2 ^ 63)) :
    ∃ slot, lits.lookup natV = some slot := by
  subst hv
  apply h.2.2.2 natV
  dsimp only [LcCode.lits]
  rw [ite_eq_right hbig]
  exact List.mem_cons_self ..

private theorem bigNatLitsOk_jp {lits : List (Nat × Nat)} {j : Nat} {ps : List LcParam}
    {b k : LcCode} (h : BigNatLitsOk lits (.jp j ps b k)) :
    BigNatLitsOk lits b ∧ BigNatLitsOk lits k :=
  ⟨bigNatLitsOk_sub h (fun _ hn => List.mem_append_left _ hn),
   bigNatLitsOk_sub h (fun _ hn => List.mem_append_right _ hn)⟩

private theorem mem_snd_altsLits_of_mem {n : Nat} :
    ∀ {alts : List (LcPat × LcCode)} {p : LcPat × LcCode},
      p ∈ alts → n ∈ p.2.lits.2 → n ∈ (LcCode.altsLits alts).2
  | [], _, hp, _ => by cases hp
  | (_, b) :: rest, p, hp, hn => by
    rw [List.mem_cons] at hp
    dsimp only [LcCode.altsLits]
    rcases hp with rfl | hrest
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (mem_snd_altsLits_of_mem hrest hn)

private theorem bigNatLitsOk_cases_mem {lits : List (Nat × Nat)} {x : Nat}
    {alts : List (LcPat × LcCode)} (h : BigNatLitsOk lits (.cases x alts))
    {p : LcPat × LcCode} (hp : p ∈ alts) : BigNatLitsOk lits p.2 :=
  bigNatLitsOk_sub h (fun _ hn => mem_snd_altsLits_of_mem hp hn)

private theorem onceCellGlobalsOk_inc_set {lits : List (Nat × Nat)} {σ : HState}
    {idx : Nat} (hidx : idx < σ.objs.length) {cnt : Nat} (honce : OnceCellGlobalsOk lits σ) :
    let o := σ.objs[idx]
    let rc' := if 0 < o.rc.toInt then o.rc + BitVec.ofNat 32 cnt else o.rc
    OnceCellGlobalsOk lits
      { st := σ.st, objs := σ.objs.set idx (o.withRc rc'),
        scr := σ.scr, scrLimbs := σ.scrLimbs } := by
  intro o rc' bigN slot hmem hlen hnz
  obtain ⟨o0, ho0Mem, had, hwf, hrc0, hbody⟩ := honce bigN slot hmem hlen hnz
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho0Mem
  have hj' : j < (σ.objs.set idx (o.withRc rc')).length := by simpa using hj
  refine ⟨σ.objs[j]'hj, ?_, had, hwf, hrc0, hbody⟩
  by_cases hij : j = idx
  · subst hij
    have hnot : ¬ (0 < ((0#32 : BitVec 32)).toInt) := by decide
    have hrc' : rc' = 0#32 := by dsimp only [rc', o]; rw [hrc0, ite_eq_right hnot]
    have hself : o.withRc rc' = σ.objs[j]'hj := by
      dsimp only [o]
      rw [hrc']
      cases hg : σ.objs[j]'hj with
      | mk _ _ _ _ _ =>
        simp only [LcnfObj.withRc]
        simp only [hg] at hrc0
        subst hrc0
        rfl
    have heqSet : (σ.objs.set j (o.withRc rc'))[j]'hj' = σ.objs[j]'hj := by
      rw [List.getElem_set_self hj', hself]
    rw [← heqSet]
    exact List.getElem_mem hj'
  · have helem : (σ.objs.set idx (o.withRc rc'))[j]'hj' = σ.objs[j]'hj :=
      List.getElem_set_ne (Ne.symm hij) hj'
    rw [← helem]
    exact List.getElem_mem hj'

private theorem loopRelExts_of_eq {Δ : HEnv} {lits : List (Nat × Nat)} {rt : BitVec 64}
    {R : Mem 64 → Prop} {c1 c2 : LCtx} {QH : HPost} {XH : HXPost} {JL : Frontend.C0.JEnv}
    (hloop : c1.loop? = c2.loop?) (hfn : c1.fn = c2.fn)
    (hps : c1.params = c2.params) (hret : c1.retTy = c2.retTy)
    (hRel : LoopRelExts Δ lits rt R c2 QH XH JL) : LoopRelExts Δ lits rt R c1 QH XH JL := by
  rcases c1 with ⟨f1, r1, rt1, ps1, v1, j1, l1⟩
  rcases c2 with ⟨f2, r2, rt2, ps2, v2, j2, l2⟩
  dsimp only at hloop hfn hps hret
  subst hloop; subst hfn; subst hps; subst hret
  exact hRel

private theorem postRelExts_cast {rt : BitVec 64} {lits : List (Nat × Nat)} {t1 t2 : LcTy}
    (h : t1 = t2) {R : Mem 64 → Prop} {QH : HPost} {QT : Post [t2.toTTy]}
    (hP : HPostRelExts rt t2 lits R QH QT) : HPostRelExts rt t1 lits R QH (h.symm ▸ QT) := by
  subst h; exact hP

private theorem jprelExts_push_jp_params {rt : BitVec 64} {lits : List (Nat × Nat)}
    {R : Mem 64 → Prop} {c : LCtx} {JH : HJEnv} {JL : Frontend.C0.JEnv}
    {n j lbl : Nat} {ps : List LcParam} {k : Cont (ps.map (·.ty.toTTy))}
    (hids : ctxIdsBelow c n) (hjp : JpRelExts rt lits R c JH JL) (hle : n ≤ lbl) :
    let Jj := fun ws σ => HInv rt σ → OnceCellGlobalsOk lits σ →
      ∀ (xs : Tup Val (ps.map (·.ty.toTTy))), wordsOfTup xs = ws →
        ∀ m', (HState.mem rt σ ⋆ R) m' → k xs m'
    JpRelExts rt lits R { c with jps := (j, lbl, ps.map (·.ty)) :: c.jps }
      (JH.set j Jj) (JL.set lbl (ps.map (·.ty.toTTy)) k) := by
  have hmap : ps.map (·.ty.toTTy) = (ps.map (·.ty)).map LcTy.toTTy := by
    simp only [List.map_map]; rfl
  revert k
  rw [hmap]
  intro k
  exact JpRelExts.push_jp hids hjp hle (fun _ _ h => h)

private theorem fragExts_props {m : LcModule} {exts : List C0Extern} {allowBigNat : Bool}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true) :
    symsNodup ((m.stripExts exts).decls.map (·.name)) = true ∧
    (∀ d ∈ (m.stripExts exts).decls, !(d.params.isEmpty && !d.retTy.isScalar) = true) := by
  have h1 := hfrag
  simp only [LcModule.inFirstOrderFragmentExts, Bool.and_eq_true] at h1
  refine ⟨h1.1.1.1.2, fun d hd => ?_⟩
  have hdFo := m_decl_inFirstOrderExts hfrag hd
  simp only [LcDecl.inFirstOrderExts, Bool.and_eq_true] at hdFo
  exact hdFo.1.1.2

private theorem lowerCodeWithExts_selfTail_sound {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} {c : LCtx} {n n' : Nat} {e : LExpr}
    {jump : LM LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hc1 : v.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls ty = true)
    (hst : selfTailJump? c (.let_ x ty v k) = some jump)
    (hrun : jump.run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d, (m.stripExts exts).decls.find? (·.name == c.fn) = some d ∧
        c.params = d.params.map (·.ty))
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk env.bigNatLits σ)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.let_ x ty v k) σ) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [selfTailJump?] at hst
  cases hcl : c.loop? with
  | none =>
    rw [hcl] at hst
    cases v <;> (dsimp only at hst; cases hst)
  | some lbl =>
    rw [hcl] at hst
    cases hv : v with
    | fap f as =>
      subst hv
      dsimp only at hst
      by_cases hself : isSelfTail c.fn c.params.length (.let_ x ty (.fap f as) k) = true
      · rw [ite_eq_left hself] at hst
        injection hst with hj
        subst hj
        cases hk : k with
        | ret arg =>
          cases arg with
          | var y =>
            dsimp only [isSelfTail] at hself
            rw [hk] at hself
            simp only [Bool.and_eq_true, beq_iff_eq] at hself
            rcases hself with ⟨⟨rfl, rfl⟩, _⟩
            obtain ⟨d, hfind, hcParams⟩ := hloop lbl hcl
            have hdMem : d ∈ (m.stripExts exts).decls := List.mem_of_find?_eq_some hfind
            have hdNameEq : d.name = c.fn :=
              beq_iff_eq.mp (List.find?_some (p := fun x : LcDecl => x.name == c.fn) hfind)
            have hExtNone : lookupC0Extern exts c.fn = none := by
              rw [← hdNameEq]; exact (lookupC0Extern_of_mem_stripExts hdMem).2
            obtain ⟨hnPrim, _, hargsOk⟩ :=
              LcVal.inFirstOrderExts_fap_of_find hc1 hExtNone hfind
            have hargsOkC : argsOkForTys as c.params = true := hcParams ▸ hargsOk
            dsimp only [HWp, HVal.wp] at hwp
            cases hevH : ρH.evalArgsOwn as with
            | none => rw [hevH] at hwp; cases hwp
            | some ws =>
              have hnp : isPrimName c.fn = false := by
                revert hnPrim; cases isPrimName c.fn <;> decide
              rw [hevH] at hwp
              dsimp only at hwp
              rw [hnp, ite_eq_right Bool.false_ne_true] at hwp
              have ⟨P, E, hcall, hP, hE⟩ :
                  ∃ P E, Δ c.fn ws σ P E ∧
                    (∀ r σ', P r σ' → ∃ r', r.toWidth ty.width = some r' ∧
                      HWp Δ rt c.retTy JH (ρH.set x ty r') QH XH k σ') ∧
                    (∀ c σ', E c σ' → XH c σ') := by
                by_cases hreg : as.length ≤ regArgs
                · rw [ite_eq_left hreg] at hwp; exact hwp
                · rw [ite_eq_right hreg] at hwp; exact hwp σ.st.extraArgs σ.st.extraLen
              rw [lm_bind_run] at hrun
              rcases hrun with ⟨las, n1, hmap, hpure⟩
              obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
              subst hpe1; subst hn1Eq
              obtain ⟨rfl, _, xs, hevL, hws⟩ :=
                mapM_argAt_tys_spec hargsOkC hevH hsim.idsOk hsim.varRel hmap
              obtain ⟨kLoop, hgetLoop, hkLoop⟩ := hsim.loopRel lbl hcl
              refine wp_jump hgetLoop hevL
                (hkLoop ws σ P E hcall hinv honce ?_ hE xs hws mem hm)
              intro r σ' hrP
              obtain ⟨r', htoW, hretWp⟩ := hP r σ' hrP
              rw [hk] at hretWp
              dsimp only [HWp] at hretWp
              cases hevRet : (ρH.set x ty r').evalArgAt (.var x) c.retTy with
              | none => rw [hevRet] at hretWp; cases hretWp
              | some w =>
                rw [hevRet] at hretWp
                dsimp only at hretWp
                obtain ⟨rw, hrw, rfl⟩ := evalArgAt_selfTail_ret htoW hevRet
                exact ⟨rw, hrw, hretWp⟩
          | erased =>
            dsimp only [isSelfTail] at hself
            rw [hk] at hself
            cases hself
        | _ =>
          dsimp only [isSelfTail] at hself
          rw [hk] at hself
          cases hself
      · rw [ite_eq_right hself] at hst; cases hst
    | _ => rw [hv] at hst; dsimp only at hst; cases hst

private theorem lowerCodeWithExts_jp_sound {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv} {Δ : HEnv} {Γ : Env}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (henv : LEnvOk (m.stripExts exts) env)
    {j : Nat} {ps : List LcParam} {body k : LcCode} {c : LCtx} {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hc : (LcCode.jp j ps body k).inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hbn : BigNatLitsOk env.bigNatLits (.jp j ps body k))
    (hrun : (lowerCodeWithExts exts env c (.jp j ps body k)).run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d, (m.stripExts exts).decls.find? (·.name == c.fn) = some d ∧
        c.params = d.params.map (·.ty))
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.jp j ps body k) σ)
    (hBodyRec : ∀ (cB : LCtx) (nB nB' : Nat) (eB : LExpr) {QTB : Post [cB.retTy.toTTy]}
      {JHB : HJEnv} {ρHB : HValEnv} {ρLB : Frontend.C0.VEnv} {JLB : JEnv} {σB : HState}
      {memB : Mem 64},
      body.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (cB.jps.map fun p => (p.1, p.2.2)) = true →
      BigNatLitsOk env.bigNatLits body →
      (lowerCodeWithExts exts env cB body).run nB = .ok (eB, nB') →
      HSimInvExts Δ env.bigNatLits rt R cB nB QH XH QTB XT JHB ρHB ρLB JLB →
      (∀ lbl, cB.loop? = some lbl →
        ∃ d, (m.stripExts exts).decls.find? (·.name == cB.fn) = some d ∧
          cB.params = d.params.map (·.ty)) →
      HInv rt σB → OnceCellGlobalsOk env.bigNatLits σB → (HState.mem rt σB ⋆ R) memB →
      HWp Δ rt cB.retTy JHB ρHB QH XH body σB →
      LExpr.wp Γ QTB XT eB ρLB JLB memB)
    (hKRec : ∀ (nK nK' : Nat) (eK : LExpr) {JHK : HJEnv} {JLK : JEnv},
      let cK : LCtx := { c with jps := (j, n, ps.map (·.ty)) :: c.jps }
      k.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (cK.jps.map fun p => (p.1, p.2.2)) = true →
      BigNatLitsOk env.bigNatLits k →
      (lowerCodeWithExts exts env cK k).run nK = .ok (eK, nK') →
      HSimInvExts Δ env.bigNatLits rt R cK nK QH XH QT XT JHK ρH ρL JLK →
      (∀ lbl, cK.loop? = some lbl →
        ∃ d, (m.stripExts exts).decls.find? (·.name == cK.fn) = some d ∧
          cK.params = d.params.map (·.ty)) →
      HWp Δ rt cK.retTy JHK ρH QH XH k σ →
      LExpr.wp Γ QT XT eK ρL JLK mem) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCodeWithExts] at hrun
  dsimp only [LcCode.inFirstOrderExts] at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hbnB, hbnK⟩ := bigNatLitsOk_jp hbn
  simp only [lm_bind_run] at hrun
  rcases hrun with ⟨lbl, n1, hfresh, pvs, n2, hpvs, b, n3, hbRun, kk, n4, hkkRun, hpure⟩
  simp only [fresh, modifyGet, StateT.run, MonadStateOf.modifyGet, StateT.modifyGet,
    Except.pure, Pure.pure, Except.ok.injEq, Prod.mk.injEq] at hfresh
  rcases hfresh with ⟨rfl, rfl⟩
  rw [list_mapM_map (fun p : LcParam => p.ty.toTTy) freshVar ps, mapM_freshVar_run] at hpvs
  injection hpvs with hpvPair
  have hpvEq : pvs = mkFreshVars (ps.map (·.ty.toTTy)) (n + 1) :=
    (congrArg Prod.fst hpvPair).symm
  have hn2Eq : n2 = n + 1 + ps.length := by
    have h2 := congrArg Prod.snd hpvPair
    simp only [List.length_map] at h2
    exact h2.symm
  subst hpvEq; subst hn2Eq
  obtain ⟨hpe1, hn4Eq⟩ := pure_run_eq hpure
  subst hpe1; subst hn4Eq
  let c' : LCtx := { c with jps := (j, n, ps.map (·.ty)) :: c.jps }
  have hpvTy : (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty) = ps.map (·.ty.toTTy) :=
    mkFreshVars_map_ty _ (n + 1)
  dsimp only [LExpr.wp]
  intro Js hcl
  rcases Js with ⟨kL, ⟨⟩⟩
  have hJLbind : JL.bind (lBlockIds [(n, mkFreshVars (ps.map (·.ty.toTTy)) (n + 1), b)])
      (lBlockSig [(n, mkFreshVars (ps.map (·.ty.toTTy)) (n + 1), b)]) (kL, PUnit.unit) =
      JL.set n ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) kL := rfl
  rw [hJLbind] at hcl ⊢
  dsimp only [LExpr.closed] at hcl
  let kTyped : Cont (ps.map (·.ty.toTTy)) := hpvTy ▸ kL
  have hkSetEq : JL.set n ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) kL =
      JL.set n (ps.map (·.ty.toTTy)) kTyped :=
    jenv_set_cast_eq JL n hpvTy kL
  rw [hkSetEq] at hcl ⊢
  let Jj : List Word → HState → Prop := fun ws σ' =>
    HInv rt σ' → OnceCellGlobalsOk env.bigNatLits σ' →
      ∀ (xs : Tup Val (ps.map (·.ty.toTTy))), wordsOfTup xs = ws →
        ∀ m', (HState.mem rt σ' ⋆ R) m' → kTyped xs m'
  dsimp only [HWp] at hwp
  have hBodyRule : ∀ (as : List Word) (σ' : HState), paramsMatch ps as →
      HWp Δ rt c.retTy (JH.set j Jj) (ρH.bindAll ps as) QH XH body σ' → Jj as σ' := by
    intro as σ' hpm hbodyWp hinv' honce' xs hws m' hm'
    refine tup_apply_cast hpvTy kL xs m' (hcl.1 (hpvTy.symm ▸ xs) m' ?_)
    let pvsL := (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map vArg
    let cBody : LCtx := c'.bindAll ps pvsL
    obtain ⟨hJpsEq, hLoopEq, hFnEq, hParamsEq, hRetEq, hRtEq⟩ := bindAll_fields ps pvsL c'
    have hcIds1 : ctxIdsBelow c (n + 1) := ctxIdsBelow_mono (Nat.le_succ n) hsim.idsOk
    have hc'Ids1 : ctxIdsBelow c' (n + 1) := ctxIdsBelow_pushJp hcIds1 (Nat.lt_succ_self n)
    have hc'Ids2 : ctxIdsBelow c' (n + 1 + ps.length) :=
      ctxIdsBelow_mono (by omega) hc'Ids1
    have hc'BindIds : ctxIdsBelow cBody (n + 1 + ps.length) :=
      ctxIdsBelow_bindAll hc'Ids2 (fun a ha => by
        have ha' := mkFreshVars_vArg_ltBound a ha
        simpa [List.length_map] using ha')
    have hrt' : LArg.eval
        (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
          ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs))
        i64 cBody.rt = some rt := by
      rw [hRtEq, LArg.eval_bind_of_ltBound (n := n + 1)]
      · exact hsim.rtOk
      · exact argIdsBelow_mono (Nat.le_succ n) hsim.idsOk.1
      · intro b1 hb1; exact mkFreshVars_id_ge _ (n + 1) b1 hb1
    have hvar' : VarRel cBody (ρH.bindAll ps as)
        (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
          ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs)) :=
      VarRel.bindAll_of_pushJp hc'Ids1 hsim.varRel hpm hws
    have hjp' : JpRelExts rt env.bigNatLits R c' (JH.set j Jj)
        (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
      jprelExts_push_jp_params hsim.idsOk hsim.jpRel (Nat.le_refl n)
    have hjpBind : JpRelExts rt env.bigNatLits R cBody (JH.set j Jj)
        (JL.set n (ps.map (·.ty.toTTy)) kTyped) := by
      intro jj ll ts hlu
      rw [hJpsEq] at hlu
      exact hjp' jj ll ts hlu
    have hloopRel' : LoopRelExts Δ env.bigNatLits rt R c' QH XH
        (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
      LoopRelExts.push_jp hsim.idsOk hsim.loopRel (Nat.le_refl n)
    have hloopBind : LoopRelExts Δ env.bigNatLits rt R cBody QH XH
        (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
      loopRelExts_of_eq hLoopEq hFnEq hParamsEq hRetEq hloopRel'
    have hpostBody : HPostRelExts rt cBody.retTy env.bigNatLits R QH (hRetEq.symm ▸ QT) :=
      postRelExts_cast hRetEq hsim.postRel
    have hsimBody : HSimInvExts Δ env.bigNatLits rt R cBody (n + 1 + ps.length)
        QH XH (hRetEq.symm ▸ QT) XT (JH.set j Jj) (ρH.bindAll ps as)
        (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
          ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs))
        (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
      HSimInvExts.mk hc'BindIds hrt' hvar' hjpBind hloopBind hpostBody hsim.xpostRel
    have hcBodyFo : body.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (cBody.jps.map fun p => (p.1, p.2.2)) = true := by
      rw [hJpsEq]; exact hc.1
    have hloopBody : ∀ lbl_l, cBody.loop? = some lbl_l →
        ∃ d, (m.stripExts exts).decls.find? (·.name == cBody.fn) = some d ∧
          cBody.params = d.params.map (·.ty) := by
      intro lbl_l heq
      rw [hLoopEq] at heq; rw [hFnEq, hParamsEq]
      exact hloop lbl_l heq
    have hbodyWp' : HWp Δ rt cBody.retTy (JH.set j Jj) (ρH.bindAll ps as) QH XH body σ' := by
      rw [hRetEq]; exact hbodyWp
    refine post_cast_wp hRetEq ?_
    exact hBodyRec cBody (n + 1 + ps.length) n3 b hcBodyFo hbnB hbRun hsimBody hloopBody
      hinv' honce' hm' hbodyWp'
  have hkWp := hwp Jj hBodyRule
  have hc1Bind : body.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      ((c'.bindAll ps ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map vArg)).jps.map
        fun p => (p.1, p.2.2)) = true := by
    rw [bindAll_jps]; exact hc.1
  have hn3 : n + 1 + ps.length ≤ n3 :=
    lowerCodeWithExts_mono_of_fo hfrag henv body _ hc1Bind _ _ _ hbRun
  have hc'IdsN3 : ctxIdsBelow c' n3 :=
    ctxIdsBelow_mono hn3 (ctxIdsBelow_mono (by omega)
      (ctxIdsBelow_pushJp (ctxIdsBelow_mono (Nat.le_succ n) hsim.idsOk) (Nat.lt_succ_self n)))
  have hjpK : JpRelExts rt env.bigNatLits R c' (JH.set j Jj)
      (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
    jprelExts_push_jp_params hsim.idsOk hsim.jpRel (Nat.le_refl n)
  have hloopRelK : LoopRelExts Δ env.bigNatLits rt R c' QH XH
      (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
    LoopRelExts.push_jp hsim.idsOk hsim.loopRel (Nat.le_refl n)
  have hvarK : VarRel c' ρH ρL := hsim.varRel
  have hsimK : HSimInvExts Δ env.bigNatLits rt R c' n3 QH XH QT XT (JH.set j Jj) ρH ρL
      (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
    HSimInvExts.mk hc'IdsN3 hsim.rtOk hvarK hjpK hloopRelK hsim.postRel hsim.xpostRel
  exact hKRec n3 n4 kk hc.2 hbnK hkkRun hsimK hloop hkWp

private theorem lowerCodeWithExts_let_sound {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (henv : LEnvOk (m.stripExts exts) env)
    {Δ : HEnv} {Γ : Env}
    (hΓ : HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ Γ)
    (hret : HEnv.RetTyped (m.stripExts exts) Δ)
    (hexts : HEnv.ExtsOk exts Δ)
    (hbnEmpty : allowBigNat = false → env.bigNatLits = [])
    {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} {c : LCtx} {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hc : (LcCode.let_ x ty v k).inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hbn : BigNatLitsOk env.bigNatLits (.let_ x ty v k))
    (hst : selfTailJump? c (.let_ x ty v k) = none)
    (hrun : (lowerCodeWithExts exts env c (.let_ x ty v k)).run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk env.bigNatLits σ)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.let_ x ty v k) σ)
    (hKRec : ∀ (r : LArg) (nr nk : Nat) (ek : LExpr) {ρ' : Frontend.C0.VEnv} {J' : JEnv}
        {w : Word} {σ' : HState} {m' : Mem 64},
      k.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        ((c.bind x r ty).jps.map fun p => (p.1, p.2.2)) = true →
      BigNatLitsOk env.bigNatLits k →
      (lowerCodeWithExts exts env (c.bind x r ty) k).run nr = .ok (ek, nk) →
      HSimInvExts Δ env.bigNatLits rt R (c.bind x r ty) nr QH XH QT XT JH
        (ρH.set x ty w) ρ' J' →
      HInv rt σ' → OnceCellGlobalsOk env.bigNatLits σ' → (HState.mem rt σ' ⋆ R) m' →
      HWp Δ rt c.retTy JH (ρH.set x ty w) QH XH k σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCodeWithExts] at hrun
  dsimp only [LcCode.inFirstOrderExts] at hc
  rw [Bool.and_eq_true] at hc
  rw [hst] at hrun
  dsimp only at hrun
  dsimp only [HWp] at hwp
  obtain ⟨hndNames, hnoConst⟩ := fragExts_props hfrag
  have hlitsOk : (∀ b s, (b, s) ∈ env.bigNatLits → s < rtGlobalSlots) ∧
      (env.bigNatLits.map Prod.snd).Nodup ∧
      (∀ b s, env.bigNatLits.lookup b = some s → (b, s) ∈ env.bigNatLits) :=
    ⟨hbn.1, hbn.2.1, hbn.2.2.1⟩
  have hvalLits : ∀ natV, v = .lit (.nat natV) → ¬ (natV < 2 ^ 63) →
      ∃ slot, env.bigNatLits.lookup natV = some slot :=
    fun natV hv hbig => bigNatLitsOk_let_nat hbn hv hbig
  have hbnK : BigNatLitsOk env.bigNatLits k := bigNatLitsOk_let_k hbn
  have hkMono : ∀ r, LMMono (lowerCodeWithExts exts env (c.bind x r ty) k) :=
    fun r => lowerCodeWithExts_mono_of_fo hfrag henv k (c.bind x r ty) hc.2
  refine lowerValWithExts_sound_core hndNames hnoConst henv hΓ hret hexts hbnEmpty
    hlitsOk hvalLits hc.1 hrun hkMono hsim hinv honce hm hsim.xpostRel hwp ?_
  intro r ek ρ' J' nr nk w σ' m' hnr hek hrId hagr hJ hw hrEv hinv' honce' hm' hwpK
  have hsim' := (hsim.transfer hnr hagr hJ).bind_lcVar (x := x) hrId hw hrEv
  exact hKRec r nr nk ek hc.2 hbnK hek hsim' hinv' honce' hm' hwpK

private theorem lowerCodeWithExts_jmp_sound {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {j : Nat} {as : List LcArg} {c : LCtx} {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hc : (LcCode.jmp j as).inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hrun : (lowerCodeWithExts exts env c (.jmp j as)).run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk env.bigNatLits σ)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.jmp j as) σ) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCodeWithExts] at hrun
  dsimp only [LcCode.inFirstOrderExts] at hc
  dsimp only [HWp] at hwp
  cases hlu : List.lookup j c.jps with
  | none =>
    have hluMap := lookup_map_jps_none j c.jps hlu
    rw [hluMap] at hc
    cases hc
  | some p =>
    rcases p with ⟨lbl, ts⟩
    have hluMap := lookup_map_jps_some j lbl ts c.jps hlu
    rw [hluMap] at hc
    have hlenEq : as.length = ts.length := argsOkForTys_length hc
    have hneB : (as.length != ts.length) = false := by simp [hlenEq]
    rw [hlu] at hrun
    dsimp only at hrun
    rw [hneB, ite_eq_right Bool.false_ne_true] at hrun
    cases hevH : ρH.evalArgsOwn as with
    | none => rw [hevH] at hwp; cases hwp
    | some ws =>
      rw [hevH] at hwp
      dsimp only at hwp
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨las, n1, hmap, hpure⟩
      obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
      subst hpe1; subst hn1Eq
      obtain ⟨rfl, _, xs, hevL, hws⟩ :=
        mapM_argAt_tys_spec hc hevH hsim.idsOk hsim.varRel hmap
      obtain ⟨kL, hgetL, hkL⟩ := hsim.jpRel j lbl ts hlu
      exact wp_jump hgetL hevL (hkL ws σ hwp hinv honce xs hws mem hm)

private theorem lowerCodeWithExts_ret_sound {exts : List C0Extern} {env : LEnv}
    {Δ : HEnv} {Γ : Env} {a : LcArg} {c : LCtx} {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hrun : (lowerCodeWithExts exts env c (.ret a)).run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk env.bigNatLits σ)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.ret a) σ) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCodeWithExts] at hrun
  dsimp only [HWp] at hwp
  cases hevH : ρH.evalArgAt a c.retTy with
  | none => rw [hevH] at hwp; cases hwp
  | some w =>
    rw [hevH] at hwp
    dsimp only at hwp
    obtain ⟨la, htyEq, hargRun, hEvLa⟩ := hsim.varRel.evalArgAt hevH
    rw [lm_bind_run] at hrun
    rcases hrun with ⟨la', n1, hlaRun, hpure⟩
    rw [hargRun n] at hlaRun
    injection hlaRun with hlaPair
    have hlaEq : la' = la := (congrArg Prod.fst hlaPair).symm
    rw [hlaEq] at hpure
    obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
    subst hpe1; subst hn1Eq
    have hevArgs : evalArgs ρL [c.retTy.toTTy] [la] = some (htyEq ▸ w.snd, ()) := by
      dsimp only [evalArgs]; rw [hEvLa]
    exact wp_ret hevArgs (hsim.postRel w σ hwp htyEq mem hinv honce hm)

private theorem lowerCodeWithExts_unreach_sound {exts : List C0Extern} {env : LEnv}
    {Δ : HEnv} {Γ : Env} {c : LCtx} {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hrun : (lowerCodeWithExts exts env c .unreach).run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH .unreach σ) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCodeWithExts] at hrun
  dsimp only [HWp] at hwp
  obtain ⟨hpe1, hnEq⟩ := pure_run_eq hrun
  subst hpe1; subst hnEq
  have himm : LArg.eval ρL i64 (imm64 panicUnreachable) =
      some (BitVec.ofNat 64 panicUnreachable) :=
    LArg.eval_imm_self ρL i64 _
  have hevExit : evalArgs ρL [i64, i64] [c.rt, imm64 panicUnreachable] =
      some (rt, BitVec.ofNat 64 panicUnreachable, ()) := by
    dsimp only [evalArgs]; rw [hsim.rtOk, himm]
  exact wp_exit hevExit (hsim.xpostRel _ σ hwp mem hm)

private theorem lowerCodeWithExts_inc_sound {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (henv : LEnvOk (m.stripExts exts) env)
    {Δ : HEnv} {Γ : Env}
    {x cnt : Nat} {chk : Bool} {k : LcCode} {c : LCtx} {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hc : (LcCode.inc x cnt chk k).inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hbn : BigNatLitsOk env.bigNatLits (.inc x cnt chk k))
    (hrun : (lowerCodeWithExts exts env c (.inc x cnt chk k)).run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk env.bigNatLits σ)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.inc x cnt chk k) σ)
    (hKRec : ∀ (nr nk : Nat) (ek : LExpr) {ρ' : Frontend.C0.VEnv} {J' : JEnv}
        {σ' : HState} {m' : Mem 64},
      k.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (c.jps.map fun p => (p.1, p.2.2)) = true →
      BigNatLitsOk env.bigNatLits k →
      (lowerCodeWithExts exts env c k).run nr = .ok (ek, nk) →
      HSimInvExts Δ env.bigNatLits rt R c nr QH XH QT XT JH ρH ρ' J' →
      HInv rt σ' → OnceCellGlobalsOk env.bigNatLits σ' → (HState.mem rt σ' ⋆ R) m' →
      HWp Δ rt c.retTy JH ρH QH XH k σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCodeWithExts] at hrun
  dsimp only [LcCode.inFirstOrderExts] at hc
  dsimp only [HWp] at hwp
  cases hρ : ρH.getTypedBV64? x with
  | none => rw [hρ] at hwp; cases hwp
  | some p =>
    rcases p with ⟨ty, addr⟩
    obtain ⟨la, hlu, _, hEvLa⟩ := hsim.varRel.getTypedBV64? hρ
    have hlaId : argIdsBelow la n := ctxIdsBelow_lookup_var hsim.idsOk hlu
    rw [lm_bind_run] at hrun
    rcases hrun with ⟨⟨xa, xt⟩, n1, hvar, hrunInc⟩
    obtain ⟨hn1, hlu2⟩ := ctxVar_run_eq hvar
    subst n1
    rw [hlu] at hlu2
    injection hlu2 with hlap
    have rfl_xa : xa = la := (congrArg Prod.fst hlap).symm
    have rfl_xt : xt = ty := (congrArg Prod.snd hlap).symm
    subst rfl_xa; subst rfl_xt
    have hkMono : LMMono (lowerCodeWithExts exts env c k) :=
      lowerCodeWithExts_mono_of_fo hfrag henv k c hc
    refine emitInc_wp hrunInc hkMono hEvLa hlaId hinv hm ?_
    rw [hρ] at hwp
    dsimp only at hwp
    by_cases hskip : (!xt.needsRc || cnt == 0) = true
    · rw [ite_eq_left hskip]
      rw [ite_eq_left hskip] at hwp
      intro ek hek
      exact hKRec n n' ek hc hbn hek hsim hinv honce hm hwp
    · rw [ite_eq_right hskip]
      rw [ite_eq_right hskip] at hwp
      by_cases hbit : addr &&& 1#64 ≠ 0#64
      · rw [ite_eq_left hbit]
        rw [ite_eq_left hbit] at hwp
        rcases hwp with ⟨rfl, rfl, hwpK⟩
        refine ⟨rfl, rfl, fun ek ρ' J' nr nk hnr hek hagr hJ => ?_⟩
        have hsim' := HSimInvExts.transfer hsim hnr hagr hJ
        exact hKRec nr nk ek hc hbn hek hsim' hinv honce hm hwpK
      · rw [ite_eq_right hbit]
        rw [ite_eq_right hbit] at hwp
        rcases hwp with ⟨idx, hidx, haddr, hwf, _, hwpK⟩
        refine ⟨idx, hidx, haddr, hwf, fun ek ρ' J' nr nk m' hnr hek hagr hJ hinv' hm' => ?_⟩
        have hsim' := HSimInvExts.transfer hsim hnr hagr hJ
        have honce' := onceCellGlobalsOk_inc_set hidx (cnt := cnt) honce
        exact hKRec nr nk ek hc hbn hek hsim' hinv' honce' hm' hwpK

private theorem lowerCodeWithExts_dec_sound {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (henv : LEnvOk (m.stripExts exts) env)
    {Δ : HEnv} {Γ : Env}
    (hΓ : HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ Γ)
    {x cnt : Nat} {chk : Bool} {k : LcCode} {c : LCtx} {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hc : (LcCode.dec x cnt chk k).inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hbn : BigNatLitsOk env.bigNatLits (.dec x cnt chk k))
    (hrun : (lowerCodeWithExts exts env c (.dec x cnt chk k)).run n = .ok (e, n'))
    (hsim : HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (honce : OnceCellGlobalsOk env.bigNatLits σ)
    (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWp Δ rt c.retTy JH ρH QH XH (.dec x cnt chk k) σ)
    (hKRec : ∀ (nr nk : Nat) (ek : LExpr) {ρ' : Frontend.C0.VEnv} {J' : JEnv}
        {σ' : HState} {m' : Mem 64},
      k.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (c.jps.map fun p => (p.1, p.2.2)) = true →
      BigNatLitsOk env.bigNatLits k →
      (lowerCodeWithExts exts env c k).run nr = .ok (ek, nk) →
      HSimInvExts Δ env.bigNatLits rt R c nr QH XH QT XT JH ρH ρ' J' →
      HInv rt σ' → OnceCellGlobalsOk env.bigNatLits σ' → (HState.mem rt σ' ⋆ R) m' →
      HWp Δ rt c.retTy JH ρH QH XH k σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCodeWithExts] at hrun
  dsimp only [LcCode.inFirstOrderExts] at hc
  dsimp only [HWp] at hwp
  cases hρ : ρH.getTypedBV64? x with
  | none => rw [hρ] at hwp; cases hwp
  | some p =>
    rcases p with ⟨ty, addr⟩
    obtain ⟨la, hlu, _, hEvLa⟩ := hsim.varRel.getTypedBV64? hρ
    have hlaId : argIdsBelow la n := ctxIdsBelow_lookup_var hsim.idsOk hlu
    rw [lm_bind_run] at hrun
    rcases hrun with ⟨⟨xa, xt⟩, n1, hvar, hrunDec⟩
    obtain ⟨hn1, hlu2⟩ := ctxVar_run_eq hvar
    subst n1
    rw [hlu] at hlu2
    injection hlu2 with hlap
    have rfl_xa : xa = la := (congrArg Prod.fst hlap).symm
    have rfl_xt : xt = ty := (congrArg Prod.snd hlap).symm
    subst rfl_xa; subst rfl_xt
    have hkMono : LMMono (lowerCodeWithExts exts env c k) :=
      lowerCodeWithExts_mono_of_fo hfrag henv k c hc
    rw [hρ] at hwp
    dsimp only at hwp
    refine emitDec_wp_once hΓ.2.2 hkMono cnt n n' e ρL JL σ mem hrunDec hsim.rtOk hsim.idsOk.1
      hEvLa hlaId hinv honce hm hwp ?_
    intro ek ρ' J' nr nk σ' m' hnr hek hagr hJ hinv' honce' hm' hwpK
    have hsim' := HSimInvExts.transfer hsim hnr hagr hJ
    exact hKRec nr nk ek hc hbn hek hsim' hinv' honce' hm' hwpK

private theorem lowerCodeWithExts_sound_aux {m : LcModule} {exts : List C0Extern}
    {allowBigNat : Bool} {env : LEnv}
    (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (henv : LEnvOk (m.stripExts exts) env)
    {Δ : HEnv} {Γ : Env}
    (hΓ : HCallEnvOkExts exts env.bigNatLits (m.stripExts exts) Δ Γ)
    (hret : HEnv.RetTyped (m.stripExts exts) Δ)
    (hexts : HEnv.ExtsOk exts Δ)
    (hbnEmpty : allowBigNat = false → env.bigNatLits = []) :
    ∀ (code : LcCode) (c : LCtx) (n n' : Nat) (e : LExpr)
      {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
      {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
      {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64},
      code.inFirstOrderExts exts allowBigNat (m.stripExts exts).decls
        (c.jps.map fun p => (p.1, p.2.2)) = true →
      BigNatLitsOk env.bigNatLits code →
      (lowerCodeWithExts exts env c code).run n = .ok (e, n') →
      HSimInvExts Δ env.bigNatLits rt R c n QH XH QT XT JH ρH ρL JL →
      (∀ lbl, c.loop? = some lbl →
        ∃ d, (m.stripExts exts).decls.find? (·.name == c.fn) = some d ∧
          c.params = d.params.map (·.ty)) →
      HInv rt σ → OnceCellGlobalsOk env.bigNatLits σ → (HState.mem rt σ ⋆ R) mem →
      HWp Δ rt c.retTy JH ρH QH XH code σ →
      LExpr.wp Γ QT XT e ρL JL mem
  | .let_ x ty v k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hbn, hrun, hsim, hloop, hinv, honce, hm, hwp => by
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      dsimp only [lowerCodeWithExts] at hrun
      dsimp only [LcCode.inFirstOrderExts] at hc
      rw [Bool.and_eq_true] at hc
      rw [hst] at hrun
      dsimp only at hrun
      exact lowerCodeWithExts_selfTail_sound hc.1 hst hrun hsim hloop hinv honce hm hwp
    | none =>
      exact lowerCodeWithExts_let_sound hfrag henv hΓ hret hexts hbnEmpty hc hbn hst hrun
        hsim hinv honce hm hwp
        (fun r nr nk ek _ _ _ _ _ hcK hbnK hek hsim' hinv' honce' hm' hwpK =>
          lowerCodeWithExts_sound_aux hfrag henv hΓ hret hexts hbnEmpty k (c.bind x r ty)
            nr nk ek hcK hbnK hek hsim' hloop hinv' honce' hm' hwpK)
  | .jp j ps body k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hbn, hrun, hsim, hloop, hinv, honce, hm, hwp => by
    exact lowerCodeWithExts_jp_sound hfrag henv hc hbn hrun hsim hloop hwp
      (fun cB nB nB' eB _ _ _ _ _ _ _ hcB hbnB hrB hsimB hlB hinvB honceB hmB hwpB =>
        lowerCodeWithExts_sound_aux hfrag henv hΓ hret hexts hbnEmpty body cB nB nB' eB
          hcB hbnB hrB hsimB hlB hinvB honceB hmB hwpB)
      (fun nK nK' eK _ _ hcK hbnK hrK hsimK hlK hwpK =>
        lowerCodeWithExts_sound_aux hfrag henv hΓ hret hexts hbnEmpty k
          { c with jps := (j, n, ps.map (·.ty)) :: c.jps } nK nK' eK
          hcK hbnK hrK hsimK hlK hinv honce hm hwpK)
  | .jmp j as, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, _, hrun, hsim, _, hinv, honce, hm, hwp => by
    exact lowerCodeWithExts_jmp_sound hc hrun hsim hinv honce hm hwp
  | .cases x alts, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hbn, hrun, hsim, hloop, hinv, honce, hm, hwp => by
    dsimp only [lowerCodeWithExts] at hrun
    dsimp only [LcCode.inFirstOrderExts] at hc
    refine lowerCasesWithExts_sound hfrag henv hc hrun hsim hm hwp (fun p hp nr nr' ek ρ' J'
        _ _ _ hek hsim' hwpP => ?_)
    have hlt : sizeOf p.2 < sizeOf (LcCode.cases x alts) := sizeOf_snd_lt_of_mem_cases hp
    have hpFo := (inFirstOrderExts_of_mem_alts hc p hp).2
    exact lowerCodeWithExts_sound_aux hfrag henv hΓ hret hexts hbnEmpty p.2 c nr nr' ek
      hpFo (bigNatLitsOk_cases_mem hbn hp) hek hsim' hloop hinv honce hm hwpP
  | .ret a, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      _, _, hrun, hsim, _, hinv, honce, hm, hwp => by
    exact lowerCodeWithExts_ret_sound hrun hsim hinv honce hm hwp
  | .unreach, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      _, _, hrun, hsim, _, _, _, hm, hwp => by
    exact lowerCodeWithExts_unreach_sound hrun hsim hm hwp
  | .inc x cnt chk k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hbn, hrun, hsim, hloop, hinv, honce, hm, hwp => by
    exact lowerCodeWithExts_inc_sound hfrag henv hc hbn hrun hsim hinv honce hm hwp
      (fun nr nk ek _ _ _ _ hcK hbnK hek hsim' hinv' honce' hm' hwpK =>
        lowerCodeWithExts_sound_aux hfrag henv hΓ hret hexts hbnEmpty k c nr nk ek
          hcK hbnK hek hsim' hloop hinv' honce' hm' hwpK)
  | .dec x cnt chk k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hbn, hrun, hsim, hloop, hinv, honce, hm, hwp => by
    exact lowerCodeWithExts_dec_sound hfrag henv hΓ hc hbn hrun hsim hinv honce hm hwp
      (fun nr nk ek _ _ _ _ hcK hbnK hek hsim' hinv' honce' hm' hwpK =>
        lowerCodeWithExts_sound_aux hfrag henv hΓ hret hexts hbnEmpty k c nr nk ek
          hcK hbnK hek hsim' hloop hinv' honce' hm' hwpK)
  | .oset _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc,
      _, _, _, _, _, _, _, _ => by cases hc
  | .uset _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc,
      _, _, _, _, _, _, _, _ => by cases hc
  | .sset _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc,
      _, _, _, _, _, _, _, _ => by cases hc
  | .setTag _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc,
      _, _, _, _, _, _, _, _ => by cases hc
  | .del _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc,
      _, _, _, _, _, _, _, _ => by cases hc
termination_by code => sizeOf code
decreasing_by
  all_goals first
    | (simp only [LcCode.let_.sizeOf_spec]; omega)
    | (simp only [LcCode.jp.sizeOf_spec]; omega)
    | (simp only [LcCode.inc.sizeOf_spec]; omega)
    | (simp only [LcCode.dec.sizeOf_spec]; omega)
    | exact hlt

/-- Full body simulation theorem for generalized first-order `LeanLCNF` modules with
`C0Extern` dispatch and big-`Nat` (`≥ 2^63`) once-cell literals. -/
theorem lowerCodeWithExts_sound {m : LcModule} {exts : List C0Extern} {allowBigNat : Bool}
    {env : LEnv} (hfrag : m.inFirstOrderFragmentExts exts allowBigNat = true)
    (henv : LEnvOk (m.stripExts exts) env) :
    HCodeSimExts m exts allowBigNat env := by
  intro Δ Γ rt R c n n' code e QH XH QT XT JH ρH ρL JL σ mem
    hΓ hret hexts hbnEmpty hc hbn hrun hsim hloop hinv honce hm hwp
  exact lowerCodeWithExts_sound_aux hfrag henv hΓ hret hexts hbnEmpty code c n n' e
    hc hbn hrun hsim hloop hinv honce hm hwp

/-- Full body simulation theorem for Phase-1 first-order `LeanLCNF` modules, derived from
`lowerCodeWithExts_sound` at `exts = []`, `allowBigNat = false`. -/
theorem lowerCode_sound {m : LcModule} (hfrag : m.inFirstOrderFragment = true) :
    HCodeSim m (firstOrderLEnv m) := by
  intro Δ Γ rt R c n n' code e QH XH QT XT JH ρH ρL JL σ mem
    hΓ hret hc hrun hsim hloop hinv hm hwp
  have hfragExts : m.inFirstOrderFragmentExts [] false = true := by
    simpa [LcModule.inFirstOrderFragmentExts_nil_false] using hfrag
  have henv : LEnvOk (m.stripExts []) (firstOrderLEnv m) := by
    simpa [LcModule.stripExts_nil] using firstOrderLEnv_ok hfrag
  have hcExts : code.inFirstOrderExts [] false (m.stripExts []).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true := by
    simpa [LcModule.stripExts_nil, LcCode.inFirstOrderExts_nil_false] using hc
  have hbn : BigNatLitsOk (firstOrderLEnv m).bigNatLits code := by
    refine ⟨fun _ _ h => False.elim (List.not_mem_nil h), List.nodup_nil,
      fun _ _ h => by simp [firstOrderLEnv] at h, fun n hn => ?_⟩
    rw [code_lits_exts_false_nat_empty code hcExts] at hn
    cases hn
  exact lowerCodeWithExts_sound hfragExts henv Δ Γ rt R c n n' code e QH XH QT XT JH ρH ρL JL
    σ mem (by simpa [LcModule.stripExts_nil, firstOrderLEnv] using
      (HCallEnvOkExts_iff_nil m Δ Γ).mpr hΓ)
    (by simpa [LcModule.stripExts_nil] using hret) (HEnv.ExtsOk_nil Δ)
    (fun _ => rfl) hcExts hbn (by rw [lowerCodeWithExts_nil]; exact hrun)
    hsim.toExts (by simpa [LcModule.stripExts_nil] using hloop)
    hinv (OnceCellGlobalsOk_nil σ) hm hwp

end LeanQbe.T.LeanLCNF.Sem
