module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound2b
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.LeanLCNF.Sem.SpecNormEnv

/-!
# Tier-H `UIntN.repr`, `Char.*`, `Int64.*`, and `Int.*` Soundness (`LowerSound2e`)

Stage-2 lowering simulation proofs for scalar / bignum external primitives:
1. `UIntN.repr` (`uintPrimRepr_wp`) via `uintToNat_wp` + `natReprFast_rtCall1_wp`.
2. `Char.*` (`charPrim_sound`: `ofNat`, `ofNatAux`, `utf8Size`).
3. `Int64.*` (`int64Prim_sound`: `ofNat`, `toInt`, wrapping arithmetic & comparisons).
4. `Int.*` (`intPrim_sound`: fast tagged-int `ofNat`/`natAbs`/`add`/`sub`/cmp paths +
   `lcnf_int_op` slow paths across conversions, arithmetic, division, and comparisons).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full Runtime.Proofs.Lib
open LeanQbe.T.Frontend.C0
open Std.ExtHashMap

private theorem evalRtArg_of_eval_i64 {ρ : Frontend.C0.VEnv} {a : LArg} {v : BitVec 64}
    (h : LArg.eval ρ i64 a = some v) : EvalRtArg ρ a v := by
  refine ⟨64, v, ?_, h, (BitVec.setWidth_eq v).symm⟩
  cases a with
  | var _ ty =>
    dsimp only [LArg.eval] at h
    split at h
    · next ht => subst ht; rfl
    · cases h
  | imm ty _ =>
    dsimp only [LArg.eval] at h
    split at h
    · next ht => subst ht; rfl
    · cases h

private theorem argIdsBelow_list2 {a0 a1 : LArg} {n : Nat}
    (h0 : argIdsBelow a0 n) (h1 : argIdsBelow a1 n) :
    ∀ a ∈ [a0, a1], argIdsBelow a n := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> assumption

private theorem argIdsBelow_list3 {a0 a1 a2 : LArg} {n : Nat}
    (h0 : argIdsBelow a0 n) (h1 : argIdsBelow a1 n) (h2 : argIdsBelow a2 n) :
    ∀ a ∈ [a0, a1, a2], argIdsBelow a n := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

/-! ## 1. `UIntN.repr` Simulation (`uintPrimRepr_wp`) -/

theorem uintPrimRepr_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg aArg : LArg} {w : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {wa : Word} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (uintPrim rtArg w "repr" [aArg] k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (haId : argIdsBelow aArg n) (haW : EvalWordArg ρ aArg wa)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hwp : HUintPrimWp rt w "toNat" [wa]
      (fun nw σ1 => match nw.toBV64? with | some n => HNatReprFastWp n K X σ1 | none => False) σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold HUintPrimWp at hwp
  simp only [uintPure?] at hwp
  unfold uintPrim at hrun
  refine uintToNat_wp hΓ hrun (fun _ => rtCall1_mono hkMono) hrt hnrt haId haW hinv hm hwp ?_
  intro nArg ek1 ρ1 J1 nr1 nk1 vr σ1 m1 hnr1 hek1 hnId hagr1 hJagr1 hnEv hinv1 hm1 hK1
  have hrt1 : LArg.eval ρ1 i64 rtArg = some rt := (hagr1.eval hnrt).trans hrt
  have hK1' : HNatReprFastWp vr K X σ1 := by simpa [Word.i64, Word.toBV64?] using hK1
  refine natReprFast_rtCall1_wp hΓ hek1 hrt1 (argIdsBelow_mono hnr1 hnrt) hnId
    (evalRtArg_of_eval_i64 hnEv) hinv1 hm1 hX hK1' ?_
  intro r ek2 ρ2 nr2 res σ2 m2 hnr2 hek2 hrId hagr2 hrEv hinv2 hm2 hK2
  exact hk r ek2 ρ2 J1 nr2 nk1 64 res σ2 m2 (Nat.le_trans hnr1 hnr2) hek2 hrId
    ((hagr2.mono hnr1).trans hagr1) hJagr1 hrEv hinv2 hm2 hK2

/-! ## 2. `Char.*` Primitives (`charPrim_sound`) -/

private theorem charOp_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg aArg : LArg} {op rw : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt a : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ) (hop : op = 0 ∨ op = 1)
    (hrun : (rtCall1 rtArg "lcnf_char_op" [imm64 op, aArg] rw k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (haId : argIdsBelow aArg n) (haEv : EvalRtArg ρ aArg a)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : K ⟨.bits rw, (charOpVal (BitVec.ofNat 64 op) a).setWidth rw⟩ σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' (.bits rw) r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, res⟩ σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  have hopCond : BitVec.ofNat 64 op = 0#64 ∨ BitVec.ofNat 64 op = 1#64 := by
    rcases hop with rfl | rfl <;> simp
  let P : Post [i64] := fun (res, ()) m' =>
    m' = mem ∧ res = charOpVal (BitVec.ofNat 64 op) a
  have hspec : lcnfCharOpSpec (rt, BitVec.ofNat 64 op, a, ()) mem P (fun _ _ _ _ => False) := by
    dsimp only [lcnfCharOpSpec]
    rw [ite_eq_left hopCond]
    exact ⟨rfl, rfl⟩
  have hsig : ("lcnf_char_op", [i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt
    (argIdsBelow_list2 (argIdsBelow_imm _ _ _) haId)
    (evalRtArgs_cons (evalRtArg_imm64 ρ op) (evalRtArgs_cons haEv (evalRtArgs_nil ρ)))
    (hΓ.rt hsig (Runtime.Spec.Strings.has_lcnf_char_op rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) ?_
  intro ret m' ⟨hmEq, hretEq⟩ r ek ρ' nr hnr hek hr hagr hrEv
  rw [hmEq]
  rw [hretEq] at hrEv
  exact hk r ek ρ' nr ((charOpVal (BitVec.ofNat 64 op) a).setWidth rw) σ mem hnr hek hr hagr hrEv
    hinv hm hpre

theorem charPrim_sound {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {op : String} {args : List LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {ws : List Word} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (charPrim rtArg op args k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hargsIds : ∀ a ∈ args, argIdsBelow a n) (hargsEv : EvalWordArgs ρ args ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HCharPrimWp rt op ws K σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold HCharPrimWp at hwp
  by_cases h1 : op = "ofNat"
  · subst h1
    rcases ws with _ | ⟨wn, _ | _⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨nArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have hnId := hargsIds nArg List.mem_cons_self
    have hnW := hargsEv.2 (nArg, wn) List.mem_cons_self
    cases hwn : wn.toBV64? with
    | none => simp [hwn] at hwp
    | some nv =>
      simp only [hwn] at hwp
      unfold charPrim at hrun
      exact charOp_rtCall1_wp hΓ (Or.inl rfl) hrun hrt hnrt hnId (hnW.toRtArgBV64 hwn)
        hinv hm hwp fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
        hk r ek ρ' J nr n' 32 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv
          hinv' hm' hK
  by_cases h2 : op = "ofNatAux"
  · subst h2
    rcases ws with _ | ⟨wn, _ | ⟨w1, _ | _⟩⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨nArg, _ | ⟨a1, _ | _⟩⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have hnId := hargsIds nArg List.mem_cons_self
    have hnW := hargsEv.2 (nArg, wn) List.mem_cons_self
    unfold charPrim uintPrim at hrun
    refine uintOfNat_wp hΓ hrun (fun _ => convW_mono hkMono) hrt hnrt hnId hnW hinv hm hwp ?_
    intro r1 ek1 ρ1 J1 nr1 nk1 vr1 σ1 m1 hnr1 hek1 hr1Id hagr1 hJ1 hr1Ev hinv1 hm1 hK1
    have hK1' : K ⟨.bits 32, vr1.setWidth 32⟩ σ1 := by
      simpa [Word.i64, Word.toWidth] using hK1
    refine convW_wp hek1 hr1Ev hr1Id ?_
    intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2Id hagr2 hr2Ev
    exact hk r2 ek2 ρ2 J1 nr2 nk1 32 (vr1.setWidth 32) σ1 m1 (Nat.le_trans hnr1 hnr2) hek2 hr2Id
      ((hagr2.mono hnr1).trans hagr1) hJ1 hr2Ev hinv1 hm1 hK1'
  by_cases h3 : op = "utf8Size"
  · subst h3
    rcases ws with _ | ⟨wc, _ | _⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨cArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have hcId := hargsIds cArg List.mem_cons_self
    have hcW := hargsEv.2 (cArg, wc) List.mem_cons_self
    cases hwc : wc.toBits? 32 with
    | none => simp [hwc] at hwp
    | some cv =>
      simp only [hwc] at hwp
      have hcRt : EvalRtArg ρ cArg (cv.setWidth 64) := by
        have hz := hcW.toRtArg
        have : wc.zext64 = cv.setWidth 64 := by
          rcases wc with ⟨wt, wv⟩
          cases wt with
          | bits bw =>
            dsimp [Word.toBits?] at hwc
            split at hwc
            · next heq => subst heq; injection hwc with hv; subst hv; rfl
            · cases hwc
          | bool | float _ | pair _ _ => simp [Word.toBits?] at hwc
        rw [← this]; exact hz
      unfold charPrim at hrun
      exact charOp_rtCall1_wp hΓ (Or.inr rfl) hrun hrt hnrt hcId hcRt hinv hm
        (by simpa [Word.i64, BitVec.setWidth_eq] using hwp)
        fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
        hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv
          hinv' hm' hK
  simp [h1, h2, h3] at hwp

/-! ## 3. Shared `lcnf_int_op` Bridges and `Int64.*` / `Int.*` Soundness -/

private theorem int_conv_post_lift {rt scr : BitVec 64} {resW : Nat}
    {st : RtC0State} {R : Mem 64 → Prop} {K : HPost}
    {P4 : BitVec 64 → List LcnfObj → Prop} {P5 : List LcnfObj → Prop}
    (hk : ∀ res st' scrLimbs' objs',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      P4 res objs' → P5 objs' →
      K ⟨.bits resW, res.setWidth resW⟩ { st := st', objs := objs', scr := scr, scrLimbs
        := scrLimbs' }) :
    ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      P4 res objs' → P5 objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' →
      ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K ⟨.bits resW, res.setWidth resW⟩ σ' := by
  intro res st' scr' objs' m' hpm hrem hwf' hrep hmem hm'
  let σ' : HState := { st := st', objs := objs', scr := scr, scrLimbs := scr' }
  have hm'' : (σ'.mem rt ⋆ R) m' := by rw [hstate_mem_unfold]; exact hm'
  exact ⟨σ', hwf', hm'', hk res st' scr' objs' hpm hrem hwf' hrep hmem⟩

private theorem lcnf_int_conv_1_spec {rt a : BitVec 64} {resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hinv : HInv rt σ)
    (hm : (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
      array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) mem)
    (hpre : HIntConvWp rt 1 a resW K σ) :
    lcnfIntConvSpec (rt, 1#64, a, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [show (1#64 : BitVec 64).toNat = 1 by decide]
  unfold HIntConvWp at hpre
  simp only [ite_true] at hpre ⊢
  rcases hpre with ⟨aVal, ha, hc, hk⟩
  exact ⟨aVal, ha, hc, by with_reducible exact int_conv_post_lift hk⟩

private theorem lcnf_int_conv_2_spec {rt a : BitVec 64} {resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hinv : HInv rt σ)
    (hm : (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
      array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) mem)
    (hpre : HIntConvWp rt 2 a resW K σ) :
    lcnfIntConvSpec (rt, 2#64, a, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [show (2#64 : BitVec 64).toNat = 2 by decide]
  unfold HIntConvWp at hpre
  simp only [show (2 = 1) = False by decide, show (2 = 13) = False by decide,
    show (2 = 16) = False by decide, ite_false, ite_true] at hpre ⊢
  rcases hpre with ⟨aVal, ha, htn, hbig, hsm, hk⟩
  exact ⟨aVal, ha, htn, hbig, hsm, by with_reducible exact int_conv_post_lift hk⟩

private theorem lcnf_int_conv_3_spec {rt a : BitVec 64} {resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hinv : HInv rt σ)
    (hm : (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
      array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) mem)
    (hpre : HIntConvWp rt 3 a resW K σ) :
    lcnfIntConvSpec (rt, 3#64, a, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [show (3#64 : BitVec 64).toNat = 3 by decide]
  unfold HIntConvWp at hpre
  simp only [show (3 = 1) = False by decide, show (3 = 13) = False by decide,
    show (3 = 16) = False by decide, show (3 = 2) = False by decide, ite_false, ite_true]
    at hpre ⊢
  rcases hpre with ⟨z, hz, hnz, hk⟩
  refine ⟨z, hz, hnz, fun res st' scr' objs' m' hpm hrem hwf' hrep hmem hm' => ?_⟩
  let σ' : HState := { st := st', objs := objs', scr := σ.scr, scrLimbs := scr' }
  have hm'' : (σ'.mem rt ⋆ R) m' := by rw [hstate_mem_unfold]; exact hm'
  exact ⟨σ', hwf', hm'', by with_reducible exact hk res st' scr' objs' hpm hrem hwf' hrep hmem⟩

private theorem lcnf_int_conv_9_spec {rt a : BitVec 64} {resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hinv : HInv rt σ)
    (hm : (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
      array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) mem)
    (hpre : HIntConvWp rt 9 a resW K σ) :
    lcnfIntConvSpec (rt, 9#64, a, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [show (9#64 : BitVec 64).toNat = 9 by decide]
  unfold HIntConvWp at hpre
  simp only [show (9 = 1) = False by decide, show (9 = 13) = False by decide,
    show (9 = 16) = False by decide, show (9 = 2) = False by decide,
    show (9 = 3) = False by decide, ite_false, ite_true] at hpre ⊢
  rcases hpre with ⟨z, hz, hnz, hk⟩
  refine ⟨z, hz, hnz, fun res st' scr' objs' m' hpm hrem hwf' hrep hmem hm' => ?_⟩
  let σ' : HState := { st := st', objs := objs', scr := σ.scr, scrLimbs := scr' }
  have hm'' : (σ'.mem rt ⋆ R) m' := by rw [hstate_mem_unfold]; exact hm'
  exact ⟨σ', hwf', hm'', by with_reducible exact hk res st' scr' objs' hpm hrem hwf' hrep hmem⟩

private theorem lcnf_int_conv_13_spec {rt a : BitVec 64} {resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hinv : HInv rt σ)
    (hm : (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
      array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) mem)
    (hpre : HIntConvWp rt 13 a resW K σ) :
    lcnfIntConvSpec (rt, 13#64, a, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [show (13#64 : BitVec 64).toNat = 13 by decide]
  unfold HIntConvWp at hpre
  simp only [show (13 = 1) = False by decide, ite_false, ite_true] at hpre ⊢
  rcases hpre with ⟨hc, hk⟩
  refine ⟨hc, fun res st' scr' objs' m' hpm hrem hwf' hrep hmem hm' => ?_⟩
  let σ' : HState := { st := st', objs := objs', scr := σ.scr, scrLimbs := scr' }
  have hm'' : (σ'.mem rt ⋆ R) m' := by rw [hstate_mem_unfold]; exact hm'
  exact ⟨σ', hwf', hm'', by with_reducible exact hk res st' scr' objs' hpm hrem hwf' hrep hmem⟩

private theorem lcnf_int_conv_16_spec {rt a : BitVec 64} {resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hinv : HInv rt σ)
    (hm : (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
      array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) mem)
    (hpre : HIntConvWp rt 16 a resW K σ) :
    lcnfIntConvSpec (rt, 16#64, a, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [show (16#64 : BitVec 64).toNat = 16 by decide]
  unfold HIntConvWp at hpre
  simp only [show (16 = 1) = False by decide, show (16 = 13) = False by decide,
    ite_false, ite_true] at hpre ⊢
  rcases hpre with ⟨z, hz, hk⟩
  refine ⟨z, hz, fun m' hm' => ?_⟩
  have hm'' : (σ.mem rt ⋆ R) m' := by rw [hstate_mem_unfold]; exact hm'
  exact ⟨σ, hinv, hm'', hk⟩

private theorem lcnf_int_conv_op_spec {rt a : BitVec 64} {code resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hcode : code ∈ [1, 2, 3, 9, 13, 16])
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : HIntConvWp rt code a resW K σ) :
    lcnfIntOpSpec (rt, BitVec.ofNat 64 code, a, 1#64, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  have hlt : code < 2 ^ 64 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcode
    rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have htoNat : (BitVec.ofNat 64 code).toNat = code := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hstate_mem_unfold] at hm
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [htoNat, ite_eq_left hcode]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcode
  rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcnf_int_conv_1_spec hinv hm hpre
  · exact lcnf_int_conv_2_spec hinv hm hpre
  · exact lcnf_int_conv_3_spec hinv hm hpre
  · exact lcnf_int_conv_9_spec hinv hm hpre
  · exact lcnf_int_conv_13_spec hinv hm hpre
  · exact lcnf_int_conv_16_spec hinv hm hpre

private theorem lcnf_int_addsubcmp_spec {rt a b : BitVec 64} {code resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : HIntAddSubCmpWp rt code a b resW K σ) :
    lcnfIntOpSpec (rt, BitVec.ofNat 64 code, a, b, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  rcases hpre with ⟨aVal, bVal, ha, hb, hscr, hmem, hlin, hk⟩
  have hlt : code < 2 ^ 64 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
  have htoNat : (BitVec.ofNat 64 code).toNat = code := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hnotConv : ¬ (code ∈ [1, 2, 3, 9, 13, 16]) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hstate_mem_unfold] at hm
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [htoNat, ite_eq_right hnotConv, ite_eq_left hmem]
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, aVal, bVal, R, hinv, ha, hb, hscr, ?_, ?_, hm, ?_⟩
  · rw [htoNat]; exact hmem
  · rw [htoNat]; exact hlin
  · intro res st' scr' objs' m' hpm hrem hwf' hpost hm'
    rw [htoNat] at hpost
    let σ' : HState := { st := st', objs := objs', scr := σ.scr, scrLimbs := scr' }
    have hm'' : (σ'.mem rt ⋆ R) m' := by rw [hstate_mem_unfold]; exact hm'
    exact ⟨σ', hwf', hm'', hk res st' scr' objs' hpm hrem hwf' hpost⟩

private theorem lcnf_int_muldiv_spec {rt a b : BitVec 64} {code resW : Nat}
    {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64} {K : HPost}
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : HIntMulDivWp rt code a b resW K σ) :
    lcnfIntOpSpec (rt, BitVec.ofNat 64 code, a, b, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) := by
  rcases hpre with ⟨aVal, bVal, ha, hb, hmem, hscr, htn, hcan, hk⟩
  have hlt : code < 2 ^ 64 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
  have htoNat : (BitVec.ofNat 64 code).toNat = code := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hnot1 : ¬ (code ∈ [1, 2, 3, 9, 13, 16]) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
  have hnot2 : ¬ (code ∈ [4, 5, 10, 11, 12]) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hstate_mem_unfold] at hm
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, R, hinv, hm, ?_⟩
  rw [htoNat, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hmem]
  refine ⟨σ.st, σ.scr, σ.scrLimbs, σ.objs, aVal, bVal, R, hinv, ha, hb, ?_, hscr, ?_, ?_, hm, ?_⟩
  · rw [htoNat]; exact hmem
  · rw [htoNat]; exact htn
  · rw [htoNat]; exact hcan
  · intro res st' scr' objs' m' hpm hrem hwf' hres hsub hm'
    rw [htoNat] at hres
    let σ' : HState := { st := st', objs := objs', scr := σ.scr, scrLimbs := scr' }
    have hm'' : (σ'.mem rt ⋆ R) m' := by rw [hstate_mem_unfold]; exact hm'
    exact ⟨σ', hwf', hm'', hk res st' scr' objs' hpm hrem hwf' hres hsub⟩

private theorem intCall_call1_conv_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg opArg aArg bArg : LArg} {resW : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt op va vb : BitVec 64}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (call1 "lcnf_int_op" [i64, i64, i64, i64] i64 [rtArg, opArg, aArg, bArg]
      fun r => convW 64 resW r k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hop : LArg.eval ρ i64 opArg = some op)
    (ha : LArg.eval ρ i64 aArg = some va) (hb : LArg.eval ρ i64 bArg = some vb)
    (hspec : lcnfIntOpSpec (rt, op, va, vb, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False))
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (vr : BitVec resW) (σ' : HState) (m' : Mem 64),
      n + 1 ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' (.bits resW) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits resW, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  have hsig : ("lcnf_int_op", [i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine call1_wp hrun (evalArgs_cons hrt (evalArgs_cons hop
    (evalArgs_cons ha (evalArgs_cons hb (evalArgs_nil ρ)))))
    (hΓ.rt hsig (lcnfIntOpSpec_le_rtC0CoreEnv hspec)) (fun _ _ _ _ hf => False.elim hf) ?_
  intro r1 ek1 hek1 hr1 res m' ⟨σ', hinv', hm', hK⟩ hagr1 hr1Ev
  refine convW_wp hek1 hr1Ev hr1 ?_
  intro r2 ek2 ρ2 nr2 hnr2 hek2 hr2 hagr2 hr2Ev
  exact hk r2 ek2 ρ2 nr2 (res.setWidth resW) σ' m' (by omega) hek2 hr2
    ((hagr2.mono (Nat.le_succ n)).trans hagr1) hr2Ev hinv' hm' hK

private theorem intCall_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg opArg aArg bArg : LArg} {resW : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt op va vb : BitVec 64}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_int_op" [opArg, aArg, bArg] resW k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hids : ∀ a ∈ [opArg, aArg, bArg], argIdsBelow a n)
    (hevs : EvalRtArgs ρ [opArg, aArg, bArg] [op, va, vb])
    (hspec : lcnfIntOpSpec (rt, op, va, vb, ()) mem
      (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
        K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False))
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec resW) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' (.bits resW) r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits resW, res⟩ σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  have hsig : ("lcnf_int_op", [i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt hids hevs (hΓ.rt hsig (lcnfIntOpSpec_le_rtC0CoreEnv hspec))
    (fun _ _ _ _ hf => False.elim hf) ?_
  intro ret m' ⟨σ', hinv', hm', hK⟩ r ek ρ' nr hnr hek hr hagr hrEv
  exact hk r ek ρ' nr (ret.setWidth resW) σ' m' hnr hek hr hagr hrEv hinv' hm' hK

private theorem tagBinInt_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg aArg bArg : LArg} {code resW : Nat}
    {fast : LM LExpr → (LArg → LExpr) → LM LExpr} {k : LArg → LM LExpr}
    {n n' : Nat} {e : LExpr} {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64}
    {rt va vb : BitVec 64} {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (tagBin rtArg "lcnf_int_op" code resW aArg bArg fast k).run n = .ok (e, n'))
    (hfastMono : ∀ slow j, LMMono slow → LMMono (fast slow j))
    (hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (ha : LArg.eval ρ i64 aArg = some va) (hna : argIdsBelow aArg n)
    (hb : LArg.eval ρ i64 bArg = some vb) (hnb : argIdsBelow bArg n)
    (hslow : (((va &&& vb) &&& 1#64) = 0#64) →
      lcnfIntOpSpec (rt, BitVec.ofNat 64 code, va, vb, ()) mem
        (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
          K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False))
    (hfast : ((va &&& vb) &&& 1#64) ≠ 0#64 →
      ∀ (j : LArg → LExpr) (body : LExpr) (n2 n3 : Nat) (J' : JEnv)
        (ρ2 : Frontend.C0.VEnv) (slow : LM LExpr),
        n + 5 ≤ n2 →
        slow = call1 "lcnf_int_op" [i64, i64, i64, i64] i64
          [rtArg, imm64 code, aArg, bArg] (fun r => convW 64 resW r fun r' => pure (j r')) →
        (fast slow j).run n2 = .ok (body, n3) →
        VEnvAgreeBelow n ρ2 ρ →
        LArg.eval ρ2 i64 aArg = some va → LArg.eval ρ2 i64 bArg = some vb →
        argIdsBelow aArg n2 → argIdsBelow bArg n2 →
        (∀ (nS nSEnd : Nat) (eS : LExpr) (ρS : Frontend.C0.VEnv) (J_S : JEnv),
          n ≤ nS → slow.run nS = .ok (eS, nSEnd) →
          VEnvAgreeBelow n ρS ρ → JEnvAgreeBelow (n + 4) J_S J' →
          lcnfIntOpSpec (rt, BitVec.ofNat 64 code, va, vb, ()) mem
            (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
              K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) →
          LExpr.wp Γ QT XT eS ρS J_S mem) →
        (∀ (J_cur : JEnv) (a : LArg) (ρ_j : Frontend.C0.VEnv) (m_j : Mem 64)
            (v : BitVec resW) (σ' : HState),
          JEnvAgreeBelow (n + 4) J_cur J' →
          LArg.eval ρ_j (.bits resW) a = some v →
          HInv rt σ' → (σ'.mem rt ⋆ R) m_j → K ⟨.bits resW, v⟩ σ' →
          LExpr.wp Γ QT XT (j a) ρ_j J_cur m_j) →
        LExpr.wp Γ QT XT body ρ2 J' mem)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk : Nat)
        (vr : BitVec resW) (σ' : HState) (m' : Mem 64),
      n + 5 ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits resW) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits resW, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold tagBin at hrun
  refine and64_wp hrun ha hb ?_
  intro abArg ek1 ρ1 hek1 _ hagr1 habEv
  refine isScalarObj_wp hek1 habEv ?_
  intro bothArg ek2 ρ2 hek2 _ hagr2 hbothEv
  let Inv : Val (.bits resW) → Mem 64 → Prop := fun v m1 =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m1 ∧ K ⟨.bits resW, v⟩ σ'
  refine withJoin1_wp (Inv := Inv) hek2 (hkMono _) ?_ ?_
  · intro r blk n2 J' hblk hr hJagr v m1 ⟨σ', hinv', hm', hK⟩ hagr rEv
    exact hk r blk _ J' (n + 5) n2 v σ' m1 (Nat.le_refl _) hblk hr
      ((hagr.mono (by omega : n ≤ n + 3)).trans ((hagr2.mono (by omega : n ≤ n + 1)).trans hagr1))
      (hJagr.mono (by omega : n ≤ n + 3)) rEv hinv' hm' hK
  · intro j body n2 J' hn2 hbody _ hjok
    rw [lm_bind_run] at hbody
    rcases hbody with ⟨fastE, n3, hfastE, hrest⟩
    rw [lm_bind_run] at hrest
    rcases hrest with ⟨slowE, n4, hslowE, hpure⟩
    rw [lm_pure_run] at hpure
    injection hpure with hpr
    have hbod : LExpr.jnz bothArg fastE slowE = body := congrArg Prod.fst hpr
    have hn4 : n4 = n' := congrArg Prod.snd hpr
    subst hbod; subst hn4
    have hslowMono : LMMono (call1 "lcnf_int_op" [i64, i64, i64, i64] i64
        [rtArg, imm64 code, aArg, bArg] fun r => convW 64 resW r fun r' => pure (j r')) :=
      call1_mono fun _ => convW_mono fun _ => pure_mono _
    have hn23 : n2 ≤ n3 := hfastMono _ j hslowMono n2 fastE n3 hfastE
    have hagr20 : VEnvAgreeBelow n ρ2 ρ := (hagr2.mono (by omega : n ≤ n + 1)).trans hagr1
    have hslowRun : ∀ (nS nSEnd : Nat) (eS : LExpr) (ρS : Frontend.C0.VEnv) (J_S : JEnv),
        n ≤ nS →
        (call1 "lcnf_int_op" [i64, i64, i64, i64] i64 [rtArg, imm64 code, aArg, bArg]
          fun r => convW 64 resW r fun r' => pure (j r')).run nS = .ok (eS, nSEnd) →
        VEnvAgreeBelow n ρS ρ → JEnvAgreeBelow (n + 4) J_S J' →
        lcnfIntOpSpec (rt, BitVec.ofNat 64 code, va, vb, ()) mem
          (fun (res, ()) m' => ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧
            K ⟨.bits resW, res.setWidth resW⟩ σ') (fun _ _ _ _ => False) →
        LExpr.wp Γ QT XT eS ρS J_S mem := by
      intro nS nSEnd eS ρS J_S hnS heS hagrS hJS hsp
      refine intCall_call1_conv_wp hΓ heS ((hagrS.eval hnrt).trans hrt)
        (LArg.eval_imm_self ρS i64 _) ((hagrS.eval hna).trans ha)
        ((hagrS.eval hnb).trans hb) hsp ?_
      intro r2 ekS ρS' nrS vr σ' m' _ hekS _ _ hr2Ev hinv' hm' hK
      rw [lm_pure_run] at hekS
      injection hekS with hps
      have heS' : j r2 = ekS := congrArg Prod.fst hps
      subst heS'
      exact hjok J_S r2 ρS' m' vr hJS hr2Ev ⟨σ', hinv', hm', hK⟩
    refine wp_jnz hbothEv ?_ ?_
    · intro htrue
      have hsc : ((va &&& vb) &&& 1#64) ≠ 0#64 := of_decide_eq_true htrue
      exact hfast hsc j fastE n2 n3 J' ρ2 _ (by omega) rfl hfastE hagr20
        ((hagr20.eval hna).trans ha) ((hagr20.eval hnb).trans hb)
        (argIdsBelow_mono (by omega) hna) (argIdsBelow_mono (by omega) hnb) hslowRun
        (fun J_cur a ρ_j m_j v σ' hJcur haEv hinv' hm' hK =>
          hjok J_cur a ρ_j m_j v hJcur haEv ⟨σ', hinv', hm', hK⟩)
    · intro hfalse
      have hsc : ((va &&& vb) &&& 1#64) = 0#64 := by
        have := of_decide_eq_false hfalse
        simpa using this
      exact hslowRun n3 n4 slowE ρ2 J' (by omega) hslowE hagr20
        (JEnvAgreeBelow.refl _ J') (hslow hsc)

theorem int64Prim_sound {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {op : String} {args : List LArg}
    {retTy : LcTy} {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {ws : List Word} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hprim : isPhase1Int64Prim op args.length retTy = true)
    (hrun : (int64Prim rtArg op args k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hargsIds : ∀ a ∈ args, argIdsBelow a n) (hargsEv : EvalWordArgs ρ args ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HInt64PrimWp rt op ws K σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold HInt64PrimWp at hwp
  by_cases h1 : op = "ofNat"
  · subst h1
    rcases ws with _ | ⟨wn, _ | _⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨nArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have hnId := hargsIds nArg List.mem_cons_self
    have hnW := hargsEv.2 (nArg, wn) List.mem_cons_self
    unfold int64Prim at hrun
    exact uintOfNat_wp hΓ hrun hkMono hrt hnrt hnId hnW hinv hm hwp
      fun r ek ρ' J' nr nk vr σ' m' hnr hek hr hagr hJ hrEv hinv' hm' hK =>
      hk r ek ρ' J' nr nk 64 vr σ' m' hnr hek hr hagr hJ hrEv hinv' hm' hK
  by_cases h2 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
  · rcases h2 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try (simp at hwp; done)
      rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩
        <;> try (have hl := hargsEv.1; simp at hl; done)
      cases ha : wa.toBits? 64 with | none => simp [ha] at hwp | some av =>
      cases hb : wb.toBits? 64 with | none => simp [ha, hb] at hwp | some bv =>
      simp only [ha, hb] at hwp
      have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
      have hbW := hargsEv.2 (bArg, wb) (List.mem_cons_of_mem _ List.mem_cons_self)
      unfold int64Prim at hrun
      refine cmpOp_wp hrun (haW.toBits? ha) (hbW.toBits? hb) ?_
      intro cArg ek1 ρ1 hek1 _ hagr1 hcEv
      refine boolToU8_wp hek1 hcEv ?_
      intro rArg ek2 ρ2 hek2 hrId hagr2 hrEv
      exact hk rArg ek2 ρ2 J (n + 2) n' 8 _ σ mem (by omega) hek2 hrId
        ((hagr2.mono (Nat.le_succ n)).trans hagr1) (JEnvAgreeBelow.refl n J)
        hrEv hinv hm (by
          simp only [CmpOp.evalBits] at *
          first
          | simpa [Word.i8] using hwp
          | (by_cases hc : CmpOp.evalBits .eq av bv <;> simpa [Word.i8] using hwp)
          | (by_cases hc : av.slt bv = true <;> simpa [Word.i8, hc] using hwp)
          | (by_cases hc : av.sle bv = true <;> simpa [Word.i8, hc] using hwp)))
  by_cases h3 : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨
      op = "lor" ∨ op = "xor" ∨ op = "neg" ∨ op = "complement"
  · have hup : isPhase1UintPrim 64 op args.length retTy = true := by
      rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold isPhase1Int64Prim at hprim
        unfold isPhase1UintPrim
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hprim ⊢ <;> exact hprim
    have hner : op ≠ "repr" := by rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> decide
    have hrun' : (uintPrim rtArg 64 op args k).run n = .ok (e, n') := by
      rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hrun
    have hwp' : HUintPrimWp rt 64 op ws K σ := by
      rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hwp
    exact uintPrim_sound hΓ (Or.inr (Or.inr (Or.inr rfl))) hup hner hrun' hkMono hrt hnrt
      hargsIds hargsEv hinv hm hwp' hk
  by_cases h4 : op = "toInt"
  · subst h4
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨aArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds aArg List.mem_cons_self
    have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
    cases ha : wa.toBits? 64 with
    | none => simp [ha] at hwp
    | some x =>
      simp only [ha] at hwp
      have haBw : argBitsWidth aArg = 64 := by
        rcases haW with ⟨bw, bv, hbw, rfl, _⟩
        dsimp [Word.toBits?] at ha
        split at ha
        · next heq => subst heq; exact hbw.symm
        · cases ha
      simp only [int64Prim] at hrun
      rw [haBw] at hrun
      refine convW_wp hrun (haW.toBits? ha) haId ?_
      intro xArg ek1 ρ1 nr1 hnr1 hek1 hxId hagr1 hxEv
      rw [BitVec.setWidth_eq] at hxEv
      let Inv : Val i64 → Mem 64 → Prop := fun v m1 =>
        ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m1 ∧ K (Word.i64 v) σ'
      refine withJoin1_wp (Inv := Inv) hek1 (hkMono _) ?_ ?_
      · intro r blk n2 J' hblk hr hJagr v m1 ⟨σ', hinv', hm', hK⟩ hagr rEv
        exact hk r blk _ J' (nr1 + 2) n2 64 v σ' m1 (by omega) hblk hr
          ((hagr.mono hnr1).trans hagr1) (hJagr.mono (by omega : n ≤ nr1)) rEv hinv' hm' hK
      · intro j body n2 J' hn2 hbody _ hjok
        lm_bind hbody => slowE n3 hslowE
        have hn23 : n2 ≤ n3 := rtCall1_mono (fun _ => pure_mono _) n2 slowE n3 hslowE
        lm_bind hbody => fastE n4 hfastE
        have hn34 : n3 ≤ n4 := boxSmall_mono (fun _ => pure_mono _) n3 fastE n4 hfastE
        unfold intFitsSmall at hbody
        refine add64_wp hbody hxEv (LArg.eval_imm_self _ i64 (BitVec.ofNat 64 (2 ^ 62))) ?_
        intro tArg ek2 ρ2 hek2 _ hagr2 htEv
        refine cmpOp_wp hek2 htEv (LArg.eval_imm_self _ i64 (BitVec.ofNat 64 (2 ^ 63))) ?_
        intro okArg ek3 ρ3 hek3 _ hagr3 hokEv
        lm_pure hek3
        have hokEq : CmpOp.evalBits .ult (x + BitVec.ofNat 64 (2 ^ 62))
            (BitVec.ofNat 64 (2 ^ 63)) =
            decide ((x + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63)) := rfl
        rw [hokEq] at hokEv
        have hagr31 : VEnvAgreeBelow nr1 ρ3 ρ1 :=
          (hagr3.mono (by omega : nr1 ≤ n4 + 1)).trans (hagr2.mono (by omega : nr1 ≤ n4))
        have hagr30 : VEnvAgreeBelow n ρ3 ρ := (hagr31.mono hnr1).trans hagr1
        have hx3 : LArg.eval ρ3 i64 xArg = some x := (hagr31.eval hxId).trans hxEv
        refine wp_jnz hokEv ?_ ?_
        · intro hokT
          have hsm := of_decide_eq_true hokT
          rw [ite_eq_left hsm] at hwp
          refine boxSmall_wp hfastE hx3 ?_
          intro rArg ek4 ρ4 hek4 _ _ hrEv
          lm_pure hek4
          exact hjok J' rArg ρ4 mem ((x <<< 1) ||| 1#64) (JEnvAgreeBelow.refl _ J')
            hrEv ⟨σ, hinv, hm, hwp⟩
        · intro hokF
          have hnsm := of_decide_eq_false hokF
          rw [ite_eq_right hnsm] at hwp
          have hsp := lcnf_int_conv_op_spec (by decide : 13 ∈ [1, 2, 3, 9, 13, 16]) hinv hm hwp
          have hxId2 : argIdsBelow xArg n2 := argIdsBelow_mono (by omega) hxId
          have hrt3 : LArg.eval ρ3 i64 rtArg = some rt := (hagr30.eval hnrt).trans hrt
          refine intCall_rtCall1_wp hΓ hslowE hrt3 (argIdsBelow_mono (by omega) hnrt)
            (argIdsBelow_list3 (argIdsBelow_imm _ _ _) hxId2 (argIdsBelow_imm _ _ _))
            (evalRtArgs_cons (evalRtArg_imm64 ρ3 13)
              (evalRtArgs_cons (evalRtArg_of_eval_i64 hx3)
                (evalRtArgs_cons (evalRtArg_imm64 ρ3 1) (evalRtArgs_nil ρ3)))) hsp ?_
          intro rArg ekS ρS _ res σ' m' _ hekS _ _ hrEv hinv' hm' hK
          lm_pure hekS
          have hK' : K (Word.i64 res) σ' := hK
          have hrEv' : LArg.eval ρS i64 rArg = some res := by
            simpa [BitVec.setWidth_eq] using hrEv
          exact hjok J' rArg ρS m' res (JEnvAgreeBelow.refl _ J') hrEv' ⟨σ', hinv', hm', hK'⟩
  have hne : op ≠ "ofNat" ∧ op ≠ "decEq" ∧ op ≠ "decLt" ∧ op ≠ "decLe" ∧ op ≠ "add" ∧
      op ≠ "sub" ∧ op ≠ "mul" ∧ op ≠ "land" ∧ op ≠ "lor" ∧ op ≠ "xor" ∧ op ≠ "neg" ∧
      op ≠ "complement" ∧ op ≠ "toInt" := by
    clear hwp hprim hrun hkMono hm hinv hargsEv hargsIds hrt hnrt; simp_all
  simp [hne] at hwp

private theorem intPrim_natLike_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg aArg : LArg} {op : String}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt va : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hcode : intOpCode op ∈ [1, 2, 3, 9, 13, 16])
    (hrun : (isScalarObj aArg fun s => withJoin1 i64 k fun j => do
      let slow : LM LExpr := intCall rtArg op aArg (imm64 1) 64 fun r => pure (j r)
      let fast ← lshr64 aArg (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok => do
        pure (.jnz ok (j aArg) (← slow))
      pure (.jnz s fast (← slow))).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (haId : argIdsBelow aArg n) (haEv : LArg.eval ρ i64 aArg = some va)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : if (va &&& 1#64) ≠ 0#64 ∧ (va >>> 63) = 0#64 then K (Word.i64 va) σ
      else HIntConvWp rt (intOpCode op) va 64 K σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  refine isScalarObj_wp hrun haEv ?_
  intro sArg ek1 ρ1 hek1 _ hagr1 hsEv
  let Inv : Val i64 → Mem 64 → Prop := fun v m1 =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m1 ∧ K (Word.i64 v) σ'
  refine withJoin1_wp (Inv := Inv) hek1 (hkMono _) ?_ ?_
  · intro r blk n2 J' hblk hr hJagr v m1 ⟨σ', hinv', hm', hK⟩ hagr rEv
    exact hk r blk _ J' (n + 4) n2 64 v σ' m1 (by omega) hblk hr
      ((hagr.mono (by omega : n ≤ n + 2)).trans hagr1)
      (hJagr.mono (by omega : n ≤ n + 2)) rEv hinv' hm' hK
  · intro j body n2 J' hn2 hbody _ hjok
    lm_bind hbody => fastE n3 hfastE
    have hslowM : LMMono (intCall rtArg op aArg (imm64 1) 64 fun r => pure (j r)) :=
      rtCall1_mono (fun _ => pure_mono _)
    have hfastM : LMMono (lshr64 aArg (imm64 63) fun top => cmpOp .eq 64 top (imm64 0)
        fun ok => do pure (.jnz ok (j aArg) (← intCall rtArg op aArg (imm64 1) 64
          fun r => pure (j r)))) :=
      lshr64_mono fun _ => cmpOp_mono fun _ => bind_mono hslowM fun _ => pure_mono _
    have hn23 : n2 ≤ n3 := hfastM n2 fastE n3 hfastE
    lm_bind_pure hbody => slowE hslowE
    have hslowRun : ∀ (nS nSEnd : Nat) (eS : LExpr) (ρS : Frontend.C0.VEnv) (J_S : JEnv),
        n ≤ nS →
        (intCall rtArg op aArg (imm64 1) 64 fun r => pure (j r)).run nS = .ok (eS, nSEnd) →
        VEnvAgreeBelow n ρS ρ → JEnvAgreeBelow (n + 3) J_S J' →
        ¬ ((va &&& 1#64) ≠ 0#64 ∧ (va >>> 63) = 0#64) →
        LExpr.wp Γ QT XT eS ρS J_S mem := by
      intro nS nSEnd eS ρS J_S hnS heS hagrS hJS hnot
      rw [ite_eq_right hnot] at hwp
      have hsp := lcnf_int_conv_op_spec hcode hinv hm hwp
      have haS : LArg.eval ρS i64 aArg = some va := (hagrS.eval haId).trans haEv
      have hrtS : LArg.eval ρS i64 rtArg = some rt := (hagrS.eval hnrt).trans hrt
      refine intCall_rtCall1_wp hΓ heS hrtS (argIdsBelow_mono hnS hnrt)
        (argIdsBelow_list3 (argIdsBelow_imm _ _ _) (argIdsBelow_mono hnS haId)
          (argIdsBelow_imm _ _ _))
        (evalRtArgs_cons (evalRtArg_imm64 ρS _)
          (evalRtArgs_cons (evalRtArg_of_eval_i64 haS)
            (evalRtArgs_cons (evalRtArg_imm64 ρS 1) (evalRtArgs_nil ρS)))) hsp ?_
      intro rArg ekS ρS' _ res σ' m' _ hekS _ _ hrEv hinv' hm' hK
      lm_pure hekS
      have hK' : K (Word.i64 res) σ' := hK
      have hrEv' : LArg.eval ρS' i64 rArg = some res := by simpa [BitVec.setWidth_eq] using hrEv
      exact hjok J_S rArg ρS' m' res hJS hrEv' ⟨σ', hinv', hm', hK'⟩
    refine wp_jnz hsEv ?_ ?_
    · intro htrue
      have hsc : (va &&& 1#64) ≠ 0#64 := of_decide_eq_true htrue
      have ha2 : LArg.eval ρ1 i64 aArg = some va := (hagr1.eval haId).trans haEv
      refine lshr64_wp hfastE ha2 (LArg.eval_imm_self ρ1 i64 63#64) ?_
      intro topArg ek2 ρ2 hek2 _ hagr2 htopEv
      have htopEq : LArg.eval ρ2 i64 topArg = some (va >>> 63) := by simpa using htopEv
      refine cmpOp_wp hek2 htopEq (LArg.eval_imm_self ρ2 i64 0#64) ?_
      intro okArg ek3 ρ3 hek3 _ hagr3 hokEv
      lm_bind_pure hek3 => sInnerE hsInnerE
      have hokEq : CmpOp.evalBits .eq (va >>> 63) 0#64 = decide (va >>> 63 = 0#64) := rfl
      rw [hokEq] at hokEv
      have hagr31 : VEnvAgreeBelow (n + 2) ρ3 ρ1 :=
        (hagr3.mono (by omega : n + 2 ≤ n2 + 1)).trans (hagr2.mono (by omega : n + 2 ≤ n2))
      have hagr30 : VEnvAgreeBelow n ρ3 ρ := (hagr31.mono (by omega : n ≤ n + 2)).trans hagr1
      refine wp_jnz hokEv ?_ ?_
      · intro hokT
        have htop : (va >>> 63) = 0#64 := of_decide_eq_true hokT
        rw [ite_eq_left ⟨hsc, htop⟩] at hwp
        exact hjok J' aArg ρ3 mem va (JEnvAgreeBelow.refl _ J')
          ((hagr30.eval haId).trans haEv) ⟨σ, hinv, hm, hwp⟩
      · intro hokF
        have hntop : (va >>> 63) ≠ 0#64 := of_decide_eq_false hokF
        exact hslowRun (n2 + 2) n3 sInnerE ρ3 J' (by omega) hsInnerE hagr30
          (JEnvAgreeBelow.refl _ J') (fun h => hntop h.2)
    · intro hfalse
      have hnsc : ¬ ((va &&& 1#64) ≠ 0#64) := of_decide_eq_false hfalse
      exact hslowRun n3 n' slowE ρ1 J' (by omega) hslowE hagr1
        (JEnvAgreeBelow.refl _ J') (fun h => hnsc h.1)

private theorem intPrim_addSub_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg aArg bArg : LArg} {op : String}
    {codeOp : OpCode [i64, i64] [i64]}
    (_hcode : intOpCode op ∈ [4, 5])
    (hcodeWp : ∀ va vb : BitVec 64,
      (if op = "add" then va + vb else va - vb) =
        lift2 (match codeOp with | .add _ => (· + ·) | _ => (· - ·)) (· ^^ ·) i64 va vb)
    (hop : codeOp = .add i64 ∨ codeOp = .sub i64)
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt va vb : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (tagBin rtArg "lcnf_int_op" (intOpCode op) 64 aArg bArg (fun slow j =>
      op1 i64 (.ashr i64) [aArg, imm64 1] fun x => op1 i64 (.ashr i64) [bArg, imm64 1] fun y =>
      op1 i64 codeOp [x, y] fun s => intFitsSmall s fun ok => do
        let e ← boxSmall s fun r => pure (j r)
        pure (.jnz ok e (← slow))) k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (haEv : LArg.eval ρ i64 aArg = some va) (haId : argIdsBelow aArg n)
    (hbEv : LArg.eval ρ i64 bArg = some vb) (hbId : argIdsBelow bArg n)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : let res := if op = "add" then va.sshiftRight 1 + vb.sshiftRight 1
        else va.sshiftRight 1 - vb.sshiftRight 1
      if ((va &&& vb) &&& 1#64) ≠ 0#64 ∧
          (res + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63) then
        K (Word.i64 ((res <<< 1) ||| 1#64)) σ
      else HIntAddSubCmpWp rt (intOpCode op) va vb 64 K σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  have hfastM : ∀ (slow : LM LExpr) (j : LArg → LExpr), LMMono slow →
      LMMono (op1 i64 (.ashr i64) [aArg, imm64 1] fun x =>
        op1 i64 (.ashr i64) [bArg, imm64 1] fun y =>
        op1 i64 codeOp [x, y] fun s => intFitsSmall s fun ok => do
          let e ← boxSmall s fun r => pure (j r)
          pure (.jnz ok e (← slow))) := fun slow j hs =>
    op1_mono fun _ => op1_mono fun _ => op1_mono fun _ =>
      add64_mono fun _ => cmpOp_mono fun _ => bind_mono (boxSmall_mono fun _ => pure_mono _)
        fun _ => bind_mono hs fun _ => pure_mono _
  refine tagBinInt_wp (R := R) (K := K) hΓ hrun hfastM hkMono hrt hnrt haEv haId hbEv hbId ?_ ?_ ?_
  · intro hsc0
    dsimp only at hwp
    rw [ite_eq_right (fun (h : ((va &&& vb) &&& 1#64) ≠ 0#64 ∧ _) => h.1 hsc0)] at hwp
    exact lcnf_int_addsubcmp_spec hinv hm hwp
  · intro hsc j body n2 _ J' ρ2 slow hn2 hslowEq hbody hagr2 ha2 hb2 hna2 hnb2 hslowRun hjok
    refine op1_wp hbody (evalArgs_cons ha2 (evalArgs_cons (LArg.eval_imm_self ρ2 i64 1#64)
      (evalArgs_nil ρ2))) ?_
    intro ek1 hek1 hxId
    rw [OpCode.wp_ashr]
    have hxEq : LArg.eval (ρ2.set n2 i64 (va.sshiftRight 1)) i64
        (vArg { id := n2, name := "", ty := i64 }) = some (va.sshiftRight 1) :=
      LArg.eval_vArg_set_self ρ2 { id := n2, name := "", ty := i64 } (va.sshiftRight 1)
    have hb3 : LArg.eval (ρ2.set n2 i64 (va.sshiftRight 1)) i64 bArg = some vb := by
      rw [LArg.eval_set_of_ltBound hnb2 (Nat.le_refl n2)]; exact hb2
    refine op1_wp hek1 (evalArgs_cons hb3 (evalArgs_cons (LArg.eval_imm_self _ i64 1#64)
      (evalArgs_nil _))) ?_
    intro ek2 hek2 hyId
    rw [OpCode.wp_ashr]
    let ρ4 := (ρ2.set n2 i64 (va.sshiftRight 1)).set (n2 + 1) i64 (vb.sshiftRight 1)
    have hagr42 : VEnvAgreeBelow n2 ρ4 ρ2 :=
      ((VEnvAgreeBelow.set (Nat.le_refl _) i64 _).mono (Nat.le_succ n2)).trans
        (VEnvAgreeBelow.set (Nat.le_refl n2) i64 _)
    have hagr40 : VEnvAgreeBelow n ρ4 ρ := (hagr42.mono (by omega : n ≤ n2)).trans hagr2
    have hx4 : LArg.eval ρ4 i64 (vArg { id := n2, name := "", ty := i64 }) =
        some (va.sshiftRight 1) := by
      rw [LArg.eval_set_of_ltBound hxId (Nat.le_refl _)]; exact hxEq
    have hy4 : LArg.eval ρ4 i64 (vArg { id := n2 + 1, name := "", ty := i64 }) =
        some (vb.sshiftRight 1) :=
      LArg.eval_vArg_set_self _ { id := n2 + 1, name := "", ty := i64 } (vb.sshiftRight 1)
    refine op1_wp hek2 (evalArgs_cons hx4 (evalArgs_cons hy4 (evalArgs_nil ρ4))) ?_
    intro ek3 hek3 hsId
    let sVal : BitVec 64 := if op = "add" then va.sshiftRight 1 + vb.sshiftRight 1
      else va.sshiftRight 1 - vb.sshiftRight 1
    have hsWp : ∀ (P : Tup Val [i64] → Prop),
        OpCode.wp codeOp (va.sshiftRight 1, vb.sshiftRight 1, ()) P → P (sVal, ()) := by
      intro P hP
      have hsub := hcodeWp (va.sshiftRight 1) (vb.sshiftRight 1)
      rcases hop with rfl | rfl
      · simp only [OpCode.wp_add, lift2] at hP
        simpa [sVal, hsub, lift2] using hP
      · simp only [OpCode.wp_sub, lift2] at hP
        simpa [sVal, hsub, lift2] using hP
    let ρ5 := ρ4.set (n2 + 2) i64 sVal
    have hagr54 : VEnvAgreeBelow (n2 + 2) ρ5 ρ4 := VEnvAgreeBelow.set (Nat.le_refl _) _ _
    have hagr50 : VEnvAgreeBelow n ρ5 ρ :=
      (hagr54.mono (by omega : n ≤ n2 + 2)).trans hagr40
    have hs5 : LArg.eval ρ5 i64 (vArg { id := n2 + 2, name := "", ty := i64 }) = some sVal :=
      LArg.eval_vArg_set_self ρ4 { id := n2 + 2, name := "", ty := i64 } sVal
    have hsWp2 : codeOp.wp (va.sshiftRight 1, vb.sshiftRight 1, ())
        (fun (res, ()) => LExpr.wp Γ QT XT ek3 (ρ4.set (n2 + 2) i64 res) J' mem) := by
      have hp' : ∀ res : BitVec 64,
          (if op = "add" then va.sshiftRight 1 + vb.sshiftRight 1
           else va.sshiftRight 1 - vb.sshiftRight 1) = res →
          LExpr.wp Γ QT XT ek3 (ρ4.set (n2 + 2) i64 res) J' mem →
          LExpr.wp Γ QT XT ek3 (ρ4.set (n2 + 2) i64 sVal) J' mem := by
        intro res h _; subst h; exact ‹_›
      clear hp'
      rcases hop with rfl | rfl
      · simp only [OpCode.wp_add, lift2, Bool.false_eq_true, ↓reduceIte]
        have heq := hcodeWp (va.sshiftRight 1) (vb.sshiftRight 1)
        simp only [lift2] at heq
        have hs' : sVal = va.sshiftRight 1 + vb.sshiftRight 1 := heq
        rw [← hs']
        unfold intFitsSmall at hek3
        refine add64_wp hek3 hs5 (LArg.eval_imm_self _ i64 (BitVec.ofNat 64 (2 ^ 62))) ?_
        intro tArg ek4 ρ6 hek4 _ hagr6 htEv
        refine cmpOp_wp hek4 htEv (LArg.eval_imm_self _ i64 (BitVec.ofNat 64 (2 ^ 63))) ?_
        intro okArg ek5 ρ7 hek5 _ hagr7 hokEv
        lm_bind hek5 => ebox n5 hebox
        have hn45 : _ ≤ n5 := (boxSmall_mono fun _ => pure_mono _) _ ebox n5 hebox
        lm_bind_pure hek5 => eslow hesl
        have hokEq : CmpOp.evalBits .ult (sVal + BitVec.ofNat 64 (2 ^ 62))
            (BitVec.ofNat 64 (2 ^ 63)) =
            decide ((sVal + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63)) := rfl
        rw [hokEq] at hokEv
        have hagr75 : VEnvAgreeBelow (n2 + 3) ρ7 ρ5 :=
          (hagr7.mono (by omega : n2 + 3 ≤ n2 + 4)).trans hagr6
        have hagr70 : VEnvAgreeBelow n ρ7 ρ :=
          (hagr75.mono (by omega : n ≤ n2 + 3)).trans hagr50
        refine wp_jnz hokEv ?_ ?_
        · intro hokT
          have hsm := of_decide_eq_true hokT
          have hs7 : LArg.eval ρ7 i64 (vArg { id := n2 + 2, name := "", ty := i64 }) = some sVal :=
            (hagr75.eval hsId).trans hs5
          refine boxSmall_wp hebox hs7 ?_
          intro rArg ek6 ρ8 hek6 _ _ hrEv
          lm_pure hek6
          have hwp' := hwp
          dsimp only at hwp'
          rw [ite_eq_left ⟨hsc, by simpa [sVal] using hsm⟩] at hwp'
          exact hjok J' rArg ρ8 mem ((sVal <<< 1) ||| 1#64) σ (JEnvAgreeBelow.refl _ J')
            hrEv hinv hm (by simpa [Word.i64, sVal] using hwp')
        · intro hokF
          have hnsm := of_decide_eq_false hokF
          have hnot : ¬ (((va &&& vb) &&& 1#64) ≠ 0#64 ∧
              ((if op = "add" then va.sshiftRight 1 + vb.sshiftRight 1
                else va.sshiftRight 1 - vb.sshiftRight 1) + BitVec.ofNat 64 (2 ^ 62)) <
                BitVec.ofNat 64 (2 ^ 63)) :=
            fun h => hnsm (by simpa [sVal] using h.2)
          have hwp' := hwp
          dsimp only at hwp'
          rw [ite_eq_right hnot] at hwp'
          exact hslowRun n5 _ eslow ρ7 J' (by omega) hesl hagr70 (JEnvAgreeBelow.refl _ J')
            (lcnf_int_addsubcmp_spec hinv hm hwp')
      · simp only [OpCode.wp_sub, lift2, Bool.false_eq_true, ↓reduceIte]
        have heq := hcodeWp (va.sshiftRight 1) (vb.sshiftRight 1)
        simp only [lift2] at heq
        have hs' : sVal = va.sshiftRight 1 - vb.sshiftRight 1 := heq
        rw [← hs']
        unfold intFitsSmall at hek3
        refine add64_wp hek3 hs5 (LArg.eval_imm_self _ i64 (BitVec.ofNat 64 (2 ^ 62))) ?_
        intro tArg ek4 ρ6 hek4 _ hagr6 htEv
        refine cmpOp_wp hek4 htEv (LArg.eval_imm_self _ i64 (BitVec.ofNat 64 (2 ^ 63))) ?_
        intro okArg ek5 ρ7 hek5 _ hagr7 hokEv
        lm_bind hek5 => ebox n5 hebox
        have hn45 : _ ≤ n5 := (boxSmall_mono fun _ => pure_mono _) _ ebox n5 hebox
        lm_bind_pure hek5 => eslow hesl
        have hokEq : CmpOp.evalBits .ult (sVal + BitVec.ofNat 64 (2 ^ 62))
            (BitVec.ofNat 64 (2 ^ 63)) =
            decide ((sVal + BitVec.ofNat 64 (2 ^ 62)) < BitVec.ofNat 64 (2 ^ 63)) := rfl
        rw [hokEq] at hokEv
        have hagr75 : VEnvAgreeBelow (n2 + 3) ρ7 ρ5 :=
          (hagr7.mono (by omega : n2 + 3 ≤ n2 + 4)).trans hagr6
        have hagr70 : VEnvAgreeBelow n ρ7 ρ :=
          (hagr75.mono (by omega : n ≤ n2 + 3)).trans hagr50
        refine wp_jnz hokEv ?_ ?_
        · intro hokT
          have hsm := of_decide_eq_true hokT
          have hs7 : LArg.eval ρ7 i64 (vArg { id := n2 + 2, name := "", ty := i64 }) = some sVal :=
            (hagr75.eval hsId).trans hs5
          refine boxSmall_wp hebox hs7 ?_
          intro rArg ek6 ρ8 hek6 _ _ hrEv
          lm_pure hek6
          have hwp' := hwp
          dsimp only at hwp'
          rw [ite_eq_left ⟨hsc, by simpa [sVal] using hsm⟩] at hwp'
          exact hjok J' rArg ρ8 mem ((sVal <<< 1) ||| 1#64) σ (JEnvAgreeBelow.refl _ J')
            hrEv hinv hm (by simpa [Word.i64, sVal] using hwp')
        · intro hokF
          have hnsm := of_decide_eq_false hokF
          have hnot : ¬ (((va &&& vb) &&& 1#64) ≠ 0#64 ∧
              ((if op = "add" then va.sshiftRight 1 + vb.sshiftRight 1
                else va.sshiftRight 1 - vb.sshiftRight 1) + BitVec.ofNat 64 (2 ^ 62)) <
                BitVec.ofNat 64 (2 ^ 63)) :=
            fun h => hnsm (by simpa [sVal] using h.2)
          have hwp' := hwp
          dsimp only at hwp'
          rw [ite_eq_right hnot] at hwp'
          exact hslowRun n5 _ eslow ρ7 J' (by omega) hesl hagr70 (JEnvAgreeBelow.refl _ J')
            (lcnf_int_addsubcmp_spec hinv hm hwp')
    simpa [OpCode.wp_ashr, lift2, ρ5] using hsWp2
  · intro r ek ρ' J' nr nk vr σ' m' hnr hek hr hagr hJ hrEv hinv' hm' hK
    exact hk r ek ρ' J' nr nk 64 vr σ' m' (by omega) hek hr hagr hJ hrEv hinv' hm' hK

theorem intPrim_sound {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {op : String} {args : List LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {ws : List Word} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (intPrim rtArg op args k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hargsIds : ∀ a ∈ args, argIdsBelow a n) (hargsEv : EvalWordArgs ρ args ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HIntPrimWp rt op ws K σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold HIntPrimWp at hwp
  by_cases h1 : op = "ofNat" ∨ op = "natAbs"
  · rcases h1 with rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | _⟩ <;> try (simp at hwp; done)
      rcases args with _ | ⟨aArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
      have haId := hargsIds aArg List.mem_cons_self
      have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
      cases hwa : wa.toBV64? with | none => simp [hwa] at hwp | some va =>
      simp only [hwa] at hwp
      unfold intPrim at hrun
      exact intPrim_natLike_wp hΓ (by decide) hrun hkMono hrt hnrt haId (haW.toBV64? hwa)
        hinv hm hwp hk)
  by_cases h2 : op = "add"
  · subst h2
    rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds aArg List.mem_cons_self
    have hbId := hargsIds bArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
    have hbW := hargsEv.2 (bArg, wb) (List.mem_cons_of_mem _ List.mem_cons_self)
    cases hwa : wa.toBV64? with | none => simp [hwa] at hwp | some va =>
    cases hwb : wb.toBV64? with | none => simp [hwa, hwb] at hwp | some vb =>
    simp only [hwa, hwb] at hwp
    unfold intPrim at hrun
    exact intPrim_addSub_wp (codeOp := .add i64) (by decide) (fun _ _ => rfl) (Or.inl rfl)
      hΓ hrun hkMono hrt hnrt (haW.toBV64? hwa) haId (hbW.toBV64? hwb) hbId hinv hm hwp hk
  by_cases h2b : op = "sub"
  · subst h2b
    rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds aArg List.mem_cons_self
    have hbId := hargsIds bArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
    have hbW := hargsEv.2 (bArg, wb) (List.mem_cons_of_mem _ List.mem_cons_self)
    cases hwa : wa.toBV64? with | none => simp [hwa] at hwp | some va =>
    cases hwb : wb.toBV64? with | none => simp [hwa, hwb] at hwp | some vb =>
    simp only [hwa, hwb] at hwp
    unfold intPrim at hrun
    exact intPrim_addSub_wp (codeOp := .sub i64) (by decide)
      (fun _ _ => by simp [lift2]) (Or.inr rfl)
      hΓ hrun hkMono hrt hnrt (haW.toBV64? hwa) haId (hbW.toBV64? hwb) hbId hinv hm hwp hk
  by_cases h3 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
  · rcases h3 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try (simp at hwp; done)
      rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩
        <;> try (have hl := hargsEv.1; simp at hl; done)
      have haId := hargsIds aArg List.mem_cons_self
      have hbId := hargsIds bArg (List.mem_cons_of_mem _ List.mem_cons_self)
      have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
      have hbW := hargsEv.2 (bArg, wb) (List.mem_cons_of_mem _ List.mem_cons_self)
      cases hwa : wa.toBV64? with | none => simp [hwa] at hwp | some va =>
      cases hwb : wb.toBV64? with | none => simp [hwa, hwb] at hwp | some vb =>
      simp only [hwa, hwb] at hwp
      unfold intPrim at hrun
      refine tagBinInt_wp (R := R) (K := K) hΓ hrun
        (fun _ _ _ => cmpOp_mono fun _ => boolToU8_mono fun _ => pure_mono _) hkMono
        hrt hnrt (haW.toBV64? hwa) haId (hbW.toBV64? hwb) hbId ?_ ?_ ?_
      · intro hsc0
        rw [ite_eq_right (by simp [hsc0])] at hwp
        exact lcnf_int_addsubcmp_spec hinv hm hwp
      · intro hsc j body _ _ J' ρ2 _ _ _ hbody _ ha2 hb2 _ _ _ hj
        refine cmpOp_wp hbody ha2 hb2 ?_
        intro cArg ek1 ρ1 hek1 _ _ hcEv
        refine boolToU8_wp hek1 hcEv ?_
        intro rArg ek2 ρ3 hek2 _ _ hrEv
        lm_pure hek2
        rw [ite_eq_left hsc] at hwp
        exact hj J' rArg ρ3 mem _ σ (JEnvAgreeBelow.refl _ J') hrEv hinv hm (by
          first
          | simpa [Word.i8, CmpOp.evalBits] using hwp
          | (by_cases hc : va.slt vb = true <;> simpa [Word.i8, CmpOp.evalBits, hc] using hwp)
          | (by_cases hc : va.sle vb = true <;> simpa [Word.i8, CmpOp.evalBits, hc] using hwp))
      · intro r ek ρ' J' nr nk vr σ' m' hnr hek hr hagr hJ hrEv hinv' hm' hK
        exact hk r ek ρ' J' nr nk 8 vr σ' m' (by omega) hek hr hagr hJ hrEv hinv' hm' hK)
  by_cases h4 : op = "negSucc" ∨ op = "neg"
  · rcases h4 with rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | _⟩ <;> try (simp at hwp; done)
      rcases args with _ | ⟨aArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
      have haId := hargsIds aArg List.mem_cons_self
      have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
      cases hwa : wa.toBV64? with | none => simp [hwa] at hwp | some va =>
      simp only [hwa] at hwp
      unfold intPrim intCall at hrun
      have hsp := lcnf_int_conv_op_spec (by decide) hinv hm hwp
      exact intCall_rtCall1_wp hΓ hrun hrt hnrt
        (argIdsBelow_list3 (argIdsBelow_imm _ _ _) haId (argIdsBelow_imm _ _ _))
        (evalRtArgs_cons (evalRtArg_imm64 ρ _)
          (evalRtArgs_cons (haW.toRtArgBV64 hwa)
            (evalRtArgs_cons (evalRtArg_imm64 ρ 1) (evalRtArgs_nil ρ))))
        hsp fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
        hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv
          hinv' hm' hK)
  by_cases h5 : op = "decNonneg"
  · subst h5
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨aArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds aArg List.mem_cons_self
    have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
    cases hwa : wa.toBV64? with | none => simp [hwa] at hwp | some va =>
    simp only [hwa] at hwp
    unfold intPrim intCall at hrun
    have hsp := lcnf_int_conv_op_spec (by decide : 16 ∈ [1, 2, 3, 9, 13, 16]) hinv hm hwp
    exact intCall_rtCall1_wp hΓ hrun hrt hnrt
      (argIdsBelow_list3 (argIdsBelow_imm _ _ _) haId (argIdsBelow_imm _ _ _))
      (evalRtArgs_cons (evalRtArg_imm64 ρ _)
        (evalRtArgs_cons (haW.toRtArgBV64 hwa)
          (evalRtArgs_cons (evalRtArg_imm64 ρ 1) (evalRtArgs_nil ρ))))
      hsp fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
      hk r ek ρ' J nr n' 8 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv
        hinv' hm' hK
  by_cases h6 : op = "mul" ∨ op = "ediv" ∨ op = "emod" ∨ op = "tdiv" ∨ op = "tmod"
  · rcases h6 with rfl | rfl | rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try (simp at hwp; done)
      rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩
        <;> try (have hl := hargsEv.1; simp at hl; done)
      have haId := hargsIds aArg List.mem_cons_self
      have hbId := hargsIds bArg (List.mem_cons_of_mem _ List.mem_cons_self)
      have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
      have hbW := hargsEv.2 (bArg, wb) (List.mem_cons_of_mem _ List.mem_cons_self)
      cases hwa : wa.toBV64? with | none => simp [hwa] at hwp | some va =>
      cases hwb : wb.toBV64? with | none => simp [hwa, hwb] at hwp | some vb =>
      simp only [hwa, hwb] at hwp
      unfold intPrim intCall at hrun
      have hsp := lcnf_int_muldiv_spec hinv hm hwp
      exact intCall_rtCall1_wp hΓ hrun hrt hnrt
        (argIdsBelow_list3 (argIdsBelow_imm _ _ _) haId hbId)
        (evalRtArgs_cons (evalRtArg_imm64 ρ _)
          (evalRtArgs_cons (haW.toRtArgBV64 hwa)
            (evalRtArgs_cons (hbW.toRtArgBV64 hwb) (evalRtArgs_nil ρ))))
        hsp fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
        hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv
          hinv' hm' hK)
  by_cases h7 : op = "divExact"
  · subst h7
    rcases ws with _ | ⟨wa, _ | ⟨wb, _ | ⟨wc, _ | _⟩⟩⟩ <;> try (simp at hwp; done)
    rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | ⟨cArg, _ | _⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds aArg List.mem_cons_self
    have hbId := hargsIds bArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
    have hbW := hargsEv.2 (bArg, wb) (List.mem_cons_of_mem _ List.mem_cons_self)
    cases hwa : wa.toBV64? with | none => simp [hwa] at hwp | some va =>
    cases hwb : wb.toBV64? with | none => simp [hwa, hwb] at hwp | some vb =>
    simp only [hwa, hwb] at hwp
    unfold intPrim intCall at hrun
    have hsp := lcnf_int_muldiv_spec hinv hm hwp
    exact intCall_rtCall1_wp hΓ hrun hrt hnrt
      (argIdsBelow_list3 (argIdsBelow_imm _ _ _) haId hbId)
      (evalRtArgs_cons (evalRtArg_imm64 ρ _)
        (evalRtArgs_cons (haW.toRtArgBV64 hwa)
          (evalRtArgs_cons (hbW.toRtArgBV64 hwb) (evalRtArgs_nil ρ))))
      hsp fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
      hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv
        hinv' hm' hK
  have hne : op ≠ "ofNat" ∧ op ≠ "natAbs" ∧ op ≠ "add" ∧ op ≠ "sub" ∧
      op ≠ "decEq" ∧ op ≠ "decLt" ∧ op ≠ "decLe" ∧ op ≠ "negSucc" ∧
      op ≠ "neg" ∧ op ≠ "decNonneg" ∧ op ≠ "mul" ∧ op ≠ "ediv" ∧
      op ≠ "emod" ∧ op ≠ "tdiv" ∧ op ≠ "tmod" ∧ op ≠ "divExact" := by
    clear hwp hrun hkMono hm hinv hargsEv hargsIds hrt hnrt; simp_all
  simp [hne] at hwp

end LeanQbe.T.LeanLCNF.Sem
