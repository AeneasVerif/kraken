module

public import LeanQbe.T.LoopRotate
import LeanQbe.T.LoopRotateLemmas0
import LeanQbe.T.LoopRotateLemmas1
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.PassFlatKit
public import LeanQbe.T.Module

/-!
# Correctness Proofs for `LeanQbe.T.LoopRotate`

Direct `TFlat`-level soundness proofs (`≤ std3`, `0` sorry) for `LoopRotate`:
* `RotImpl.rewriteRotWithFlat_wp` / `RotImpl.loopRotateFlat_spec`: WP refinement directly on
  `TFlat rs → TFlat rs` via `VEnvOk`, `NoneDeadFlat`, and `LEnvWp`.
* Top-level closed-function specifications (`Func.loopRotateWithPlan_{wf,spec,callsOk}`,
  `Func.loopRotate_{wf_uncond,wf,spec,correct,callsOk}`, `Fn.loopRotate_{wf,spec,callsOk}`).
-/

set_option autoImplicit false

namespace LeanQbe.T

namespace RotImpl

open LoopRotate
open OptFlatPlanKit
open PassFlatKit (listGet?_self_none ctxTypes_len_eq ctxTypes_pushTup)

/-! ## 1. Label Environment Invariant (`LEnvWp`) -/

private def LEnvWp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (Γ' : List Ty) (vs' : List ((t : Ty) × Val t))
    (Δ Δ' : List (List Ty)) (inLD outLD : Nat)
    (inLEb : Trie ((ts : List Ty) × BoolL ts))
    (inLE : Trie ((ts : List Ty) × RotLFlat rs ts))
    (ls ls' : List ((ts : List Ty) × Cont ts)) : Prop :=
  Δ.length = inLD ∧ CtxTypes Δ ls ∧ Δ'.length = outLD ∧ CtxTypes Δ' ls' ∧
  ∀ (ts : List Ty) (j : Nat), j < Δ.length → listGet? Δ j = some ts →
    ∃ (b : BoolL ts) (p : RotLFlat rs ts) (Jsrc : Cont ts),
      inLEb.find? (inLD - 1 - j) = some ⟨ts, b⟩ ∧
      inLE.find? (inLD - 1 - j) = some ⟨ts, p⟩ ∧
      lookupL ls ts j = some Jsrc ∧
      (b = true → match p with
        | .keep outLbl =>
          outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts ∧
          ∃ J' : Cont ts, lookupL ls' ts (outLD - 1 - outLbl) = some J' ∧
            ∀ xs m, Jsrc xs m → J' xs m
        | .expand f =>
          ∀ (Γc : List Ty) (Δc : List (List Ty))
            (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
            (args : Tup (Arg K) ts),
            CtxTypes Γc vsc → CtxTypes Δc lsc →
            VExtends Γ' Γc → VExtendsVal vs' vsc →
            LExtends Δ' Δc → LExtendsCont ls' lsc →
            checkArgs Γc (idxArgs Γc.length args) = true →
            ∀ (args' : Tup (Arg Val) ts),
              denoteArgs vsc (idxArgs Γc.length args) = some args' →
              ∀ m, Jsrc (vals args') m →
                wp Γ₀ Q X (denote Val Cont (f Γc.length Δc.length args) vsc lsc) m
        | .expandOrKeep f lHdr =>
          (lHdr < outLD ∧ listGet? Δ' (outLD - 1 - lHdr) = some ts ∧
            ∃ J' : Cont ts, lookupL ls' ts (outLD - 1 - lHdr) = some J' ∧
              ∀ xs m, Jsrc xs m → J' xs m) ∧
          (∀ (Γc : List Ty) (Δc : List (List Ty))
            (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
            (args : Tup (Arg K) ts),
            CtxTypes Γc vsc → CtxTypes Δc lsc →
            VExtends Γ' Γc → VExtendsVal vs' vsc →
            LExtends Δ' Δc → LExtendsCont ls' lsc →
            checkArgs Γc (idxArgs Γc.length args) = true →
            ∀ (args' : Tup (Arg Val) ts),
              denoteArgs vsc (idxArgs Γc.length args) = some args' →
              ∀ m, Jsrc (vals args') m →
                wp Γ₀ Q X (denote Val Cont (f Γc.length Δc.length args) vsc lsc) m)
        | .dead => False)

private theorem LEnvWp.cons {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls')
    {ts : List Ty} (b : BoolL ts) (p : RotLFlat rs ts) (Jsrc : Cont ts)
    (hp : b = true → match p with
      | .keep outLbl =>
        outLbl < outLD ∧ listGet? Δ' (outLD - 1 - outLbl) = some ts ∧
        ∃ J' : Cont ts, lookupL ls' ts (outLD - 1 - outLbl) = some J' ∧
          ∀ xs m, Jsrc xs m → J' xs m
      | .expand f =>
        ∀ (Γc : List Ty) (Δc : List (List Ty))
          (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
          (args : Tup (Arg K) ts),
          CtxTypes Γc vsc → CtxTypes Δc lsc →
          VExtends Γ' Γc → VExtendsVal vs' vsc →
          LExtends Δ' Δc → LExtendsCont ls' lsc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          ∀ (args' : Tup (Arg Val) ts),
            denoteArgs vsc (idxArgs Γc.length args) = some args' →
            ∀ m, Jsrc (vals args') m →
              wp Γ₀ Q X (denote Val Cont (f Γc.length Δc.length args) vsc lsc) m
      | .expandOrKeep f lHdr =>
        (lHdr < outLD ∧ listGet? Δ' (outLD - 1 - lHdr) = some ts ∧
          ∃ J' : Cont ts, lookupL ls' ts (outLD - 1 - lHdr) = some J' ∧
            ∀ xs m, Jsrc xs m → J' xs m) ∧
        (∀ (Γc : List Ty) (Δc : List (List Ty))
          (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
          (args : Tup (Arg K) ts),
          CtxTypes Γc vsc → CtxTypes Δc lsc →
          VExtends Γ' Γc → VExtendsVal vs' vsc →
          LExtends Δ' Δc → LExtendsCont ls' lsc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          ∀ (args' : Tup (Arg Val) ts),
            denoteArgs vsc (idxArgs Γc.length args) = some args' →
            ∀ m, Jsrc (vals args') m →
              wp Γ₀ Q X (denote Val Cont (f Γc.length Δc.length args) vsc lsc) m)
      | .dead => False) :
    LEnvWp Γ₀ Q X Γ' vs' (ts :: Δ) Δ' (inLD + 1) outLD
      (inLEb.insert inLD ⟨ts, b⟩) (inLE.insert inLD ⟨ts, p⟩) (⟨ts, Jsrc⟩ :: ls) ls' := by
  refine ⟨by rw [List.length_cons, hL.1], .cons hL.2.1, hL.2.2.1, hL.2.2.2.1,
    fun ts' j hj hget => ?_⟩
  cases j with
  | zero =>
    dsimp only [listGet?] at hget; injection hget with hget; subst hget
    refine ⟨b, p, Jsrc, ?_, ?_, ?_, hp⟩
    · rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
    · rw [show inLD + 1 - 1 - 0 = inLD by omega, Trie.find?_insert_self]
    · dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts Jsrc
  | succ i =>
    dsimp only [listGet?] at hget; simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
    obtain ⟨b', p', Jsrc', hfb, hfp, hls, hbp'⟩ := hL.2.2.2.2 ts' i hj hget
    have hne : inLD - 1 - i ≠ inLD := by have := hL.1; omega
    refine ⟨b', p', Jsrc', ?_, ?_, hls, hbp'⟩
    · rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
      exact hfb
    · rw [show inLD + 1 - 1 - (i + 1) = inLD - 1 - i by omega, Trie.find?_insert_ne _ _ hne]
      exact hfp

private theorem LEnvWp.ext {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' Γc : List Ty} {vs' vsc : List ((t : Ty) × Val t)}
    {Δ Δ' Δc : List (List Ty)} {inLD : Nat}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {ls ls' lsc : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLEb inLE ls ls')
    (hΔc : CtxTypes Δc lsc)
    (hVext : VExtends Γ' Γc) (hVval : VExtendsVal vs' vsc)
    (hLext : LExtends Δ' Δc) (hLcont : LExtendsCont ls' lsc) :
    LEnvWp Γ₀ Q X Γc vsc Δ Δc inLD Δc.length inLEb inLE ls lsc := by
  have hlen' : Δ'.length = ls'.length := ctxTypes_len_eq hL.2.2.2.1
  have hlenc : Δc.length = lsc.length := ctxTypes_len_eq hΔc
  refine ⟨hL.1, hL.2.1, rfl, hΔc, fun ts j hj hget => ?_⟩
  obtain ⟨b, p, Jsrc, hfb, hfp, hls, hp⟩ := hL.2.2.2.2 ts j hj hget
  refine ⟨b, p, Jsrc, hfb, hfp, hls, fun hb => ?_⟩
  have hpb := hp hb
  cases p with
  | keep outLbl =>
    rw [hL.2.2.1] at hpb
    obtain ⟨hout, hget', J', hls', hjm⟩ := hpb
    refine ⟨Nat.lt_of_lt_of_le hout hLext.1, (hLext.2 outLbl hout).trans hget', J', ?_, hjm⟩
    dsimp only [lookupL] at hls' ⊢
    rw [hlenc, hLcont.2 outLbl (hlen' ▸ hout), ← hlen']; exact hls'
  | expand _ =>
    intro Γ2 Δ2 vs2 ls2 args hΓ2 hΔ2 hV2 hVv2 hL2 hLc2 hc2 args' hda m hj0
    exact hpb Γ2 Δ2 vs2 ls2 args hΓ2 hΔ2 (hVext.trans hV2) (hVval.trans hVv2)
      (hLext.trans hL2) (hLcont.trans hLc2) hc2 args' hda m hj0
  | expandOrKeep _ lHdr =>
    rw [hL.2.2.1] at hpb
    obtain ⟨⟨hout, hget', J', hls', hjm⟩, hf⟩ := hpb
    refine ⟨⟨Nat.lt_of_lt_of_le hout hLext.1, (hLext.2 lHdr hout).trans hget', J', ?_, hjm⟩, ?_⟩
    · dsimp only [lookupL] at hls' ⊢
      rw [hlenc, hLcont.2 lHdr (hlen' ▸ hout), ← hlen']; exact hls'
    · intro Γ2 Δ2 vs2 ls2 args hΓ2 hΔ2 hV2 hVv2 hL2 hLc2 hc2 args' hda m hj0
      exact hf Γ2 Δ2 vs2 ls2 args hΓ2 hΔ2 (hVext.trans hV2) (hVval.trans hVv2)
        (hLext.trans hL2) (hLcont.trans hLc2) hc2 args' hda m hj0
  | dead => exact hpb

private theorem LEnvWp.push_Vout {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)}
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls')
    {ts : List Ty} (xs : Tup Val ts) :
    LEnvWp Γ₀ Q X (pushTypes ts Γ') (pushTup xs vs') Δ Δ' inLD outLD inLEb inLE ls ls' := by
  have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLEb inLE ls ls' := hL.2.2.1 ▸ hL
  simpa only [hL.2.2.1] using
    hL0.ext hL.2.2.2.1 (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
      (PassFlatKit.LvlExtends.pushTup_right xs vs')
      (PassFlatKit.LvlExtends.refl Δ') (PassFlatKit.LvlExtends.refl ls')

private theorem LEnvWp.push_keep {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Γ' : List Ty} {vs' : List ((t : Ty) × Val t)}
    {Δ Δ' : List (List Ty)} {inLD outLD : Nat}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls' →
    LEnvWp Γ₀ Q X Γ' vs' (pushTypes sig Δ) (pushTypes sig Δ') (inLD + sig.length)
      (outLD + sig.length)
      (insertTupEnv inLD inLEb (trueLabels sig))
      (insertTupEnv inLD inLE (wrapKeepLabelsFlat (rs := rs) (Tup.levels sig outLD)))
      (pushTup Js ls) (pushTup Js ls')
  | [], (), hL => hL
  | ts :: sig', (J, Js), hL => by
    dsimp only [trueLabels, Tup.levels, wrapKeepLabelsFlat, pushTypes, pushTup, insertTupEnv]
    have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLEb inLE ls ls' := hL.2.2.1 ▸ hL
    have hL1 : LEnvWp Γ₀ Q X Γ' vs' Δ (ts :: Δ') inLD (outLD + 1) inLEb inLE ls
        (⟨ts, J⟩ :: ls') := by
      have h0 := hL0.ext (.cons hL.2.2.2.1) (PassFlatKit.LvlExtends.refl Γ')
        (PassFlatKit.LvlExtends.refl vs')
        (PassFlatKit.LvlExtends.cons_right ts Δ') (PassFlatKit.LvlExtends.cons_right ⟨ts, J⟩ ls')
      dsimp only [List.length_cons] at h0; simpa only [hL.2.2.1] using h0
    have hL2 := hL1.cons true (.keep outLD) J fun _ => ⟨Nat.lt_succ_self _, by
      rw [Nat.add_sub_cancel, Nat.sub_self]; rfl, J, by
      dsimp only [lookupL, listGet?]; rw [Nat.add_sub_cancel, Nat.sub_self]
      exact PassFlatKit.castListTy_self ts J, fun _ _ hx => hx⟩
    have hrec := LEnvWp.push_keep Js hL2
    dsimp only [List.length_cons]
    simpa only [Nat.add_assoc, Nat.add_comm 1 sig'.length] using hrec

/-! ## 2. Leaf Identity Rewriter (`flatExprFlat_wp`) -/

mutual
private theorem flatExprFlat_wp (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    (tf : TFlat rs) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} →
    {inLEb : Trie ((ts : List Ty) × BoolL ts)} →
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    {vs vs' : List ((t : Ty) × Val t)} → {ls ls' : List ((ts : List Ty) × Cont ts)} →
    {s : Trie Unit} →
    validateLeafFlat tf inVD inLD inLEb = some s →
    NoneDeadFlat s inVD inVE →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls' →
    tf.wfCheck Γ Δ = true → (m : Mem 64) →
    wp Γ₀ Q X (denote Val Cont tf vs ls) m →
    wp Γ₀ Q X (denote Val Cont (flatExprFlat tf inVD inVE inLD inLE outVD outLD) vs' ls') m
  | .let_ (ts := ts) (.mk code args) k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
    obtain ⟨args₂, hda', hv⟩ :=
      denoteArgs_flatOpt_resolve hV hnd hwf.1 (argsInTrie_addArgKeys _ _ args) args₁ hda
    dsimp only [flatExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']; dsimp only [wp, Op.wp] at h ⊢; rw [hv]
    refine OpCode.wp_mono code _ (fun r hr => ?_) h
    exact flatExprFlat_wp Γ₀ Q X k hvk
      ((hnd.sub (TrieSub.addArgKeys _ _)).push_someVars (Tup.levels ts _))
      (hV.push_fresh r) (hL.push_Vout r) hwf.2 m hr
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h =>
    False.elim h
  | .load t a k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    obtain ⟨a₁, hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1
    obtain ⟨a₂, hda', hv⟩ :=
      denoteArg_flatOpt_resolve hV hnd hwf.1 (argInTrie_addArgKey _ _ a) a₁ hda
    dsimp only [flatExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]
    rcases h with ⟨v, hld, hk⟩
    exact ⟨v, hld,
      flatExprFlat_wp Γ₀ Q X k hvk ((hnd.sub (TrieSub.addArgKey _ _)).cons_some (.var _))
        (hV.push_fresh (ts := [t]) (v, ())) (hL.push_Vout (ts := [t]) (v, ())) hwf.2 m hk⟩
  | .store v a k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, hnd, hV, hL, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    obtain ⟨v₁, hdv⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
    obtain ⟨a₁, hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.2
    obtain ⟨v₂, hdv', hvv⟩ :=
      denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ v) v₁ hdv
    obtain ⟨a₂, hda', hva⟩ :=
      denoteArg_flatOpt_resolve hV hnd hwf.1.2
        ((argInTrie_addArgKey _ _ a).mono (TrieSub.addArgKey _ _)) a₁ hda
    dsimp only [flatExprFlat, denote] at h ⊢
    rw [hdv, hda] at h; rw [hdv', hda']; dsimp only [wp] at h ⊢; rw [hvv, hva]
    exact ⟨h.1, flatExprFlat_wp Γ₀ Q X k hvk
      (hnd.sub ((TrieSub.addArgKey _ _).trans (TrieSub.addArgKey _ _))) hV hL hwf.2 _ h.2⟩
  | .call _ bs args k _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
    obtain ⟨args₂, hda', hv⟩ :=
      denoteArgs_flatOpt_resolve hV hnd hwf.1 (argsInTrie_addArgKeys _ _ args) args₁ hda
    dsimp only [flatExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]
    rcases h with ⟨P, E, hG, hP, hE⟩
    refine ⟨P, E, hG, fun r m' hr => ?_, hE⟩
    exact flatExprFlat_wp Γ₀ Q X k hvk
      ((hnd.sub (TrieSub.addArgKeys _ _)).push_someVars (Tup.levels bs _))
      (hV.push_fresh r) (hL.push_Vout r) hwf.2 m' (hP r m' hr)
  | .callTable _ bs idx args k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    obtain ⟨idx₁, hdi⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
    obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1.2
    obtain ⟨idx₂, hdi', hvi⟩ :=
      denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ idx) idx₁ hdi
    obtain ⟨args₂, hda', hv⟩ :=
      denoteArgs_flatOpt_resolve hV hnd hwf.1.2
        ((argsInTrie_addArgKeys _ _ args).mono (TrieSub.addArgKey _ _)) args₁ hda
    dsimp only [flatExprFlat, denote] at h ⊢
    rw [hdi, hda] at h; rw [hdi', hda']; dsimp only [wp] at h ⊢; rw [hvi, hv]
    rcases h with ⟨f, hf, P, E, hG, hP, hE⟩
    refine ⟨f, hf, P, E, hG, fun r m' hr => ?_, hE⟩
    exact flatExprFlat_wp Γ₀ Q X k hvk
      ((hnd.sub ((TrieSub.addArgKeys _ _).trans (TrieSub.addArgKey _ _))).push_someVars
        (Tup.levels bs _))
      (hV.push_fresh r) (hL.push_Vout r) hwf.2 m' (hP r m' hr)
  | .callInd fn _ args _, _, _, _, _, _, _, _, _, _, _, _, vs, _, _, _, _, _, _, _, _, _, _, h => by
    dsimp only [denote] at h
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at h <;> exact False.elim h
  | .stackalloc size align ts body k, Γ, Γ', _, _, inVD, outVD, _, _, inVE, _, _,
      vs, vs', ls, _, _, hval, hnd, hV, hL, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sb, hvb, hval⟩
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    dsimp only [flatExprFlat, denote, wp] at h ⊢
    refine ⟨h.1, fun p bs hal hlen m_all hsep done hd₂ => ?_⟩
    have hd₁ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wp Γ₀ Q X (denote Val Cont k (pushTup res vs) ls) m') → done res m_out := by
      intro res m_out ⟨m', hm', hk⟩
      exact hd₂ res m_out ⟨m', hm', flatExprFlat_wp Γ₀ Q X k hvk
        ((hnd.sub (TrieSub.union_right _ _)).push_someVars (Tup.levels ts _))
        (hV.push_fresh res) (hL.push_Vout res) hwf.2 m' hk⟩
    have hVb : VEnvOk (i64 :: Γ) (i64 :: Γ') (inVD + 1) (outVD + 1)
        (inVE.insert inVD ⟨i64, some (.var outVD)⟩) (⟨i64, p⟩ :: vs) (⟨i64, p⟩ :: vs') :=
      hV.push_fresh (ts := [i64]) (p, ())
    let Q' : Post rs := fun r m_out =>
      ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m'
    let X' : XPost := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out
    have hL0 : LEnvWp Γ₀ Q' X' (i64 :: Γ') (⟨i64, p⟩ :: vs') [] [ts] 0 1 .empty .empty
        [] [⟨ts, done⟩] :=
      ⟨rfl, .nil, rfl, .cons .nil, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
    have hLb := hL0.cons true (.keep 0) done fun _ => ⟨Nat.zero_lt_one, rfl, done, by
      dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts done,
      fun _ _ hx => hx⟩
    exact flatExprFlat_wp Γ₀ Q' X' body hvb
      ((hnd.sub (TrieSub.union_left _ _)).cons_some (.var outVD)) hVb hLb hwf.1 m_all
      (h.2 p bs hal hlen m_all hsep done hd₁)
  | .jnz c t e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨st, hvt, hval⟩
    rcases Option.bind_eq_some_iff.1 hval with ⟨se, hve, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    obtain ⟨c₁, hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
    obtain ⟨c₂, hdc', hv⟩ :=
      denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ c) c₁ hdc
    dsimp only [flatExprFlat, denote] at h ⊢
    rw [hdc] at h; rw [hdc']; dsimp only [wp] at h ⊢; rw [hv]
    exact ⟨fun ht => flatExprFlat_wp Γ₀ Q X t hvt
        (hnd.sub ((TrieSub.union_left _ _).trans (TrieSub.addArgKey _ _))) hV hL hwf.1.2 m (h.1 ht),
      fun he => flatExprFlat_wp Γ₀ Q X e hve
        (hnd.sub ((TrieSub.union_right _ _).trans (TrieSub.addArgKey _ _))) hV hL hwf.2 m (h.2 he)⟩
  | .jump (ts := ts) j args, _, Γ', Δ, Δ', _, _, inLD, outLD, _, inLEb, inLE, vs, vs', ls, ls', _,
      hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases hget : listGet? Δ j with
    | none => rw [hget] at hwf; cases hwf.1
    | some ts' =>
      have hjlt : j < Δ.length := PassFlatKit.listGet?_lt_length hget
      rw [hget] at hwf
      have hts : ts' = ts := by
        have h1 := hwf.1; dsimp only at h1
        cases hdec : listTyDecEq ts' ts with
        | isTrue heq => exact heq
        | isFalse _ => rw [hdec] at h1; cases h1
      subst hts
      obtain ⟨b, p, Jsrc, hfb, hfp, hls, hp⟩ := hL.2.2.2.2 ts' j hjlt hget
      dsimp only [validateLeafFlat, resolveLabel] at hval
      rw [hfb] at hval; dsimp only at hval
      rw [PassFlatKit.castListTy_self] at hval
      cases b with
      | false => cases hval
      | true =>
        simp only [pure, Option.some.injEq] at hval; subst hval
        obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.2
        obtain ⟨args₂, hda', hv⟩ :=
          denoteArgs_flatOpt_resolve hV hnd hwf.2 (argsInTrie_addArgKeys _ _ args) args₁ hda
        dsimp only [denote] at h; rw [hls, hda] at h; dsimp only [wp] at h
        dsimp only [flatExprFlat, resolveLabel]; rw [hfp]; dsimp only
        rw [PassFlatKit.castListTy_self]
        have hpb := hp rfl
        cases p with
        | keep outLbl =>
          obtain ⟨hout, _, J', hls', hjm⟩ := hpb
          have hlk' : lookupL ls' ts' (idxLabel outLD outLbl) = some J' := by
            dsimp only [idxLabel]; simp only [hout, ↓reduceIte]; exact hls'
          dsimp only [denote]; rw [hlk', hda']; dsimp only [wp]; rw [hv]; exact hjm _ m h
        | expand f =>
          rw [← hv] at h
          have hcargs := checkArgs_flatOpt_resolve hV.wf hwf.2
          have hVd : Γ'.length = _ := hV.2.2.1
          have hLd : Δ'.length = outLD := hL.2.2.1
          rw [← hVd] at hcargs hda'
          rw [← hVd, ← hLd]
          exact hpb Γ' Δ' vs' ls' _ hV.2.2.2.1 hL.2.2.2.1
            (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.refl vs')
            (PassFlatKit.LvlExtends.refl Δ') (PassFlatKit.LvlExtends.refl ls')
            hcargs args₂ hda' m h
        | expandOrKeep f _ =>
          rw [← hv] at h
          have hcargs := checkArgs_flatOpt_resolve hV.wf hwf.2
          have hVd : Γ'.length = _ := hV.2.2.1
          have hLd : Δ'.length = outLD := hL.2.2.1
          rw [← hVd] at hcargs hda'
          rw [← hVd, ← hLd]
          exact hpb.2 Γ' Δ' vs' ls' _ hV.2.2.2.1 hL.2.2.2.1
            (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.refl vs')
            (PassFlatKit.LvlExtends.refl Δ') (PassFlatKit.LvlExtends.refl ls')
            hcargs args₂ hda' m h
        | dead => exact False.elim hpb
  | .ret vsA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, hnd, hV, _, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [validateLeafFlat] at hval; simp only [pure, Option.some.injEq] at hval; subst hval
    obtain ⟨vs₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
    obtain ⟨vs₂, hda', hv⟩ :=
      denoteArgs_flatOpt_resolve hV hnd hwf (argsInTrie_addArgKeys _ _ vsA) vs₁ hda
    dsimp only [flatExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]; exact h
  | .exit _ args, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, hnd, hV, _, hwf, _, h => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [validateLeafFlat] at hval; simp only [pure, Option.some.injEq] at hval; subst hval
    obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf
    obtain ⟨args₂, hda', hv⟩ :=
      denoteArgs_flatOpt_resolve hV hnd hwf (argsInTrie_addArgKeys _ _ args) args₁ hda
    dsimp only [flatExprFlat, denote] at h ⊢
    rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]; exact h
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | .group bodies k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sb, hvb, hval⟩
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    dsimp only [flatExprFlat, denote, wp] at h ⊢
    intro Js hc'
    exact flatExprFlat_wp Γ₀ Q X k hvk (hnd.sub (TrieSub.union_right _ _))
      hV (LEnvWp.push_keep Js hL) hwf.2 m
      (h Js (flatBlocksFlat_closed Γ₀ Q X bodies hvb (hnd.sub (TrieSub.union_left _ _))
        hV (LEnvWp.push_keep Js hL) Js hwf.1 hc'))

private theorem flatBlocksFlat_closed (Γ₀ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} →
    {inLEb : Trie ((ts : List Ty) × BoolL ts)} →
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    {vs vs' : List ((t : Ty) × Val t)} → {ls ls' : List ((ts : List Ty) × Cont ts)} →
    {sb : Trie Unit} →
    validateLeafBFlat tb inVD inLD inLEb = some sb →
    NoneDeadFlat sb inVD inVE →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls' →
    (Js : Tup Cont sig) → tb.wfCheck Γ Δ = true →
    Closed Γ₀ Q X (denoteB Val Cont
      (flatBlocksFlat tb inVD inVE inLD inLE outVD outLD) vs' ls') Js →
    Closed Γ₀ Q X (denoteB Val Cont tb vs ls) Js
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, .cons (ts := ts) b bs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, (J, Js'), hwf, hc' => by
    obtain ⟨hb, hbs⟩ := wf_cons hwf
    dsimp only [validateLeafBFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨s₁, hv₁, hval⟩
    rcases Option.bind_eq_some_iff.1 hval with ⟨s₂, hv₂, hse⟩
    simp only [pure, Option.some.injEq] at hse; subst hse
    dsimp only [flatBlocksFlat, denoteB, Closed] at hc' ⊢
    exact ⟨fun xs m hw => hc'.1 xs m (flatExprFlat_wp Γ₀ Q X b hv₁
        ((hnd.sub (TrieSub.union_left _ _)).push_someVars (Tup.levels ts _))
        (hV.push_fresh xs) (hL.push_Vout xs) hb m hw),
      flatBlocksFlat_closed Γ₀ Q X bs hv₂ (hnd.sub (TrieSub.union_right _ _))
        hV hL Js' hbs hc'.2⟩
end

/-! ## 3. Header Peel & Emit WP Lemmas (`hdrPeelFlat_wp_env`, `hdrEmitFlat_wp`) -/

private theorem hdrPeelFlat_wp_env {rs tail : List Ty} (dir wantCont : Bool) :
    (hdr : HdrPlan) → (ms : List (List Bool)) →
    (params : Tup K (stepMasksSig hdr ms tail)) →
    (tf : TFlat rs) →
    {Γ Γ' : List Ty} → {Δ : List (List Ty)} → {inVD outVD inLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} →
    {inLEb : Trie ((ts : List Ty) × BoolL ts)} →
    {vs vs' : List ((t : Ty) × Val t)} →
    {sh s : Trie Unit} → {armT armE : TFlat rs} → {nv' : Nat} →
    (hv : HdrVals hdr) → (tl : Tup Val tail) →
    validateHdrFlat hdr tf inVD inLD inLEb = some (sh, armT, armE, nv') →
    checkDeadStepMasks inVD s hdr ms = true →
    NoneDeadFlat s inVD inVE →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LevelsAt Γ' vs' params (hdrSelect hdr ms hv tl) →
    tf.wfCheck Γ Δ = true →
    ∃ ie',
      hdrPeelFlat dir wantCont hdr ms params tf inVD inVE =
        some (if wantCont == dir then armT else armE, inVD + hdrStepCount hdr, ie') ∧
      VEnvOk (hdrPushTys hdr Γ) Γ' (inVD + hdrStepCount hdr) outVD ie'
        (hdrPushVals hdr hv vs) vs' ∧
      NoneDeadFlat s (inVD + hdrStepCount hdr) ie' ∧
      (if wantCont == dir then armT else armE).wfCheck (hdrPushTys hdr Γ) Δ = true
  | [], _, _, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, (), _,
      hvh, _, hnd, hV, _, hwf => by
    cases tf with
    | jnz c armT' armE' =>
      dsimp only [validateHdrFlat] at hvh; simp only [pure, Option.some.injEq] at hvh
      obtain ⟨_, rfl, rfl, _⟩ := hvh
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      exact ⟨_, rfl, hV, hnd,
        by cases wantCont <;> cases dir <;> first | exact hwf.1.2 | exact hwf.2⟩
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh
  | .let_ dts :: ss, ms, params, tf, Γ, Γ', Δ, inVD, outVD, inLD, inVE, inLEb, vs, vs',
      sh, s, armT, armE, nv', (ys, hv_rest), tl, hvh, hchk, hnd, hV, hlat, hwf => by
    cases tf with
    | let_ op k =>
      rename_i dts'
      dsimp only [validateHdrFlat] at hvh
      cases hdec : tysDecEq dts dts' with
      | isFalse => rw [hdec] at hvh; cases hvh
      | isTrue heq =>
        subst heq; rw [tysDecEq_self_isTrue] at hvh; dsimp only at hvh
        cases hsaf : isSafeHdrOp op.code with
        | false => rw [hsaf] at hvh; cases hvh
        | true =>
          simp only [hsaf, ↓reduceIte] at hvh
          rcases Option.bind_eq_some_iff.1 hvh with ⟨⟨sh', t', e', nv''⟩, hvh', hres⟩
          simp only [pure, Option.some.injEq] at hres
          obtain ⟨_, rfl, rfl, _⟩ := hres
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          dsimp only [checkDeadStepMasks] at hchk; simp only [Bool.and_eq_true] at hchk
          dsimp only [hdrSelect] at hlat
          obtain ⟨hlat1, hlat2⟩ := LevelsAt.split (filterTys dts (ms.headD [])) hlat
          have hV1 := hV.push_widen dts (ms.headD [])
            (LoopRotate.tupSplit (filterTys dts (ms.headD [])) params).1 ys hlat1
          have hnd1 := hnd.push_widen dts (ms.headD [])
            (LoopRotate.tupSplit (filterTys dts (ms.headD [])) params).1 hchk.1
          obtain ⟨ie', hpeel, hVo, hndo, hwfo⟩ :=
            hdrPeelFlat_wp_env dir wantCont ss ms.tail
              (LoopRotate.tupSplit (filterTys dts (ms.headD [])) params).2 k hv_rest tl
              hvh' hchk.2 hnd1 hV1 hlat2 hwf.2
          refine ⟨ie', ?_, ?_, ?_, hwfo⟩
          · dsimp only [hdrPeelFlat, hdrStepCount, HdrStep.tys]; rw [tysDecEq_self_isTrue]
            simpa only [Nat.add_assoc] using hpeel
          · dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys]
            simpa only [Nat.add_assoc] using hVo
          · dsimp only [hdrStepCount, HdrStep.tys]; simpa only [Nat.add_assoc] using hndo
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh
  | .load t :: ss, ms, params, tf, Γ, Γ', Δ, inVD, outVD, inLD, inVE, inLEb, vs, vs',
      sh, s, armT, armE, nv', ((v, ()), hv_rest), tl, hvh, hchk, hnd, hV, hlat, hwf => by
    cases tf with
    | load t' a k =>
      dsimp only [validateHdrFlat] at hvh
      cases hdec : tyDecEq t t' with
      | isFalse => rw [hdec] at hvh; cases hvh
      | isTrue heq =>
        subst heq; rw [tyDecEq_self_isTrue] at hvh; dsimp only at hvh
        rcases Option.bind_eq_some_iff.1 hvh with ⟨⟨sh', t', e', nv''⟩, hvh', hres⟩
        simp only [pure, Option.some.injEq] at hres
        obtain ⟨_, rfl, rfl, _⟩ := hres
        dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
        dsimp only [checkDeadStepMasks] at hchk; simp only [Bool.and_eq_true] at hchk
        dsimp only [hdrSelect] at hlat
        obtain ⟨hlat1, hlat2⟩ := LevelsAt.split (filterTys [t] (ms.headD [])) hlat
        have hV1 : VEnvOk (t :: Γ) Γ' (inVD + 1) outVD
            (inVE.insert inVD ⟨t, (tupWiden [t] (ms.headD [])
              (LoopRotate.tupSplit (filterTys [t] (ms.headD [])) params).1).1⟩)
            (⟨t, v⟩ :: vs) vs' :=
          hV.push_widen [t] (ms.headD [])
            (LoopRotate.tupSplit (filterTys [t] (ms.headD [])) params).1 (v, ()) hlat1
        have hnd1 : NoneDeadFlat s (inVD + 1)
            (inVE.insert inVD ⟨t, (tupWiden [t] (ms.headD [])
              (LoopRotate.tupSplit (filterTys [t] (ms.headD [])) params).1).1⟩) :=
          hnd.push_widen [t] (ms.headD [])
            (LoopRotate.tupSplit (filterTys [t] (ms.headD [])) params).1 hchk.1
        obtain ⟨ie', hpeel, hVo, hndo, hwfo⟩ :=
          hdrPeelFlat_wp_env dir wantCont ss ms.tail
            (LoopRotate.tupSplit (filterTys [t] (ms.headD [])) params).2 k hv_rest tl
            hvh' hchk.2 hnd1 hV1 hlat2 hwf.2
        refine ⟨ie', ?_, ?_, ?_, hwfo⟩
        · dsimp only [hdrPeelFlat, hdrStepCount, HdrStep.tys]
          rw [tyDecEq_self_isTrue]; simpa only [List.length_singleton, Nat.add_assoc] using hpeel
        · dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys]
          simpa only [List.length_singleton, Nat.add_assoc] using hVo
        · dsimp only [hdrStepCount, HdrStep.tys]
          simpa only [List.length_singleton, Nat.add_assoc] using hndo
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh
  | .test tdir :: ss, ms, params, tf, Γ, Γ', Δ, inVD, outVD, inLD, inVE, inLEb, vs, vs',
      sh, s, armT, armE, nv', ((), hv_rest), tl, hvh, hchk, hnd, hV, hlat, hwf => by
    cases tf with
    | jnz c armT' armE' =>
      dsimp only [validateHdrFlat] at hvh
      rcases Option.bind_eq_some_iff.1 hvh with ⟨sx, _, hvh⟩
      rcases Option.bind_eq_some_iff.1 hvh with ⟨⟨sh', t', e', nv''⟩, hvh', hres⟩
      simp only [pure, Option.some.injEq] at hres
      obtain ⟨_, rfl, rfl, _⟩ := hres
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [checkDeadStepMasks, checkDeadMask, HdrStep.tys, List.length_nil] at hchk
      simp only [Bool.true_and, Nat.add_zero] at hchk
      have hwf_arm : (if tdir then armT' else armE').wfCheck Γ Δ = true := by
        cases tdir <;> first | exact hwf.2 | exact hwf.1.2
      obtain ⟨ie', hpeel, hVo, hndo, hwfo⟩ :=
        hdrPeelFlat_wp_env dir wantCont ss ms.tail params (if tdir then armT' else armE')
          hv_rest tl hvh' hchk hnd hV hlat hwf_arm
      refine ⟨ie', ?_, ?_, ?_, hwfo⟩
      · dsimp only [hdrPeelFlat, hdrStepCount, HdrStep.tys, List.length_nil]
        simpa only [Nat.zero_add] using hpeel
      · dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys, List.length_nil]
        simpa only [Nat.zero_add] using hVo
      · dsimp only [hdrStepCount, HdrStep.tys, List.length_nil]
        simpa only [Nat.zero_add] using hndo
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh

private theorem hdrEmitFlat_wp (Γ₀ : Env) {rs tailC tailX : List Ty} (Q : Post rs) (X : XPost)
    (dir : Bool) (tc : Tup (Arg K) tailC) (tx : Tup (Arg K) tailX)
    (vc : Tup Val tailC) (vx : Tup Val tailX) :
    (hdr : HdrPlan) → (cMs xMs : List (List Bool)) →
    (tf : TFlat rs) →
    {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} →
    {inLEb : Trie ((ts : List Ty) × BoolL ts)} →
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    {vs vs' : List ((t : Ty) × Val t)} → {ls ls' : List ((ts : List Ty) × Cont ts)} →
    {sh : Trie Unit} → {armT armE : TFlat rs} → {nv' : Nat} →
    validateHdrFlat hdr tf inVD inLD inLEb = some (sh, armT, armE, nv') →
    NoneDeadFlat sh inVD inVE →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls' →
    tf.wfCheck Γ Δ = true →
    checkArgs Γ' (idxArgs outVD tc) = true →
    (∃ tc', denoteArgs vs' (idxArgs outVD tc) = some tc' ∧ vals tc' = vc) →
    checkArgs Γ' (idxArgs outVD tx) = true →
    (∃ tx', denoteArgs vs' (idxArgs outVD tx) = some tx' ∧ vals tx' = vx) →
    (kC : Nat → Tup (Arg K) (stepMasksSig hdr cMs tailC) → TFlat rs) →
    (kX : TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
      Tup (Arg K) (stepMasksSig hdr xMs tailX) → TFlat rs) →
    (∀ (Γ2 : List Ty) (vs2 : List ((t : Ty) × Val t))
      (rotArgs : Tup (Arg K) (stepMasksSig hdr cMs tailC)) (hv : HdrVals hdr) (m' : Mem 64),
      CtxTypes Γ2 vs2 → VExtends Γ' Γ2 → VExtendsVal vs' vs2 →
      checkArgs Γ2 (idxArgs Γ2.length rotArgs) = true →
      (∃ ra', denoteArgs vs2 (idxArgs Γ2.length rotArgs) = some ra' ∧
        vals ra' = hdrSelect hdr cMs hv vc) →
      wp Γ₀ Q X (denote Val Cont (if dir then armT else armE) (hdrPushVals hdr hv vs) ls) m' →
      wp Γ₀ Q X (denote Val Cont (kC Γ2.length rotArgs) vs2 ls') m') →
    (∀ (Γ2 : List Ty) (vs2 : List ((t : Ty) × Val t))
      (ie : Trie ((t : Ty) × OptArg K t))
      (exArgs : Tup (Arg K) (stepMasksSig hdr xMs tailX)) (hv : HdrVals hdr) (m' : Mem 64),
      CtxTypes Γ2 vs2 → VExtends Γ' Γ2 → VExtendsVal vs' vs2 →
      VEnvOk (hdrPushTys hdr Γ) Γ2 (inVD + hdrStepCount hdr) Γ2.length ie
        (hdrPushVals hdr hv vs) vs2 →
      (∀ s₂, NoneDeadFlat s₂ inVD inVE → NoneDeadFlat s₂ (inVD + hdrStepCount hdr) ie) →
      (if dir then armE else armT).wfCheck (hdrPushTys hdr Γ) Δ = true →
      checkArgs Γ2 (idxArgs Γ2.length exArgs) = true →
      (∃ xa', denoteArgs vs2 (idxArgs Γ2.length exArgs) = some xa' ∧
        vals xa' = hdrSelect hdr xMs hv vx) →
      wp Γ₀ Q X (denote Val Cont (if dir then armE else armT) (hdrPushVals hdr hv vs) ls) m' →
      wp Γ₀ Q X (denote Val Cont
        (kX (if dir then armE else armT) (inVD + hdrStepCount hdr) ie Γ2.length exArgs)
        vs2 ls') m') →
    (m : Mem 64) →
    wp Γ₀ Q X (denote Val Cont tf vs ls) m →
    wp Γ₀ Q X (denote Val Cont
      (hdrEmitFlat dir tc tx hdr cMs xMs tf inVD inVE inLD inLE outVD outLD kC kX) vs' ls') m
  | [], _, _, tf, Γ, Γ', _, _, inVD, outVD, _, _, inVE, _, _, vs, vs', ls, ls', _, _, _, _,
      hvh, hnd, hV, _, hwf, htc, hd_tc, htx, hd_tx, kC, kX, hkC, hkX, m, h => by
    cases tf with
    | jnz c armT' armE' =>
      dsimp only [validateHdrFlat] at hvh; simp only [pure, Option.some.injEq] at hvh
      obtain ⟨rfl, rfl, rfl, _⟩ := hvh
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      obtain ⟨c₁, hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
      obtain ⟨c₂, hdc', hv⟩ :=
        denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ c) c₁ hdc
      have hVd : Γ'.length = outVD := hV.2.2.1
      rw [← hVd] at htc hd_tc htx hd_tx
      dsimp only [hdrEmitFlat, denote] at h ⊢
      rw [hdc] at h
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [denote]; rw [hdc']
        dsimp only [wp] at h ⊢; rw [hv]
        refine ⟨fun ht => ?_, fun hf => ?_⟩
        · rw [← hVd]
          exact hkX Γ' vs' inVE tx () m hV.2.2.2.1 (PassFlatKit.LvlExtends.refl Γ')
            (PassFlatKit.LvlExtends.refl vs') (hVd ▸ hV) (fun _ h0 => h0) hwf.1.2 htx hd_tx
            (h.1 ht)
        · rw [← hVd]
          exact hkC Γ' vs' tc () m hV.2.2.2.1 (PassFlatKit.LvlExtends.refl Γ')
            (PassFlatKit.LvlExtends.refl vs') htc hd_tc (h.2 hf)
      · simp only [↓reduceIte]; dsimp only [denote]; rw [hdc']
        dsimp only [wp] at h ⊢; rw [hv]
        refine ⟨fun ht => ?_, fun hf => ?_⟩
        · rw [← hVd]
          exact hkC Γ' vs' tc () m hV.2.2.2.1 (PassFlatKit.LvlExtends.refl Γ')
            (PassFlatKit.LvlExtends.refl vs') htc hd_tc (h.1 ht)
        · rw [← hVd]
          exact hkX Γ' vs' inVE tx () m hV.2.2.2.1 (PassFlatKit.LvlExtends.refl Γ')
            (PassFlatKit.LvlExtends.refl vs') (hVd ▸ hV) (fun _ h0 => h0) hwf.2 htx hd_tx
            (h.2 hf)
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh
  | .let_ dts :: ss, cMs, xMs, tf, Γ, Γ', Δ, Δ', inVD, outVD, inLD, outLD, inVE, inLEb, inLE,
      vs, vs', ls, ls', sh, armT, armE, nv', hvh, hnd, hV, hL, hwf, htc, hd_tc, htx, hd_tx,
      kC, kX, hkC, hkX, m, h => by
    cases tf with
    | let_ op k =>
      rename_i dts'
      cases op with | mk code args =>
      dsimp only [validateHdrFlat] at hvh
      cases hdec : tysDecEq dts dts' with
      | isFalse => rw [hdec] at hvh; cases hvh
      | isTrue heq =>
        subst heq; rw [tysDecEq_self_isTrue] at hvh; dsimp only at hvh
        cases hsaf : isSafeHdrOp code with
        | false => rw [hsaf] at hvh; cases hvh
        | true =>
          simp only [hsaf, ↓reduceIte] at hvh
          rcases Option.bind_eq_some_iff.1 hvh with ⟨⟨sh', t', e', nv''⟩, hvh', hres⟩
          simp only [pure, Option.some.injEq] at hres
          obtain ⟨rfl, rfl, rfl, _⟩ := hres
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
          obtain ⟨args₂, hda', hv⟩ :=
            denoteArgs_flatOpt_resolve hV hnd hwf.1 (argsInTrie_addArgKeys _ _ args) args₁ hda
          dsimp only [hdrEmitFlat]; rw [tysDecEq_self_isTrue]; dsimp only [denote] at h ⊢
          rw [hda] at h; rw [hda']; dsimp only [wp, Op.wp] at h ⊢; rw [hv]
          refine OpCode.wp_mono code _ (fun r hr => ?_) h
          have hVd : Γ'.length = outVD := hV.2.2.1
          have hlen1 : (pushTypes dts Γ').length = outVD + dts.length := by
            rw [length_pushTypes, hVd]
          have hExt1 : VExtends Γ' (pushTypes dts Γ') :=
            PassFlatKit.LvlExtends.pushTypes_right dts Γ'
          have hVExt1 : VExtendsVal vs' (pushTup r vs') :=
            PassFlatKit.LvlExtends.pushTup_right r vs'
          have htc1 : checkArgs (pushTypes dts Γ') (idxArgs (outVD + dts.length) tc) = true := by
            rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hVd ▸ htc)
          have htx1 : checkArgs (pushTypes dts Γ') (idxArgs (outVD + dts.length) tx) = true := by
            rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hVd ▸ htx)
          have hd_tc1 : ∃ tc', denoteArgs (pushTup r vs') (idxArgs (outVD + dts.length) tc) =
              some tc' ∧ vals tc' = vc := by
            obtain ⟨tc', h1, h2⟩ := hd_tc
            have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hV.2.2.2.1
            have hlen1' : (pushTypes dts Γ').length = (pushTup r vs').length :=
              ctxTypes_len_eq (ctxTypes_pushTup hV.2.2.2.1 r)
            refine ⟨tc', ?_, h2⟩
            rw [← hlen1, hlen1']; exact denoteArgs_idxArgs_ext hVExt1 (by rwa [← hlen', hVd])
          have hd_tx1 : ∃ tx', denoteArgs (pushTup r vs') (idxArgs (outVD + dts.length) tx) =
              some tx' ∧ vals tx' = vx := by
            obtain ⟨tx', h1, h2⟩ := hd_tx
            have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hV.2.2.2.1
            have hlen1' : (pushTypes dts Γ').length = (pushTup r vs').length :=
              ctxTypes_len_eq (ctxTypes_pushTup hV.2.2.2.1 r)
            refine ⟨tx', ?_, h2⟩
            rw [← hlen1, hlen1']; exact denoteArgs_idxArgs_ext hVExt1 (by rwa [← hlen', hVd])
          have hlat1 : LevelsAt (pushTypes dts Γ') (pushTup r vs') (Tup.levels dts outVD) r :=
            hVd ▸ LevelsAt.of_pushTup hV.2.2.2.1 r
          refine hdrEmitFlat_wp Γ₀ Q X dir tc tx vc vx ss cMs.tail xMs.tail k hvh'
            ((hnd.sub (TrieSub.addArgKeys _ _)).push_someVars (Tup.levels dts outVD))
            (hV.push_fresh r) (hL.push_Vout r) hwf.2 htc1 hd_tc1 htx1 hd_tx1 _ _
            (fun Γ2 vs2 rest hv_rest m' hΓ2 hE2 hVE2 hrest hda_rest hwC => ?_)
            (fun Γ2 vs2 ie rest hv_rest m' hΓ2 hE2 hVE2 hV2 hnd2 hwf2 hrest hda_rest hwX => ?_)
            m hr
          · have hlat2 := hlat1.ext (ctxTypes_pushTup hV.2.2.2.1 r) hΓ2 hE2 hVE2
            have hc_ys := checkArgs_tupSelectArgs dts (cMs.headD []) hlat2.wf.toArgTup_checkArgs
            obtain ⟨ys', hd_ys, hvy⟩ := hlat2.toArgTup_denoteArgs
            obtain ⟨ra', hd_r, hvr⟩ := hda_rest
            refine hkC Γ2 vs2 _ (r, hv_rest) m' hΓ2 (hExt1.trans hE2) (hVExt1.trans hVE2)
              (by rw [idxArgs_tupAppend, checkArgs_tupAppend, hc_ys, hrest]; rfl)
              ⟨_, (by
                rw [idxArgs_tupAppend]
                exact denoteArgs_tupAppend vs2
                  (denoteArgs_tupSelectArgs dts (cMs.headD []) hd_ys) hd_r),
                (by rw [vals_tupAppend, vals_tupSelectArgs, hvy, hvr]; rfl)⟩
              hwC
          · have hlat2 := hlat1.ext (ctxTypes_pushTup hV.2.2.2.1 r) hΓ2 hE2 hVE2
            have hc_ys := checkArgs_tupSelectArgs dts (xMs.headD []) hlat2.wf.toArgTup_checkArgs
            obtain ⟨ys', hd_ys, hvy⟩ := hlat2.toArgTup_denoteArgs
            obtain ⟨xa', hd_x, hvx⟩ := hda_rest
            rw [show inVD + dts.length + hdrStepCount ss =
              inVD + hdrStepCount (.let_ dts :: ss) by
              dsimp only [hdrStepCount, HdrStep.tys]; omega]
            refine hkX Γ2 vs2 ie _ (r, hv_rest) m' hΓ2 (hExt1.trans hE2) (hVExt1.trans hVE2)
              (by dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys]
                  simpa only [Nat.add_assoc] using hV2)
              (fun s₂ h0 => by
                dsimp only [hdrStepCount, HdrStep.tys]
                simpa only [Nat.add_assoc] using hnd2 s₂ (h0.push_someVars (Tup.levels dts outVD)))
              hwf2
              (by rw [idxArgs_tupAppend, checkArgs_tupAppend, hc_ys, hrest]; rfl)
              ⟨_, (by
                rw [idxArgs_tupAppend]
                exact denoteArgs_tupAppend vs2
                  (denoteArgs_tupSelectArgs dts (xMs.headD []) hd_ys) hd_x),
                (by rw [vals_tupAppend, vals_tupSelectArgs, hvy, hvx]; rfl)⟩
              hwX
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh
  | .load t :: ss, cMs, xMs, tf, Γ, Γ', Δ, Δ', inVD, outVD, inLD, outLD, inVE, inLEb, inLE,
      vs, vs', ls, ls', sh, armT, armE, nv', hvh, hnd, hV, hL, hwf, htc, hd_tc, htx, hd_tx,
      kC, kX, hkC, hkX, m, h => by
    cases tf with
    | load t' a k =>
      dsimp only [validateHdrFlat] at hvh
      cases hdec : tyDecEq t t' with
      | isFalse => rw [hdec] at hvh; cases hvh
      | isTrue heq =>
        subst heq; rw [tyDecEq_self_isTrue] at hvh; dsimp only at hvh
        rcases Option.bind_eq_some_iff.1 hvh with ⟨⟨sh', t', e', nv''⟩, hvh', hres⟩
        simp only [pure, Option.some.injEq] at hres
        obtain ⟨rfl, rfl, rfl, _⟩ := hres
        dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
        obtain ⟨a₁, hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1
        obtain ⟨a₂, hda', hv⟩ :=
          denoteArg_flatOpt_resolve hV hnd hwf.1 (argInTrie_addArgKey _ _ a) a₁ hda
        dsimp only [hdrEmitFlat]; rw [tyDecEq_self_isTrue]; dsimp only [denote] at h ⊢
        rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]
        rcases h with ⟨v, hld, hk⟩
        refine ⟨v, hld, ?_⟩
        have hVd : Γ'.length = outVD := hV.2.2.1
        have hlen1 : (t :: Γ').length = outVD + 1 := by rw [List.length_cons, hVd]
        have hExt1 : VExtends Γ' (t :: Γ') := PassFlatKit.LvlExtends.cons_right t Γ'
        have hVExt1 : VExtendsVal vs' (⟨t, v⟩ :: vs') :=
          PassFlatKit.LvlExtends.cons_right ⟨t, v⟩ vs'
        have htc1 : checkArgs (t :: Γ') (idxArgs (outVD + 1) tc) = true := by
          rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hVd ▸ htc)
        have htx1 : checkArgs (t :: Γ') (idxArgs (outVD + 1) tx) = true := by
          rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hVd ▸ htx)
        have hd_tc1 : ∃ tc', denoteArgs (⟨t, v⟩ :: vs') (idxArgs (outVD + 1) tc) = some tc' ∧
            vals tc' = vc := by
          obtain ⟨tc', h1, h2⟩ := hd_tc
          have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hV.2.2.2.1
          have hlen1' : (t :: Γ').length = (⟨t, v⟩ :: vs').length :=
            ctxTypes_len_eq (.cons hV.2.2.2.1)
          refine ⟨tc', ?_, h2⟩
          rw [← hlen1, hlen1']; exact denoteArgs_idxArgs_ext hVExt1 (by rwa [← hlen', hVd])
        have hd_tx1 : ∃ tx', denoteArgs (⟨t, v⟩ :: vs') (idxArgs (outVD + 1) tx) = some tx' ∧
            vals tx' = vx := by
          obtain ⟨tx', h1, h2⟩ := hd_tx
          have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hV.2.2.2.1
          have hlen1' : (t :: Γ').length = (⟨t, v⟩ :: vs').length :=
            ctxTypes_len_eq (.cons hV.2.2.2.1)
          refine ⟨tx', ?_, h2⟩
          rw [← hlen1, hlen1']; exact denoteArgs_idxArgs_ext hVExt1 (by rwa [← hlen', hVd])
        have hV1 : VEnvOk (t :: Γ) (t :: Γ') (inVD + 1) (outVD + 1)
            (inVE.insert inVD ⟨t, some (.var outVD)⟩) (⟨t, v⟩ :: vs) (⟨t, v⟩ :: vs') :=
          hV.push_fresh (ts := [t]) (v, ())
        have hL1 : LEnvWp Γ₀ Q X (t :: Γ') (⟨t, v⟩ :: vs') Δ Δ' inLD outLD inLEb inLE ls ls' :=
          hL.push_Vout (ts := [t]) (v, ())
        have hlat1 : LevelsAt (t :: Γ') (⟨t, v⟩ :: vs') (Tup.levels [t] outVD) (v, ()) :=
          hVd ▸ LevelsAt.of_pushTup hV.2.2.2.1 (ts := [t]) (v, ())
        refine hdrEmitFlat_wp Γ₀ Q X dir tc tx vc vx ss cMs.tail xMs.tail k hvh'
          ((hnd.sub (TrieSub.addArgKey _ _)).cons_some (.var outVD))
          hV1 hL1 hwf.2 htc1 hd_tc1 htx1 hd_tx1 _ _
          (fun Γ2 vs2 rest hv_rest m' hΓ2 hE2 hVE2 hrest hda_rest hwC => ?_)
          (fun Γ2 vs2 ie rest hv_rest m' hΓ2 hE2 hVE2 hV2 hnd2 hwf2 hrest hda_rest hwX => ?_)
          m hk
        · have hlat2 := hlat1.ext (.cons hV.2.2.2.1) hΓ2 hE2 hVE2
          have hc_ys := checkArgs_tupSelectArgs [t] (cMs.headD []) hlat2.wf.toArgTup_checkArgs
          obtain ⟨ys', hd_ys, hvy⟩ := hlat2.toArgTup_denoteArgs
          dsimp only [Tup.levels, toArgTup] at hc_ys hd_ys
          obtain ⟨ra', hd_r, hvr⟩ := hda_rest
          refine hkC Γ2 vs2 _ ((v, ()), hv_rest) m' hΓ2 (hExt1.trans hE2) (hVExt1.trans hVE2)
            (by rw [idxArgs_tupAppend, checkArgs_tupAppend, hc_ys, hrest]; rfl)
            ⟨_, (by
              rw [idxArgs_tupAppend]
              exact denoteArgs_tupAppend vs2
                (denoteArgs_tupSelectArgs [t] (cMs.headD []) hd_ys) hd_r),
              (by rw [vals_tupAppend, vals_tupSelectArgs, hvy, hvr]; rfl)⟩
            hwC
        · have hlat2 := hlat1.ext (.cons hV.2.2.2.1) hΓ2 hE2 hVE2
          have hc_ys := checkArgs_tupSelectArgs [t] (xMs.headD []) hlat2.wf.toArgTup_checkArgs
          obtain ⟨ys', hd_ys, hvy⟩ := hlat2.toArgTup_denoteArgs
          dsimp only [Tup.levels, toArgTup] at hc_ys hd_ys
          obtain ⟨xa', hd_x, hvx⟩ := hda_rest
          rw [show inVD + 1 + hdrStepCount ss = inVD + hdrStepCount (.load t :: ss) by
            dsimp only [hdrStepCount, HdrStep.tys, List.length_singleton]; omega]
          refine hkX Γ2 vs2 ie _ ((v, ()), hv_rest) m' hΓ2 (hExt1.trans hE2) (hVExt1.trans hVE2)
            (by dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys]
                simpa only [List.length_singleton, Nat.add_assoc] using hV2)
            (fun s₂ h0 => by
              dsimp only [hdrStepCount, HdrStep.tys]
              simpa only [List.length_singleton, Nat.add_assoc] using
                hnd2 s₂ (h0.cons_some (.var outVD)))
            hwf2
            (by rw [idxArgs_tupAppend, checkArgs_tupAppend, hc_ys, hrest]; rfl)
            ⟨_, (by
              rw [idxArgs_tupAppend]
              exact denoteArgs_tupAppend vs2
                (denoteArgs_tupSelectArgs [t] (xMs.headD []) hd_ys) hd_x),
              (by rw [vals_tupAppend, vals_tupSelectArgs, hvy, hvx]; rfl)⟩
            hwX
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh
  | .test tdir :: ss, cMs, xMs, tf, Γ, Γ', Δ, Δ', inVD, outVD, inLD, outLD, inVE, inLEb, inLE,
      vs, vs', ls, ls', sh, armT, armE, nv', hvh, hnd, hV, hL, hwf, htc, hd_tc, htx, hd_tx,
      kC, kX, hkC, hkX, m, h => by
    cases tf with
    | jnz c armT' armE' =>
      dsimp only [validateHdrFlat] at hvh
      rcases Option.bind_eq_some_iff.1 hvh with ⟨sx, hvx_leaf, hvh⟩
      rcases Option.bind_eq_some_iff.1 hvh with ⟨⟨sh', t', e', nv''⟩, hvh', hres⟩
      simp only [pure, Option.some.injEq] at hres
      obtain ⟨rfl, rfl, rfl, _⟩ := hres
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      obtain ⟨c₁, hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
      obtain ⟨c₂, hdc', hv⟩ :=
        denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ c) c₁ hdc
      have hnd_sx := hnd.sub ((TrieSub.union_left _ _).trans (TrieSub.addArgKey _ _))
      have hnd_sh := hnd.sub ((TrieSub.union_right _ _).trans (TrieSub.addArgKey _ _))
      dsimp only [hdrEmitFlat, denote] at h ⊢
      rw [hdc] at h
      cases tdir
      · simp only [Bool.false_eq_true, ↓reduceIte] at hvx_leaf hvh' ⊢; dsimp only [denote]
        rw [hdc']; dsimp only [wp] at h ⊢; rw [hv]
        refine ⟨fun ht => flatExprFlat_wp Γ₀ Q X armT' hvx_leaf hnd_sx hV hL hwf.1.2 m (h.1 ht),
          fun hf => hdrEmitFlat_wp Γ₀ Q X dir tc tx vc vx ss cMs.tail xMs.tail armE'
            hvh' hnd_sh hV hL hwf.2 htc hd_tc htx hd_tx kC kX
            (fun Γ2 vs2 ra hv_r m' hΓ2 hE2 hVE2 hra hd_r hwC =>
              hkC Γ2 vs2 ra ((), hv_r) m' hΓ2 hE2 hVE2 hra hd_r hwC)
            (fun Γ2 vs2 ie xa hv_r m' hΓ2 hE2 hVE2 hV2 hnd2 hwf2 hxa hd_x hwX => by
              rw [show inVD + hdrStepCount ss = inVD + hdrStepCount (.test false :: ss) by
                dsimp only [hdrStepCount, HdrStep.tys, List.length_nil]; omega]
              exact hkX Γ2 vs2 ie xa ((), hv_r) m' hΓ2 hE2 hVE2
                (by dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys,
                      List.length_nil]
                    simpa only [Nat.zero_add] using hV2)
                (fun s₂ h0 => by
                  dsimp only [hdrStepCount, HdrStep.tys, List.length_nil]
                  simpa only [Nat.zero_add] using hnd2 s₂ h0)
                hwf2 hxa hd_x hwX)
            m (h.2 hf)⟩
      · simp only [↓reduceIte] at hvx_leaf hvh' ⊢; dsimp only [denote]
        rw [hdc']; dsimp only [wp] at h ⊢; rw [hv]
        refine ⟨fun ht => hdrEmitFlat_wp Γ₀ Q X dir tc tx vc vx ss cMs.tail xMs.tail armT'
            hvh' hnd_sh hV hL hwf.1.2 htc hd_tc htx hd_tx kC kX
            (fun Γ2 vs2 ra hv_r m' hΓ2 hE2 hVE2 hra hd_r hwC =>
              hkC Γ2 vs2 ra ((), hv_r) m' hΓ2 hE2 hVE2 hra hd_r hwC)
            (fun Γ2 vs2 ie xa hv_r m' hΓ2 hE2 hVE2 hV2 hnd2 hwf2 hxa hd_x hwX => by
              rw [show inVD + hdrStepCount ss = inVD + hdrStepCount (.test true :: ss) by
                dsimp only [hdrStepCount, HdrStep.tys, List.length_nil]; omega]
              exact hkX Γ2 vs2 ie xa ((), hv_r) m' hΓ2 hE2 hVE2
                (by dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys,
                      List.length_nil]
                    simpa only [Nat.zero_add] using hV2)
                (fun s₂ h0 => by
                  dsimp only [hdrStepCount, HdrStep.tys, List.length_nil]
                  simpa only [Nat.zero_add] using hnd2 s₂ h0)
                hwf2 hxa hd_x hwX)
            m (h.1 ht),
          fun hf => flatExprFlat_wp Γ₀ Q X armE' hvx_leaf hnd_sx hV hL hwf.2 m (h.2 hf)⟩
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh

/-! ## 4. Shared Rotated Loop Emitter & `.groupRot` / `.groupRotJoin` WP Lemmas -/

private abbrev RotWpFlatOk (allowP : Bool) (p : RotPlan) : Prop :=
  ∀ {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (tf : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls' : List ((ts : List Ty) × Cont ts)}
    {s : Trie Unit},
    validateRotPlanWithFlat allowP p tf inVD inLD inLEb = some s →
    NoneDeadFlat s inVD inVE →
    VEnvOk Γ Γ' inVD outVD inVE vs vs' →
    LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls' →
    tf.wfCheck Γ Δ = true → (m : Mem 64) →
    wp Γ₀ Q X (denote Val Cont tf vs ls) m →
    wp Γ₀ Q X (denote Val Cont
      (rewriteRotWithFlat allowP p tf inVD inVE inLD inLE outVD outLD) vs' ls') m

private theorem emitRotLoop_wp (Γ₀ : Env) {rs ts : List Ty} (Q : Post rs) (X : XPost)
    (allowHdr : Bool) (hdr : HdrPlan) (contMasks : List (List Bool))
    (entryP : RotPlan) (ih_entry : RotWpFlatOk allowHdr entryP)
    (bSrc k b0_part b0_full : TFlat rs)
    (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ_l : List (List Ty)} {inVD outVD inLD outLD_l : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls_l : List ((ts : List Ty) × Cont ts)}
    {se : Trie Unit}
    (hvE : validateRotPlanWithFlat allowHdr entryP k inVD (inLD + 1)
      (inLEb.insert inLD ⟨ts, true⟩) = some se)
    (hnd_se : NoneDeadFlat se inVD inVE)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL_l : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_l inLD outLD_l inLEb inLE ls ls_l)
    (hk_wf : k.wfCheck Γ (ts :: Δ) = true)
    (hBody : ∀ (Δ_loop : List (List Ty)) (ls_loop : List ((ts : List Ty) × Cont ts))
      (J_rot : Cont (rotSig hdr contMasks ts)) (J_src : Cont ts),
      CtxTypes Δ_loop ls_loop →
      LExtends Δ_l Δ_loop → LExtendsCont ls_l ls_loop →
      outLD_l < Δ_loop.length →
      lookupL ls_loop (rotSig hdr contMasks ts) (ls_loop.length - 1 - outLD_l) = some J_rot →
      LEnvWp Γ₀ Q X Γ' vs' (ts :: Δ) Δ_loop (inLD + 1)
        (if isPartialMasks hdr contMasks then outLD_l + 2 else outLD_l + 1)
        (inLEb.insert inLD ⟨ts, true⟩)
        (inLE.insert inLD ⟨ts,
          if isPartialMasks hdr contMasks then
            .expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)
          else .expand (mkHdrCont outLD_l)⟩)
        (⟨ts, J_src⟩ :: ls) ls_loop →
      (∀ p m', wp Γ₀ Q X (denote Val Cont
        (if isPartialMasks hdr contMasks then b0_part else b0_full)
        (pushTup p vs') ls_loop) m' → J_rot p m') →
      ∀ (xs : Tup Val ts) (m₀ : Mem 64),
        wp Γ₀ Q X (denote Val Cont bSrc (pushTup xs vs) (⟨ts, J_src⟩ :: ls)) m₀ →
        ∀ (Γc : List Ty) (Δc : List (List Ty))
          (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
          (args : Tup (Arg K) ts),
          CtxTypes Γc vsc → CtxTypes Δc lsc →
          VExtends Γ' Γc → VExtendsVal vs' vsc →
          LExtends Δ_loop Δc → LExtendsCont ls_loop lsc →
          checkArgs Γc (idxArgs Γc.length args) = true →
          ∀ (args' : Tup (Arg Val) ts),
            denoteArgs vsc (idxArgs Γc.length args) = some args' →
            vals args' = xs →
            wp Γ₀ Q X (denote Val Cont
              (mkHdrCont outLD_l Γc.length Δc.length args) vsc lsc) m₀)
    (m : Mem 64)
    (hw : wp Γ₀ Q X (denote Val Cont (.group (sig := [ts]) (.cons bSrc .nil) k) vs ls) m) :
    wp Γ₀ Q X (denote Val Cont
      (if isPartialMasks hdr contMasks then
        TFlat.group (sig := [rotSig hdr contMasks ts, ts])
          (.cons b0_part (.cons (mkHdrCont outLD_l (outVD + ts.length) (outLD_l + 2)
            (toArgTup (Tup.levels ts outVD))) .nil))
          (rewriteRotWithFlat allowHdr entryP k inVD inVE
            (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont outLD_l)⟩)
            outVD (outLD_l + 2))
      else
        TFlat.group (sig := [rotSig hdr contMasks ts]) (.cons b0_full .nil)
          (rewriteRotWithFlat allowHdr entryP k inVD inVE
            (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont outLD_l)⟩)
            outVD (outLD_l + 1))) vs' ls_l) m := by
  have hΔl : Δ_l.length = outLD_l := hL_l.2.2.1
  have hlen_l : Δ_l.length = ls_l.length := ctxTypes_len_eq hL_l.2.2.2.1
  have hL_l0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_l inLD Δ_l.length inLEb inLE ls ls_l := hΔl ▸ hL_l
  cases hpart : isPartialMasks hdr contMasks <;>
    (simp only [hpart, Bool.false_eq_true, ↓reduceIte] at hBody ⊢; dsimp only [denote, wp])
  · intro (J_rot, ()) hcl_rot
    dsimp only [denoteB, Closed, pushTup] at hcl_rot; replace hcl_rot := hcl_rot.1
    let Δ_loop := rotSig hdr contMasks ts :: Δ_l
    let ls_loop : List ((ts : List Ty) × Cont ts) := ⟨rotSig hdr contMasks ts, J_rot⟩ :: ls_l
    have hΔ_len : Δ_loop.length = outLD_l + 1 := by simp [Δ_loop, hΔl]
    have hLext1 : LExtends Δ_l Δ_loop := PassFlatKit.LvlExtends.cons_right _ Δ_l
    have hLcont1 : LExtendsCont ls_l ls_loop := PassFlatKit.LvlExtends.cons_right _ ls_l
    have hJr_lt : outLD_l < Δ_loop.length := by rw [hΔ_len]; omega
    have hJr_lk : lookupL ls_loop (rotSig hdr contMasks ts) (ls_loop.length - 1 - outLD_l) =
        some J_rot := by
      dsimp only [lookupL]
      rw [show ls_loop.length - 1 - outLD_l = 0 by
        simp only [ls_loop, List.length_cons, ← hlen_l, hΔl, Nat.add_sub_cancel, Nat.sub_self]]
      exact PassFlatKit.castListTy_self _ J_rot
    let J_src : Cont ts := fun xs m₀ =>
      ∀ (Γc : List Ty) (Δc : List (List Ty))
        (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
        (args : Tup (Arg K) ts),
        CtxTypes Γc vsc → CtxTypes Δc lsc →
        VExtends Γ' Γc → VExtendsVal vs' vsc →
        LExtends Δ_loop Δc → LExtendsCont ls_loop lsc →
        checkArgs Γc (idxArgs Γc.length args) = true →
        ∀ (args' : Tup (Arg Val) ts),
          denoteArgs vsc (idxArgs Γc.length args) = some args' →
          vals args' = xs →
          wp Γ₀ Q X (denote Val Cont
            (mkHdrCont outLD_l Γc.length Δc.length args) vsc lsc) m₀
    have hL_loop : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_loop inLD (outLD_l + 1) inLEb inLE ls ls_loop :=
      hΔ_len ▸ hL_l0.ext (.cons hL_l.2.2.2.1) (PassFlatKit.LvlExtends.refl Γ')
        (PassFlatKit.LvlExtends.refl vs') hLext1 hLcont1
    have hL_ex := hL_loop.cons true (.expand (mkHdrCont outLD_l)) J_src
      fun _ Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc hc args' hda m' hj =>
        hj Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc hc args' hda rfl
    dsimp only [denote, wp] at hw
    refine ih_entry k hvE hnd_se hV hL_ex hk_wf m (hw (J_src, ()) ?_)
    dsimp only [denoteB, Closed]
    exact ⟨fun xs m₀ hwb => hBody Δ_loop ls_loop J_rot J_src (.cons hL_l.2.2.2.1)
      hLext1 hLcont1 hJr_lt hJr_lk hL_ex hcl_rot xs m₀ hwb, trivial⟩
  · intro (J_rot, J_hdr, ()) hcl_both
    dsimp only [denoteB, Closed, pushTup] at hcl_both
    let Δ_loop := ts :: rotSig hdr contMasks ts :: Δ_l
    let ls_loop : List ((ts : List Ty) × Cont ts) :=
      ⟨ts, J_hdr⟩ :: ⟨rotSig hdr contMasks ts, J_rot⟩ :: ls_l
    have hΔ_len : Δ_loop.length = outLD_l + 2 := by simp [Δ_loop, hΔl]
    have hLext2 : LExtends Δ_l Δ_loop :=
      (PassFlatKit.LvlExtends.cons_right _ Δ_l).trans (PassFlatKit.LvlExtends.cons_right _ _)
    have hLcont2 : LExtendsCont ls_l ls_loop :=
      (PassFlatKit.LvlExtends.cons_right _ ls_l).trans (PassFlatKit.LvlExtends.cons_right _ _)
    have hJr_lt : outLD_l < Δ_loop.length := by rw [hΔ_len]; omega
    have hJr_lk : lookupL ls_loop (rotSig hdr contMasks ts) (ls_loop.length - 1 - outLD_l) =
        some J_rot := by
      dsimp only [lookupL]
      rw [show ls_loop.length - 1 - outLD_l = 1 by
        dsimp only [ls_loop, List.length_cons]; rw [← hlen_l, hΔl]; omega]
      exact PassFlatKit.castListTy_self _ J_rot
    let J_src : Cont ts := fun xs m₀ =>
      ∀ (Γc : List Ty) (Δc : List (List Ty))
        (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
        (args : Tup (Arg K) ts),
        CtxTypes Γc vsc → CtxTypes Δc lsc →
        VExtends Γ' Γc → VExtendsVal vs' vsc →
        LExtends Δ_loop Δc → LExtendsCont ls_loop lsc →
        checkArgs Γc (idxArgs Γc.length args) = true →
        ∀ (args' : Tup (Arg Val) ts),
          denoteArgs vsc (idxArgs Γc.length args) = some args' →
          vals args' = xs →
          wp Γ₀ Q X (denote Val Cont
            (mkHdrCont outLD_l Γc.length Δc.length args) vsc lsc) m₀
    have hL_loop : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_loop inLD (outLD_l + 2) inLEb inLE ls ls_loop :=
      hΔ_len ▸ hL_l0.ext (.cons (.cons hL_l.2.2.2.1)) (PassFlatKit.LvlExtends.refl Γ')
        (PassFlatKit.LvlExtends.refl vs') hLext2 hLcont2
    have hL_ex := hL_loop.cons true (.expand (mkHdrCont outLD_l)) J_src
      fun _ Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc hc args' hda m' hj =>
        hj Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc hc args' hda rfl
    have hL_ek := hL_loop.cons true (.expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)) J_src
      fun _ => ⟨⟨by omega, by rw [show outLD_l + 2 - 1 - (outLD_l + 1) = 0 by omega]; rfl,
        J_hdr, by
          dsimp only [lookupL]
          rw [show outLD_l + 2 - 1 - (outLD_l + 1) = 0 by omega]
          exact PassFlatKit.castListTy_self ts J_hdr, fun xs m₀ hj => by
            apply hcl_both.2.1 xs m₀
            have hlat := hV.2.2.1 ▸ LevelsAt.of_pushTup hV.2.2.2.1 xs
            have hlen1 : (pushTypes ts Γ').length = outVD + ts.length := by
              rw [length_pushTypes, hV.2.2.1]
            obtain ⟨a', hda', hva'⟩ := hlat.toArgTup_denoteArgs
            simpa only [hlen1, hΔ_len] using
              hj (pushTypes ts Γ') Δ_loop (pushTup xs vs') ls_loop
                (toArgTup (Tup.levels ts outVD))
                (ctxTypes_pushTup hV.2.2.2.1 xs) (.cons (.cons hL_l.2.2.2.1))
                (PassFlatKit.LvlExtends.pushTypes_right ts Γ')
                (PassFlatKit.LvlExtends.pushTup_right xs vs')
                (PassFlatKit.LvlExtends.refl Δ_loop) (PassFlatKit.LvlExtends.refl ls_loop)
                hlat.wf.toArgTup_checkArgs a' hda' hva'⟩,
        fun Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc hc args' hda m' hj =>
          hj Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc hc args' hda rfl⟩
    dsimp only [denote, wp] at hw
    refine ih_entry k hvE hnd_se hV hL_ex hk_wf m (hw (J_src, ()) ?_)
    dsimp only [denoteB, Closed]
    exact ⟨fun xs m₀ hwb => hBody Δ_loop ls_loop J_rot J_src (.cons (.cons hL_l.2.2.2.1))
      hLext2 hLcont2 hJr_lt hJr_lk hL_ek hcl_both.1 xs m₀ hwb, trivial⟩

private theorem rotBack_wp (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (contP : RotPlan) (ih_cont : ∀ allow', RotWpFlatOk allow' contP)
    {Γ₀ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} (b armT armE : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ_arm Δ_loop : List (List Ty)}
    {inVD outVD inLD outLD_l nLD_arm nv' : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb inLEb_hdr inLEb_arm : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (mkArmLE : RotLFlat rs ts → Trie ((ts : List Ty) × RotLFlat rs ts))
    {vs vs' : List ((t : Ty) × Val t)}
    {ls ls_arm ls_loop : List ((ts : List Ty) × Cont ts)}
    {sh sc : Trie Unit}
    (hvH : validateHdrFlat hdr b (inVD + ts.length) nLD_arm inLEb_hdr =
      some (sh, armT, armE, nv'))
    (hvC : validateRotPlanWithFlat (allowHdr || isPartialMasks hdr contMasks) contP
      (if dir then armT else armE) (inVD + ts.length + hdrStepCount hdr) nLD_arm inLEb_arm =
      some sc)
    (hchkC : checkDeadStepMasks (inVD + ts.length) sc hdr contMasks = true)
    (hnd_sc : NoneDeadFlat sc inVD inVE)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hb : b.wfCheck (pushTypes ts Γ) Δ_arm = true)
    (J_rot : Cont (rotSig hdr contMasks ts)) (J_src : Cont ts)
    (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs)
    (hL_back : LEnvWp Γ₀ Q X Γ' vs' (ts :: Δ) Δ_loop (inLD + 1)
      (if isPartialMasks hdr contMasks then outLD_l + 2 else outLD_l + 1)
      (inLEb.insert inLD ⟨ts, true⟩)
      (inLE.insert inLD ⟨ts,
        if isPartialMasks hdr contMasks then
          .expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)
        else .expand (mkHdrCont outLD_l)⟩)
      (⟨ts, J_src⟩ :: ls) ls_loop)
    {xs : Tup Val ts} {hv : HdrVals hdr} {m' : Mem 64}
    (hArmL : ∀ p : Tup Val (rotSig hdr contMasks ts),
      LevelsAt (pushTypes (rotSig hdr contMasks ts) Γ') (pushTup p vs')
        (splitTail hdr contMasks (Tup.levels (rotSig hdr contMasks ts) outVD)) xs →
      LEnvWp Γ₀ Q X (pushTypes (rotSig hdr contMasks ts) Γ') (pushTup p vs') (ts :: Δ) Δ_loop
        (inLD + 1) (if isPartialMasks hdr contMasks then outLD_l + 2 else outLD_l + 1)
        (inLEb.insert inLD ⟨ts, true⟩)
        (inLE.insert inLD ⟨ts,
          if isPartialMasks hdr contMasks then
            .expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)
          else .expand (mkHdrCont outLD_l)⟩)
        (⟨ts, J_src⟩ :: ls) ls_loop →
      LEnvWp Γ₀ Q X (pushTypes (rotSig hdr contMasks ts) Γ') (pushTup p vs') Δ_arm Δ_loop
        nLD_arm (if isPartialMasks hdr contMasks then outLD_l + 2 else outLD_l + 1)
        inLEb_arm
        (mkArmLE (if isPartialMasks hdr contMasks then
          .expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)
        else .expand (mkHdrCont outLD_l)))
        ls_arm ls_loop)
    (hcl_rot : ∀ p m', wp Γ₀ Q X (denote Val Cont
      (let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
        let xsRot := splitTail hdr contMasks rotParams
        if isPartialMasks hdr contMasks then
          match hdrPeelFlat dir true hdr contMasks rotParams b
              (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xsRot)) with
          | some (arm, iv', ie') =>
            rewriteRotWithFlat true contP arm iv' ie' nLD_arm
              (mkArmLE (.expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)))
              (outVD + (rotSig hdr contMasks ts).length) (outLD_l + 2)
          | none => .hlt
        else
          match hdrPeelFlat dir true hdr contMasks rotParams b
              (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xsRot)) with
          | some (arm, iv', ie') =>
            rewriteRotWithFlat allowHdr contP arm iv' ie' nLD_arm
              (mkArmLE (.expand (mkHdrCont outLD_l)))
              (outVD + (rotSig hdr contMasks ts).length) (outLD_l + 1)
          | none => .hlt)
      (pushTup p vs') ls_loop) m' → J_rot p m')
    (hwC : wp Γ₀ Q X (denote Val Cont (if dir then armT else armE)
      (hdrPushVals hdr hv (pushTup xs vs)) ls_arm) m') :
    J_rot (hdrSelect hdr contMasks hv xs) m' := by
  let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
  let xsRot := splitTail hdr contMasks rotParams
  let p := hdrSelect hdr contMasks hv xs
  apply hcl_rot p m'
  let Γ_b0 := pushTypes (rotSig hdr contMasks ts) Γ'
  let vs_b0 := pushTup p vs'
  have hlen_b0 : Γ_b0.length = outVD + (rotSig hdr contMasks ts).length := by
    rw [length_pushTypes, hV.2.2.1]
  have hpar : LevelsAt Γ_b0 vs_b0 rotParams p :=
    show LevelsAt Γ_b0 vs_b0 (Tup.levels (rotSig hdr contMasks ts) outVD) p from
      hV.2.2.1 ▸ LevelsAt.of_pushTup hV.2.2.2.1 p
  have hVext_b0 : VEnvOk Γ Γ_b0 inVD Γ_b0.length inVE vs vs_b0 :=
    (hV.2.2.1 ▸ hV).extend_out (ctxTypes_pushTup hV.2.2.2.1 p)
      (PassFlatKit.LvlExtends.pushTypes_right _ Γ')
      (PassFlatKit.LvlExtends.pushTup_right p vs')
  have hlat_xs : LevelsAt Γ_b0 vs_b0 xsRot xs := by
    simpa only [p, splitTail_hdrSelect] using LevelsAt.splitTail hdr contMasks hpar
  have hVb0 := (hlen_b0 ▸ hVext_b0).push_someVars _ xs hlat_xs
  obtain ⟨ie', hpeel, hVarm, hnd_arm, hwf_arm⟩ :=
    hdrPeelFlat_wp_env dir true hdr contMasks rotParams b hv xs
      hvH hchkC (hnd_sc.push_someVars xsRot) hVb0 hpar hb
  have harm_eq : (if true == dir then armT else armE) = (if dir then armT else armE) := by
    cases dir <;> rfl
  rw [harm_eq] at hpeel hwf_arm
  have hL_arm := hArmL p hlat_xs (hL_back.push_Vout p)
  dsimp only
  cases hpart : isPartialMasks hdr contMasks <;>
    simp only [hpart, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true] at hL_arm hvC ⊢
  · rw [hpeel]; exact ih_cont allowHdr _ hvC hnd_arm hVarm hL_arm hwf_arm m' hwC
  · rw [hpeel]; exact ih_cont true _ hvC hnd_arm hVarm hL_arm hwf_arm m' hwC

private theorem mkJoinEntry_wp {Γ₀ : Env} {rs ts tsJoin : List Ty}
    {Q : Post rs} {X : XPost} {outLD : Nat} (joinMask : List Bool)
    {Δ_j Δm : List (List Ty)} {ls_j lsm : List ((ts : List Ty) × Cont ts)}
    {J_join : Cont (filterTys ts joinMask ++ tsJoin)}
    (hlen_j : Δ_j.length = ls_j.length) (hJj_lt : outLD < Δ_j.length)
    (hJj_lk : lookupL ls_j (filterTys ts joinMask ++ tsJoin) (ls_j.length - 1 - outLD) =
      some J_join)
    {Γm : List Ty} {vsm : List ((t : Ty) × Val t)}
    {xs : Tup Val ts} {args : Tup (Arg K) ts}
    (hΓm : CtxTypes Γm vsm) (_hΔm : CtxTypes Δm lsm)
    (hLext_j : LExtends Δ_j Δm) (hLcont_j : LExtendsCont ls_j lsm)
    (hsel : ∃ sa', denoteArgs vsm (idxArgs Γm.length (tupSelectArgs ts joinMask args))
      = some sa' ∧ vals sa' = tupSelectVals ts joinMask xs) :
    ∀ (Γc : List Ty) (Δc : List (List Ty))
      (vsc : List ((t : Ty) × Val t)) (lsc : List ((ts : List Ty) × Cont ts))
      (jArgs : Tup (Arg K) tsJoin),
      CtxTypes Γc vsc → CtxTypes Δc lsc →
      VExtends Γm Γc → VExtendsVal vsm vsc →
      LExtends Δm Δc → LExtendsCont lsm lsc →
      checkArgs Γc (idxArgs Γc.length jArgs) = true →
      ∀ (ja' : Tup (Arg Val) tsJoin),
        denoteArgs vsc (idxArgs Γc.length jArgs) = some ja' →
        ∀ m', J_join (LoopRotate.tupAppend (tupSelectVals ts joinMask xs) (vals ja')) m' →
          wp Γ₀ Q X (denote Val Cont
            (.jump (idxLabel Δc.length outLD)
              (idxArgs Γc.length (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) jArgs)))
            vsc lsc) m' := by
  intro Γc Δc vsc lsc jArgs hΓc hΔc _ hVv hLc hLcc _ ja' hda_ja m' hjm
  have hLall := hLext_j.trans hLc
  have hLcall := hLcont_j.trans hLcc
  have hlt' : outLD < Δc.length := Nat.lt_of_lt_of_le hJj_lt hLall.1
  have hlen_c : Δc.length = lsc.length := ctxTypes_len_eq hΔc
  have hlk_c : lookupL lsc (filterTys ts joinMask ++ tsJoin)
      (idxLabel Δc.length outLD) = some J_join := by
    dsimp only [idxLabel, lookupL]; simp only [hlt', ↓reduceIte]
    rw [hlen_c, hLcall.2 outLD (hlen_j ▸ hJj_lt)]; exact hJj_lk
  obtain ⟨sa', hda_sa, hvs_sa⟩ := hsel
  have hlen_m : Γm.length = vsm.length := ctxTypes_len_eq hΓm
  have hlen_vc : Γc.length = vsc.length := ctxTypes_len_eq hΓc
  have hda_sa_c : denoteArgs vsc
      (idxArgs Γc.length (tupSelectArgs ts joinMask args)) = some sa' := by
    rw [hlen_vc]; exact denoteArgs_idxArgs_ext hVv (by rwa [← hlen_m])
  have hda_app : denoteArgs vsc
      (idxArgs Γc.length (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) jArgs)) =
      some (LoopRotate.tupAppend sa' ja') := by
    rw [idxArgs_tupAppend]; exact denoteArgs_tupAppend vsc hda_sa_c hda_ja
  dsimp only [denote]; rw [hlk_c, hda_app]; dsimp only [wp]
  rw [vals_tupAppend, hvs_sa]; exact hjm

private theorem mkClosedJoin_wp (allowHdr : Bool) (joinMask : List Bool) (joinP : RotPlan)
    (ih_join : RotWpFlatOk allowHdr joinP)
    {Γ₀ : Env} {rs ts tsJoin : List Ty} {Q : Post rs} {X : XPost}
    (joinBody : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ_j : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls_j : List ((ts : List Ty) × Cont ts)}
    {sj : Trie Unit} {J_join : Cont (filterTys ts joinMask ++ tsJoin)}
    (hvJ : validateRotPlanWithFlat allowHdr joinP joinBody (inVD + ts.length + tsJoin.length)
      (inLD + 2) ((inLEb.insert inLD ⟨ts, false⟩).insert (inLD + 1) ⟨tsJoin, false⟩) = some sj)
    (hchkJ : checkDeadMask inVD sj ts joinMask = true)
    (hnd_sj : NoneDeadFlat sj inVD inVE)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hLj : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_j inLD (outLD + 1) inLEb inLE ls ls_j)
    (hjb : joinBody.wfCheck (pushTypes tsJoin (pushTypes ts Γ)) (tsJoin :: ts :: Δ) = true)
    (hcl_join : ∀ jp m', wp Γ₀ Q X (denote Val Cont
      (rewriteRotWithFlat allowHdr joinP joinBody (inVD + ts.length + tsJoin.length)
        (insertTupEnv (inVD + ts.length)
          (insertTupEnv inVD inVE
            (tupWiden ts joinMask
              (LoopRotate.tupSplit (filterTys ts joinMask)
                (Tup.levels (filterTys ts joinMask ++ tsJoin) outVD)).1))
          (someVarsToOpt
            (LoopRotate.tupSplit (filterTys ts joinMask)
              (Tup.levels (filterTys ts joinMask ++ tsJoin) outVD)).2))
        (inLD + 2) ((inLE.insert inLD ⟨ts, .dead⟩).insert (inLD + 1) ⟨tsJoin, .dead⟩)
        (outVD + (filterTys ts joinMask ++ tsJoin).length) (outLD + 1))
      (pushTup jp vs') ls_j) m' → J_join jp m')
    (xs : Tup Val ts) (J_loop_src : Cont ts) :
    let J_join_src : Cont tsJoin :=
      fun jvs m' => J_join (LoopRotate.tupAppend (tupSelectVals ts joinMask xs) jvs) m'
    Closed Γ₀ Q X (denoteB Val Cont (.cons joinBody .nil)
      (pushTup xs vs) (⟨tsJoin, J_join_src⟩ :: ⟨ts, J_loop_src⟩ :: ls))
      (J_join_src, ()) := by
  dsimp only [denoteB, Closed]
  refine ⟨fun jvs m' hwj => ?_, trivial⟩
  let jp := LoopRotate.tupAppend (tupSelectVals ts joinMask xs) jvs
  apply hcl_join jp m'
  let Γ_j := pushTypes (filterTys ts joinMask ++ tsJoin) Γ'
  let vs_j := pushTup jp vs'
  have hlen_j' : Γ_j.length = outVD + (filterTys ts joinMask ++ tsJoin).length := by
    rw [length_pushTypes, hV.2.2.1]
  have hpar : LevelsAt Γ_j vs_j (Tup.levels (filterTys ts joinMask ++ tsJoin) outVD) jp :=
    hV.2.2.1 ▸ LevelsAt.of_pushTup hV.2.2.2.1 jp
  obtain ⟨hlat_x, hlat_jv⟩ := LevelsAt.split (filterTys ts joinMask) hpar
  have hVext_j : VEnvOk Γ Γ_j inVD Γ_j.length inVE vs vs_j :=
    (hV.2.2.1 ▸ hV).extend_out (ctxTypes_pushTup hV.2.2.2.1 jp)
      (PassFlatKit.LvlExtends.pushTypes_right _ Γ')
      (PassFlatKit.LvlExtends.pushTup_right jp vs')
  have hVx := (hlen_j' ▸ hVext_j).push_widen ts joinMask _ xs hlat_x
  have hVj := hVx.push_someVars _ jvs hlat_jv
  have hndj := (hnd_sj.push_widen ts joinMask
    (LoopRotate.tupSplit (filterTys ts joinMask)
      (Tup.levels (filterTys ts joinMask ++ tsJoin) outVD)).1 hchkJ).push_someVars
    (LoopRotate.tupSplit (filterTys ts joinMask)
      (Tup.levels (filterTys ts joinMask ++ tsJoin) outVD)).2
  have hLj_d := ((hLj.push_Vout jp).cons false .dead J_loop_src
    (fun h => by cases h)).cons false .dead
    (fun jvs m' => J_join (LoopRotate.tupAppend (tupSelectVals ts joinMask xs) jvs) m')
    (fun h => by cases h)
  exact ih_join joinBody hvJ hndj hVj hLj_d hjb m' hwj

private theorem groupRotFlat_wp (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (exitMode : ExitMode)
    (contP exitP entryP : RotPlan)
    (ih_cont : ∀ allow', RotWpFlatOk allow' contP)
    (ih_exit : RotWpFlatOk allowHdr exitP) (ih_entry : RotWpFlatOk allowHdr entryP)
    {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (tf : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls' : List ((ts : List Ty) × Cont ts)}
    {s : Trie Unit}
    (hval : validateRotPlanWithFlat allowHdr
      (.groupRot dir hdr contMasks exitMode contP exitP entryP)
      tf inVD inLD inLEb = some s)
    (hnd : NoneDeadFlat s inVD inVE)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls')
    (hwf : tf.wfCheck Γ Δ = true) (m : Mem 64)
    (hw : wp Γ₀ Q X (denote Val Cont tf vs ls) m) :
    wp Γ₀ Q X (denote Val Cont
      (rewriteRotWithFlat allowHdr
        (.groupRot dir hdr contMasks exitMode contP exitP entryP)
        tf inVD inVE inLD inLE outVD outLD) vs' ls') m := by
  cases tf with
  | group bs k =>
    cases bs with
    | nil => dsimp only [validateRotPlanWithFlat] at hval; cases hval
    | cons b bs' =>
      rename_i ts _
      cases bs' with
      | cons _ _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
      | nil =>
        dsimp only [validateRotPlanWithFlat] at hval
        rcases Option.bind_eq_some_iff.1 hval with ⟨⟨sh, armT, armE, _⟩, hvH, hval⟩
        rcases Option.bind_eq_some_iff.1 hval with ⟨sc, hvC, hval⟩
        rcases Option.bind_eq_some_iff.1 hval with ⟨sx, hvX, hval⟩
        rcases Option.bind_eq_some_iff.1 hval with ⟨se, hvE, hval⟩
        cases hchkC : checkDeadStepMasks (inVD + ts.length) sc hdr contMasks with
        | false => rw [hchkC] at hval; cases hval
        | true =>
          simp only [hchkC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          obtain ⟨hb, _⟩ := wf_cons hwf.1
          have mkNds (heq : trieUnion sh (trieUnion sc (trieUnion sx se)) = s) :
              NoneDeadFlat sh inVD inVE ∧ NoneDeadFlat sc inVD inVE ∧
              NoneDeadFlat sx inVD inVE ∧ NoneDeadFlat se inVD inVE := by
            subst heq; let ul := TrieSub.union_left; let ur := TrieSub.union_right
            exact ⟨hnd.sub (ul _ _), hnd.sub ((ul _ _).trans (ur _ _)),
              hnd.sub (((ul _ _).trans (ur _ _)).trans (ur _ _)),
              hnd.sub (((ur _ _).trans (ur _ _)).trans (ur _ _))⟩
          let inLE_dead := inLE.insert inLD ⟨ts, .dead⟩
          let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
          let xsRot := splitTail hdr contMasks rotParams
          let mkB0 (allow' : Bool) (outLD' : Nat) (lbl : RotLFlat rs ts) : TFlat rs :=
            match hdrPeelFlat dir true hdr contMasks rotParams b
                (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xsRot)) with
            | some (arm, iv', ie') =>
              rewriteRotWithFlat allow' contP arm iv' ie'
                (inLD + 1) (inLE.insert inLD ⟨ts, lbl⟩)
                (outVD + (rotSig hdr contMasks ts).length) outLD'
            | none => .hlt
          dsimp only [rewriteRotWithFlat]
          have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLEb inLE ls ls' := hL.2.2.1 ▸ hL
          cases exitMode with
          | inline =>
            simp only [pure, Option.some.injEq] at hval
            obtain ⟨hnd_sh, hnd_sc, hnd_sx, hnd_se⟩ := mkNds hval
            let mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs :=
              fun J_rot curVD curLD args =>
                hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] b
                  (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                  (inLD + 1) inLE_dead curVD curLD
                  (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                  (fun ex iv ie od _ =>
                    rewriteRotWithFlat allowHdr exitP ex iv ie (inLD + 1) inLE_dead od curLD)
            refine emitRotLoop_wp Γ₀ Q X allowHdr hdr contMasks entryP ih_entry b k
              (mkB0 true (outLD + 2) (.expandOrKeep (mkHdrCont outLD) (outLD + 1)))
              (mkB0 allowHdr (outLD + 1) (.expand (mkHdrCont outLD)))
              mkHdrCont hvE hnd_se hV hL hwf.2 ?_ m hw
            intro Δ_loop ls_loop J_rot J_src hΔ_loop hLext_l hLcont_l hJr_lt hJr_lk
              hL_back hcl_rot xs m₀ hwb Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc
              hc args' hda hval_a
            subst hval_a
            have hVc := ((hV.2.2.1 ▸ hV).extend_out hΓc hVext hVval).push_someArgs
              args args' hc hda
            have hLc_h := (hL0.ext hΔc hVext hVval (hLext_l.trans hLc)
              (hLcont_l.trans hLcc)).cons false .dead J_src (fun h => by cases h)
            refine hdrEmitFlat_wp Γ₀ Q X dir args args (vals args') (vals args')
              hdr contMasks [] b hvH (hnd_sh.push_someArgs args) hVc hLc_h hb
              hc ⟨args', hda, rfl⟩ hc ⟨args', hda, rfl⟩ _ _
              (fun Γ2 vs2 rotArgs hv m' _ _ _ _ hra hwC => ?_)
              (fun Γ2 vs2 ie _ hv m' _ hE2 hVE2 hV2 hnd2 hwf2 _ _ hwX => ?_)
              m₀ hwb
            · obtain ⟨ra', hd_ra, hv_ra⟩ := hra
              have hlt' : outLD < Δc.length := Nat.lt_of_lt_of_le hJr_lt hLc.1
              have hlen_lp : Δ_loop.length = ls_loop.length := ctxTypes_len_eq hΔ_loop
              have hlen_c : Δc.length = lsc.length := ctxTypes_len_eq hΔc
              have hlk' : lookupL lsc (rotSig hdr contMasks ts) (idxLabel Δc.length outLD) =
                  some J_rot := by
                dsimp only [idxLabel, lookupL]; simp only [hlt', ↓reduceIte]
                rw [hlen_c, hLcc.2 outLD (hlen_lp ▸ hJr_lt)]; exact hJr_lk
              dsimp only [denote]; rw [hlk', hd_ra]; dsimp only [wp]
              rw [hv_ra]
              exact rotBack_wp allowHdr dir hdr contMasks contP ih_cont b armT armE
                (fun p => inLE.insert inLD ⟨ts, p⟩) hvH hvC hchkC hnd_sc hV hb
                J_rot J_src mkHdrCont hL_back (fun _ _ h => h) hcl_rot hwC
            · exact ih_exit (if dir then armE else armT) hvX
                (hnd2 sx (hnd_sx.push_someArgs args)) hV2
                (hLc_h.ext hΔc hE2 hVE2 (PassFlatKit.LvlExtends.refl Δc)
                  (PassFlatKit.LvlExtends.refl lsc))
                hwf2 m' hwX
          | wrap xsMask hMasks =>
            dsimp only at hval
            cases hchkX : checkDeadMask inVD sx ts xsMask &&
                checkDeadStepMasks (inVD + ts.length) sx hdr hMasks with
            | false => rw [hchkX] at hval; cases hval
            | true =>
              simp only [hchkX, ↓reduceIte, pure, Option.some.injEq] at hval
              obtain ⟨hnd_sh, hnd_sc, hnd_sx, hnd_se⟩ := mkNds hval
              simp only [Bool.and_eq_true] at hchkX
              dsimp only [denote, wp]
              intro (J_exit, ()) hcl_exit
              dsimp only [denoteB, Closed] at hcl_exit; replace hcl_exit := hcl_exit.1
              let Δ_w := exitSig hdr hMasks xsMask ts :: Δ'
              let ls_w : List ((ts : List Ty) × Cont ts) :=
                ⟨exitSig hdr hMasks xsMask ts, J_exit⟩ :: ls'
              have hΔw_len : Δ_w.length = outLD + 1 := by
                simp only [Δ_w, List.length_cons, hL.2.2.1]
              have hlen_w : Δ_w.length = ls_w.length := ctxTypes_len_eq (.cons hL.2.2.2.1)
              have hLw : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_w inLD (outLD + 1) inLEb inLE ls ls_w :=
                hΔw_len ▸ hL0.ext (.cons hL.2.2.2.1) (PassFlatKit.LvlExtends.refl Γ')
                  (PassFlatKit.LvlExtends.refl vs')
                  (PassFlatKit.LvlExtends.cons_right _ Δ')
                  (PassFlatKit.LvlExtends.cons_right _ ls')
              have hJe_lt : outLD < Δ_w.length := by rw [hΔw_len]; omega
              have hJe_lk : lookupL ls_w (exitSig hdr hMasks xsMask ts)
                  (ls_w.length - 1 - outLD) = some J_exit := by
                have hlen' : Δ'.length = ls'.length := ctxTypes_len_eq hL.2.2.2.1
                dsimp only [lookupL]
                rw [show ls_w.length - 1 - outLD = 0 by
                  simp only [ls_w, List.length_cons, ← hlen', hL.2.2.1, Nat.add_sub_cancel,
                    Nat.sub_self]]
                exact PassFlatKit.castListTy_self _ J_exit
              let mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs :=
                fun J_rot curVD curLD args =>
                  hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                    dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks b
                    (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                    (inLD + 1) inLE_dead curVD curLD
                    (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                    (fun _ _ _ od exArgs => .jump (idxLabel curLD outLD) (idxArgs od exArgs))
              refine emitRotLoop_wp Γ₀ Q X allowHdr hdr contMasks entryP ih_entry b k
                (mkB0 true (outLD + 1 + 2) (.expandOrKeep (mkHdrCont (outLD + 1)) (outLD + 1 + 1)))
                (mkB0 allowHdr (outLD + 1 + 1) (.expand (mkHdrCont (outLD + 1))))
                mkHdrCont hvE hnd_se hV hLw hwf.2 ?_ m hw
              intro Δ_loop ls_loop J_rot J_src hΔ_loop hLext_w hLcont_w hJr_lt hJr_lk
                hL_back hcl_rot xs m₀ hwb Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc
                hc args' hda hval_a
              subst hval_a
              have hVc := ((hV.2.2.1 ▸ hV).extend_out hΓc hVext hVval).push_someArgs
                args args' hc hda
              have hLc_h := ((hΔw_len ▸ hLw).ext hΔc hVext hVval (hLext_w.trans hLc)
                (hLcont_w.trans hLcc)).cons false .dead J_src (fun h => by cases h)
              refine hdrEmitFlat_wp Γ₀ Q X dir args (tupSelectArgs ts xsMask args)
                (vals args') (tupSelectVals ts xsMask (vals args'))
                hdr contMasks hMasks b hvH (hnd_sh.push_someArgs args) hVc hLc_h hb
                hc ⟨args', hda, rfl⟩ (checkArgs_tupSelectArgs ts xsMask hc)
                ⟨_, denoteArgs_tupSelectArgs ts xsMask hda, vals_tupSelectArgs xsMask args'⟩ _ _
                (fun Γ2 vs2 rotArgs hv m' _ _ _ _ hra hwC => ?_)
                (fun Γ2 vs2 _ exArgs hv m' _ _ _ _ _ _ _ hxa hwX => ?_)
                m₀ hwb
              · obtain ⟨ra', hd_ra, hv_ra⟩ := hra
                have hlt' : outLD + 1 < Δc.length := Nat.lt_of_lt_of_le hJr_lt hLc.1
                have hlen_lp : Δ_loop.length = ls_loop.length := ctxTypes_len_eq hΔ_loop
                have hlen_c : Δc.length = lsc.length := ctxTypes_len_eq hΔc
                have hlk' : lookupL lsc (rotSig hdr contMasks ts)
                    (idxLabel Δc.length (outLD + 1)) = some J_rot := by
                  dsimp only [idxLabel, lookupL]; simp only [hlt', ↓reduceIte]
                  rw [hlen_c, hLcc.2 (outLD + 1) (hlen_lp ▸ hJr_lt)]; exact hJr_lk
                dsimp only [denote]; rw [hlk', hd_ra]; dsimp only [wp]
                rw [hv_ra]
                exact rotBack_wp allowHdr dir hdr contMasks contP ih_cont b armT armE
                  (fun p => inLE.insert inLD ⟨ts, p⟩) hvH hvC hchkC hnd_sc hV hb
                  J_rot J_src mkHdrCont hL_back (fun _ _ h => h) hcl_rot hwC
              · obtain ⟨xa', hd_xa, hv_xa⟩ := hxa
                have hLall := hLext_w.trans hLc
                have hLcall := hLcont_w.trans hLcc
                have hlt' : outLD < Δc.length := Nat.lt_of_lt_of_le hJe_lt hLall.1
                have hlen_c : Δc.length = lsc.length := ctxTypes_len_eq hΔc
                have hlk' : lookupL lsc (exitSig hdr hMasks xsMask ts)
                    (idxLabel Δc.length outLD) = some J_exit := by
                  dsimp only [idxLabel, lookupL]; simp only [hlt', ↓reduceIte]
                  rw [hlen_c, hLcall.2 outLD (hlen_w ▸ hJe_lt)]; exact hJe_lk
                dsimp only [denote]; rw [hlk', hd_xa]; dsimp only [wp]
                let px := hdrSelect hdr hMasks hv (tupSelectVals ts xsMask (vals args'))
                rw [hv_xa]; apply hcl_exit px m'
                let Γ_ex := pushTypes (exitSig hdr hMasks xsMask ts) Γ'
                let vs_ex := pushTup px vs'
                have hlen_ex : Γ_ex.length = outVD + (exitSig hdr hMasks xsMask ts).length := by
                  rw [length_pushTypes, hV.2.2.1]
                have hpar : LevelsAt Γ_ex vs_ex
                    (Tup.levels (exitSig hdr hMasks xsMask ts) outVD) px :=
                  hV.2.2.1 ▸ LevelsAt.of_pushTup hV.2.2.2.1 px
                have hVext_ex : VEnvOk Γ Γ_ex inVD Γ_ex.length inVE vs vs_ex :=
                  (hV.2.2.1 ▸ hV).extend_out (ctxTypes_pushTup hV.2.2.2.1 px)
                    (PassFlatKit.LvlExtends.pushTypes_right _ Γ')
                    (PassFlatKit.LvlExtends.pushTup_right px vs')
                have hlat_xt : LevelsAt Γ_ex vs_ex
                    (splitTail hdr hMasks (Tup.levels (exitSig hdr hMasks xsMask ts) outVD))
                    (tupSelectVals ts xsMask (vals args')) := by
                  simpa only [px, splitTail_hdrSelect] using LevelsAt.splitTail hdr hMasks hpar
                have hVex := (hlen_ex ▸ hVext_ex).push_widen ts xsMask _ (vals args') hlat_xt
                obtain ⟨ie', hpeel, hVarm, hnd_arm, hwf_arm⟩ :=
                  hdrPeelFlat_wp_env dir false hdr hMasks
                    (Tup.levels (exitSig hdr hMasks xsMask ts) outVD) b hv
                    (tupSelectVals ts xsMask (vals args')) hvH hchkX.2
                    (hnd_sx.push_widen ts xsMask _ hchkX.1) hVex hpar hb
                have harm_eq : (if false == dir then armT else armE) =
                    (if dir then armE else armT) := by cases dir <;> rfl
                rw [harm_eq] at hpeel hwf_arm; rw [hpeel]
                exact ih_exit (if dir then armE else armT) hvX hnd_arm hVarm
                  ((hLw.push_Vout px).cons false .dead J_src (fun h => by cases h)) hwf_arm m' hwX
  | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval

private theorem groupRotJoinFlat_wp (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (exitMode : ExitMode) (joinMask : List Bool)
    (joinP contP exitP entryP : RotPlan)
    (ih_join : RotWpFlatOk allowHdr joinP) (ih_cont : ∀ allow', RotWpFlatOk allow' contP)
    (ih_exit : RotWpFlatOk allowHdr exitP) (ih_entry : RotWpFlatOk allowHdr entryP)
    {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (tf : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls' : List ((ts : List Ty) × Cont ts)}
    {s : Trie Unit}
    (hval : validateRotPlanWithFlat allowHdr
      (.groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP)
      tf inVD inLD inLEb = some s)
    (hnd : NoneDeadFlat s inVD inVE)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls')
    (hwf : tf.wfCheck Γ Δ = true) (m : Mem 64)
    (hw : wp Γ₀ Q X (denote Val Cont tf vs ls) m) :
    wp Γ₀ Q X (denote Val Cont
      (rewriteRotWithFlat allowHdr
        (.groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP)
        tf inVD inVE inLD inLE outVD outLD) vs' ls') m := by
  cases tf with
  | group bs k =>
    cases bs with
    | nil => dsimp only [validateRotPlanWithFlat] at hval; cases hval
    | cons b bs' =>
      rename_i ts _
      cases bs' with
      | cons _ _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
      | nil =>
        dsimp only [validateRotPlanWithFlat] at hval
        cases hasj : asSingleJoinGroup b with
        | none => rw [hasj] at hval; cases hval
        | some jres =>
          rcases jres with ⟨tsJoin, joinBody, hdrBody⟩
          rw [hasj] at hval; dsimp only at hval
          have hb_eq := asSingleJoinGroup_some hasj; subst hb_eq
          rcases Option.bind_eq_some_iff.1 hval with ⟨sj, hvJ, hval⟩
          cases hchkJ : checkDeadMask inVD sj ts joinMask with
          | false => rw [hchkJ] at hval; cases hval
          | true =>
            simp only [hchkJ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
            rcases Option.bind_eq_some_iff.1 hval with ⟨⟨sh, armT, armE, _⟩, hvH, hval⟩
            rcases Option.bind_eq_some_iff.1 hval with ⟨sc, hvC, hval⟩
            rcases Option.bind_eq_some_iff.1 hval with ⟨sx, hvX, hval⟩
            rcases Option.bind_eq_some_iff.1 hval with ⟨se, hvE, hval⟩
            cases hchkC : checkDeadStepMasks (inVD + ts.length) sc hdr contMasks with
            | false => rw [hchkC] at hval; cases hval
            | true =>
              simp only [hchkC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
              dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
              obtain ⟨hb, _⟩ := wf_cons hwf.1
              dsimp only [TFlat.wfCheck] at hb; simp only [Bool.and_eq_true] at hb
              obtain ⟨hjb, _⟩ := wf_cons hb.1
              have mkNds (heq : trieUnion sh (trieUnion sj (trieUnion sc (trieUnion sx se))) = s) :
                  NoneDeadFlat sh inVD inVE ∧ NoneDeadFlat sj inVD inVE ∧
                  NoneDeadFlat sc inVD inVE ∧
                  NoneDeadFlat sx inVD inVE ∧ NoneDeadFlat se inVD inVE := by
                subst heq; let ul := TrieSub.union_left; let ur := TrieSub.union_right
                exact ⟨hnd.sub (ul _ _), hnd.sub ((ul _ _).trans (ur _ _)),
                  hnd.sub (((ul _ _).trans (ur _ _)).trans (ur _ _)),
                  hnd.sub ((((ul _ _).trans (ur _ _)).trans (ur _ _)).trans (ur _ _)),
                  hnd.sub ((((ur _ _).trans (ur _ _)).trans (ur _ _)).trans (ur _ _))⟩
              let inLE_dead := inLE.insert inLD ⟨ts, .dead⟩
              let mkJoinFlat (args : Tup (Arg K) ts) : RotLFlat rs tsJoin :=
                .expand fun od ld joinArgs =>
                  .jump (idxLabel ld outLD)
                    (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) joinArgs))
              dsimp only [rewriteRotWithFlat]; rw [hasj]; dsimp only [denote, wp]
              intro (J_join, ()) hcl_join
              dsimp only [denoteB, Closed] at hcl_join; replace hcl_join := hcl_join.1
              let Δ_j := (filterTys ts joinMask ++ tsJoin) :: Δ'
              let ls_j : List ((ts : List Ty) × Cont ts) :=
                ⟨filterTys ts joinMask ++ tsJoin, J_join⟩ :: ls'
              have hΔj_len : Δ_j.length = outLD + 1 := by
                simp only [Δ_j, List.length_cons, hL.2.2.1]
              have hlen_j : Δ_j.length = ls_j.length := ctxTypes_len_eq (.cons hL.2.2.2.1)
              have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD Δ'.length inLEb inLE ls ls' :=
                hL.2.2.1 ▸ hL
              have hLj : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_j inLD (outLD + 1) inLEb inLE ls ls_j :=
                hΔj_len ▸ hL0.ext (.cons hL.2.2.2.1) (PassFlatKit.LvlExtends.refl Γ')
                  (PassFlatKit.LvlExtends.refl vs')
                  (PassFlatKit.LvlExtends.cons_right _ Δ')
                  (PassFlatKit.LvlExtends.cons_right _ ls')
              have hJj_lt : outLD < Δ_j.length := by rw [hΔj_len]; omega
              have hJj_lk : lookupL ls_j (filterTys ts joinMask ++ tsJoin)
                  (ls_j.length - 1 - outLD) = some J_join := by
                have hlen' : Δ'.length = ls'.length := ctxTypes_len_eq hL.2.2.2.1
                dsimp only [lookupL]
                rw [show ls_j.length - 1 - outLD = 0 by
                  simp only [ls_j, List.length_cons, ← hlen', hL.2.2.1, Nat.add_sub_cancel,
                    Nat.sub_self]]
                exact PassFlatKit.castListTy_self _ J_join
              let J_join_src (xs : Tup Val ts) : Cont tsJoin :=
                fun jvs m' => J_join (LoopRotate.tupAppend (tupSelectVals ts joinMask xs) jvs) m'
              let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
              let xsRot := splitTail hdr contMasks rotParams
              let mkArmLE (lbl : RotLFlat rs ts) :=
                (inLE.insert inLD ⟨ts, lbl⟩).insert (inLD + 1)
                  ⟨tsJoin, mkJoinFlat (toArgTup xsRot)⟩
              let mkB0 (allow' : Bool) (outLD' : Nat) (lbl : RotLFlat rs ts) : TFlat rs :=
                match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
                    (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xsRot)) with
                | some (arm, iv', ie') =>
                  rewriteRotWithFlat allow' contP arm iv' ie' (inLD + 2)
                    (mkArmLE lbl) (outVD + (rotSig hdr contMasks ts).length) outLD'
                | none => .hlt
              cases exitMode with
              | inline =>
                simp only [pure, Option.some.injEq] at hval
                obtain ⟨hnd_sh, hnd_sj, hnd_sc, hnd_sx, hnd_se⟩ := mkNds hval
                let mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs :=
                  fun J_rot curVD curLD args =>
                    let inLE_h := inLE_dead.insert (inLD + 1) ⟨tsJoin, mkJoinFlat args⟩
                    hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] hdrBody
                      (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                      (inLD + 2) inLE_h curVD curLD
                      (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                      (fun ex iv ie od _ =>
                        rewriteRotWithFlat allowHdr exitP ex iv ie (inLD + 2) inLE_h od curLD)
                refine emitRotLoop_wp Γ₀ Q X allowHdr hdr contMasks entryP ih_entry
                  (.group (.cons joinBody .nil) hdrBody) k
                  (mkB0 true (outLD + 1 + 2)
                    (.expandOrKeep (mkHdrCont (outLD + 1)) (outLD + 1 + 1)))
                  (mkB0 allowHdr (outLD + 1 + 1) (.expand (mkHdrCont (outLD + 1))))
                  mkHdrCont hvE hnd_se hV hLj hwf.2 ?_ m hw
                intro Δ_loop ls_loop J_rot J_src hΔ_loop hLext_l hLcont_l hJr_lt hJr_lk
                  hL_back hcl_rot xs m₀ hwb Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc
                  hc args' hda hval_a
                subst hval_a
                dsimp only [denote, wp] at hwb
                have hw_h := hwb (J_join_src (vals args'), ())
                  (mkClosedJoin_wp allowHdr joinMask joinP ih_join joinBody
                    hvJ hchkJ hnd_sj hV hLj hjb hcl_join (vals args') J_src)
                have hVc := ((hV.2.2.1 ▸ hV).extend_out hΓc hVext hVval).push_someArgs
                  args args' hc hda
                have hsel_c : ∃ sa', denoteArgs vsc
                    (idxArgs Γc.length (tupSelectArgs ts joinMask args)) = some sa' ∧
                    vals sa' = tupSelectVals ts joinMask (vals args') :=
                  ⟨_, denoteArgs_tupSelectArgs ts joinMask hda, vals_tupSelectArgs joinMask args'⟩
                have hLc_base := (hΔj_len ▸ hLj).ext hΔc hVext hVval
                  (hLext_l.trans hLc) (hLcont_l.trans hLcc)
                have hLc_h := (hLc_base.cons false .dead J_src (fun h => by cases h)).cons true
                  (mkJoinFlat args) (J_join_src (vals args'))
                  fun _ => mkJoinEntry_wp joinMask hlen_j hJj_lt hJj_lk hΓc hΔc
                    (hLext_l.trans hLc) (hLcont_l.trans hLcc) hsel_c
                refine hdrEmitFlat_wp Γ₀ Q X dir args args (vals args') (vals args')
                  hdr contMasks [] hdrBody hvH (hnd_sh.push_someArgs args) hVc hLc_h hb.2
                  hc ⟨args', hda, rfl⟩ hc ⟨args', hda, rfl⟩ _ _
                  (fun Γ2 vs2 rotArgs hv m' _ _ _ _ hra hwC => ?_)
                  (fun Γ2 vs2 ie _ hv m' _ hE2 hVE2 hV2 hnd2 hwf2 _ _ hwX => ?_)
                  m₀ hw_h
                · obtain ⟨ra', hd_ra, hv_ra⟩ := hra
                  have hlt' : outLD + 1 < Δc.length := Nat.lt_of_lt_of_le hJr_lt hLc.1
                  have hlen_lp : Δ_loop.length = ls_loop.length := ctxTypes_len_eq hΔ_loop
                  have hlen_c : Δc.length = lsc.length := ctxTypes_len_eq hΔc
                  have hlk' : lookupL lsc (rotSig hdr contMasks ts)
                      (idxLabel Δc.length (outLD + 1)) = some J_rot := by
                    dsimp only [idxLabel, lookupL]; simp only [hlt', ↓reduceIte]
                    rw [hlen_c, hLcc.2 (outLD + 1) (hlen_lp ▸ hJr_lt)]; exact hJr_lk
                  dsimp only [denote]; rw [hlk', hd_ra]; dsimp only [wp]
                  rw [hv_ra]
                  exact rotBack_wp allowHdr dir hdr contMasks contP ih_cont hdrBody armT armE
                    mkArmLE hvH hvC hchkC hnd_sc hV hb.2 J_rot J_src mkHdrCont hL_back
                    (fun p hlat_xs h => h.cons true (mkJoinFlat (toArgTup xsRot))
                      (J_join_src (vals args')) fun _ => by
                        obtain ⟨xs', hda_xs, hv_xs⟩ := hlat_xs.toArgTup_denoteArgs
                        exact mkJoinEntry_wp joinMask hlen_j hJj_lt hJj_lk
                          (ctxTypes_pushTup hV.2.2.2.1 p) hΔ_loop hLext_l hLcont_l
                          ⟨_, denoteArgs_tupSelectArgs ts joinMask hda_xs,
                            by rw [vals_tupSelectArgs, hv_xs]⟩)
                    hcl_rot hwC
                · exact ih_exit (if dir then armE else armT) hvX
                    (hnd2 sx (hnd_sx.push_someArgs args)) hV2
                    (hLc_h.ext hΔc hE2 hVE2 (PassFlatKit.LvlExtends.refl Δc)
                      (PassFlatKit.LvlExtends.refl lsc))
                    hwf2 m' hwX
              | wrap xsMask hMasks =>
                dsimp only at hval
                cases hchkX : checkDeadMask inVD sx ts xsMask &&
                    checkDeadStepMasks (inVD + ts.length) sx hdr hMasks &&
                    maskSubset ts joinMask xsMask with
                | false => rw [hchkX] at hval; cases hval
                | true =>
                  simp only [hchkX, ↓reduceIte, pure, Option.some.injEq] at hval
                  obtain ⟨hnd_sh, hnd_sj, hnd_sc, hnd_sx, hnd_se⟩ := mkNds hval
                  simp only [Bool.and_eq_true] at hchkX
                  rcases hchkX with ⟨⟨hchkX_ts, hchkX_hdr⟩, hsub_mask⟩
                  dsimp only [denote, wp]
                  intro (J_exit, ()) hcl_exit
                  dsimp only [denoteB, Closed] at hcl_exit; replace hcl_exit := hcl_exit.1
                  let Δ_w := exitSig hdr hMasks xsMask ts :: Δ_j
                  let ls_w : List ((ts : List Ty) × Cont ts) :=
                    ⟨exitSig hdr hMasks xsMask ts, J_exit⟩ :: ls_j
                  have hΔw_len : Δ_w.length = outLD + 2 := by
                    simp only [Δ_w, List.length_cons, hΔj_len]
                  have hlen_w : Δ_w.length = ls_w.length :=
                    ctxTypes_len_eq (.cons (.cons hL.2.2.2.1))
                  have hLext_jw : LExtends Δ_j Δ_w := PassFlatKit.LvlExtends.cons_right _ Δ_j
                  have hLcont_jw : LExtendsCont ls_j ls_w :=
                    PassFlatKit.LvlExtends.cons_right _ ls_j
                  have hLw : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_w inLD (outLD + 2) inLEb inLE ls ls_w :=
                    hΔw_len ▸ (hΔj_len ▸ hLj).ext (.cons (.cons hL.2.2.2.1))
                      (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.refl vs')
                      hLext_jw hLcont_jw
                  have hJe_lt : outLD + 1 < Δ_w.length := by rw [hΔw_len]; omega
                  have hJe_lk : lookupL ls_w (exitSig hdr hMasks xsMask ts)
                      (ls_w.length - 1 - (outLD + 1)) = some J_exit := by
                    dsimp only [lookupL]
                    rw [show ls_w.length - 1 - (outLD + 1) = 0 by
                      simp only [ls_w, List.length_cons, ← hlen_j, hΔj_len, Nat.add_sub_cancel,
                        Nat.sub_self]]
                    exact PassFlatKit.castListTy_self _ J_exit
                  let mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs :=
                    fun J_rot curVD curLD args =>
                      let inLE_h := inLE_dead.insert (inLD + 1) ⟨tsJoin, mkJoinFlat args⟩
                      hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                        dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks hdrBody
                        (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                        (inLD + 2) inLE_h curVD curLD
                        (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                        (fun _ _ _ od exArgs =>
                          .jump (idxLabel curLD (outLD + 1)) (idxArgs od exArgs))
                  refine emitRotLoop_wp Γ₀ Q X allowHdr hdr contMasks entryP ih_entry
                    (.group (.cons joinBody .nil) hdrBody) k
                    (mkB0 true (outLD + 2 + 2)
                      (.expandOrKeep (mkHdrCont (outLD + 2)) (outLD + 2 + 1)))
                    (mkB0 allowHdr (outLD + 2 + 1) (.expand (mkHdrCont (outLD + 2))))
                    mkHdrCont hvE hnd_se hV hLw hwf.2 ?_ m hw
                  intro Δ_loop ls_loop J_rot J_src hΔ_loop hLext_w hLcont_w hJr_lt hJr_lk
                    hL_back hcl_rot xs m₀ hwb Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc
                    hc args' hda hval_a
                  subst hval_a
                  dsimp only [denote, wp] at hwb
                  have hw_h := hwb (J_join_src (vals args'), ())
                    (mkClosedJoin_wp allowHdr joinMask joinP ih_join joinBody
                      hvJ hchkJ hnd_sj hV hLj hjb hcl_join (vals args') J_src)
                  have hVc := ((hV.2.2.1 ▸ hV).extend_out hΓc hVext hVval).push_someArgs
                    args args' hc hda
                  have hsel_c : ∃ sa', denoteArgs vsc
                      (idxArgs Γc.length (tupSelectArgs ts joinMask args)) = some sa' ∧
                      vals sa' = tupSelectVals ts joinMask (vals args') :=
                    ⟨_, denoteArgs_tupSelectArgs ts joinMask hda, vals_tupSelectArgs joinMask args'⟩
                  have hLc_base := (hΔw_len ▸ hLw).ext hΔc hVext hVval
                    (hLext_w.trans hLc) (hLcont_w.trans hLcc)
                  have hLc_h := (hLc_base.cons false .dead J_src (fun h => by cases h)).cons true
                    (mkJoinFlat args) (J_join_src (vals args'))
                    fun _ => mkJoinEntry_wp joinMask hlen_j hJj_lt hJj_lk hΓc hΔc
                      (hLext_jw.trans (hLext_w.trans hLc))
                      (hLcont_jw.trans (hLcont_w.trans hLcc)) hsel_c
                  refine hdrEmitFlat_wp Γ₀ Q X dir args (tupSelectArgs ts xsMask args)
                    (vals args') (tupSelectVals ts xsMask (vals args'))
                    hdr contMasks hMasks hdrBody hvH (hnd_sh.push_someArgs args) hVc hLc_h hb.2
                    hc ⟨args', hda, rfl⟩ (checkArgs_tupSelectArgs ts xsMask hc)
                    ⟨_, denoteArgs_tupSelectArgs ts xsMask hda, vals_tupSelectArgs xsMask args'⟩ _ _
                    (fun Γ2 vs2 rotArgs hv m' _ _ _ _ hra hwC => ?_)
                    (fun Γ2 vs2 _ exArgs hv m' _ _ _ _ _ _ _ hxa hwX => ?_)
                    m₀ hw_h
                  · obtain ⟨ra', hd_ra, hv_ra⟩ := hra
                    have hlt' : outLD + 2 < Δc.length := Nat.lt_of_lt_of_le hJr_lt hLc.1
                    have hlen_lp : Δ_loop.length = ls_loop.length := ctxTypes_len_eq hΔ_loop
                    have hlen_c : Δc.length = lsc.length := ctxTypes_len_eq hΔc
                    have hlk' : lookupL lsc (rotSig hdr contMasks ts)
                        (idxLabel Δc.length (outLD + 2)) = some J_rot := by
                      dsimp only [idxLabel, lookupL]; simp only [hlt', ↓reduceIte]
                      rw [hlen_c, hLcc.2 (outLD + 2) (hlen_lp ▸ hJr_lt)]; exact hJr_lk
                    dsimp only [denote]; rw [hlk', hd_ra]; dsimp only [wp]
                    rw [hv_ra]
                    exact rotBack_wp allowHdr dir hdr contMasks contP ih_cont hdrBody armT armE
                      mkArmLE hvH hvC hchkC hnd_sc hV hb.2 J_rot J_src mkHdrCont hL_back
                      (fun p hlat_xs h => h.cons true (mkJoinFlat (toArgTup xsRot))
                        (J_join_src (vals args')) fun _ => by
                          obtain ⟨xs', hda_xs, hv_xs⟩ := hlat_xs.toArgTup_denoteArgs
                          exact mkJoinEntry_wp joinMask hlen_j hJj_lt hJj_lk
                            (ctxTypes_pushTup hV.2.2.2.1 p) hΔ_loop
                            (hLext_jw.trans hLext_w) (hLcont_jw.trans hLcont_w)
                            ⟨_, denoteArgs_tupSelectArgs ts joinMask hda_xs,
                              by rw [vals_tupSelectArgs, hv_xs]⟩)
                      hcl_rot hwC
                  · obtain ⟨xa', hd_xa, hv_xa⟩ := hxa
                    have hLall := hLext_w.trans hLc
                    have hLcall := hLcont_w.trans hLcc
                    have hlt' : outLD + 1 < Δc.length := Nat.lt_of_lt_of_le hJe_lt hLall.1
                    have hlen_c : Δc.length = lsc.length := ctxTypes_len_eq hΔc
                    have hlk' : lookupL lsc (exitSig hdr hMasks xsMask ts)
                        (idxLabel Δc.length (outLD + 1)) = some J_exit := by
                      dsimp only [idxLabel, lookupL]; simp only [hlt', ↓reduceIte]
                      rw [hlen_c, hLcall.2 (outLD + 1) (hlen_w ▸ hJe_lt)]; exact hJe_lk
                    dsimp only [denote]; rw [hlk', hd_xa]; dsimp only [wp]
                    let px := hdrSelect hdr hMasks hv (tupSelectVals ts xsMask (vals args'))
                    rw [hv_xa]; apply hcl_exit px m'
                    let Γ_ex := pushTypes (exitSig hdr hMasks xsMask ts) Γ'
                    let vs_ex := pushTup px vs'
                    have hlen_ex : Γ_ex.length = outVD + (exitSig hdr hMasks xsMask ts).length := by
                      rw [length_pushTypes, hV.2.2.1]
                    have hpar : LevelsAt Γ_ex vs_ex
                        (Tup.levels (exitSig hdr hMasks xsMask ts) outVD) px :=
                      hV.2.2.1 ▸ LevelsAt.of_pushTup hV.2.2.2.1 px
                    have hVext_ex : VEnvOk Γ Γ_ex inVD Γ_ex.length inVE vs vs_ex :=
                      (hV.2.2.1 ▸ hV).extend_out (ctxTypes_pushTup hV.2.2.2.1 px)
                        (PassFlatKit.LvlExtends.pushTypes_right _ Γ')
                        (PassFlatKit.LvlExtends.pushTup_right px vs')
                    have hlat_xt : LevelsAt Γ_ex vs_ex
                        (splitTail hdr hMasks (Tup.levels (exitSig hdr hMasks xsMask ts) outVD))
                        (tupSelectVals ts xsMask (vals args')) := by
                      simpa only [px, splitTail_hdrSelect] using LevelsAt.splitTail hdr hMasks hpar
                    have hVex := (hlen_ex ▸ hVext_ex).push_widen ts xsMask _ (vals args') hlat_xt
                    obtain ⟨ie', hpeel, hVarm, hnd_arm, hwf_arm⟩ :=
                      hdrPeelFlat_wp_env dir false hdr hMasks
                        (Tup.levels (exitSig hdr hMasks xsMask ts) outVD) hdrBody hv
                        (tupSelectVals ts xsMask (vals args')) hvH hchkX_hdr
                        (hnd_sx.push_widen ts xsMask _ hchkX_ts) hVex hpar hb.2
                    have harm_eq : (if false == dir then armT else armE) =
                        (if dir then armE else armT) := by cases dir <;> rfl
                    rw [harm_eq] at hpeel hwf_arm; rw [hpeel]
                    have hsel_ex := denoteArgs_tupSelectArgs_optVarsToArgs_tupWiden
                      ts joinMask xsMask hsub_mask _ (vals args') hlat_xt
                    have hLw_ex := ((hLw.push_Vout px).cons false .dead J_src
                      (fun h => by cases h)).cons true
                      (mkJoinFlat (optVarsToArgs (tupWiden ts xsMask
                        (splitTail hdr hMasks (Tup.levels (exitSig hdr hMasks xsMask ts) outVD)))))
                      (J_join_src (vals args'))
                      fun _ => mkJoinEntry_wp joinMask hlen_j hJj_lt hJj_lk
                        (ctxTypes_pushTup hV.2.2.2.1 px)
                        (.cons (.cons hL.2.2.2.1)) hLext_jw hLcont_jw hsel_ex
                    exact ih_exit (if dir then armE else armT) hvX hnd_arm hVarm hLw_ex hwf_arm
                      m' hwX
  | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval

/-! ## 5. Main `rewriteRotWithFlat_wp` and Top-level Soundness -/

private theorem rewriteRotWithFlat_wp : (allowHdr : Bool) → (plan : RotPlan) →
    RotWpFlatOk allowHdr plan
  | _, .leaf, _, _, _, _, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h =>
    flatExprFlat_wp _ _ _ tf hval hnd hV hL hwf m h
  | allowHdr, .letP p, Γ₀, _, Q, X, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | let_ op k =>
      rename_i ts
      cases op with | mk code args =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
      obtain ⟨args₂, hda', hv⟩ :=
        denoteArgs_flatOpt_resolve hV hnd hwf.1 (argsInTrie_addArgKeys _ _ args) args₁ hda
      dsimp only [rewriteRotWithFlat, denote] at h ⊢
      rw [hda] at h; rw [hda']; dsimp only [wp, Op.wp] at h ⊢; rw [hv]
      refine OpCode.wp_mono code _ (fun r hr => ?_) h
      exact rewriteRotWithFlat_wp allowHdr p k hvk
        ((hnd.sub (TrieSub.addArgKeys _ _)).push_someVars (Tup.levels ts _))
        (hV.push_fresh r) (hL.push_Vout r) hwf.2 m hr
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .loadP p, Γ₀, _, Q, X, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | roAddr _ _ | fnAddr _ _ => exact False.elim h
    | load t a k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      obtain ⟨a₁, hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1
      obtain ⟨a₂, hda', hv⟩ :=
        denoteArg_flatOpt_resolve hV hnd hwf.1 (argInTrie_addArgKey _ _ a) a₁ hda
      dsimp only [rewriteRotWithFlat, denote] at h ⊢
      rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]
      rcases h with ⟨v, hld, hk⟩
      exact ⟨v, hld,
        rewriteRotWithFlat_wp allowHdr p k hvk
          ((hnd.sub (TrieSub.addArgKey _ _)).cons_some (.var _))
          (hV.push_fresh (ts := [t]) (v, ())) (hL.push_Vout (ts := [t]) (v, ())) hwf.2 m hk⟩
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .storeP p, Γ₀, _, Q, X, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, _, h => by
    cases tf with
    | store v a k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      obtain ⟨v₁, hdv⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
      obtain ⟨a₁, hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.2
      obtain ⟨v₂, hdv', hvv⟩ :=
        denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ v) v₁ hdv
      obtain ⟨a₂, hda', hva⟩ :=
        denoteArg_flatOpt_resolve hV hnd hwf.1.2
          ((argInTrie_addArgKey _ _ a).mono (TrieSub.addArgKey _ _)) a₁ hda
      dsimp only [rewriteRotWithFlat, denote] at h ⊢
      rw [hdv, hda] at h; rw [hdv', hda']; dsimp only [wp] at h ⊢; rw [hvv, hva]
      exact ⟨h.1, rewriteRotWithFlat_wp allowHdr p k hvk
        (hnd.sub ((TrieSub.addArgKey _ _).trans (TrieSub.addArgKey _ _))) hV hL hwf.2 _ h.2⟩
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .callP p, Γ₀, _, Q, X, tf, _, _, _, _, _, _, _, _, _, _, _, vs, _, _, _, _,
      hval, hnd, hV, hL, hwf, _, h => by
    cases tf with
    | call _ bs args k _ =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
      obtain ⟨args₂, hda', hv⟩ :=
        denoteArgs_flatOpt_resolve hV hnd hwf.1 (argsInTrie_addArgKeys _ _ args) args₁ hda
      dsimp only [rewriteRotWithFlat, denote] at h ⊢
      rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]
      rcases h with ⟨P, E, hG, hP, hE⟩
      refine ⟨P, E, hG, fun r m' hr => ?_, hE⟩
      exact rewriteRotWithFlat_wp allowHdr p k hvk
        ((hnd.sub (TrieSub.addArgKeys _ _)).push_someVars (Tup.levels bs _))
        (hV.push_fresh r) (hL.push_Vout r) hwf.2 m' (hP r m' hr)
    | callTable _ bs idx args k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      obtain ⟨idx₁, hdi⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
      obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1.2
      obtain ⟨idx₂, hdi', hvi⟩ :=
        denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ idx) idx₁ hdi
      obtain ⟨args₂, hda', hv⟩ :=
        denoteArgs_flatOpt_resolve hV hnd hwf.1.2
          ((argsInTrie_addArgKeys _ _ args).mono (TrieSub.addArgKey _ _)) args₁ hda
      dsimp only [rewriteRotWithFlat, denote] at h ⊢
      rw [hdi, hda] at h; rw [hdi', hda']; dsimp only [wp] at h ⊢; rw [hvi, hv]
      rcases h with ⟨f, hf, P, E, hG, hP, hE⟩
      refine ⟨f, hf, P, E, hG, fun r m' hr => ?_, hE⟩
      exact rewriteRotWithFlat_wp allowHdr p k hvk
        ((hnd.sub ((TrieSub.addArgKeys _ _).trans (TrieSub.addArgKey _ _))).push_someVars
          (Tup.levels bs _))
        (hV.push_fresh r) (hL.push_Vout r) hwf.2 m' (hP r m' hr)
    | callInd fn _ args _ =>
      dsimp only [denote] at h
      cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
        simp only [hf, ha] at h <;> exact False.elim h
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .jnzP tp ep, Γ₀, rs, Q, X, tf, Γ, Γ', Δ, Δ', inVD, outVD, inLD, outLD,
      inVE, inLEb, inLE, vs, vs', ls, ls', _, hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | jnz c t e =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨st, hvt, hval⟩
      rcases Option.bind_eq_some_iff.1 hval with ⟨se, hve, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      obtain ⟨c₁, hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
      obtain ⟨c₂, hdc', hv⟩ :=
        denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ c) c₁ hdc
      dsimp only [rewriteRotWithFlat, denote] at h ⊢
      rw [hdc] at h; rw [hdc']; dsimp only [wp] at h ⊢; rw [hv]
      exact ⟨fun ht => rewriteRotWithFlat_wp allowHdr tp t hvt
          (hnd.sub ((TrieSub.union_left _ _).trans (TrieSub.addArgKey _ _))) hV hL hwf.1.2 m
          (h.1 ht),
        fun he => rewriteRotWithFlat_wp allowHdr ep e hve
          (hnd.sub ((TrieSub.union_right _ _).trans (TrieSub.addArgKey _ _))) hV hL hwf.2 m
          (h.2 he)⟩
    | stackalloc size align ts body k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sb, hvb, hval⟩
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      dsimp only [rewriteRotWithFlat, denote, wp] at h ⊢
      refine ⟨h.1, fun p bs hal hlen m_all hsep done hd₂ => ?_⟩
      have hd₁ : ∀ res m_out,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
            wp Γ₀ Q X (denote Val Cont k (pushTup res vs) ls) m') → done res m_out := by
        intro res m_out ⟨m', hm', hk⟩
        exact hd₂ res m_out ⟨m', hm', rewriteRotWithFlat_wp allowHdr ep k hvk
          ((hnd.sub (TrieSub.union_right _ _)).push_someVars (Tup.levels ts _))
          (hV.push_fresh res) (hL.push_Vout res) hwf.2 m' hk⟩
      have hVb : VEnvOk (i64 :: Γ) (i64 :: Γ') (inVD + 1) (outVD + 1)
          (inVE.insert inVD ⟨i64, some (.var outVD)⟩) (⟨i64, p⟩ :: vs) (⟨i64, p⟩ :: vs') :=
        hV.push_fresh (ts := [i64]) (p, ())
      let Q' : Post rs := fun r m_out =>
        ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m'
      let X' : XPost := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out
      have hL0 : LEnvWp Γ₀ Q' X' (i64 :: Γ') (⟨i64, p⟩ :: vs') [] [ts] 0 1 .empty .empty
          [] [⟨ts, done⟩] :=
        ⟨rfl, .nil, rfl, .cons .nil, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
      have hLb := hL0.cons true (.keep 0) done fun _ => ⟨Nat.zero_lt_one, rfl, done, by
        dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts done,
        fun _ _ hx => hx⟩
      exact rewriteRotWithFlat_wp false tp body hvb
        ((hnd.sub (TrieSub.union_left _ _)).cons_some (.var outVD)) hVb hLb hwf.1 m_all
        (h.2 p bs hal hlen m_all hsep done hd₁)
    | jump j args =>
      rename_i ts
      cases tp <;> cases ep
      case leaf.leaf =>
        cases allowHdr with
        | false => dsimp only [validateRotPlanWithFlat] at hval; cases hval
        | true =>
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          cases hget : listGet? Δ j with
          | none => rw [hget] at hwf; cases hwf.1
          | some ts' =>
            have hjlt : j < Δ.length := PassFlatKit.listGet?_lt_length hget
            rw [hget] at hwf
            have hts : ts' = ts := by
              have h1 := hwf.1; dsimp only at h1
              cases hdec : listTyDecEq ts' ts with
              | isTrue heq => exact heq
              | isFalse _ => rw [hdec] at h1; cases h1
            subst hts
            obtain ⟨b, p, Jsrc, hfb, hfp, hls, hp⟩ := hL.2.2.2.2 ts' j hjlt hget
            dsimp only [validateRotPlanWithFlat, resolveLabel] at hval
            rw [hfb] at hval; dsimp only [↓reduceIte] at hval
            rw [PassFlatKit.castListTy_self] at hval
            cases b with
            | false => cases hval
            | true =>
              simp only [↓reduceIte, pure, Option.some.injEq] at hval; subst hval
              obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.2
              obtain ⟨args₂, hda', hv⟩ :=
                denoteArgs_flatOpt_resolve hV hnd hwf.2 (argsInTrie_addArgKeys _ _ args) args₁ hda
              dsimp only [denote] at h; rw [hls, hda] at h; dsimp only [wp] at h
              dsimp only [rewriteRotWithFlat, resolveLabel]; simp only [↓reduceIte]
              rw [hfp]; dsimp only; rw [PassFlatKit.castListTy_self]
              have hpb := hp rfl
              cases p with
              | keep outLbl =>
                obtain ⟨hout, _, J', hls', hjm⟩ := hpb
                have hlk' : lookupL ls' ts' (idxLabel outLD outLbl) = some J' := by
                  dsimp only [idxLabel]; simp only [hout, ↓reduceIte]; exact hls'
                dsimp only [denote]; rw [hlk', hda']; dsimp only [wp]; rw [hv]; exact hjm _ m h
              | expand f =>
                rw [← hv] at h
                have hcargs := checkArgs_flatOpt_resolve hV.wf hwf.2
                have hVd : Γ'.length = _ := hV.2.2.1
                have hLd : Δ'.length = outLD := hL.2.2.1
                rw [← hVd] at hcargs hda'
                rw [← hVd, ← hLd]
                exact hpb Γ' Δ' vs' ls' _ hV.2.2.2.1 hL.2.2.2.1
                  (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.refl vs')
                  (PassFlatKit.LvlExtends.refl Δ') (PassFlatKit.LvlExtends.refl ls')
                  hcargs args₂ hda' m h
              | expandOrKeep _ lHdr =>
                obtain ⟨⟨hout, _, J', hls', hjm⟩, _⟩ := hpb
                have hlk' : lookupL ls' ts' (idxLabel outLD lHdr) = some J' := by
                  dsimp only [idxLabel]; simp only [hout, ↓reduceIte]; exact hls'
                dsimp only [denote]; rw [hlk', hda']; dsimp only [wp]; rw [hv]; exact hjm _ m h
              | dead => exact False.elim hpb
      all_goals (dsimp only [validateRotPlanWithFlat] at hval; cases hval)
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .groupKeep bsP kP, Γ₀, _, Q, X, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | group bs k =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sb, hvb, hval⟩
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      dsimp only [rewriteRotWithFlat, denote, wp] at h ⊢
      intro Js hc'
      exact rewriteRotWithFlat_wp allowHdr kP k hvk (hnd.sub (TrieSub.union_right _ _))
        hV (LEnvWp.push_keep Js hL) hwf.2 m
        (h Js (rewriteKeepBFlat_closed allowHdr bsP bs hvb (hnd.sub (TrieSub.union_left _ _))
          hV (LEnvWp.push_keep Js hL) Js hwf.1 hc'))
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .groupRot dir hdr contMasks exitMode contP exitP entryP,
      _, _, _, _, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, hw =>
    groupRotFlat_wp allowHdr dir hdr contMasks exitMode contP exitP entryP
      (fun a => rewriteRotWithFlat_wp a contP)
      (rewriteRotWithFlat_wp allowHdr exitP) (rewriteRotWithFlat_wp allowHdr entryP)
      tf hval hnd hV hL hwf m hw
  | allowHdr, .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP,
      _, _, _, _, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, hw =>
    groupRotJoinFlat_wp allowHdr dir hdr contMasks exitMode joinMask joinP contP exitP entryP
      (rewriteRotWithFlat_wp allowHdr joinP) (fun a => rewriteRotWithFlat_wp a contP)
      (rewriteRotWithFlat_wp allowHdr exitP) (rewriteRotWithFlat_wp allowHdr entryP)
      tf hval hnd hV hL hwf m hw
where
  rewriteKeepBFlat_closed (allowHdr : Bool) : (ps : List RotPlan) →
      {Γ₀ : Env} → {rs : List Ty} → {Q : Post rs} → {X : XPost} →
      {sig : List (List Ty)} → (tb : TBlocks rs sig) →
      {Γ Γ' : List Ty} → {Δ Δ' : List (List Ty)} → {inVD outVD inLD outLD : Nat} →
      {inVE : Trie ((t : Ty) × OptArg K t)} →
      {inLEb : Trie ((ts : List Ty) × BoolL ts)} →
      {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
      {vs vs' : List ((t : Ty) × Val t)} → {ls ls' : List ((ts : List Ty) × Cont ts)} →
      {sb : Trie Unit} →
      validateRotPlanWithFlat.validateKeepBFlat allowHdr ps tb inVD inLD inLEb = some sb →
      NoneDeadFlat sb inVD inVE →
      VEnvOk Γ Γ' inVD outVD inVE vs vs' →
      LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls' →
      (Js : Tup Cont sig) → tb.wfCheck Γ Δ = true →
      Closed Γ₀ Q X (denoteB Val Cont
        (rewriteRotWithFlat.rewriteKeepBFlat allowHdr ps tb inVD inVE inLD inLE outVD outLD)
        vs' ls') Js →
      Closed Γ₀ Q X (denoteB Val Cont tb vs ls) Js
    | [], _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _ => trivial
    | [], _, _, _, _, _, .cons _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _,
        _, _, _ => by
      dsimp only [validateRotPlanWithFlat.validateKeepBFlat] at hval; cases hval
    | _ :: _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, _, _, _,
        _, _, _ => by
      dsimp only [validateRotPlanWithFlat.validateKeepBFlat] at hval; cases hval
    | p :: ps, Γ₀, _, Q, X, _, .cons (ts := ts) b bs, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, hval, hnd, hV, hL, (J, Js'), hwf, hc' => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only [validateRotPlanWithFlat.validateKeepBFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨s₁, hv₁, hval⟩
      rcases Option.bind_eq_some_iff.1 hval with ⟨s₂, hv₂, hse⟩
      simp only [pure, Option.some.injEq] at hse; subst hse
      dsimp only [rewriteRotWithFlat.rewriteKeepBFlat, denoteB, Closed] at hc' ⊢
      exact ⟨fun xs m hw => hc'.1 xs m (rewriteRotWithFlat_wp allowHdr p b hv₁
          ((hnd.sub (TrieSub.union_left _ _)).push_someVars (Tup.levels ts _))
          (hV.push_fresh xs) (hL.push_Vout xs) hb m hw),
        rewriteKeepBFlat_closed allowHdr ps bs hv₂ (hnd.sub (TrieSub.union_right _ _))
          hV hL Js' hbs hc'.2⟩

private theorem rewriteRotWithFlat_spec_top {as rs : List Ty} (plan : RotPlan) (tf : TFlat rs)
    {s : Trie Unit} (hval : validateRotPlanFlat plan tf as.length = some s)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.spec Γ (denoteFunc (as := as) (rewriteRotWithFlat false plan tf as.length
      (insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))) 0 .empty as.length 0))
      xs m Q X := by
  dsimp only [Func.spec, Func.wp, denoteFunc] at h ⊢
  have hnd0 : NoneDeadFlat s as.length
      (insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))) := by
    have he : NoneDeadFlat s 0 .empty := fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)
    simpa only [Nat.zero_add] using he.push_someVars (Tup.levels as 0)
  have hL0 : LEnvWp Γ Q X (pushTypes as []) (pushTup xs []) [] [] 0 0 .empty .empty [] [] :=
    ⟨rfl, .nil, rfl, .nil, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
  exact rewriteRotWithFlat_wp false plan tf hval hnd0 (VEnvOk.init xs) hL0 hwf m h

private theorem loopRotateFlat_spec {as rs : List Ty} (tf : TFlat rs)
    (cfg : RotConfig := defaultRotConfig) (hwf : tf.wfCheck (pushTypes as []) [] = true)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.spec Γ (denoteFunc (as := as) (loopRotateFlat as tf cfg)) xs m Q X := by
  dsimp only [loopRotateFlat]
  cases (buildRotPlan (as := as) cfg tf).hasRot with
  | false => exact h
  | true =>
    rw [ite_eq_left rfl]
    cases hval : validateRotPlanFlat (buildRotPlan (as := as) cfg tf) tf as.length with
    | none => exact h
    | some _ => exact rewriteRotWithFlat_spec_top _ tf hval hwf h

end RotImpl

open RotImpl LoopRotate

/-! ## Top-level `Func` and `Fn` theorems -/

/-- `Func.loopRotateWithPlan` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.loopRotateWithPlan_wf {as rs : List Ty} (plan : RotPlan) {f : Func as rs}
    (hf : f.Wf) : (Func.loopRotateWithPlan plan f).Wf := by
  dsimp only [Func.loopRotateWithPlan]
  cases validateRotPlanFlat plan (reifyFunc f) as.length with
  | none => exact hf
  | some _ => exact Func.wf_of_denote _ rfl

/-- `Func.loopRotate` preserves `Func.Wf` unconditionally (even without `f.Wf`). -/
public theorem Func.loopRotate_wf_uncond {as rs : List Ty} (f : Func as rs)
    (cfg : RotConfig := defaultRotConfig) : (Func.loopRotate f cfg).Wf :=
  Func.wf_of_denote _ rfl

/-- `Func.loopRotate` preserves relational well-formedness `Func.Wf`. -/
public theorem Func.loopRotate_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf)
    (cfg : RotConfig := defaultRotConfig) : (Func.loopRotate f cfg).Wf :=
  Func.loopRotate_wf_uncond f cfg

/-- `Fn.loopRotate` preserves `Fn.Wf`. -/
public theorem Fn.loopRotate_wf (fn : Fn) (cfg : RotConfig := defaultRotConfig) :
    (Fn.loopRotate fn cfg).Wf :=
  Func.loopRotate_wf_uncond fn.body cfg

/-- `Func.loopRotateWithPlan` refines weakest-precondition semantics for any well-formed `f`. -/
public theorem Func.loopRotateWithPlan_spec {as rs : List Ty} (plan : RotPlan) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.loopRotateWithPlan plan f) xs m Q X := by
  dsimp only [Func.loopRotateWithPlan]
  cases hval : validateRotPlanFlat plan (reifyFunc f) as.length with
  | none => exact h
  | some _ =>
    exact rewriteRotWithFlat_spec_top plan (reifyFunc f) hval
      (PassFlatKit.reifyFunc_wfCheck hf) (Func.renorm_spec hf h)

/-- `Func.loopRotate` refines `Func.spec` for any well-formed function `f`. -/
public theorem Func.loopRotate_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : RotConfig := defaultRotConfig) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.loopRotate f cfg) xs m Q X :=
  loopRotateFlat_spec (reifyFunc f) cfg (PassFlatKit.reifyFunc_wfCheck hf) (Func.renorm_spec hf h)

/-- `Func.loopRotate` preserves `Func.wp` semantics for any well-formed function `f`. -/
public theorem Func.loopRotate_correct {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : RotConfig := defaultRotConfig) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.wp Γ f xs m Q X) :
    Func.wp Γ (Func.loopRotate f cfg) xs m Q X :=
  Func.loopRotate_spec hf cfg h

/-- `Fn.loopRotate` refines `Func.spec` for any well-formed `fn`. -/
public theorem Fn.loopRotate_spec {fn : Fn} (hf : fn.Wf) (cfg : RotConfig := defaultRotConfig)
    {Γ : Env} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) : Func.spec Γ (Fn.loopRotate fn cfg).body xs m Q X :=
  Func.loopRotate_spec hf cfg h

/-- `Func.loopRotateWithPlan` preserves `Expr.callsOk` for any well-formed `f`. -/
public theorem Func.loopRotateWithPlan_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (plan : RotPlan) {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.loopRotateWithPlan plan f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.loopRotateWithPlan]
  cases validateRotPlanFlat plan (reifyFunc f) as.length with
  | none => exact hc
  | some _ =>
    have hwf := PassFlatKit.reifyFunc_wfCheck hf
    have hct := (PassFlatKit.callsOkTF_reify_iff hf).2 hc
    exact (PassFlatKit.denoteFunc_callsOk_iff
      (rewriteRotWithFlat_wfCheck_top plan (reifyFunc f) hwf)).2
      (rewriteRotWithFlat_callsOk_top plan (reifyFunc f) hwf hct)

/-- `Func.loopRotate` preserves `Expr.callsOk` for any well-formed `f`. -/
public theorem Func.loopRotate_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) (cfg : RotConfig := defaultRotConfig)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.loopRotate f cfg) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  have hwf := PassFlatKit.reifyFunc_wfCheck hf
  have hct := (PassFlatKit.callsOkTF_reify_iff hf).2 hc
  exact (PassFlatKit.denoteFunc_callsOk_iff (loopRotateFlat_wfCheck (reifyFunc f) cfg hwf)).2
    (loopRotateFlat_callsOk (reifyFunc f) cfg hwf hct)

/-- `Fn.loopRotate` preserves `Fn.callsOk` for any well-formed `fn`. -/
public theorem Fn.loopRotate_callsOk {allowed : List SigEntry} {exits : List Sym}
    {fn : Fn} (hf : fn.Wf) (cfg : RotConfig := defaultRotConfig)
    (hc : fn.callsOk allowed exits) : (Fn.loopRotate fn cfg).callsOk allowed exits :=
  Func.loopRotate_callsOk hf cfg hc

end LeanQbe.T
