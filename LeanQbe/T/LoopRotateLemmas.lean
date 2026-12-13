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

private theorem step_let_wp {Γ₀ : Env} {rs cs ts : List Ty} {Q : Post rs} {X : XPost}
    {code : OpCode cs ts} {args : Tup (Arg K) cs} {k k' : TFlat rs}
    {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {s sk : Trie Unit}
    (hse : addArgKeys (levelArgs inVD args) sk = s)
    (hnd : NoneDeadFlat s inVD inVE) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hwf : (TFlat.let_ (.mk code args) k).wfCheck Γ Δ = true) (m : Mem 64)
    (h : wp Γ₀ Q X (denote Val Cont (.let_ (.mk code args) k) vs ls) m)
    (ih : ∀ (r : Tup Val ts), NoneDeadFlat sk (inVD + ts.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels ts outVD))) →
      VEnvOk (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels ts outVD)))
        (pushTup r vs) (pushTup r vs') →
      k.wfCheck (pushTypes ts Γ) Δ = true →
      wp Γ₀ Q X (denote Val Cont k (pushTup r vs) ls) m →
      wp Γ₀ Q X (denote Val Cont k' (pushTup r vs') ls') m) :
    wp Γ₀ Q X (denote Val Cont (.let_ ⟨code, idxArgs outVD
      (flatOptArgs (resolveEnvArgs inVD inVE args))⟩ k') vs' ls') m := by
  subst hse
  dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
  obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
  obtain ⟨args₂, hda', hv⟩ :=
    denoteArgs_flatOpt_resolve hV hnd hwf.1 (argsInTrie_addArgKeys _ _ args) args₁ hda
  dsimp only [denote] at h ⊢; rw [hda] at h; rw [hda']; dsimp only [wp, Op.wp] at h ⊢; rw [hv]
  exact OpCode.wp_mono code _ (fun r hr => ih r
    ((hnd.sub (TrieSub.addArgKeys _ _)).push_someVars (Tup.levels ts _))
    (hV.push_fresh r) hwf.2 hr) h

private theorem step_load_wp {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {t : Ty} {a : Arg K i64} {k k' : TFlat rs}
    {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {s sk : Trie Unit}
    (hse : addArgKey (levelArg inVD a) sk = s)
    (hnd : NoneDeadFlat s inVD inVE) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hwf : (TFlat.load t a k).wfCheck Γ Δ = true) (m : Mem 64)
    (h : wp Γ₀ Q X (denote Val Cont (.load t a k) vs ls) m)
    (ih : ∀ v, NoneDeadFlat sk (inVD + 1) (inVE.insert inVD ⟨t, some (.var outVD)⟩) →
      VEnvOk (t :: Γ) (t :: Γ') (inVD + 1) (outVD + 1)
        (inVE.insert inVD ⟨t, some (.var outVD)⟩) (⟨t, v⟩ :: vs) (⟨t, v⟩ :: vs') →
      k.wfCheck (t :: Γ) Δ = true →
      wp Γ₀ Q X (denote Val Cont k (⟨t, v⟩ :: vs) ls) m →
      wp Γ₀ Q X (denote Val Cont k' (⟨t, v⟩ :: vs') ls') m) :
    wp Γ₀ Q X (denote Val Cont
      (.load t (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))) k') vs' ls') m := by
  subst hse
  dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
  obtain ⟨a₁, hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1
  obtain ⟨a₂, hda', hv⟩ :=
    denoteArg_flatOpt_resolve hV hnd hwf.1 (argInTrie_addArgKey _ _ a) a₁ hda
  dsimp only [denote] at h ⊢; rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]
  rcases h with ⟨v, hld, hk⟩
  exact ⟨v, hld, ih v ((hnd.sub (TrieSub.addArgKey _ _)).cons_some (.var _))
    (hV.push_fresh (ts := [t]) (v, ())) hwf.2 hk⟩

private theorem step_store_wp {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {t : Ty} {v : Arg K t} {a : Arg K i64} {k k' : TFlat rs}
    {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {s sk : Trie Unit}
    (hse : addArgKey (levelArg inVD v) (addArgKey (levelArg inVD a) sk) = s)
    (hnd : NoneDeadFlat s inVD inVE) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hwf : (TFlat.store v a k).wfCheck Γ Δ = true) (m : Mem 64)
    (h : wp Γ₀ Q X (denote Val Cont (.store v a k) vs ls) m)
    (ih : NoneDeadFlat sk inVD inVE → k.wfCheck Γ Δ = true →
      ∀ m', wp Γ₀ Q X (denote Val Cont k vs ls) m' →
        wp Γ₀ Q X (denote Val Cont k' vs' ls') m') :
    wp Γ₀ Q X (denote Val Cont
      (.store (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE v)))
        (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))) k') vs' ls') m := by
  subst hse
  dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
  obtain ⟨v₁, hdv⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
  obtain ⟨a₁, hda⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.2
  obtain ⟨v₂, hdv', hvv⟩ :=
    denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ v) v₁ hdv
  obtain ⟨a₂, hda', hva⟩ :=
    denoteArg_flatOpt_resolve hV hnd hwf.1.2
      ((argInTrie_addArgKey _ _ a).mono (TrieSub.addArgKey _ _)) a₁ hda
  dsimp only [denote] at h ⊢; rw [hdv, hda] at h; rw [hdv', hda']; dsimp only [wp] at h ⊢
  rw [hvv, hva]
  exact ⟨h.1, ih (hnd.sub ((TrieSub.addArgKey _ _).trans (TrieSub.addArgKey _ _))) hwf.2 _ h.2⟩

private theorem step_call_wp {Γ₀ : Env} {rs cs bs : List Ty} {Q : Post rs} {X : XPost}
    {f : Sym} {hint : InlineHint} {args : Tup (Arg K) cs} {k k' : TFlat rs}
    {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {s sk : Trie Unit}
    (hse : addArgKeys (levelArgs inVD args) sk = s)
    (hnd : NoneDeadFlat s inVD inVE) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hwf : (TFlat.call f bs args k hint).wfCheck Γ Δ = true) (m : Mem 64)
    (h : wp Γ₀ Q X (denote Val Cont (.call f bs args k hint) vs ls) m)
    (ih : ∀ (r : Tup Val bs) m', NoneDeadFlat sk (inVD + bs.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels bs outVD))) →
      VEnvOk (pushTypes bs Γ) (pushTypes bs Γ') (inVD + bs.length) (outVD + bs.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels bs outVD)))
        (pushTup r vs) (pushTup r vs') →
      k.wfCheck (pushTypes bs Γ) Δ = true →
      wp Γ₀ Q X (denote Val Cont k (pushTup r vs) ls) m' →
      wp Γ₀ Q X (denote Val Cont k' (pushTup r vs') ls') m') :
    wp Γ₀ Q X (denote Val Cont
      (.call f bs (idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))) k' hint)
      vs' ls') m := by
  subst hse
  dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
  obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1
  obtain ⟨args₂, hda', hv⟩ :=
    denoteArgs_flatOpt_resolve hV hnd hwf.1 (argsInTrie_addArgKeys _ _ args) args₁ hda
  dsimp only [denote] at h ⊢; rw [hda] at h; rw [hda']; dsimp only [wp] at h ⊢; rw [hv]
  rcases h with ⟨P, E, hG, hP, hE⟩
  exact ⟨P, E, hG, fun r m' hr => ih r m'
    ((hnd.sub (TrieSub.addArgKeys _ _)).push_someVars (Tup.levels bs _))
    (hV.push_fresh r) hwf.2 (hP r m' hr), hE⟩

private theorem step_callTable_wp {Γ₀ : Env} {rs cs bs : List Ty} {Q : Post rs} {X : XPost}
    {tbl : CallTable} {idx : Arg K i32} {args : Tup (Arg K) cs} {k k' : TFlat rs}
    {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {s sk : Trie Unit}
    (hse : addArgKey (levelArg inVD idx) (addArgKeys (levelArgs inVD args) sk) = s)
    (hnd : NoneDeadFlat s inVD inVE) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hwf : (TFlat.callTable tbl bs idx args k).wfCheck Γ Δ = true) (m : Mem 64)
    (h : wp Γ₀ Q X (denote Val Cont (.callTable tbl bs idx args k) vs ls) m)
    (ih : ∀ (r : Tup Val bs) m', NoneDeadFlat sk (inVD + bs.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels bs outVD))) →
      VEnvOk (pushTypes bs Γ) (pushTypes bs Γ') (inVD + bs.length) (outVD + bs.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels bs outVD)))
        (pushTup r vs) (pushTup r vs') →
      k.wfCheck (pushTypes bs Γ) Δ = true →
      wp Γ₀ Q X (denote Val Cont k (pushTup r vs) ls) m' →
      wp Γ₀ Q X (denote Val Cont k' (pushTup r vs') ls') m') :
    wp Γ₀ Q X (denote Val Cont
      (.callTable tbl bs (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE idx)))
        (idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))) k') vs' ls') m := by
  subst hse
  dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
  obtain ⟨idx₁, hdi⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
  obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.1.2
  obtain ⟨idx₂, hdi', hvi⟩ :=
    denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ idx) idx₁ hdi
  obtain ⟨args₂, hda', hv⟩ :=
    denoteArgs_flatOpt_resolve hV hnd hwf.1.2
      ((argsInTrie_addArgKeys _ _ args).mono (TrieSub.addArgKey _ _)) args₁ hda
  dsimp only [denote] at h ⊢; rw [hdi, hda] at h; rw [hdi', hda']; dsimp only [wp] at h ⊢
  rw [hvi, hv]
  rcases h with ⟨f, hf, P, E, hG, hP, hE⟩
  exact ⟨f, hf, P, E, hG, fun r m' hr => ih r m'
    ((hnd.sub ((TrieSub.addArgKeys _ _).trans (TrieSub.addArgKey _ _))).push_someVars
      (Tup.levels bs _))
    (hV.push_fresh r) hwf.2 (hP r m' hr), hE⟩

private theorem step_stackalloc_wp {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {size align : Nat} {ts : List Ty} {body body' k k' : TFlat rs}
    {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {s sb sk : Trie Unit}
    (hse : trieUnion sb sk = s)
    (hnd : NoneDeadFlat s inVD inVE) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hwf : (TFlat.stackalloc size align ts body k).wfCheck Γ Δ = true) (m : Mem 64)
    (h : wp Γ₀ Q X (denote Val Cont (.stackalloc size align ts body k) vs ls) m)
    (ih_body : ∀ p (Q' : Post rs) (X' : XPost) (done : Cont ts) m_all,
      NoneDeadFlat sb (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩) →
      VEnvOk (i64 :: Γ) (i64 :: Γ') (inVD + 1) (outVD + 1)
        (inVE.insert inVD ⟨i64, some (.var outVD)⟩) (⟨i64, p⟩ :: vs) (⟨i64, p⟩ :: vs') →
      LEnvWp Γ₀ Q' X' (i64 :: Γ') (⟨i64, p⟩ :: vs') [ts] [ts] 1 1
        (Trie.empty.insert 0 ⟨ts, true⟩) (Trie.empty.insert 0 ⟨ts, .keep 0⟩)
        [⟨ts, done⟩] [⟨ts, done⟩] →
      body.wfCheck (i64 :: Γ) [ts] = true →
      wp Γ₀ Q' X' (denote Val Cont body (⟨i64, p⟩ :: vs) [⟨ts, done⟩]) m_all →
      wp Γ₀ Q' X' (denote Val Cont body' (⟨i64, p⟩ :: vs') [⟨ts, done⟩]) m_all)
    (ih_k : ∀ (res : Tup Val ts) m',
      NoneDeadFlat sk (inVD + ts.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels ts outVD))) →
      VEnvOk (pushTypes ts Γ) (pushTypes ts Γ') (inVD + ts.length) (outVD + ts.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels ts outVD)))
        (pushTup res vs) (pushTup res vs') →
      k.wfCheck (pushTypes ts Γ) Δ = true →
      wp Γ₀ Q X (denote Val Cont k (pushTup res vs) ls) m' →
      wp Γ₀ Q X (denote Val Cont k' (pushTup res vs') ls') m') :
    wp Γ₀ Q X (denote Val Cont (.stackalloc size align ts body' k') vs' ls') m := by
  subst hse
  dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
  dsimp only [denote, wp] at h ⊢
  refine ⟨h.1, fun p bs hal hlen m_all hsep done hd₂ => ?_⟩
  have hd₁ : ∀ res m_out,
      (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
        wp Γ₀ Q X (denote Val Cont k (pushTup res vs) ls) m') → done res m_out :=
    fun res m_out ⟨m', hm', hk⟩ =>
      hd₂ res m_out ⟨m', hm', ih_k res m'
        ((hnd.sub (TrieSub.union_right _ _)).push_someVars (Tup.levels ts _))
        (hV.push_fresh res) hwf.2 hk⟩
  let Q' : Post rs := fun r m_out =>
    ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m'
  let X' : XPost := fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out
  have hL0 : LEnvWp Γ₀ Q' X' (i64 :: Γ') (⟨i64, p⟩ :: vs') [] [ts] 0 1 .empty .empty
      [] [⟨ts, done⟩] :=
    ⟨rfl, .nil, rfl, .cons .nil, fun _ _ h0 _ => absurd h0 (Nat.not_lt_zero _)⟩
  have hLb := hL0.cons true (.keep 0) done fun _ => ⟨Nat.zero_lt_one, rfl, done, by
    dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self ts done, fun _ _ hx => hx⟩
  exact ih_body p Q' X' done m_all
    ((hnd.sub (TrieSub.union_left _ _)).cons_some (.var outVD))
    (hV.push_fresh (ts := [i64]) (p, ())) hLb hwf.1 (h.2 p bs hal hlen m_all hsep done hd₁)

private theorem step_jnz_wp {Γ₀ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg K .bool} {t t' e e' : TFlat rs}
    {Γ Γ' : List Ty} {Δ : List (List Ty)} {inVD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {vs vs' : List ((t : Ty) × Val t)}
    {ls ls' : List ((ts : List Ty) × Cont ts)} {s st se : Trie Unit}
    (hse : addArgKey (levelArg inVD c) (trieUnion st se) = s)
    (hnd : NoneDeadFlat s inVD inVE) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hwf : (TFlat.jnz c t e).wfCheck Γ Δ = true) (m : Mem 64)
    (h : wp Γ₀ Q X (denote Val Cont (.jnz c t e) vs ls) m)
    (ih_t : NoneDeadFlat st inVD inVE → t.wfCheck Γ Δ = true →
      wp Γ₀ Q X (denote Val Cont t vs ls) m → wp Γ₀ Q X (denote Val Cont t' vs' ls') m)
    (ih_e : NoneDeadFlat se inVD inVE → e.wfCheck Γ Δ = true →
      wp Γ₀ Q X (denote Val Cont e vs ls) m → wp Γ₀ Q X (denote Val Cont e' vs' ls') m) :
    wp Γ₀ Q X (denote Val Cont
      (.jnz (idxArg outVD (flatOptArg (resolveEnvArg inVD inVE c))) t' e') vs' ls') m := by
  subst hse
  dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
  obtain ⟨c₁, hdc⟩ := denoteArg_eq_of_checkArg_isSome hV.2.1 hwf.1.1
  obtain ⟨c₂, hdc', hv⟩ :=
    denoteArg_flatOpt_resolve hV hnd hwf.1.1 (argInTrie_addArgKey _ _ c) c₁ hdc
  dsimp only [denote] at h ⊢; rw [hdc] at h; rw [hdc']; dsimp only [wp] at h ⊢; rw [hv]
  exact ⟨fun ht => ih_t (hnd.sub ((TrieSub.union_left _ _).trans (TrieSub.addArgKey _ _)))
      hwf.1.2 (h.1 ht),
    fun he => ih_e (hnd.sub ((TrieSub.union_right _ _).trans (TrieSub.addArgKey _ _)))
      hwf.2 (h.2 he)⟩

private theorem step_jump_wp {Γ₀ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    (keepOnBoth : Bool) {j : Nat} {args : Tup (Arg K) ts}
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls' : List ((ts : List Ty) × Cont ts)}
    {s : Trie Unit}
    (hval : (match resolveLabel inLD inLEb ts j with
      | some true => pure (addArgKeys (levelArgs inVD args) .empty)
      | _ => none) = some s)
    (hnd : NoneDeadFlat s inVD inVE) (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls')
    (hwf : (TFlat.jump j args : TFlat rs).wfCheck Γ Δ = true) (m : Mem 64)
    (h : wp Γ₀ Q X (denote Val Cont (.jump j args) vs ls) m) :
    wp Γ₀ Q X (denote Val Cont
      (let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
        match resolveLabel inLD inLE ts j with
        | some (.expandOrKeep f lHdr) =>
          cond keepOnBoth (.jump (idxLabel outLD lHdr) args')
            (f outVD outLD (flatOptArgs (resolveEnvArgs inVD inVE args)))
        | some (.expand f) => f outVD outLD (flatOptArgs (resolveEnvArgs inVD inVE args))
        | some (.keep l) => .jump (idxLabel outLD l) args'
        | some .dead | none => .hlt) vs' ls') m := by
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
    dsimp only [resolveLabel] at hval; rw [hfb] at hval; dsimp only at hval
    rw [PassFlatKit.castListTy_self] at hval
    cases b with
    | false => cases hval
    | true =>
      simp only [pure, Option.some.injEq] at hval; subst hval
      obtain ⟨args₁, hda⟩ := denoteArgs_eq_of_checkArgs_isSome hV.2.1 hwf.2
      obtain ⟨args₂, hda', hv⟩ :=
        denoteArgs_flatOpt_resolve hV hnd hwf.2 (argsInTrie_addArgKeys _ _ args) args₁ hda
      dsimp only [denote] at h; rw [hls, hda] at h; dsimp only [wp] at h
      dsimp only [resolveLabel]; rw [hfp]; dsimp only; rw [PassFlatKit.castListTy_self]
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
        have hVd := hV.2.2.1; have hLd := hL.2.2.1
        rw [← hVd] at hcargs hda'; rw [← hVd, ← hLd]
        exact hpb Γ' Δ' vs' ls' _ hV.2.2.2.1 hL.2.2.2.1
          (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.refl vs')
          (PassFlatKit.LvlExtends.refl Δ') (PassFlatKit.LvlExtends.refl ls')
          hcargs args₂ hda' m h
      | expandOrKeep f lHdr =>
        cases keepOnBoth with
        | true =>
          obtain ⟨⟨hout, _, J', hls', hjm⟩, _⟩ := hpb
          have hlk' : lookupL ls' ts' (idxLabel outLD lHdr) = some J' := by
            dsimp only [idxLabel]; simp only [hout, ↓reduceIte]; exact hls'
          dsimp only [cond, denote]; rw [hlk', hda']; dsimp only [wp]; rw [hv]
          exact hjm _ m h
        | false =>
          dsimp only [cond]; rw [← hv] at h
          have hcargs := checkArgs_flatOpt_resolve hV.wf hwf.2
          have hVd := hV.2.2.1; have hLd := hL.2.2.1
          rw [← hVd] at hcargs hda'; rw [← hVd, ← hLd]
          exact hpb.2 Γ' Δ' vs' ls' _ hV.2.2.2.1 hL.2.2.2.1
            (PassFlatKit.LvlExtends.refl Γ') (PassFlatKit.LvlExtends.refl vs')
            (PassFlatKit.LvlExtends.refl Δ') (PassFlatKit.LvlExtends.refl ls')
            hcargs args₂ hda' m h
      | dead => exact False.elim hpb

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
  | .let_ (.mk _ _) k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    exact step_let_wp (Option.some.inj hse) hnd hV hwf m h fun r hnd' hV' hwf' hr =>
      flatExprFlat_wp Γ₀ Q X k hvk hnd' hV' (hL.push_Vout r) hwf' m hr
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h =>
    False.elim h
  | .load t _ k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    exact step_load_wp (Option.some.inj hse) hnd hV hwf m h fun v hnd' hV' hwf' hk =>
      flatExprFlat_wp Γ₀ Q X k hvk hnd' hV' (hL.push_Vout (ts := [t]) (v, ())) hwf' m hk
  | .store _ _ k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    exact step_store_wp (Option.some.inj hse) hnd hV hwf m h fun hnd' hwf' m' hk =>
      flatExprFlat_wp Γ₀ Q X k hvk hnd' hV hL hwf' m' hk
  | .call _ _ _ k _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    exact step_call_wp (Option.some.inj hse) hnd hV hwf m h fun r m' hnd' hV' hwf' hr =>
      flatExprFlat_wp Γ₀ Q X k hvk hnd' hV' (hL.push_Vout r) hwf' m' hr
  | .callTable _ _ _ _ k, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    exact step_callTable_wp (Option.some.inj hse) hnd hV hwf m h fun r m' hnd' hV' hwf' hr =>
      flatExprFlat_wp Γ₀ Q X k hvk hnd' hV' (hL.push_Vout r) hwf' m' hr
  | .callInd fn _ args _, _, _, _, _, _, _, _, _, _, _, _, vs, _, _, _, _, _, _, _, _, _, _, h => by
    dsimp only [denote] at h
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at h <;> exact False.elim h
  | .stackalloc _ _ _ body k, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨sb, hvb, hval⟩
    rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
    exact step_stackalloc_wp (Option.some.inj hse) hnd hV hwf m h
      (fun _ Q' X' _ m_all hnd' hVb hLb hwf' hb =>
        flatExprFlat_wp Γ₀ Q' X' body hvb hnd' hVb hLb hwf' m_all hb)
      (fun res m' hnd' hVk hwf' hk =>
        flatExprFlat_wp Γ₀ Q X k hvk hnd' hVk (hL.push_Vout res) hwf' m' hk)
  | .jnz _ t e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hval, hnd, hV, hL, hwf, m, h => by
    dsimp only [validateLeafFlat] at hval
    rcases Option.bind_eq_some_iff.1 hval with ⟨st, hvt, hval⟩
    rcases Option.bind_eq_some_iff.1 hval with ⟨se, hve, hse⟩
    exact step_jnz_wp (Option.some.inj hse) hnd hV hwf m h
      (fun hnd' hwf' ht => flatExprFlat_wp Γ₀ Q X t hvt hnd' hV hL hwf' m ht)
      (fun hnd' hwf' he => flatExprFlat_wp Γ₀ Q X e hve hnd' hV hL hwf' m he)
  | .jump (ts := ts) j _, _, _, _, _, _, _, inLD, _, _, _, inLE, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    have hj := step_jump_wp false hval hnd hV hL hwf m h
    dsimp only [flatExprFlat]
    cases hres : resolveLabel inLD inLE ts j with
    | none => rw [hres] at hj; exact hj
    | some p => rw [hres] at hj; cases p <;> exact hj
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
        obtain ⟨ie', hpeel, hVo, hndo, hwfo⟩ :=
          hdrPeelFlat_wp_env dir wantCont ss ms.tail
            (LoopRotate.tupSplit (filterTys [t] (ms.headD [])) params).2 k hv_rest tl hvh' hchk.2
            (hnd.push_widen [t] (ms.headD []) _ hchk.1)
            (hV.push_widen [t] (ms.headD []) _ (v, ()) hlat1) hlat2 hwf.2
        refine ⟨ie', ?_, ?_, ?_, hwfo⟩
        · dsimp only [hdrPeelFlat, hdrStepCount, HdrStep.tys, insertTupEnv] at hpeel ⊢
          rw [tyDecEq_self_isTrue]; simpa only [List.length_singleton, Nat.add_assoc] using hpeel
        · dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys, pushTypes, pushTup]
            at hVo ⊢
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

private theorem hdrEmitFlat_stepBind_wp (Γ₀ : Env) {rs tailC tailX : List Ty}
    (Q : Post rs) (X : XPost) (dir : Bool)
    (tc : Tup (Arg K) tailC) (tx : Tup (Arg K) tailX)
    (vc : Tup Val tailC) (vx : Tup Val tailX)
    (dts : List Ty) (ss : HdrPlan) (cMs xMs : List (List Bool)) (r : Tup Val dts)
    {Γ Γ' : List Ty} {Δ Δ' : List (List Ty)} {inVD outVD inLD outLD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    {vs vs' : List ((t : Ty) × Val t)} {ls ls' : List ((ts : List Ty) × Cont ts)}
    {sh' : Trie Unit} {armT armE : TFlat rs}
    (kC : Nat → Tup (Arg K) (filterTys dts (cMs.headD []) ++ stepMasksSig ss cMs.tail tailC) →
      TFlat rs)
    (kX : TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
      Tup (Arg K) (filterTys dts (xMs.headD []) ++ stepMasksSig ss xMs.tail tailX) → TFlat rs)
    (hnd' : NoneDeadFlat sh' inVD inVE)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL : LEnvWp Γ₀ Q X Γ' vs' Δ Δ' inLD outLD inLEb inLE ls ls')
    (htc : checkArgs Γ' (idxArgs outVD tc) = true)
    (hd_tc : ∃ tc', denoteArgs vs' (idxArgs outVD tc) = some tc' ∧ vals tc' = vc)
    (htx : checkArgs Γ' (idxArgs outVD tx) = true)
    (hd_tx : ∃ tx', denoteArgs vs' (idxArgs outVD tx) = some tx' ∧ vals tx' = vx)
    (hkC : ∀ Γ2 vs2 rotArgs (hv : Tup Val dts × HdrVals ss) m',
      CtxTypes Γ2 vs2 → VExtends Γ' Γ2 → VExtendsVal vs' vs2 →
      checkArgs Γ2 (idxArgs Γ2.length rotArgs) = true →
      (∃ ra', denoteArgs vs2 (idxArgs Γ2.length rotArgs) = some ra' ∧
        vals ra' = LoopRotate.tupAppend (tupSelectVals dts (cMs.headD []) hv.1)
          (hdrSelect ss cMs.tail hv.2 vc)) →
      wp Γ₀ Q X (denote Val Cont (if dir then armT else armE)
        (hdrPushVals ss hv.2 (pushTup hv.1 vs)) ls) m' →
      wp Γ₀ Q X (denote Val Cont (kC Γ2.length rotArgs) vs2 ls') m')
    (hkX : ∀ Γ2 vs2 ie exArgs (hv : Tup Val dts × HdrVals ss) m',
      CtxTypes Γ2 vs2 → VExtends Γ' Γ2 → VExtendsVal vs' vs2 →
      VEnvOk (hdrPushTys ss (pushTypes dts Γ)) Γ2 (inVD + dts.length + hdrStepCount ss)
        Γ2.length ie (hdrPushVals ss hv.2 (pushTup hv.1 vs)) vs2 →
      (∀ s₂, NoneDeadFlat s₂ (inVD + dts.length)
          (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels dts outVD))) →
        NoneDeadFlat s₂ (inVD + dts.length + hdrStepCount ss) ie) →
      (if dir then armE else armT).wfCheck (hdrPushTys ss (pushTypes dts Γ)) Δ = true →
      checkArgs Γ2 (idxArgs Γ2.length exArgs) = true →
      (∃ xa', denoteArgs vs2 (idxArgs Γ2.length exArgs) = some xa' ∧
        vals xa' = LoopRotate.tupAppend (tupSelectVals dts (xMs.headD []) hv.1)
          (hdrSelect ss xMs.tail hv.2 vx)) →
      wp Γ₀ Q X (denote Val Cont (if dir then armE else armT)
        (hdrPushVals ss hv.2 (pushTup hv.1 vs)) ls) m' →
      wp Γ₀ Q X (denote Val Cont
        (kX (if dir then armE else armT) (inVD + dts.length + hdrStepCount ss) ie
          Γ2.length exArgs) vs2 ls') m')
    {res : TFlat rs} {m : Mem 64}
    (ih : NoneDeadFlat sh' (inVD + dts.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels dts outVD))) →
      VEnvOk (pushTypes dts Γ) (pushTypes dts Γ') (inVD + dts.length) (outVD + dts.length)
        (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels dts outVD)))
        (pushTup r vs) (pushTup r vs') →
      LEnvWp Γ₀ Q X (pushTypes dts Γ') (pushTup r vs') Δ Δ' inLD outLD inLEb inLE ls ls' →
      checkArgs (pushTypes dts Γ') (idxArgs (outVD + dts.length) tc) = true →
      (∃ tc', denoteArgs (pushTup r vs') (idxArgs (outVD + dts.length) tc) = some tc' ∧
        vals tc' = vc) →
      checkArgs (pushTypes dts Γ') (idxArgs (outVD + dts.length) tx) = true →
      (∃ tx', denoteArgs (pushTup r vs') (idxArgs (outVD + dts.length) tx) = some tx' ∧
        vals tx' = vx) →
      (∀ Γ2 vs2 rest hv_rest m',
        CtxTypes Γ2 vs2 → VExtends (pushTypes dts Γ') Γ2 → VExtendsVal (pushTup r vs') vs2 →
        checkArgs Γ2 (idxArgs Γ2.length rest) = true →
        (∃ ra', denoteArgs vs2 (idxArgs Γ2.length rest) = some ra' ∧
          vals ra' = hdrSelect ss cMs.tail hv_rest vc) →
        wp Γ₀ Q X (denote Val Cont (if dir then armT else armE)
          (hdrPushVals ss hv_rest (pushTup r vs)) ls) m' →
        wp Γ₀ Q X (denote Val Cont (kC Γ2.length (LoopRotate.tupAppend
          (tupSelectArgs dts (cMs.headD []) (toArgTup (Tup.levels dts outVD))) rest))
          vs2 ls') m') →
      (∀ Γ2 vs2 ie rest hv_rest m',
        CtxTypes Γ2 vs2 → VExtends (pushTypes dts Γ') Γ2 → VExtendsVal (pushTup r vs') vs2 →
        VEnvOk (hdrPushTys ss (pushTypes dts Γ)) Γ2 (inVD + dts.length + hdrStepCount ss)
          Γ2.length ie (hdrPushVals ss hv_rest (pushTup r vs)) vs2 →
        (∀ s₂, NoneDeadFlat s₂ (inVD + dts.length)
            (insertTupEnv inVD inVE (someVarsToOpt (Tup.levels dts outVD))) →
          NoneDeadFlat s₂ (inVD + dts.length + hdrStepCount ss) ie) →
        (if dir then armE else armT).wfCheck (hdrPushTys ss (pushTypes dts Γ)) Δ = true →
        checkArgs Γ2 (idxArgs Γ2.length rest) = true →
        (∃ xa', denoteArgs vs2 (idxArgs Γ2.length rest) = some xa' ∧
          vals xa' = hdrSelect ss xMs.tail hv_rest vx) →
        wp Γ₀ Q X (denote Val Cont (if dir then armE else armT)
          (hdrPushVals ss hv_rest (pushTup r vs)) ls) m' →
        wp Γ₀ Q X (denote Val Cont (kX (if dir then armE else armT)
          (inVD + dts.length + hdrStepCount ss) ie Γ2.length (LoopRotate.tupAppend
          (tupSelectArgs dts (xMs.headD []) (toArgTup (Tup.levels dts outVD))) rest))
          vs2 ls') m') →
      wp Γ₀ Q X (denote Val Cont res (pushTup r vs') ls') m) :
    wp Γ₀ Q X (denote Val Cont res (pushTup r vs') ls') m := by
  have hVd : Γ'.length = outVD := hV.2.2.1
  have hlen1 : (pushTypes dts Γ').length = outVD + dts.length := by rw [length_pushTypes, hVd]
  have hExt1 : VExtends Γ' (pushTypes dts Γ') := PassFlatKit.LvlExtends.pushTypes_right dts Γ'
  have hVExt1 : VExtendsVal vs' (pushTup r vs') := PassFlatKit.LvlExtends.pushTup_right r vs'
  have hlen' : Γ'.length = vs'.length := ctxTypes_len_eq hV.2.2.2.1
  have hlen1' : (pushTypes dts Γ').length = (pushTup r vs').length :=
    ctxTypes_len_eq (ctxTypes_pushTup hV.2.2.2.1 r)
  have htc1 : checkArgs (pushTypes dts Γ') (idxArgs (outVD + dts.length) tc) = true := by
    rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hVd ▸ htc)
  have htx1 : checkArgs (pushTypes dts Γ') (idxArgs (outVD + dts.length) tx) = true := by
    rw [← hlen1]; exact checkArgs_idxArgs_ext hExt1 (hVd ▸ htx)
  have hd_tc1 : ∃ tc', denoteArgs (pushTup r vs') (idxArgs (outVD + dts.length) tc) =
      some tc' ∧ vals tc' = vc := by
    obtain ⟨tc', h1, h2⟩ := hd_tc
    exact ⟨tc', by
      rw [← hlen1, hlen1']; exact denoteArgs_idxArgs_ext hVExt1 (by rwa [← hlen', hVd]), h2⟩
  have hd_tx1 : ∃ tx', denoteArgs (pushTup r vs') (idxArgs (outVD + dts.length) tx) =
      some tx' ∧ vals tx' = vx := by
    obtain ⟨tx', h1, h2⟩ := hd_tx
    exact ⟨tx', by
      rw [← hlen1, hlen1']; exact denoteArgs_idxArgs_ext hVExt1 (by rwa [← hlen', hVd]), h2⟩
  have hlat1 : LevelsAt (pushTypes dts Γ') (pushTup r vs') (Tup.levels dts outVD) r :=
    hVd ▸ LevelsAt.of_pushTup hV.2.2.2.1 r
  refine ih (hnd'.push_someVars (Tup.levels dts outVD)) (hV.push_fresh r) (hL.push_Vout r)
    htc1 hd_tc1 htx1 hd_tx1
    (fun Γ2 vs2 rest hv_rest m' hΓ2 hE2 hVE2 hrest ⟨ra', hd_r, hvr⟩ hwC => ?_)
    (fun Γ2 vs2 ie rest hv_rest m' hΓ2 hE2 hVE2 hV2 hnd2 hwf2 hrest ⟨xa', hd_x, hvx⟩ hwX => ?_)
  · have hlat2 := hlat1.ext (ctxTypes_pushTup hV.2.2.2.1 r) hΓ2 hE2 hVE2
    have hc_ys := checkArgs_tupSelectArgs dts (cMs.headD []) hlat2.wf.toArgTup_checkArgs
    obtain ⟨ys', hd_ys, hvy⟩ := hlat2.toArgTup_denoteArgs
    exact hkC Γ2 vs2 _ (r, hv_rest) m' hΓ2 (hExt1.trans hE2) (hVExt1.trans hVE2)
      (by rw [idxArgs_tupAppend, checkArgs_tupAppend, hc_ys, hrest]; rfl)
      ⟨_, by rw [idxArgs_tupAppend]
             exact denoteArgs_tupAppend vs2 (denoteArgs_tupSelectArgs dts _ hd_ys) hd_r,
        by rw [vals_tupAppend, vals_tupSelectArgs, hvy, hvr]⟩
      hwC
  · have hlat2 := hlat1.ext (ctxTypes_pushTup hV.2.2.2.1 r) hΓ2 hE2 hVE2
    have hc_ys := checkArgs_tupSelectArgs dts (xMs.headD []) hlat2.wf.toArgTup_checkArgs
    obtain ⟨ys', hd_ys, hvy⟩ := hlat2.toArgTup_denoteArgs
    exact hkX Γ2 vs2 ie _ (r, hv_rest) m' hΓ2 (hExt1.trans hE2) (hVExt1.trans hVE2)
      hV2 hnd2 hwf2
      (by rw [idxArgs_tupAppend, checkArgs_tupAppend, hc_ys, hrest]; rfl)
      ⟨_, by rw [idxArgs_tupAppend]
             exact denoteArgs_tupAppend vs2 (denoteArgs_tupSelectArgs dts _ hd_ys) hd_x,
        by rw [vals_tupAppend, vals_tupSelectArgs, hvy, hvx]⟩
      hwX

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
  | .let_ dts :: ss, cMs, xMs, tf, _, _, _, _, inVD, outVD, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hvh, hnd, hV, hL, hwf, htc, hd_tc, htx, hd_tx,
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
          exact OpCode.wp_mono code _ (fun r hr =>
            hdrEmitFlat_stepBind_wp Γ₀ Q X dir tc tx vc vx dts ss cMs xMs r kC kX
              (hnd.sub (TrieSub.addArgKeys _ _)) hV hL htc hd_tc htx hd_tx hkC
              (fun Γ2 vs2 ie xa hv_r m' h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
                rw [show inVD + dts.length + hdrStepCount ss =
                  inVD + hdrStepCount (.let_ dts :: ss) by
                  dsimp only [hdrStepCount, HdrStep.tys]; omega]
                exact hkX Γ2 vs2 ie xa hv_r m' h1 h2 h3
                  (by dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys]
                      simpa only [Nat.add_assoc] using h4)
                  (fun s₂ h0 => by
                    dsimp only [hdrStepCount, HdrStep.tys]
                    simpa only [Nat.add_assoc] using
                      h5 s₂ (h0.push_someVars (Tup.levels dts outVD)))
                  h6 h7 h8 h9)
              fun hnd1 hV1 hL1 htc1 hd_tc1 htx1 hd_tx1 hkC1 hkX1 =>
                hdrEmitFlat_wp Γ₀ Q X dir tc tx vc vx ss cMs.tail xMs.tail k hvh'
                  hnd1 hV1 hL1 hwf.2 htc1 hd_tc1 htx1 hd_tx1 _ _ hkC1 hkX1 m hr) h
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh
  | .load t :: ss, cMs, xMs, tf, _, _, _, _, inVD, outVD, _, _, _, _, _,
      _, _, _, _, _, _, _, _, hvh, hnd, hV, hL, hwf, htc, hd_tc, htx, hd_tx,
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
        exact ⟨v, hld,
          hdrEmitFlat_stepBind_wp Γ₀ Q X dir tc tx vc vx [t] ss cMs xMs (v, ()) kC kX
            (hnd.sub (TrieSub.addArgKey _ _)) hV hL htc hd_tc htx hd_tx hkC
            (fun Γ2 vs2 ie xa hv_r m' h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
              rw [show inVD + [t].length + hdrStepCount ss =
                inVD + hdrStepCount (.load t :: ss) by
                dsimp only [hdrStepCount, HdrStep.tys, List.length_singleton]; omega]
              exact hkX Γ2 vs2 ie xa hv_r m' h1 h2 h3
                (by dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys,
                      pushTypes, pushTup] at h4 ⊢
                    simpa only [List.length_singleton, Nat.add_assoc] using h4)
                (fun s₂ h0 => by
                  dsimp only [hdrStepCount, HdrStep.tys]
                  simpa only [List.length_singleton, Nat.add_assoc] using
                    h5 s₂ (h0.cons_some (.var outVD)))
                (by dsimp only [hdrPushTys, pushTypes] at h6 ⊢; exact h6) h7 h8
                (by dsimp only [hdrPushVals, pushTup] at h9 ⊢; exact h9))
            fun hnd1 hV1 hL1 htc1 hd_tc1 htx1 hd_tx1 hkC1 hkX1 =>
              hdrEmitFlat_wp Γ₀ Q X dir tc tx vc vx ss cMs.tail xMs.tail k hvh'
                hnd1 hV1 hL1 hwf.2 htc1 hd_tc1 htx1 hd_tx1 _ _ hkC1 hkX1 m hk⟩
    | _ => dsimp only [validateHdrFlat] at hvh; cases hvh
  | .test tdir :: ss, cMs, xMs, tf, Γ, Γ', Δ, _, inVD, _, _, _, inVE, _, _,
      vs, vs', ls, ls', _, armT, armE, _, hvh, hnd, hV, hL, hwf, htc, hd_tc, htx, hd_tx,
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
      have hkX' : ∀ Γ2 vs2 ie xa hv_r m',
          CtxTypes Γ2 vs2 → VExtends Γ' Γ2 → VExtendsVal vs' vs2 →
          VEnvOk (hdrPushTys ss Γ) Γ2 (inVD + hdrStepCount ss) Γ2.length ie
            (hdrPushVals ss hv_r vs) vs2 →
          (∀ s₂, NoneDeadFlat s₂ inVD inVE → NoneDeadFlat s₂ (inVD + hdrStepCount ss) ie) →
          (if dir then armE else armT).wfCheck (hdrPushTys ss Γ) Δ = true →
          checkArgs Γ2 (idxArgs Γ2.length xa) = true →
          (∃ xa', denoteArgs vs2 (idxArgs Γ2.length xa) = some xa' ∧
            vals xa' = hdrSelect ss xMs.tail hv_r vx) →
          wp Γ₀ Q X (denote Val Cont (if dir then armE else armT)
            (hdrPushVals ss hv_r vs) ls) m' →
          wp Γ₀ Q X (denote Val Cont (kX (if dir then armE else armT)
            (inVD + hdrStepCount ss) ie Γ2.length xa) vs2 ls') m' :=
        fun Γ2 vs2 ie xa hv_r m' hΓ2 hE2 hVE2 hV2 hnd2 hwf2 hxa hd_x hwX => by
          rw [show inVD + hdrStepCount ss = inVD + hdrStepCount (.test tdir :: ss) by
            dsimp only [hdrStepCount, HdrStep.tys, List.length_nil]; omega]
          exact hkX Γ2 vs2 ie xa ((), hv_r) m' hΓ2 hE2 hVE2
            (by dsimp only [hdrPushTys, hdrPushVals, hdrStepCount, HdrStep.tys, List.length_nil]
                simpa only [Nat.zero_add] using hV2)
            (fun s₂ h0 => by
              dsimp only [hdrStepCount, HdrStep.tys, List.length_nil]
              simpa only [Nat.zero_add] using hnd2 s₂ h0)
            hwf2 hxa hd_x hwX
      dsimp only [hdrEmitFlat, denote] at h ⊢; rw [hdc] at h
      cases tdir
      · simp only [Bool.false_eq_true, ↓reduceIte] at hvx_leaf hvh' ⊢; dsimp only [denote]
        rw [hdc']; dsimp only [wp] at h ⊢; rw [hv]
        exact ⟨fun ht => flatExprFlat_wp Γ₀ Q X armT' hvx_leaf hnd_sx hV hL hwf.1.2 m (h.1 ht),
          fun hf => hdrEmitFlat_wp Γ₀ Q X dir tc tx vc vx ss cMs.tail xMs.tail armE'
            hvh' hnd_sh hV hL hwf.2 htc hd_tc htx hd_tx kC kX
            (fun Γ2 vs2 ra hv_r => hkC Γ2 vs2 ra ((), hv_r)) hkX' m (h.2 hf)⟩
      · simp only [↓reduceIte] at hvx_leaf hvh' ⊢; dsimp only [denote]
        rw [hdc']; dsimp only [wp] at h ⊢; rw [hv]
        exact ⟨fun ht => hdrEmitFlat_wp Γ₀ Q X dir tc tx vc vx ss cMs.tail xMs.tail armT'
            hvh' hnd_sh hV hL hwf.1.2 htc hd_tc htx hd_tx kC kX
            (fun Γ2 vs2 ra hv_r => hkC Γ2 vs2 ra ((), hv_r)) hkX' m (h.1 ht),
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

private theorem lookupL_idxLabel_ext {ts : List Ty} {Δ₀ Δc : List (List Ty)}
    {ls₀ lsc : List ((ts : List Ty) × Cont ts)} {J_idx : Nat} {J : Cont ts}
    (hlen₀ : Δ₀.length = ls₀.length) (hΔc : CtxTypes Δc lsc)
    (hLc : LExtends Δ₀ Δc) (hLcc : LExtendsCont ls₀ lsc)
    (hJ_lt : J_idx < Δ₀.length)
    (hJ_lk : lookupL ls₀ ts (ls₀.length - 1 - J_idx) = some J) :
    lookupL lsc ts (idxLabel Δc.length J_idx) = some J := by
  have hlt' : J_idx < Δc.length := Nat.lt_of_lt_of_le hJ_lt hLc.1
  dsimp only [idxLabel, lookupL]; simp only [hlt', ↓reduceIte]
  rw [ctxTypes_len_eq hΔc, hLcc.2 J_idx (hlen₀ ▸ hJ_lt)]; exact hJ_lk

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
  have hlk_c := lookupL_idxLabel_ext hlen_j hΔc (hLext_j.trans hLc) (hLcont_j.trans hLcc)
    hJj_lt hJj_lk
  obtain ⟨sa', hda_sa, hvs_sa⟩ := hsel
  have hda_sa_c : denoteArgs vsc
      (idxArgs Γc.length (tupSelectArgs ts joinMask args)) = some sa' := by
    rw [ctxTypes_len_eq hΓc]; exact denoteArgs_idxArgs_ext hVv (by rwa [← ctxTypes_len_eq hΓm])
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

private abbrev rotLoopFlatExpr {rs ts : List Ty} (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (contP entryP : RotPlan) (b k : TFlat rs)
    (inVD outVD inLD outLD_l nLD_arm : Nat)
    (inVE : Trie ((t : Ty) × OptArg K t)) (inLE : Trie ((ts : List Ty) × RotLFlat rs ts))
    (mkArmLE : RotLFlat rs ts → Trie ((ts : List Ty) × RotLFlat rs ts))
    (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs) : TFlat rs :=
  let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
  let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
  let xs := splitTail hdr contMasks rotParams
  let mkB0 (allow' : Bool) (outLD' : Nat) (lbl : RotLFlat rs ts) : TFlat rs :=
    match hdrPeelFlat dir true hdr contMasks rotParams b
        (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
    | some (arm, iv', ie') =>
      rewriteRotWithFlat allow' contP arm iv' ie' nLD_arm (mkArmLE lbl) outVD_b0 outLD'
    | none => .hlt
  if isPartialMasks hdr contMasks then
    .group (sig := [rotSig hdr contMasks ts, ts])
      (.cons (mkB0 true (outLD_l + 2) (.expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)))
        (.cons (mkHdrCont outLD_l (outVD + ts.length) (outLD_l + 2)
          (toArgTup (Tup.levels ts outVD))) .nil))
      (rewriteRotWithFlat allowHdr entryP k inVD inVE
        (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont outLD_l)⟩) outVD (outLD_l + 2))
  else
    .group (sig := [rotSig hdr contMasks ts])
      (.cons (mkB0 allowHdr (outLD_l + 1) (.expand (mkHdrCont outLD_l))) .nil)
      (rewriteRotWithFlat allowHdr entryP k inVD inVE
        (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrCont outLD_l)⟩) outVD (outLD_l + 1))

private abbrev rotExitAndLoopFlatExpr {rs ts : List Ty} (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (exitMode : ExitMode)
    (contP exitP entryP : RotPlan) (b k : TFlat rs)
    (inVD outVD inLD outLD_base nLD_arm : Nat)
    (inVE : Trie ((t : Ty) × OptArg K t)) (inLE : Trie ((ts : List Ty) × RotLFlat rs ts))
    (mkArmLE : RotLFlat rs ts → Trie ((ts : List Ty) × RotLFlat rs ts))
    (mkHdrLE : Tup (Arg K) ts → Trie ((ts : List Ty) × RotLFlat rs ts)) : TFlat rs :=
  match exitMode with
  | .inline =>
    rotLoopFlatExpr allowHdr dir hdr contMasks contP entryP b k
      inVD outVD inLD outLD_base nLD_arm inVE inLE mkArmLE
      fun J_rot curVD curLD args =>
        let inLE_h := mkHdrLE args
        hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] b
          (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
          nLD_arm inLE_h curVD curLD
          (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
          (fun ex iv ie od _ =>
            rewriteRotWithFlat allowHdr exitP ex iv ie nLD_arm inLE_h od curLD)
  | .wrap xsMask hMasks =>
    let exParams := Tup.levels (exitSig hdr hMasks xsMask ts) outVD
    let xsTail := splitTail hdr hMasks exParams
    let b_exit := match hdrPeelFlat dir false hdr hMasks exParams b
        (inVD + ts.length) (insertTupEnv inVD inVE (tupWiden ts xsMask xsTail)) with
      | some (arm, iv', ie') =>
        rewriteRotWithFlat allowHdr exitP arm iv' ie' nLD_arm
          (mkHdrLE (optVarsToArgs (tupWiden ts xsMask xsTail)))
          (outVD + (exitSig hdr hMasks xsMask ts).length) (outLD_base + 1)
      | none => .hlt
    .group (sig := [exitSig hdr hMasks xsMask ts]) (.cons b_exit .nil)
      (rotLoopFlatExpr allowHdr dir hdr contMasks contP entryP b k
        inVD outVD inLD (outLD_base + 1) nLD_arm inVE inLE mkArmLE
        fun J_rot curVD curLD args =>
          hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
            dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks b
            (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
            nLD_arm (mkHdrLE args) curVD curLD
            (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
            (fun _ _ _ od exArgs => .jump (idxLabel curLD outLD_base) (idxArgs od exArgs)))

private theorem emitRotExitAndLoop_wp (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (exitMode : ExitMode)
    (contP exitP entryP : RotPlan)
    (ih_cont : ∀ allow', RotWpFlatOk allow' contP)
    (ih_exit : RotWpFlatOk allowHdr exitP) (ih_entry : RotWpFlatOk allowHdr entryP)
    {Γ₀ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    (bSrc b k armT armE : TFlat rs)
    {Γ Γ' : List Ty} {Δ Δ_arm Δ_base : List (List Ty)}
    {inVD outVD inLD outLD_base nLD_arm nv' : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLEb inLEb_hdr inLEb_cont : Trie ((ts : List Ty) × BoolL ts)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (mkArmLE : RotLFlat rs ts → Trie ((ts : List Ty) × RotLFlat rs ts))
    (mkHdrLE : Tup (Arg K) ts → Trie ((ts : List Ty) × RotLFlat rs ts))
    {vs vs' : List ((t : Ty) × Val t)}
    {ls ls_base : List ((ts : List Ty) × Cont ts)}
    (mkLsArm : Cont ts → Tup Val ts → List ((ts : List Ty) × Cont ts))
    {sh sc sx se : Trie Unit}
    (hvH : validateHdrFlat hdr b (inVD + ts.length) nLD_arm inLEb_hdr = some (sh, armT, armE, nv'))
    (hvC : validateRotPlanWithFlat (allowHdr || isPartialMasks hdr contMasks) contP
      (if dir then armT else armE) (inVD + ts.length + hdrStepCount hdr) nLD_arm inLEb_cont =
      some sc)
    (hvX : validateRotPlanWithFlat allowHdr exitP (if dir then armE else armT)
      (inVD + ts.length + hdrStepCount hdr) nLD_arm inLEb_hdr = some sx)
    (hvE : validateRotPlanWithFlat allowHdr entryP k inVD (inLD + 1)
      (inLEb.insert inLD ⟨ts, true⟩) = some se)
    (hchkC : checkDeadStepMasks (inVD + ts.length) sc hdr contMasks = true)
    (hV : VEnvOk Γ Γ' inVD outVD inVE vs vs')
    (hL_base : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_base inLD outLD_base inLEb inLE ls ls_base)
    (hb : b.wfCheck (pushTypes ts Γ) Δ_arm = true)
    (hk : k.wfCheck Γ (ts :: Δ) = true)
    (hStepSrc : ∀ (xs : Tup Val ts) (J_src : Cont ts) (m₀ : Mem 64),
      wp Γ₀ Q X (denote Val Cont bSrc (pushTup xs vs) (⟨ts, J_src⟩ :: ls)) m₀ →
      wp Γ₀ Q X (denote Val Cont b (pushTup xs vs) (mkLsArm J_src xs)) m₀)
    (hHdrL : ∀ {Γc : List Ty} {Δc : List (List Ty)}
      {vsc : List ((t : Ty) × Val t)} {lsc : List ((ts : List Ty) × Cont ts)}
      {args : Tup (Arg K) ts} {args' : Tup (Arg Val) ts} (J_src : Cont ts),
      CtxTypes Γc vsc → CtxTypes Δc lsc →
      LExtends Δ_base Δc → LExtendsCont ls_base lsc →
      denoteArgs vsc (idxArgs Γc.length args) = some args' →
      LEnvWp Γ₀ Q X Γc vsc (ts :: Δ) Δc (inLD + 1) Δc.length
        (inLEb.insert inLD ⟨ts, false⟩) (inLE.insert inLD ⟨ts, .dead⟩) (⟨ts, J_src⟩ :: ls) lsc →
      LEnvWp Γ₀ Q X Γc vsc Δ_arm Δc nLD_arm Δc.length inLEb_hdr (mkHdrLE args)
        (mkLsArm J_src (vals args')) lsc)
    (hArmL : ∀ {Δ_loop : List (List Ty)} {ls_loop : List ((ts : List Ty) × Cont ts)}
      {outLD' : Nat} (xs : Tup Val ts) (J_src : Cont ts) (lbl : RotLFlat rs ts)
      (p : Tup Val (rotSig hdr contMasks ts)),
      CtxTypes Δ_loop ls_loop → LExtends Δ_base Δ_loop → LExtendsCont ls_base ls_loop →
      LevelsAt (pushTypes (rotSig hdr contMasks ts) Γ') (pushTup p vs')
        (splitTail hdr contMasks (Tup.levels (rotSig hdr contMasks ts) outVD)) xs →
      LEnvWp Γ₀ Q X (pushTypes (rotSig hdr contMasks ts) Γ') (pushTup p vs') (ts :: Δ) Δ_loop
        (inLD + 1) outLD' (inLEb.insert inLD ⟨ts, true⟩) (inLE.insert inLD ⟨ts, lbl⟩)
        (⟨ts, J_src⟩ :: ls) ls_loop →
      LEnvWp Γ₀ Q X (pushTypes (rotSig hdr contMasks ts) Γ') (pushTup p vs') Δ_arm Δ_loop
        nLD_arm outLD' inLEb_cont (mkArmLE lbl) (mkLsArm J_src xs) ls_loop)
    (hInline : exitMode = .inline →
      NoneDeadFlat sh inVD inVE ∧ NoneDeadFlat sc inVD inVE ∧
      NoneDeadFlat sx inVD inVE ∧ NoneDeadFlat se inVD inVE)
    (hWrap : ∀ xsMask hMasks, exitMode = .wrap xsMask hMasks →
      checkDeadMask inVD sx ts xsMask = true ∧
      checkDeadStepMasks (inVD + ts.length) sx hdr hMasks = true ∧
      NoneDeadFlat sh inVD inVE ∧ NoneDeadFlat sc inVD inVE ∧
      NoneDeadFlat sx inVD inVE ∧ NoneDeadFlat se inVD inVE ∧
      (∀ (J_exit : Cont (exitSig hdr hMasks xsMask ts))
        (px : Tup Val (exitSig hdr hMasks xsMask ts)) (xs : Tup Val ts) (J_src : Cont ts),
        LevelsAt (pushTypes (exitSig hdr hMasks xsMask ts) Γ') (pushTup px vs')
          (splitTail hdr hMasks (Tup.levels (exitSig hdr hMasks xsMask ts) outVD))
          (tupSelectVals ts xsMask xs) →
        LEnvWp Γ₀ Q X (pushTypes (exitSig hdr hMasks xsMask ts) Γ') (pushTup px vs')
          (ts :: Δ) (exitSig hdr hMasks xsMask ts :: Δ_base) (inLD + 1) (outLD_base + 1)
          (inLEb.insert inLD ⟨ts, false⟩) (inLE.insert inLD ⟨ts, .dead⟩)
          (⟨ts, J_src⟩ :: ls) (⟨exitSig hdr hMasks xsMask ts, J_exit⟩ :: ls_base) →
        LEnvWp Γ₀ Q X (pushTypes (exitSig hdr hMasks xsMask ts) Γ') (pushTup px vs')
          Δ_arm (exitSig hdr hMasks xsMask ts :: Δ_base) nLD_arm (outLD_base + 1)
          inLEb_hdr
          (mkHdrLE (optVarsToArgs (tupWiden ts xsMask
            (splitTail hdr hMasks (Tup.levels (exitSig hdr hMasks xsMask ts) outVD)))))
          (mkLsArm J_src xs) (⟨exitSig hdr hMasks xsMask ts, J_exit⟩ :: ls_base)))
    (m : Mem 64)
    (hw : wp Γ₀ Q X (denote Val Cont (.group (sig := [ts]) (.cons bSrc .nil) k) vs ls) m) :
    wp Γ₀ Q X (denote Val Cont
      (rotExitAndLoopFlatExpr allowHdr dir hdr contMasks exitMode contP exitP entryP b k
        inVD outVD inLD outLD_base nLD_arm inVE inLE mkArmLE mkHdrLE) vs' ls_base) m := by
  have hL0 : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_base inLD Δ_base.length inLEb inLE ls ls_base :=
    hL_base.2.2.1 ▸ hL_base
  let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
  let xsRot := splitTail hdr contMasks rotParams
  let mkB0 (allow' : Bool) (outLD' : Nat) (lbl : RotLFlat rs ts) : TFlat rs :=
    match hdrPeelFlat dir true hdr contMasks rotParams b
        (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xsRot)) with
    | some (arm, iv', ie') =>
      rewriteRotWithFlat allow' contP arm iv' ie' nLD_arm (mkArmLE lbl)
        (outVD + (rotSig hdr contMasks ts).length) outLD'
    | none => .hlt
  cases hex : exitMode with
  | inline =>
    dsimp only [rotExitAndLoopFlatExpr, rotLoopFlatExpr]
    obtain ⟨hnd_sh, hnd_sc, hnd_sx, hnd_se⟩ := hInline hex
    let mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs :=
      fun J_rot curVD curLD args =>
        let inLE_h := mkHdrLE args
        hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] b
          (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
          nLD_arm inLE_h curVD curLD
          (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
          (fun ex iv ie od _ =>
            rewriteRotWithFlat allowHdr exitP ex iv ie nLD_arm inLE_h od curLD)
    refine emitRotLoop_wp Γ₀ Q X allowHdr hdr contMasks entryP ih_entry bSrc k
      (mkB0 true (outLD_base + 2) (.expandOrKeep (mkHdrCont outLD_base) (outLD_base + 1)))
      (mkB0 allowHdr (outLD_base + 1) (.expand (mkHdrCont outLD_base)))
      mkHdrCont hvE hnd_se hV hL_base hk ?_ m hw
    intro Δ_loop ls_loop J_rot J_src hΔ_loop hLext_l hLcont_l hJr_lt hJr_lk
      hL_back hcl_rot xs m₀ hwb Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc
      hc args' hda hval_a
    subst hval_a
    have hVc := ((hV.2.2.1 ▸ hV).extend_out hΓc hVext hVval).push_someArgs args args' hc hda
    have hLc_h := hHdrL J_src hΓc hΔc (hLext_l.trans hLc) (hLcont_l.trans hLcc) hda
      ((hL0.ext hΔc hVext hVval (hLext_l.trans hLc) (hLcont_l.trans hLcc)).cons
        false .dead J_src (fun h => by cases h))
    refine hdrEmitFlat_wp Γ₀ Q X dir args args (vals args') (vals args')
      hdr contMasks [] b hvH (hnd_sh.push_someArgs args) hVc hLc_h hb
      hc ⟨args', hda, rfl⟩ hc ⟨args', hda, rfl⟩ _ _
      (fun _ _ _ hv m' _ _ _ _ ⟨ra', hd_ra, hv_ra⟩ hwC => ?_)
      (fun _ _ ie _ _ m' _ hE2 hVE2 hV2 hnd2 hwf2 _ _ hwX => ?_)
      m₀ (hStepSrc (vals args') J_src m₀ hwb)
    · have hlk' := lookupL_idxLabel_ext (ctxTypes_len_eq hΔ_loop) hΔc hLc hLcc hJr_lt hJr_lk
      dsimp only [denote]; rw [hlk', hd_ra]; dsimp only [wp]; rw [hv_ra]
      exact rotBack_wp allowHdr dir hdr contMasks contP ih_cont b armT armE
        mkArmLE hvH hvC hchkC hnd_sc hV hb J_rot J_src mkHdrCont hL_back
        (fun p hlat_xs h => hArmL (vals args') J_src _ p hΔ_loop hLext_l hLcont_l hlat_xs h)
        hcl_rot hwC
    · exact ih_exit (if dir then armE else armT) hvX
        (hnd2 sx (hnd_sx.push_someArgs args)) hV2
        (hLc_h.ext hΔc hE2 hVE2 (PassFlatKit.LvlExtends.refl Δc)
          (PassFlatKit.LvlExtends.refl lsc))
        hwf2 m' hwX
  | wrap xsMask hMasks =>
    obtain ⟨hchkX_ts, hchkX_hdr, hnd_sh, hnd_sc, hnd_sx, hnd_se, hExL⟩ :=
      hWrap xsMask hMasks hex
    dsimp only [rotExitAndLoopFlatExpr, rotLoopFlatExpr, denote, wp]
    intro (J_exit, ()) hcl_exit
    dsimp only [denoteB, Closed] at hcl_exit; replace hcl_exit := hcl_exit.1
    let eSig := exitSig hdr hMasks xsMask ts
    let Δ_w := eSig :: Δ_base
    let ls_w : List ((ts : List Ty) × Cont ts) := ⟨eSig, J_exit⟩ :: ls_base
    have hΔw_len : Δ_w.length = outLD_base + 1 := by
      simp only [Δ_w, List.length_cons, hL_base.2.2.1]
    have hlen_w : Δ_w.length = ls_w.length := ctxTypes_len_eq (.cons hL_base.2.2.2.1)
    have hLext_bw : LExtends Δ_base Δ_w := PassFlatKit.LvlExtends.cons_right _ Δ_base
    have hLcont_bw : LExtendsCont ls_base ls_w := PassFlatKit.LvlExtends.cons_right _ ls_base
    have hLw : LEnvWp Γ₀ Q X Γ' vs' Δ Δ_w inLD (outLD_base + 1) inLEb inLE ls ls_w :=
      hΔw_len ▸ hL0.ext (.cons hL_base.2.2.2.1) (PassFlatKit.LvlExtends.refl Γ')
        (PassFlatKit.LvlExtends.refl vs') hLext_bw hLcont_bw
    have hJe_lt : outLD_base < Δ_w.length := by rw [hΔw_len]; omega
    have hJe_lk : lookupL ls_w eSig (ls_w.length - 1 - outLD_base) = some J_exit := by
      have hlen' : Δ_base.length = ls_base.length := ctxTypes_len_eq hL_base.2.2.2.1
      dsimp only [lookupL]
      rw [show ls_w.length - 1 - outLD_base = 0 by
        simp only [ls_w, List.length_cons, ← hlen', hL_base.2.2.1, Nat.add_sub_cancel,
          Nat.sub_self]]
      exact PassFlatKit.castListTy_self _ J_exit
    let mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs :=
      fun J_rot curVD curLD args =>
        hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
          dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks b
          (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
          nLD_arm (mkHdrLE args) curVD curLD
          (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
          (fun _ _ _ od exArgs => .jump (idxLabel curLD outLD_base) (idxArgs od exArgs))
    refine emitRotLoop_wp Γ₀ Q X allowHdr hdr contMasks entryP ih_entry bSrc k
      (mkB0 true (outLD_base + 1 + 2)
        (.expandOrKeep (mkHdrCont (outLD_base + 1)) (outLD_base + 1 + 1)))
      (mkB0 allowHdr (outLD_base + 1 + 1) (.expand (mkHdrCont (outLD_base + 1))))
      mkHdrCont hvE hnd_se hV hLw hk ?_ m hw
    intro Δ_loop ls_loop J_rot J_src hΔ_loop hLext_w hLcont_w hJr_lt hJr_lk
      hL_back hcl_rot xs m₀ hwb Γc Δc vsc lsc args hΓc hΔc hVext hVval hLc hLcc
      hc args' hda hval_a
    subst hval_a
    have hVc := ((hV.2.2.1 ▸ hV).extend_out hΓc hVext hVval).push_someArgs args args' hc hda
    have hLc_h := hHdrL J_src hΓc hΔc (hLext_bw.trans (hLext_w.trans hLc))
      (hLcont_bw.trans (hLcont_w.trans hLcc)) hda
      (((hΔw_len ▸ hLw).ext hΔc hVext hVval (hLext_w.trans hLc) (hLcont_w.trans hLcc)).cons
        false .dead J_src (fun h => by cases h))
    refine hdrEmitFlat_wp Γ₀ Q X dir args (tupSelectArgs ts xsMask args)
      (vals args') (tupSelectVals ts xsMask (vals args'))
      hdr contMasks hMasks b hvH (hnd_sh.push_someArgs args) hVc hLc_h hb
      hc ⟨args', hda, rfl⟩ (checkArgs_tupSelectArgs ts xsMask hc)
      ⟨_, denoteArgs_tupSelectArgs ts xsMask hda, vals_tupSelectArgs xsMask args'⟩ _ _
      (fun _ _ _ hv m' _ _ _ _ ⟨ra', hd_ra, hv_ra⟩ hwC => ?_)
      (fun _ _ _ _ hv m' _ _ _ _ _ _ _ ⟨xa', hd_xa, hv_xa⟩ hwX => ?_)
      m₀ (hStepSrc (vals args') J_src m₀ hwb)
    · have hlk' := lookupL_idxLabel_ext (ctxTypes_len_eq hΔ_loop) hΔc hLc hLcc hJr_lt hJr_lk
      dsimp only [denote]; rw [hlk', hd_ra]; dsimp only [wp]; rw [hv_ra]
      exact rotBack_wp allowHdr dir hdr contMasks contP ih_cont b armT armE
        mkArmLE hvH hvC hchkC hnd_sc hV hb J_rot J_src _ hL_back
        (fun p hlat_xs h => hArmL (vals args') J_src _ p hΔ_loop
          (hLext_bw.trans hLext_w) (hLcont_bw.trans hLcont_w) hlat_xs h)
        hcl_rot hwC
    · have hlk' := lookupL_idxLabel_ext hlen_w hΔc (hLext_w.trans hLc) (hLcont_w.trans hLcc)
        hJe_lt hJe_lk
      dsimp only [denote]; rw [hlk', hd_xa]; dsimp only [wp]
      let px := hdrSelect hdr hMasks hv (tupSelectVals ts xsMask (vals args'))
      rw [hv_xa]; apply hcl_exit px m'
      let Γ_ex := pushTypes eSig Γ'
      let vs_ex := pushTup px vs'
      have hlen_ex : Γ_ex.length = outVD + eSig.length := by rw [length_pushTypes, hV.2.2.1]
      have hpar : LevelsAt Γ_ex vs_ex (Tup.levels eSig outVD) px :=
        hV.2.2.1 ▸ LevelsAt.of_pushTup hV.2.2.2.1 px
      have hVext_ex : VEnvOk Γ Γ_ex inVD Γ_ex.length inVE vs vs_ex :=
        (hV.2.2.1 ▸ hV).extend_out (ctxTypes_pushTup hV.2.2.2.1 px)
          (PassFlatKit.LvlExtends.pushTypes_right _ Γ')
          (PassFlatKit.LvlExtends.pushTup_right px vs')
      have hlat_xt : LevelsAt Γ_ex vs_ex (splitTail hdr hMasks (Tup.levels eSig outVD))
          (tupSelectVals ts xsMask (vals args')) := by
        simpa only [px, splitTail_hdrSelect] using LevelsAt.splitTail hdr hMasks hpar
      have hVex := (hlen_ex ▸ hVext_ex).push_widen ts xsMask _ (vals args') hlat_xt
      obtain ⟨ie', hpeel, hVarm, hnd_arm, hwf_arm⟩ :=
        hdrPeelFlat_wp_env dir false hdr hMasks (Tup.levels eSig outVD) b hv
          (tupSelectVals ts xsMask (vals args')) hvH hchkX_hdr
          (hnd_sx.push_widen ts xsMask _ hchkX_ts) hVex hpar hb
      have harm_eq : (if false == dir then armT else armE) = (if dir then armE else armT) := by
        cases dir <;> rfl
      rw [harm_eq] at hpeel hwf_arm; rw [hpeel]
      have hLw_ex := hExL J_exit px (vals args') J_src hlat_xt
        ((hLw.push_Vout px).cons false .dead J_src (fun h => by cases h))
      exact ih_exit (if dir then armE else armT) hvX hnd_arm hVarm hLw_ex hwf_arm m' hwX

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
          dsimp only [rewriteRotWithFlat]
          refine emitRotExitAndLoop_wp allowHdr dir hdr contMasks exitMode contP exitP entryP
            ih_cont ih_exit ih_entry b b k armT armE
            (fun p => inLE.insert inLD ⟨ts, p⟩) (fun _ => inLE.insert inLD ⟨ts, .dead⟩)
            (fun J_src _ => ⟨ts, J_src⟩ :: ls)
            hvH hvC hvX hvE hchkC hV hL hb hwf.2
            (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h)
            (fun hex => ?_) (fun xsMask hMasks hex => ?_) m hw
          · subst hex; simp only [pure, Option.some.injEq] at hval; exact mkNds hval
          · subst hex; dsimp only at hval
            cases hchkX : checkDeadMask inVD sx ts xsMask &&
                checkDeadStepMasks (inVD + ts.length) sx hdr hMasks with
            | false => rw [hchkX] at hval; cases hval
            | true =>
              simp only [hchkX, ↓reduceIte, pure, Option.some.injEq] at hval
              obtain ⟨h1, h2, h3, h4⟩ := mkNds hval
              simp only [Bool.and_eq_true] at hchkX
              exact ⟨hchkX.1, hchkX.2, h1, h2, h3, h4, fun _ _ _ _ _ h => h⟩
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
              let mkJoinFlat (args : Tup (Arg K) ts) : RotLFlat rs tsJoin :=
                .expand fun od ld joinArgs =>
                  .jump (idxLabel ld outLD)
                    (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) joinArgs))
              dsimp only [rewriteRotWithFlat]; rw [hasj]; dsimp only [denote, wp]
              intro (J_join, ()) hcl_join
              dsimp only [denoteB, Closed] at hcl_join; replace hcl_join := hcl_join.1
              let jSig := filterTys ts joinMask ++ tsJoin
              let Δ_j := jSig :: Δ'
              let ls_j : List ((ts : List Ty) × Cont ts) := ⟨jSig, J_join⟩ :: ls'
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
              have hJj_lk : lookupL ls_j jSig (ls_j.length - 1 - outLD) = some J_join := by
                have hlen' : Δ'.length = ls'.length := ctxTypes_len_eq hL.2.2.2.1
                dsimp only [lookupL]
                rw [show ls_j.length - 1 - outLD = 0 by
                  simp only [ls_j, List.length_cons, ← hlen', hL.2.2.1, Nat.add_sub_cancel,
                    Nat.sub_self]]
                exact PassFlatKit.castListTy_self _ J_join
              let J_join_src (xs : Tup Val ts) : Cont tsJoin :=
                fun jvs m' => J_join (LoopRotate.tupAppend (tupSelectVals ts joinMask xs) jvs) m'
              let xsRot := splitTail hdr contMasks (Tup.levels (rotSig hdr contMasks ts) outVD)
              have hnd_sj : NoneDeadFlat sj inVD inVE := by
                cases hex : exitMode <;> rw [hex] at hval
                · simp only [pure, Option.some.injEq] at hval; exact (mkNds hval).2.1
                · rename_i xm hm
                  dsimp only at hval
                  cases hc : checkDeadMask inVD sx ts xm &&
                      checkDeadStepMasks (inVD + ts.length) sx hdr hm &&
                      maskSubset ts joinMask xm <;> rw [hc] at hval
                  · cases hval
                  · simp only [↓reduceIte, pure, Option.some.injEq] at hval; exact (mkNds hval).2.1
              refine emitRotExitAndLoop_wp allowHdr dir hdr contMasks exitMode contP exitP entryP
                ih_cont ih_exit ih_entry (.group (.cons joinBody .nil) hdrBody) hdrBody k armT armE
                (fun lbl => (inLE.insert inLD ⟨ts, lbl⟩).insert (inLD + 1)
                  ⟨tsJoin, mkJoinFlat (toArgTup xsRot)⟩)
                (fun args => (inLE.insert inLD ⟨ts, .dead⟩).insert (inLD + 1)
                  ⟨tsJoin, mkJoinFlat args⟩)
                (fun J_src xs => ⟨tsJoin, J_join_src xs⟩ :: ⟨ts, J_src⟩ :: ls)
                hvH hvC hvX hvE hchkC hV hLj hb.2 hwf.2
                (fun xs J_src _ hwb =>
                  hwb (J_join_src xs, ()) (mkClosedJoin_wp allowHdr joinMask joinP ih_join joinBody
                    hvJ hchkJ hnd_sj hV hLj hjb hcl_join xs J_src))
                (fun J_src hΓc hΔc hLc hLcc hda hL1 =>
                  hL1.cons true (mkJoinFlat _) (J_join_src _) fun _ =>
                    mkJoinEntry_wp joinMask hlen_j hJj_lt hJj_lk hΓc hΔc hLc hLcc
                      ⟨_, denoteArgs_tupSelectArgs ts joinMask hda,
                        vals_tupSelectArgs joinMask _⟩)
                (fun xs _ _ p hΔ_loop hLc hLcc hlat_xs hL1 =>
                  hL1.cons true (mkJoinFlat (toArgTup xsRot)) (J_join_src xs) fun _ => by
                    obtain ⟨xs', hda_xs, hv_xs⟩ := hlat_xs.toArgTup_denoteArgs
                    exact mkJoinEntry_wp joinMask hlen_j hJj_lt hJj_lk
                      (ctxTypes_pushTup hV.2.2.2.1 p) hΔ_loop hLc hLcc
                      ⟨_, denoteArgs_tupSelectArgs ts joinMask hda_xs,
                        by rw [vals_tupSelectArgs, hv_xs]⟩)
                (fun hex => ?_) (fun xsMask hMasks hex => ?_) m hw
              · subst hex; simp only [pure, Option.some.injEq] at hval
                obtain ⟨h1, _, h3, h4, h5⟩ := mkNds hval; exact ⟨h1, h3, h4, h5⟩
              · subst hex; dsimp only at hval
                cases hchkX : checkDeadMask inVD sx ts xsMask &&
                    checkDeadStepMasks (inVD + ts.length) sx hdr hMasks &&
                    maskSubset ts joinMask xsMask with
                | false => rw [hchkX] at hval; cases hval
                | true =>
                  simp only [hchkX, ↓reduceIte, pure, Option.some.injEq] at hval
                  obtain ⟨h1, _, h3, h4, h5⟩ := mkNds hval
                  simp only [Bool.and_eq_true] at hchkX
                  rcases hchkX with ⟨⟨hchkX_ts, hchkX_hdr⟩, hsub_mask⟩
                  refine ⟨hchkX_ts, hchkX_hdr, h1, h3, h4, h5,
                    fun J_exit px xs J_src hlat_xt hL1 => ?_⟩
                  have hsel_ex := denoteArgs_tupSelectArgs_optVarsToArgs_tupWiden
                    ts joinMask xsMask hsub_mask _ xs hlat_xt
                  exact hL1.cons true (mkJoinFlat _) (J_join_src xs) fun _ =>
                    mkJoinEntry_wp joinMask hlen_j hJj_lt hJj_lk
                      (ctxTypes_pushTup hV.2.2.2.1 px)
                      (.cons (.cons hL.2.2.2.1))
                      (PassFlatKit.LvlExtends.cons_right _ Δ_j)
                      (PassFlatKit.LvlExtends.cons_right _ ls_j) hsel_ex
  | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval

/-! ## 5. Main `rewriteRotWithFlat_wp` and Top-level Soundness -/

private theorem rewriteRotWithFlat_wp : (allowHdr : Bool) → (plan : RotPlan) →
    RotWpFlatOk allowHdr plan
  | _, .leaf, _, _, _, _, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h =>
    flatExprFlat_wp _ _ _ tf hval hnd hV hL hwf m h
  | allowHdr, .letP p, _, _, _, _, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | let_ op k =>
      cases op with | mk _ _ =>
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      exact step_let_wp (Option.some.inj hse) hnd hV hwf m h fun r hnd' hV' hwf' hr =>
        rewriteRotWithFlat_wp allowHdr p k hvk hnd' hV' (hL.push_Vout r) hwf' m hr
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .loadP p, _, _, _, _, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | roAddr _ _ | fnAddr _ _ => exact False.elim h
    | load t _ k =>
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      exact step_load_wp (Option.some.inj hse) hnd hV hwf m h fun v hnd' hV' hwf' hk =>
        rewriteRotWithFlat_wp allowHdr p k hvk hnd' hV'
          (hL.push_Vout (ts := [t]) (v, ())) hwf' m hk
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .storeP p, _, _, _, _, tf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | store _ _ k =>
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      exact step_store_wp (Option.some.inj hse) hnd hV hwf m h fun hnd' hwf' m' hk =>
        rewriteRotWithFlat_wp allowHdr p k hvk hnd' hV hL hwf' m' hk
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .callP p, _, _, _, _, tf, _, _, _, _, _, _, _, _, _, _, _, vs, _, _, _, _,
      hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | call _ _ _ k _ =>
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      exact step_call_wp (Option.some.inj hse) hnd hV hwf m h fun r m' hnd' hV' hwf' hr =>
        rewriteRotWithFlat_wp allowHdr p k hvk hnd' hV' (hL.push_Vout r) hwf' m' hr
    | callTable _ _ _ _ k =>
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      exact step_callTable_wp (Option.some.inj hse) hnd hV hwf m h fun r m' hnd' hV' hwf' hr =>
        rewriteRotWithFlat_wp allowHdr p k hvk hnd' hV' (hL.push_Vout r) hwf' m' hr
    | callInd fn _ args _ =>
      dsimp only [denote] at h
      cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
        simp only [hf, ha] at h <;> exact False.elim h
    | _ => dsimp only [validateRotPlanWithFlat] at hval; cases hval
  | allowHdr, .jnzP tp ep, _, _, _, _, tf, _, Γ', Δ, Δ', _, _, inLD, outLD,
      _, _, _, _, vs', _, ls', _, hval, hnd, hV, hL, hwf, m, h => by
    cases tf with
    | jnz _ t e =>
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨st, hvt, hval⟩
      rcases Option.bind_eq_some_iff.1 hval with ⟨se, hve, hse⟩
      exact step_jnz_wp (Option.some.inj hse) hnd hV hwf m h
        (fun hnd' hwf' ht => rewriteRotWithFlat_wp allowHdr tp t hvt hnd' hV hL hwf' m ht)
        (fun hnd' hwf' he => rewriteRotWithFlat_wp allowHdr ep e hve hnd' hV hL hwf' m he)
    | stackalloc _ _ _ body k =>
      dsimp only [validateRotPlanWithFlat] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sb, hvb, hval⟩
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, hse⟩
      exact step_stackalloc_wp (Option.some.inj hse) hnd hV hwf m h
        (fun _ _ _ _ m_all hnd' hVb hLb hwf' hb =>
          rewriteRotWithFlat_wp false tp body hvb hnd' hVb hLb hwf' m_all hb)
        (fun res m' hnd' hVk hwf' hk =>
          rewriteRotWithFlat_wp allowHdr ep k hvk hnd' hVk (hL.push_Vout res) hwf' m' hk)
    | jump j _ =>
      cases tp <;> cases ep
      case leaf.leaf =>
        cases allowHdr with
        | false => dsimp only [validateRotPlanWithFlat] at hval; cases hval
        | true =>
          dsimp only [validateRotPlanWithFlat, ↓reduceIte] at hval
          dsimp only [rewriteRotWithFlat, ↓reduceIte]
          have hj := step_jump_wp true hval hnd hV hL hwf m h
          dsimp only [cond] at hj; exact hj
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
