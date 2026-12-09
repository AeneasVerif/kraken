module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound2c
public import LeanQbe.T.LeanLCNF.Sem.NoSplitTactic
import LeanQbe.T.Logic.MemLemmas

/-!
# Argument, Memory-Read, and Primitive Return-Width Helpers (`LowerSound3a`)

Companion to `LowerSound3.lean` containing:
1. `HSimInv` transfer across `VEnvAgreeBelow` / `JEnvAgreeBelow` (`hSimInv_agreeBelow`)
2. `LCtx.var`, `argAt`, `argOwn`, and `List.mapM` lowering correspondence lemmas
3. Heap-focus field and scalar object read helpers (`mem_load_lcnfObj_{field,scalar}`)
4. `HPrim.wp` return-width refinement (`hPrim_wp_retTy`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open LeanQbe.T.Frontend.C0
open Std.ExtHashMap

/-! ## 1. Context, `AgreeBelow`, and Argument-Lowering Helpers -/

private theorem hSimInv_agreeBelow {Δ : HEnv} {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx}
    {n nk : Nat} {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL ρ' : Frontend.C0.VEnv} {JL J' : JEnv}
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hnk : n ≤ nk) (hρ : VEnvAgreeBelow n ρ' ρL) (hJ : JEnvAgreeBelow n J' JL) :
    HSimInv Δ rt R c nk QH XH QT XT JH ρH ρ' J' where
  idsOk := ctxIdsBelow_mono hnk hsim.idsOk
  rtOk := (hρ c.rt i64 hsim.idsOk.1).trans hsim.rtOk
  varRel := fun x ty w hx => by
    obtain ⟨a, h, hlu, hev⟩ := hsim.varRel x ty w hx
    exact ⟨a, h, hlu, (hρ a ty.toTTy (ctxIdsBelow_lookup_var hsim.idsOk hlu)).trans hev⟩
  jpRel := fun j lbl ts hj => by
    obtain ⟨k, hk, hspec⟩ := hsim.jpRel j lbl ts hj
    exact ⟨k, (hJ lbl (ts.map LcTy.toTTy) (ctxIdsBelow_lookup_jp hsim.idsOk hj)).trans hk, hspec⟩
  loopRel := fun lbl hlbl => by
    obtain ⟨k, hk, hspec⟩ := hsim.loopRel lbl hlbl
    exact ⟨k, (hJ lbl (c.params.map LcTy.toTTy) (hsim.idsOk.2.2.2 lbl hlbl)).trans hk, hspec⟩
  postRel := hsim.postRel
  xpostRel := hsim.xpostRel

public theorem eval_cast_ty {ρ : Frontend.C0.VEnv} {t₁ t₂ : Ty} (h : t₁ = t₂)
    {a : LArg} {v : Val t₁} (hev : LArg.eval ρ t₁ a = some v) :
    LArg.eval ρ t₂ a = some (h ▸ v) := by
  cases h; exact hev

public theorem eqRec_trans {α : Type _} {P : α → Type _} {a b c : α}
    (h1 : a = b) (h2 : b = c) (v : P a) : h2 ▸ h1 ▸ v = (h1.trans h2) ▸ v := by
  subst h1; subst h2; rfl

private theorem ctxVar_run_ok {c : LCtx} {x n n' : Nat} {p : LArg × LcTy}
    (h : (c.var x).run n = .ok (p, n')) :
    c.vars.lookup x = some p ∧ n' = n := by
  unfold LCtx.var at h
  cases hlu : c.vars.lookup x with
  | none => rw [hlu] at h; cases h
  | some q =>
    simp only [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

public theorem ctxVar_run_of_lookup {c : LCtx} {x n : Nat} {p : LArg × LcTy}
    (h : c.vars.lookup x = some p) :
    (c.var x).run n = .ok (p, n) := by
  simp only [LCtx.var, h]; rfl

public theorem toTTy_bytes_eq (t : LcTy) : (t.width + 7) / 8 = t.toTTy.bytes := by
  cases t <;> rfl

private theorem argBitsWidth_of_eval {ρ : Frontend.C0.VEnv} {rw : Nat} {la : LArg} {vr : BitVec rw}
    (h : LArg.eval ρ (.bits rw) la = some vr) :
    argBitsWidth la = rw := by
  cases la with
  | var _ t' =>
    dsimp only [LArg.eval] at h
    by_cases heq : t' = .bits rw
    · subst heq; rfl
    · rw [ite_eq_right heq] at h; cases h
  | imm t' _ =>
    dsimp only [LArg.eval] at h
    by_cases heq : t' = .bits rw
    · subst heq; rfl
    · rw [dite_eq_right heq] at h; cases h

private theorem argAt_argIdsBelow {c : LCtx} {a : LcArg} {t : LcTy} {n n' : Nat} {la : LArg}
    (hc : ctxIdsBelow c n) (h : (argAt c a t).run n = .ok (la, n')) :
    n' = n ∧ argIdsBelow la n := by
  cases a with
  | erased =>
    simp only [argAt, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, argIdsBelow_imm _ _ _⟩
  | var x =>
    simp only [argAt, lm_bind_run] at h
    rcases h with ⟨⟨v, vt⟩, n1, hv, hrest⟩
    obtain ⟨hlu, rfl⟩ := ctxVar_run_ok hv
    try dsimp only at hrest
    by_cases hw : (vt.width == t.width) = true
    · rw [ite_eq_left hw, lm_pure_run] at hrest
      injection hrest with hp
      have hla : v = la := congrArg Prod.fst hp
      have hn : n1 = n' := congrArg Prod.snd hp
      subst hla; subst hn
      exact ⟨rfl, ctxIdsBelow_lookup_var hc hlu⟩
    · rw [ite_eq_right hw] at hrest; cases hrest

private theorem argOwn_argIdsBelow {c : LCtx} {a : LcArg} {n n' : Nat} {la : LArg}
    (hc : ctxIdsBelow c n) (h : (argOwn c a).run n = .ok (la, n')) :
    n' = n ∧ argIdsBelow la n := by
  cases a with
  | erased =>
    simp only [argOwn, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, argIdsBelow_imm _ _ _⟩
  | var x =>
    simp only [argOwn, lm_bind_run] at h
    rcases h with ⟨⟨v, vt⟩, n1, hv, hrest⟩
    obtain ⟨hlu, rfl⟩ := ctxVar_run_ok hv
    try dsimp only at hrest
    rw [lm_pure_run] at hrest
    injection hrest with hp
    have hla : v = la := congrArg Prod.fst hp
    have hn : n1 = n' := congrArg Prod.snd hp
    subst hla; subst hn
    exact ⟨rfl, ctxIdsBelow_lookup_var hc hlu⟩

private theorem erased_arg_eval_of_not_isScalar (ρL : Frontend.C0.VEnv) {t : LcTy}
    (h : (!t.isScalar) = true) :
    ∃ hty : i64 = t.toTTy,
      LArg.eval ρL t.toTTy (imm t.width (if t.isScalar = true then 0 else 1)) =
        some (hty ▸ 1#64) := by
  cases t <;> simp [LcTy.isScalar] at h
  all_goals exact ⟨rfl, LArg.eval_imm_self ρL i64 1#64⟩

private theorem argAt_eval_of_evalArgOwn {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv}
    {a : LcArg} {t : LcTy} {w : Word} {n n' : Nat} {la : LArg}
    (hc : ctxIdsBelow c n) (hrel : VarRel c ρH ρL)
    (hw : ρH.evalArgOwn a = some w) (her : a = .erased → (!t.isScalar) = true)
    (hrun : (argAt c a t).run n = .ok (la, n')) :
    ∃ h : w.1 = t.toTTy, n' = n ∧ argIdsBelow la n ∧
      LArg.eval ρL t.toTTy la = some (h ▸ w.2) := by
  obtain ⟨hn, hId⟩ := argAt_argIdsBelow hc hrun
  subst hn
  cases a with
  | erased =>
    have hns := her rfl
    simp only [HValEnv.evalArgOwn, Option.some.injEq] at hw
    subst hw
    simp only [argAt, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    obtain ⟨hty, hev⟩ := erased_arg_eval_of_not_isScalar ρL hns
    exact ⟨hty, rfl, hId, hev⟩
  | var x =>
    simp only [HValEnv.evalArgOwn, Option.map_eq_some_iff] at hw
    rcases hw with ⟨⟨tx, wx⟩, hx, rfl⟩
    obtain ⟨la', hwx, hlu, hev⟩ := hrel x tx wx hx
    simp only [argAt, lm_bind_run] at hrun
    rw [ctxVar_run_of_lookup hlu] at hrun
    rcases hrun with ⟨p, n1, hp, hrest⟩
    injection hp with hpe
    have hp1 : (la', tx) = p := congrArg Prod.fst hpe
    subst hp1
    try dsimp only at hrest
    by_cases hweq : (tx.width == t.width) = true
    · rw [ite_eq_left hweq, lm_pure_run] at hrest
      injection hrest with hp2
      have hla : la' = la := congrArg Prod.fst hp2
      subst hla
      have hweq' : tx.width = t.width := beq_iff_eq.mp hweq
      have htxEq : tx.toTTy = t.toTTy := congrArg Ty.bits hweq'
      have hty : wx.1 = t.toTTy := hwx.trans htxEq
      refine ⟨hty, rfl, hId, ?_⟩
      rw [← eqRec_trans hwx htxEq wx.2]
      exact eval_cast_ty htxEq hev
    · rw [ite_eq_right hweq] at hrest; cases hrest

private theorem evalObjArgs_cons_eq_some {ρH : HValEnv} {a : LcArg} {as : List LcArg}
    {vs : List (BitVec 64)} (h : ρH.evalObjArgs (a :: as) = some vs) :
    ∃ (w : Word) (v : BitVec 64) (vs' : List (BitVec 64)),
      vs = v :: vs' ∧ ρH.evalArgAt a .tobject = some w ∧ w.toBV64? = some v ∧
      ρH.evalObjArgs as = some vs' := by
  change (match (ρH.evalArgAt a .tobject).bind Word.toBV64?, ρH.evalObjArgs as with
    | some v, some ws => some (v :: ws)
    | _, _ => none) = some vs at h
  cases ha : ρH.evalArgAt a .tobject with
  | none => simp [ha] at h
  | some w =>
    cases hbv : w.toBV64? with
    | none => simp [ha, hbv] at h
    | some v =>
      cases hrest : ρH.evalObjArgs as with
      | none => simp [ha, hbv, hrest] at h
      | some vs' =>
        simp only [ha, hbv, hrest, Option.bind_some, Option.some.injEq] at h
        subst h
        exact ⟨w, v, vs', rfl, rfl, hbv, rfl⟩

private theorem evalArgsOwn_cons_eq_some {ρH : HValEnv} {a : LcArg} {as : List LcArg}
    {ws : List Word} (h : ρH.evalArgsOwn (a :: as) = some ws) :
    ∃ (w : Word) (ws' : List Word),
      ws = w :: ws' ∧ ρH.evalArgOwn a = some w ∧ ρH.evalArgsOwn as = some ws' := by
  change (match ρH.evalArgOwn a, ρH.evalArgsOwn as with
    | some w, some ws' => some (w :: ws')
    | _, _ => none) = some ws at h
  cases ha : ρH.evalArgOwn a with
  | none => simp [ha] at h
  | some w =>
    cases hrest : ρH.evalArgsOwn as with
    | none => simp [ha, hrest] at h
    | some ws' =>
      simp only [ha, hrest, Option.some.injEq] at h
      subst h
      exact ⟨w, ws', rfl, rfl, rfl⟩

public theorem mapM_argAt_tobject_spec {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} :
    ∀ {as : List LcArg} {vs : List (BitVec 64)} {n n' : Nat} {vsArgs : List LArg},
      ctxIdsBelow c n → VarRel c ρH ρL →
      ρH.evalObjArgs as = some vs →
      (as.mapM (fun a => argAt c a .tobject)).run n = .ok (vsArgs, n') →
      n' = n ∧ vsArgs.length = vs.length ∧ (∀ a ∈ vsArgs, argIdsBelow a n) ∧
        (∀ pr ∈ vsArgs.zip vs, LArg.eval ρL i64 pr.1 = some pr.2)
  | [], vs, n, n', vsArgs, _, _, hobj, hrun => by
    change some [] = some vs at hobj
    cases hobj
    simp only [List.mapM_nil, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, (fun _ ha => False.elim (List.not_mem_nil ha)),
      (fun _ hp => False.elim (List.not_mem_nil hp))⟩
  | a :: as, vs, n, n', vsArgs, hc, hrel, hobj, hrun => by
    obtain ⟨w, v, vs', rfl, hev, hbv, hrest⟩ := evalObjArgs_cons_eq_some hobj
    simp only [List.mapM_cons, lm_bind_run] at hrun
    rcases hrun with ⟨la, n1, ha, hrest2⟩
    obtain ⟨rfl, hId⟩ := argAt_argIdsBelow hc ha
    rcases hrest2 with ⟨las, n2, htl, hpure⟩
    rw [lm_pure_run] at hpure
    injection hpure with hp
    have hvsEq : la :: las = vsArgs := congrArg Prod.fst hp
    have hnEq : n2 = n' := congrArg Prod.snd hp
    subst hvsEq; subst hnEq
    obtain ⟨rfl, hlen, hIds, hprs⟩ := mapM_argAt_tobject_spec hc hrel hrest htl
    obtain ⟨la', hEqTy, hrunLa, hEvLa⟩ := hrel.evalArgAt hev
    have haEq : la = la' := by
      rw [hrunLa _] at ha; cases ha; rfl
    subst haEq
    rcases w with ⟨wt, wv⟩
    try dsimp only at hEqTy hbv
    subst hEqTy
    dsimp only [Word.toBV64?] at hbv
    cases hbv
    try dsimp only at hEvLa
    refine ⟨rfl, by simp [hlen], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hId
      · exact hIds x hx'
    · intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | hpr'
      · exact hEvLa
      · exact hprs pr hpr'

private theorem evalArgOwn_evalWordArg {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv}
    {a : LcArg} {w : Word} {n n' : Nat} {la : LArg}
    (hrel : VarRel c ρH ρL) (hw : ρH.evalArgOwn a = some w)
    (hrun : (argOwn c a).run n = .ok (la, n')) :
    EvalWordArg ρL la w := by
  cases a with
  | erased =>
    simp only [HValEnv.evalArgOwn, Option.some.injEq] at hw
    subst hw
    simp only [argOwn, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨64, 1#64, rfl, rfl, LArg.eval_imm_self ρL i64 1#64⟩
  | var x =>
    simp only [HValEnv.evalArgOwn, Option.map_eq_some_iff] at hw
    rcases hw with ⟨⟨tx, wx⟩, hx, rfl⟩
    obtain ⟨la', hwx, hlu, hev⟩ := hrel x tx wx hx
    simp only [argOwn, lm_bind_run] at hrun
    rw [ctxVar_run_of_lookup hlu] at hrun
    rcases hrun with ⟨p, n1, hp, hpure⟩
    injection hp with hpe
    have hp1 : (la', tx) = p := congrArg Prod.fst hpe
    subst hp1
    rw [lm_pure_run] at hpure
    injection hpure with hpe2
    have hla : la' = la := congrArg Prod.fst hpe2
    subst hla
    rcases wx with ⟨wt, wv⟩
    try dsimp only at hwx hev
    subst hwx
    exact ⟨tx.width, wv, (argBitsWidth_of_eval hev).symm, rfl, hev⟩

public theorem mapM_argOwn_spec {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} :
    ∀ {as : List LcArg} {ws : List Word} {n n' : Nat} {las : List LArg},
      ctxIdsBelow c n → VarRel c ρH ρL →
      ρH.evalArgsOwn as = some ws →
      (as.mapM (argOwn c)).run n = .ok (las, n') →
      n' = n ∧ (∀ a ∈ las, argIdsBelow a n) ∧ EvalWordArgs ρL las ws
  | [], ws, n, n', las, _, _, hown, hrun => by
    change some [] = some ws at hown
    cases hown
    simp only [List.mapM_nil, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ ha => False.elim (List.not_mem_nil ha)),
      ⟨rfl, fun _ hp => False.elim (List.not_mem_nil hp)⟩⟩
  | a :: as, ws, n, n', las, hc, hrel, hown, hrun => by
    obtain ⟨w, ws', rfl, hw, hrest⟩ := evalArgsOwn_cons_eq_some hown
    simp only [List.mapM_cons, lm_bind_run] at hrun
    rcases hrun with ⟨la, n1, ha, hrest2⟩
    obtain ⟨rfl, hId⟩ := argOwn_argIdsBelow hc ha
    rcases hrest2 with ⟨las', n2, htl, hpure⟩
    rw [lm_pure_run] at hpure
    injection hpure with hp
    have hlasEq : la :: las' = las := congrArg Prod.fst hp
    have hnEq : n2 = n' := congrArg Prod.snd hp
    subst hlasEq; subst hnEq
    obtain ⟨rfl, hIds, hlen, hEvs⟩ := mapM_argOwn_spec hc hrel hrest htl
    have hWord := evalArgOwn_evalWordArg hrel hw ha
    refine ⟨rfl, ?_, by simp [hlen], ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hId
      · exact hIds x hx'
    · intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | hpr'
      · exact hWord
      · exact hEvs pr hpr'

public theorem argsOkForTys_length : ∀ {as : List LcArg} {ts : List LcTy},
    argsOkForTys as ts = true → as.length = ts.length
  | [], [], _ => rfl
  | .erased :: as, _ :: ts, h => by
    change (!_ && argsOkForTys as ts) = true at h
    simp only [Bool.and_eq_true] at h
    exact congrArg Nat.succ (argsOkForTys_length h.2)
  | .var _ :: as, _ :: ts, h => by
    change argsOkForTys as ts = true at h
    exact congrArg Nat.succ (argsOkForTys_length h)
  | [], _ :: _, h => by cases h
  | a :: _, [], h => by cases a <;> cases h

public theorem mapM_argAt_tys_spec {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} :
    ∀ {as : List LcArg} {ts : List LcTy} {ws : List Word} {n n' : Nat} {las : List LArg},
      argsOkForTys as ts = true →
      ρH.evalArgsOwn as = some ws →
      ctxIdsBelow c n → VarRel c ρH ρL →
      ((as.zip ts).mapM (fun p => argAt c p.1 p.2)).run n = .ok (las, n') →
      n' = n ∧ (∀ a ∈ las, argIdsBelow a n) ∧
        ∃ xs : Tup Val (ts.map LcTy.toTTy),
          evalArgs ρL (ts.map LcTy.toTTy) las = some xs ∧ wordsOfTup xs = ws
  | [], [], ws, n, n', las, _, hown, _, _, hrun => by
    change some [] = some ws at hown
    cases hown
    simp only [List.zip_nil_left, List.mapM_nil, lm_pure_run,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ ha => False.elim (List.not_mem_nil ha)), ⟨(), rfl, rfl⟩⟩
  | [], _ :: _, _, _, _, _, hok, _, _, _, _ => by cases hok
  | a :: _, [], _, _, _, _, hok, _, _, _, _ => by cases a <;> cases hok
  | a :: as, t :: ts, ws, n, n', las, hok, hown, hc, hrel, hrun => by
    have her : a = .erased → (!t.isScalar) = true := by
      intro ha; subst ha
      change (!t.isScalar && argsOkForTys as ts) = true at hok
      exact (Bool.and_eq_true .. |>.mp hok).1
    have hok' : argsOkForTys as ts = true := by
      cases a with
      | erased =>
        change (!t.isScalar && argsOkForTys as ts) = true at hok
        exact (Bool.and_eq_true .. |>.mp hok).2
      | var _ => exact hok
    obtain ⟨w, ws', rfl, hw, hrest⟩ := evalArgsOwn_cons_eq_some hown
    simp only [List.zip_cons_cons, List.mapM_cons, lm_bind_run] at hrun
    rcases hrun with ⟨la, n1, ha, hrest2⟩
    obtain ⟨hty, rfl, hId, hEv⟩ := argAt_eval_of_evalArgOwn hc hrel hw her ha
    rcases hrest2 with ⟨las', n2, htl, hpure⟩
    rw [lm_pure_run] at hpure
    injection hpure with hp
    have hlasEq : la :: las' = las := congrArg Prod.fst hp
    have hnEq : n2 = n' := congrArg Prod.snd hp
    subst hlasEq; subst hnEq
    obtain ⟨rfl, hIds, xs', hxsEv, hxsWords⟩ :=
      mapM_argAt_tys_spec hok' hrest hc hrel htl
    refine ⟨rfl, ?_, ⟨(hty ▸ w.2, xs'), ?_, ?_⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hId
      · exact hIds x hx'
    · show evalArgs ρL (t.toTTy :: ts.map LcTy.toTTy) (la :: las') = some (hty ▸ w.2, xs')
      unfold evalArgs
      rw [hEv, hxsEv]
    · show ⟨t.toTTy, hty ▸ w.2⟩ :: wordsOfTup xs' = w :: ws'
      rcases w with ⟨wt, wv⟩
      try dsimp only at hty
      subst hty
      rw [hxsWords]

public theorem mapM_argAt_fap_run {c : LCtx} :
    ∀ (as : List LcArg) (ps : List LcParam) (n n' : Nat) (args : List (LArg × Ty)),
      ((as.zip ps).mapM fun ((a, p) : LcArg × LcParam) => do
        let la ← argAt c a p.ty
        pure (la, p.ty.toTTy)).run n = .ok (args, n') →
      n' = n ∧ args.map Prod.snd = (as.zip (ps.map (·.ty))).map (fun q => q.2.toTTy) ∧
        ((as.zip (ps.map (·.ty))).mapM fun q => argAt c q.1 q.2).run n =
          .ok (args.map Prod.fst, n)
  | [], _, n, n', args, h => by
    simp only [List.zip_nil_left, List.mapM_nil, lm_pure_run,
      Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | _ :: _, [], n, n', args, h => by
    simp only [List.zip_nil_right, List.mapM_nil, lm_pure_run,
      Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | a :: as, p :: ps, n, n', args, h => by
    simp only [List.zip_cons_cons, List.mapM_cons, lm_bind_run] at h
    rcases h with ⟨pair, n1, hpair, hrest⟩
    rcases hpair with ⟨la, n0, ha, hpurePair⟩
    rw [lm_pure_run] at hpurePair
    injection hpurePair with hp1
    have hpairEq : (la, p.ty.toTTy) = pair := congrArg Prod.fst hp1
    have hn0Eq : n0 = n1 := congrArg Prod.snd hp1
    subst hpairEq; subst hn0Eq
    have hnEq : n0 = n := by
      cases a with
      | erased => simp only [argAt] at ha; cases ha; rfl
      | var x =>
        simp only [argAt, lm_bind_run] at ha
        rcases ha with ⟨⟨v, vt⟩, n0', hv, hrestA⟩
        obtain ⟨_, rfl⟩ := ctxVar_run_ok hv
        try dsimp only at hrestA
        by_cases hw : (vt.width == p.ty.width) = true
        · rw [ite_eq_left hw, lm_pure_run] at hrestA
          injection hrestA with hpa
          exact (congrArg Prod.snd hpa).symm
        · rw [ite_eq_right hw] at hrestA; cases hrestA
    subst hnEq
    rcases hrest with ⟨args', n2, htl, hpure⟩
    rw [lm_pure_run] at hpure
    injection hpure with hp2
    have hargsEq : (la, p.ty.toTTy) :: args' = args := congrArg Prod.fst hp2
    have hn2Eq : n2 = n' := congrArg Prod.snd hp2
    subst hargsEq; subst hn2Eq
    obtain ⟨rfl, hmap, hrunTl⟩ := mapM_argAt_fap_run as ps _ n2 args' htl
    refine ⟨rfl, by simp [hmap], ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, lm_bind_run]
    refine ⟨la, _, ha, args'.map Prod.fst, _, hrunTl, ?_⟩
    rw [lm_pure_run]

public theorem map_snd_zip_map {as : List LcArg} {ps : List LcParam}
    (hlen : as.length = ps.length) :
    (as.zip (ps.map (·.ty))).map (fun q => q.2.toTTy) = ps.map (·.ty.toTTy) := by
  induction as generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons a as ih =>
    cases ps with
    | nil => cases hlen
    | cons p ps =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [ih hlen]

/-! ## 2. Heap-Focus Object Read Helpers -/

public theorem mem_load_lcnfObj_field {rt addr : BitVec 64} {σ : HState} {mem_f : Mem 64 → Prop}
    {mem : Mem 64} {o : LcnfObj} {i : Nat}
    (hmObj : o ∈ σ.objs) (htag : o.tag ≤ 244) (hi : i < o.fields.length)
    (haddr : o.addr = addr) (hm : (σ.mem rt ⋆ mem_f) mem) :
    loadVal mem i64 (addr + BitVec.ofNat 64 (8 + 8 * i)) = some (o.fields[i]'hi) := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmObj
  have hm' : (lcnfObjMem σ.objs[idx] ⋆
      (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1)) ⋆
        bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆ mem_f)) mem := by
    rw [hstate_mem_unfold, lcnfHeap_focus σ.objs hidx] at hm
    dsimp only [bigNumRtInv]
    exact sep_cast hm (by ac_rfl)
  subst haddr
  exact lcnfObjMem_load_field htag hi hm'

public theorem mem_load_lcnfObj_scalar {rt addr : BitVec 64} {σ : HState} {mem_f : Mem 64 → Prop}
    {mem : Mem 64} {o : LcnfObj} {bOff w : Nat}
    (hmObj : o ∈ σ.objs) (hwf : o.Wf) (htag : o.tag ≤ 244)
    (hoff : bOff + (w + 7) / 8 ≤ o.scalarData.length)
    (haddr : o.addr = addr) (hm : (σ.mem rt ⋆ mem_f) mem) :
    loadVal mem (.bits w) (addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff)) =
      some (readBitsLE w o.scalarData bOff) := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmObj
  have hm' : (lcnfObjMem σ.objs[idx] ⋆
      (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1)) ⋆
        bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆ mem_f)) mem := by
    rw [hstate_mem_unfold, lcnfHeap_focus σ.objs hidx] at hm
    dsimp only [bigNumRtInv]
    exact sep_cast hm (by ac_rfl)
  subst haddr
  exact lcnfObjMem_load_scalar hwf htag hoff hm'

/-! ## 3. `HPrim.wp` Return-Width Refinement -/

public theorem natBinSlowInfo?_retTy {op : String} {arity : Nat} {retTy : LcTy}
    {code resW : Nat} {isBits : Bool}
    (hp : isPhase1NatPrim op arity retTy = true)
    (hi : natBinSlowInfo? op = some (code, resW, isBits)) :
    resW = retTy.width := by
  unfold natBinSlowInfo? at hi
  ns_unfold_lhs hi
  ns_reduce_nat at hi
  revert hi
  repeat (refine dite_opt_imp (fun heq h => ?_) (fun _ => ?_); rotate_left)
  · intro h; cases h
  all_goals
    subst heq
    cases h
    rcases arity with _ | _ | _ | _ <;> (
      unfold isPhase1NatPrim at hp
      ns_reduce_nat at hp
      repeat (first | rw [dite_eq_left rfl] at hp | rw [dite_eq_right (by decide)] at hp)
      ns_reduce_nat at hp
      first | cases hp | exact (beq_iff_eq.mp hp).symm)

private theorem ite_opt_some_fst {c : Prop} [Decidable c] {x w : Word}
    (h : (if c then some x else none) = some w) : w.1 = x.1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h; rfl
  · rw [ite_eq_right hc] at h; cases h

public theorem natBinFast?_retTy {op : String} {a b : BitVec 64} {w : Word}
    {code resW : Nat} {isBits : Bool}
    (hi : natBinSlowInfo? op = some (code, resW, isBits))
    (hf : natBinFast? op a b = some w) :
    w.1 = .bits resW := by
  unfold natBinSlowInfo? at hi
  ns_unfold_lhs hi
  ns_reduce_nat at hi
  revert hi
  repeat (refine dite_opt_imp (fun heq h => ?_) (fun _ => ?_); rotate_left)
  · intro h; cases h
  all_goals
    subst heq
    cases h
    unfold natBinFast? at hf
    by_cases hsc : ((a &&& b &&& 1#64) == 0#64) = true
    · rw [ite_eq_left hsc] at hf; cases hf
    · rw [ite_eq_right hsc] at hf
      dsimp only at hf
      ns_unfold_lhs hf
      ns_reduce_nat at hf
      repeat (first | rw [dite_eq_left rfl] at hf | rw [dite_eq_right (by decide)] at hf)
      ns_reduce_nat at hf
      first | (cases hf; rfl) | exact ite_opt_some_fst hf

public theorem uintPure?_retTy {w : Nat} {op : String} {ws : List Word} {r : Word}
    {retTy : LcTy}
    (hp : isPhase1UintPrim w op ws.length retTy = true)
    (hu : uintPure? w op ws = some r) :
    r.1 = retTy.toTTy := by
  rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> (
    unfold uintPure? uintPure?.match_7 at hu
    ns_reduce_nat at hu
    revert hu
    repeat (refine dite_opt_imp (fun heq h => ?_) (fun _ => ?_); rotate_left)
    · intro h; cases h
    all_goals
      subst heq
      ns_reduce_nat at h
      first
      | cases h
      | (cases h1 : Word.toBits? w a with
         | none => rw [h1] at h; ns_reduce_nat at h; cases h
         | some av =>
           rw [h1] at h; ns_reduce_nat at h
           first
           | (cases h
              unfold isPhase1UintPrim at hp
              dsimp only [List.length] at hp; ns_reduce_nat at hp
              repeat (first | rw [dite_eq_left rfl] at hp | rw [dite_eq_right (by decide)] at hp)
              ns_reduce_nat at hp
              exact congrArg Ty.bits (beq_iff_eq.mp hp).symm)
           | (cases h2 : Word.toBits? w b with
              | none => rw [h2] at h; ns_reduce_nat at h; cases h
              | some bv =>
                rw [h2] at h; ns_reduce_nat at h; cases h
                unfold isPhase1UintPrim at hp
                dsimp only [List.length] at hp; ns_reduce_nat at hp
                repeat (first | rw [dite_eq_left rfl] at hp | rw [dite_eq_right (by decide)] at hp)
                ns_reduce_nat at hp
                exact congrArg Ty.bits (beq_iff_eq.mp hp).symm)))

public theorem word_toWidth_fst {w : Nat} {a b : Word}
    (h : a.toWidth w = some b) : b.1 = .bits w := by
  cases a with
  | mk t v =>
    cases t with
    | bits _ => delta Word.toWidth at h; dsimp only at h; cases h; rfl
    | bool | float _ | pair _ _ => delta Word.toWidth at h; dsimp only at h; cases h

public theorem isPhase1ArrayPrim_ret64 {op : String} {arity : Nat} {retTy : LcTy}
    (h : isPhase1ArrayPrim op arity retTy = true) : retTy.width = 64 := by
  unfold isPhase1ArrayPrim isPhase1ArrayPrim.match_1 at h
  ns_reduce_nat at h
  revert h
  repeat (refine dite_bool_imp (fun heq h => ?_) (fun _ => ?_); rotate_left)
  · intro h; cases h
  all_goals
    subst heq
    ns_reduce_nat at h
    first
    | exact beq_iff_eq.mp h
    | (revert h
       refine dite_bool_imp (fun h2 h => ?_) (fun _ h => by cases h)
       subst h2; ns_reduce_nat at h; exact beq_iff_eq.mp h)

public theorem bits_eq_of_width_eq {w₁ w₂ : Nat} (h : w₁ = w₂) : Ty.bits w₁ = Ty.bits w₂ :=
  congrArg Ty.bits h

public theorem word_fst_eq_of_i64 {t : Ty} {retTy : LcTy}
    (h1 : t = i64) (h2 : retTy.width = 64) : t = retTy.toTTy :=
  h1.trans (congrArg Ty.bits h2.symm)

public theorem word_fst_eq_of_toWidth {w : Nat} {a r' : Word} {retTy : LcTy}
    (h1 : a.toWidth w = some r') (h2 : retTy.width = w) : r'.1 = retTy.toTTy :=
  (word_toWidth_fst h1).trans (congrArg Ty.bits h2.symm)

public theorem bool_beq_true_of_eq {n m : Nat} (h : n = m) : (n == m) = true :=
  beq_iff_eq.mpr h

public section
macro "ns_ret_ty" : tactic =>
  `(tactic| ns_ret_ty_with
    [isPhase1ArrayPrim_ret64, natBinSlowInfo?_retTy, natBinFast?_retTy, uintPure?_retTy,
     bits_eq_of_width_eq, word_fst_eq_of_i64, word_fst_eq_of_toWidth, bool_beq_true_of_eq])
end

public theorem hNatReprFastWp_retTy {n : BitVec 64} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState}
    (hwp : HNatReprFastWp n K X σ) :
    HNatReprFastWp n (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

public theorem hNatPrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1NatPrim op ws.length retTy = true)
    (hwp : HNatPrimWp rt op ws K X σ) :
    HNatPrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

public theorem hUintOfNatWp_retTy {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {retTy : LcTy} (hw : retTy.width = w) {K : HPost} {σ : HState}
    (hwp : HUintOfNatWp rt w wa decAfter K σ) :
    HUintOfNatWp rt w wa decAfter (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  unfold HUintOfNatWp at hwp ⊢
  cases h : wa.toBV64? with
  | none => rw [h] at hwp; ns_reduce_nat at hwp ⊢; exact hwp
  | some a =>
    rw [h] at hwp; ns_reduce_nat at hwp ⊢
    by_cases h1 : (a &&& 1#64 != 0#64) = true
    · rw [ite_eq_left h1] at hwp ⊢
      cases decAfter
      · exact ⟨congrArg Ty.bits hw.symm, hwp⟩
      · exact hdec_rt_imp (fun _ hk => ⟨congrArg Ty.bits hw.symm, hk⟩) hwp
    · rw [ite_eq_right h1] at hwp ⊢
      rcases hwp with ⟨aVal, ha, hok, hk⟩
      refine ⟨aVal, ha, hok, fun res st' scr' objs' h1 h2 h3 h4 => ?_⟩
      have hres := hk res st' scr' objs' h1 h2 h3 h4
      cases decAfter
      · exact ⟨congrArg Ty.bits hw.symm, hres⟩
      · exact hdec_rt_imp (fun _ hk' => ⟨congrArg Ty.bits hw.symm, hk'⟩) hres

public theorem hUintPrimWp_retTy {rt : BitVec 64} {w : Nat} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1UintPrim w op ws.length retTy = true)
    (hwp : HUintPrimWp rt w op ws K σ) :
    HUintPrimWp rt w op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

public theorem hStrAppendWp_retTy {s1 s2 : BitVec 64} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {X : HXPost} {σ : HState}
    (hwp : HStringAppendWp s1 s2 K X σ) :
    HStringAppendWp s1 s2 (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

public theorem hStringPrimWp_retTy {parts : List String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1StringPrim parts ws.length retTy = true)
    (hwp : HStringPrimWp parts ws K X σ) :
    HStringPrimWp parts ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

public theorem hByteArrayPrimWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ByteArrayPrim op ws.length retTy = true)
    (hwp : HByteArrayPrimWp op ws K X σ) :
    HByteArrayPrimWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

public theorem hArraySetWp_retTy {arr idx v : BitVec 64} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : HArraySetWp arr idx v K σ) :
    HArraySetWp arr idx v (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  ns_ret_ty

public theorem hArrayPrimWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ArrayPrim op ws.length retTy = true)
    (hwp : HArrayPrimWp op ws K X σ) :
    HArrayPrimWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  ns_ret_ty

public theorem uintWidth?_tags {ty : String} {w : Nat} (h : uintWidth? ty = some w) :
    ty = "UInt8" ∨ ty = "UInt16" ∨ ty = "UInt32" ∨ ty = "UInt64" ∨ ty = "USize" := by
  unfold uintWidth? uintWidth?.match_1 at h
  try dsimp only at h
  revert h
  exact dite_opt_imp (fun h _ => Or.inl h) (fun _ =>
    dite_opt_imp (fun h _ => Or.inr (Or.inl h)) (fun _ =>
    dite_opt_imp (fun h _ => Or.inr (Or.inr (Or.inl h))) (fun _ =>
    dite_opt_imp (fun h _ => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun _ =>
    dite_opt_imp (fun h _ => Or.inr (Or.inr (Or.inr (Or.inr h)))) (fun _ h => by cases h)))))

end LeanQbe.T.LeanLCNF.Sem
