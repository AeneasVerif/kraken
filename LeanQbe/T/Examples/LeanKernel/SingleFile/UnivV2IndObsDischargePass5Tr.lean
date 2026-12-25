/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `SimpleInductV2` Stage-5 Pure `TrExprS` Assembly
(`SingleFile/UnivV2IndObsDischargePass5Tr`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`, `<= std3`,
`100%` direct `#assert_std3`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) pure Layer-1
translation lemmas connecting the exact `LkExpr` constructed by Stage-5 Passes 5a–5c
(`mty`, `cty0 → cty1 → cty2`, `minors`, `ca0 → capp`, `rt1 → rt2 → rt3 → rt4 → rt5`) directly to
`VInductDecl.recTypeExpr 0 vIt` via `TrExprS`:

1. `v2ObsMkPiPure`: pure functional model of `lk_lctx_mk_pi(rt, lctx, n, fvs, body, 0)`.
2. `v2ObsPushLams`: ordered telescope push onto `VLCtx`.
3. `v2Obs_trExprS_abstract1` & `v2Obs_trExprS_mkPiPure`: proves `TrExprS ... (v2ObsMkPiPure bs body)
   (VExpr.foralls domVs bodyV)` cleanly by induction!
4. `v2Obs_trExprS_apps`: builds `TrExprS ... (v2Obs_lkMkAppN fnE argEs) (VExpr.apps fnV argVs)`.
5. `v2Obs_trExprS_cons_fresh`: lifts `TrExprS env lkenv lps Δ e v` to `uNm :: lps` unconditionally
   from `env.Closed` + `LevelWF` on `Δ.toVCtx` via `trProj_instL_of_noCollapse`!
6. `v2Obs_trExprS_weakMid`: inserts fresh `.vlam` binders below a prefix of `j` fvar `.vlam`s,
   lifting `VExpr` bvars `≥ j` by `k` (matching `shiftedIdxs` in `VInductDecl.recTypeExpr`)!
7. `v2Obs_recTypeExpr_tr`: master Stage-5c theorem assembling `TrExprS (vd.addIndTypes env) lkenv4
   lpsRec .empty rt5E (vd.recTypeExpr 0 vIt)` constructively from the actual Pass 5a–5c `LkExpr`s!
-/

set_option autoImplicit false

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsDischargePass5Tr: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Tr

open LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open UnivTcCicEnvWpBase (trProj_liftN)
open UnivTcInferCoreWpBase (TrProjInstLSafe trProj_instL_of_noCollapse)
open UnivV2IndObsBase UnivV2IndObsStage3Base UnivV2IndObsDischargeL1

private theorem v2Obs_vLCtxToVCtx_append (a b : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (a ++ b) = vLCtxToVCtx a ++ vLCtxToVCtx b := by
  induction a with
  | nil => rfl
  | cons e _ ih => rcases e with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih]

private theorem v2Obs_bvars_getElem_tr (n off k : Nat) (hk : k < n) :
    (VExpr.bvars n off)[k]'(by rw [VExpr.bvars_length]; exact hk) =
      .bvar (off + (n - 1 - k)) := by
  induction n generalizing off k with
  | zero => cases hk
  | succ n ih =>
    cases k with
    | zero => simp [VExpr.bvars]
    | succ k' =>
      simp only [VExpr.bvars, List.getElem_cons_succ, ih off k' (Nat.lt_of_succ_lt_succ hk)]
      congr 1; omega

private theorem v2Obs_foralls_append_tr (xs ys : List VExpr) (body : VExpr) :
    VExpr.foralls (xs ++ ys) body = VExpr.foralls xs (VExpr.foralls ys body) := by
  induction xs with
  | nil => rfl
  | cons x rest _ => simp [VExpr.foralls]

private theorem v2Obs_trLit_wf (U : Nat) (l : LkLiteral) : (trLit l).WF U 0 := by
  cases l with
  | natVal n => exact trNatLit_wf U 0 n
  | strVal bs => exact trStrLit_wf U 0 bs

private theorem v2Obs_trLit_instL (sh : List VLevel) (l : LkLiteral) :
    (trLit l).instL sh = trLit l := by
  have go : ∀ (e : VExpr), e.LevelWF 0 → e.instL sh = e := by
    intro e; induction e with
    | bvar _ => intro _; rfl
    | sort u =>
      intro hu; have h0 : ∀ v : VLevel, v.WF 0 → v.inst sh = v := by
        intro v; induction v with
        | zero => intro _; rfl
        | succ _ ih => intro h; exact congrArg VLevel.succ (ih h)
        | max _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [VLevel.inst, ih1 h1, ih2 h2]
        | imax _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [VLevel.inst, ih1 h1, ih2 h2]
        | param i => intro h; exact absurd h (Nat.not_lt_zero _)
      exact congrArg VExpr.sort (h0 u hu)
    | const nm ls =>
      intro hls; simp only [VExpr.instL]; congr 1
      have h0 : ∀ v : VLevel, v.WF 0 → v.inst sh = v := by
        intro v; induction v with
        | zero => intro _; rfl
        | succ _ ih => intro h; exact congrArg VLevel.succ (ih h)
        | max _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [VLevel.inst, ih1 h1, ih2 h2]
        | imax _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [VLevel.inst, ih1 h1, ih2 h2]
        | param i => intro h; exact absurd h (Nat.not_lt_zero _)
      induction ls with
      | nil => rfl
      | cons l rest ihl =>
        simp [h0 l (hls l List.mem_cons_self), ihl fun v hv => hls v (List.mem_cons_of_mem _ hv)]
    | app _ _ ihf iha => intro ⟨hf, ha⟩; simp [VExpr.instL, ihf hf, iha ha]
    | lam _ _ iht ihb => intro ⟨ht, hb⟩; simp [VExpr.instL, iht ht, ihb hb]
    | forallE _ _ iht ihb => intro ⟨ht, hb⟩; simp [VExpr.instL, iht ht, ihb hb]
  exact go (trLit l) (v2Obs_trLit_wf 0 l).1

private theorem v2Obs_trProj_hasType {env : Spec.VEnv} {lkenv : LkEnv} {U : Nat} {Γ : List VExpr}
    {sname : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (h : TrProj env lkenv U Γ sname idx e' eTy projE projTy) :
    env.HasType U Γ projE projTy := by
  rcases h with ⟨iv, _, cv, _, ls, params, idxs, uTy, rFields, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hFields⟩
  have go : ∀ {r cur rem pE pT},
      TrProjFields env U Γ (lkNameToVName sname) ls params idxs e'
        iv.isRec cv.numFields uTy.IsZero r cur rem pE pT →
      env.HasType U Γ pE pT := by
    intro r cur rem pE pT hf
    induction hf with
    | done _ _ _ hrec =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hty⟩ := hrec
      exact hty
    | stepNonDep _ _ _ ih => exact ih
    | stepDep _ _ _ _ _ _ ih => exact ih
  exact go hFields

private theorem v2Obs_lookupFVar_pushLam_ne {Δ : VLCtx} {x f : LkName} {d : VExpr} {off : Nat}
    (hne : f ≠ x) (h : Δ.lookupFVar x = some (.bvar off)) :
    (Δ.pushLam (some f) d).lookupFVar x = some (.bvar (off + 1)) := by
  have hbf : (f == x) = false := beq_eq_false_iff_ne.mpr hne
  simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar, hbf, Bool.false_eq_true, ↓reduceIte]
  rw [show vLCtxLookupFVar Δ.entries x = some (.bvar off) from h]
  simp [VExpr.liftN]

private theorem v2Obs_lookupFVar_pushLam_self (Δ : VLCtx) (x : LkName) (d : VExpr) :
    (Δ.pushLam (some x) d).lookupFVar x = some (.bvar 0) := by
  simp [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar]

public section

/-! ## 1. Pure `lk_lctx_mk_pi` Functional Model & `VLCtx` Telescope Push -/

/-- Pure `lk_lctx_mk_pi` abstraction over `[(fid_0, dom_0), ..., (fid_{n-1}, dom_{n-1})]`. -/
@[expose] def v2ObsMkPiPure : List (LkName × LkExpr) → LkExpr → LkExpr
  | [], body => body
  | (fid, dom) :: rest, body =>
    .forallE .anonymous dom ((v2ObsMkPiPure rest body).abstractPure 0 [.fvar fid]) .default

/-- Push ordered `(fids[0], domVs[0]), ..., (fids[n-1], domVs[n-1])` onto `Δ` (with `n-1` on top).
-/
@[expose] def v2ObsPushLams (Δ : VLCtx) : List LkName → List VExpr → VLCtx
  | [], _ => Δ
  | _, [] => Δ
  | f :: fs, d :: ds => v2ObsPushLams (Δ.pushLam (some f) d) fs ds

/-- Helper: `v2ObsPushLams Δ fs ds` entries in terms of `List.zip` and `List.reverse`. -/
theorem v2ObsPushLams_entries (Δ : VLCtx) (fs : List LkName) (ds : List VExpr) :
    (v2ObsPushLams Δ fs ds).entries =
      ((fs.zip ds).reverse.map (fun p => (some p.1, VLocalDecl.vlam p.2))) ++ Δ.entries := by
  induction fs generalizing Δ ds with
  | nil => simp [v2ObsPushLams]
  | cons f fs ih =>
    cases ds with
    | nil => simp [v2ObsPushLams]
    | cons d ds =>
      simp [v2ObsPushLams, VLCtx.pushLam, ih, List.reverse_cons, List.append_assoc]

/-- Helper: `v2ObsPushLams Δ (fs1 ++ fs2) (ds1 ++ ds2)` splits cleanly when lengths match. -/
theorem v2ObsPushLams_append (Δ : VLCtx) {fs1 fs2 : List LkName} {ds1 ds2 : List VExpr}
    (hlen : fs1.length = ds1.length) :
    v2ObsPushLams Δ (fs1 ++ fs2) (ds1 ++ ds2) =
      v2ObsPushLams (v2ObsPushLams Δ fs1 ds1) fs2 ds2 := by
  induction fs1 generalizing Δ ds1 with
  | nil =>
    cases ds1 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases ds1 with
    | nil => simp at hlen
    | cons d ds =>
      simp only [List.cons_append, v2ObsPushLams]
      exact ih (Δ.pushLam (some f) d) (by simpa using hlen)

/-- `v2ObsPushLams` lookup for an fvar NOT in `fs`: shifts any `Δ.lookupFVar fid` by `fs.length`.
-/
theorem v2ObsPushLams_lookupFVar_outer {Δ : VLCtx} {fs : List LkName} {ds : List VExpr}
    {fid : LkName} {off : Nat}
    (hlen : fs.length = ds.length) (hNotIn : fid ∉ fs)
    (hLu : Δ.lookupFVar fid = some (.bvar off)) :
    (v2ObsPushLams Δ fs ds).lookupFVar fid = some (.bvar (off + fs.length)) := by
  induction fs generalizing Δ ds off with
  | nil => simpa [v2ObsPushLams] using hLu
  | cons f fs ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      have hne : f ≠ fid := fun h => hNotIn (h ▸ List.mem_cons_self)
      have hni : fid ∉ fs := fun h => hNotIn (List.mem_cons_of_mem _ h)
      have hLu' := v2Obs_lookupFVar_pushLam_ne (d := d) hne hLu
      have hRes := ih (Δ := Δ.pushLam (some f) d) (ds := ds) (off := off + 1)
        (by simpa using hlen) hni hLu'
      simp only [v2ObsPushLams, List.length_cons]
      rw [hRes]; congr 2; omega

/-- `v2ObsPushLams` lookup for any fvar in `fs` (when `fs.Nodup`). -/
theorem v2ObsPushLams_lookupFVar_in {Δ : VLCtx} {fs : List LkName} {ds : List VExpr}
    (hlen : fs.length = ds.length) (hnd : fs.Nodup) {k : Nat} (hk : k < fs.length) :
    (v2ObsPushLams Δ fs ds).lookupFVar (fs[k]'hk) = some (.bvar (fs.length - 1 - k)) := by
  induction fs generalizing Δ ds k with
  | nil => cases hk
  | cons x xs ih =>
    cases ds with
    | nil => simp at hlen
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      simp only [v2ObsPushLams]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
        have hBase := v2Obs_lookupFVar_pushLam_self Δ x y
        simpa using v2ObsPushLams_lookupFVar_outer (Δ := Δ.pushLam (some x) y)
          (fs := xs) (ds := ys) (off := 0) (by simpa using hlen) hnd.1 hBase
      | succ k' =>
        have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
        have hRes := ih (Δ := Δ.pushLam (some x) y) (ds := ys) (by simpa using hlen) hnd.2 hk'
        simp only [List.getElem_cons_succ, List.length_cons]
        rw [hRes]; congr 2; omega

/-! ## 2. Single-FVar Abstraction & Multi-Binder `v2ObsMkPiPure` Soundness -/

private theorem v2Obs_vLCtxToVCtx_swapName (ps rest : List (Option LkName × VLocalDecl))
    (fid : LkName) (D : VExpr) :
    vLCtxToVCtx (ps ++ (some fid, .vlam D) :: rest) =
      vLCtxToVCtx (ps ++ (none, .vlam D) :: rest) := by
  induction ps with
  | nil => rfl
  | cons e ps ih => rcases e with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih]

private theorem v2Obs_lookupBVar_swapName (ps rest : List (Option LkName × VLocalDecl))
    (fid : LkName) (D : VExpr) (i : Nat) :
    vLCtxLookupBVar (ps ++ (some fid, .vlam D) :: rest) i =
      vLCtxLookupBVar (ps ++ (none, .vlam D) :: rest) i := by
  induction ps generalizing i with
  | nil => cases i <;> rfl
  | cons e ps ih =>
    rcases e with ⟨_, d⟩
    cases d <;> cases i <;> simp [vLCtxLookupBVar, ih]

private theorem v2Obs_lookupFVar_swapName_ne (ps rest : List (Option LkName × VLocalDecl))
    (fid id : LkName) (D : VExpr) (hne : id ≠ fid) :
    vLCtxLookupFVar (ps ++ (some fid, .vlam D) :: rest) id =
      vLCtxLookupFVar (ps ++ (none, .vlam D) :: rest) id := by
  induction ps with
  | nil =>
    have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
    simp [vLCtxLookupFVar, hbf]
  | cons e ps ih =>
    rcases e with ⟨nm?, d⟩
    cases nm? with
    | none => cases d <;> simp [vLCtxLookupFVar, ih]
    | some fv =>
      cases d <;> simp only [List.cons_append, vLCtxLookupFVar]
      · split <;> simp [ih]
      · split <;> simp [ih]

private theorem v2Obs_lookupFVar_eq_lookupBVar_at (ps rest : List (Option LkName × VLocalDecl))
    (fid : LkName) (D : VExpr) (hFresh : ∀ e ∈ ps, e.1 ≠ some fid) :
    vLCtxLookupFVar (ps ++ (some fid, .vlam D) :: rest) fid =
      vLCtxLookupBVar (ps ++ (none, .vlam D) :: rest) ps.length := by
  induction ps with
  | nil => simp [vLCtxLookupFVar, vLCtxLookupBVar]
  | cons e ps ih =>
    rcases e with ⟨nm?, d⟩
    have hFr' : ∀ x ∈ ps, x.1 ≠ some fid := fun x hx => hFresh x (List.mem_cons_of_mem _ hx)
    cases nm? with
    | none => cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar, ih hFr']
    | some fv =>
      have hNe : fv ≠ fid := fun h => hFresh (some fv, d) List.mem_cons_self (by rw [h])
      have hbf : (fv == fid) = false := beq_eq_false_iff_ne.mpr hNe
      cases d <;> simp [vLCtxLookupFVar, vLCtxLookupBVar, hbf, ih hFr']

/-- **Single-FVar `abstractPure` Soundness (`v2Obs_trExprS_abstract1`)**:
works for ALL `TrExprS` constructors (including `letE`, `proj`, `lit`, `mdata`, `lam`, `forallE`)
with ZERO `structLooseBVarRange` restriction! -/
theorem v2Obs_trExprS_abstract1 {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {fid : LkName} {D : VExpr} :
    ∀ {ps rest : List (Option LkName × VLocalDecl)} {e : LkExpr} {v : VExpr},
      (∀ entry ∈ ps, entry.1 ≠ some fid) →
      TrExprS env lkenv lps ⟨ps ++ (some fid, .vlam D) :: rest⟩ e v →
      TrExprS env lkenv lps ⟨ps ++ (none, .vlam D) :: rest⟩
        (e.abstractPure ps.length [.fvar fid]) v := by
  intro ps rest e v hFr htr
  generalize hΔ : (⟨ps ++ (some fid, .vlam D) :: rest⟩ : VLCtx) = Δ at htr
  induction htr generalizing ps with
  | @bvar _ i e' hlu =>
    subst hΔ
    have hlu' : (⟨ps ++ (none, .vlam D) :: rest⟩ : VLCtx).lookupBVar i = some e' := by
      simpa [VLCtx.lookupBVar, v2Obs_lookupBVar_swapName] using hlu
    exact .bvar hlu'
  | @fvar _ id e' hlu =>
    subst hΔ
    simp only [LkExpr.abstractPure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_singleton, lkAbstractScan]
    by_cases hid : id = fid
    · subst hid
      simp only [beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero]
      have hEq := v2Obs_lookupFVar_eq_lookupBVar_at ps rest id D hFr
      rw [VLCtx.lookupFVar] at hlu
      exact .bvar (by rw [VLCtx.lookupBVar, ← hEq]; exact hlu)
    · have hbf : (id == fid) = false := beq_eq_false_iff_ne.mpr hid
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hSw := v2Obs_lookupFVar_swapName_ne ps rest fid id D hid
      exact .fvar (by rw [VLCtx.lookupFVar, ← hSw]; exact hlu)
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | app _ _ ihf iha => exact .app (ihf hFr hΔ) (iha hFr hΔ)
  | @lam _ _ _ _ _ ty' _ _ _ iht ihb =>
    subst hΔ
    refine .lam (iht hFr rfl) ?_
    have hFr' : ∀ entry ∈ (none, VLocalDecl.vlam ty') :: ps, entry.1 ≠ some fid := fun e he =>
      (List.mem_cons.mp he).elim (fun h => by rw [h]; intro hc; cases hc) (hFr e)
    simpa [VLCtx.pushLam] using ihb hFr' rfl
  | @forallE _ _ _ _ _ ty' _ _ _ iht ihb =>
    subst hΔ
    refine .forallE (iht hFr rfl) ?_
    have hFr' : ∀ entry ∈ (none, VLocalDecl.vlam ty') :: ps, entry.1 ≠ some fid := fun e he =>
      (List.mem_cons.mp he).elim (fun h => by rw [h]; intro hc; cases hc) (hFr e)
    simpa [VLCtx.pushLam] using ihb hFr' rfl
  | @letE _ _ _ _ _ _ ty' val' _ _ _ _ hty hval _ iht ihv ihb =>
    subst hΔ
    have hCtxEq : vLCtxToVCtx (ps ++ (some fid, .vlam D) :: rest) =
        vLCtxToVCtx (ps ++ (none, .vlam D) :: rest) := v2Obs_vLCtxToVCtx_swapName ps rest fid D
    have hFr' : ∀ entry ∈ (none, VLocalDecl.vlet ty' val') :: ps, entry.1 ≠ some fid := fun e he =>
      (List.mem_cons.mp he).elim (fun h => by rw [h]; intro hc; cases hc) (hFr e)
    exact .letE (iht hFr rfl) (ihv hFr rfl) (by simpa [VLCtx.toVCtx, hCtxEq] using hty)
      (by simpa [VLCtx.toVCtx, hCtxEq] using hval) (by simpa [VLCtx.pushLet] using ihb hFr' rfl)
  | lit => exact .lit
  | mdata _ ihe => exact .mdata (ihe hFr hΔ)
  | proj _ hty hpr ihe =>
    subst hΔ
    have hCtxEq : vLCtxToVCtx (ps ++ (some fid, .vlam D) :: rest) =
        vLCtxToVCtx (ps ++ (none, .vlam D) :: rest) := v2Obs_vLCtxToVCtx_swapName ps rest fid D
    exact .proj (ihe hFr rfl) (by simpa [VLCtx.toVCtx, hCtxEq] using hty)
      (by simpa [VLCtx.toVCtx, hCtxEq] using hpr)

/-- **Multi-Binder `v2ObsMkPiPure` Soundness (`v2Obs_trExprS_mkPiPure`)**:
constructively lifts `TrExprS` of every binder domain + body into `VExpr.foralls domVs bodyV`! -/
theorem v2Obs_trExprS_mkPiPure {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ0 : VLCtx} {fids : List LkName} {domEs : List LkExpr} {domVs : List VExpr}
      {bodyE : LkExpr} {bodyV : VExpr},
      fids.length = domEs.length → fids.length = domVs.length →
      (∀ k (_hkf : k < fids.length) (hkd : k < domEs.length) (hkv : k < domVs.length),
        TrExprS env lkenv lps (v2ObsPushLams Δ0 (fids.take k) (domVs.take k))
          (domEs[k]'hkd) (domVs[k]'hkv)) →
      TrExprS env lkenv lps (v2ObsPushLams Δ0 fids domVs) bodyE bodyV →
      TrExprS env lkenv lps Δ0 (v2ObsMkPiPure (fids.zip domEs) bodyE) (VExpr.foralls domVs bodyV)
  | _, [], [], [], _, _, _, _, _, hBody => hBody
  | _, [], _ :: _, _, _, _, h1, _, _, _ => by simp at h1
  | _, _ :: _, [], _, _, _, h1, _, _, _ => by simp at h1
  | _, [], _, _ :: _, _, _, _, h2, _, _ => by simp at h2
  | _, _ :: _, _, [], _, _, _, h2, _, _ => by simp at h2
  | Δ0, f :: fs, dE :: dEs, dV :: dVs, bodyE, bodyV, h1, h2, hDoms, hBody => by
    have hDom0 : TrExprS env lkenv lps Δ0 dE dV := by
      simpa [v2ObsPushLams] using hDoms 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        (Nat.zero_lt_succ _)
    have hRest : TrExprS env lkenv lps (Δ0.pushLam (some f) dV)
        (v2ObsMkPiPure (fs.zip dEs) bodyE) (VExpr.foralls dVs bodyV) :=
      v2Obs_trExprS_mkPiPure (by simpa using h1) (by simpa using h2)
        (fun k hkf hkd hkv => by
          simpa [v2ObsPushLams] using
            hDoms (k + 1) (Nat.succ_lt_succ hkf) (Nat.succ_lt_succ hkd) (Nat.succ_lt_succ hkv))
        (by simpa [v2ObsPushLams] using hBody)
    have hAbs : TrExprS env lkenv lps (Δ0.pushLam none dV)
        ((v2ObsMkPiPure (fs.zip dEs) bodyE).abstractPure 0 [.fvar f]) (VExpr.foralls dVs bodyV) :=
      v2Obs_trExprS_abstract1 (ps := []) (rest := Δ0.entries) (fun _ h => nomatch h) hRest
    exact .forallE hDom0 hAbs

/-- `TrExprS` for `v2Obs_lkMkAppN fnE argEs` into `VExpr.apps fnV argVs`. -/
theorem v2Obs_trExprS_apps {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx} :
    ∀ {fnE : LkExpr} {fnV : VExpr} {argEs : List LkExpr} {argVs : List VExpr},
      argEs.length = argVs.length →
      TrExprS env lkenv lps Δ fnE fnV →
      (∀ k (h1 : k < argEs.length) (h2 : k < argVs.length),
        TrExprS env lkenv lps Δ (argEs[k]'h1) (argVs[k]'h2)) →
      TrExprS env lkenv lps Δ (v2Obs_lkMkAppN fnE argEs) (VExpr.apps fnV argVs)
  | _, _, [], [], _, hFn, _ => hFn
  | _, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _, _ :: _, [], hlen, _, _ => by simp at hlen
  | fnE, fnV, aE :: aEs, aV :: aVs, hlen, hFn, hArgs =>
    v2Obs_trExprS_apps (fnE := .app fnE aE) (fnV := .app fnV aV) (by simpa using hlen)
      (.app hFn (hArgs 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))
      (fun k h1 h2 => hArgs (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

/-! ## 3. Universe-Scope Shift (`lps → uNm :: lps`) & Mid-Context Weakening -/

private theorem v2Obs_shiftRec_lvls_eq (U : Nat) :
    (VLevel.params U).map (VLevel.shift 1) =
      (List.range U).map (fun i => VLevel.param (i + 1)) := by
  simp [VLevel.params, VLevel.shift]

private theorem v2Obs_eval_inst_shift1 (U : Nat) (v : Nat → Nat) :
    ∀ (u : VLevel), u.WF U →
      (u.inst ((VLevel.params U).map (VLevel.shift 1))).eval
        (fun k => match k with | 0 => 0 | k' + 1 => v k') = u.eval v
  | .zero, _ => rfl
  | .succ u, hw => congrArg (· + 1) (v2Obs_eval_inst_shift1 U v u hw)
  | .max a b, ⟨ha, hb⟩ => by
    simp [VLevel.inst, VLevel.eval, v2Obs_eval_inst_shift1 U v a ha,
      v2Obs_eval_inst_shift1 U v b hb]
  | .imax a b, ⟨ha, hb⟩ => by
    simp [VLevel.inst, VLevel.eval, v2Obs_eval_inst_shift1 U v a ha,
      v2Obs_eval_inst_shift1 U v b hb]
  | .param i, hi => by
    rw [v2Obs_shiftRec_lvls_eq]
    simp [VLevel.inst, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      VLevel.eval]

private theorem v2Obs_vLookup_levelWF {U : Nat} {Γ : List VExpr} {i : Nat} {A : VExpr}
    (hΓ : ∀ g ∈ Γ, g.LevelWF U) (hl : VLookup Γ i A) : A.LevelWF U := by
  induction hl with
  | zero => exact VExpr.levelWF_liftN (hΓ _ List.mem_cons_self)
  | succ _ ih => exact VExpr.levelWF_liftN (ih (fun g hg => hΓ g (List.mem_cons_of_mem _ hg)))

private theorem v2Obs_isDefEq_levelWF {env : Spec.VEnv} {U : Nat} (_hcl : env.Closed)
    {Γ : List VExpr} {e1 e2 A : VExpr} (hΓ : ∀ g ∈ Γ, g.LevelWF U)
    (h : env.IsDefEq U Γ e1 e2 A) :
    e1.LevelWF U ∧ e2.LevelWF U ∧ A.LevelWF U := by
  induction h with
  | bvar hl => exact ⟨trivial, trivial, v2Obs_vLookup_levelWF hΓ hl⟩
  | symm _ ih => exact ⟨(ih hΓ).2.1, (ih hΓ).1, (ih hΓ).2.2⟩
  | trans _ _ ih1 ih2 => exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF h1 h2 _ => exact ⟨h1, h2, h1⟩
  | constDF hc _ _ hw1 hw2 _ =>
    exact ⟨hw1, hw2, VExpr.levelWF_instL _ hw1⟩
  | appDF _ _ ihf iha =>
    obtain ⟨hf1, hf2, hPi⟩ := ihf hΓ; obtain ⟨ha1, ha2, _⟩ := iha hΓ
    exact ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, VExpr.levelWF_inst hPi.2 ha1⟩
  | lamDF _ _ ihA ihb =>
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    obtain ⟨hb1, hb2, hB⟩ := ihb (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hA1) (hΓ g))
    exact ⟨⟨hA1, hb1⟩, ⟨hA2, hb2⟩, ⟨hA1, hB⟩⟩
  | forallEDF _ _ ihA ihB =>
    obtain ⟨hA1, hA2, hu⟩ := ihA hΓ
    obtain ⟨hB1, hB2, hw⟩ := ihB (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hA1) (hΓ g))
    exact ⟨⟨hA1, hB1⟩, ⟨hA2, hB2⟩, ⟨hu, hw⟩⟩
  | defeq _ _ ihAB ihe =>
    obtain ⟨_, hB, _⟩ := ihAB hΓ; obtain ⟨he1, he2, _⟩ := ihe hΓ
    exact ⟨he1, he2, hB⟩
  | beta _ _ _ ihA ihb iha =>
    obtain ⟨hA, _, _⟩ := ihA hΓ
    obtain ⟨hb, _, hB⟩ := ihb (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hA) (hΓ g))
    obtain ⟨ha, _, _⟩ := iha hΓ
    exact ⟨⟨⟨hA, hb⟩, ha⟩, VExpr.levelWF_inst hb ha, VExpr.levelWF_inst hB ha⟩
  | eta _ _ ihf ihA =>
    obtain ⟨hf, _, hPi⟩ := ihf hΓ; obtain ⟨hA, _, _⟩ := ihA hΓ
    exact ⟨⟨hA, ⟨VExpr.levelWF_liftN hf, trivial⟩⟩, hf, hPi⟩
  | proofIrrel _ _ _ _ ih1 ih2 =>
    obtain ⟨h1, _, hp⟩ := ih1 hΓ; obtain ⟨h2, _, _⟩ := ih2 hΓ
    exact ⟨h1, h2, hp⟩
  | extra hdf _ hw =>
    exact ⟨VExpr.levelWF_instL _ hw, VExpr.levelWF_instL _ hw, VExpr.levelWF_instL _ hw⟩

private theorem v2Obs_vLCtxMapInstL_toVCtx (sh : List VLevel)
    (es : List (Option LkName × VLocalDecl)) :
    vLCtxToVCtx (es.map fun p => (p.1, match p.2 with
      | .vlam ty => .vlam (ty.instL sh)
      | .vlet ty val => .vlet (ty.instL sh) (val.instL sh))) =
      (vLCtxToVCtx es).map (VExpr.instL sh) := by
  induction es with
  | nil => rfl
  | cons e es ih => rcases e with ⟨_, d⟩; cases d <;> simp [vLCtxToVCtx, ih]

private theorem v2Obs_vLCtxMapInstL_lookupBVar (sh : List VLevel)
    (es : List (Option LkName × VLocalDecl)) (i : Nat) :
    vLCtxLookupBVar (es.map fun p => (p.1, match p.2 with
      | .vlam ty => .vlam (ty.instL sh)
      | .vlet ty val => .vlet (ty.instL sh) (val.instL sh))) i =
      (vLCtxLookupBVar es i).map (VExpr.instL sh) := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨_, d⟩
    cases d <;> cases i <;> simp only [List.map_cons, vLCtxLookupBVar, Option.map_some]
    · rfl
    · rename_i j; rw [ih j]; cases vLCtxLookupBVar es j <;> simp [VExpr.instL_liftN]
    · rename_i j; exact ih j

private theorem v2Obs_vLCtxMapInstL_lookupFVar (sh : List VLevel)
    (es : List (Option LkName × VLocalDecl)) (id : LkName) :
    vLCtxLookupFVar (es.map fun p => (p.1, match p.2 with
      | .vlam ty => .vlam (ty.instL sh)
      | .vlet ty val => .vlet (ty.instL sh) (val.instL sh))) id =
      (vLCtxLookupFVar es id).map (VExpr.instL sh) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨nm?, d⟩
    cases nm? with
    | none =>
      cases d <;> simp only [List.map_cons, vLCtxLookupFVar]
      · rw [ih]; cases vLCtxLookupFVar es id <;> simp [VExpr.instL_liftN]
      · exact ih
    | some fv =>
      cases d <;> simp only [List.map_cons, vLCtxLookupFVar]
      · by_cases h : (fv == id) = true
        · simp [h, VExpr.instL]
        · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]
          cases vLCtxLookupFVar es id <;> simp [VExpr.instL_liftN]
      · by_cases h : (fv == id) = true
        · simp [h]
        · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]

/-- **Unconditional Universe-Scope Shift (`v2Obs_trExprS_cons_fresh`)**:
lifts ANY `TrExprS env lkenv lps Δ e v` into `lps' = uNm :: lps` (shifting every `VLevel` by `+ 1`)
using ONLY `env.Closed`, `uNm ∉ lps`, and `LevelWF` on `Δ`! -/
theorem v2Obs_trExprS_cons_fresh {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {uNm : LkName} (hcl : env.Closed) (hFresh : uNm ∉ lps) :
    let sh := (VLevel.params lps.length).map (VLevel.shift 1)
    ∀ {Δ : VLCtx} {e : LkExpr} {v : VExpr},
      (∀ g ∈ Δ.toVCtx, g.LevelWF lps.length) →
      (∀ p ∈ Δ.entries, match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      TrExprS env lkenv lps Δ e v →
      TrExprS env lkenv (uNm :: lps)
        ⟨Δ.entries.map fun p => (p.1, match p.2 with
          | .vlam ty => .vlam (ty.instL sh)
          | .vlet ty val => .vlet (ty.instL sh) (val.instL sh))⟩
        e (v.instL sh) := by
  dsimp only
  let sh := (VLevel.params lps.length).map (VLevel.shift 1)
  have hShEq : sh = (List.range lps.length).map (fun i => VLevel.param (i + 1)) :=
    v2Obs_shiftRec_lvls_eq lps.length
  have hShWf : ∀ l ∈ sh, l.WF (lps.length + 1) := by
    intro l hl; rw [hShEq] at hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    simp only [List.mem_range] at hi; exact Nat.succ_lt_succ hi
  intro Δ e v hΔWf hΔV htr
  have hLvWF : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      (∀ g ∈ Δ0.toVCtx, g.LevelWF lps.length) →
      (∀ p ∈ Δ0.entries, match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      TrExprS env lkenv lps Δ0 x x' → x'.LevelWF lps.length := by
    intro Δ0 x x' hG hV h; induction h with
    | @bvar Δ1 i e' hlu =>
      have go : ∀ (es : List (Option LkName × VLocalDecl)) (j : Nat) (y : VExpr),
          (∀ p ∈ es, match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
          vLCtxLookupBVar es j = some y → y.LevelWF lps.length := by
        intro es; induction es with
        | nil => intro _ _ _ h; cases h
        | cons en rest ih =>
          intro j y hv h; rcases en with ⟨_, d⟩
          have hv' : ∀ p ∈ rest, match p.2 with
              | .vlam _ => True | .vlet _ val => val.LevelWF lps.length :=
            fun p hp => hv p (List.mem_cons_of_mem _ hp)
          cases d <;> cases j
          · simp [vLCtxLookupBVar] at h; subst h; trivial
          · simp only [vLCtxLookupBVar] at h
            cases hm : vLCtxLookupBVar rest _ with
            | none => rw [hm] at h; cases h
            | some z => rw [hm] at h; cases h; exact VExpr.levelWF_liftN (ih _ _ hv' hm)
          · simp [vLCtxLookupBVar] at h; subst h
            exact hv _ List.mem_cons_self
          · exact ih _ _ hv' h
      exact go Δ1.entries i e' hV hlu
    | @fvar Δ1 id e' hlu =>
      have go : ∀ (es : List (Option LkName × VLocalDecl)) (y : VExpr),
          (∀ p ∈ es, match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
          vLCtxLookupFVar es id = some y → y.LevelWF lps.length := by
        intro es; induction es with
        | nil => intro _ _ h; cases h
        | cons en rest ih =>
          intro y hv h; rcases en with ⟨nm?, d⟩
          have hv' : ∀ p ∈ rest, match p.2 with
              | .vlam _ => True | .vlet _ val => val.LevelWF lps.length :=
            fun p hp => hv p (List.mem_cons_of_mem _ hp)
          cases nm? with
          | none =>
            cases d <;> simp only [vLCtxLookupFVar] at h
            · cases hm : vLCtxLookupFVar rest id with
              | none => rw [hm] at h; cases h
              | some z => rw [hm] at h; cases h; exact VExpr.levelWF_liftN (ih _ hv' hm)
            · exact ih _ hv' h
          | some fv =>
            cases d <;> simp only [vLCtxLookupFVar] at h
            · split at h
              · cases h; trivial
              · cases hm : vLCtxLookupFVar rest id with
                | none => rw [hm] at h; cases h
                | some z => rw [hm] at h; cases h; exact VExpr.levelWF_liftN (ih _ hv' hm)
            · split at h
              · cases h; exact hv _ List.mem_cons_self
              · exact ih _ hv' h
      exact go Δ1.entries e' hV hlu
    | sort hu => exact lkLevelToVLevel_wf hu
    | @const _ _ us us' hus =>
      have go : ∀ (xs : List LkLevel) (ys : List VLevel),
          lkLevelsToVLevels lps xs = some ys → ∀ u ∈ ys, u.WF lps.length := by
        intro xs; induction xs with
        | nil => intro ys h; cases h; intro _ hu; cases hu
        | cons x rest ih =>
          intro ys h; simp only [lkLevelsToVLevels] at h
          cases hx : lkLevelToVLevel lps x with
          | none => rw [hx] at h; cases h
          | some y0 =>
            rw [hx] at h; cases hr : lkLevelsToVLevels lps rest with
            | none => rw [hr] at h; cases h
            | some ys0 =>
              rw [hr] at h; cases h
              intro u hu
              rcases List.mem_cons.mp hu with rfl | htl
              · exact lkLevelToVLevel_wf hx
              · exact ih ys0 hr u htl
      exact go us us' hus
    | app _ _ ihf iha => exact ⟨ihf hG hV, iha hG hV⟩
    | lam _ _ iht ihb =>
      have ht := iht hG hV
      exact ⟨ht, ihb (fun g hg => (List.mem_cons.mp hg).elim (· ▸ ht) (hG g))
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => by rw [h]; trivial) (hV p))⟩
    | forallE _ _ iht ihb =>
      have ht := iht hG hV
      exact ⟨ht, ihb (fun g hg => (List.mem_cons.mp hg).elim (· ▸ ht) (hG g))
        (fun p hp => (List.mem_cons.mp hp).elim (fun h => by rw [h]; trivial) (hV p))⟩
    | letE _ _ _ hval _ _ ihv ihb =>
      have hv0 := ihv hG hV
      exact ihb hG (fun p hp => (List.mem_cons.mp hp).elim (fun h => by rw [h]; exact hv0) (hV p))
    | lit => exact (v2Obs_trLit_wf lps.length _).1
    | mdata _ ihe => exact ihe hG hV
    | proj _ _ hpr _ => exact (v2Obs_isDefEq_levelWF hcl hG (v2Obs_trProj_hasType hpr)).1
  have hMain : ∀ {Δ0 : VLCtx} {x : LkExpr} {x' : VExpr},
      (∀ g ∈ Δ0.toVCtx, g.LevelWF lps.length) →
      (∀ p ∈ Δ0.entries, match p.2 with | .vlam _ => True | .vlet _ val => val.LevelWF lps.length) →
      TrExprS env lkenv lps Δ0 x x' →
      TrExprS env lkenv (uNm :: lps)
        ⟨Δ0.entries.map fun p => (p.1, match p.2 with
          | .vlam ty => .vlam (ty.instL sh)
          | .vlet ty val => .vlet (ty.instL sh) (val.instL sh))⟩
        x (x'.instL sh) := by
    intro Δ0 x x' hG hV h; induction h with
    | bvar hlu =>
      exact .bvar (by
        rw [VLCtx.lookupBVar, v2Obs_vLCtxMapInstL_lookupBVar, ← VLCtx.lookupBVar, hlu]; rfl)
    | fvar hlu =>
      exact .fvar (by
        rw [VLCtx.lookupFVar, v2Obs_vLCtxMapInstL_lookupFVar, ← VLCtx.lookupFVar, hlu]; rfl)
    | sort hu =>
      exact .sort (by rw [hShEq]; exact v2Obs_lkLevelToVLevel_cons_fresh hFresh hu)
    | @const _ nm us us' hus =>
      have hLv : lkLevelsToVLevels (uNm :: lps) us = some (us'.map (VLevel.inst sh)) := by
        clear hShWf hLvWF; induction us generalizing us' with
        | nil => cases hus; rfl
        | cons u rest ih =>
          simp only [lkLevelsToVLevels] at hus ⊢
          cases hu : lkLevelToVLevel lps u with
          | none => rw [hu] at hus; cases hus
          | some v0 =>
            rw [hu] at hus
            cases hr : lkLevelsToVLevels lps rest with
            | none => rw [hr] at hus; cases hus
            | some vs =>
              rw [hr] at hus; cases hus
              rw [hShEq, v2Obs_lkLevelToVLevel_cons_fresh hFresh hu, ← hShEq, ih hr]; rfl
      exact .const hLv
    | app _ _ ihf iha => exact .app (ihf hG hV) (iha hG hV)
    | lam ht0 _ iht ihb =>
      have ht := hLvWF hG hV ht0
      exact .lam (iht hG hV) (by
        simpa [VLCtx.pushLam] using
          ihb (fun g hg => (List.mem_cons.mp hg).elim (· ▸ ht) (hG g))
            (fun p hp => (List.mem_cons.mp hp).elim (fun h => by rw [h]; trivial) (hV p)))
    | forallE ht0 _ iht ihb =>
      have ht := hLvWF hG hV ht0
      exact .forallE (iht hG hV) (by
        simpa [VLCtx.pushLam] using
          ihb (fun g hg => (List.mem_cons.mp hg).elim (· ▸ ht) (hG g))
            (fun p hp => (List.mem_cons.mp hp).elim (fun h => by rw [h]; trivial) (hV p)))
    | @letE Δ1 _ _ _ _ _ ty' val' body' u _ hv0 hty hval _ iht ihv ihb =>
      have hCtx : (⟨Δ1.entries.map _⟩ : VLCtx).toVCtx = Δ1.toVCtx.map (VExpr.instL sh) :=
        v2Obs_vLCtxMapInstL_toVCtx sh Δ1.entries
      have hvW := hLvWF hG hV hv0
      exact .letE (iht hG hV) (ihv hG hV) (by rw [hCtx]; exact hty.instL hShWf)
        (by rw [hCtx]; exact hval.instL hShWf) (by
          simpa [VLCtx.pushLet] using
            ihb hG (fun p hp => (List.mem_cons.mp hp).elim (fun h => by rw [h]; exact hvW) (hV p)))
    | @lit _ l => rw [v2Obs_trLit_instL sh l]; exact .lit
    | mdata _ ihe => exact .mdata (ihe hG hV)
    | @proj Δ1 _ _ _ _ _ _ _ _ hty hpr ihe =>
      have hCtx : (⟨Δ1.entries.map _⟩ : VLCtx).toVCtx = Δ1.toVCtx.map (VExpr.instL sh) :=
        v2Obs_vLCtxMapInstL_toVCtx sh Δ1.entries
      have hPr' := trProj_instL_of_noCollapse hShWf hpr fun _ _ _ _ _ _ _ uTy _ _ _ _ hDeq _ hz =>
        by
        have huWf : uTy.WF lps.length := (v2Obs_isDefEq_levelWF hcl hG hDeq).2.2
        intro v0; rw [← v2Obs_eval_inst_shift1 lps.length v0 uTy huWf]; exact hz _
      exact .proj (ihe hG hV) (by rw [hCtx]; exact hty.instL hShWf) (by rw [hCtx]; exact hPr')
  exact hMain hΔWf hΔV htr

private def v2ObsLiftPref (k : Nat) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (nm?, .vlam A) :: rest => (nm?, .vlam (A.liftN 1 (k + (vLCtxToVCtx rest).length))) ::
      v2ObsLiftPref k rest
  | (nm?, .vlet A val) :: rest =>
      (nm?, .vlet (A.liftN 1 (k + (vLCtxToVCtx rest).length))
        (val.liftN 1 (k + (vLCtxToVCtx rest).length))) :: v2ObsLiftPref k rest

private theorem v2Obs_ctxLift_liftPref (ps : List (Option LkName × VLocalDecl))
    (Γ : List VExpr) (B : VExpr) :
    CtxLift (vLCtxToVCtx ps).length 1 (vLCtxToVCtx ps ++ Γ)
      (vLCtxToVCtx (v2ObsLiftPref 0 ps) ++ B :: Γ) := by
  induction ps with
  | nil => exact CtxLift.zero (Δ := [B]) rfl
  | cons e ps ih =>
    rcases e with ⟨_, d⟩; cases d
    · simpa [v2ObsLiftPref, vLCtxToVCtx] using CtxLift.succ ih
    · simpa [v2ObsLiftPref, vLCtxToVCtx] using ih

private theorem v2Obs_lookupBVar_liftPref {ps rest : List (Option LkName × VLocalDecl)}
    {fv? : Option LkName} {B : VExpr} {i : Nat} {e' : VExpr}
    (hlt : i < ps.length) (hlu : vLCtxLookupBVar (ps ++ rest) i = some e') :
    vLCtxLookupBVar (v2ObsLiftPref 0 ps ++ (fv?, .vlam B) :: rest) i =
      some (e'.liftN 1 (vLCtxToVCtx ps).length) := by
  induction ps generalizing i e' with
  | nil => cases hlt
  | cons e ps ih =>
    rcases e with ⟨_, d⟩; cases d <;> cases i
    · simp [v2ObsLiftPref, vLCtxLookupBVar, vLCtxToVCtx] at hlu ⊢
      cases hlu; simp [VExpr.liftN]
    · rename_i j
      simp only [List.cons_append, vLCtxLookupBVar, v2ObsLiftPref, vLCtxToVCtx] at hlu ⊢
      cases hm : vLCtxLookupBVar (ps ++ rest) j with
      | none => rw [hm] at hlu; cases hlu
      | some e0 =>
        rw [hm] at hlu; cases hlu
        rw [ih (Nat.lt_of_succ_lt_succ hlt) hm]
        simp only [Option.map_some, Option.some.injEq]
        simpa [Nat.add_comm] using (VExpr.liftN_liftN_comm e0 1 1 0 (vLCtxToVCtx ps).length
          (Nat.zero_le _)).symm
    · simp only [List.cons_append, vLCtxLookupBVar, v2ObsLiftPref, vLCtxToVCtx] at hlu ⊢
      cases hlu; simp [Nat.zero_add]
    · rename_i j
      simp only [List.cons_append, vLCtxLookupBVar, v2ObsLiftPref, vLCtxToVCtx] at hlu ⊢
      exact ih (Nat.lt_of_succ_lt_succ hlt) hlu

private theorem v2Obs_lookupFVar_liftPref {ps rest : List (Option LkName × VLocalDecl)}
    {fv : LkName} {B : VExpr} {id : LkName} {e' : VExpr}
    (hFreshP : ∀ entry ∈ ps, entry.1 ≠ some fv)
    (hFreshR : ∀ entry ∈ rest, entry.1 ≠ some fv)
    (hlu : vLCtxLookupFVar (ps ++ rest) id = some e') :
    vLCtxLookupFVar (v2ObsLiftPref 0 ps ++ (some fv, .vlam B) :: rest) id =
      some (e'.liftN 1 (vLCtxToVCtx ps).length) := by
  induction ps generalizing e' with
  | nil =>
    simp only [List.nil_append] at hlu
    have hne : fv ≠ id := by
      intro heq; subst heq
      have hNone : ∀ es : List (Option LkName × VLocalDecl),
          (∀ x ∈ es, x.1 ≠ some fv) → vLCtxLookupFVar es fv = none := by
        intro es; induction es with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro hf; rcases x with ⟨nm?, d⟩
          have h2 : ∀ y ∈ xs, y.1 ≠ some fv := fun y hy => hf y (List.mem_cons_of_mem _ hy)
          cases nm? with
          | none => cases d <;> simp [vLCtxLookupFVar, ihx h2]
          | some w =>
            have h1 : w ≠ fv := fun h => hf (some w, d) List.mem_cons_self (by rw [h])
            have hbf : (w == fv) = false := beq_eq_false_iff_ne.mpr h1
            cases d <;> simp [vLCtxLookupFVar, hbf, ihx h2]
      rw [hNone rest hFreshR] at hlu; cases hlu
    have hbf : (fv == id) = false := beq_eq_false_iff_ne.mpr hne
    simp [v2ObsLiftPref, vLCtxLookupFVar, vLCtxToVCtx, hbf, hlu]
  | cons e ps ih =>
    rcases e with ⟨nm?, d⟩
    have hFr' : ∀ x ∈ ps, x.1 ≠ some fv := fun x hx => hFreshP x (List.mem_cons_of_mem _ hx)
    cases nm? with
    | none =>
      cases d <;> simp only [List.cons_append, vLCtxLookupFVar, v2ObsLiftPref, vLCtxToVCtx] at hlu ⊢
      · cases hm : vLCtxLookupFVar (ps ++ rest) id with
        | none => rw [hm] at hlu; cases hlu
        | some e0 =>
          rw [hm] at hlu; cases hlu; rw [ih hFr' hm]
          simp only [Option.map_some, Option.some.injEq]
          simpa [Nat.add_comm] using (VExpr.liftN_liftN_comm e0 1 1 0 (vLCtxToVCtx ps).length
            (Nat.zero_le _)).symm
      · exact ih hFr' hlu
    | some w =>
      cases d <;> simp only [List.cons_append, vLCtxLookupFVar, v2ObsLiftPref, vLCtxToVCtx] at hlu ⊢
      · by_cases h : (w == id) = true
        · simp only [h, ↓reduceIte, Option.some.injEq] at hlu ⊢; subst hlu; simp [VExpr.liftN]
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at hlu ⊢
          cases hm : vLCtxLookupFVar (ps ++ rest) id with
          | none => rw [hm] at hlu; cases hlu
          | some e0 =>
            rw [hm] at hlu; cases hlu; rw [ih hFr' hm]
            simp only [Option.map_some, Option.some.injEq]
            simpa [Nat.add_comm] using (VExpr.liftN_liftN_comm e0 1 1 0 (vLCtxToVCtx ps).length
              (Nat.zero_le _)).symm
      · by_cases h : (w == id) = true
        · simp only [h, ↓reduceIte, Option.some.injEq] at hlu ⊢; subst hlu; simp [Nat.zero_add]
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at hlu ⊢; exact ih hFr' hlu

/-- **Mid-Context Single-Binder Weakening (`v2Obs_trExprS_weakMid1`)**:
inserts a fresh `(some fv, .vlam B)` below ANY prefix `ps` (which may contain named fvars!) and
lifts `e'` by `1` at cutoff `(vLCtxToVCtx ps).length`! -/
private theorem v2Obs_trExprS_weakMid1 {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {fv : LkName} {B : VExpr} {rest : List (Option LkName × VLocalDecl)}
    (hcl : env.Closed) (hFreshR : ∀ entry ∈ rest, entry.1 ≠ some fv) :
    ∀ {ps : List (Option LkName × VLocalDecl)} {e : LkExpr} {e' : VExpr},
      (∀ entry ∈ ps, entry.1 ≠ some fv) → e.structLooseBVarRange ≤ ps.length →
      TrExprS env lkenv lps ⟨ps ++ rest⟩ e e' →
      TrExprS env lkenv lps ⟨v2ObsLiftPref 0 ps ++ (some fv, .vlam B) :: rest⟩ e
        (e'.liftN 1 (vLCtxToVCtx ps).length) := by
  intro ps e e' hFrP hbvr htr
  generalize hΔ : (⟨ps ++ rest⟩ : VLCtx) = Δ at htr
  induction htr generalizing ps with
  | bvar hlu =>
    subst hΔ
    exact .bvar (v2Obs_lookupBVar_liftPref
      (by simp [LkExpr.structLooseBVarRange] at hbvr; omega) hlu)
  | fvar hlu => subst hΔ; exact .fvar (v2Obs_lookupFVar_liftPref hFrP hFreshR hlu)
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | app _ _ ihf iha =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    exact .app (ihf hFrP hbvr.1 hΔ) (iha hFrP hbvr.2 hΔ)
  | @lam _ _ _ _ _ ty' _ _ _ iht ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have hFr' : ∀ x ∈ (none, VLocalDecl.vlam ty') :: ps, x.1 ≠ some fv := fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => by rw [h]; intro hc; cases hc) (hFrP x)
    refine .lam (iht hFrP hbvr.1 rfl) ?_
    simpa [VLCtx.pushLam, v2ObsLiftPref, vLCtxToVCtx] using ihb hFr' (by simp; omega) rfl
  | @forallE _ _ _ _ _ ty' _ _ _ iht ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have hFr' : ∀ x ∈ (none, VLocalDecl.vlam ty') :: ps, x.1 ≠ some fv := fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => by rw [h]; intro hc; cases hc) (hFrP x)
    refine .forallE (iht hFrP hbvr.1 rfl) ?_
    simpa [VLCtx.pushLam, v2ObsLiftPref, vLCtxToVCtx] using ihb hFr' (by simp; omega) rfl
  | @letE _ _ _ _ _ _ ty' val' _ _ _ _ hty hval _ iht ihv ihb =>
    subst hΔ; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvr
    have hL : CtxLift (vLCtxToVCtx ps).length 1 (⟨ps ++ rest⟩ : VLCtx).toVCtx
        (⟨v2ObsLiftPref 0 ps ++ (some fv, .vlam B) :: rest⟩ : VLCtx).toVCtx := by
      simpa [VLCtx.toVCtx, v2Obs_vLCtxToVCtx_append, vLCtxToVCtx] using
        v2Obs_ctxLift_liftPref ps (vLCtxToVCtx rest) B
    have hFr' : ∀ x ∈ (none, VLocalDecl.vlet ty' val') :: ps, x.1 ≠ some fv := fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => by rw [h]; intro hc; cases hc) (hFrP x)
    exact .letE (iht hFrP hbvr.1.1 rfl) (ihv hFrP hbvr.1.2 rfl)
      (hty.liftN hcl hL) (hval.liftN hcl hL)
      (by simpa [VLCtx.pushLet, v2ObsLiftPref, vLCtxToVCtx] using ihb hFr' (by simp; omega) rfl)
  | @lit _ l =>
    rw [VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) (v2Obs_trLit_wf lps.length l).2)]
    exact .lit
  | mdata _ ihe => exact .mdata (ihe hFrP hbvr hΔ)
  | proj _ hty hpr ihe =>
    subst hΔ
    have hL : CtxLift (vLCtxToVCtx ps).length 1 (⟨ps ++ rest⟩ : VLCtx).toVCtx
        (⟨v2ObsLiftPref 0 ps ++ (some fv, .vlam B) :: rest⟩ : VLCtx).toVCtx := by
      simpa [VLCtx.toVCtx, v2Obs_vLCtxToVCtx_append, vLCtxToVCtx] using
        v2Obs_ctxLift_liftPref ps (vLCtxToVCtx rest) B
    exact .proj (ihe hFrP hbvr rfl) (hty.liftN hcl hL) (trProj_liftN hcl hpr hL)

/-- **Mid-Context Multi-Binder Weakening (`v2Obs_trExprS_weakMid`)**:
inserts a telescope `(midFids, midVs)` between `Δbase` and `(topFids, topVs)`! -/
theorem v2Obs_trExprS_weakMid {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) :
    ∀ {Δbase : VLCtx} {midFids topFids : List LkName} {midVs topVs : List VExpr}
      {e : LkExpr} {e' : VExpr},
      midFids.length = midVs.length → topFids.length = topVs.length →
      (∀ f ∈ midFids, ∀ entry ∈ Δbase.entries, entry.1 ≠ some f) →
      (∀ f ∈ midFids, f ∉ topFids) →
      midFids.Nodup →
      e.structLooseBVarRange = 0 →
      TrExprS env lkenv lps (v2ObsPushLams Δbase topFids topVs) e e' →
      TrExprS env lkenv lps
        (v2ObsPushLams (v2ObsPushLams Δbase midFids midVs) topFids
          (topVs.mapIdx (fun j t => t.liftN midVs.length j)))
        e (e'.liftN midVs.length topVs.length) := by
  intro Δbase midFids; induction midFids generalizing Δbase with
  | nil =>
    intro topFids midVs topVs e e' hml _ _ _ _ _ htr
    cases midVs with
    | cons _ _ => simp at hml
    | nil =>
      have hMap : topVs.mapIdx (fun j t => t.liftN 0 j) = topVs := by
        apply List.ext_getElem (by simp)
        intro j hj _; simp [VExpr.liftN_zero]
      simp only [List.length_nil, v2ObsPushLams]
      rw [hMap, VExpr.liftN_zero]; exact htr
  | cons mf mfs ih =>
    intro topFids midVs topVs e e' hml htl hFrB hDisj hNd hbvr htr
    cases midVs with
    | nil => simp at hml
    | cons mv mvs =>
      rw [List.nodup_cons] at hNd
      let ps := (topFids.zip topVs).reverse.map fun p => (some p.1, VLocalDecl.vlam p.2)
      have hCtx0 : v2ObsPushLams Δbase topFids topVs = ⟨ps ++ Δbase.entries⟩ := by
        have hE := v2ObsPushLams_entries Δbase topFids topVs
        cases h : v2ObsPushLams Δbase topFids topVs
        simp only [VLCtx.mk.injEq]; rw [h] at hE; exact hE
      have hPsFr : ∀ entry ∈ ps, entry.1 ≠ some mf := by
        intro entry he
        obtain ⟨⟨f, d⟩, hmem, rfl⟩ := List.mem_map.mp he
        have hf : f ∈ topFids := (List.of_mem_zip (List.mem_reverse.mp hmem)).1
        intro hEq; injection hEq with hEq'
        exact hDisj mf List.mem_cons_self (hEq' ▸ hf)
      have hPsLen : (vLCtxToVCtx ps).length = topVs.length := by
        have go : ∀ (xs : List (LkName × VExpr)),
            (vLCtxToVCtx (xs.map fun p => (some p.1, VLocalDecl.vlam p.2))).length = xs.length := by
          intro xs; induction xs with | nil => rfl | cons _ _ ihx => simp [vLCtxToVCtx, ihx]
        rw [show ps = (topFids.zip topVs).reverse.map _ from rfl, go]
        simp [htl]
      have hLiftPs : v2ObsLiftPref 0 ps =
          ((topFids.zip (topVs.mapIdx (fun j t => t.liftN 1 j))).reverse.map
            fun p => (some p.1, VLocalDecl.vlam p.2)) := by
        have go : ∀ (fs : List LkName) (vs : List VExpr) (off : Nat),
            fs.length = vs.length →
            v2ObsLiftPref off ((fs.zip vs).reverse.map fun p => (some p.1, VLocalDecl.vlam p.2)) =
              ((fs.zip (vs.mapIdx fun j t => t.liftN 1 (off + j))).reverse.map
                fun p => (some p.1, VLocalDecl.vlam p.2)) := by
          intro fs; induction fs with
          | nil => intro vs _ h; cases vs <;> simp at h ⊢; rfl
          | cons f fs ihf =>
            intro vs off h; cases vs with
            | nil => simp at h
            | cons v vs =>
              have hLiftApp : ∀ (a b : List (Option LkName × VLocalDecl)) (k : Nat),
                  v2ObsLiftPref k (a ++ b) =
                    v2ObsLiftPref (k + (vLCtxToVCtx b).length) a ++ v2ObsLiftPref k b := by
                intro a; induction a with
                | nil => intro _ _; rfl
                | cons x xs iha =>
                  intro b k; rcases x with ⟨_, d⟩; cases d
                  · simp only [List.cons_append, v2ObsLiftPref, v2Obs_vLCtxToVCtx_append,
                      List.length_append, iha b k]
                    have hAdd : k + ((vLCtxToVCtx xs).length + (vLCtxToVCtx b).length) =
                        k + (vLCtxToVCtx b).length + (vLCtxToVCtx xs).length := by omega
                    rw [hAdd]
                  · simp only [List.cons_append, v2ObsLiftPref, v2Obs_vLCtxToVCtx_append,
                      List.length_append, iha b k]
                    have hAdd : k + ((vLCtxToVCtx xs).length + (vLCtxToVCtx b).length) =
                        k + (vLCtxToVCtx b).length + (vLCtxToVCtx xs).length := by omega
                    rw [hAdd]
              simp only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_cons,
                List.map_nil]
              rw [hLiftApp]
              simp only [v2ObsLiftPref, vLCtxToVCtx, List.length_cons, List.length_nil,
                Nat.add_zero]
              rw [ihf vs (off + 1) (by simpa using h)]
              have hMapIdx : (v :: vs).mapIdx (fun j t => t.liftN 1 (off + j)) =
                  v.liftN 1 off :: vs.mapIdx (fun j t => t.liftN 1 (off + 1 + j)) := by
                simp only [List.mapIdx_cons, Nat.add_zero]
                congr 1; apply List.ext_getElem (by simp)
                intro j hj _; simp only [List.getElem_mapIdx]; congr 1; omega
              rw [hMapIdx]
              simp only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_cons,
                List.map_nil]
        simpa [ps, List.map_reverse] using go topFids topVs 0 htl
      have hStep1 : TrExprS env lkenv lps
          (v2ObsPushLams (Δbase.pushLam (some mf) mv) topFids
            (topVs.mapIdx fun j t => t.liftN 1 j))
          e (e'.liftN 1 topVs.length) := by
        have h1 := v2Obs_trExprS_weakMid1 (B := mv) hcl (hFrB mf List.mem_cons_self) hPsFr
          (by omega) (hCtx0 ▸ htr)
        rw [hLiftPs, hPsLen] at h1
        have hEqCtx : (⟨((topFids.zip (topVs.mapIdx fun j t => t.liftN 1 j)).reverse.map
            fun p => (some p.1, VLocalDecl.vlam p.2)) ++ (some mf, .vlam mv) :: Δbase.entries⟩ :
            VLCtx) =
            v2ObsPushLams (Δbase.pushLam (some mf) mv) topFids
              (topVs.mapIdx fun j t => t.liftN 1 j) := by
          have hE := v2ObsPushLams_entries (Δbase.pushLam (some mf) mv) topFids
            (topVs.mapIdx fun j t => t.liftN 1 j)
          cases h : v2ObsPushLams (Δbase.pushLam (some mf) mv) topFids
            (topVs.mapIdx fun j t => t.liftN 1 j)
          simp only [VLCtx.mk.injEq]; rw [h] at hE; simpa [VLCtx.pushLam] using hE.symm
        exact hEqCtx ▸ h1
      have hStep2 := ih (Δbase := Δbase.pushLam (some mf) mv)
        (topVs := topVs.mapIdx fun j t => t.liftN 1 j)
        (by simpa using hml) (by simpa using htl)
        (fun f hf entry he => by
          rcases List.mem_cons.mp he with rfl | he'
          · intro hEq; injection hEq with hEq'; exact hNd.1 (hEq' ▸ hf)
          · exact hFrB f (List.mem_cons_of_mem _ hf) entry he')
        (fun f hf => hDisj f (List.mem_cons_of_mem _ hf)) hNd.2 hbvr hStep1
      have hMapComb : (topVs.mapIdx fun j t => t.liftN 1 j).mapIdx
          (fun j t => t.liftN mvs.length j) =
          topVs.mapIdx fun j t => t.liftN (mvs.length + 1) j := by
        apply List.ext_getElem (by simp)
        intro j hj _; simp only [List.getElem_mapIdx]
        rw [VExpr.liftN_liftN_same]; congr 1; omega
      have hLiftComb : (e'.liftN 1 topVs.length).liftN mvs.length
          (topVs.mapIdx fun j t => t.liftN 1 j).length =
          e'.liftN (mvs.length + 1) topVs.length := by
        simp only [List.length_mapIdx]
        rw [VExpr.liftN_liftN_same]; congr 1; omega
      rw [hMapComb, hLiftComb] at hStep2
      exact hStep2

/-! ## 4. Master Stage-5c `recTypeExpr` Constructive Translation Assembly -/

/-- **Master Stage-5c `recTypeExpr` Assembly (`v2Obs_recTypeExpr_tr`)**:
constructively proves `TrExprS (vd.addIndTypes env) lkenv4 lpsRec .empty rt5E (vd.recTypeExpr 0
vIt)` from the actual Pass 5a–5c `LkExpr`s (`parDomEs`, `idxDomEs`, `mty`, `cty2`, `minDomEs`,
`capp`, `rt1..rt5`)! -/
theorem v2Obs_recTypeExpr_tr {env : Spec.VEnv} {lkenv4 : LkEnv}
    {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool}
    {parFids idxFids minFids : List LkName} {mCFid majFid : LkName}
    {parDomEs idxDomEs minDomEs : List LkExpr} {elimU : LkLevel}
    (hNdLps : lps.Nodup)
    (hLpsRec : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm))
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hParLen : parFids.length = params.length) (hParDLen : parDomEs.length = params.length)
    (hIdxLen : idxFids.length = indices.length) (hIdxDLen : idxDomEs.length = indices.length)
    (hMinLen : minFids.length = vCtors.length) (hMinDLen : minDomEs.length = vCtors.length)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid]).Nodup)
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hMinTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
      ∀ j (_hjf : j < minFids.length) (hjd : j < minDomEs.length) (hjm : j < vd.minorTele.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δ2 (minFids.take j) (vd.minorTele.take j))
          (minDomEs[j]'hjd) (vd.minorTele[j]'hjm)) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let mtyE := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
      ((parFids ++ idxFids).map LkExpr.fvar)
    let cty1E := v2ObsMkPiPure [(majFid, mtyE)] (.sort elimU)
    let cty2E := v2ObsMkPiPure (idxFids.zip idxDomEs) cty1E
    let ca0E := v2Obs_lkMkAppN (.fvar mCFid) (idxFids.map LkExpr.fvar)
    let cappE := LkExpr.app ca0E (.fvar majFid)
    let rt1E := v2ObsMkPiPure [(majFid, mtyE)] cappE
    let rt2E := v2ObsMkPiPure (idxFids.zip idxDomEs) rt1E
    let rt3E := v2ObsMkPiPure (minFids.zip minDomEs) rt2E
    let rt4E := v2ObsMkPiPure [(mCFid, cty2E)] rt3E
    let rt5E := v2ObsMkPiPure (parFids.zip parDomEs) rt4E
    TrExprS (vd.addIndTypes env) lkenv4 lpsRec .empty rt5E (vd.recTypeExpr 0 vIt) := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let envInd := vd.addIndTypes env
  let paramsRec := params.map vd.shiftRec
  let idxsRec := indices.map vd.shiftRec
  let shiftedIdxs := indices.mapIdx (fun j idx => (vd.shiftRec idx).liftN (1 + vCtors.length) j)
  let mtyE := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
    ((parFids ++ idxFids).map LkExpr.fvar)
  let cty1E := v2ObsMkPiPure [(majFid, mtyE)] (.sort elimU)
  let cty2E := v2ObsMkPiPure (idxFids.zip idxDomEs) cty1E
  let ca0E := v2Obs_lkMkAppN (.fvar mCFid) (idxFids.map LkExpr.fvar)
  let cappE := LkExpr.app ca0E (.fvar majFid)
  have hIndLvls : lkLevelsToVLevels lpsRec (lps.map LkLevel.param) = some vd.indLvlsInRec := by
    rcases hLpsRec with ⟨hF, rfl, _⟩ | ⟨hT, uNm, hnin, rfl, _⟩
    · simpa [VInductDecl.indLvlsInRec, vd, v2Obs_singleVd, hF] using
        v2Obs_lkLevelsToVLevels_params hNdLps
    · have hBase := v2Obs_lkLevelsToVLevels_params hNdLps
      have hGo : ∀ (us : List LkLevel) (vs : List VLevel),
          lkLevelsToVLevels lps us = some vs →
          lkLevelsToVLevels (uNm :: lps) us =
            some (vs.map (VLevel.inst ((List.range lps.length).map fun i => .param (i + 1)))) := by
        intro us; induction us with
        | nil => intro vs h; cases h; rfl
        | cons u rest ih =>
          intro vs h; simp only [lkLevelsToVLevels] at h ⊢
          cases hu : lkLevelToVLevel lps u with
          | none => rw [hu] at h; cases h
          | some v0 =>
            rw [hu] at h; cases hr : lkLevelsToVLevels lps rest with
            | none => rw [hr] at h; cases h
            | some vs0 =>
              rw [hr] at h; cases h
              rw [v2Obs_lkLevelToVLevel_cons_fresh hnin hu, ih vs0 hr]; rfl
      have h1 := hGo (lps.map LkLevel.param) (VLevel.params lps.length) hBase
      have hEq : (VLevel.params lps.length).map
          (VLevel.inst ((List.range lps.length).map fun i => .param (i + 1))) =
          (VLevel.params lps.length).map (VLevel.shift 1) := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp only [VLevel.params, List.getElem_map, List.getElem_range]
        simp only [VLevel.inst, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by simpa [VLevel.params] using hi), VLevel.shift]
        rfl
      simpa [VInductDecl.indLvlsInRec, vd, v2Obs_singleVd, hT, hEq] using h1
  have hElimTr : lkLevelToVLevel lpsRec elimU = some vd.elimLevel := by
    rcases hLpsRec with ⟨hF, rfl, rfl⟩ | ⟨hT, uNm, _, rfl, rfl⟩
    · simp [VInductDecl.elimLevel, vd, v2Obs_singleVd, hF, lkLevelToVLevel]
    · simp [VInductDecl.elimLevel, vd, v2Obs_singleVd, hT, lkLevelToVLevel, lkLookupParamIdx]
  have hNd1 := List.nodup_append.mp hAllNd
  have hNd2 := List.nodup_append.mp hNd1.1
  have hNd3 := List.nodup_append.mp hNd2.1
  have hNd4 := List.nodup_append.mp hNd3.1
  have hParNd : parFids.Nodup := hNd4.1
  have hMinNd : minFids.Nodup := hNd3.2.1
  have hIdxNd : idxFids.Nodup := hNd2.2.1
  have hParIdxNd : (parFids ++ idxFids).Nodup := List.nodup_append.mpr ⟨hParNd, hIdxNd,
    fun x hx y hy hxy => hNd2.2.2 x (List.mem_append_left _ (List.mem_append_left _ hx)) y hy hxy⟩
  have hMidNd : (mCFid :: minFids).Nodup := List.nodup_cons.mpr ⟨
    fun hm => hNd3.2.2 mCFid (List.mem_append_right _ List.mem_cons_self) mCFid hm rfl, hMinNd⟩
  let Δ1 := v2ObsPushLams .empty parFids paramsRec
  have hMotiveTr : TrExprS envInd lkenv4 lpsRec Δ1 cty2E (vd.motiveBase vIt) := by
    have hMtyBase : TrExprS envInd lkenv4 lpsRec (v2ObsPushLams Δ1 idxFids idxsRec) mtyE
        (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length idxsRec.length ++ VExpr.bvars idxsRec.length 0)) := by
      have hPushEq : v2ObsPushLams Δ1 idxFids idxsRec =
          v2ObsPushLams .empty (parFids ++ idxFids) (paramsRec ++ idxsRec) := by
        dsimp only [Δ1]
        exact (v2ObsPushLams_append .empty (by simp [paramsRec, hParLen])).symm
      rw [hPushEq]
      refine v2Obs_trExprS_apps (by simp [idxsRec, hParLen, hIdxLen, VExpr.bvars_length])
        (.const hIndLvls) fun k h1 h2 => ?_
      rw [List.getElem_map]; apply TrExprS.fvar
      have hk' : k < (parFids ++ idxFids).length := by simpa using h1
      rw [v2ObsPushLams_lookupFVar_in (by simp [paramsRec, idxsRec, hParLen, hIdxLen])
        hParIdxNd hk']
      congr 1
      by_cases hkp : k < params.length
      · rw [List.getElem_append_left (by rw [VExpr.bvars_length]; exact hkp),
          v2Obs_bvars_getElem_tr params.length idxsRec.length k hkp]
        congr 1; simp [idxsRec, hParLen, hIdxLen]; omega
      · have hkj : k - params.length < idxsRec.length := by
          simp [idxsRec, hParLen, hIdxLen] at hk' ⊢; omega
        rw [List.getElem_append_right (by rw [VExpr.bvars_length]; omega)]
        simp only [VExpr.bvars_length]
        rw [v2Obs_bvars_getElem_tr idxsRec.length 0 (k - params.length) hkj]
        congr 1; simp [idxsRec, hParLen, hIdxLen]; omega
    have hCty1Tr : TrExprS envInd lkenv4 lpsRec (v2ObsPushLams Δ1 idxFids idxsRec) cty1E
        (.forallE (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length idxsRec.length ++ VExpr.bvars idxsRec.length 0))
          (.sort vd.elimLevel)) := by
      have h1 := v2Obs_trExprS_mkPiPure (Δ0 := v2ObsPushLams Δ1 idxFids idxsRec)
        (fids := [majFid]) (domEs := [mtyE])
        (domVs := [VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length idxsRec.length ++ VExpr.bvars idxsRec.length 0)])
        (bodyE := .sort elimU) (bodyV := .sort vd.elimLevel) rfl rfl
        (fun k hkf _ _ => by
          have hk0 : k = 0 := by simp at hkf; omega
          subst hk0; simpa [v2ObsPushLams] using hMtyBase)
        (.sort hElimTr)
      simpa [VExpr.foralls, cty1E] using h1
    exact v2Obs_trExprS_mkPiPure (by omega) (by simp [hIdxLen]; rfl)
      (fun j hjf hjd hji => (hIdxTr j hjf hjd hji).2) hCty1Tr
  let Δ2 := Δ1.pushLam (some mCFid) (vd.motiveBase vIt)
  let Δ3 := v2ObsPushLams Δ2 minFids vd.minorTele
  let Δ4 := v2ObsPushLams Δ3 idxFids shiftedIdxs
  let majorTy := VExpr.apps (.const vIt.name vd.indLvlsInRec)
    (VExpr.bvars params.length (indices.length + 1 + vCtors.length) ++ VExpr.bvars indices.length 0)
  let Δ5 := Δ4.pushLam (some majFid) majorTy
  have hMinTeleLen : vd.minorTele.length = vCtors.length := by
    simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, vd,
      v2Obs_singleVd, vIt]
  have hCappTr : TrExprS envInd lkenv4 lpsRec Δ5 cappE
      (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
        (VExpr.bvars indices.length 1 ++ [.bvar 0])) := by
    have hRetApp : VExpr.apps (.bvar (1 + indices.length + vCtors.length))
        (VExpr.bvars indices.length 1 ++ [.bvar 0]) =
        .app (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1)) (.bvar 0) := by
      simp [VExpr.apps]
    rw [hRetApp]
    have hMajLu : Δ5.lookupFVar majFid = some (.bvar 0) :=
      v2Obs_lookupFVar_pushLam_self Δ4 majFid majorTy
    have hMcLu2 : Δ2.lookupFVar mCFid = some (.bvar 0) :=
      v2Obs_lookupFVar_pushLam_self Δ1 mCFid (vd.motiveBase vIt)
    have hMcLu3 : Δ3.lookupFVar mCFid = some (.bvar vCtors.length) := by
      have h1 := v2ObsPushLams_lookupFVar_outer (Δ := Δ2) (fs := minFids) (ds := vd.minorTele)
        (by omega)
        (fun hm => hNd3.2.2 mCFid (List.mem_append_right _ List.mem_cons_self) mCFid hm rfl)
        hMcLu2
      simpa [Δ3, hMinLen] using h1
    have hMcLu4 : Δ4.lookupFVar mCFid = some (.bvar (vCtors.length + indices.length)) := by
      have h1 := v2ObsPushLams_lookupFVar_outer (Δ := Δ3) (fs := idxFids) (ds := shiftedIdxs)
        (by simp [shiftedIdxs, hIdxLen])
        (fun hm => hNd2.2.2 mCFid
          (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) mCFid hm rfl)
        hMcLu3
      simpa [Δ4, hIdxLen] using h1
    have hMcLu5 : Δ5.lookupFVar mCFid = some (.bvar (1 + indices.length + vCtors.length)) := by
      have hne : majFid ≠ mCFid := fun h => hNd1.2.2 mCFid
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self)))
        majFid List.mem_cons_self h.symm
      have h1 := v2Obs_lookupFVar_pushLam_ne (d := majorTy) hne hMcLu4
      rw [h1]; congr 2; omega
    refine .app (v2Obs_trExprS_apps (by simp [hIdxLen, VExpr.bvars_length]) (.fvar hMcLu5)
      fun j h1 h2 => ?_) (.fvar hMajLu)
    rw [List.getElem_map]; apply TrExprS.fvar
    have hj : j < idxFids.length := by simpa using h1
    have hLu4 := v2ObsPushLams_lookupFVar_in (Δ := Δ3) (fs := idxFids) (ds := shiftedIdxs)
      (by simp [shiftedIdxs, hIdxLen]) hIdxNd hj
    have hne : majFid ≠ idxFids[j]'hj := fun h =>
      hNd1.2.2 (idxFids[j]'hj) (List.mem_append_right _ (List.getElem_mem hj))
        majFid List.mem_cons_self h.symm
    have hLu5 := v2Obs_lookupFVar_pushLam_ne (d := majorTy) hne hLu4
    rw [hLu5, v2Obs_bvars_getElem_tr indices.length 1 j (by omega)]
    congr 2; omega
  have hMty4Tr : TrExprS envInd lkenv4 lpsRec Δ4 mtyE majorTy := by
    refine v2Obs_trExprS_apps (by simp [hParLen, hIdxLen, VExpr.bvars_length]) (.const hIndLvls)
      fun k h1 h2 => ?_
    rw [List.getElem_map]; apply TrExprS.fvar
    by_cases hkp : k < params.length
    · have hkf : k < parFids.length := by omega
      rw [List.getElem_append_left hkf]
      have hLu1 := v2ObsPushLams_lookupFVar_in (Δ := .empty) (fs := parFids) (ds := paramsRec)
        (by simp [paramsRec, hParLen]) hParNd hkf
      have hParNeMc : mCFid ≠ parFids[k]'hkf := fun h =>
        hNd4.2.2 (parFids[k]'hkf) (List.getElem_mem hkf) mCFid List.mem_cons_self h.symm
      have hLu2 := v2Obs_lookupFVar_pushLam_ne (d := vd.motiveBase vIt) hParNeMc hLu1
      have hParNotMin : parFids[k]'hkf ∉ minFids := fun hm =>
        hNd3.2.2 (parFids[k]'hkf) (List.mem_append_left _ (List.getElem_mem hkf)) _ hm rfl
      have hLu3 := v2ObsPushLams_lookupFVar_outer (Δ := Δ2) (fs := minFids) (ds := vd.minorTele)
        (by omega) hParNotMin hLu2
      have hParNotIdx : parFids[k]'hkf ∉ idxFids := fun hm =>
        hNd2.2.2 (parFids[k]'hkf) (List.mem_append_left _ (List.mem_append_left _
          (List.getElem_mem hkf))) _ hm rfl
      have hLu4 := v2ObsPushLams_lookupFVar_outer (Δ := Δ3) (fs := idxFids) (ds := shiftedIdxs)
        (by simp [shiftedIdxs, hIdxLen]) hParNotIdx hLu3
      rw [hLu4, List.getElem_append_left (by rw [VExpr.bvars_length]; exact hkp),
        v2Obs_bvars_getElem_tr params.length (indices.length + 1 + vCtors.length) k hkp]
      congr 2; omega
    · rw [List.getElem_append_right (by omega)]
      have hkj : k - parFids.length < idxFids.length := by simp [hParLen, hIdxLen] at h1; omega
      have hLu4 := v2ObsPushLams_lookupFVar_in (Δ := Δ3) (fs := idxFids) (ds := shiftedIdxs)
        (by simp [shiftedIdxs, hIdxLen]) hIdxNd hkj
      rw [hLu4, List.getElem_append_right (by rw [VExpr.bvars_length]; omega)]
      simp only [VExpr.bvars_length]
      rw [v2Obs_bvars_getElem_tr indices.length 0 (k - params.length)
        (by simp [hParLen, hIdxLen] at h1; omega)]
      congr 2; omega
  have hShIdxTr : ∀ j (hjf : j < idxFids.length) (hjd : j < idxDomEs.length)
      (hjs : j < shiftedIdxs.length),
      TrExprS envInd lkenv4 lpsRec
        (v2ObsPushLams Δ3 (idxFids.take j) (shiftedIdxs.take j))
        (idxDomEs[j]'hjd) (shiftedIdxs[j]'hjs) := by
    intro j hjf hjd hjs
    have hji : j < idxsRec.length := by simp [idxsRec, hIdxLen] at hjf ⊢; exact hjf
    obtain ⟨hbvr, htrJ⟩ := hIdxTr j hjf hjd hji
    have hMid := v2Obs_trExprS_weakMid hEnvIndCl (Δbase := Δ1)
      (midFids := mCFid :: minFids) (midVs := vd.motiveBase vIt :: vd.minorTele)
      (topFids := idxFids.take j) (topVs := idxsRec.take j)
      (by simp [hMinLen, hMinTeleLen]) (by simp [idxsRec, hIdxLen])
      (fun f hf entry he => by
        rw [v2ObsPushLams_entries] at he
        simp only [VLCtx.empty, List.append_nil, List.mem_map] at he
        obtain ⟨⟨pf, _⟩, hmem, rfl⟩ := he
        have hpf : pf ∈ parFids := (List.of_mem_zip (List.mem_reverse.mp hmem)).1
        intro hEq; injection hEq with hEq'; subst hEq'
        rcases List.mem_cons.mp hf with rfl | hmf
        · exact hNd4.2.2 pf hpf pf List.mem_cons_self rfl
        · exact hNd3.2.2 pf (List.mem_append_left _ hpf) pf hmf rfl)
      (fun f hf hm => by
        have hmi : f ∈ idxFids := List.mem_of_mem_take hm
        rcases List.mem_cons.mp hf with rfl | hmf
        · exact hNd2.2.2 f (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
            f hmi rfl
        · exact hNd2.2.2 f (List.mem_append_right _ hmf) f hmi rfl)
      hMidNd hbvr htrJ
    have hMidLenEq : (vd.motiveBase vIt :: vd.minorTele).length = 1 + vCtors.length := by
      simp [hMinTeleLen]; omega
    have hTakeEq : (idxsRec.take j).mapIdx (fun k t => t.liftN (1 + vCtors.length) k) =
        shiftedIdxs.take j := by
      apply List.ext_getElem (by simp [idxsRec, shiftedIdxs])
      intro k hk1 hk2
      simp only [idxsRec, shiftedIdxs, List.getElem_mapIdx, List.getElem_take, List.getElem_map]
    have hValEq : (idxsRec[j]'hji).liftN (1 + vCtors.length) (idxsRec.take j).length =
        shiftedIdxs[j]'hjs := by
      have hTL : (idxsRec.take j).length = j := List.length_take_of_le (Nat.le_of_lt hji)
      rw [hTL]; simp [idxsRec, shiftedIdxs]
    rw [hMidLenEq, hTakeEq, hValEq] at hMid
    simpa [Δ3, Δ2, v2ObsPushLams] using hMid
  have hRt1Tr : TrExprS envInd lkenv4 lpsRec Δ4
      (v2ObsMkPiPure [(majFid, mtyE)] cappE)
      (VExpr.foralls [majorTy] (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
        (VExpr.bvars indices.length 1 ++ [.bvar 0]))) :=
    v2Obs_trExprS_mkPiPure (fids := [majFid]) (domEs := [mtyE]) (domVs := [majorTy]) rfl rfl
      (fun k hkf _ _ => by
        have hk0 : k = 0 := by simp at hkf; omega
        subst hk0; simpa [v2ObsPushLams] using hMty4Tr)
      (by simpa [Δ5, v2ObsPushLams] using hCappTr)
  have hRt2Tr : TrExprS envInd lkenv4 lpsRec Δ3
      (v2ObsMkPiPure (idxFids.zip idxDomEs) (v2ObsMkPiPure [(majFid, mtyE)] cappE))
      (VExpr.foralls shiftedIdxs (VExpr.foralls [majorTy]
        (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1 ++ [.bvar 0])))) :=
    v2Obs_trExprS_mkPiPure (by omega) (by simp [shiftedIdxs, hIdxLen]) hShIdxTr hRt1Tr
  have hRt3Tr : TrExprS envInd lkenv4 lpsRec Δ2
      (v2ObsMkPiPure (minFids.zip minDomEs)
        (v2ObsMkPiPure (idxFids.zip idxDomEs) (v2ObsMkPiPure [(majFid, mtyE)] cappE)))
      (VExpr.foralls vd.minorTele (VExpr.foralls shiftedIdxs (VExpr.foralls [majorTy]
        (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1 ++ [.bvar 0]))))) :=
    v2Obs_trExprS_mkPiPure (by omega) (by omega) hMinTr hRt2Tr
  have hRt4Tr : TrExprS envInd lkenv4 lpsRec Δ1
      (v2ObsMkPiPure [(mCFid, cty2E)] (v2ObsMkPiPure (minFids.zip minDomEs)
        (v2ObsMkPiPure (idxFids.zip idxDomEs) (v2ObsMkPiPure [(majFid, mtyE)] cappE))))
      (VExpr.foralls [vd.motiveBase vIt] (VExpr.foralls vd.minorTele (VExpr.foralls shiftedIdxs
        (VExpr.foralls [majorTy] (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1 ++ [.bvar 0])))))) :=
    v2Obs_trExprS_mkPiPure (fids := [mCFid]) (domEs := [cty2E]) (domVs := [vd.motiveBase vIt])
      rfl rfl
      (fun k hkf _ _ => by
        have hk0 : k = 0 := by simp at hkf; omega
        subst hk0; simpa [v2ObsPushLams] using hMotiveTr)
      (by simpa [Δ2, v2ObsPushLams] using hRt3Tr)
  have hRt5Tr := v2Obs_trExprS_mkPiPure (Δ0 := .empty) (fids := parFids) (domEs := parDomEs)
    (domVs := paramsRec) (by omega) (by simp [paramsRec, hParLen]) hParTr hRt4Tr
  have hMotiveEq : vd.motiveTele = [vd.motiveBase vIt] := by
    simp [VInductDecl.motiveTele, vd, v2Obs_singleVd, VExpr.liftN_zero]
  have hRecEq : VExpr.foralls paramsRec (VExpr.foralls [vd.motiveBase vIt]
      (VExpr.foralls vd.minorTele (VExpr.foralls shiftedIdxs (VExpr.foralls [majorTy]
        (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1 ++ [.bvar 0])))))) =
      vd.recTypeExpr 0 vIt := by
    unfold VInductDecl.recTypeExpr
    have hM1 : vd.types.length = 1 := rfl
    have hN : vd.allCtors.length = vCtors.length := by
      simp [VInductDecl.allCtors, VInductDecl.allCtors.go, vd, v2Obs_singleVd, vIt]
    simp only [hMotiveEq, hM1, hN, Nat.sub_self, Nat.add_zero, v2Obs_foralls_append_tr]
    rfl
  exact hRecEq ▸ hRt5Tr

/-! ## 3. Exact Compiled `lk_lctx_mk_pi` (`v2ObsMkPiReal`), `v2ObsBiEq`, & `v2ObsIsPiSort` -/

/-- Structural equivalence up to `LkBinderInfo` on leading `.forallE` binders (matching real
compiled `lk_expr_infer_implicit`). -/
@[expose] def v2ObsBiEq : LkExpr → LkExpr → Prop
  | .forallE u1 d1 b1 _, .forallE u2 d2 b2 _ => u1 = u2 ∧ d1 = d2 ∧ v2ObsBiEq b1 b2
  | e1, e2 => e1 = e2

theorem v2Obs_biEq_refl : ∀ e : LkExpr, v2ObsBiEq e e
  | .forallE _ _ b _ => ⟨rfl, rfl, v2Obs_biEq_refl b⟩
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ _
  | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => rfl

/-- `TrExprS` is completely invariant under `v2ObsBiEq` (since `TrExprS.forallE` erases binder
info). -/
theorem v2Obs_trExprS_biEq {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e1 e2 : LkExpr} {e' : VExpr},
      v2ObsBiEq e1 e2 → TrExprS env lkenv lps Δ e1 e' → TrExprS env lkenv lps Δ e2 e'
  | _, .forallE _ _ _ _, .forallE _ _ _ _, _, ⟨_, hd, hb⟩, .forallE ht hbd =>
    hd ▸ .forallE ht (v2Obs_trExprS_biEq hb hbd)
  | _, .forallE _ _ _ _, .bvar _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .fvar _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .mvar _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .sort _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .const _ _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .app _ _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .lam _ _ _ _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .letE _ _ _ _ _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .lit _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .mdata _ _, _, h, _ => nomatch h
  | _, .forallE _ _ _ _, .proj _ _ _, _, h, _ => nomatch h
  | _, .bvar _, _, _, h, ht => h ▸ ht
  | _, .fvar _, _, _, h, ht => h ▸ ht
  | _, .mvar _, _, _, h, ht => h ▸ ht
  | _, .sort _, _, _, h, ht => h ▸ ht
  | _, .const _ _, _, _, h, ht => h ▸ ht
  | _, .app _ _, _, _, h, ht => h ▸ ht
  | _, .lam _ _ _ _, _, _, h, ht => h ▸ ht
  | _, .letE _ _ _ _ _, _, _, h, ht => h ▸ ht
  | _, .lit _, _, _, h, ht => h ▸ ht
  | _, .mdata _ _, _, _, h, ht => h ▸ ht
  | _, .proj _ _ _, _, _, h, ht => h ▸ ht

/-- Exact loop step of real compiled `lk_lctx_mk_pi(rt, lctx, n, fvs, body, 0)`: for `k` down to
`0`, abstracts `decls[k].dom` over `fids.take k` and wraps `.forallE decls[k].un aty cur
decls[k].bi`. -/
@[expose] def v2ObsMkPiLoopPure (fids : List LkName)
    (decls : List (LkName × LkExpr × LkBinderInfo)) : Nat → LkExpr → LkExpr
  | 0, cur => cur
  | k + 1, cur =>
    let d := decls.getD k (.anonymous, .sort .zero, .default)
    let aty := d.2.1.abstractPure 0 ((fids.take k).map LkExpr.fvar)
    v2ObsMkPiLoopPure fids decls k (.forallE d.1 aty cur d.2.2)

/-- Exact pure functional model of real compiled `lk_lctx_mk_pi(rt, lctx, n, fvs, body, 0)`! -/
@[expose] def v2ObsMkPiReal (fids : List LkName)
    (decls : List (LkName × LkExpr × LkBinderInfo)) (body : LkExpr) : LkExpr :=
  v2ObsMkPiLoopPure fids decls fids.length (body.abstractPure 0 (fids.map LkExpr.fvar))

end

private theorem v2Obs_vLCtxToVCtx_swapMany (ps rest : List (Option LkName × VLocalDecl))
    (fids : List LkName) (domVs : List VExpr) (hlen : fids.length = domVs.length) :
    vLCtxToVCtx (ps ++ ((fids.zip domVs).reverse.map fun p => (some p.1, .vlam p.2)) ++ rest) =
      vLCtxToVCtx (ps ++ (domVs.reverse.map fun d => (none, .vlam d)) ++ rest) := by
  simp only [v2Obs_vLCtxToVCtx_append]
  congr 1; congr 1
  have hgo : ∀ (xs : List LkName) (ys : List VExpr), xs.length = ys.length →
      vLCtxToVCtx ((xs.zip ys).reverse.map fun p => (some p.1, .vlam p.2)) =
        vLCtxToVCtx (ys.reverse.map fun d => (none, .vlam d)) := by
    intro xs; induction xs with
    | nil => intro ys h; cases ys; rfl; simp at h
    | cons x xs ih =>
      intro ys h; cases ys with
      | nil => simp at h
      | cons y ys =>
        simp only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_cons,
          List.map_nil, v2Obs_vLCtxToVCtx_append, vLCtxToVCtx]
        rw [ih ys (by simpa using h)]
  exact hgo fids domVs hlen

private theorem v2Obs_lookupBVar_swapMany (ps rest : List (Option LkName × VLocalDecl))
    (fids : List LkName) (domVs : List VExpr) (hlen : fids.length = domVs.length) (i : Nat) :
    vLCtxLookupBVar (ps ++ ((fids.zip domVs).reverse.map fun p => (some p.1, .vlam p.2)) ++ rest) i
      = vLCtxLookupBVar (ps ++ (domVs.reverse.map fun d => (none, .vlam d)) ++ rest) i := by
  induction fids generalizing ps rest domVs i with
  | nil => cases domVs; rfl; simp at hlen
  | cons f fs ih =>
    cases domVs with
    | nil => simp at hlen
    | cons d ds =>
      simp only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
      have h2 := v2Obs_lookupBVar_swapName (ps ++ (ds.reverse.map fun x => (none, .vlam x)))
        rest f d i
      have hswap := ih (ps := ps) (rest := (some f, .vlam d) :: rest) (domVs := ds)
        (by simpa using hlen) (i := i)
      simp only [List.append_assoc] at hswap h2 ⊢
      exact hswap.trans h2

private theorem v2Obs_lkAbstractScan_none_of_not_mem (off n : Nat) (id : LkName) :
    ∀ (fs : List LkName) (i : Nat), id ∉ fs →
      lkAbstractScan off n (.fvar id) (fs.map LkExpr.fvar) i = none
  | [], _, _ => rfl
  | f :: fs, i, hni => by
    have hne : (id == f) = false :=
      beq_eq_false_iff_ne.mpr fun h => hni (h ▸ List.mem_cons_self)
    simp only [List.map_cons, lkAbstractScan,
      v2Obs_lkAbstractScan_none_of_not_mem off n id fs (i + 1)
        (fun h => hni (List.mem_cons_of_mem _ h)), hne, Bool.false_eq_true, ↓reduceIte]

private theorem v2Obs_lkAbstractScan_mem (off n : Nat) (id : LkName) :
    ∀ (fs : List LkName) (i : Nat), id ∈ fs →
      ∃ j, j < fs.length ∧ fs[j]? = some id ∧
        (∀ k, j < k → k < fs.length → fs[k]? ≠ some id) ∧
        lkAbstractScan off n (.fvar id) (fs.map LkExpr.fvar) i = some (off + n - (i + j) - 1)
  | [], _, h => nomatch h
  | f :: fs, i, h => by
    by_cases htl : id ∈ fs
    · obtain ⟨j, hj, hget, hmax, hsc⟩ := v2Obs_lkAbstractScan_mem off n id fs (i + 1) htl
      refine ⟨j + 1, Nat.succ_lt_succ hj, by simpa using hget, fun k hk1 hk2 => ?_, ?_⟩
      · cases k with
        | zero => omega
        | succ k' => exact hmax k' (by omega) (by simpa using hk2)
      · simp only [List.map_cons, lkAbstractScan, hsc]
        congr 2; omega
    · have hfEq : f = id := (List.mem_cons.mp h).resolve_right htl |>.symm
      subst hfEq
      refine ⟨0, Nat.zero_lt_succ _, rfl, fun k hk1 hk2 heq => ?_, ?_⟩
      · cases k with
        | zero => omega
        | succ k' =>
          have hk' : k' < fs.length := by simpa using hk2
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hk', Option.some.injEq] at heq
          exact htl (heq ▸ List.getElem_mem hk')
      · simp only [List.map_cons, lkAbstractScan,
          v2Obs_lkAbstractScan_none_of_not_mem off n f fs (i + 1) htl, beq_self_eq_true,
          ↓reduceIte, Nat.add_zero]

private theorem v2Obs_lookupFVar_swapMany_ne (ps rest : List (Option LkName × VLocalDecl))
    (fids : List LkName) (domVs : List VExpr) (hlen : fids.length = domVs.length)
    (id : LkName) (hni : id ∉ fids) :
    vLCtxLookupFVar (ps ++ ((fids.zip domVs).reverse.map fun p => (some p.1, .vlam p.2)) ++ rest)
      id = vLCtxLookupFVar (ps ++ (domVs.reverse.map fun d => (none, .vlam d)) ++ rest) id := by
  induction fids generalizing ps domVs rest with
  | nil => cases domVs; rfl; simp at hlen
  | cons f fs ih =>
    cases domVs with
    | nil => simp at hlen
    | cons d ds =>
      have hne : id ≠ f := fun h => hni (h ▸ List.mem_cons_self)
      have hni' : id ∉ fs := fun h => hni (List.mem_cons_of_mem _ h)
      simp only [List.zip_cons_cons, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
      have h1 := ih (rest := (some f, .vlam d) :: rest) (ps := ps) (domVs := ds)
        (by simpa using hlen) hni'
      have h2 := v2Obs_lookupFVar_swapName_ne (ps ++ (ds.reverse.map fun x => (none, .vlam x)))
        rest f id d hne
      simp only [List.append_assoc] at h1 h2 ⊢
      exact h1.trans h2

private theorem v2Obs_lookupFVar_eq_lookupBVar_many (ps rest : List (Option LkName × VLocalDecl))
    (fids : List LkName) (domVs : List VExpr) (hlen : fids.length = domVs.length)
    (id : LkName) (j : Nat) (hj : j < fids.length) (hget : fids[j]? = some id)
    (hmax : ∀ k, j < k → k < fids.length → fids[k]? ≠ some id)
    (hFr : ∀ e ∈ ps, ∀ f ∈ fids, e.1 ≠ some f) :
    vLCtxLookupFVar (ps ++ ((fids.zip domVs).reverse.map fun p => (some p.1, .vlam p.2)) ++ rest)
      id = vLCtxLookupBVar (ps ++ (domVs.reverse.map fun d => (none, .vlam d)) ++ rest)
        (ps.length + fids.length - j - 1) := by
  let named : List (Option LkName × VLocalDecl) :=
    (fids.zip domVs).reverse.map fun p => (some p.1, VLocalDecl.vlam p.2)
  let anon : List (Option LkName × VLocalDecl) :=
    domVs.reverse.map fun d => (none, VLocalDecl.vlam d)
  have hSplitN : named =
      (((fids.drop (j + 1)).zip (domVs.drop (j + 1))).reverse.map fun p => (some p.1, .vlam p.2)) ++
      (some id, .vlam (domVs[j]'(by omega))) ::
      (((fids.take j).zip (domVs.take j)).reverse.map fun p => (some p.1, .vlam p.2)) := by
    have hfEq : fids = fids.take j ++ id :: fids.drop (j + 1) := by
      have hid : fids[j]'hj = id := by
        rw [List.getElem?_eq_getElem hj] at hget; exact Option.some.inj hget
      exact (List.take_append_drop j fids).symm.trans
        (congrArg (fids.take j ++ ·) (hid ▸ List.drop_eq_getElem_cons hj))
    have hdEq : domVs = domVs.take j ++ (domVs[j]'(by omega)) :: domVs.drop (j + 1) :=
      (List.take_append_drop j domVs).symm.trans
        (congrArg (domVs.take j ++ ·) (List.drop_eq_getElem_cons (by omega)))
    have h1 : fids.zip domVs =
        (fids.take j).zip (domVs.take j) ++
        (id, domVs[j]'(by omega)) :: (fids.drop (j + 1)).zip (domVs.drop (j + 1)) := by
      have h0 : fids.zip domVs =
          (fids.take j ++ id :: fids.drop (j + 1)).zip
            (domVs.take j ++ (domVs[j]'(by omega)) :: domVs.drop (j + 1)) := by
        rw [← hfEq, ← hdEq]
      rw [h0, List.zip_append (by simp; omega), List.zip_cons_cons]
    show (fids.zip domVs).reverse.map (fun p => (some p.1, VLocalDecl.vlam p.2)) = _
    rw [h1, List.reverse_append, List.reverse_cons, List.append_assoc, List.map_append,
      List.singleton_append, List.map_cons]
  have hSplitA : anon =
      ((domVs.drop (j + 1)).reverse.map fun d => (none, .vlam d)) ++
      (none, .vlam (domVs[j]'(by omega))) ::
      ((domVs.take j).reverse.map fun d => (none, .vlam d)) := by
    have hdEq : domVs = domVs.take j ++ (domVs[j]'(by omega)) :: domVs.drop (j + 1) :=
      (List.take_append_drop j domVs).symm.trans
        (congrArg (domVs.take j ++ ·) (List.drop_eq_getElem_cons (by omega)))
    show domVs.reverse.map (fun d => (none, VLocalDecl.vlam d)) = _
    have h0 : domVs.reverse =
        (domVs.take j ++ (domVs[j]'(by omega)) :: domVs.drop (j + 1)).reverse :=
      congrArg List.reverse hdEq
    rw [h0, List.reverse_append, List.reverse_cons, List.append_assoc, List.map_append,
      List.singleton_append, List.map_cons]
  change vLCtxLookupFVar (ps ++ named ++ rest) id =
    vLCtxLookupBVar (ps ++ anon ++ rest) (ps.length + fids.length - j - 1)
  rw [hSplitN, hSplitA]
  have hFrDrop : ∀ e ∈ ps ++ (((fids.drop (j + 1)).zip (domVs.drop (j + 1))).reverse.map
      fun p => (some p.1, VLocalDecl.vlam p.2)), e.1 ≠ some id := by
    intro e he
    rcases List.mem_append.mp he with hp | hd
    · exact hFr e hp id (by rw [List.getElem?_eq_getElem hj] at hget
                            exact Option.some.inj hget ▸ List.getElem_mem hj)
    · rcases List.mem_map.mp hd with ⟨⟨fk, _⟩, hmem, rfl⟩
      have hfk : fk ∈ fids.drop (j + 1) := (List.of_mem_zip (List.mem_reverse.mp hmem)).1
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hfk
      rw [List.getElem_drop]
      intro hEq; injection hEq with hEq'; dsimp only at hEq'
      exact hmax (j + 1 + r) (by omega) (by simp at hr; omega)
        (by rw [List.getElem?_eq_getElem (by simp at hr; omega), hEq'])
  have h1 := v2Obs_lookupFVar_eq_lookupBVar_at
    (ps ++ (((fids.drop (j + 1)).zip (domVs.drop (j + 1))).reverse.map
      fun p => (some p.1, VLocalDecl.vlam p.2)))
    ((((fids.take j).zip (domVs.take j)).reverse.map
      fun p => (some p.1, VLocalDecl.vlam p.2)) ++ rest) id (domVs[j]'(by omega)) hFrDrop
  have hLenEq : (ps ++ (((fids.drop (j + 1)).zip (domVs.drop (j + 1))).reverse.map
      fun p => (some p.1, VLocalDecl.vlam p.2))).length = ps.length + fids.length - j - 1 := by
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_zip,
      List.length_drop, hlen]
    omega
  rw [hLenEq] at h1
  have h2 := v2Obs_lookupBVar_swapMany ps
    ((none, VLocalDecl.vlam (domVs[j]'(by omega))) ::
      (((fids.take j).zip (domVs.take j)).reverse.map
        fun p => (some p.1, VLocalDecl.vlam p.2)) ++ rest)
    (fids.drop (j + 1)) (domVs.drop (j + 1)) (by simp [hlen]) (ps.length + fids.length - j - 1)
  have h3 := v2Obs_lookupBVar_swapMany
    (ps ++ ((domVs.drop (j + 1)).reverse.map fun d => (none, VLocalDecl.vlam d)) ++
      [(none, VLocalDecl.vlam (domVs[j]'(by omega)))])
    rest (fids.take j) (domVs.take j) (by simp [hlen]) (ps.length + fids.length - j - 1)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 h3 ⊢
  exact (h1.trans h2).trans h3

public section

/-- **Multi-FVar `abstractPure` Soundness (`v2Obs_trExprS_abstractN`)**:
simultaneously abstracts `fids.map LkExpr.fvar` at offset `ps.length`, replacing named `.vlam`
binders `fids` with anonymous `.vlam` binders across ALL `TrExprS` constructors! -/
theorem v2Obs_trExprS_abstractN {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {fids : List LkName} {domVs : List VExpr} (hlen : fids.length = domVs.length) :
    ∀ {ps rest : List (Option LkName × VLocalDecl)} {e : LkExpr} {v : VExpr},
      (∀ entry ∈ ps, ∀ f ∈ fids, entry.1 ≠ some f) →
      TrExprS env lkenv lps
        ⟨ps ++ ((fids.zip domVs).reverse.map fun p => (some p.1, .vlam p.2)) ++ rest⟩ e v →
      TrExprS env lkenv lps
        ⟨ps ++ (domVs.reverse.map fun d => (none, .vlam d)) ++ rest⟩
        (e.abstractPure ps.length (fids.map LkExpr.fvar)) v := by
  intro ps rest e v hFr htr
  by_cases hEmpty : fids = []
  · subst hEmpty; cases domVs
    · rw [List.map_nil]; unfold LkExpr.abstractPure; simp only [List.isEmpty_nil, ↓reduceIte]
      exact htr
    · simp at hlen
  have hne : (fids.map LkExpr.fvar).isEmpty = false := by
    cases fids with | nil => exact absurd rfl hEmpty | cons _ _ => rfl
  generalize hΔ : (⟨ps ++ ((fids.zip domVs).reverse.map fun p => (some p.1, .vlam p.2)) ++ rest⟩ :
      VLCtx) = Δ at htr
  induction htr generalizing ps with
  | @bvar _ i e' hlu =>
    subst hΔ
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]
    exact .bvar (by
      rw [VLCtx.lookupBVar, ← v2Obs_lookupBVar_swapMany ps rest fids domVs hlen i]; exact hlu)
  | @fvar _ id e' hlu =>
    subst hΔ
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte, List.length_map]
    by_cases hmem : id ∈ fids
    · obtain ⟨j, hj, hget, hmax, hsc⟩ :=
        v2Obs_lkAbstractScan_mem ps.length fids.length id fids 0 hmem
      simp only [Nat.zero_add] at hsc
      rw [hsc]
      have hEq := v2Obs_lookupFVar_eq_lookupBVar_many ps rest fids domVs hlen id j hj hget hmax hFr
      exact .bvar (by rw [VLCtx.lookupBVar, ← hEq]; exact hlu)
    · rw [v2Obs_lkAbstractScan_none_of_not_mem ps.length fids.length id fids 0 hmem]
      exact .fvar (by
        rw [VLCtx.lookupFVar, ← v2Obs_lookupFVar_swapMany_ne ps rest fids domVs hlen id hmem]
        exact hlu)
  | sort hu =>
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]; exact .sort hu
  | const hus =>
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]; exact .const hus
  | app _ _ ihf iha =>
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]
    exact .app (ihf hFr hΔ) (iha hFr hΔ)
  | @lam _ _ _ _ _ ty' _ _ _ iht ihb =>
    subst hΔ
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]
    refine .lam (iht hFr rfl) ?_
    have hFr' : ∀ entry ∈ (none, VLocalDecl.vlam ty') :: ps, ∀ f ∈ fids, entry.1 ≠ some f :=
      fun e he f hf => (List.mem_cons.mp he).elim (fun h => by rw [h]; intro hc; cases hc)
        (fun h => hFr e h f hf)
    simpa [VLCtx.pushLam] using ihb hFr' rfl
  | @forallE _ _ _ _ _ ty' _ _ _ iht ihb =>
    subst hΔ
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]
    refine .forallE (iht hFr rfl) ?_
    have hFr' : ∀ entry ∈ (none, VLocalDecl.vlam ty') :: ps, ∀ f ∈ fids, entry.1 ≠ some f :=
      fun e he f hf => (List.mem_cons.mp he).elim (fun h => by rw [h]; intro hc; cases hc)
        (fun h => hFr e h f hf)
    simpa [VLCtx.pushLam] using ihb hFr' rfl
  | @letE _ _ _ _ _ _ ty' val' _ _ _ _ hty hval _ iht ihv ihb =>
    subst hΔ
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]
    have hCtxEq := v2Obs_vLCtxToVCtx_swapMany ps rest fids domVs hlen
    have hFr' : ∀ entry ∈ (none, VLocalDecl.vlet ty' val') :: ps, ∀ f ∈ fids, entry.1 ≠ some f :=
      fun e he f hf => (List.mem_cons.mp he).elim (fun h => by rw [h]; intro hc; cases hc)
        (fun h => hFr e h f hf)
    exact .letE (iht hFr rfl) (ihv hFr rfl) (by rw [VLCtx.toVCtx, ← hCtxEq]; exact hty)
      (by rw [VLCtx.toVCtx, ← hCtxEq]; exact hval) (by simpa [VLCtx.pushLet] using ihb hFr' rfl)
  | lit =>
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]; exact .lit
  | mdata _ ihe =>
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]; exact .mdata (ihe hFr hΔ)
  | proj _ hty hpr ihe =>
    subst hΔ
    simp only [LkExpr.abstractPure, hne, Bool.false_eq_true, ↓reduceIte]
    have hCtxEq := v2Obs_vLCtxToVCtx_swapMany ps rest fids domVs hlen
    exact .proj (ihe hFr rfl) (by rw [VLCtx.toVCtx, ← hCtxEq]; exact hty)
      (by rw [VLCtx.toVCtx, ← hCtxEq]; exact hpr)

/-- **Multi-Binder Real Compiled `lk_lctx_mk_pi` Soundness (`v2Obs_trExprS_mkPiReal`)**:
lifts `TrExprS` of every binder domain + body into `VExpr.foralls domVs bodyV` for the EXACT
compiled `v2ObsMkPiReal fids decls bodyE` output (arbitrary binder names & binder info, with
domains abstracted over preceding fvars)! -/
theorem v2Obs_trExprS_mkPiReal {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ0 : VLCtx} {fids : List LkName} {decls : List (LkName × LkExpr × LkBinderInfo)}
    {domVs : List VExpr} {bodyE : LkExpr} {bodyV : VExpr}
    (h1 : fids.length = decls.length) (h2 : fids.length = domVs.length)
    (hDoms : ∀ k (_hkf : k < fids.length) (hkd : k < decls.length) (hkv : k < domVs.length),
      TrExprS env lkenv lps (v2ObsPushLams Δ0 (fids.take k) (domVs.take k))
        (decls[k]'hkd).2.1 (domVs[k]'hkv))
    (hBody : TrExprS env lkenv lps (v2ObsPushLams Δ0 fids domVs) bodyE bodyV) :
    TrExprS env lkenv lps Δ0 (v2ObsMkPiReal fids decls bodyE) (VExpr.foralls domVs bodyV) := by
  have hLoop : ∀ (k : Nat) (hk : k ≤ fids.length) (curE : LkExpr),
      TrExprS env lkenv lps
        ⟨((domVs.take k).reverse.map fun d => (none, .vlam d)) ++ Δ0.entries⟩
        curE (VExpr.foralls (domVs.drop k) bodyV) →
      TrExprS env lkenv lps Δ0 (v2ObsMkPiLoopPure fids decls k curE)
        (VExpr.foralls domVs bodyV) := by
    intro k; induction k with
    | zero =>
      intro _ curE hcur
      simpa [v2ObsMkPiLoopPure] using hcur
    | succ k ih =>
      intro hk curE hcur
      have hkf : k < fids.length := Nat.lt_of_succ_le hk
      have hkd : k < decls.length := by omega
      have hkv : k < domVs.length := by omega
      have hdGet : decls.getD k (.anonymous, .sort .zero, .default) = decls[k]'hkd := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkd]
      have hDom0 := hDoms k hkf hkd hkv
      have hDomAbs : TrExprS env lkenv lps
          ⟨((domVs.take k).reverse.map fun d => (none, .vlam d)) ++ Δ0.entries⟩
          ((decls[k]'hkd).2.1.abstractPure 0 ((fids.take k).map LkExpr.fvar)) (domVs[k]'hkv) := by
        have hEq : v2ObsPushLams Δ0 (fids.take k) (domVs.take k) =
            ⟨[] ++ (((fids.take k).zip (domVs.take k)).reverse.map
              fun p => (some p.1, .vlam p.2)) ++ Δ0.entries⟩ := by
          cases hP : v2ObsPushLams Δ0 (fids.take k) (domVs.take k)
          have he := v2ObsPushLams_entries Δ0 (fids.take k) (domVs.take k)
          rw [hP] at he; dsimp only at he; rw [he, List.nil_append]
        rw [hEq] at hDom0
        have hAbs := v2Obs_trExprS_abstractN (ps := []) (rest := Δ0.entries)
          (fids := fids.take k) (domVs := domVs.take k) (by simp [h2])
          (fun _ h => nomatch h) hDom0
        simpa only [List.nil_append, List.length_nil] using hAbs
      have hTakeSucc : (domVs.take (k + 1)).reverse = (domVs[k]'hkv) :: (domVs.take k).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem hkv, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hDropSucc : VExpr.foralls (domVs.drop k) bodyV =
          .forallE (domVs[k]'hkv) (VExpr.foralls (domVs.drop (k + 1)) bodyV) := by
        rw [List.drop_eq_getElem_cons hkv]; rfl
      rw [hTakeSucc, List.map_cons, List.cons_append] at hcur
      have hPi : TrExprS env lkenv lps
          ⟨((domVs.take k).reverse.map fun d => (none, .vlam d)) ++ Δ0.entries⟩
          (.forallE (decls[k]'hkd).1 ((decls[k]'hkd).2.1.abstractPure 0
            ((fids.take k).map LkExpr.fvar)) curE (decls[k]'hkd).2.2)
          (VExpr.foralls (domVs.drop k) bodyV) := by
        rw [hDropSucc]; exact .forallE hDomAbs hcur
      dsimp only [v2ObsMkPiLoopPure]; rw [hdGet]
      exact ih (Nat.le_of_succ_le hk) _ hPi
  have hBodyAbs : TrExprS env lkenv lps
      ⟨((domVs.take fids.length).reverse.map fun d => (none, .vlam d)) ++ Δ0.entries⟩
      (bodyE.abstractPure 0 (fids.map LkExpr.fvar))
      (VExpr.foralls (domVs.drop fids.length) bodyV) := by
    rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
    have hEq : v2ObsPushLams Δ0 fids domVs =
        ⟨[] ++ ((fids.zip domVs).reverse.map fun p => (some p.1, .vlam p.2)) ++ Δ0.entries⟩ := by
      cases hP : v2ObsPushLams Δ0 fids domVs
      have he := v2ObsPushLams_entries Δ0 fids domVs
      rw [hP] at he; dsimp only at he; rw [he, List.nil_append]
    rw [hEq] at hBody
    have hAbs := v2Obs_trExprS_abstractN (ps := []) (rest := Δ0.entries)
      (fids := fids) (domVs := domVs) h2 (fun _ h => nomatch h) hBody
    simpa only [List.nil_append, List.length_nil, VExpr.foralls, List.foldr_nil] using hAbs
  exact hLoop fids.length (Nat.le_refl _) _ hBodyAbs

/-- **Master Stage-5c Recursor Type Translation (`v2Obs_recTypeExpr_tr_real`)** for real compiled
`lk_lctx_mk_pi` (`v2ObsMkPiReal`) with arbitrary binder names & binder info! -/
theorem v2Obs_recTypeExpr_tr_real {env : Spec.VEnv} {lkenv4 : LkEnv}
    {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {parFids idxFids minFids : List LkName} {mCFid majFid : LkName}
    {parDomEs idxDomEs minDomEs : List LkExpr} {elimU : LkLevel}
    {dCty1 dCty2 dRt1 dRt2 dRt3 dRt4 dRt5 : List (LkName × LkExpr × LkBinderInfo)}
    (hNdLps : lps.Nodup)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hLpsRec : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm))
    (hParLen : parFids.length = params.length) (hParDLen : parDomEs.length = params.length)
    (hIdxLen : idxFids.length = indices.length) (hIdxDLen : idxDomEs.length = indices.length)
    (hMinLen : minFids.length = vCtors.length) (hMinDLen : minDomEs.length = vCtors.length)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ idxFids ++ [majFid]).Nodup)
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hMinTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
      ∀ j (_hjf : j < minFids.length) (hjd : j < minDomEs.length) (hjm : j < vd.minorTele.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δ2 (minFids.take j) (vd.minorTele.take j))
          (minDomEs[j]'hjd) (vd.minorTele[j]'hjm))
    (hD1 : dCty1.length = 1 ∧ ∀ h0 : 0 < dCty1.length, (dCty1[0]'h0).2.1 =
      v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar))
    (hD2 : dCty2.length = idxDomEs.length ∧
      ∀ k (hk : k < dCty2.length) (hkd : k < idxDomEs.length),
        (dCty2[k]'hk).2.1 = idxDomEs[k]'hkd)
    (hDR1 : dRt1.length = 1 ∧ ∀ h0 : 0 < dRt1.length, (dRt1[0]'h0).2.1 =
      v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar))
    (hDR2 : dRt2.length = idxDomEs.length ∧
      ∀ k (hk : k < dRt2.length) (hkd : k < idxDomEs.length),
        (dRt2[k]'hk).2.1 = idxDomEs[k]'hkd)
    (hDR3 : dRt3.length = minDomEs.length ∧
      ∀ k (hk : k < dRt3.length) (hkd : k < minDomEs.length),
        (dRt3[k]'hk).2.1 = minDomEs[k]'hkd)
    (hDR4 : dRt4.length = 1 ∧ ∀ h0 : 0 < dRt4.length, (dRt4[0]'h0).2.1 =
      v2ObsMkPiReal idxFids dCty2 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU)))
    (hDR5 : dRt5.length = parDomEs.length ∧
      ∀ k (hk : k < dRt5.length) (hkd : k < parDomEs.length),
        (dRt5[k]'hk).2.1 = parDomEs[k]'hkd) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let ca0E := v2Obs_lkMkAppN (.fvar mCFid) (idxFids.map LkExpr.fvar)
    let cappE := LkExpr.app ca0E (.fvar majFid)
    let rt1E := v2ObsMkPiReal [majFid] dRt1 cappE
    let rt2E := v2ObsMkPiReal idxFids dRt2 rt1E
    let rt3E := v2ObsMkPiReal minFids dRt3 rt2E
    let rt4E := v2ObsMkPiReal [mCFid] dRt4 rt3E
    let rt5E := v2ObsMkPiReal parFids dRt5 rt4E
    TrExprS (vd.addIndTypes env) lkenv4 lpsRec .empty rt5E (vd.recTypeExpr 0 vIt) := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let envInd := vd.addIndTypes env
  let paramsRec := params.map vd.shiftRec
  let idxsRec := indices.map vd.shiftRec
  let shiftedIdxs := indices.mapIdx (fun j idx => (vd.shiftRec idx).liftN (1 + vCtors.length) j)
  let mtyE := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
    ((parFids ++ idxFids).map LkExpr.fvar)
  let cty1E := v2ObsMkPiReal [majFid] dCty1 (.sort elimU)
  let cty2E := v2ObsMkPiReal idxFids dCty2 cty1E
  let ca0E := v2Obs_lkMkAppN (.fvar mCFid) (idxFids.map LkExpr.fvar)
  let cappE := LkExpr.app ca0E (.fvar majFid)
  have hIndLvls : lkLevelsToVLevels lpsRec (lps.map LkLevel.param) = some vd.indLvlsInRec := by
    rcases hLpsRec with ⟨hF, rfl, _⟩ | ⟨hT, uNm, hnin, rfl, _⟩
    · simpa [VInductDecl.indLvlsInRec, vd, v2Obs_singleVd, hF] using
        v2Obs_lkLevelsToVLevels_params hNdLps
    · have hBase := v2Obs_lkLevelsToVLevels_params hNdLps
      have hGo : ∀ (us : List LkLevel) (vs : List VLevel),
          lkLevelsToVLevels lps us = some vs →
          lkLevelsToVLevels (uNm :: lps) us =
            some (vs.map (VLevel.inst ((List.range lps.length).map fun i => .param (i + 1)))) := by
        intro us; induction us with
        | nil => intro vs h; cases h; rfl
        | cons u rest ih =>
          intro vs h; simp only [lkLevelsToVLevels] at h ⊢
          cases hu : lkLevelToVLevel lps u with
          | none => rw [hu] at h; cases h
          | some v0 =>
            rw [hu] at h; cases hr : lkLevelsToVLevels lps rest with
            | none => rw [hr] at h; cases h
            | some vs0 =>
              rw [hr] at h; cases h
              rw [v2Obs_lkLevelToVLevel_cons_fresh hnin hu, ih vs0 hr]; rfl
      have h1 := hGo (lps.map LkLevel.param) (VLevel.params lps.length) hBase
      have hEq : (VLevel.params lps.length).map
          (VLevel.inst ((List.range lps.length).map fun i => .param (i + 1))) =
          (VLevel.params lps.length).map (VLevel.shift 1) := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp only [VLevel.params, List.getElem_map, List.getElem_range]
        simp only [VLevel.inst, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by simpa [VLevel.params] using hi), VLevel.shift]
        rfl
      simpa [VInductDecl.indLvlsInRec, vd, v2Obs_singleVd, hT, hEq] using h1
  have hElimTr : lkLevelToVLevel lpsRec elimU = some vd.elimLevel := by
    rcases hLpsRec with ⟨hF, rfl, rfl⟩ | ⟨hT, uNm, _, rfl, rfl⟩
    · simp [VInductDecl.elimLevel, vd, v2Obs_singleVd, hF, lkLevelToVLevel]
    · simp [VInductDecl.elimLevel, vd, v2Obs_singleVd, hT, lkLevelToVLevel, lkLookupParamIdx]
  have hNd1 := List.nodup_append.mp hAllNd
  have hNd2 := List.nodup_append.mp hNd1.1
  have hNd3 := List.nodup_append.mp hNd2.1
  have hNd4 := List.nodup_append.mp hNd3.1
  have hParNd : parFids.Nodup := hNd4.1
  have hMinNd : minFids.Nodup := hNd3.2.1
  have hIdxNd : idxFids.Nodup := hNd2.2.1
  have hParIdxNd : (parFids ++ idxFids).Nodup := List.nodup_append.mpr ⟨hParNd, hIdxNd,
    fun x hx y hy hxy => hNd2.2.2 x (List.mem_append_left _ (List.mem_append_left _ hx)) y hy hxy⟩
  have hMidNd : (mCFid :: minFids).Nodup := List.nodup_cons.mpr ⟨
    fun hm => hNd3.2.2 mCFid (List.mem_append_right _ List.mem_cons_self) mCFid hm rfl, hMinNd⟩
  let Δ1 := v2ObsPushLams .empty parFids paramsRec
  have hMotiveTr : TrExprS envInd lkenv4 lpsRec Δ1 cty2E (vd.motiveBase vIt) := by
    have hMtyBase : TrExprS envInd lkenv4 lpsRec (v2ObsPushLams Δ1 idxFids idxsRec) mtyE
        (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length idxsRec.length ++ VExpr.bvars idxsRec.length 0)) := by
      have hPushEq : v2ObsPushLams Δ1 idxFids idxsRec =
          v2ObsPushLams .empty (parFids ++ idxFids) (paramsRec ++ idxsRec) := by
        dsimp only [Δ1]
        exact (v2ObsPushLams_append .empty (by simp [paramsRec, hParLen])).symm
      rw [hPushEq]
      refine v2Obs_trExprS_apps (by simp [idxsRec, hParLen, hIdxLen, VExpr.bvars_length])
        (.const hIndLvls) fun k h1 h2 => ?_
      rw [List.getElem_map]; apply TrExprS.fvar
      have hk' : k < (parFids ++ idxFids).length := by simpa using h1
      rw [v2ObsPushLams_lookupFVar_in (by simp [paramsRec, idxsRec, hParLen, hIdxLen])
        hParIdxNd hk']
      congr 1
      by_cases hkp : k < params.length
      · rw [List.getElem_append_left (by rw [VExpr.bvars_length]; exact hkp),
          v2Obs_bvars_getElem_tr params.length idxsRec.length k hkp]
        congr 1; simp [idxsRec, hParLen, hIdxLen]; omega
      · have hkj : k - params.length < idxsRec.length := by
          simp [idxsRec, hParLen, hIdxLen] at hk' ⊢; omega
        rw [List.getElem_append_right (by rw [VExpr.bvars_length]; omega)]
        simp only [VExpr.bvars_length]
        rw [v2Obs_bvars_getElem_tr idxsRec.length 0 (k - params.length) hkj]
        congr 1; simp [idxsRec, hParLen, hIdxLen]; omega
    have hCty1Tr : TrExprS envInd lkenv4 lpsRec (v2ObsPushLams Δ1 idxFids idxsRec) cty1E
        (.forallE (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length idxsRec.length ++ VExpr.bvars idxsRec.length 0))
          (.sort vd.elimLevel)) := by
      have h1 := v2Obs_trExprS_mkPiReal (Δ0 := v2ObsPushLams Δ1 idxFids idxsRec)
        (fids := [majFid]) (decls := dCty1)
        (domVs := [VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length idxsRec.length ++ VExpr.bvars idxsRec.length 0)])
        (bodyE := .sort elimU) (bodyV := .sort vd.elimLevel) (by simp [hD1.1]) rfl
        (fun k hkf hkd _ => by
          have hk0 : k = 0 := by simp at hkf; omega
          subst hk0; rw [hD1.2 hkd]
          simpa only [List.take_zero, v2ObsPushLams, List.getElem_cons_zero] using hMtyBase)
        (.sort hElimTr)
      simpa [VExpr.foralls, cty1E] using h1
    exact v2Obs_trExprS_mkPiReal (by omega) (by simp [hIdxLen]; rfl)
      (fun j hjf hjd hji => by
        rw [hD2.2 j hjd (by omega)]
        exact (hIdxTr j hjf (by omega) hji).2) hCty1Tr
  let Δ2 := Δ1.pushLam (some mCFid) (vd.motiveBase vIt)
  let Δ3 := v2ObsPushLams Δ2 minFids vd.minorTele
  let Δ4 := v2ObsPushLams Δ3 idxFids shiftedIdxs
  let majorTy := VExpr.apps (.const vIt.name vd.indLvlsInRec)
    (VExpr.bvars params.length (indices.length + 1 + vCtors.length) ++ VExpr.bvars indices.length 0)
  let Δ5 := Δ4.pushLam (some majFid) majorTy
  have hMinTeleLen : vd.minorTele.length = vCtors.length := by
    simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go, vd,
      v2Obs_singleVd, vIt]
  have hCappTr : TrExprS envInd lkenv4 lpsRec Δ5 cappE
      (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
        (VExpr.bvars indices.length 1 ++ [.bvar 0])) := by
    have hRetApp : VExpr.apps (.bvar (1 + indices.length + vCtors.length))
        (VExpr.bvars indices.length 1 ++ [.bvar 0]) =
        .app (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1)) (.bvar 0) := by
      simp [VExpr.apps]
    rw [hRetApp]
    have hMajLu : Δ5.lookupFVar majFid = some (.bvar 0) :=
      v2Obs_lookupFVar_pushLam_self Δ4 majFid majorTy
    have hMcLu2 : Δ2.lookupFVar mCFid = some (.bvar 0) :=
      v2Obs_lookupFVar_pushLam_self Δ1 mCFid (vd.motiveBase vIt)
    have hMcLu3 : Δ3.lookupFVar mCFid = some (.bvar vCtors.length) := by
      have h1 := v2ObsPushLams_lookupFVar_outer (Δ := Δ2) (fs := minFids) (ds := vd.minorTele)
        (by omega)
        (fun hm => hNd3.2.2 mCFid (List.mem_append_right _ List.mem_cons_self) mCFid hm rfl)
        hMcLu2
      simpa [Δ3, hMinLen] using h1
    have hMcLu4 : Δ4.lookupFVar mCFid = some (.bvar (vCtors.length + indices.length)) := by
      have h1 := v2ObsPushLams_lookupFVar_outer (Δ := Δ3) (fs := idxFids) (ds := shiftedIdxs)
        (by simp [shiftedIdxs, hIdxLen])
        (fun hm => hNd2.2.2 mCFid
          (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) mCFid hm rfl)
        hMcLu3
      simpa [Δ4, hIdxLen] using h1
    have hMcLu5 : Δ5.lookupFVar mCFid = some (.bvar (1 + indices.length + vCtors.length)) := by
      have hne : majFid ≠ mCFid := fun h => hNd1.2.2 mCFid
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self)))
        majFid List.mem_cons_self h.symm
      have h1 := v2Obs_lookupFVar_pushLam_ne (d := majorTy) hne hMcLu4
      rw [h1]; congr 2; omega
    refine .app (v2Obs_trExprS_apps (by simp [hIdxLen, VExpr.bvars_length]) (.fvar hMcLu5)
      fun j h1 h2 => ?_) (.fvar hMajLu)
    rw [List.getElem_map]; apply TrExprS.fvar
    have hj : j < idxFids.length := by simpa using h1
    have hLu4 := v2ObsPushLams_lookupFVar_in (Δ := Δ3) (fs := idxFids) (ds := shiftedIdxs)
      (by simp [shiftedIdxs, hIdxLen]) hIdxNd hj
    have hne : majFid ≠ idxFids[j]'hj := fun h =>
      hNd1.2.2 (idxFids[j]'hj) (List.mem_append_right _ (List.getElem_mem hj))
        majFid List.mem_cons_self h.symm
    have hLu5 := v2Obs_lookupFVar_pushLam_ne (d := majorTy) hne hLu4
    rw [hLu5, v2Obs_bvars_getElem_tr indices.length 1 j (by omega)]
    congr 2; omega
  have hMty4Tr : TrExprS envInd lkenv4 lpsRec Δ4 mtyE majorTy := by
    refine v2Obs_trExprS_apps (by simp [hParLen, hIdxLen, VExpr.bvars_length]) (.const hIndLvls)
      fun k h1 h2 => ?_
    rw [List.getElem_map]; apply TrExprS.fvar
    by_cases hkp : k < params.length
    · have hkf : k < parFids.length := by omega
      rw [List.getElem_append_left hkf]
      have hLu1 := v2ObsPushLams_lookupFVar_in (Δ := .empty) (fs := parFids) (ds := paramsRec)
        (by simp [paramsRec, hParLen]) hParNd hkf
      have hParNeMc : mCFid ≠ parFids[k]'hkf := fun h =>
        hNd4.2.2 (parFids[k]'hkf) (List.getElem_mem hkf) mCFid List.mem_cons_self h.symm
      have hLu2 := v2Obs_lookupFVar_pushLam_ne (d := vd.motiveBase vIt) hParNeMc hLu1
      have hParNotMin : parFids[k]'hkf ∉ minFids := fun hm =>
        hNd3.2.2 (parFids[k]'hkf) (List.mem_append_left _ (List.getElem_mem hkf)) _ hm rfl
      have hLu3 := v2ObsPushLams_lookupFVar_outer (Δ := Δ2) (fs := minFids) (ds := vd.minorTele)
        (by omega) hParNotMin hLu2
      have hParNotIdx : parFids[k]'hkf ∉ idxFids := fun hm =>
        hNd2.2.2 (parFids[k]'hkf) (List.mem_append_left _ (List.mem_append_left _
          (List.getElem_mem hkf))) _ hm rfl
      have hLu4 := v2ObsPushLams_lookupFVar_outer (Δ := Δ3) (fs := idxFids) (ds := shiftedIdxs)
        (by simp [shiftedIdxs, hIdxLen]) hParNotIdx hLu3
      rw [hLu4, List.getElem_append_left (by rw [VExpr.bvars_length]; exact hkp),
        v2Obs_bvars_getElem_tr params.length (indices.length + 1 + vCtors.length) k hkp]
      congr 2; omega
    · rw [List.getElem_append_right (by omega)]
      have hkj : k - parFids.length < idxFids.length := by simp [hParLen, hIdxLen] at h1; omega
      have hLu4 := v2ObsPushLams_lookupFVar_in (Δ := Δ3) (fs := idxFids) (ds := shiftedIdxs)
        (by simp [shiftedIdxs, hIdxLen]) hIdxNd hkj
      rw [hLu4, List.getElem_append_right (by rw [VExpr.bvars_length]; omega)]
      simp only [VExpr.bvars_length]
      rw [v2Obs_bvars_getElem_tr indices.length 0 (k - params.length)
        (by simp [hParLen, hIdxLen] at h1; omega)]
      congr 2; omega
  have hShIdxTr : ∀ j (hjf : j < idxFids.length) (hjd : j < idxDomEs.length)
      (hjs : j < shiftedIdxs.length),
      TrExprS envInd lkenv4 lpsRec
        (v2ObsPushLams Δ3 (idxFids.take j) (shiftedIdxs.take j))
        (idxDomEs[j]'hjd) (shiftedIdxs[j]'hjs) := by
    intro j hjf hjd hjs
    have hji : j < idxsRec.length := by simp [idxsRec, hIdxLen] at hjf ⊢; exact hjf
    obtain ⟨hbvr, htrJ⟩ := hIdxTr j hjf hjd hji
    have hMid := v2Obs_trExprS_weakMid hEnvIndCl (Δbase := Δ1)
      (midFids := mCFid :: minFids) (midVs := vd.motiveBase vIt :: vd.minorTele)
      (topFids := idxFids.take j) (topVs := idxsRec.take j)
      (by simp [hMinLen, hMinTeleLen]) (by simp [idxsRec, hIdxLen])
      (fun f hf entry he => by
        rw [v2ObsPushLams_entries] at he
        simp only [VLCtx.empty, List.append_nil, List.mem_map] at he
        obtain ⟨⟨pf, _⟩, hmem, rfl⟩ := he
        have hpf : pf ∈ parFids := (List.of_mem_zip (List.mem_reverse.mp hmem)).1
        intro hEq; injection hEq with hEq'; subst hEq'
        rcases List.mem_cons.mp hf with rfl | hmf
        · exact hNd4.2.2 pf hpf pf List.mem_cons_self rfl
        · exact hNd3.2.2 pf (List.mem_append_left _ hpf) pf hmf rfl)
      (fun f hf hm => by
        have hmi : f ∈ idxFids := List.mem_of_mem_take hm
        rcases List.mem_cons.mp hf with rfl | hmf
        · exact hNd2.2.2 f (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
            f hmi rfl
        · exact hNd2.2.2 f (List.mem_append_right _ hmf) f hmi rfl)
      hMidNd hbvr htrJ
    have hMidLenEq : (vd.motiveBase vIt :: vd.minorTele).length = 1 + vCtors.length := by
      simp [hMinTeleLen]; omega
    have hTakeEq : (idxsRec.take j).mapIdx (fun k t => t.liftN (1 + vCtors.length) k) =
        shiftedIdxs.take j := by
      apply List.ext_getElem (by simp [idxsRec, shiftedIdxs])
      intro k hk1 hk2
      simp only [idxsRec, shiftedIdxs, List.getElem_mapIdx, List.getElem_take, List.getElem_map]
    have hValEq : (idxsRec[j]'hji).liftN (1 + vCtors.length) (idxsRec.take j).length =
        shiftedIdxs[j]'hjs := by
      have hTL : (idxsRec.take j).length = j := List.length_take_of_le (Nat.le_of_lt hji)
      rw [hTL]; simp [idxsRec, shiftedIdxs]
    rw [hMidLenEq, hTakeEq, hValEq] at hMid
    simpa [Δ3, Δ2, v2ObsPushLams] using hMid
  have hRt1Tr : TrExprS envInd lkenv4 lpsRec Δ4
      (v2ObsMkPiReal [majFid] dRt1 cappE)
      (VExpr.foralls [majorTy] (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
        (VExpr.bvars indices.length 1 ++ [.bvar 0]))) :=
    v2Obs_trExprS_mkPiReal (fids := [majFid]) (decls := dRt1) (domVs := [majorTy])
      (by simp [hDR1.1]) rfl
      (fun k hkf hkd _ => by
        have hk0 : k = 0 := by simp at hkf; omega
        subst hk0; rw [hDR1.2 hkd]
        simpa only [List.take_zero, v2ObsPushLams, List.getElem_cons_zero] using hMty4Tr)
      (by simpa [Δ5, v2ObsPushLams] using hCappTr)
  have hRt2Tr : TrExprS envInd lkenv4 lpsRec Δ3
      (v2ObsMkPiReal idxFids dRt2 (v2ObsMkPiReal [majFid] dRt1 cappE))
      (VExpr.foralls shiftedIdxs (VExpr.foralls [majorTy]
        (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1 ++ [.bvar 0])))) :=
    v2Obs_trExprS_mkPiReal (by omega) (by simp [shiftedIdxs, hIdxLen])
      (fun j hjf hjd hjs => by rw [hDR2.2 j hjd (by omega)]; exact hShIdxTr j hjf (by omega) hjs)
      hRt1Tr
  have hRt3Tr : TrExprS envInd lkenv4 lpsRec Δ2
      (v2ObsMkPiReal minFids dRt3
        (v2ObsMkPiReal idxFids dRt2 (v2ObsMkPiReal [majFid] dRt1 cappE)))
      (VExpr.foralls vd.minorTele (VExpr.foralls shiftedIdxs (VExpr.foralls [majorTy]
        (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1 ++ [.bvar 0]))))) :=
    v2Obs_trExprS_mkPiReal (by omega) (by omega)
      (fun j hjf hjd hjm => by rw [hDR3.2 j hjd (by omega)]; exact hMinTr j hjf (by omega) hjm)
      hRt2Tr
  have hRt4Tr : TrExprS envInd lkenv4 lpsRec Δ1
      (v2ObsMkPiReal [mCFid] dRt4 (v2ObsMkPiReal minFids dRt3
        (v2ObsMkPiReal idxFids dRt2 (v2ObsMkPiReal [majFid] dRt1 cappE))))
      (VExpr.foralls [vd.motiveBase vIt] (VExpr.foralls vd.minorTele (VExpr.foralls shiftedIdxs
        (VExpr.foralls [majorTy] (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1 ++ [.bvar 0])))))) :=
    v2Obs_trExprS_mkPiReal (fids := [mCFid]) (decls := dRt4) (domVs := [vd.motiveBase vIt])
      (by simp [hDR4.1]) rfl
      (fun k hkf hkd _ => by
        have hk0 : k = 0 := by simp at hkf; omega
        subst hk0; rw [hDR4.2 hkd]; simpa [v2ObsPushLams] using hMotiveTr)
      (by simpa [Δ2, v2ObsPushLams] using hRt3Tr)
  have hRt5Tr := v2Obs_trExprS_mkPiReal (Δ0 := .empty) (fids := parFids) (decls := dRt5)
    (domVs := paramsRec) (by omega) (by simp [paramsRec, hParLen])
    (fun k hkf hkd hkp => by rw [hDR5.2 k hkd (by omega)]; exact hParTr k hkf (by omega) hkp)
    hRt4Tr
  have hMotiveEq : vd.motiveTele = [vd.motiveBase vIt] := by
    simp [VInductDecl.motiveTele, vd, v2Obs_singleVd, VExpr.liftN_zero]
  have hRecEq : VExpr.foralls paramsRec (VExpr.foralls [vd.motiveBase vIt]
      (VExpr.foralls vd.minorTele (VExpr.foralls shiftedIdxs (VExpr.foralls [majorTy]
        (VExpr.apps (.bvar (1 + indices.length + vCtors.length))
          (VExpr.bvars indices.length 1 ++ [.bvar 0])))))) =
      vd.recTypeExpr 0 vIt := by
    unfold VInductDecl.recTypeExpr
    have hM1 : vd.types.length = 1 := rfl
    have hN : vd.allCtors.length = vCtors.length := by
      simp [VInductDecl.allCtors, VInductDecl.allCtors.go, vd, v2Obs_singleVd, vIt]
    simp only [hMotiveEq, hM1, hN, Nat.sub_self, Nat.add_zero, v2Obs_foralls_append_tr]
    rfl
  exact hRecEq ▸ hRt5Tr

end

#assert_std3 v2ObsMkPiPure
#assert_std3 v2ObsPushLams
#assert_std3 v2ObsPushLams_entries
#assert_std3 v2ObsPushLams_append
#assert_std3 v2ObsPushLams_lookupFVar_outer
#assert_std3 v2ObsPushLams_lookupFVar_in
#assert_std3 v2Obs_trExprS_abstract1
#assert_std3 v2Obs_trExprS_mkPiPure
#assert_std3 v2Obs_trExprS_apps
#assert_std3 v2Obs_trExprS_cons_fresh
#assert_std3 v2Obs_trExprS_weakMid
#assert_std3 v2Obs_recTypeExpr_tr
#assert_std3 v2ObsBiEq
#assert_std3 v2Obs_biEq_refl
#assert_std3 v2Obs_trExprS_biEq
#assert_std3 v2ObsMkPiLoopPure
#assert_std3 v2ObsMkPiReal
#assert_std3 v2Obs_trExprS_abstractN
#assert_std3 v2Obs_trExprS_mkPiReal
#assert_std3 v2Obs_recTypeExpr_tr_real

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Tr
