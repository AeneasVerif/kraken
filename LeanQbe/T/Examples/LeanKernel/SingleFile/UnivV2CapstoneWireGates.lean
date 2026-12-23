/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10Bucket1Plug
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpDeclStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Framed RO-L1, MR 132 Gate Bridges, & MR 106 Leaf Safety
(`SingleFile/UnivV2CapstoneWireGates`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom rules, `0` `unsafe`, `0` `maxHeartbeats`, `0` open
hypothesis structures):

1. **Framed RO-Disjoint Layer-1 Environment (`sfV2RoFramedL1`):**
   lifts `sfCanonΓL1 lkSfRtLiveMod RoState.empty` across disjoint read-only `.rodata` (`Eq ro.mem`)
   to discharge ALL `5` `lkSfV2RoDisjSpec` obligations (`lk_rt_init`, `lk_rt_add_region`,
   `c0_mheap_malloc`, `lk_sf_decode_file`, and `lk_sf_decode_mode_v_blob` reading baked-in
   `mv_kissat` from `ro.mem`) in `1` line each via `MR 136`'s `*_roDisj_to_framed` lemmas, while
   preserving `EnvXFree`, `EnvDomSub`, and direct `Env.le` from `sfCanonΓL1 lkSfRtLiveMod
   RoState.empty`.
2. **MR 132 Total-Safety Gate Discharges (`lkSfV2DeclDepthNoMDataSpec_hGdSafe`,
   `lkSfV2CheckStd3DeclSpec_hS3Safe`):**
   directly discharge `hGdSafe` and `hS3Safe` of `lkSfV2CheckDeclHooks_total_safe` with `0`
   remaining gate hypotheses (`lkSfV2CheckDeclHooks_total_safe_of_addDecl`).
3. **MR 106 Non-Inductive Leaf Total Safety (`sfV2AddDeclLeaves_has_all`):**
   bundles compiled real `lk_expr_check_structural` (`lkExprCheckStructuralSafeSpec`),
   `lk_env_update_clean_single` (`lkEnvUpdateCleanSingleSafeSpec`), and `lk_env_add_quot`
   (`lkEnvAddQuotSafeSpec`) directly on `sfV2RoFramedL1 ro` with `0` leaf hypotheses!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Core.Spec Env.Spec Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.FullWpL3Plain
open SingleFile.FullWpBadHdr SingleFile.FullWpL1Check
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp2
open SingleFile.UnivDecodeHelpersWp6 SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivAddDeclIndWp
open SingleFile.UnivArenaTotalSafetyWpBase SingleFile.UnivArenaTotalSafetyWpLoop
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaDriverWpExt
open SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivDeclStepTotalSafeBase
open SingleFile.UnivAddDeclLeafTotalSafeStructBase
open SingleFile.UnivAddDeclLeafTotalSafeStruct
open SingleFile.UnivLeafUpdQuotSafeUpd
open SingleFile.UnivLeafQuotSafeCore
open SingleFile.UnivKissat10Bucket1Plug
open SingleFile.UnivV2DriverWpDeclStep
open SingleFile.UnivV2DriverWpModeV
open SingleFile.UnivV2DriverWpRo
open SingleFile.UnivV2DriverWpTopBase
open SingleFile.UnivCanonAxiomsWpBase
open SingleFile.UnivV2Std3GateWpBase
open SingleFile.UnivV2Std3GateWpSc
open SingleFile.UnivV2Std3GateWpTop
open SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open SingleFile.UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec lkEnvAddDeclExtSpec_mono)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Accel.Hook.ProofGateSpec (roExprNamesDepthOk)
open Env.Decl Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open scoped LeanQbe.T.FC

private theorem cw_inter_empty_of_union {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) : (m1.union m2).inter r = ∅ := by
  ext k
  have hk1 := congrArg (·[k]?) h1
  have hk2 := congrArg (·[k]?) h2
  simp only [union_eq, inter_eq, getElem?_inter, getElem?_union, getElem?_empty] at hk1 hk2 ⊢
  by_cases hr : k ∈ r
  · rw [ite_eq_left hr] at hk1 hk2 ⊢
    cases h1k : m1[k]? with
    | none => rw [h1k] at hk1; simp [hk2]
    | some v1 => rw [h1k] at hk1; cases hk1
  · rw [ite_eq_right hr]

private theorem cw_inter_empty_left_of_sep {m1 m2 m r : Mem 64}
    (hu : m1.union m2 = m) (h : m.inter r = ∅) : m1.inter r = ∅ := by
  ext k
  have hk := congrArg (·[k]?) (hu ▸ h)
  simp only [union_eq, inter_eq, getElem?_inter, getElem?_union, getElem?_empty] at hk ⊢
  by_cases hr : k ∈ r
  · rw [ite_eq_left hr] at hk ⊢
    cases h1k : m1[k]? with
    | none => rfl
    | some v1 => rw [h1k] at hk; cases h2k : m2[k]? <;> simp_all
  · rw [ite_eq_right hr]

private def cw_DisjV (G : Ctx Val Val) : Prop :=
  ∀ p ∈ G, p.2.1 = p.2.2

private def cw_DisjD (r : Mem 64) (D : Ctx Cont Cont) : Prop :=
  ∀ p ∈ D, ∀ xs m, m.inter r = ∅ → p.2.1 xs m → p.2.2 xs m

private theorem cw_disjV_cons {G : Ctx Val Val} {t : Ty} {v : Val t} (hG : cw_DisjV G) :
    cw_DisjV (⟨t, v, v⟩ :: G) := fun p hp => by
  cases hp with | head => rfl | tail _ hp => exact hG p hp

private theorem cw_disjV_zip_self : {ts : List Ty} → (xs : Tup Val ts) →
    cw_DisjV (Tup.zip xs xs)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, xs) => cw_disjV_cons (cw_disjV_zip_self xs)

private theorem cw_disjV_zip_append {G : Ctx Val Val} {ts : List Ty} {xs : Tup Val ts}
    (hG : cw_DisjV G) : cw_DisjV (Tup.zip xs xs ++ G) := fun p hp => by
  rcases List.mem_append.mp hp with h1 | h2
  · exact cw_disjV_zip_self xs p h1
  · exact hG p h2

private theorem cw_argRel_eq {G : Ctx Val Val} (hG : cw_DisjV G) {t : Ty}
    {a₁ a₂ : Arg Val t} (ha : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases ha with | var h => exact hG _ h | imm => rfl

private theorem cw_trel_eq {G : Ctx Val Val} (hG : cw_DisjV G) :
    {ts : List Ty} → {as₁ as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → vals as₁ = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => Prod.ext (cw_argRel_eq hG h) (cw_trel_eq hG hs)

private def cw_wrapJs (r : Mem 64) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (fun xs m => m.inter r = ∅ → J xs m, cw_wrapJs r Js)

private theorem cw_disjD_wrap {r : Mem 64} {D : Ctx Cont Cont} :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
      cw_DisjD r D → cw_DisjD r (Tup.zip (cw_wrapJs r Js) Js ++ D)
  | [], (), hD => hD
  | _ :: _, (J, Js), hD => fun p hp => by
    cases hp with
    | head => intro xs m hd h; exact h hd
    | tail _ hp => exact cw_disjD_wrap Js hD p hp

private theorem cw_closedRoInd_wrap {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    {sig : List (List Ty)} → (bs₁ bs₂ : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
      (∀ {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64), m.inter ro.mem = ∅ →
        wpRoInd ro Γ Ψ Q X (bs₁.get i xs) m →
        wpRoInd ro Γ Ψ (fun r m' => Q r m' ∧ m'.inter ro.mem = ∅) X (bs₂.get i xs) m) →
      ClosedRoInd ro Γ Ψ (fun r m' => Q r m' ∧ m'.inter ro.mem = ∅) X bs₂ Js →
      ClosedRoInd ro Γ Ψ Q X bs₁ (cw_wrapJs ro.mem Js)
  | [], .nil, .nil, (), _, _ => trivial
  | _ :: _, .cons b₁ bs₁, .cons b₂ bs₂, (J, Js), hstep, hCl => by
    unfold ClosedRoInd at hCl ⊢
    exact ⟨fun xs m hb hd => hCl.1 xs m (hstep .here xs m hd hb),
     cw_closedRoInd_wrap bs₁ bs₂ Js (fun i xs m hd hb => hstep (.there i) xs m hd hb) hCl.2⟩

private theorem cw_wpRoInd_preserve_roDisj_aux {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty}
    (hΓ : ∀ g a b xs m P E, Γ g a b xs m P E → m.inter ro.mem = ∅ →
      Γ g a b xs m (fun r m' => P r m' ∧ m'.inter ro.mem = ∅) E)
    (hΨ : ∀ p a b xs m P E, Ψ p a b xs m P E → m.inter ro.mem = ∅ →
      Ψ p a b xs m (fun r m' => P r m' ∧ m'.inter ro.mem = ∅) E)
    {G : Ctx Val Val} {D : Ctx Cont Cont} {e₁ e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost}, cw_DisjV G → cw_DisjD ro.mem D →
      ∀ {m : Mem 64}, m.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q X e₁ m →
      wpRoInd ro Γ Ψ (fun r m' => Q r m' ∧ m'.inter ro.mem = ∅) X e₂ m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m hd h
    cases hop with
    | mk code hargs =>
      dsimp only [wpRoInd, Op.wp] at h ⊢
      rw [← cw_trel_eq hG hargs]
      exact OpCode.wp_mono code _ (fun r => ih r r (cw_disjV_zip_append hG) hD hd) h
  | roAddr _ _ ih =>
    intro Q X hG hD m hd ⟨p, hp, hk⟩
    exact ⟨p, hp, ih p p (cw_disjV_cons hG) hD hd hk⟩
  | fnAddr _ _ ih =>
    intro Q X hG hD m hd ⟨p, hp, hk⟩
    exact ⟨p, hp, ih p p (cw_disjV_cons hG) hD hd hk⟩
  | load _ ha _ ih =>
    intro Q X hG hD m hd ⟨v, hv, hk⟩
    rw [cw_argRel_eq hG ha] at hv
    exact ⟨v, hv, ih v v (cw_disjV_cons hG) hD hd hk⟩
  | @store _ _ _ v₁ v₂ _ _ _ _ hv ha _ ih =>
    intro Q X hG hD m hd ⟨hok, hk⟩
    rw [cw_argRel_eq hG ha] at hok
    rw [cw_argRel_eq hG hv, cw_argRel_eq hG ha] at hk
    exact ⟨hok, ih hG hD (storeMem_inter_eq_empty_of_disjoint hd hok) hk⟩
  | call _ hargs _ ih =>
    intro Q X hG hD m hd ⟨P, E, hcall, hk, hx⟩
    rw [cw_trel_eq hG hargs] at hcall
    exact ⟨fun r m' => P r m' ∧ m'.inter ro.mem = ∅, E, hΓ _ _ _ _ _ _ _ hcall hd,
      fun r m' ⟨hp, hd'⟩ => ih r r (cw_disjV_zip_append hG) hD hd' (hk r m' hp), hx⟩
  | callTable _ hidx hargs _ ih =>
    intro Q X hG hD m hd ⟨f, hf, P, E, hcall, hk, hx⟩
    rw [cw_argRel_eq hG hidx] at hf; rw [cw_trel_eq hG hargs] at hcall
    exact ⟨f, hf, fun r m' => P r m' ∧ m'.inter ro.mem = ∅, E, hΓ _ _ _ _ _ _ _ hcall hd,
      fun r m' ⟨hp, hd'⟩ => ih r r (cw_disjV_zip_append hG) hD hd' (hk r m' hp), hx⟩
  | callInd hfn hargs _ ih =>
    intro Q X hG hD m hd ⟨P, E, hcall, hk, hx⟩
    rw [cw_argRel_eq hG hfn, cw_trel_eq hG hargs] at hcall
    exact ⟨fun r m' => P r m' ∧ m'.inter ro.mem = ∅, E, hΨ _ _ _ _ _ _ _ hcall hd,
      fun r m' ⟨hp, hd'⟩ => ih r r (cw_disjV_zip_append hG) hD hd' (hk r m' hp), hx⟩
  | @stackalloc _ _ size align _ _ _ k₁ _ _ _ ihb ihk =>
    intro Q X hG hD m hd ⟨hok, hbody⟩
    refine ⟨hok, fun p bs hal hlen hbsDisj m_all hmAll done hdone => ?_⟩
    obtain ⟨_, _, huA, _, rfl, hBsEq⟩ := sep_iff.mp hmAll
    have hmAllDisj : m_all.inter ro.mem = ∅ := by
      rw [← huA]; exact cw_inter_empty_of_union hd (hBsEq ▸ hbsDisj)
    let done1 : Cont _ := fun res m_out => m_out.inter ro.mem = ∅ → done res m_out
    have hD' : cw_DisjD ro.mem [⟨_, done1, done⟩] := fun q hq => by
      rcases List.mem_singleton.mp hq with rfl
      intro xs mx hdx hx; exact hx hdx
    have hdone1 : ∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧
        wpRoInd ro Γ Ψ Q X (k₁ res) m') → done1 res m_out :=
      fun res m_out ⟨m', hsp, hwk⟩ hdOut => by
        obtain ⟨_, _, huO, _, rfl, _⟩ := sep_iff.mp hsp
        exact hdone res m_out ⟨m', hsp,
          ihk res res (cw_disjV_zip_append hG) hD (cw_inter_empty_left_of_sep huO hdOut) hwk⟩
    have hb := ihb p p done1 done (cw_disjV_cons hG) hD' hmAllDisj
      (hbody p bs hal hlen hbsDisj m_all hmAll done1 hdone1)
    refine wpRoInd_mono ?_ (fun _ _ _ _ hx => hx) _ m_all hb
    rintro r m_out ⟨⟨m', hsp, hq⟩, hdOut⟩
    obtain ⟨_, _, huO, _, rfl, _⟩ := sep_iff.mp hsp
    exact ⟨m', hsp, hq, cw_inter_empty_left_of_sep huO hdOut⟩
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m hd ⟨ht, he⟩
    rw [cw_argRel_eq hG hc] at ht he
    exact ⟨fun c => iht hG hD hd (ht c), fun c => ihe hG hD hd (he c)⟩
  | jump hj hargs =>
    intro Q X hG hD m hd h
    dsimp only [wpRoInd] at h ⊢
    rw [← cw_trel_eq hG hargs]
    exact hD _ hj _ m hd h
  | ret hvs =>
    intro Q X hG _ m hd h
    dsimp only [wpRoInd] at h ⊢
    rw [← cw_trel_eq hG hvs]; exact ⟨h, hd⟩
  | exit _ hargs =>
    intro Q X hG _ m _ h
    dsimp only [wpRoInd] at h ⊢
    rw [← cw_trel_eq hG hargs]; exact h
  | hlt => intro _ _ _ _ _ _ h; exact h
  | group _ _ ihb ihk =>
    intro Q X hG hD m hd h Js hCl
    have hD' := cw_disjD_wrap Js hD
    have hCl' := cw_closedRoInd_wrap _ _ Js
      (fun i xs m' hd' hb =>
        ihb (cw_wrapJs ro.mem Js) Js i xs xs (cw_disjV_zip_append hG) hD' hd' hb) hCl
    exact ihk (cw_wrapJs ro.mem Js) Js hG hD' hd (h (cw_wrapJs ro.mem Js) hCl')

private theorem cw_foldFnEnv_preserves_roDisj {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    {fs : List Fn}
    (hΓ : ∀ g a b xs m P E, Γ g a b xs m P E → m.inter ro.mem = ∅ →
      Γ g a b xs m (fun r m' => P r m' ∧ m'.inter ro.mem = ∅) E)
    (hΨ : ∀ p a b xs m P E, Ψ p a b xs m P E → m.inter ro.mem = ∅ →
      Ψ p a b xs m (fun r m' => P r m' ∧ m'.inter ro.mem = ∅) E)
    (hwf : ∀ f ∈ fs, f.Wf) :
    ∀ g a b xs m P E, foldFnEnv ro Ψ Γ fs g a b xs m P E → m.inter ro.mem = ∅ →
      foldFnEnv ro Ψ Γ fs g a b xs m (fun r m' => P r m' ∧ m'.inter ro.mem = ∅) E := by
  induction fs generalizing Γ with
  | nil =>
    intro g a b xs m P E h hd
    exact hΓ g a b xs m P _ h hd
  | cons f fs ih =>
    apply ih _ (fun g hg => hwf g (List.mem_cons_of_mem _ hg))
    intro g a b xs m P E h hd
    dsimp only [extendFnEnv] at h ⊢
    by_cases hg : g = f.name
    · rw [ite_eq_left hg] at h ⊢
      rcases h with ⟨rfl, rfl, hwp⟩
      exact ⟨rfl, rfl, cw_wpRoInd_preserve_roDisj_aux hΓ hΨ
        (hwf f List.mem_cons_self Val Val Cont Cont xs xs)
        (cw_disjV_zip_self xs) (fun _ h => nomatch h) hd hwp⟩
    · rw [ite_eq_right hg] at h ⊢
      exact hΓ g a b xs m P _ h hd

private theorem cw_foldFnEnv_mono_post {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    (hM : ∀ g a b y m0 P1 P2 E, Γ g a b y m0 P1 E → (∀ r m', P1 r m' → P2 r m') →
      Γ g a b y m0 P2 E) :
    ∀ g a b y m0 P1 P2 E, foldFnEnv ro Ψ Γ fs g a b y m0 P1 E →
      (∀ r m', P1 r m' → P2 r m') → foldFnEnv ro Ψ Γ fs g a b y m0 P2 E := by
  induction fs generalizing Γ with
  | nil => intro g a b y m0 P1 P2 E h0 himp; exact hM g a b y m0 P1 P2 _ h0 himp
  | cons fn rest ih =>
    apply ih
    intro g a b y m0 P1 P2 E h0 himp
    dsimp only [extendFnEnv] at h0 ⊢
    by_cases hg : g = fn.name
    · rw [ite_eq_left hg] at h0 ⊢
      rcases h0 with ⟨rfl, rfl, hwp⟩
      exact ⟨rfl, rfl, wpRoInd_mono himp (fun _ _ _ _ hx => hx) _ m0 hwp⟩
    · rw [ite_eq_right hg] at h0 ⊢
      exact hM g a b y m0 P1 P2 _ h0 himp

private theorem cw_sfCanonΓL1_preserves_roDisj (ro : RoState) {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : sfCanonΓL1 lkSfRtLiveMod ro f as bs xs m Q X) (hd : m.inter ro.mem = ∅) :
    sfCanonΓL1 lkSfRtLiveMod ro f as bs xs m (fun r m' => Q r m' ∧ m'.inter ro.mem = ∅) X := by
  have hwf : ∀ fn ∈ lkSfRtLiveMod.fns, fn.Wf := lkSfRtLive_fns_wf
  dsimp only [sfCanonΓL1] at h ⊢
  revert hwf h
  generalize lkSfRtLiveMod.fns = fns
  intro h hwf
  exact cw_foldFnEnv_preserves_roDisj
    (fun _ _ _ _ _ _ _ h0 => False.elim h0) (fun _ _ _ _ _ _ _ h0 => False.elim h0)
    hwf f as bs xs m Q X h hd

private theorem cw_sfCanonΓL1_mono_post (ro : RoState) {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q1 Q2 : Post bs} {X : XPost}
    (h : sfCanonΓL1 lkSfRtLiveMod ro f as bs xs m Q1 X) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    sfCanonΓL1 lkSfRtLiveMod ro f as bs xs m Q2 X := by
  dsimp only [sfCanonΓL1] at h ⊢
  revert h
  generalize lkSfRtLiveMod.fns = fns
  intro h
  exact cw_foldFnEnv_mono_post (fun _ _ _ _ _ _ _ _ h0 _ => False.elim h0)
    f as bs xs m Q1 Q2 X h himp

private theorem cw_sfCanonΓL1_xFree (ro : RoState) :
    EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

private theorem cw_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  unfold sfCanonΓL1
  simpa using envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec)
    (fns := lkSfRtLiveMod.fns) envDomSub_bot

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireGates leaked arch imports: {arch.toList}"

public section

/-! ## 1. Framed RO-Disjoint Layer-1 Environment (`sfV2RoFramedL1`) -/

/-- Layer-1 canonical environment over `lkSfRtLiveMod` combining direct mutable-memory specs
(`sfCanonΓL1 lkSfRtLiveMod RoState.empty`) with `ro.mem`-framed specs (`Eq ro.mem` preserved
verbatim across calls), realizing both mutable L1 callees and `.rodata`-reading
`lk_sf_decode_mode_v_blob` without duplicating any decoder proof! -/
@[expose] def sfV2RoFramedL1 (ro : RoState) : Env :=
  fun f as bs xs m Q X =>
    sfCanonΓL1 lkSfRtLiveMod RoState.empty f as bs xs m Q X ∨
    (m.inter ro.mem = ∅ ∧
      sfCanonΓL1 lkSfRtLiveMod RoState.empty f as bs xs (m.union ro.mem)
        (fun r m' => (Q r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False))

/-- `sfV2RoFramedL1 ro` is exit-free (`EnvXFree`), matching `foldFnEnv` chaining requirements. -/
theorem sfV2RoFramedL1_xFree (ro : RoState) : EnvXFree (sfV2RoFramedL1 ro) := by
  intro g a b xs m Q X1 X2 h
  rcases h with h1 | ⟨hd, h2⟩
  · exact Or.inl (cw_sfCanonΓL1_xFree RoState.empty g a b xs m Q X1 X2 h1)
  · exact Or.inr ⟨hd, h2⟩

/-- Domain of `sfV2RoFramedL1 ro` is contained in `lkSfRtLiveMod.fns.map Fn.name`. -/
theorem sfV2RoFramedL1_dom (ro : RoState) :
    EnvDomSub (sfV2RoFramedL1 ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  have hdom := cw_sfCanonΓL1_dom RoState.empty
  intro f as bs xs m Q X h
  rcases h with h1 | ⟨_, h2⟩
  · exact hdom f as bs xs m Q X h1
  · exact hdom f as bs xs (m.union ro.mem) _ _ h2

/-- Direct `Env.le` inclusion of `sfCanonΓL1 lkSfRtLiveMod RoState.empty` into
`sfV2RoFramedL1 ro`. -/
theorem sfCanonΓL1_empty_le_sfV2RoFramedL1 (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) (sfV2RoFramedL1 ro) :=
  fun _ _ _ _ _ _ _ h => Or.inl h

/-- Generic `lkSfV2RoDisjSpec` lifter into `sfV2RoFramedL1 ro` from any `*_roDisj_to_framed`
bridge and `sfCanonΓL1 lkSfRtLiveMod RoState.empty` derivation. -/
theorem sfV2RoFramedL1_has_roDisj (ro : RoState) {f : Sym} {as bs : List Ty}
    {S S_full : Spec as bs}
    (hL1 : (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has f S_full)
    (hTo : ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ →
      lkSfV2RoDisjSpec ro.mem S args m_mut Q X →
      S_full args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False)) :
    (sfV2RoFramedL1 ro).Has f (lkSfV2RoDisjSpec ro.mem S) :=
  fun xs m Q X hs => Or.inr ⟨hs.1, hL1 xs (m.union ro.mem) _ _ (hTo xs m Q X hs.1 hs)⟩

/-- All `5` `lkSfV2RoDisjSpec` driver obligations (`lk_rt_init`, `lk_rt_add_region`,
`c0_mheap_malloc`, `lk_sf_decode_file`, and `.rodata`-reading `lk_sf_decode_mode_v_blob`)
simultaneously discharged on `sfV2RoFramedL1 ro` with `0` hypotheses! -/
theorem sfV2RoFramedL1_has_all5_roDisj (ro : RoState) :
    (sfV2RoFramedL1 ro).Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) ∧
    (sfV2RoFramedL1 ro).Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec) ∧
    (sfV2RoFramedL1 ro).Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) ∧
    (sfV2RoFramedL1 ro).Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)) ∧
    (sfV2RoFramedL1 ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) :=
  ⟨sfV2RoFramedL1_has_roDisj ro
     (sfCanonΓL1_has_rt_init RoState.empty UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
     (lkRtInitSpec_roDisj_to_framed ro),
   sfV2RoFramedL1_has_roDisj ro
     (sfCanonΓL1_has_rt_add_region RoState.empty UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
     (lkRtAddRegionSpec_roDisj_to_framed ro),
   sfV2RoFramedL1_has_roDisj ro
     (sfCanonΓL1_has_mheap_malloc RoState.empty UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
     (c0MheapMallocSpec_roDisj_to_framed ro),
   sfV2RoFramedL1_has_roDisj ro
     (sfCanonΓL1_has_decode_file_univ RoState.empty
       UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
     (univDecodeFileSpec_roDisj_to_framed ro lkDecodeModel),
   sfV2RoFramedL1_has_roDisj ro
     (sfCanonΓL1_has_decode_mode_v_blob_univ RoState.empty
       UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup)
     (univDecodeModeVBlobRoSpec_roDisj_to_framed ro lkDecodeModel)⟩

/-- All `9` standard mutable Layer-1 driver capabilities (`c0_mheap_malloc`, `c0_mheap_free`,
`lk_env_init`, `lk_env_destroy`, `lk_rt_destroy`, `lk_sf_decode_file` short,
`lk_sf_free_mode_v_spec`, `lk_sf_free_obj_array`, and `MR 106` `add_decl` leaf total safety)
simultaneously discharged on `sfV2RoFramedL1 ro` with `0` hypotheses! -/
theorem sfV2RoFramedL1_has_driver_and_leaves (ro : RoState) :
    (sfV2RoFramedL1 ro).Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    (sfV2RoFramedL1 ro).Has "c0_mheap_free" c0MheapFreeSpec ∧
    (sfV2RoFramedL1 ro).Has "lk_env_init" sfEnvInitSpec ∧
    (sfV2RoFramedL1 ro).Has "lk_env_destroy" lkEnvDestroyExtSpec ∧
    (sfV2RoFramedL1 ro).Has "lk_rt_destroy" lkRtDestroySpec ∧
    (sfV2RoFramedL1 ro).Has "lk_sf_decode_file" sfDecodeFileShortSpec ∧
    (sfV2RoFramedL1 ro).Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel) ∧
    (sfV2RoFramedL1 ro).Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel) ∧
    (sfV2RoFramedL1 ro).Has "lk_expr_check_structural" lkExprCheckStructuralSafeSpec ∧
    (sfV2RoFramedL1 ro).Has "lk_env_update_clean_single" lkEnvUpdateCleanSingleSafeSpec ∧
    (sfV2RoFramedL1 ro).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec :=
  let L := sfCanonΓL1_empty_le_sfV2RoFramedL1 ro
  let hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  ⟨fun xs m Q X h => L _ _ _ xs m Q X (sfCanonΓL1_has_mheap_malloc RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X (sfCanonΓL1_has_mheap_free RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X (sfCanonΓL1_has_env_init RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X
     (sfCanonΓL1_has_env_destroy_ext RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X (sfCanonΓL1_has_rt_destroy RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X
     (sfCanonΓL1_has_decode_file_short RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X
     (sfCanonΓL1_has_free_mode_v_spec_univ RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X
     (sfCanonΓL1_has_free_obj_array_univ RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X
     (sfCanonΓL1_has_expr_check_structural_safe RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X
     (sfCanonΓL1_has_env_update_clean_single_safe RoState.empty hnd xs m Q X h),
   fun xs m Q X h => L _ _ _ xs m Q X
     (sfCanonΓL1_has_env_add_quot_safe RoState.empty hnd xs m Q X h)⟩

/-! ## 2. MR 132 Gate Total-Safety Bridges (`hGdSafe`, `hS3Safe`) -/

/-- Direct discharge of `lkSfV2CheckDeclHooks_total_safe`'s `hGdSafe` obligation from `MR 132`'s
`lkSfV2DeclDepthNoMDataSpec` (`0` extra hypotheses!). -/
theorem lkSfV2DeclDepthNoMDataSpec_hGdSafe {rt : BitVec 64}
    (st : DecodeSt) (declPtr : BitVec 64) (d : LkDecl) (roots : Bag)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hrtNe : rt ≠ 0#64) (hden : lkDecodeModel.denDecl st declPtr d)
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) (fun (_gd, ()) m' =>
      ∃ (st' : DecodeSt) (ex' : Bag),
        lkDecodeModel.PreservesRoots st st' roots ∧
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ R) m') m := by
  have hdNe : declPtr ≠ 0#64 := hden.1
  have hnotBad : ¬ (rt = 0#64 ∨ declPtr = 0#64 ∨ (64#64 : BitVec 64) = 0#64) := by
    rintro (h1 | h2 | h3)
    · exact hrtNe h1
    · exact hdNe h2
    · exact absurd h3 (by decide)
  dsimp only [Env.QuotProofs.lkCps, lkSfV2DeclDepthNoMDataSpec]
  rw [ite_eq_right hnotBad]
  exact ⟨st, roots, d, R, hden.2, hm, fun _ m' _ _ hm' =>
    ⟨st, bagEmpty, DecodeModel.PreservesRoots.refl (M := lkDecodeModel) st roots,
      by rw [bagAdd_empty_left]; exact hm'⟩⟩

/-- Direct discharge of `lkSfV2CheckDeclHooks_total_safe`'s `hS3Safe` obligation from `MR 132`'s
`lkSfV2CheckStd3DeclSpec` (`0` extra hypotheses!). -/
theorem lkSfV2CheckStd3DeclSpec_hS3Safe {rt : BitVec 64}
    (st : DecodeSt) (envRaw declPtr : BitVec 64) (d : LkDecl)
    (envData : LkDecodeEnvData) (roots : Bag) (R : Mem 64 → Prop) (m : Mem 64)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hden : lkDecodeModel.denDecl st declPtr d)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag roots) ⋆ envData.mem st envRaw ⋆ R) m) :
    lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envRaw, declPtr, ()) (fun (_s3, ()) m' =>
      ∃ (st' : DecodeSt) (ex' : Bag),
        lkDecodeModel.PreservesRoots st st' (bagAdd envData.bag roots) ∧
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag roots)) ⋆
          envData.mem st' envRaw ⋆ R) m') m := by
  have hdNe : declPtr ≠ 0#64 := hden.1
  have hnotBad : ¬ (rt = 0#64 ∨ envRaw = 0#64 ∨ declPtr = 0#64) := by
    rintro (h1 | h2 | h3)
    · exact hrtNe h1
    · exact henvNe h2
    · exact hdNe h3
  dsimp only [Env.QuotProofs.lkCps, lkSfV2CheckStd3DeclSpec]
  rw [ite_eq_right hnotBad]
  exact ⟨st, roots, envData, d, R, hEnv, hden.2, hm,
    fun _ st' ex' m' _ _ hpr _ _ _ hm' => ⟨st', ex', hpr, hm'⟩⟩

/-- Gate-discharged `SfDeclStepTotalSafe` wrapper for `lkSfV2CheckDeclHooksSpec` with
`DeclPre := fun _ => True`, `EnvInv := sfSafeEnvInv`, `TcInv := sfSafeTcInv`, and both `MR 132`
gates (`lk_sf_v2_decl_depth_no_mdata`, `lk_sf_v2_check_std3_decl`) permanently plugged in! -/
theorem lkSfV2CheckDeclHooks_total_safe_of_addDecl {ro : RoState}
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {needRoots : Bag} {rt hooks pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    (hAdM : SpecMono S_addDecl)
    (hRo : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hHookPres : ∀ {st1 st2 : DecodeSt} {hBag : Bag} (mH : Mem 64),
      HookInv st1 hBag mH → lkDecodeModel.PreservesRoots st1 st2 hBag →
      (∀ q, 0 < needRoots q → ∀ v, lkDecodeModel.den st1 q v → lkDecodeModel.den st2 q v) →
      HookInv st2 hBag mH)
    (hHookPresEx : ∀ {st1 st2 : DecodeSt} {hBag : Bag} {bad : BitVec 64} (mH : Mem 64),
      HookInv st1 hBag mH → lkDecodeModel.PreservesRootsExcept st1 st2 hBag bad →
      bad ∉ mH →
      (∀ q, 0 < needRoots q → ∀ v, lkDecodeModel.den st1 q v → lkDecodeModel.den st2 q v) →
      HookInv st2 hBag mH)
    (hAddDecl : ∀ (envRaw stRaw declPtr ctxRaw opsRaw : BitVec 64) (cCap oCap : Nat) (d : LkDecl)
        (st : DecodeSt) (restRoots hBag : Bag)
        (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
        (F_frame : Mem 64 → Prop) (m : Mem 64),
      rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d →
      sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw tcData →
      (∀ q, 0 < needRoots q → 0 < restRoots q) →
      lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
      lkDecodeModel.rawLive st ctxRaw 40 cCap →
      lkDecodeModel.rawLive st opsRaw 56 oCap →
      ctxRaw ≠ opsRaw →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ HookInv st hBag ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
        lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m →
      lkCps S_addDecl (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) (fun (_rc, ()) m' =>
        ∃ (st' : DecodeSt) (ex' hBag' : Bag)
          (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
          (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
          (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
          LkDecodePreservesOn st st' restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
              KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
          sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
          (lkDecodeModel.inv rt st'
              (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
            envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ HookInv st' hBag' ⋆
            lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
            lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m') m) :
    SfDeclStepTotalSafe
      (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec S_addDecl)
      (fun _ => True) sfSafeEnvInv sfSafeTcInv needRoots rt hooks HookInv KeepRawHook :=
  lkSfV2CheckDeclHooks_total_safe
    lkSfV2DeclDepthNoMDataSpec_mono lkSfV2CheckStd3DeclSpec_mono hAdM hRo
    (fun hTc hpr => sfSafeTcInv_preserve hTc (LkDecodePreservesOn.of_preservesRoots
      (KeepRaw := fun _ => False) hpr))
    (fun hTc hpr => sfSafeTcInv_preserve hTc (LkDecodePreservesOn.of_preservesRootsExcept
      (KeepRaw := fun _ => False) hpr False.elim))
    hHookPres hHookPresEx
    (fun st declPtr d roots R m hrt hden _ hm =>
      lkSfV2DeclDepthNoMDataSpec_hGdSafe st declPtr d roots R m hrt hden hm)
    (fun st envRaw declPtr d envData roots R m hrt henv hEnv hden _ hm =>
      lkSfV2CheckStd3DeclSpec_hS3Safe st envRaw declPtr d envData roots R m hrt henv hEnv hden hm)
    (fun envRaw stRaw declPtr ctxRaw opsRaw cCap oCap d st restRoots hBag envData tcData F m
        hrt henv hst hSup _ hEnv hTc hNeed hden hrootD hctx hops hne hm =>
      hAddDecl envRaw stRaw declPtr ctxRaw opsRaw cCap oCap d st restRoots hBag envData tcData F m
        hrt henv hst hSup hEnv hTc hNeed hden hrootD hctx hops hne hm)

/-! ## 3. Mode-V `lkSfV2ModeVBlkInv` Preservation Lemmas for `lkSfV2CheckDeclHooks_total_safe` -/

/-- Preservation of `lkSfV2ModeVBlkInv sfSafeTcInv` across any `PreservesRoots` step
preserving `sfModeVRootsBag` denotations! -/
theorem lkSfV2ModeVBlkInv_preservesRoots
    {rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {st1 st2 : DecodeSt} {hBag : Bag} {mH : Mem 64}
    (hInv : lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb
      pExec pes mvM st1 hBag mH)
    (hpr : lkDecodeModel.PreservesRoots st1 st2 hBag)
    (hden : ∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw cs pes q →
      ∀ v, lkDecodeModel.den st1 q v → lkDecodeModel.den st2 q v) :
    lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb
      pExec pes mvM st2 hBag mH := by
  have hloc : SfMvTcInvLocal rt blk sfSafeTcInv := sfSafeTcInv_mvLocal rt blk
  have hR : SfModeVRootsIn rsl ev roH pm cw cs pes (sfModeVRootsBag rsl ev roH pm cw cs pes) :=
    fun _ h => h
  exact lkSfV2ModeVBlkInv_local hloc hR hInv
    ⟨fun q v hq hv => by
      by_cases h1 : 0 < hBag q
      · exact hpr.1 q v h1 hv
      · exact hden q (by dsimp only [bagAdd] at hq; omega) v hv,
     fun q sz cap _ hl => hpr.2 q sz cap hl⟩

/-- Preservation of `lkSfV2ModeVBlkInv sfSafeTcInv` across any `PreservesRootsExcept` step
whose freed raw pointer `bad` is disjoint from `mH` (`bad ∉ mH`). -/
theorem lkSfV2ModeVBlkInv_preservesRootsExcept
    {rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb pExec bad : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {st1 st2 : DecodeSt} {hBag : Bag} {mH : Mem 64}
    (hInv : lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb
      pExec pes mvM st1 hBag mH)
    (hpr : lkDecodeModel.PreservesRootsExcept st1 st2 hBag bad)
    (hnotMem : bad ∉ mH)
    (hden : ∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw cs pes q →
      ∀ v, lkDecodeModel.den st1 q v → lkDecodeModel.den st2 q v) :
    lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb
      pExec pes mvM st2 hBag mH := by
  have hloc : SfMvTcInvLocal rt blk sfSafeTcInv := sfSafeTcInv_mvLocal rt blk
  have hR : SfModeVRootsIn rsl ev roH pm cw cs pes (sfModeVRootsBag rsl ev roH pm cw cs pes) :=
    fun _ h => h
  exact lkSfV2ModeVBlkInv_local hloc hR hInv
    ⟨fun q v hq hv => by
      by_cases h1 : 0 < hBag q
      · exact hpr.1 q v h1 hv
      · exact hden q (by dsimp only [bagAdd] at hq; omega) v hv,
     fun q sz cap hqM hl => hpr.2 q sz cap (fun hEq => hnotMem (hEq ▸ hqM)) hl⟩

/-! ## 4. Direct `wpRoInd` Disjointness Preservation & `sfCanonΓL1` 4-Callee `RoDisj` Lift -/

/-- Every function in `sfCanonΓL1 lkSfRtLiveMod ro` preserves mutable-vs-`.rodata` disjointness
(`m.inter ro.mem = ∅ → m'.inter ro.mem = ∅`). -/
theorem sfCanonΓL1_preserves_roDisj (ro : RoState) {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : sfCanonΓL1 lkSfRtLiveMod ro f as bs xs m Q X) (hd : m.inter ro.mem = ∅) :
    sfCanonΓL1 lkSfRtLiveMod ro f as bs xs m (fun r m' => Q r m' ∧ m'.inter ro.mem = ∅) X :=
  cw_sfCanonΓL1_preserves_roDisj ro h hd

/-- Direct `lkSfV2RoDisjSpec ro.mem` lifter on `sfCanonΓL1 lkSfRtLiveMod ro` for any mutable
Layer-1 spec `S` (`0` extra hypotheses!). -/
theorem sfCanonΓL1_has_roDisj_of_has (ro : RoState) {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfCanonΓL1 lkSfRtLiveMod ro).Has f S) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f (lkSfV2RoDisjSpec ro.mem S) :=
  fun xs m _ X ⟨hd, hs⟩ =>
    cw_sfCanonΓL1_mono_post ro (sfCanonΓL1_preserves_roDisj ro (h xs m _ X hs) hd)
      (fun _ _ ⟨hp, hd'⟩ => hp hd')

/-- All `4` mutable `lkSfV2RoDisjSpec` driver obligations (`lk_rt_init`, `lk_rt_add_region`,
`c0_mheap_malloc`, `lk_sf_decode_file`) directly discharged inside `sfCanonΓL1 lkSfRtLiveMod ro`
with `0` hypotheses! -/
theorem sfCanonΓL1_has_4_roDisj (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rt_add_region"
      (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec) ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "c0_mheap_malloc"
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)) :=
  let hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  ⟨sfCanonΓL1_has_roDisj_of_has ro (sfCanonΓL1_has_rt_init ro hnd),
   sfCanonΓL1_has_roDisj_of_has ro (sfCanonΓL1_has_rt_add_region ro hnd),
   sfCanonΓL1_has_roDisj_of_has ro (sfCanonΓL1_has_mheap_malloc ro hnd),
   sfCanonΓL1_has_roDisj_of_has ro (sfCanonΓL1_has_decode_file_univ ro hnd)⟩

/-! ## 5. Real-Compiled `sfV2RoFramedGateEnv` & MR 132 Gate Soundness Bridges -/

/-- Real-compiled Layer-1 + MR 132 gate environment (`sfV2Std3GateFns` layered via `foldFnEnv`
over `sfV2RoFramedL1 ro`): simultaneously provides BOTH MR 132 gates, ALL `5` `lkSfV2RoDisjSpec`
driver obligations, AND ALL `11` mutable driver & MR 106 leaf specs with `0` hypotheses! -/
@[expose] def sfV2RoFramedGateEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  foldFnEnv ro Ψ (sfV2RoFramedL1 ro) sfV2Std3GateFns

private theorem cw_foldFnEnv_mono {ro1 ro2 : RoState} {Ψ : CodeSpecEnv} {Γ1 Γ2 : Env}
    {fs : List Fn}
    (hro : RoState.CodeExtends ro1 ro2) (hΓ : Env.le Γ1 Γ2) :
    Env.le (foldFnEnv ro1 Ψ Γ1 fs) (foldFnEnv ro2 Ψ Γ2 fs) := by
  induction fs generalizing Γ1 Γ2 with
  | nil =>
    intro g a b xs m Q _ h
    exact hΓ g a b xs m Q (fun _ _ _ _ => False) h
  | cons f fs ih =>
    apply ih
    intro g a b xs m Q X h
    dsimp only [extendFnEnv] at h ⊢
    by_cases hg : g = f.name
    · rw [ite_eq_left hg] at h ⊢
      rcases h with ⟨has, hrs, hwp⟩
      exact ⟨has, hrs, wpRoInd_conseq hro hΓ (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right hg] at h ⊢
      exact hΓ g a b xs m Q _ h

private theorem cw_roCodeExtends_empty (ro : RoState) :
    RoState.CodeExtends RoState.empty ro :=
  ⟨⟨fun _ _ h => by simp [RoState.empty] at h, fun _ _ h => by simp [RoState.empty] at h⟩,
   fun _ _ h => by simp [RoState.empty] at h⟩

private theorem cw_lift_roFramedL1 {ro : RoState} {Ψ : CodeSpecEnv} {g : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : (sfV2RoFramedL1 ro).Has g S)
    (hnin : g ∉ sfV2Std3GateFns.map Fn.name) :
    (sfV2RoFramedGateEnv ro Ψ).Has g S := fun xs m Q X hs => by
  unfold sfV2RoFramedGateEnv
  rw [foldFnEnv_eq_of_not_mem hnin]
  exact sfV2RoFramedL1_xFree ro _ _ _ _ _ _ X _ (h xs m Q X hs)

/-- **Master `sfV2RoFramedGateEnv` Bundle (`0` Hypotheses):**
simultaneously discharges BOTH MR 132 gates (`lk_sf_v2_decl_depth_no_mdata`,
`lk_sf_v2_check_std3_decl`), ALL `5` `lkSfV2RoDisjSpec` driver callees, AND ALL `11` driver +
MR 106 non-inductive leaf specs (`lk_expr_check_structural`, `lk_env_update_clean_single`,
`lk_env_add_quot`) on real compiled `sfV2RoFramedGateEnv ro Ψ`! -/
theorem sfV2RoFramedGateEnv_has_all (ro : RoState) (Ψ : CodeSpecEnv) :
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_sf_v2_check_std3_decl" lkSfV2CheckStd3DeclSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_rt_add_region"
      (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec) ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "c0_mheap_malloc"
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)) ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "c0_mheap_malloc" c0MheapMallocSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "c0_mheap_free" c0MheapFreeSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_env_init" sfEnvInitSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_env_destroy" lkEnvDestroyExtSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_rt_destroy" lkRtDestroySpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_sf_decode_file" sfDecodeFileShortSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_sf_free_mode_v_spec"
      (univFreeModeVSpecSpec lkDecodeModel) ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel) ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_expr_check_structural" lkExprCheckStructuralSafeSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_env_update_clean_single"
      lkEnvUpdateCleanSingleSafeSpec ∧
    (sfV2RoFramedGateEnv ro Ψ).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec := by
  have hG := sfV2Std3GateEnv_has_all RoState.empty Ψ
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hLe : Env.le (sfV2Std3GateEnv RoState.empty Ψ) (sfV2RoFramedGateEnv ro Ψ) :=
    cw_foldFnEnv_mono (cw_roCodeExtends_empty ro) (sfCanonΓL1_empty_le_sfV2RoFramedL1 ro)
  have h5 := sfV2RoFramedL1_has_all5_roDisj ro
  have h11 := sfV2RoFramedL1_has_driver_and_leaves ro
  refine ⟨fun xs m Q X hs => hLe _ _ _ xs m Q X (hG.1 xs m Q X hs),
    fun xs m Q X hs => hLe _ _ _ xs m Q X (hG.2.2.2.2.2 xs m Q X hs),
    cw_lift_roFramedL1 h5.1 (by decide), cw_lift_roFramedL1 h5.2.1 (by decide),
    cw_lift_roFramedL1 h5.2.2.1 (by decide), cw_lift_roFramedL1 h5.2.2.2.1 (by decide),
    cw_lift_roFramedL1 h5.2.2.2.2 (by decide),
    cw_lift_roFramedL1 h11.1 (by decide), cw_lift_roFramedL1 h11.2.1 (by decide),
    cw_lift_roFramedL1 h11.2.2.1 (by decide), cw_lift_roFramedL1 h11.2.2.2.1 (by decide),
    cw_lift_roFramedL1 h11.2.2.2.2.1 (by decide), cw_lift_roFramedL1 h11.2.2.2.2.2.1 (by decide),
    cw_lift_roFramedL1 h11.2.2.2.2.2.2.1 (by decide),
    cw_lift_roFramedL1 h11.2.2.2.2.2.2.2.1 (by decide),
    cw_lift_roFramedL1 h11.2.2.2.2.2.2.2.2.1 (by decide),
    cw_lift_roFramedL1 h11.2.2.2.2.2.2.2.2.2.1 (by decide),
    cw_lift_roFramedL1 h11.2.2.2.2.2.2.2.2.2.2 (by decide)⟩

/-- Passing `lk_sf_v2_check_std3_decl` (`LkDeclStd3GateOk`) unconditionally guarantees
`SfSupportedDecl d` (rejecting `.opaqueDecl` and `.mutualDefnDecl` with `0` extra hyps!). -/
theorem lkDeclStd3GateOk_to_sfSupportedDecl {H : LkHeapMap} {envD : LkDecodeEnvData} {d : LkDecl}
    (h : LkDeclStd3GateOk H envD d) : SfSupportedDecl d := by
  cases d with
  | opaqueDecl _ | mutualDefnDecl _ => exact False.elim h
  | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | inductDecl _ _ _ _ => trivial

/-- Honest soundness bridge from MR 132's runtime `LkDeclStd3GateOk` to `Env.DeclCicBridge`'s
`Std3DeclPolicy env lkenv d`, unconditionally closing `.quotDecl`, `.inductDecl`, `.opaqueDecl`,
`.mutualDefnDecl`, `propext`, and `Classical.choice`, and isolating ONLY the two exact residual
side conditions: `h438` (4.38.0 `Quot.sound` eq-level) and `hNonHook` (non-`Quot*` prelude hook
names `{Eq, Iff, Nonempty, False}` on `.defnDecl`/`.thmDecl`). -/
theorem lkDeclStd3GateOk_to_std3DeclPolicy {H : LkHeapMap} {envD : LkDecodeEnvData}
    {env : LeanQbe.T.Examples.LeanKernel.Spec.VEnv} {lkenv : LkEnv} {d : LkDecl}
    (hGate : LkDeclStd3GateOk H envD d)
    (hRef : LkEnvDataReflectsLkEnv H envD lkenv)
    (h438 : ∀ av u, d = .axDecl av →
      av.toConstantVal.name = lkStrName2 "Quot" "sound" →
      av.toConstantVal.levelParams = [u] →
      LkExprIsQuotSoundTypeAny u av.toConstantVal.type →
      LkExprIsQuotSoundType u av.toConstantVal.type)
    (hNonHook : ∀ nm : LkName,
      ((∃ dv, d = .defnDecl dv ∧ dv.toConstantVal.name = nm) ∨
       (∃ tv, d = .thmDecl tv ∧ tv.toConstantVal.name = nm)) →
      lkNameToVName nm ≠ vNameEq ∧ lkNameToVName nm ≠ vNameIff ∧
      lkNameToVName nm ≠ vNameNonempty ∧ lkNameToVName nm ≠ stdFalseName) :
    Std3DeclPolicy env lkenv d := by
  cases d with
  | opaqueDecl _ | mutualDefnDecl _ => exact False.elim hGate
  | inductDecl _ _ _ _ => exact hGate.1
  | quotDecl =>
    intro iv hFind
    rcases hGate.1 with ⟨iv0, hIvE, hIv⟩
    have hEq := hRef (lkStrName1 "Eq") (.inductInfo iv0) hIvE
    rw [hFind] at hEq
    injection hEq with hCi; injection hCi with hIvEq; subst hIvEq
    exact hIv.2.2.2.2.1
  | axDecl av =>
    exact lkAxiomIsCanonStd3_implies_std3DeclPolicy
      (lkAxiomIsCanonStd3_of_any_438 hGate.1 (fun u => h438 av u rfl)) env lkenv
  | defnDecl dv =>
    obtain ⟨hsafe, hnq, _⟩ := hGate
    have hqV := lkNameNotStdQuot_to_vName hnq
    have hnh := hNonHook dv.toConstantVal.name (Or.inl ⟨dv, rfl, rfl⟩)
    refine ⟨hsafe, fun ty' val' => ?_⟩
    simp only [RespectsStdHooks, declDeclaredNames, List.mem_singleton]
    exact ⟨fun h => absurd h.symm hnh.1, fun h => absurd h.symm hnh.2.1,
      fun h => absurd h.symm hnh.2.2.1, fun h => absurd h.symm hqV.1,
      fun h => absurd h.symm hqV.2.1, fun h => absurd h.symm hnh.2.2.2⟩
  | thmDecl tv =>
    have hqV := lkNameNotStdQuot_to_vName hGate.1
    have hnh := hNonHook tv.toConstantVal.name (Or.inr ⟨tv, rfl, rfl⟩)
    intro ty' val'
    simp only [RespectsStdHooks, declDeclaredNames, List.mem_singleton]
    exact ⟨fun h => absurd h.symm hnh.1, fun h => absurd h.symm hnh.2.1,
      fun h => absurd h.symm hnh.2.2.1, fun h => absurd h.symm hqV.1,
      fun h => absurd h.symm hqV.2.1, fun h => absurd h.symm hnh.2.2.2⟩

/-- Soundness corollary of `lkSfV2DeclDepthNoMDataSpec`: whenever `lk_sf_v2_decl_depth_no_mdata`
accepts (`gd ≠ 2#32 ∧ gd ≠ 0#32`), `gd = 1#32` and every expression in `d` satisfies `M = 0`
(`lkMDataDepth e = 0`), `LkExprEmptyMData e`, and `roExprNamesDepthOk (lkExprToRo e)`. -/
theorem lkSfV2DeclDepthNoMDataSpec_guard_sound {rt declPtr : BitVec 64}
    {st : DecodeSt} {roots : Bag} {d : LkDecl} {R : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (hden : lkDecodeModel.denDecl st declPtr d)
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) :
    lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) (fun (gd, ()) m' =>
      (lkDecodeModel.inv rt st roots ⋆ R) m' ∧
      (gd ≠ 2#32 → gd ≠ 0#32 →
        gd = 1#32 ∧ LkDeclGuardOk 64 d ∧
        ∀ e ∈ lkDeclAllExprs d,
          lkMDataDepth e = 0 ∧ LkExprEmptyMData e ∧ roExprNamesDepthOk (lkExprToRo e))) m := by
  have hnotBad : ¬ (rt = 0#64 ∨ declPtr = 0#64 ∨ (64#64 : BitVec 64) = 0#64) := by
    rintro (h1 | h2 | h3)
    · exact hrtNe h1
    · exact hden.1 h2
    · exact absurd h3 (by decide)
  dsimp only [Env.QuotProofs.lkCps, lkSfV2DeclDepthNoMDataSpec]
  rw [ite_eq_right hnotBad]
  refine ⟨st, roots, d, R, hden.2, hm, fun gd m' hrc hok hm' => ⟨hm', fun hne2 hne0 => ?_⟩⟩
  have h1 : gd = 1#32 := by
    rcases hrc with rfl | rfl | rfl
    · exact absurd rfl hne0
    · rfl
    · exact absurd rfl hne2
  exact ⟨h1, hok h1, fun e he =>
    let ⟨hmd, hemp, hro⟩ := lkDeclGuardOk_no_mdata_all (hok h1) e he
    ⟨hmd, hemp, hro (Nat.le_refl 64)⟩⟩

/-- Direct compiled `Func.wpRoInd` wiring of `lk_sf_v2_check_decl_hooks.body` on any environment
`Γ` extending `sfV2RoFramedGateEnv ro Ψ` with `lk_env_add_decl` backed by MR 106's leaf-safe
`lkEnvAddDeclExtSpec`! -/
theorem lk_sf_v2_check_decl_hooks_wp_of_gates (ro : RoState) (Γ : Env) (Ψ Ψ_ad : CodeSpecEnv)
    (hGateLe : Env.le (sfV2RoFramedGateEnv ro Ψ) Γ)
    (hAd : Γ.Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)) :
    ∀ xs m Q X,
      lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
        c0MheapMallocSpec c0MheapFreeSpec
        (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec) xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_decl_hooks.body xs m Q X := by
  have hAll := sfV2RoFramedGateEnv_has_all ro Ψ
  exact lk_sf_v2_check_decl_hooks_wp ro Γ Ψ
    lkSfV2DeclDepthNoMDataSpec_mono lkSfV2CheckStd3DeclSpec_mono
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkEnvAddDeclExtSpec_mono Ψ_ad lkExprCheckStructuralSafeSpec_mono
      lkEnvUpdateCleanSingleSafeSpec_mono lkEnvAddQuotSafeSpec_mono)
    (fun xs m Q X hs => hGateLe _ _ _ xs m Q X (hAll.1 xs m Q X hs))
    (fun xs m Q X hs => hGateLe _ _ _ xs m Q X (hAll.2.1 xs m Q X hs))
    (fun xs m Q X hs => hGateLe _ _ _ xs m Q X (hAll.2.2.2.2.2.2.2.1 xs m Q X hs))
    (fun xs m Q X hs => hGateLe _ _ _ xs m Q X (hAll.2.2.2.2.2.2.2.2.1 xs m Q X hs))
    hAd

end

#assert_std3 sfV2RoFramedL1
#assert_std3 sfV2RoFramedL1_xFree
#assert_std3 sfV2RoFramedL1_dom
#assert_std3 sfCanonΓL1_empty_le_sfV2RoFramedL1
#assert_std3 sfV2RoFramedL1_has_roDisj
#assert_std3 sfV2RoFramedL1_has_all5_roDisj
#assert_std3 sfV2RoFramedL1_has_driver_and_leaves
#assert_std3 lkSfV2DeclDepthNoMDataSpec_hGdSafe
#assert_std3 lkSfV2CheckStd3DeclSpec_hS3Safe
#assert_std3 lkSfV2CheckDeclHooks_total_safe_of_addDecl
#assert_std3 lkSfV2ModeVBlkInv_preservesRoots
#assert_std3 lkSfV2ModeVBlkInv_preservesRootsExcept
#assert_std3 sfCanonΓL1_preserves_roDisj
#assert_std3 sfCanonΓL1_has_roDisj_of_has
#assert_std3 sfCanonΓL1_has_4_roDisj
#assert_std3 sfV2RoFramedGateEnv
#assert_std3 sfV2RoFramedGateEnv_has_all
#assert_std3 lkDeclStd3GateOk_to_sfSupportedDecl
#assert_std3 lkDeclStd3GateOk_to_std3DeclPolicy
#assert_std3 lkSfV2DeclDepthNoMDataSpec_guard_sound
#assert_std3 lk_sf_v2_check_decl_hooks_wp_of_gates

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
