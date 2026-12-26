/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — RO-Disjointness Preservation & Lift Helpers
(`SingleFile/UnivV2LoopAlignDriverRoDisj`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. `v2Drv_wpRoInd_roDisj_lift` & `v2Drv_foldFnEnv_roDisj_lift`: general RO-disjointness
   (`m.inter ro.mem = ∅`) preservation and environment/code-spec lifting for arbitrary
   well-formed `Func.wpRoInd` and `foldFnEnv` modules.
2. `v2DrvExprNoStackalloc`, `v2DrvBlocksNoStackalloc`, `v2DrvFnNoStackalloc`, and
   `v2Drv_wp_noStackalloc_roDisj_lift`: zero-`stackalloc` `Func.wp` RO-disjointness preservation
   and environment lifting (discharging `lkSfV2TcX64SccCert.sem` and
   `lkSfV2TcX64PlainSccCert.sem`).
3. `v2Drv_has_roDisj_of_pres` & `v2Drv_foldFnEnv_post_mono`: direct `lkSfV2RoDisjSpec` upgrade
   and postcondition monotonicity for `foldFnEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverRoDisj leaked arch imports: {arch.toList}"

private theorem rd_storeMem_inter_empty {roMem m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hd : m.inter roMem = ∅) (hok : storeOk m t a) :
    (storeMem m t a v).inter roMem = ∅ := by
  have hM : (Eq m ⋆ Eq roMem) (m.union roMem) := sep_iff.mpr ⟨m, roMem, rfl, hd, rfl, rfl⟩
  rcases sep_iff.mp (storeMem_frame hM hok v) with ⟨_, _, _, hd', rfl, rfl⟩
  exact hd'

private theorem rd_union_inter_empty {roMem m1 m2 : Mem 64}
    (h1 : m1.inter roMem = ∅) (h2 : m2.inter roMem = ∅) :
    (m1.union m2).inter roMem = ∅ := by
  apply ExtHashMap.ext_getElem?; intro k
  have ha := congrArg (fun mp => mp[k]?) h1
  have hb := congrArg (fun mp => mp[k]?) h2
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at ha hb ⊢
  by_cases hr : k ∈ roMem
  · rw [ite_eq_left hr] at ha hb ⊢
    simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ha, hb]
  · rw [ite_eq_right hr]

private theorem rd_sep_left_inter_empty {roMem m1 m2 m : Mem 64}
    (hu : m1.union m2 = m) (hd : m.inter roMem = ∅) : m1.inter roMem = ∅ := by
  apply ExtHashMap.ext_getElem?; intro k
  have h0 := congrArg (fun mp => mp[k]?) hd
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at h0 ⊢
  by_cases hr : k ∈ roMem
  · rw [ite_eq_left hr] at h0 ⊢
    exact ExtHashMap.getElem?_eq_none fun hk1 => by
      have hkm : k ∈ m := by
        rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hk1
      rw [ExtHashMap.getElem?_eq_some_getElem hkm] at h0; cases h0
  · rw [ite_eq_right hr]

private def rdDiagV (G : Ctx Val Val) : Prop :=
  ∀ p ∈ G, p.2.1 = p.2.2

private theorem rdDiagV_cons {G : Ctx Val Val} {t : Ty} {v : Val t} (hG : rdDiagV G) :
    rdDiagV (⟨t, v, v⟩ :: G) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp'
  · rfl
  · exact hG p hp'

private theorem rdDiagV_zip_self : {ts : List Ty} → (xs : Tup Val ts) → rdDiagV (Tup.zip xs xs)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, xs) => fun p hp => by
    cases hp with
    | head => rfl
    | tail _ hp => exact rdDiagV_zip_self xs p hp

private theorem rdDiagV_zip_append {G : Ctx Val Val} {ts : List Ty} {xs : Tup Val ts}
    (hG : rdDiagV G) : rdDiagV (Tup.zip xs xs ++ G) := fun p hp =>
  (List.mem_append.mp hp).elim (rdDiagV_zip_self xs p) (hG p)

private theorem rdArgRel_eq_val {G : Ctx Val Val} (hG : rdDiagV G) {t : Ty}
    {a₁ a₂ : Arg Val t} (h : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases h with
  | var hm => exact hG _ hm
  | imm _ => rfl

private theorem rdTRel_eq_vals {G : Ctx Val Val} (hG : rdDiagV G) :
    {ts : List Ty} → {as₁ as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → vals as₁ = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs =>
    Prod.ext (rdArgRel_eq_val hG h) (rdTRel_eq_vals hG hs)

private def rdDisjCont {ts : List Ty} (roMem : Mem 64) (J : Cont ts) : Cont ts :=
  fun xs m => m.inter roMem = ∅ → J xs m

private def rdDisjConts (roMem : Mem 64) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (rdDisjCont roMem J, rdDisjConts roMem Js)

private def rdDisjD (roMem : Mem 64) (D : Ctx Cont Cont) : Prop :=
  ∀ p ∈ D, ∀ xs m, m.inter roMem = ∅ → p.2.1 xs m → p.2.2 xs m

private theorem rdDisjD_append_zip (roMem : Mem 64) {D : Ctx Cont Cont} (hD : rdDisjD roMem D) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    rdDisjD roMem (Tup.zip (rdDisjConts roMem Js) Js ++ D)
  | [], (), p, hp => hD p hp
  | _ :: _, (_, Js), p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · intro xs m hd h; exact h hd
    · exact rdDisjD_append_zip roMem hD Js p hp'

mutual
private theorem rd_wpRoInd_roDisj_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty}
    (hΓ : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ₁ p a b xs m P E →
      Ψ₂ p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {G : Ctx Val Val} {D : Ctx Cont Cont} {e₁ e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost}, rdDiagV G → rdDisjD ro.mem D →
      ∀ {m : Mem 64}, m.inter ro.mem = ∅ →
        wpRoInd ro Γ₁ Ψ₁ Q X e₁ m →
        wpRoInd ro Γ₂ Ψ₂ (fun r m' => m'.inter ro.mem = ∅ ∧ Q r m') X e₂ m := by
  cases hwf with
  | let_ hop hk =>
    intro Q X hG hD m hd h
    cases hop with
    | mk code hargs =>
      dsimp only [wpRoInd, Op.wp] at h ⊢; rw [← rdTRel_eq_vals hG hargs]
      exact OpCode.wp_mono code _
        (fun r => rd_wpRoInd_roDisj_aux hΓ hΨ (hk r r) (rdDiagV_zip_append hG) hD hd) h
  | roAddr _ hk =>
    intro Q X hG hD m hd ⟨p, hp, h⟩
    exact ⟨p, hp, rd_wpRoInd_roDisj_aux hΓ hΨ (hk p p) (rdDiagV_cons hG) hD hd h⟩
  | fnAddr _ hk =>
    intro Q X hG hD m hd ⟨p, hp, h⟩
    exact ⟨p, hp, rd_wpRoInd_roDisj_aux hΓ hΨ (hk p p) (rdDiagV_cons hG) hD hd h⟩
  | load _ ha hk =>
    intro Q X hG hD m hd ⟨v, hv, h⟩
    rw [rdArgRel_eq_val hG ha] at hv
    exact ⟨v, hv, rd_wpRoInd_roDisj_aux hΓ hΨ (hk v v) (rdDiagV_cons hG) hD hd h⟩
  | store hv ha hk =>
    intro Q X hG hD m hd ⟨hok, h⟩
    rw [rdArgRel_eq_val hG ha] at hok; rw [rdArgRel_eq_val hG hv, rdArgRel_eq_val hG ha] at h
    exact ⟨hok, rd_wpRoInd_roDisj_aux hΓ hΨ hk hG hD (rd_storeMem_inter_empty hd hok) h⟩
  | call _ hargs hk =>
    intro Q X hG hD m hd ⟨P, E, hc, hP, hE⟩
    rw [rdTRel_eq_vals hG hargs] at hc
    exact ⟨fun r m' => m'.inter ro.mem = ∅ ∧ P r m', E, hΓ _ _ _ _ m P E hd hc,
      fun r m' ⟨hd', hr⟩ => rd_wpRoInd_roDisj_aux hΓ hΨ (hk r r) (rdDiagV_zip_append hG) hD
        hd' (hP r m' hr), hE⟩
  | callTable _ hidx hargs hk =>
    intro Q X hG hD m hd ⟨f, hf, P, E, hc, hP, hE⟩
    rw [rdArgRel_eq_val hG hidx] at hf; rw [rdTRel_eq_vals hG hargs] at hc
    exact ⟨f, hf, fun r m' => m'.inter ro.mem = ∅ ∧ P r m', E, hΓ _ _ _ _ m P E hd hc,
      fun r m' ⟨hd', hr⟩ => rd_wpRoInd_roDisj_aux hΓ hΨ (hk r r) (rdDiagV_zip_append hG) hD
        hd' (hP r m' hr), hE⟩
  | callInd hfn hargs hk =>
    intro Q X hG hD m hd ⟨P, E, hc, hP, hE⟩
    rw [rdArgRel_eq_val hG hfn, rdTRel_eq_vals hG hargs] at hc
    exact ⟨fun r m' => m'.inter ro.mem = ∅ ∧ P r m', E, hΨ _ _ _ _ m P E hd hc,
      fun r m' ⟨hd', hr⟩ => rd_wpRoInd_roDisj_aux hΓ hΨ (hk r r) (rdDiagV_zip_append hG) hD
        hd' (hP r m' hr), hE⟩
  | @stackalloc _ _ _ _ _ _ _ _ _ hbody hk =>
    intro Q X hG hD m hd ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdBs m_all hmAll done hdone => ?_⟩
    have hdAll : m_all.inter ro.mem = ∅ := by
      obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hmAll; subst h1; subst h2
      rw [← hu]; exact rd_union_inter_empty hd hdBs
    have hD1 : rdDisjD ro.mem [⟨_, rdDisjCont ro.mem done, done⟩] := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · intro xs mx hdx hx; exact hx hdx
      · cases hq'
    have hbody1 := h p bs hal hlen hdBs m_all hmAll (rdDisjCont ro.mem done)
      (fun res m_out ⟨m', hm', hk'⟩ hdOut =>
        hdone res m_out ⟨m', hm',
          rd_wpRoInd_roDisj_aux hΓ hΨ (hk res res) (rdDiagV_zip_append hG) hD
            (by obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp hm'; subst h1
                exact rd_sep_left_inter_empty hu hdOut) hk'⟩)
    exact wpRoInd_mono (fun r m_out ⟨hdOut, m', hm', hq⟩ =>
      ⟨m', hm', by obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp hm'; subst h1
                   exact rd_sep_left_inter_empty hu hdOut, hq⟩)
      (fun _ _ _ _ hx => hx) _ m_all
      (rd_wpRoInd_roDisj_aux hΓ hΨ (hbody p p (rdDisjCont ro.mem done) done)
        (rdDiagV_cons hG) hD1 hdAll hbody1)
  | jnz hc ht he =>
    intro Q X hG hD m hd ⟨h1, h2⟩
    rw [rdArgRel_eq_val hG hc] at h1 h2
    exact ⟨fun c => rd_wpRoInd_roDisj_aux hΓ hΨ ht hG hD hd (h1 c),
      fun c => rd_wpRoInd_roDisj_aux hΓ hΨ he hG hD hd (h2 c)⟩
  | jump hj hargs =>
    intro Q X hG hD m hd h
    dsimp only [wpRoInd] at h ⊢; rw [rdTRel_eq_vals hG hargs] at h; exact hD _ hj _ m hd h
  | ret hargs =>
    intro Q X hG _ m hd h
    dsimp only [wpRoInd] at h ⊢; rw [rdTRel_eq_vals hG hargs] at h; exact ⟨hd, h⟩
  | exit _ hargs =>
    intro Q X hG _ m _ h
    dsimp only [wpRoInd] at h ⊢; rw [rdTRel_eq_vals hG hargs] at h; exact h
  | hlt => intro _ _ _ _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    intro Q X hG hD m hd h Js hcl
    let Js1 := rdDisjConts ro.mem Js
    have hD1 := rdDisjD_append_zip ro.mem hD Js
    refine rd_wpRoInd_roDisj_aux hΓ hΨ (hk Js1 Js) hG hD1 hd (h Js1 ?_)
    exact rd_wpRoInd_roDisj_blocks hΓ hΨ (hbs Js1 Js) hG hD1 hcl

private theorem rd_wpRoInd_roDisj_blocks {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty}
    (hΓ : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ₁ p a b xs m P E →
      Ψ₂ p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {G : Ctx Val Val} {D : Ctx Cont Cont} {sig : List (List Ty)}
    {bs₁ bs₂ : Blocks Val Cont rs sig} (hwfb : WfB G D bs₁ bs₂) :
    ∀ {Q : Post rs} {X : XPost} {Js : Tup Cont sig}, rdDiagV G → rdDisjD ro.mem D →
      ClosedRoInd ro Γ₂ Ψ₂ (fun r m' => m'.inter ro.mem = ∅ ∧ Q r m') X bs₂ Js →
      ClosedRoInd ro Γ₁ Ψ₁ Q X bs₁ (rdDisjConts ro.mem Js) := by
  cases hwfb with
  | nil => intro _ _ _ _ _ _; trivial
  | cons hb hbs =>
    intro Q X ⟨J, Js'⟩ hG hD ⟨hJ, hJs⟩
    exact ⟨fun xs m h hd => hJ xs m
        (rd_wpRoInd_roDisj_aux hΓ hΨ (hb xs xs) (rdDiagV_zip_append hG) hD hd h),
      rd_wpRoInd_roDisj_blocks hΓ hΨ hbs hG hD hJs⟩
end

mutual
/-- Decidable syntactic check that an IL expression contains zero `.stackalloc` nodes. -/
@[expose] public def v2DrvExprNoStackalloc {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k => v2DrvExprNoStackalloc (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k | .load _ _ k => v2DrvExprNoStackalloc (k ())
  | .store _ _ k => v2DrvExprNoStackalloc k
  | .call _ _ k _ | .callTable _ _ _ k | .callInd _ _ k =>
      v2DrvExprNoStackalloc (k (Tup.units _))
  | .stackalloc _ _ _ _ => false
  | .jnz _ t e => v2DrvExprNoStackalloc t && v2DrvExprNoStackalloc e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bs k => v2DrvBlocksNoStackalloc (bs (Tup.units _)) &&
      v2DrvExprNoStackalloc (k (Tup.units _))

/-- Decidable syntactic check that a block group contains zero `.stackalloc` nodes. -/
@[expose] public def v2DrvBlocksNoStackalloc {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | [], .nil => true
  | _ :: _, .cons b bs => v2DrvExprNoStackalloc (b (Tup.units _)) &&
      v2DrvBlocksNoStackalloc bs
end

/-- Decidable syntactic check that a function contains zero `.stackalloc` nodes. -/
@[expose] public def v2DrvFnNoStackalloc (f : Fn) : Bool :=
  v2DrvExprNoStackalloc (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))

mutual
private theorem rd_wp_noStackalloc_roDisj_aux {roMem : Mem 64} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E)
    {G : Ctx Val Val} {D : Ctx Cont Cont} {e₁ e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {G0 : Ctx Val (fun _ => Unit)} {D0 : Ctx Cont (fun _ => Unit)}
      {e0 : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G0 D0 e₁ e0 → v2DrvExprNoStackalloc e0 = true →
      ∀ {Q : Post rs} {X : XPost}, rdDiagV G → rdDisjD roMem D →
        ∀ {m : Mem 64}, m.inter roMem = ∅ →
          wp Γ₁ Q X e₁ m →
          wp Γ₂ (fun r m' => m'.inter roMem = ∅ ∧ Q r m') X e₂ m := by
  cases hwf with
  | let_ hop hk =>
    intro G0 D0 e0 hwf0 hno Q X hG hD m hd h
    cases hwf0 with
    | let_ _ hk0 =>
      cases hop with
      | mk code hargs =>
        dsimp only [wp, Op.wp] at h ⊢; rw [← rdTRel_eq_vals hG hargs]
        exact OpCode.wp_mono code _
          (fun r => rd_wp_noStackalloc_roDisj_aux hΓ (hk r r) (hk0 r (Tup.units _)) hno
            (rdDiagV_zip_append hG) hD hd) h
  | roAddr _ _ | fnAddr _ _ | callInd _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ h; exact False.elim h
  | load _ ha hk =>
    intro G0 D0 e0 hwf0 hno Q X hG hD m hd ⟨v, hv, h⟩
    cases hwf0 with
    | load _ _ hk0 =>
      rw [rdArgRel_eq_val hG ha] at hv
      exact ⟨v, hv, rd_wp_noStackalloc_roDisj_aux hΓ (hk v v) (hk0 v ()) hno
        (rdDiagV_cons hG) hD hd h⟩
  | store hv ha hk =>
    intro G0 D0 e0 hwf0 hno Q X hG hD m hd ⟨hok, h⟩
    cases hwf0 with
    | store _ _ hk0 =>
      rw [rdArgRel_eq_val hG ha] at hok; rw [rdArgRel_eq_val hG hv, rdArgRel_eq_val hG ha] at h
      exact ⟨hok, rd_wp_noStackalloc_roDisj_aux hΓ hk hk0 hno hG hD
        (rd_storeMem_inter_empty hd hok) h⟩
  | call _ hargs hk =>
    intro G0 D0 e0 hwf0 hno Q X hG hD m hd ⟨P, E, hc, hP, hE⟩
    cases hwf0 with
    | call _ _ hk0 =>
      rw [rdTRel_eq_vals hG hargs] at hc
      exact ⟨fun r m' => m'.inter roMem = ∅ ∧ P r m', E, hΓ _ _ _ _ m P E hd hc,
        fun r m' ⟨hd', hr⟩ => rd_wp_noStackalloc_roDisj_aux hΓ (hk r r) (hk0 r (Tup.units _))
          hno (rdDiagV_zip_append hG) hD hd' (hP r m' hr), hE⟩
  | callTable _ hidx hargs hk =>
    intro G0 D0 e0 hwf0 hno Q X hG hD m hd ⟨f, hf, P, E, hc, hP, hE⟩
    cases hwf0 with
    | callTable _ _ _ hk0 =>
      rw [rdArgRel_eq_val hG hidx] at hf; rw [rdTRel_eq_vals hG hargs] at hc
      exact ⟨f, hf, fun r m' => m'.inter roMem = ∅ ∧ P r m', E, hΓ _ _ _ _ m P E hd hc,
        fun r m' ⟨hd', hr⟩ => rd_wp_noStackalloc_roDisj_aux hΓ (hk r r) (hk0 r (Tup.units _))
          hno (rdDiagV_zip_append hG) hD hd' (hP r m' hr), hE⟩
  | stackalloc _ _ =>
    intro G0 D0 e0 hwf0 hno
    cases hwf0; simp [v2DrvExprNoStackalloc] at hno
  | jnz hc ht he =>
    intro G0 D0 e0 hwf0 hno Q X hG hD m hd ⟨h1, h2⟩
    cases hwf0 with
    | jnz _ ht0 he0 =>
      simp only [v2DrvExprNoStackalloc, Bool.and_eq_true] at hno
      rw [rdArgRel_eq_val hG hc] at h1 h2
      exact ⟨fun c => rd_wp_noStackalloc_roDisj_aux hΓ ht ht0 hno.1 hG hD hd (h1 c),
        fun c => rd_wp_noStackalloc_roDisj_aux hΓ he he0 hno.2 hG hD hd (h2 c)⟩
  | jump hj hargs =>
    intro _ _ _ _ _ Q X hG hD m hd h
    dsimp only [wp] at h ⊢; rw [rdTRel_eq_vals hG hargs] at h; exact hD _ hj _ m hd h
  | ret hargs =>
    intro _ _ _ _ _ Q X hG _ m hd h
    dsimp only [wp] at h ⊢; rw [rdTRel_eq_vals hG hargs] at h; exact ⟨hd, h⟩
  | exit _ hargs =>
    intro _ _ _ _ _ Q X hG _ m _ h
    dsimp only [wp] at h ⊢; rw [rdTRel_eq_vals hG hargs] at h; exact h
  | hlt => intro _ _ _ _ _ _ _ _ _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    intro G0 D0 e0 hwf0 hno Q X hG hD m hd h Js hcl
    cases hwf0 with
    | group hbs0 hk0 =>
      simp only [v2DrvExprNoStackalloc, Bool.and_eq_true] at hno
      let Js1 := rdDisjConts roMem Js
      have hD1 := rdDisjD_append_zip roMem hD Js
      refine rd_wp_noStackalloc_roDisj_aux hΓ (hk Js1 Js) (hk0 Js1 (Tup.units _)) hno.2
        hG hD1 hd (h Js1 ?_)
      exact rd_wp_noStackalloc_roDisj_blocks hΓ (hbs Js1 Js) (hbs0 Js1 (Tup.units _)) hno.1
        hG hD1 hcl

private theorem rd_wp_noStackalloc_roDisj_blocks {roMem : Mem 64} {Γ₁ Γ₂ : Env} {rs : List Ty}
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E)
    {G : Ctx Val Val} {D : Ctx Cont Cont} {sig : List (List Ty)}
    {bs₁ bs₂ : Blocks Val Cont rs sig} (hwfb : WfB G D bs₁ bs₂) :
    ∀ {G0 : Ctx Val (fun _ => Unit)} {D0 : Ctx Cont (fun _ => Unit)}
      {bs0 : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G0 D0 bs₁ bs0 → v2DrvBlocksNoStackalloc bs0 = true →
      ∀ {Q : Post rs} {X : XPost} {Js : Tup Cont sig}, rdDiagV G → rdDisjD roMem D →
        Closed Γ₂ (fun r m' => m'.inter roMem = ∅ ∧ Q r m') X bs₂ Js →
        Closed Γ₁ Q X bs₁ (rdDisjConts roMem Js) := by
  cases hwfb with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _; trivial
  | cons hb hbs =>
    intro G0 D0 bs0 hwf0 hno Q X ⟨J, Js'⟩ hG hD ⟨hJ, hJs⟩
    cases hwf0 with
    | cons hb0 hbs0 =>
      simp only [v2DrvBlocksNoStackalloc, Bool.and_eq_true] at hno
      exact ⟨fun xs m h hd => hJ xs m
          (rd_wp_noStackalloc_roDisj_aux hΓ (hb xs xs) (hb0 xs (Tup.units _)) hno.1
            (rdDiagV_zip_append hG) hD hd h),
        rd_wp_noStackalloc_roDisj_blocks hΓ hbs hbs0 hno.2 hG hD hJs⟩
end

public section

/-- **General `wpRoInd` RO-Disjointness Lift (`v2Drv_wpRoInd_roDisj_lift`):**
every well-formed `Func.wpRoInd ro` preserves `m.inter ro.mem = ∅` and lifts `Γ₁, Ψ₁` to
`Γ₂, Ψ₂` whenever callees preserve `m.inter ro.mem = ∅`. -/
theorem v2Drv_wpRoInd_roDisj_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    (hΓ : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ₁ p a b xs m P E →
      Ψ₂ p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hd : m.inter ro.mem = ∅) (h : Func.wpRoInd ro Γ₁ Ψ₁ f xs m Q X) :
    Func.wpRoInd ro Γ₂ Ψ₂ f xs m (fun r m' => m'.inter ro.mem = ∅ ∧ Q r m') X :=
  rd_wpRoInd_roDisj_aux hΓ hΨ (hwf Val Val Cont Cont xs xs)
    (rdDiagV_zip_self xs) (fun _ hp => nomatch hp) hd h

/-- **General `foldFnEnv` RO-Disjointness Lift (`v2Drv_foldFnEnv_roDisj_lift`):**
lifts `foldFnEnv ro Ψ₁ Γ₁ fs` into `foldFnEnv ro Ψ₂ Γ₂ fs` while simultaneously proving
`m'.inter ro.mem = ∅` on exit! -/
theorem v2Drv_foldFnEnv_roDisj_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΓ : ∀ g a b xs m P E, m.inter ro.mem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ₁ p a b xs m P E →
      Ψ₂ p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E) :
    ∀ (fs : List Fn), (∀ f ∈ fs, f.Wf) →
      ∀ g a b xs m P E, m.inter ro.mem = ∅ → foldFnEnv ro Ψ₁ Γ₁ fs g a b xs m P E →
        foldFnEnv ro Ψ₂ Γ₂ fs g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E
  | [], _, g, a, b, xs, m, P, _, hd, h => by
    dsimp only [foldFnEnv, List.foldl] at h ⊢; exact hΓ g a b xs m P _ hd h
  | f :: fs, hwf, g, a, b, xs, m, P, E, hd, h => by
    have hfWf : f.Wf := hwf f List.mem_cons_self
    have hstep : ∀ g0 a0 b0 xs0 m0 P0 E0, m0.inter ro.mem = ∅ →
        extendFnEnv ro Ψ₁ Γ₁ f g0 a0 b0 xs0 m0 P0 E0 →
        extendFnEnv ro Ψ₂ Γ₂ f g0 a0 b0 xs0 m0 (fun r m' => m'.inter ro.mem = ∅ ∧ P0 r m') E0 := by
      intro g0 a0 b0 xs0 m0 P0 E0 hd0 h0
      dsimp only [extendFnEnv] at h0 ⊢
      by_cases hnm : g0 = f.name
      · rw [ite_eq_left hnm] at h0 ⊢
        rcases h0 with ⟨ha, hr, hwp⟩; subst ha; subst hr
        exact ⟨rfl, rfl, v2Drv_wpRoInd_roDisj_lift hfWf hΓ hΨ hd0 hwp⟩
      · rw [ite_eq_right hnm] at h0 ⊢
        exact hΓ g0 a0 b0 xs0 m0 P0 _ hd0 h0
    exact v2Drv_foldFnEnv_roDisj_lift hstep hΨ fs (fun g' hg' =>
      hwf g' (List.mem_cons_of_mem _ hg'))
      g a b xs m P E hd h

/-- **General Zero-`stackalloc` `Func.wp` RO-Disjointness Lift
(`v2Drv_wp_noStackalloc_roDisj_lift`):**
every well-formed zero-`stackalloc` `Func.wp` preserves `m.inter roMem = ∅` and lifts `Γ₁` to
`Γ₂`! -/
theorem v2Drv_wp_noStackalloc_roDisj_lift {roMem : Mem 64} {Γ₁ Γ₂ : Env}
    {f : Fn} (hwf : f.Wf) (hno : v2DrvFnNoStackalloc f = true)
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (hd : m.inter roMem = ∅) (h : Func.wp Γ₁ f.body xs m Q X) :
    Func.wp Γ₂ f.body xs m (fun r m' => m'.inter roMem = ∅ ∧ Q r m') X :=
  rd_wp_noStackalloc_roDisj_aux hΓ (hwf Val Val Cont Cont xs xs)
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units f.as)) hno
    (rdDiagV_zip_self xs) (fun _ hp => nomatch hp) hd h

/-- Direct `lkSfV2RoDisjSpec` upgrade for any function in an RO-disjointness-preserving env! -/
theorem v2Drv_has_roDisj_of_pres {roMem : Mem 64} {Γ : Env}
    (hPres : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ g a b xs m P E →
      Γ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E)
    (hMono : ∀ g a b xs m P Q E, Γ g a b xs m P E → (∀ r m', P r m' → Q r m') → Γ g a b xs m Q E)
    {f : Sym} {as bs : List Ty} {S : Spec as bs} (h : Γ.Has f S) :
    Γ.Has f (fun xs m Q X => m.inter roMem = ∅ ∧
      S xs m (fun r m' => m'.inter roMem = ∅ → Q r m') X) :=
  fun xs m Q X ⟨hd, hs⟩ =>
    hMono f as bs xs m _ Q X (hPres f as bs xs m _ X hd (h xs m _ X hs))
      fun _ _ ⟨hd', hq⟩ => hq hd'

/-- Postcondition monotonicity for `foldFnEnv`. -/
theorem v2Drv_foldFnEnv_post_mono (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ0 : Env),
      (∀ g a b xs m P Q E, Γ0 g a b xs m P E → (∀ r m', P r m' → Q r m') → Γ0 g a b xs m Q E) →
      ∀ g a b xs m P Q E, foldFnEnv ro Ψ Γ0 fs g a b xs m P E → (∀ r m', P r m' → Q r m') →
        foldFnEnv ro Ψ Γ0 fs g a b xs m Q E
  | [], Γ0, hM, g, a, b, xs, m, P, Q, _, h, hi => by
    dsimp only [foldFnEnv, List.foldl] at h ⊢; exact hM g a b xs m P Q _ h hi
  | f :: tl, Γ0, hM, g, a, b, xs, m, P, Q, E, h, hi =>
    v2Drv_foldFnEnv_post_mono ro Ψ tl (extendFnEnv ro Ψ Γ0 f)
      (fun g0 a0 b0 xs0 m0 P0 Q0 _ h0 hi0 => by
        dsimp only [extendFnEnv] at h0 ⊢
        by_cases hnm : g0 = f.name
        · rw [ite_eq_left hnm] at h0 ⊢
          rcases h0 with ⟨ha, hr, hwp⟩; subst ha; subst hr
          exact ⟨rfl, rfl, wpRoInd_mono hi0 (fun _ _ _ _ hx => hx) _ m0 hwp⟩
        · rw [ite_eq_right hnm] at h0 ⊢; exact hM g0 a0 b0 xs0 m0 P0 Q0 _ h0 hi0)
      g a b xs m P Q E h hi

end

#assert_std3 v2DrvExprNoStackalloc
#assert_std3 v2DrvBlocksNoStackalloc
#assert_std3 v2DrvFnNoStackalloc
#assert_std3 v2Drv_wpRoInd_roDisj_lift
#assert_std3 v2Drv_foldFnEnv_roDisj_lift
#assert_std3 v2Drv_wp_noStackalloc_roDisj_lift
#assert_std3 v2Drv_has_roDisj_of_pres
#assert_std3 v2Drv_foldFnEnv_post_mono

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
