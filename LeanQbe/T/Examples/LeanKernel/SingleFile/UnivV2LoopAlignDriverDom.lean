/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Native.CtMem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Domain-Preservation & Allocator-Disjointness Helpers
(`SingleFile/UnivV2LoopAlignDriverDom`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. `dtDomPresSpec`, `dtDomPresSpec_mono`, `dt_sfCanonΓL1_preserves_dom`, and
   `dt_sfCanonΓL1_has_domPres`: proves every function in `sfCanonΓL1 lkSfRtLiveMod ro` preserves
   exact memory domain (`∀ k, k ∈ m' ↔ k ∈ m`) across loads, stores, and `stackalloc`s.
2. `dt_multiHeapInv_not_mem_of_live` and `dt_lkDecodeZone_ext_not_mem`: proves any live `raw`
   pointer `q` (`raw q = some c`) lies strictly outside `LkDecodeZoneData.mem` (both `MultiHeapInv`
   and all internal runtime/object/del-stack/mpz footprints).
3. `dt_fixedDom_framed_peel`: generic `LkExtFramed` peeling lemma for fixed-domain frames.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverDom

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.QuotProofs (SpecMono)
open SingleFile.Kernel SingleFile.FullWpCanon SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivAddDeclIndWpBase (region_mem_iff)
open SingleFile.UnivV2LoopAlignDriverLoopStepBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverDom leaked arch imports: {arch.toList}"

/-! ## 1. Exact Memory-Domain Preservation (`sfCanonΓL1 lkSfRtLiveMod ro`) -/

private theorem dt_storeMem_mem_iff {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hok : storeOk m t a) (k : BitVec 64) :
    k ∈ storeMem m t a v ↔ k ∈ m := by
  obtain ⟨i, hi⟩ := hok
  exact storeInt_mem_iff (by simp [hi]) k

private def dtDiagV (G : Ctx Val Val) : Prop :=
  ∀ p ∈ G, p.2.1 = p.2.2

private theorem dtDiagV_cons {G : Ctx Val Val} {t : Ty} {v : Val t} (hG : dtDiagV G) :
    dtDiagV (⟨t, v, v⟩ :: G) := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp'
  · rfl
  · exact hG p hp'

private theorem dtDiagV_zip_self : {ts : List Ty} → (xs : Tup Val ts) → dtDiagV (Tup.zip xs xs)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, xs) => fun p hp => by
    cases hp with
    | head => rfl
    | tail _ hp => exact dtDiagV_zip_self xs p hp

private theorem dtDiagV_zip_append {G : Ctx Val Val} {ts : List Ty} {xs : Tup Val ts}
    (hG : dtDiagV G) : dtDiagV (Tup.zip xs xs ++ G) := fun p hp =>
  (List.mem_append.mp hp).elim (dtDiagV_zip_self xs p) (hG p)

private theorem dtArgRel_eq_val {G : Ctx Val Val} (hG : dtDiagV G) {t : Ty}
    {a₁ a₂ : Arg Val t} (h : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases h with
  | var hm => exact hG _ hm
  | imm _ => rfl

private theorem dtTRel_eq_vals {G : Ctx Val Val} (hG : dtDiagV G) :
    {ts : List Ty} → {as₁ as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → vals as₁ = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs =>
    Prod.ext (dtArgRel_eq_val hG h) (dtTRel_eq_vals hG hs)

private def dtDomCont {ts : List Ty} (S : BitVec 64 → Prop) (J : Cont ts) : Cont ts :=
  fun xs m => (∀ k, k ∈ m ↔ S k) → J xs m

private def dtDomConts (S : BitVec 64 → Prop) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (dtDomCont S J, dtDomConts S Js)

private def dtDomD (S : BitVec 64 → Prop) (D : Ctx Cont Cont) : Prop :=
  ∀ p ∈ D, ∀ xs m, (∀ k, k ∈ m ↔ S k) → p.2.1 xs m → p.2.2 xs m

private theorem dtDomD_append_zip (S : BitVec 64 → Prop) {D : Ctx Cont Cont} (hD : dtDomD S D) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    dtDomD S (Tup.zip (dtDomConts S Js) Js ++ D)
  | [], (), p, hp => hD p hp
  | _ :: _, (_, Js), p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · intro xs m hS h; exact h hS
    · exact dtDomD_append_zip S hD Js p hp'

private theorem dt_stack_unframe_dom {S : BitVec 64 → Prop} {p : BitVec 64} {sz : Nat}
    {bs : List UInt8} {m m_all m_out m' : Mem 64}
    (hlen : bs.length = sz)
    (hS : ∀ k, k ∈ m ↔ S k)
    (hmAll : (Eq m ⋆ Eq (bs.At p)) m_all)
    (hOut : ∀ k, k ∈ m_out ↔ (S k ∨ k ∈ bs.At p))
    (hm' : (Eq m' ⋆ region p sz) m_out) :
    ∀ k, k ∈ m' ↔ S k := by
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hmAll
  subst h1; subst h2
  obtain ⟨mr, ms, hu2, hd2, hr, hReg⟩ := sep_iff.mp hm'
  subst hr
  have hSame : ∀ k, k ∈ ms ↔ k ∈ bs.At p := fun k => by
    rw [region_mem_iff hReg k, mem_At_iff, hlen]
  have hDisjS : ∀ k, S k → k ∉ bs.At p := fun k hk hIn => by
    have hkm : k ∈ m := (hS k).mpr hk
    have hi : k ∈ m.inter (bs.At p) := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hkm, hIn⟩
    rw [hd1] at hi; exact ExtHashMap.not_mem_empty hi
  intro k; constructor
  · intro hkr
    have hko : k ∈ m_out := by
      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hkr
    have hkn : k ∉ ms := fun hks => by
      have hi : k ∈ m'.inter ms := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hkr, hks⟩
      rw [hd2] at hi; exact ExtHashMap.not_mem_empty hi
    exact ((hOut k).mp hko).resolve_right (fun hb => hkn ((hSame k).mpr hb))
  · intro hSk
    have hko : k ∈ m_out := (hOut k).mpr (Or.inl hSk)
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hko
    exact hko.resolve_right fun hks => hDisjS k hSk ((hSame k).mp hks)

mutual
private theorem dt_wpRoInd_dom_aux {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    (hΓ : ∀ (S : BitVec 64 → Prop) g a b xs m P E, (∀ k, k ∈ m ↔ S k) → Γ g a b xs m P E →
      Γ g a b xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m') E)
    (hΨ : ∀ (S : BitVec 64 → Prop) p a b xs m P E, (∀ k, k ∈ m ↔ S k) → Ψ p a b xs m P E →
      Ψ p a b xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m') E)
    {G : Ctx Val Val} {D : Ctx Cont Cont} {e₁ e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {S : BitVec 64 → Prop} {Q : Post rs} {X : XPost}, dtDiagV G → dtDomD S D →
      ∀ {m : Mem 64}, (∀ k, k ∈ m ↔ S k) →
        wpRoInd ro Γ Ψ Q X e₁ m →
        wpRoInd ro Γ Ψ (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ Q r m') X e₂ m := by
  cases hwf with
  | let_ hop hk =>
    intro S Q X hG hD m hS h
    cases hop with
    | mk code hargs =>
      dsimp only [wpRoInd, Op.wp] at h ⊢; rw [← dtTRel_eq_vals hG hargs]
      exact OpCode.wp_mono code _
        (fun r => dt_wpRoInd_dom_aux hΓ hΨ (hk r r) (dtDiagV_zip_append hG) hD hS) h
  | roAddr _ hk =>
    intro S Q X hG hD m hS ⟨p, hp, h⟩
    exact ⟨p, hp, dt_wpRoInd_dom_aux hΓ hΨ (hk p p) (dtDiagV_cons hG) hD hS h⟩
  | fnAddr _ hk =>
    intro S Q X hG hD m hS ⟨p, hp, h⟩
    exact ⟨p, hp, dt_wpRoInd_dom_aux hΓ hΨ (hk p p) (dtDiagV_cons hG) hD hS h⟩
  | load _ ha hk =>
    intro S Q X hG hD m hS ⟨v, hv, h⟩
    rw [dtArgRel_eq_val hG ha] at hv
    exact ⟨v, hv, dt_wpRoInd_dom_aux hΓ hΨ (hk v v) (dtDiagV_cons hG) hD hS h⟩
  | store hv ha hk =>
    intro S Q X hG hD m hS ⟨hok, h⟩
    rw [dtArgRel_eq_val hG ha] at hok; rw [dtArgRel_eq_val hG hv, dtArgRel_eq_val hG ha] at h
    exact ⟨hok, dt_wpRoInd_dom_aux hΓ hΨ hk hG hD (fun k =>
      (dt_storeMem_mem_iff hok k).trans (hS k))
      h⟩
  | call _ hargs hk =>
    intro S Q X hG hD m hS ⟨P, E, hc, hP, hE⟩
    rw [dtTRel_eq_vals hG hargs] at hc
    exact ⟨fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m', E, hΓ S _ _ _ _ m P E hS hc,
      fun r m' ⟨hS', hr⟩ => dt_wpRoInd_dom_aux hΓ hΨ (hk r r) (dtDiagV_zip_append hG) hD
        hS' (hP r m' hr), hE⟩
  | callTable _ hidx hargs hk =>
    intro S Q X hG hD m hS ⟨f, hf, P, E, hc, hP, hE⟩
    rw [dtArgRel_eq_val hG hidx] at hf; rw [dtTRel_eq_vals hG hargs] at hc
    exact ⟨f, hf, fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m', E, hΓ S _ _ _ _ m P E hS hc,
      fun r m' ⟨hS', hr⟩ => dt_wpRoInd_dom_aux hΓ hΨ (hk r r) (dtDiagV_zip_append hG) hD
        hS' (hP r m' hr), hE⟩
  | callInd hfn hargs hk =>
    intro S Q X hG hD m hS ⟨P, E, hc, hP, hE⟩
    rw [dtArgRel_eq_val hG hfn, dtTRel_eq_vals hG hargs] at hc
    exact ⟨fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m', E, hΨ S _ _ _ _ m P E hS hc,
      fun r m' ⟨hS', hr⟩ => dt_wpRoInd_dom_aux hΓ hΨ (hk r r) (dtDiagV_zip_append hG) hD
        hS' (hP r m' hr), hE⟩
  | @stackalloc _ _ _ _ _ _ _ _ _ hbody hk =>
    intro S Q X hG hD m hS ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdBs m_all hmAll done hdone => ?_⟩
    let S' : BitVec 64 → Prop := fun k => S k ∨ k ∈ bs.At p
    have hSAll : ∀ k, k ∈ m_all ↔ S' k := fun k => by
      obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hmAll; subst h1; subst h2
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hS k]
    have hD1 : dtDomD S' [⟨_, dtDomCont S' done, done⟩] := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · intro xs mx hSx hx; exact hx hSx
      · cases hq'
    have hbody1 := h p bs hal hlen hdBs m_all hmAll (dtDomCont S' done)
      (fun res m_out ⟨m', hm', hk'⟩ hOut =>
        hdone res m_out ⟨m', hm',
          dt_wpRoInd_dom_aux hΓ hΨ (hk res res) (dtDiagV_zip_append hG) hD
            (dt_stack_unframe_dom hlen hS hmAll hOut hm') hk'⟩)
    exact wpRoInd_mono (fun r m_out ⟨hOut, m', hm', hq⟩ =>
      ⟨m', hm', dt_stack_unframe_dom hlen hS hmAll hOut hm', hq⟩)
      (fun _ _ _ _ hx => hx) _ m_all
      (dt_wpRoInd_dom_aux hΓ hΨ (hbody p p (dtDomCont S' done) done)
        (dtDiagV_cons hG) hD1 hSAll hbody1)
  | jnz hc ht he =>
    intro S Q X hG hD m hS ⟨h1, h2⟩
    rw [dtArgRel_eq_val hG hc] at h1 h2
    exact ⟨fun c => dt_wpRoInd_dom_aux hΓ hΨ ht hG hD hS (h1 c),
      fun c => dt_wpRoInd_dom_aux hΓ hΨ he hG hD hS (h2 c)⟩
  | jump hj hargs =>
    intro S Q X hG hD m hS h
    dsimp only [wpRoInd] at h ⊢; rw [dtTRel_eq_vals hG hargs] at h; exact hD _ hj _ m hS h
  | ret hargs =>
    intro S Q X hG _ m hS h
    dsimp only [wpRoInd] at h ⊢; rw [dtTRel_eq_vals hG hargs] at h; exact ⟨hS, h⟩
  | exit _ hargs =>
    intro S Q X hG _ m _ h
    dsimp only [wpRoInd] at h ⊢; rw [dtTRel_eq_vals hG hargs] at h; exact h
  | hlt => intro _ _ _ _ _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    intro S Q X hG hD m hS h Js hcl
    let Js1 := dtDomConts S Js
    have hD1 := dtDomD_append_zip S hD Js
    refine dt_wpRoInd_dom_aux hΓ hΨ (hk Js1 Js) hG hD1 hS (h Js1 ?_)
    exact dt_wpRoInd_dom_blocks hΓ hΨ (hbs Js1 Js) hG hD1 hcl

private theorem dt_wpRoInd_dom_blocks {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    (hΓ : ∀ (S : BitVec 64 → Prop) g a b xs m P E, (∀ k, k ∈ m ↔ S k) → Γ g a b xs m P E →
      Γ g a b xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m') E)
    (hΨ : ∀ (S : BitVec 64 → Prop) p a b xs m P E, (∀ k, k ∈ m ↔ S k) → Ψ p a b xs m P E →
      Ψ p a b xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m') E)
    {G : Ctx Val Val} {D : Ctx Cont Cont} {sig : List (List Ty)}
    {bs₁ bs₂ : Blocks Val Cont rs sig} (hwfb : WfB G D bs₁ bs₂) :
    ∀ {S : BitVec 64 → Prop} {Q : Post rs} {X : XPost} {Js : Tup Cont sig},
      dtDiagV G → dtDomD S D →
      ClosedRoInd ro Γ Ψ (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ Q r m') X bs₂ Js →
      ClosedRoInd ro Γ Ψ Q X bs₁ (dtDomConts S Js) := by
  cases hwfb with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons hb hbs =>
    intro S Q X ⟨J, Js'⟩ hG hD ⟨hJ, hJs⟩
    exact ⟨fun xs m h hS => hJ xs m
        (dt_wpRoInd_dom_aux hΓ hΨ (hb xs xs) (dtDiagV_zip_append hG) hD hS h),
      dt_wpRoInd_dom_blocks hΓ hΨ hbs hG hD hJs⟩
end

private theorem dt_foldFnEnv_dom_lift (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ₀ : Env),
      (∀ f ∈ fs, f.Wf) →
      (∀ (S : BitVec 64 → Prop) g a b xs m P E, (∀ k, k ∈ m ↔ S k) → Γ₀ g a b xs m P E →
        Γ₀ g a b xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m') E) →
      (∀ (S : BitVec 64 → Prop) p a b xs m P E, (∀ k, k ∈ m ↔ S k) → Ψ p a b xs m P E →
        Ψ p a b xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m') E) →
      ∀ (S : BitVec 64 → Prop) g a b xs m P E, (∀ k, k ∈ m ↔ S k) →
        foldFnEnv ro Ψ Γ₀ fs g a b xs m P E →
        foldFnEnv ro Ψ Γ₀ fs g a b xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m') E
  | [], _, _, hΓ, _ => fun S g a b xs m P _ hS h => by
    dsimp only [foldFnEnv, List.foldl] at h ⊢; exact hΓ S g a b xs m P _ hS h
  | fn :: fs, Γ₀, hwf, hΓ, hΨ =>
    dt_foldFnEnv_dom_lift ro Ψ fs (extendFnEnv ro Ψ Γ₀ fn)
      (fun f hf => hwf f (List.mem_cons_of_mem fn hf))
      (fun S g a b xs m P _ hS h => by
        dsimp only [extendFnEnv] at h ⊢
        by_cases hnm : g = fn.name
        · rw [ite_eq_left hnm] at h ⊢
          rcases h with ⟨ha, hr, hwp⟩; subst ha; subst hr
          exact ⟨rfl, rfl, dt_wpRoInd_dom_aux hΓ hΨ
            (hwf fn List.mem_cons_self Val Val Cont Cont xs xs)
            (dtDiagV_zip_self xs) (fun _ h0 => nomatch h0) hS hwp⟩
        · rw [ite_eq_right hnm] at h ⊢; exact hΓ S g a b xs m P _ hS h)
      hΨ

public section

/-- Wrapper adding exact memory-domain preservation (`∀ k, k ∈ m' ↔ S k`) to any spec `P`. -/
@[expose] def dtDomPresSpec {as bs : List Ty} (S : BitVec 64 → Prop) (P : Spec as bs) :
    Spec as bs :=
  fun xs m Q X =>
    (∀ k, k ∈ m ↔ S k) ∧ P xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) → Q r m') X

theorem dtDomPresSpec_mono {as bs : List Ty} (S : BitVec 64 → Prop) {P : Spec as bs}
    (hM : SpecMono P) : SpecMono (dtDomPresSpec S P) :=
  fun xs m _ _ X1 X2 ⟨hS, hp⟩ hImp =>
    ⟨hS, hM xs m _ _ X1 X2 hp fun r m' h hS' => hImp r m' (h hS')⟩

/-- Every compiled function in `sfCanonΓL1 lkSfRtLiveMod ro` preserves exact memory domain. -/
theorem dt_sfCanonΓL1_preserves_dom (ro : RoState) (S : BitVec 64 → Prop)
    {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64} {P : Post b} {E : XPost}
    (hS : ∀ k, k ∈ m ↔ S k)
    (h : sfCanonΓL1 lkSfRtLiveMod ro g a b xs m P E) :
    sfCanonΓL1 lkSfRtLiveMod ro g a b xs m (fun r m' => (∀ k, k ∈ m' ↔ S k) ∧ P r m') E := by
  have hwf : ∀ f ∈ lkSfRtLive_fns, f.Wf := lkSfRtLive_fns_wf
  change foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) lkSfRtLive_fns g a b xs m P E at h
  change foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) lkSfRtLive_fns g a b xs m _ E
  generalize lkSfRtLive_fns = fns at hwf h ⊢
  exact dt_foldFnEnv_dom_lift ro sfBotCodeSpec fns (fun _ _ _ _ _ _ _ => False) hwf
    (fun _ _ _ _ _ _ _ _ _ h0 => False.elim h0)
    (fun _ _ _ _ _ _ _ _ _ h0 => False.elim h0) S g a b xs m P E hS h

private theorem dt_sfCanonΓL1_post_mono (ro : RoState) {g : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {P Q : Post bs} {E : XPost}
    (h : sfCanonΓL1 lkSfRtLiveMod ro g as bs xs m P E) (hImp : ∀ r m', P r m' → Q r m') :
    sfCanonΓL1 lkSfRtLiveMod ro g as bs xs m Q E := by
  unfold sfCanonΓL1 at h ⊢
  generalize lkSfRtLiveMod.fns = fns at h ⊢
  exact UnivV2LoopAlignDriverRoDisj.v2Drv_foldFnEnv_post_mono ro sfBotCodeSpec fns
    (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ hf _ => False.elim hf)
    g as bs xs m P Q E h hImp

attribute [local irreducible] sfCanonΓL1

/-- Upgrade any `(sfCanonΓL1 lkSfRtLiveMod ro).Has g P` to `dtDomPresSpec S P`. -/
theorem dt_sfCanonΓL1_has_domPres (ro : RoState) (S : BitVec 64 → Prop)
    {g : Sym} {as bs : List Ty} {P : Spec as bs}
    (hHas : (sfCanonΓL1 lkSfRtLiveMod ro).Has g P) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has g (dtDomPresSpec S P) := fun xs m Q X ⟨hS, hp⟩ =>
  dt_sfCanonΓL1_post_mono ro
    (dt_sfCanonΓL1_preserves_dom ro S hS
      (hHas xs m (fun vs m' => (∀ k, k ∈ m' ↔ S k) → Q vs m') X hp))
    fun _ _ ⟨hS', hq⟩ => hq hS'

end

/-! ## 2. Allocator Live-Pointer Disjointness (`MultiHeapInv` & `LkDecodeZoneData`) -/

private theorem dt_bytes_mem_range {a : BitVec 64} {bs : List UInt8} {m : Mem 64} {k : BitVec 64}
    (hm : bytes a bs m) (hfit : a.toNat + bs.length < 2 ^ 64) (hk : k ∈ m) :
    a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + bs.length := by
  unfold bytes at hm; subst hm
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs a k).mp hk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dt_region_mem_range {a : BitVec 64} {n : Nat} {m : Mem 64} {k : BitVec 64}
    (hm : region a n m) (hfit : a.toNat + n < 2 ^ 64) (hk : k ∈ m) :
    a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := (region_mem_iff hm k).mp hk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dt_array_i32_mem_range :
    ∀ {a : BitVec 64} {xs : List (BitVec 32)} {m : Mem 64} {k : BitVec 64},
      array (t := i32) a xs m → a.toNat + xs.length * 4 < 2 ^ 64 → k ∈ m →
      a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + xs.length * 4
  | _, [], m, k, hm, _, hk => by
    rw [array, emp_iff] at hm; subst hm; exact False.elim (not_mem_empty hk)
  | a, x :: tl, m, k, hm, hfit, hk => by
    rw [array] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk1 | hk2
    · have hr := dt_region_mem_range (cell_to_region (b := 4) h1) (by simp at hfit; omega) hk1
      simp at hfit ⊢; omega
    · have ha4 : (a + BitVec.ofNat 64 i32.bytes).toNat = a.toNat + 4 := by
        change (a + 4#64).toNat = a.toNat + 4
        rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by simp at hfit; omega)]
      have hr := dt_array_i32_mem_range h2 (by rw [ha4]; simp at hfit; omega) hk2
      rw [ha4] at hr; simp at hfit ⊢; omega

private theorem dt_array64_mem_range :
    ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64} {k : BitVec 64},
      array64 a xs m → a.toNat + xs.length * 8 < 2 ^ 64 → k ∈ m →
      a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + xs.length * 8
  | _, [], m, k, hm, _, hk => by
    rw [array64_nil, emp_iff] at hm; subst hm; exact False.elim (not_mem_empty hk)
  | a, x :: tl, m, k, hm, hfit, hk => by
    rw [array64_cons] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk1 | hk2
    · have hr := dt_region_mem_range (cell_to_region (b := 8) h1) (by simp at hfit; omega) hk1
      simp at hfit ⊢; omega
    · have ha8 : (a + 8).toNat = a.toNat + 8 := by
        change (a + 8#64).toNat = a.toNat + 8
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by simp at hfit; omega)]
      have hr := dt_array64_mem_range h2 (by rw [ha8]; simp at hfit; omega) hk2
      rw [ha8] at hr; simp at hfit ⊢; omega

private theorem dt_pageMetaArray_mem_range :
    ∀ {a : BitVec 64} {pms : List C0PageMeta} {m : Mem 64} {k : BitVec 64},
      pageMetaArray a pms m → a.toNat + pms.length * 48 < 2 ^ 64 → k ∈ m →
      a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + pms.length * 48
  | _, [], m, k, hm, _, hk => by
    rw [pageMetaArray, emp_iff] at hm; subst hm; exact False.elim (not_mem_empty hk)
  | a, pm :: tl, m, k, hm, hfit, hk => by
    rw [pageMetaArray] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk1 | hk2
    · have hlen : pm.toBytes.length = 48 := C0PageMeta.toBytes_length pm
      have h1b : bytes a pm.toBytes m1 := h1
      have hr := dt_bytes_mem_range h1b (by rw [hlen]; simp at hfit; omega) hk1
      rw [hlen] at hr; simp at hfit ⊢; omega
    · have ha48 : (a + 48#64).toNat = a.toNat + 48 := by
        rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
          Nat.mod_eq_of_lt (by simp at hfit; omega)]
      have hr := dt_pageMetaArray_mem_range h2 (by rw [ha48]; simp at hfit; omega) hk2
      rw [ha48] at hr; simp at hfit ⊢; omega

private theorem dt_slabSlots_mem {base : BitVec 64} {stride : Nat} {bm : BitVec 256} :
    ∀ {cnt : Nat} {m : Mem 64} {k : BitVec 64},
      slabSlots base stride bm cnt m → k ∈ m →
      ∃ s < cnt, bm.getLsbD s = true ∧
        ∃ ms, region (base + BitVec.ofNat 64 (s * stride)) stride ms ∧ k ∈ ms
  | 0, m, k, hm, hk => by
    rw [slabSlots, emp_iff] at hm; subst hm; exact False.elim (not_mem_empty hk)
  | cnt + 1, m, k, hm, hk => by
    rw [slabSlots] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk1 | hk2
    · obtain ⟨s, hs, hbm, ms, hms, hks⟩ := dt_slabSlots_mem h1 hk1
      exact ⟨s, Nat.lt_succ_of_lt hs, hbm, ms, hms, hks⟩
    · by_cases hbit : bm.getLsbD cnt = true
      · rw [ite_eq_left hbit] at h2
        exact ⟨cnt, Nat.lt_succ_self cnt, hbit, m2, h2, hk2⟩
      · rw [ite_eq_right hbit, emp_iff] at h2; subst h2; exact False.elim (not_mem_empty hk2)

private theorem dt_dataPagesMem_mem {dataBase : BitVec 64} {pages : List C0PageMeta} :
    ∀ {n : Nat} {m : Mem 64} {k : BitVec 64},
      dataPagesMem dataBase pages n m → k ∈ m →
      ∃ j < n, ∃ mj, pageMem dataBase j (pages.getD j default) mj ∧ k ∈ mj
  | 0, m, k, hm, hk => by
    rw [dataPagesMem, emp_iff] at hm; subst hm; exact False.elim (not_mem_empty hk)
  | n + 1, m, k, hm, hk => by
    rw [dataPagesMem] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk1 | hk2
    · obtain ⟨j, hj, mj, hmj, hkj⟩ := dt_dataPagesMem_mem h1 hk1
      exact ⟨j, Nat.lt_succ_of_lt hj, mj, hmj, hkj⟩
    · exact ⟨n, Nat.lt_succ_self n, m2, h2, hk2⟩

private theorem dt_slabCount_mul_stride_le (sc : Nat) (hsc : sc < numClasses) :
    slabCount sc * slabStride sc ≤ pageSize := by
  have aux : ∀ i : Fin 23, slabCount i.val * slabStride i.val ≤ 4096 := by decide
  exact aux ⟨sc, hsc⟩

private theorem dt_slabStride_pos (sc : Nat) : 0 < slabStride sc := by
  unfold slabStride; split <;> decide

private theorem dt_layoutWf_metaAddr {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hlay : st.LayoutWf h poolBase poolCap) :
    st.metaAddr.toNat = st.hdrAddr.toNat + heapBytes := by
  have hhdr := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_hdrAddr_toNat hlay
  have htot := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_total_le_cap hlay
  have hfit := hlay.2.2.1
  have hmPtr : st.metaAddr = st.hdrAddr + BitVec.ofNat 64 heapBytes := by
    unfold HeapState.metaAddr; rw [hlay.2.2.2.2.2.2.2.2.2.2.1, hlay.2.2.2.2.1]
  have hhb : heapBytes = 272 := rfl
  have hlt : st.hdrAddr.toNat + 272 < 2 ^ 64 := by
    rw [← hlay.2.2.2.2.1]
    unfold HeapState.prefixPad at hhdr htot
    unfold heapBytes pageStride at htot
    rw [hlay.1] at hhdr htot; omega
  rw [hmPtr, hhb, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 272 < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem dt_pageMem_range {st : HeapState} {h poolBase : BitVec 64} {poolCap j : Nat}
    {mj : Mem 64} {k : BitVec 64}
    (hwf : st.Wf h poolBase poolCap) (hj : j < st.pages.length)
    (hmj : pageMem st.dataBase j (st.pages.getD j default) mj) (hk : k ∈ mj) :
    st.dataBase.toNat + j * pageSize ≤ k.toNat ∧
    k.toNat < st.dataEnd.toNat ∧
    (let pm := st.pages.getD j default
     (pm.state = pageFree ∧
       k.toNat < st.dataBase.toNat + (j + (1 <<< pm.sc_or_ord.toNat)) * pageSize) ∨
     (pm.state = pageSlab ∧ k.toNat < st.dataBase.toNat + (j + 1) * pageSize)) := by
  have hlay := hwf.1
  have hdb := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataBase_toNat hlay
  have hde := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataEnd_toNat hlay
  have htot := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_total_le_cap hlay
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfitP : poolBase.toNat + poolCap < 2 ^ 64 := hlay.2.2.1
  have hbase_j : (st.dataBase + BitVec.ofNat 64 (j * pageSize)).toNat =
      st.dataBase.toNat + j * pageSize := by
    have hmul : j * pageSize ≤ st.numPages * pageSize := Nat.mul_le_mul_right _ (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold pageSize at *; omega),
      Nat.mod_eq_of_lt (by unfold pageSize at *; omega)]
  have hbw := hwf.2.1.1 j hj
  unfold pageMem at hmj
  by_cases hfr : (st.pages.getD j default).state = pageFree
  · rw [ite_eq_left hfr] at hmj
    have hfb := hbw.2.1 hfr
    have hmul : (j + (1 <<< (st.pages.getD j default).sc_or_ord.toNat)) * pageSize ≤
        st.numPages * pageSize := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at hmul
    have hr := dt_region_mem_range hmj (by rw [hbase_j]; unfold pageSize at *; omega) hk
    rw [hbase_j] at hr
    exact ⟨hr.1, by unfold pageSize at *; omega, Or.inl ⟨hfr, by rw [Nat.add_mul]; omega⟩⟩
  · rw [ite_eq_right hfr] at hmj
    by_cases hsl : (st.pages.getD j default).state = pageSlab
    · rw [ite_eq_left hsl] at hmj
      have hsw := hbw.2.2.2 hsl
      have hcs := dt_slabCount_mul_stride_le _ hsw.1
      have hmul : (j + 1) * pageSize ≤ st.numPages * pageSize := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hmj
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
      rcases hk with hk1 | hk2
      · obtain ⟨s, hs, _, ms, hms, hks⟩ := dt_slabSlots_mem h1 hk1
        have hstPos := dt_slabStride_pos (st.pages.getD j default).sc_or_ord.toNat
        have hs1 : (s + 1) * slabStride (st.pages.getD j default).sc_or_ord.toNat ≤
            slabCount (st.pages.getD j default).sc_or_ord.toNat *
            slabStride (st.pages.getD j default).sc_or_ord.toNat :=
          Nat.mul_le_mul_right _ hs
        rw [Nat.add_mul, Nat.one_mul] at hs1
        have hsA : ((st.dataBase + BitVec.ofNat 64 (j * pageSize)) +
            BitVec.ofNat 64 (s * slabStride (st.pages.getD j default).sc_or_ord.toNat)).toNat =
            st.dataBase.toNat + j * pageSize +
            s * slabStride (st.pages.getD j default).sc_or_ord.toNat := by
          rw [BitVec.toNat_add, hbase_j, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold pageSize at *; omega),
            Nat.mod_eq_of_lt (by unfold pageSize at *; omega)]
        have hr := dt_region_mem_range hms (by rw [hsA]; unfold pageSize at *; omega) hks
        rw [hsA] at hr
        exact ⟨by omega, by unfold pageSize at *; omega,
          Or.inr ⟨hsl, by rw [Nat.add_mul, Nat.one_mul]; omega⟩⟩
      · have hta : ((st.dataBase + BitVec.ofNat 64 (j * pageSize)) +
            BitVec.ofNat 64 (slabCount (st.pages.getD j default).sc_or_ord.toNat *
              slabStride (st.pages.getD j default).sc_or_ord.toNat)).toNat =
            st.dataBase.toNat + j * pageSize +
            slabCount (st.pages.getD j default).sc_or_ord.toNat *
              slabStride (st.pages.getD j default).sc_or_ord.toNat := by
          rw [BitVec.toNat_add, hbase_j, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold pageSize at *; omega),
            Nat.mod_eq_of_lt (by unfold pageSize at *; omega)]
        have hr := dt_region_mem_range h2 (by rw [hta]; unfold pageSize at *; omega) hk2
        rw [hta] at hr
        exact ⟨by omega, by unfold pageSize at *; omega,
          Or.inr ⟨hsl, by rw [Nat.add_mul, Nat.one_mul]; omega⟩⟩
    · rw [ite_eq_right hsl, emp_iff] at hmj; subst hmj; exact False.elim (not_mem_empty hk)

private theorem dt_heapMem_split_case {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    {m : Mem 64} {k : BitVec 64} (hwf : st.Wf h poolBase poolCap) (hm : heapMem st m) (hk : k ∈ m) :
    (poolBase.toNat ≤ k.toNat ∧ k.toNat < st.dataBase.toNat) ∨
    (st.dataEnd.toNat ≤ k.toNat ∧ k.toNat < poolBase.toNat + poolCap) ∨
    (∃ j < st.pages.length, ∃ mj, pageMem st.dataBase j (st.pages.getD j default) mj ∧ k ∈ mj) := by
  have hlay := hwf.1
  have hpb : st.poolBase = poolBase := hlay.1
  have hpc : st.poolCap = poolCap := hlay.2.1
  have hfit := hlay.2.2.1
  have hhdr := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_hdrAddr_toNat hlay
  have hmeta := dt_layoutWf_metaAddr hlay
  have hdb := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataBase_toNat hlay
  have hde := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataEnd_toNat hlay
  have htot := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_total_le_cap hlay
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hblen : st.buddyHeads.length = numOrders := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hslen : st.slabHeads.length = numClasses := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hhdr' : st.hdrAddr.toNat = poolBase.toNat + initPad poolBase := by
    rw [← hlay.2.2.2.2.1, hhdr]; unfold HeapState.prefixPad; rw [hpb]
  have hdbGe : st.hdrAddr.toNat + heapBytes + metaBytes * st.numPages = st.dataBase.toNat := by
    rw [hlay.2.2.2.2.1] at hdb; omega
  have hmetaEq : st.hdrAddr.toNat + heapBytes = st.metaAddr.toNat := by omega
  have htotBound : poolBase.toNat + initPad poolBase + heapBytes + pageStride * st.numPages ≤
      poolBase.toNat + poolCap := by
    unfold HeapState.prefixPad at htot; rw [hpb] at htot; omega
  have hdeLe : st.dataEnd.toNat ≤ poolBase.toNat + poolCap := by
    unfold pageStride at htotBound; unfold pageSize at hde; unfold metaBytes at hdbGe
    unfold heapBytes at hdbGe htotBound; omega
  -- `heapMem` is left-associated: `(((((((prefix ⋆ hdr) ⋆ buddy) ⋆ slab) ⋆ flags) ⋆ meta) ⋆ data) ⋆
  -- tail)`
  unfold heapMem at hm
  obtain ⟨mA, mTail, hu7, _, hA, hTail⟩ := sep_iff.mp hm
  rw [← hu7, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
  rcases hk with hk | hkTail
  · obtain ⟨mB, mData, hu6, _, hB, hData⟩ := sep_iff.mp hA
    rw [← hu6, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk | hkData
    · left
      obtain ⟨mC, mMeta, hu5, _, hC, hMeta⟩ := sep_iff.mp hB
      rw [← hu5, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
      rcases hk with hk | hkMeta
      · obtain ⟨mD, mFl, hu4, _, hD, hFl⟩ := sep_iff.mp hC
        rw [← hu4, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
        rcases hk with hk | hkFl
        · obtain ⟨mE, mSl, hu3, _, hE, hSl⟩ := sep_iff.mp hD
          rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
          rcases hk with hk | hkSl
          · obtain ⟨mF, mBu, hu2, _, hF, hBu⟩ := sep_iff.mp hE
            rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
            rcases hk with hk | hkBu
            · obtain ⟨mPre, mHdr, hu1, _, hPre, hHdr⟩ := sep_iff.mp hF
              rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
              rcases hk with hkPre | hkHdr
              · have hr := dt_region_mem_range hPre (by rw [hpb]; omega) hkPre
                rw [hpb] at hr; unfold HeapState.prefixPad at hr hhdr htotBound; omega
              · have hlen : st.hdr.toBytes.length = 80 := by
                  unfold C0HeapHdr.toBytes; simp [Int.toBytes_length]
                have hr := dt_bytes_mem_range hHdr
                  (by rw [hlen]; unfold heapBytes at *; omega) hkHdr
                rw [hlen] at hr; unfold heapBytes at *; omega
            · have ha : (st.hdrAddr + 80#64).toNat = st.hdrAddr.toNat + 80 := by
                rw [BitVec.toNat_add, show (80#64 : BitVec 64).toNat = 80 from rfl,
                  Nat.mod_eq_of_lt (by unfold heapBytes at *; omega)]
              have hr := dt_array_i32_mem_range hBu
                (by rw [ha, hblen]; unfold numOrders heapBytes at *; omega) hkBu
              rw [ha, hblen] at hr; unfold numOrders heapBytes at *; omega
          · have ha : (st.hdrAddr + 176#64).toNat = st.hdrAddr.toNat + 176 := by
              rw [BitVec.toNat_add, show (176#64 : BitVec 64).toNat = 176 from rfl,
                Nat.mod_eq_of_lt (by unfold heapBytes at *; omega)]
            have hr := dt_array_i32_mem_range hSl
              (by rw [ha, hslen]; unfold numClasses heapBytes at *; omega) hkSl
            rw [ha, hslen] at hr; unfold numClasses heapBytes at *; omega
        · have ha : (st.hdrAddr + 268#64).toNat = st.hdrAddr.toNat + 268 := by
            rw [BitVec.toNat_add, show (268#64 : BitVec 64).toNat = 268 from rfl,
              Nat.mod_eq_of_lt (by unfold heapBytes at *; omega)]
          have hr := dt_region_mem_range (cell_to_region (b := 4) hFl)
            (by rw [ha]; unfold heapBytes at *; omega) hkFl
          rw [ha] at hr; unfold heapBytes at *; omega
      · have hr := dt_pageMetaArray_mem_range hMeta
          (by rw [hplen]; unfold metaBytes pageStride heapBytes at *; omega) hkMeta
        rw [hplen] at hr; unfold metaBytes pageStride heapBytes at *; omega
    · exact Or.inr (Or.inr (dt_dataPagesMem_mem hData hkData))
  · right; left
    have hts : st.dataEnd.toNat + st.tailSlack = poolBase.toNat + poolCap := by
      unfold HeapState.tailSlack HeapState.prefixPad pageStride metaBytes heapBytes pageSize at *
      rw [hpb, hpc] at *; omega
    have hr := dt_region_mem_range hTail (by omega) hkTail
    omega

private theorem dt_heapMem_mem_in_pool {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    {m : Mem 64} {k : BitVec 64} (hwf : st.Wf h poolBase poolCap) (hm : heapMem st m) (hk : k ∈ m) :
    poolBase.toNat ≤ k.toNat ∧ k.toNat < poolBase.toNat + poolCap := by
  have hlay := hwf.1
  have hhdr := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_hdrAddr_toNat hlay
  have hdb := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataBase_toNat hlay
  have hde := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataEnd_toNat hlay
  have htot := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_total_le_cap hlay
  have hhdr' : st.hdrAddr.toNat = poolBase.toNat + initPad poolBase := by
    rw [← hlay.2.2.2.2.1, hhdr]; unfold HeapState.prefixPad; rw [hlay.1]
  have hdb' : st.dataBase.toNat = st.hdrAddr.toNat + heapBytes + metaBytes * st.numPages := by
    rw [hlay.2.2.2.2.1] at hdb; exact hdb
  have hdeLe : st.dataEnd.toNat ≤ poolBase.toNat + poolCap := by
    unfold HeapState.prefixPad at htot; rw [hlay.1] at htot
    unfold pageStride at htot; unfold pageSize at hde; unfold metaBytes at hdb'
    unfold heapBytes at hdb' htot; omega
  have hdbGe : poolBase.toNat ≤ st.dataBase.toNat := by omega
  rcases dt_heapMem_split_case hwf hm hk with h1 | h2 | ⟨j, hj, mj, hmj, hkj⟩
  · omega
  · omega
  · have hr := dt_pageMem_range hwf hj hmj hkj; omega

private theorem dt_heapMem_not_mem_of_liveAt {st : HeapState} {h poolBase : BitVec 64}
    {poolCap c : Nat} {m : Mem 64} {q : BitVec 64}
    (hwf : st.Wf h poolBase poolCap) (hm : heapMem st m) (hq : st.liveAt q = some c) :
    q ∉ m := by
  have hlay := hwf.1
  have hdb := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataBase_toNat hlay
  have hde := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataEnd_toNat hlay
  have htot := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_total_le_cap hlay
  have hfit := hlay.2.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold HeapState.liveAt at hq
  split at hq <;> try cases hq
  rename_i hInD; dsimp only at hq
  let off := q.toNat - st.dataBase.toNat
  let pidx := off >>> pageShift
  let po := off &&& pageMask
  have hpidx_eq : pidx = off / 4096 := by dsimp only [pidx]; rw [Nat.shiftRight_eq_div_pow]; rfl
  have hpo_eq : po = off % 4096 := by
    dsimp only [po]; unfold pageMask
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpidx_lt : pidx < st.pages.length := by unfold pageSize at hde; omega
  rw [List.getElem?_eq_getElem hpidx_lt] at hq; dsimp only at hq
  have hgdP : st.pages.getD pidx default = st.pages[pidx]'hpidx_lt := by
    simp [List.getD, List.getElem?_eq_getElem hpidx_lt]
  intro hqIn
  rcases dt_heapMem_split_case hwf hm hqIn with h1 | h2 | ⟨j, hj, mj, hmj, hkj⟩
  · omega
  · omega
  · have ⟨hlo, _, hcas⟩ := dt_pageMem_range hwf hj hmj hkj
    have hPState : (st.pages[pidx]'hpidx_lt).state = pageLarge ∨
        (st.pages[pidx]'hpidx_lt).state = pageSlab := by
      by_cases hlg : (st.pages[pidx]'hpidx_lt).state = pageLarge ∧ po = 0
      · exact Or.inl hlg.1
      · rw [ite_eq_right hlg] at hq
        by_cases hsl : (st.pages[pidx]'hpidx_lt).state = pageSlab
        · exact Or.inr hsl
        · rw [ite_eq_right hsl] at hq; cases hq
    rcases hcas with ⟨hfr, hhi⟩ | ⟨hsl, hhi⟩
    · have hjle : j ≤ pidx := by unfold pageSize at hlo; omega
      have hplt : pidx < j + (1 <<< (st.pages.getD j default).sc_or_ord.toNat) := by
        unfold pageSize at hhi; omega
      by_cases hjeq : j = pidx
      · subst hjeq; rw [hgdP] at hfr
        rcases hPState with h1 | h2 <;> (rw [hfr] at *; cases ‹_›)
      · have hint := (hwf.2.1.1 j hj).2.1 hfr |>.2.2.2 pidx (by omega) hplt
        rw [hgdP] at hint
        rcases hPState with h1 | h2 <;> (rw [hint] at *; cases ‹_›)
    · have hjeq : j = pidx := by unfold pageSize at hlo hhi; omega
      subst hjeq
      have hnotLg : ¬ ((st.pages[pidx]'hpidx_lt).state = pageLarge ∧ po = 0) := by
        rw [← hgdP, hsl]; intro h; exact absurd h.1 (by unfold pageSlab pageLarge; decide)
      rw [ite_eq_right hnotLg, ite_eq_left (by rw [← hgdP]; exact hsl)] at hq
      split at hq <;> try cases hq
      rename_i hSlot
      obtain ⟨_, hdivLt, hNotFree⟩ := hSlot
      have hfreeF : (bmTo256 (st.pages.getD pidx default).bm).getLsbD
          (po / slabStride (st.pages.getD pidx default).sc_or_ord.toNat) = false := by
        rw [hgdP]; simpa [C0PageMeta.isSlotFree] using hNotFree
      unfold pageMem at hmj
      rw [ite_eq_right (by rw [hsl]; unfold pageSlab pageFree; decide), ite_eq_left hsl] at hmj
      have hbase_j : (st.dataBase + BitVec.ofNat 64 (pidx * pageSize)).toNat =
          st.dataBase.toNat + pidx * pageSize := by
        have hmul : pidx * pageSize ≤ st.numPages * pageSize := Nat.mul_le_mul_right _ (by omega)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold pageSize at *; omega),
          Nat.mod_eq_of_lt (by unfold pageSize at *; omega)]
      have hpo_val : q.toNat = st.dataBase.toNat + pidx * pageSize + po := by
        unfold pageSize; have := Nat.div_add_mod off 4096; omega
      have hsw := (hwf.2.1.1 pidx hj).2.2.2 hsl
      have hcs := dt_slabCount_mul_stride_le _ hsw.1
      have hmul : (pidx + 1) * pageSize ≤ st.numPages * pageSize :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      obtain ⟨ms1, ms2, huS, _, hms1, hms2⟩ := sep_iff.mp hmj
      rw [← huS, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hkj
      rcases hkj with hkj1 | hkj2
      · obtain ⟨s, hs, hbit, ms, hms, hks⟩ := dt_slabSlots_mem hms1 hkj1
        have hstPos := dt_slabStride_pos (st.pages.getD pidx default).sc_or_ord.toNat
        have hs1 : (s + 1) * slabStride (st.pages.getD pidx default).sc_or_ord.toNat ≤
            slabCount (st.pages.getD pidx default).sc_or_ord.toNat *
            slabStride (st.pages.getD pidx default).sc_or_ord.toNat :=
          Nat.mul_le_mul_right _ hs
        rw [Nat.add_mul, Nat.one_mul] at hs1
        have hsA : ((st.dataBase + BitVec.ofNat 64 (pidx * pageSize)) +
            BitVec.ofNat 64 (s * slabStride (st.pages.getD pidx default).sc_or_ord.toNat)).toNat =
            st.dataBase.toNat + pidx * pageSize +
            s * slabStride (st.pages.getD pidx default).sc_or_ord.toNat := by
          rw [BitVec.toNat_add, hbase_j, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold pageSize at *; omega),
            Nat.mod_eq_of_lt (by unfold pageSize at *; omega)]
        have hr := dt_region_mem_range hms (by rw [hsA]; unfold pageSize at *; omega) hks
        rw [hsA] at hr
        have hdivEq : po / slabStride (st.pages.getD pidx default).sc_or_ord.toNat = s := by
          have h1 : s * slabStride (st.pages.getD pidx default).sc_or_ord.toNat ≤ po := by omega
          have h2 : po < (s + 1) * slabStride (st.pages.getD pidx default).sc_or_ord.toNat := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hq1 : s ≤ po / slabStride (st.pages.getD pidx default).sc_or_ord.toNat :=
            (Nat.le_div_iff_mul_le hstPos).mpr h1
          have hq2 : po / slabStride (st.pages.getD pidx default).sc_or_ord.toNat < s + 1 :=
            (Nat.div_lt_iff_lt_mul hstPos).mpr h2
          omega
        rw [hdivEq] at hfreeF; rw [hbit] at hfreeF; cases hfreeF
      · have hta : ((st.dataBase + BitVec.ofNat 64 (pidx * pageSize)) +
            BitVec.ofNat 64 (slabCount (st.pages.getD pidx default).sc_or_ord.toNat *
              slabStride (st.pages.getD pidx default).sc_or_ord.toNat)).toNat =
            st.dataBase.toNat + pidx * pageSize +
            slabCount (st.pages.getD pidx default).sc_or_ord.toNat *
              slabStride (st.pages.getD pidx default).sc_or_ord.toNat := by
          rw [BitVec.toNat_add, hbase_j, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold pageSize at *; omega),
            Nat.mod_eq_of_lt (by unfold pageSize at *; omega)]
        have hr := dt_region_mem_range hms2 (by rw [hta]; unfold pageSize at *; omega) hkj2
        rw [hta] at hr
        have hstPos := dt_slabStride_pos (st.pages.getD pidx default).sc_or_ord.toNat
        have hge : slabCount (st.pages[pidx]'hpidx_lt).sc_or_ord.toNat ≤
            po / slabStride (st.pages[pidx]'hpidx_lt).sc_or_ord.toNat := by
          rw [← hgdP]; exact (Nat.le_div_iff_mul_le hstPos).mpr (by omega)
        dsimp only [po, off] at hge; omega

private theorem dt_multiLive_exists :
    ∀ {regs : List RegionEntry} {q : BitVec 64} {c : Nat},
      multiLive regs q = some c →
      ∃ i, ∃ hi : i < regs.length, (regs[i]'hi).live q = some c
  | [], _, _, h => by simp [multiLive, AllocMap.empty] at h
  | r :: rs, q, c, h => by
    unfold multiLive at h
    cases hr : r.live q with
    | some c0 =>
      rw [hr, Option.some.injEq] at h; subst h
      exact ⟨0, Nat.zero_lt_succ _, hr⟩
    | none =>
      rw [hr] at h
      obtain ⟨i, hi, hri⟩ := dt_multiLive_exists h
      exact ⟨i + 1, Nat.succ_lt_succ hi, hri⟩

private theorem dt_regionsMem_mem :
    ∀ {regs : List RegionEntry} {m : Mem 64} {k : BitVec 64},
      regionsMem regs m → k ∈ m →
      ∃ j, ∃ hj : j < regs.length, ∃ mj,
        AllocHeapInv (regs[j]'hj).h (regs[j]'hj).base (regs[j]'hj).cap (regs[j]'hj).live mj ∧
        k ∈ mj
  | [], m, k, hm, hk => by
    rw [regionsMem, emp_iff] at hm; subst hm; exact False.elim (not_mem_empty hk)
  | r :: rs, m, k, hm, hk => by
    rw [regionsMem] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk1 | hk2
    · exact ⟨0, Nat.zero_lt_succ _, m1, h1, hk1⟩
    · obtain ⟨j, hj, mj, hmj, hkj⟩ := dt_regionsMem_mem h2 hk2
      exact ⟨j + 1, Nat.succ_lt_succ hj, mj, hmj, hkj⟩

private theorem dt_regionsMem_getReg :
    ∀ {regs : List RegionEntry} {mRegs : Mem 64}, regionsMem regs mRegs →
      ∀ idx (hidx : idx < regs.length),
        ∃ stI : HeapState, AllocWf stI (regs[idx]'hidx).h (regs[idx]'hidx).base
          (regs[idx]'hidx).cap ∧ stI.liveAt = (regs[idx]'hidx).live
  | [], _, _, _, h => nomatch h
  | _ :: _, _, hRegs, idx, hidx => by
    rw [regionsMem] at hRegs
    obtain ⟨_, _, _, _, h1, h2⟩ := sep_iff.mp hRegs
    cases idx with
    | zero => obtain ⟨stI, hw, hl, _⟩ := h1; exact ⟨stI, hw, hl⟩
    | succ k => exact dt_regionsMem_getReg h2 k (Nat.lt_of_succ_lt_succ hidx)

private theorem dt_mheapHdr_mem_in_reg {mh : BitVec 64} {st : MultiHeapState}
    {mHdr : Mem 64} {k : BitVec 64}
    (hH : st.heaps.length = mheapMaxRegions) (hB : st.bases.length = mheapMaxRegions)
    (hE : st.ends.length = mheapMaxRegions) (hfit : mh.toNat + 1552 < 2 ^ 64)
    (hm : (cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
           cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
           array64 (mh + 16#64) st.heaps ⋆
           array64 (mh + 528#64) st.bases ⋆
           array64 (mh + 1040#64) st.ends) mHdr)
    (hk : k ∈ mHdr) :
    mh.toNat ≤ k.toNat ∧ k.toNat < mh.toNat + 1552 := by
  unfold mheapMaxRegions at hH hB hE
  obtain ⟨mA, m5, hu4, _, hA, h5⟩ := sep_iff.mp hm
  rw [← hu4, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
  rcases hk with hk | hk5
  · obtain ⟨mB, m4, hu3, _, hB', h4⟩ := sep_iff.mp hA
    rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk | hk4
    · obtain ⟨mC, m3, hu2, _, hC, h3⟩ := sep_iff.mp hB'
      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
      rcases hk with hk | hk3
      · obtain ⟨m1, m2, hu1, _, h1, h2⟩ := sep_iff.mp hC
        rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
        rcases hk with hk1 | hk2
        · have hr := dt_region_mem_range (cell64_to_region8 h1) (by omega) hk1; omega
        · have ha : (mh + 8#64).toNat = mh.toNat + 8 := by
            rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hr := dt_region_mem_range (cell64_to_region8 h2) (by rw [ha]; omega) hk2
          rw [ha] at hr; omega
      · have ha : (mh + 16#64).toNat = mh.toNat + 16 := by
          rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hr := dt_array64_mem_range h3 (by rw [ha, hH]; omega) hk3
        rw [ha, hH] at hr; omega
    · have ha : (mh + 528#64).toNat = mh.toNat + 528 := by
        rw [BitVec.toNat_add, show (528#64 : BitVec 64).toNat = 528 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hr := dt_array64_mem_range h4 (by rw [ha, hB]; omega) hk4
      rw [ha, hB] at hr; omega
  · have ha : (mh + 1040#64).toNat = mh.toNat + 1040 := by
      rw [BitVec.toNat_add, show (1040#64 : BitVec 64).toNat = 1040 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hr := dt_array64_mem_range h5 (by rw [ha, hE]; omega) hk5
    rw [ha, hE] at hr; omega

private theorem dt_lkRtMetaMem_in_reg {rt : BitVec 64} {rm : LkRtMeta} {m : Mem 64} {k : BitVec 64}
    (hfit : rt.toNat + 1600 < 2 ^ 64) (hm : lkRtMetaMem rt rm m) (hk : k ∈ m) :
    rt.toNat + 1552 ≤ k.toNat ∧ k.toNat < rt.toNat + 1600 := by
  unfold lkRtMetaMem at hm
  have step : ∀ (off : Nat) (v : BitVec 64) {ma : Mem 64},
      1552 ≤ off → off + 8 ≤ 1600 → cell64 (rt + BitVec.ofNat 64 off) v ma → k ∈ ma →
      rt.toNat + 1552 ≤ k.toNat ∧ k.toNat < rt.toNat + 1600 := fun off v _ hlo hhi hc hka => by
    have ha : (rt + BitVec.ofNat 64 off).toNat = rt.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hr := dt_region_mem_range (cell64_to_region8 hc) (by rw [ha]; omega) hka
    rw [ha] at hr; omega
  obtain ⟨mA, m6, hu5, _, hA, h6⟩ := sep_iff.mp hm
  rw [← hu5, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
  rcases hk with hk | hk6
  · obtain ⟨mB, m5, hu4, _, hB, h5⟩ := sep_iff.mp hA
    rw [← hu4, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk | hk5
    · obtain ⟨mC, m4, hu3, _, hC, h4⟩ := sep_iff.mp hB
      rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
      rcases hk with hk | hk4
      · obtain ⟨mD, m3, hu2, _, hD, h3⟩ := sep_iff.mp hC
        rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
        rcases hk with hk | hk3
        · obtain ⟨m1, m2, hu1, _, h1, h2⟩ := sep_iff.mp hD
          rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
          rcases hk with hk1 | hk2
          · exact step 1552 _ (by decide) (by decide) h1 hk1
          · exact step 1560 _ (by decide) (by decide) h2 hk2
        · exact step 1568 _ (by decide) (by decide) h3 hk3
      · exact step 1576 _ (by decide) (by decide) h4 hk4
    · exact step 1584 _ (by decide) (by decide) h5 hk5
  · exact step 1592 _ (by decide) (by decide) h6 hk6

private theorem dt_heapState_live_in_range {st : HeapState} {h poolBase : BitVec 64}
    {poolCap : Nat} (hwf : st.Wf h poolBase poolCap) {p q : BitVec 64} {capP capQ : Nat}
    (hp : st.liveAt p = some capP) (hq : st.liveAt q = some capQ)
    (hlo : p.toNat ≤ q.toNat) (hhi : q.toNat < p.toNat + capP) : q = p := by
  have hbw := hwf.2.1.1
  have hplen : st.pages.length = st.numPages := hwf.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hde := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataEnd_toNat hwf.1
  unfold HeapState.liveAt at hp hq
  split at hp <;> try cases hp
  rename_i hrp
  split at hq <;> try cases hq
  rename_i hrq
  dsimp only at hp hq
  let offP := p.toNat - st.dataBase.toNat
  let offQ := q.toNat - st.dataBase.toNat
  let pidxP := offP >>> pageShift
  let poP := offP &&& pageMask
  let pidxQ := offQ >>> pageShift
  let poQ := offQ &&& pageMask
  have hpidxP_eq : pidxP = offP / 4096 := by dsimp only [pidxP]; rw [Nat.shiftRight_eq_div_pow]; rfl
  have hpoP_eq : poP = offP % 4096 := by
    dsimp only [poP]; unfold pageMask
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpidxQ_eq : pidxQ = offQ / 4096 := by dsimp only [pidxQ]; rw [Nat.shiftRight_eq_div_pow]; rfl
  have hpoQ_eq : poQ = offQ % 4096 := by
    dsimp only [poQ]; unfold pageMask
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpidxP_lt : pidxP < st.pages.length := by unfold pageSize at hde; omega
  have hpidxQ_lt : pidxQ < st.pages.length := by unfold pageSize at hde; omega
  rw [List.getElem?_eq_getElem hpidxP_lt] at hp
  rw [List.getElem?_eq_getElem hpidxQ_lt] at hq
  dsimp only at hp hq
  have hgdP : st.pages.getD pidxP default = st.pages[pidxP]'hpidxP_lt := by
    simp [List.getD, List.getElem?_eq_getElem hpidxP_lt]
  have hgdQ : st.pages.getD pidxQ default = st.pages[pidxQ]'hpidxQ_lt := by
    simp [List.getD, List.getElem?_eq_getElem hpidxQ_lt]
  apply BitVec.eq_of_toNat_eq
  by_cases hlg : (st.pages[pidxP]'hpidxP_lt).state = pageLarge ∧ poP = 0
  · rw [ite_eq_left hlg] at hp
    have hcapEq : capP = (st.pages[pidxP]'hpidxP_lt).run_pages.toNat * pageSize :=
      (Option.some.inj hp).symm
    have hlb := (hbw pidxP hpidxP_lt).2.2.1 (hgdP.symm ▸ hlg.1); rw [hgdP] at hlb
    have hqLt : pidxQ < pidxP + (st.pages[pidxP]'hpidxP_lt).run_pages.toNat := by
      unfold pageSize at hcapEq; omega
    by_cases hpiEq : pidxP = pidxQ
    · have hpgEq : st.pages[pidxQ]'hpidxQ_lt = st.pages[pidxP]'hpidxP_lt := by simp [hpiEq]
      have hpoQ0 : poQ = 0 := by
        by_cases h0 : poQ = 0
        · exact h0
        · rw [hpgEq, ite_eq_right (fun h => h0 h.2), ite_eq_right (by rw [hlg.1]; decide)] at hq
          cases hq
      omega
    · have hint := hlb.2.2 pidxQ (by omega) hqLt; rw [hgdQ] at hint
      rw [ite_eq_right (fun h => by rw [hint] at h; cases h.1),
          ite_eq_right (by rw [hint]; decide)] at hq
      cases hq
  · rw [ite_eq_right hlg] at hp
    by_cases hsl : (st.pages[pidxP]'hpidxP_lt).state = pageSlab
    · rw [ite_eq_left hsl] at hp
      split at hp
      · rename_i hscP
        have hcapEq : capP = slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat :=
          (Option.some.inj hp).symm
        have hsw := (hbw pidxP hpidxP_lt).2.2.2 (hgdP.symm ▸ hsl); rw [hgdP] at hsw
        have hle4096 := dt_slabCount_mul_stride_le _ hsw.1
        have hpoBound : poP + capP ≤ 4096 := by
          rw [hcapEq]
          have h1 := Nat.mul_le_mul_right
            (slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat) hscP.2.1
          have h2 := Nat.div_add_mod poP (slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
          rw [hscP.1, Nat.add_zero, Nat.mul_comm] at h2
          rw [Nat.succ_mul] at h1
          dsimp only [poP, offP] at h2 ⊢; rw [h2] at h1; unfold pageSize at hle4096; omega
        have hP_eq : 4096 * pidxP + poP = p.toNat - st.dataBase.toNat := by
          rw [hpidxP_eq, hpoP_eq]; exact Nat.div_add_mod offP 4096
        have hQ_eq : 4096 * pidxQ + poQ = q.toNat - st.dataBase.toNat := by
          rw [hpidxQ_eq, hpoQ_eq]; exact Nat.div_add_mod offQ 4096
        have hpoP_lt : poP < 4096 := by rw [hpoP_eq]; exact Nat.mod_lt _ (by decide)
        have hpoQ_lt : poQ < 4096 := by rw [hpoQ_eq]; exact Nat.mod_lt _ (by decide)
        have hpiEq : pidxQ = pidxP := by omega
        have hpgEq : st.pages[pidxQ]'hpidxQ_lt = st.pages[pidxP]'hpidxP_lt := by simp [hpiEq]
        rw [hpgEq, ite_eq_right (fun h => by rw [hsl] at h; cases h.1), ite_eq_left hsl] at hq
        split at hq
        · rename_i hscQ
          have hstPos := dt_slabStride_pos (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat
          have hpoLe : poP ≤ poQ := by omega
          have hpoLt : poQ < poP + slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat := by
            omega
          have hqM := Nat.div_add_mod poQ (slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
          rw [hscQ.1, Nat.add_zero, Nat.mul_comm] at hqM
          have hpM := Nat.div_add_mod poP (slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
          rw [hscP.1, Nat.add_zero, Nat.mul_comm] at hpM
          have hd1 := Nat.div_le_div_right (c :=
            slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat) hpoLe
          have hd2 : poQ / slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat <
              poP / slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat + 1 := by
            rw [Nat.div_lt_iff_lt_mul hstPos, Nat.add_mul, Nat.one_mul]
            dsimp only [poP, offP] at hpM hpoLt ⊢; dsimp only [poQ, offQ] at hpoLt ⊢; omega
          have hdEq : poQ / slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat =
              poP / slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat := by omega
          have hpoEq : poQ = poP := by
            dsimp only [poP, offP] at hpM ⊢; dsimp only [poQ, offQ] at hqM ⊢
            rw [← hqM, ← hpM, hdEq]
          omega
        · cases hq
      · cases hp
    · rw [ite_eq_right hsl] at hp; cases hp

private theorem dt_live_of_multiHeap_not_in_other_region {mh p q : BitVec 64} {capP capQ : Nat}
    {regs : List RegionEntry} {live : AllocMap} {mMH mP : Mem 64}
    (hMH : MultiHeapInv mh regs live mMH)
    (hp : live p = some capP) (hq : live q = some capQ)
    (hRegP : region p capP mP) (hqIn : q ∈ mP) :
    q = p := by
  obtain ⟨st, hstWf, rfl, rfl, hmSt⟩ := hMH
  obtain ⟨i, hi, hri⟩ := dt_multiLive_exists hp
  obtain ⟨j, hj, hrj⟩ := dt_multiLive_exists hq
  obtain ⟨_, mRegs, _, _, _, hRegs⟩ := sep_iff.mp hmSt
  have hpi := (hstWf.2.2.2.2.2.2.2 i hi).1
  have hqj := (hstWf.2.2.2.2.2.2.2 j hj).1
  obtain ⟨stI, hIwf, hIlive⟩ := dt_regionsMem_getReg hRegs i hi
  have hbP := LeanQbe.T.Std.Alloc.Proofs.Lib.liveAt_some_bounds hIwf.1 (hIlive.symm ▸ hri)
  have ⟨hlo, hhi⟩ := dt_region_mem_range hRegP hbP.2.2.2.2 hqIn
  have hij : i = j := Classical.byContradiction fun hne => by
    have hdisj := hstWf.2.2.2.2.2.2.1 i j hi hj hne
    have hqC := hqj.2.2.2.2.2 q capQ hrj
    have hlay := hIwf.1.1
    have hde := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataEnd_toNat hlay
    have htot := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_total_le_cap hlay
    have hhdr := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_hdrAddr_toNat hlay
    have hdb := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataBase_toNat hlay
    have hplen : stI.pages.length = stI.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpL := hIlive.symm ▸ hri
    unfold HeapState.liveAt at hpL
    split at hpL <;> try cases hpL
    rename_i hrp; dsimp only at hpL
    let offP := p.toNat - stI.dataBase.toNat
    let pidxP := offP >>> pageShift
    let poP := offP &&& pageMask
    have hpidxP_eq : pidxP = offP / 4096 := by
      dsimp only [pidxP]; rw [Nat.shiftRight_eq_div_pow]; rfl
    have hpoP_eq : poP = offP % 4096 := by
      dsimp only [poP]; unfold pageMask
      rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hpidxP_lt : pidxP < stI.pages.length := by unfold pageSize at hde; omega
    rw [List.getElem?_eq_getElem hpidxP_lt] at hpL; dsimp only at hpL
    have hgdP : stI.pages.getD pidxP default = stI.pages[pidxP]'hpidxP_lt := by
      simp [List.getD, List.getElem?_eq_getElem hpidxP_lt]
    have hEnd : p.toNat + capP ≤ stI.dataEnd.toNat := by
      by_cases hlg : (stI.pages[pidxP]'hpidxP_lt).state = pageLarge ∧ poP = 0
      · rw [ite_eq_left hlg] at hpL
        have hcapEq := (Option.some.inj hpL).symm
        have hlb := (hIwf.1.2.1.1 pidxP hpidxP_lt).2.2.1 (hgdP.symm ▸ hlg.1); rw [hgdP,
          hplen] at hlb
        have hmul : (pidxP + (stI.pages[pidxP]'hpidxP_lt).run_pages.toNat) * 4096 ≤
            stI.numPages * 4096 := Nat.mul_le_mul_right 4096 hlb.2.1
        rw [Nat.add_mul] at hmul; unfold pageSize at hcapEq hde; omega
      · rw [ite_eq_right hlg] at hpL
        by_cases hsl : (stI.pages[pidxP]'hpidxP_lt).state = pageSlab
        · rw [ite_eq_left hsl] at hpL
          split at hpL
          · rename_i hscP
            have hcapEq := (Option.some.inj hpL).symm
            have hsw := (hIwf.1.2.1.1 pidxP hpidxP_lt).2.2.2 (hgdP.symm ▸ hsl); rw [hgdP] at hsw
            have hcs := dt_slabCount_mul_stride_le _ hsw.1
            have h1 := Nat.mul_le_mul_right
              (slabStride (stI.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat) hscP.2.1
            have h2 := Nat.div_add_mod poP (slabStride (stI.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
            rw [hscP.1, Nat.add_zero, Nat.mul_comm] at h2; rw [Nat.succ_mul] at h1
            dsimp only [poP, offP] at h2; rw [h2] at h1
            have hP_eq : 4096 * pidxP + poP = p.toNat - stI.dataBase.toNat := by
              rw [hpidxP_eq, hpoP_eq]; exact Nat.div_add_mod offP 4096
            have hpoP_lt : poP < 4096 := by rw [hpoP_eq]; exact Nat.mod_lt _ (by decide)
            have hmul : (pidxP + 1) * 4096 ≤ stI.numPages * 4096 :=
              Nat.mul_le_mul_right 4096 (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul
            dsimp only [poP, offP] at hP_eq hpoP_lt h1
            unfold pageSize at hcs hde; omega
          · cases hpL
        · rw [ite_eq_right hsl] at hpL; cases hpL
    have hpiEnd : p.toNat + capP ≤ (st.regs[i]'hi).base.toNat + (st.regs[i]'hi).cap := by
      unfold HeapState.prefixPad at hhdr htot; unfold heapBytes metaBytes at hdb
      unfold heapBytes pageStride at htot; unfold pageSize at hde; omega
    have hpiLo := hpi.2.2.2.2.2 p capP hri
    unfold RegionEntry.contains at hqC hpiLo; unfold DisjointInterval at hdisj; omega
  subst hij
  exact dt_heapState_live_in_range hIwf.1 (hIlive.symm ▸ hri) (hIlive.symm ▸ hrj) hlo hhi

private theorem dt_live_cap_le_pow64 {mh p : BitVec 64} {c : Nat}
    {regs : List RegionEntry} {live : AllocMap} {mMH : Mem 64}
    (hMH : MultiHeapInv mh regs live mMH) (hp : live p = some c) : c ≤ 2 ^ 64 := by
  obtain ⟨st, _, rfl, rfl, hmSt⟩ := hMH
  obtain ⟨i, hi, hri⟩ := dt_multiLive_exists hp
  obtain ⟨_, mRegs, _, _, _, hRegs⟩ := sep_iff.mp hmSt
  obtain ⟨stI, hIwf, hIlive⟩ := dt_regionsMem_getReg hRegs i hi
  have hb := (LeanQbe.T.Std.Alloc.Proofs.Lib.liveAt_some_bounds hIwf.1 (hIlive.symm ▸ hri)).2.2.2.2
  omega

private theorem dt_hdr_to_region8 {p : BitVec 64} {hdr : LeanObjHdr} {m : Mem 64}
    (h : LeanObjHdr.bytesRep.atPtr p hdr m) : region p 8 m :=
  ⟨LeanObjHdr.bytesRep.toBytes hdr, LeanObjHdr.bytesRep.toBytes_length hdr, h.symm⟩

private theorem dt_lkHeapObj_mem_in_live {p q : BitVec 64} {eo : LkHeapObj} {capQ : Nat}
    {mh : BitVec 64} {regs : List RegionEntry} {live : AllocMap} {mMH mO : Mem 64}
    (hMH : MultiHeapInv mh regs live mMH)
    (hq : live q = some capQ)
    (hpL : live p = some eo.cap) (hpNe : q ≠ p)
    (hMpzL : ∀ d lc, eo.pay.mpzBuf? = some (d, lc) → live d = some lc ∧ q ≠ d)
    (hPayWf : eo.pay.Wf eo.hdr eo.cap) (hO : eo.atPtr p mO) :
    q ∉ mO := by
  intro hqIn
  have hFitP : eo.cap ≤ 2 ^ 64 := dt_live_cap_le_pow64 hMH hpL
  cases hmb : eo.pay.mpzBuf? with
  | none =>
    have hPayReg : (region p 8 ⋆ region (p + 8#64) (eo.cap - 8)) mO :=
      sep_mono2 (fun _ => dt_hdr_to_region8) (fun _ => lkObjPayload_to_region hPayWf hmb) mO hO
    have hge8 : 8 ≤ eo.cap := by
      cases hpt : eo.pay <;> rw [hpt] at hPayWf <;> simp only [LkObjPayload.Wf] at hPayWf <;> omega
    have hReg : region p eo.cap mO := by
      rwa [region_merge_eq (a := p) (n1 := 8) (n2 := eo.cap - 8) (n := eo.cap) (by omega) hFitP]
        at hPayReg
    exact hpNe (dt_live_of_multiHeap_not_in_other_region hMH hpL hq hReg hqIn)
  | some dl =>
    rcases dl with ⟨d, lc⟩
    cases hpt : eo.pay with
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ | string _ _ _
    | thunk _ _ | task _ | ref _ | external _ _ | promise _ =>
      rw [hpt] at hmb; simp [LkObjPayload.mpzBuf?] at hmb
    | mpz alloc sz d' limbs limbCap =>
      unfold LkHeapObj.atPtr at hO
      rw [hpt] at hmb hPayWf hO hMpzL
      simp only [LkObjPayload.mpzBuf?] at hmb
      by_cases hd0 : d' = 0#64
      · rw [ite_eq_left hd0] at hmb; cases hmb
      rw [ite_eq_right hd0, Option.some.injEq, Prod.mk.injEq] at hmb
      rcases hmb with ⟨rfl, rfl⟩
      have ⟨hdL, hqdNe⟩ := hMpzL d' limbCap (by simp [LkObjPayload.mpzBuf?, hd0])
      have hFitD : limbCap ≤ 2 ^ 64 := dt_live_cap_le_pow64 hMH hdL
      rcases hPayWf with ⟨_, hge24, _, _, hlimLe⟩
      have hBufLe := (hlimLe hd0).2.2.1
      dsimp only [LkObjPayload.atPtr] at hO
      rw [ite_eq_right hd0] at hO
      obtain ⟨mHdr, mPay, hu0, hd0m, hHdr, hPay⟩ := sep_iff.mp hO
      obtain ⟨mBody, mBuf, huB, hdB, hBody, hBuf⟩ := sep_iff.mp (by
        fperm hPay : ((cell (t := i32) (p + 8#64) alloc ⋆ cell (t := i32) (p + 12#64) sz ⋆
          cell64 (p + 16#64) d' ⋆ region (p + 24#64) (eo.cap - 24)) ⋆
          (array64 d' limbs ⋆ region (d' + BitVec.ofNat 64 (limbs.length * 8))
            (limbCap - limbs.length * 8))) mPay)
      rw [← hu0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqIn
      have hRegBody : region (p + 8#64) (eo.cap - 8) mBody := mpz_body_to_region hge24 hFitP hBody
      have hRegBuf : region d' limbCap mBuf := by
        have h1 : (region d' (8 * limbs.length) ⋆
            region (d' + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8)) mBuf :=
          sep_mono2 (fun _ => array64_to_region (by omega)) (fun _ h => h) mBuf hBuf
        rw [Nat.mul_comm 8 limbs.length] at h1
        rwa [region_merge_eq (a := d') (n1 := limbs.length * 8) (n2 := limbCap - limbs.length * 8)
          (n := limbCap) (by omega) hFitD] at h1
      rcases hqIn with hqHdr | hqPay
      · have hDisjHB : mHdr.inter mBody = ∅ := by
          apply ExtHashMap.ext_getElem?; intro k
          rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
          by_cases hkb : k ∈ mBody
          · rw [ite_eq_left hkb]; exact ExtHashMap.getElem?_eq_none fun hkh => by
              have hi : k ∈ mHdr.inter mPay := by
                rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                exact ⟨hkh, by rw [← huB, ExtHashMap.union_eq,
                  ExtHashMap.mem_union_iff]; exact Or.inl hkb⟩
              rw [hd0m] at hi; exact ExtHashMap.not_mem_empty hi
          · rw [ite_eq_right hkb]
        have hRegObj : region p eo.cap (mHdr.union mBody) := by
          have h1 : (region p 8 ⋆ region (p + 8#64) (eo.cap - 8)) (mHdr.union mBody) :=
            sep_iff.mpr ⟨mHdr, mBody, rfl, hDisjHB, dt_hdr_to_region8 hHdr, hRegBody⟩
          rwa [region_merge_eq (a := p) (n1 := 8) (n2 := eo.cap - 8) (n :=
            eo.cap) (by omega) hFitP] at h1
        exact hpNe (dt_live_of_multiHeap_not_in_other_region hMH hpL hq hRegObj
          (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hqHdr))
      · rw [← huB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqPay
        rcases hqPay with hqBody | hqBuf
        · have hDisjHB : mHdr.inter mBody = ∅ := by
            apply ExtHashMap.ext_getElem?; intro k
            rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
            by_cases hkb : k ∈ mBody
            · rw [ite_eq_left hkb]; exact ExtHashMap.getElem?_eq_none fun hkh => by
                have hi : k ∈ mHdr.inter mPay := by
                  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                  exact ⟨hkh, by rw [← huB, ExtHashMap.union_eq,
                    ExtHashMap.mem_union_iff]; exact Or.inl hkb⟩
                rw [hd0m] at hi; exact ExtHashMap.not_mem_empty hi
            · rw [ite_eq_right hkb]
          have hRegObj : region p eo.cap (mHdr.union mBody) := by
            have h1 : (region p 8 ⋆ region (p + 8#64) (eo.cap - 8)) (mHdr.union mBody) :=
              sep_iff.mpr ⟨mHdr, mBody, rfl, hDisjHB, dt_hdr_to_region8 hHdr, hRegBody⟩
            rwa [region_merge_eq (a := p) (n1 := 8) (n2 := eo.cap - 8) (n :=
              eo.cap) (by omega) hFitP] at h1
          exact hpNe (dt_live_of_multiHeap_not_in_other_region hMH hpL hq hRegObj
            (by rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hqBody))
        · exact hqdNe (dt_live_of_multiHeap_not_in_other_region hMH hdL hq hRegBuf hqBuf)

private theorem dt_lkHeapObjsMem_not_mem {H : LkHeapMap} {q : BitVec 64} {capQ : Nat}
    {mh : BitVec 64} {regs : List RegionEntry} {live : AllocMap} {mMH : Mem 64}
    (hMH : MultiHeapInv mh regs live mMH) (hq : live q = some capQ)
    (hObjOk : ∀ p eo, H p = some eo →
      live p = some eo.cap ∧ q ≠ p ∧ eo.pay.Wf eo.hdr eo.cap ∧
      (∀ d lc, eo.pay.mpzBuf? = some (d, lc) → live d = some lc ∧ q ≠ d)) :
    ∀ {addrs : List (BitVec 64)} {m : Mem 64}, lkHeapObjsMem H addrs m → q ∉ m
  | [], m, hm, hk => by
    unfold lkHeapObjsMem at hm; rw [emp_iff] at hm; subst hm; exact not_mem_empty hk
  | p :: tl, m, hm, hk => by
    unfold lkHeapObjsMem at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk
    rcases hk with hk1 | hk2
    · cases hHp : H p with
      | none => rw [hHp] at h1; exact False.elim h1
      | some eo =>
        rw [hHp] at h1
        have ⟨hpL, hpNe, hwf, hMpz⟩ := hObjOk p eo hHp
        exact dt_lkHeapObj_mem_in_live hMH hq hpL hpNe hMpz hwf h1 hk1
    · exact dt_lkHeapObjsMem_not_mem hMH hq hObjOk h2 hk2

public section

/-- Any live pointer `q` in a `MultiHeapInv` whose regions stay disjoint from `[mh, mh + 1552)`
lies strictly outside `mMH`. -/
theorem dt_multiHeapInv_not_mem_of_live {mh : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {mMH : Mem 64} {q : BitVec 64} {c : Nat}
    (hMH : MultiHeapInv mh regs live mMH)
    (hFitHdr : mh.toNat + 1552 < 2 ^ 64)
    (hDisjHdr : ∀ r ∈ regs, ∀ k, r.contains k → ¬ (mh.toNat ≤ k.toNat ∧ k.toNat < mh.toNat + 1552))
    (hq : live q = some c) :
    q ∉ mMH := by
  obtain ⟨st, hstWf, rfl, rfl, hmSt⟩ := hMH
  obtain ⟨i, hi, hri⟩ := dt_multiLive_exists hq
  have hqi := (hstWf.2.2.2.2.2.2.2 i hi).1.2.2.2.2.2 q c hri
  intro hqIn
  obtain ⟨mHdr, mRegs, hu, _, hHdr, hRegs⟩ := sep_iff.mp hmSt
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqIn
  rcases hqIn with hqH | hqR
  · exact hDisjHdr _ (List.getElem_mem hi) q hqi
      (dt_mheapHdr_mem_in_reg hstWf.2.1 hstWf.2.2.1 hstWf.2.2.2.1 hFitHdr hHdr hqH)
  · obtain ⟨j, hj, mj, ⟨stJ, hJwf, hJlive, hJmem⟩, hqj⟩ := dt_regionsMem_mem hRegs hqR
    by_cases hij : i = j
    · subst hij
      exact dt_heapMem_not_mem_of_liveAt hJwf.1 hJmem (hJlive.symm ▸ hri) hqj
    · have hdisj := hstWf.2.2.2.2.2.2.1 i j hi hj hij
      have hInJ := dt_heapMem_mem_in_pool hJwf.1 hJmem hqj
      rcases hdisj with h1 | h2 <;> (unfold RegionEntry.contains at hqi; omega)

/-- Any live `raw` pointer `q` (`raw q = some c`) inside a `LkDecodeZoneData` whose regions are
disjoint from `[rt, rt + 1600)` lies strictly inside some region `r ∈ w.regs` AND strictly outside
`w.mem`. -/
theorem dt_lkDecodeZone_ext_not_mem {rt q : BitVec 64} {c : Nat}
    {H : LkHeapMap} {raw : RawMap} {mW : Mem 64}
    (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty)
    (hFitRt : rt.toNat + 1600 < 2 ^ 64)
    (hDisjRt : ∀ r ∈ w.regs, ∀ k, r.contains k → ¬ (rt.toNat ≤ k.toNat ∧ k.toNat < rt.toNat + 1600))
    (hq : raw q = some c) (hmW : w.mem mW) :
    (∃ r ∈ w.regs, r.contains q) ∧ q ∉ mW := by
  have hLiveQ : w.live q = some c := w.rawInLive q c hq
  have ⟨hNotH, _, hNeDS, hNotMpz⟩ := w.rawDisj q c hq
  have hmWSp : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆
       (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        (lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])))) mW := by
    dsimp only [LkDecodeZoneData.mem] at hmW; fperm hmW
  obtain ⟨mMH, mRest1, hu1, _, hMH, hm1⟩ := sep_iff.mp hmWSp
  have hRegQ : ∃ r ∈ w.regs, r.contains q := by
    obtain ⟨st, hstWf, hRegsEq, hLiveEq, _⟩ := hMH
    have hL : multiLive st.regs q = some c := by rw [hRegsEq, hLiveEq]; exact hLiveQ
    obtain ⟨i, hi, hri⟩ := dt_multiLive_exists hL
    exact ⟨st.regs[i]'hi, by rw [← hRegsEq]; exact List.getElem_mem hi,
      (hstWf.2.2.2.2.2.2.2 i hi).1.2.2.2.2.2 q c hri⟩
  refine ⟨hRegQ, fun hqIn => ?_⟩
  rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqIn
  rcases hqIn with hqMH | hq1
  · exact dt_multiHeapInv_not_mem_of_live hMH (by omega)
      (fun r hr k hk ⟨h1, h2⟩ => hDisjRt r hr k hk ⟨h1, by omega⟩) hLiveQ hqMH
  obtain ⟨mMeta, mRest2, hu2, _, hMeta, hm2⟩ := sep_iff.mp hm1
  rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq1
  rcases hq1 with hqM | hq2
  · obtain ⟨r, hr, hrc⟩ := hRegQ
    have hRm := dt_lkRtMetaMem_in_reg hFitRt hMeta hqM
    exact hDisjRt r hr q hrc ⟨by omega, hRm.2⟩
  obtain ⟨mDS, mRest3, hu3, _, hDS, hm3⟩ := sep_iff.mp hm2
  rw [← hu3, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq2
  rcases hq2 with hqD | hq3
  · unfold lkDelStackMem at hDS
    by_cases hdc0 : w.rm.delCap = 0
    · rw [ite_eq_left hdc0, emp_iff] at hDS; subst hDS; exact not_mem_empty hqD
    · rw [ite_eq_right hdc0] at hDS
      have hcPos : 0 < w.rm.delCap := Nat.pos_of_ne_zero hdc0
      have ⟨_, hdsLive, hdsCapLe, hFitDS, hdsLenEq⟩ := w.capPos hcPos
      simp only [List.length_nil, Nat.zero_add] at hdsLenEq
      have hRegDS : region w.rm.delStack w.dsCapBytes mDS := by
        simp only [List.nil_append] at hDS
        have h1 : (region w.rm.delStack (8 * w.dsRest.length) ⋆
            region (w.rm.delStack + BitVec.ofNat 64 (w.rm.delCap * 8))
              (w.dsCapBytes - w.rm.delCap * 8)) mDS :=
          sep_mono2 (fun _ => array64_to_region (by omega)) (fun _ h => h) mDS hDS
        rw [Nat.mul_comm 8 w.dsRest.length, hdsLenEq] at h1
        rwa [region_merge_eq (a := w.rm.delStack) (n1 := w.rm.delCap * 8)
            (n2 := w.dsCapBytes - w.rm.delCap * 8) (n := w.dsCapBytes) (by omega) hFitDS] at h1
      exact hNeDS hcPos (dt_live_of_multiHeap_not_in_other_region hMH hdsLive hLiveQ hRegDS hqD)
  obtain ⟨mObjs, mQ, hu4, _, hObjs, hQ⟩ := sep_iff.mp hm3
  rw [← hu4, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq3
  rcases hq3 with hqO | hqQ
  · exact dt_lkHeapObjsMem_not_mem hMH hLiveQ (fun p eo hHp =>
      let hw := w.objWf p eo (Or.inl hHp)
      ⟨hw.2.2.2.2.1, (fun he => by subst he; rw [hNotH] at hHp; cases hHp), hw.2.2.2.2.2.1,
       fun d lc hmb => ⟨(hw.2.2.2.2.2.2.2 d lc hmb).2.2,
         fun he => hNotMpz p eo lc (Or.inl hHp) (he ▸ hmb)⟩⟩) hObjs hqO
  · unfold lkHeapObjsMem at hQ; rw [emp_iff] at hQ; subst hQ; exact not_mem_empty hqQ

/-- Generic `LkExtFramed` peeling lemma: removes `p` (`ext p = some capP`) and its region `P` from
`LkExtFramed ext (P ⋆ F)` whenever `F` has a unique fixed key domain! -/
theorem dt_fixedDom_framed_peel {rt p : BitVec 64} {capP : Nat}
    {H : LkHeapMap} {ext : AllocMap} {P F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ P ⋆ F) m)
    (hp : ext p = some capP)
    (hPReg : ∀ mp, P mp → region p capP mp)
    (hFixedF : ∀ m1 m2, F m1 → F m2 → ∀ k, k ∈ m1 ↔ k ∈ m2)
    (hFr : LkExtFramed ext (P ⋆ F)) :
    LkExtFramed (ext.erase p) F := by
  intro q c hq mx hmx
  have hne : q ≠ p := fun he => by subst he; simp [AllocMap.erase] at hq
  rw [AllocMap.erase_ne _ hne] at hq
  have hmR : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (P ⋆ F)) m := by fperm hm
  obtain ⟨_, mPF, _, _, _, hmPF⟩ := sep_iff.mp hmR
  obtain ⟨mP, mF, hu, _, hPm, hFm⟩ := sep_iff.mp hmPF
  have hqPF : q ∈ mPF := hFr q c hq mPF hmPF
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqPF
  have hqNotP : q ∉ mP := fun hIn =>
    hne (dl_live_in_region_eq hmR hp hq ⟨mP, hPReg mP hPm, hIn⟩).1
  exact (hFixedF mF mx hFm hmx q).mp (hqPF.resolve_left hqNotP)

end

#assert_std3 dtDomPresSpec
#assert_std3 dtDomPresSpec_mono
#assert_std3 dt_sfCanonΓL1_preserves_dom
#assert_std3 dt_sfCanonΓL1_has_domPres
#assert_std3 dt_multiHeapInv_not_mem_of_live
#assert_std3 dt_lkDecodeZone_ext_not_mem
#assert_std3 dt_fixedDom_framed_peel

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverDom
