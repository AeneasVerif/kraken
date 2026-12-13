/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarCert
public import LeanQbe.T.Examples.Flint.Spec.QqbarCert
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCert
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCertOrder
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Whole-Module `ModuleOk`, `QbeUnit`, & Soundness Headlines for `QqbarCert` (`333` Fns)
(`Flint/Proofs/QqbarCertUnit.lean`)

Assembles all `7` error-distinguished certified `qqbar` functions (`QqbarCert.lean` +
`QqbarCertOrder.lean`) on top of the verified `326`-function `flintQqbarRootsMod` (`QqbarRootsUnit`)
into:
* `flintQqbarCertSegCert`: reusable `Γ`-parametric segment certificate for the `7` functions.
* `flintQqbarCertMod_ok : ModuleOk flintQqbarCertModEnv flintQqbarCertMod` (`333` functions, `0`
  externs, `0` exits, strictly acyclic, `<= std3`, `0` `sorry`).
* `flintQqbarCertUnit : QbeUnit` and `@[interp_realization] flintQqbarCertInterpReal`.
* Unconditional closed-module semantic soundness headlines (`<= std3`):
  `flintQqbarCert_is_real_sound`, `flintQqbarCert_equal_sound`, `flintQqbarCert_cmp_re_sound`,
  `flintQqbarCert_cmp_im_sound`, `flintQqbarCert_cmp_root_order_sound`, and
  `flintQqbarCert_roots_fmpz_poly_real_sound` (including strict ascending root order).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Src.QqbarCert
open LeanQbe.T.Examples.Flint.Spec

@[expose] public section

/-- Lift a `SpecEntry` by `qqbarCertDomEq` while preserving `name`, `as`, `rs`, and `noExit`. -/
def specEntryWithDomEq (e : SpecEntry) : SpecEntry :=
  { e with spec := qqbarCertDomEq e.spec }

/-- Full `326`-row upstream specification table assumed by `flintQqbarCertSegCert` (every
`flintQqbarRootsModSpecs` entry lifted with exact byte-domain preservation `qqbarCertDomEq`). -/
def qqbarCertUpstreamSpecs : List SpecEntry :=
  flintQqbarRootsModSpecs.map specEntryWithDomEq

/-- Closed `333`-row specification table for `flintQqbarCertMod`. -/
def flintQqbarCertModSpecs : List SpecEntry :=
  qqbarCertUpstreamSpecs ++ flintQqbarCertFullSpecs

/-- Closed `333`-function specification environment for `flintQqbarCertMod`. -/
abbrev flintQqbarCertModEnv : Env := Env.ofTable flintQqbarCertModSpecs

end

/-! ## 1. General Domain-Preservation Lift (`wp_dom_eq`) for Any `ModuleOk` -/

private theorem cu_storeMem_dom_eq {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hok : storeOk m t a) : ∀ k, k ∈ storeMem m t a v ↔ k ∈ m := by
  obtain ⟨i, hi⟩ := hok
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, -⟩ := hi
  have hmap : ∀ j < t.bytes, a + BitVec.ofNat 64 j ∈ m :=
    fun j hj => Mem.mem_of_loadBytes hbs hj
  intro k
  simp only [storeMem, mem_storeInt_def, mem_storeBytes_def, union_eq, mem_union_iff]
  constructor
  · rintro (hk | hk)
    · exact hk
    · obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hk
      exact hmap j (by simpa [Int.toBytes_length] using hj)
  · intro hk; exact .inl hk

private theorem cu_argRel_eq {G : Ctx Val Val}
    (hG : ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ G → v1 = v2)
    {t : Ty} {a1 a2 : Arg Val t} (h : ArgRel G t a1 a2) : a1.val = a2.val := by
  cases h with
  | var hmem => exact hG hmem
  | imm _ => rfl

private theorem cu_trel_argRel_eq {G : Ctx Val Val}
    (hG : ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ G → v1 = v2)
    {ts : List Ty} {a1 a2 : Tup (Arg Val) ts} (h : TRel (ArgRel G) a1 a2) :
    vals a1 = vals a2 := by
  induction h with
  | nil => rfl
  | cons ha _ ih => exact Prod.ext (cu_argRel_eq hG ha) ih

private theorem cu_mem_zip_eq {ts : List Ty} {xs : Tup Val ts} :
    ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ Tup.zip xs xs → v1 = v2 := by
  induction ts with
  | nil => intro _ _ _ h; cases h
  | cons _ _ ih =>
    rcases xs with ⟨x, xs⟩
    intro t v1 v2 h
    simp only [Tup.zip, List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq; rfl
    · exact ih hmem

private def cuLiftDomJs (m0 : Mem 64) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (fun xs m' => (∀ k, k ∈ m' ↔ k ∈ m0) → J xs m', cuLiftDomJs m0 Js)

private theorem cu_mem_zip_liftDomJs (m0 : Mem 64) :
    ∀ {sig : List (List Ty)} (Js : Tup Cont sig) {ts} {j1 j2 : Cont ts},
      ⟨ts, j1, j2⟩ ∈ Tup.zip (cuLiftDomJs m0 Js) Js →
      ∀ xs (m' : Mem 64), (∀ k, k ∈ m' ↔ k ∈ m0) → j1 xs m' → j2 xs m'
  | [], (), _, _, _, hmem => by cases hmem
  | _ :: _, (J, Js), _, _, _, hmem => by
    simp only [cuLiftDomJs, Tup.zip, List.mem_cons] at hmem
    rcases hmem with heq | htl
    · cases heq; exact fun _ _ hdm hj => hj hdm
    · exact cu_mem_zip_liftDomJs m0 Js htl

private theorem cu_dom_eq_of_sep_region {m m' m_all m_out : Mem 64} {p : BitVec 64}
    {size : Nat} {bs : List UInt8} (hlen : bs.length = size)
    (h1 : (Eq m ⋆ bytes p bs) m_all) (h2 : (Eq m' ⋆ region p size) m_out)
    (hdom : ∀ k, k ∈ m_out ↔ k ∈ m_all) : ∀ k, k ∈ m' ↔ k ∈ m := by
  rcases sep_iff.mp h1 with ⟨_, _, hu1, hd1, rfl, rfl⟩
  rcases sep_iff.mp h2 with ⟨_, _, hu2, hd2, rfl, ⟨bs', hlen', rfl⟩⟩
  intro k
  have hreg : k ∈ bs'.At p ↔ k ∈ bs.At p := by rw [mem_At_iff, mem_At_iff, hlen', hlen]
  have hdisj1 : ¬ (k ∈ m ∧ k ∈ bs.At p) := fun ⟨hm1, hb1⟩ =>
    eq_empty_iff_forall_not_mem.mp hd1 k (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hb1⟩)
  have hdisj2 : ¬ (k ∈ m' ∧ k ∈ bs'.At p) := fun ⟨hm2, hb2⟩ =>
    eq_empty_iff_forall_not_mem.mp hd2 k (by rw [inter_eq, mem_inter_iff]; exact ⟨hm2, hb2⟩)
  have hall := hdom k
  rw [← hu1, ← hu2, union_eq, union_eq, mem_union_iff, mem_union_iff] at hall
  grind

mutual
private theorem cu_wp_dom_eq_wf {Γ1 Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hΓ : ∀ f as bs xs (m : Mem 64) P E, Γ1 f as bs xs m P E →
      Γ f as bs xs m (fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) E)
    {m0 : Mem 64} {G : Ctx Val Val} {D : Ctx Cont Cont} {e1 e2 : Expr Val Cont rs}
    (hwf : Wf G D e1 e2)
    (hG : ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ G → v1 = v2)
    (hD : ∀ {ts} {j1 j2 : Cont ts}, ⟨ts, j1, j2⟩ ∈ D →
      ∀ xs (m : Mem 64), (∀ k, k ∈ m ↔ k ∈ m0) → j1 xs m → j2 xs m) :
    ∀ (m : Mem 64), (∀ k, k ∈ m ↔ k ∈ m0) →
      wp Γ1 Q X e1 m → wp Γ (fun r m' => Q r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) X e2 m := by
  cases hwf with
  | let_ hop hk =>
    intro m hdom h
    cases hop with
    | mk code hargs =>
      dsimp only [wp, Op.wp] at h ⊢
      rw [← cu_trel_argRel_eq hG hargs]
      exact OpCode.wp_mono code _ (fun r => cu_wp_dom_eq_wf hΓ (hk r r) (fun hmem => by
        rcases List.mem_append.mp hmem with hl | hr
        · exact cu_mem_zip_eq hl
        · exact hG hr) hD m hdom) h
  | roAddr _ _ => intro _ _ h; exact False.elim h
  | fnAddr _ _ => intro _ _ h; exact False.elim h
  | load _ ha hk =>
    intro m hdom ⟨v, hv, h⟩
    rw [cu_argRel_eq hG ha] at hv
    exact ⟨v, hv, cu_wp_dom_eq_wf hΓ (hk v v) (fun hmem => by
      rcases List.mem_cons.mp hmem with heq | hr
      · cases heq; rfl
      · exact hG hr) hD m hdom h⟩
  | store hv ha hk =>
    intro m hdom ⟨hok, h⟩
    dsimp only [wp]
    rw [cu_argRel_eq hG ha] at hok h
    rw [cu_argRel_eq hG hv] at h
    exact ⟨hok, cu_wp_dom_eq_wf hΓ hk hG hD _
      (fun k => (cu_storeMem_dom_eq hok k).trans (hdom k)) h⟩
  | call f hargs hk =>
    intro m hdom ⟨P, E, hcall, hP, hE⟩
    rw [cu_trel_argRel_eq hG hargs] at hcall
    exact ⟨fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m, E, hΓ f _ _ _ m P E hcall,
      fun r m' ⟨hr, hd'⟩ => cu_wp_dom_eq_wf hΓ (hk r r) (fun hmem => by
        rcases List.mem_append.mp hmem with hl | hr'
        · exact cu_mem_zip_eq hl
        · exact hG hr') hD m' (fun k => (hd' k).trans (hdom k)) (hP r m' hr), hE⟩
  | callTable tbl hidx hargs hk =>
    intro m hdom ⟨f, htbl, P, E, hcall, hP, hE⟩
    rw [cu_argRel_eq hG hidx] at htbl
    rw [cu_trel_argRel_eq hG hargs] at hcall
    exact ⟨f, htbl, fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m, E, hΓ f _ _ _ m P E hcall,
      fun r m' ⟨hr, hd'⟩ => cu_wp_dom_eq_wf hΓ (hk r r) (fun hmem => by
        rcases List.mem_append.mp hmem with hl | hr'
        · exact cu_mem_zip_eq hl
        · exact hG hr') hD m' (fun k => (hd' k).trans (hdom k)) (hP r m' hr), hE⟩
  | callInd _ _ _ => intro _ _ h; exact False.elim h
  | stackalloc size align hbody hk =>
    intro m hdom ⟨hsok, h⟩
    refine ⟨hsok, fun p bs halign hlen m_all hm_all done hdone => ?_⟩
    let done1 : Cont _ := fun res m_out => (∀ k, k ∈ m_out ↔ k ∈ m_all) → done res m_out
    have hbody1 := h p bs halign hlen m_all hm_all done1 (fun res m_out ⟨m', hm', hwk⟩ hdomOut =>
      hdone res m_out ⟨m', hm', cu_wp_dom_eq_wf hΓ (hk res res) (fun hmem => by
        rcases List.mem_append.mp hmem with hl | hr'
        · exact cu_mem_zip_eq hl
        · exact hG hr') hD m'
        (fun k => (cu_dom_eq_of_sep_region hlen hm_all hm' hdomOut k).trans (hdom k)) hwk⟩)
    refine wp_mono
      (Q := fun r m_out => (∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m') ∧
        ∀ k, k ∈ m_out ↔ k ∈ m_all)
      (fun r m_out ⟨⟨m', hm', hq⟩, hdomOut⟩ =>
        ⟨m', hm', hq, fun k => (cu_dom_eq_of_sep_region hlen hm_all hm' hdomOut k).trans (hdom k)⟩)
      (fun _ _ _ _ hx => hx) _ m_all ?_
    exact cu_wp_dom_eq_wf hΓ (hbody p p done1 done) (fun hmem => by
      rcases List.mem_cons.mp hmem with heq | hr
      · cases heq; rfl
      · exact hG hr) (fun hmem => by
      rcases List.mem_cons.mp hmem with heq | hnil
      · cases heq; exact fun _ _ hd hd1 => hd1 hd
      · nomatch hnil) m_all (fun _ => Iff.rfl) hbody1
  | jnz hc ht he =>
    intro m hdom h
    dsimp only [wp] at h ⊢
    rw [cu_argRel_eq hG hc] at h
    exact ⟨fun htrue => cu_wp_dom_eq_wf hΓ ht hG hD m hdom (h.1 htrue),
      fun hfalse => cu_wp_dom_eq_wf hΓ he hG hD m hdom (h.2 hfalse)⟩
  | jump hj hargs =>
    intro m hdom h
    dsimp only [wp] at h ⊢
    rw [cu_trel_argRel_eq hG hargs] at h
    exact hD hj _ m hdom h
  | ret hargs =>
    intro m hdom h
    dsimp only [wp] at h ⊢
    rw [cu_trel_argRel_eq hG hargs] at h
    exact ⟨h, hdom⟩
  | exit _ hargs =>
    intro m _ h
    dsimp only [wp] at h ⊢
    rw [cu_trel_argRel_eq hG hargs] at h
    exact h
  | hlt => intro _ _ h; exact h
  | group hb hk =>
    intro m hdom h Js2 hc2
    have hDall : ∀ {ts} {j1 j2 : Cont ts}, ⟨ts, j1, j2⟩ ∈ Tup.zip (cuLiftDomJs m0 Js2) Js2 ++ D →
        ∀ xs (m' : Mem 64), (∀ k, k ∈ m' ↔ k ∈ m0) → j1 xs m' → j2 xs m' := by
      intro ts j1 j2 hmem
      rcases List.mem_append.mp hmem with hl | hr
      · exact cu_mem_zip_liftDomJs m0 Js2 hl
      · exact hD hr
    have hClosed1 : Closed Γ1 Q X _ (cuLiftDomJs m0 Js2) :=
      cu_wp_dom_eq_wfb hΓ (hb (cuLiftDomJs m0 Js2) Js2) hG hDall Js2 hc2
    exact cu_wp_dom_eq_wf hΓ (hk (cuLiftDomJs m0 Js2) Js2) hG hDall m hdom
      (h (cuLiftDomJs m0 Js2) hClosed1)

private theorem cu_wp_dom_eq_wfb {Γ1 Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hΓ : ∀ f as bs xs (m : Mem 64) P E, Γ1 f as bs xs m P E →
      Γ f as bs xs m (fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) E)
    {m0 : Mem 64} {G : Ctx Val Val} {D : Ctx Cont Cont} {sig : List (List Ty)}
    {bs1 bs2 : Blocks Val Cont rs sig} (hwf : WfB G D bs1 bs2)
    (hG : ∀ {t} {v1 v2 : Val t}, ⟨t, v1, v2⟩ ∈ G → v1 = v2)
    (hD : ∀ {ts} {j1 j2 : Cont ts}, ⟨ts, j1, j2⟩ ∈ D →
      ∀ xs (m : Mem 64), (∀ k, k ∈ m ↔ k ∈ m0) → j1 xs m → j2 xs m) :
    ∀ (Js : Tup Cont sig),
      Closed Γ (fun r m' => Q r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m0) X bs2 Js →
      Closed Γ1 Q X bs1 (cuLiftDomJs m0 Js) := by
  cases hwf with
  | nil => intro _ _; trivial
  | cons hb hrest =>
    rintro ⟨J, Js⟩ ⟨hJ, hJs⟩
    refine ⟨fun xs m' hwp hdm => hJ xs m' (cu_wp_dom_eq_wf hΓ (hb xs xs) (fun hmem => by
      rcases List.mem_append.mp hmem with hl | hr
      · exact cu_mem_zip_eq hl
      · exact hG hr) hD m' hdm hwp), cu_wp_dom_eq_wfb hΓ hrest hG hD Js hJs⟩
end

private theorem cu_wp_dom_eq {Γ1 Γ : Env} {as rs : List Ty} {f : Func as rs}
    (hf : Func.Wf f) {Q : Post rs} {X : XPost}
    (hΓ : ∀ g cs ds xs (m : Mem 64) P E, Γ1 g cs ds xs m P E →
      Γ g cs ds xs m (fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) E)
    (xs : Tup Val as) (m : Mem 64) (h : Func.wp Γ1 f xs m Q X) :
    Func.wp Γ f xs m (fun r m' => Q r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) X :=
  cu_wp_dom_eq_wf hΓ (hf Val Val Cont Cont xs xs) cu_mem_zip_eq (fun hmem => nomatch hmem) m
    (fun _ => Iff.rfl) h

private theorem cu_ofTable_to_mem :
    ∀ {tbl : List SpecEntry} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
      {P : Post bs} {E : XPost},
      Env.ofTable tbl f as bs xs m P E →
      ∃ e ∈ tbl, ∃ h : e.name = f ∧ e.as = as ∧ e.rs = bs, e.cast h.2.1 h.2.2 xs m P E
  | [], _, _, _, _, _, _, _, h => False.elim h
  | e :: es, _, _, _, _, _, _, _, h => by
    rcases h with ⟨heq, hcast⟩ | ⟨_, htl⟩
    · exact ⟨e, List.mem_cons_self .., heq, hcast⟩
    · obtain ⟨e', he', heq', hcast'⟩ := cu_ofTable_to_mem htl
      exact ⟨e', List.mem_cons_of_mem _ he', heq', hcast'⟩

private theorem cu_sat_of_sat_domEq {Γ : Env} {tbl : List SpecEntry}
    (h : Γ.Sat (tbl.map specEntryWithDomEq)) : Γ.Sat tbl := by
  intro e he xs m Q X hEff
  have hRow := h (specEntryWithDomEq e) (List.mem_map_of_mem he)
  exact hRow xs m Q X ⟨Q, hEff, fun _ _ hq _ => hq⟩

private theorem cu_tableImpl_domEq_of_moduleOk {Γ : Env} {M : Module} {tbl : List SpecEntry}
    (hMod : ModuleOk (Env.ofTable tbl) M)
    (hsig : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    (hSat : Γ.Sat (tbl.map specEntryWithDomEq)) :
    TableImpl Γ M.fns (tbl.map specEntryWithDomEq) := by
  have hndM : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hMod.nodup).1
  have hnd : (tbl.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq hsig]; exact hndM
  have hΓ : ∀ f as bs xs (m : Mem 64) P E, Env.ofTable tbl f as bs xs m P E →
      Γ f as bs xs m (fun r m' => P r m' ∧ ∀ k, k ∈ m' ↔ k ∈ m) E := by
    intro f as bs xs m P E hCall
    obtain ⟨e, he, ⟨rfl, rfl, rfl⟩, hCast⟩ := cu_ofTable_to_mem hCall
    exact hSat (specEntryWithDomEq e) (List.mem_map_of_mem he) xs m _ E
      ⟨P, hCast, fun _ _ hp hd => ⟨hp, hd⟩⟩
  suffices hAux : ∀ (pre fs : List Fn) (es : List SpecEntry),
      M.fns = pre ++ fs → es.map SpecEntry.sig = fs.map Fn.sig → (∀ e ∈ es, e ∈ tbl) →
      TableImpl Γ fs (es.map specEntryWithDomEq) from
    hAux [] M.fns tbl rfl hsig (fun _ h => h)
  intro pre fs
  induction fs generalizing pre with
  | nil =>
    intro es _ hSig _
    cases es with
    | nil => trivial
    | cons _ _ => simp at hSig
  | cons fn post ih =>
    intro es hSplit hSig hSub
    cases es with
    | nil => simp at hSig
    | cons e es' =>
      simp only [List.map_cons, List.cons.injEq] at hSig
      obtain ⟨hEqSig, hSigTl⟩ := hSig
      have hNm : e.name = fn.name := congrArg Prod.fst hEqSig
      have hAs : e.as = fn.as := congrArg (fun s => s.2.1) hEqSig
      have hRs : e.rs = fn.rs := congrArg (fun s => s.2.2) hEqSig
      have ⟨hwf, _, hwp⟩ := hMod.fnsOk pre fn post hSplit
      have heMem : e ∈ tbl := hSub e (List.mem_cons_self ..)
      refine ⟨⟨⟨hNm, hAs, hRs⟩, ?_⟩, ih (pre ++ [fn]) es'
        (by rw [hSplit, List.append_assoc]; rfl) hSigTl
        (fun e' he' => hSub e' (List.mem_cons_of_mem _ he'))⟩
      rcases e with ⟨nm, as, rs, sp, noEx⟩
      dsimp only [SpecEntry.sig, Fn.sig] at hNm hAs hRs
      subst hNm; subst hAs; subst hRs
      rintro xs m Q X ⟨Q0, hEff, himpl⟩
      have hEnv : Env.ofTable tbl fn.name fn.as fn.rs xs m Q0 X :=
        Env.ofTable_of_mem heMem hnd hEff
      exact wp_mono (fun r m' ⟨hq0, hdom⟩ => himpl r m' hq0 hdom) (fun _ _ _ _ hx => hx) _ m
        (cu_wp_dom_eq hwf hΓ xs m (hwp xs m Q0 X hEnv))

/-! ## 2. Segment Certificate, Closed `333`-Fn `ModuleOk`, & `QbeUnit` -/

public section

theorem flintQqbarCert_allFns_wf : AllFns Fn.Wf flintQqbarCert_fns := by
  simp only [AllFns, flintQqbarCert_fns]
  exact ⟨qqbar_is_real_cert_wf, qqbar_equal_cert_wf, qqbar_cmp_part_cert_wf,
    qqbar_cmp_re_cert_wf, qqbar_cmp_im_cert_wf, qqbar_cmp_root_order_cert_wf,
    qqbar_roots_fmpz_poly_real_cert_wf, trivial⟩

theorem flintQqbarCertFullSpecs_sigs :
    flintQqbarCertFullSpecs.map SpecEntry.sig = flintQqbarCert_fns.map Fn.sig := rfl

private theorem has_of_mem_qqbarCert {Γ : Env} (h : Γ.Sat flintQqbarCertFullSpecs)
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (he : ⟨nm, as, rs, S, false⟩ ∈ flintQqbarCertFullSpecs) : Γ.Has nm S :=
  h.has_of_noExit_false he rfl

/-- Reusable `Γ`-parametric segment certificate for all `7` FLINT `qqbar_cert` C0 functions. -/
theorem flintQqbarCertSegCert :
    SegCert qqbarCertUpstreamSpecs flintQqbarCert_fns flintQqbarCertFullSpecs := by
  intro Γ hDeps hOwn
  have hOrig : Γ.Sat flintQqbarRootsModSpecs := cu_sat_of_sat_domEq hDeps
  have hPreQr := hOrig.left
  have hPreQp := hPreQr.left
  have hPreQb := hPreQp.left
  have hQbMod := hPreQp.right
  have hPreZp := hPreQb.left
  have hZpMod := hPreQb.right
  have hPreAcb := hPreZp.left
  have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left
  have hArb := hPreAcb.right
  have hArf := hPreArb.right
  have hZp := sat_fmpzPolyFullSpecs_of_qqbar hZpMod
  have hQb := sat_qqbarFullSpecs_of_module hQbMod
  -- Upstream capabilities
  have hScrAlloc := has_arb_ctx_alloc hArf
  have hArbZero := has_arb_zero hArb
  have hArbAbs := has_arb_abs hArb
  have hArbGt := has_arb_gt hArb
  have hArbLt := has_arb_lt hArb
  have hAcbSet := has_acb_set hAcb
  have hOverlaps := has_acb_overlaps hAcb
  have hArenaAlloc := has_fmpz_poly_arena_alloc hZp
  have hAllocQp := has_qqbar_alloc_qp hQb
  have hInit := has_qqbar_init hQb
  have hRefine := has_qqbar_refine_enclosure hQb
  have hIsReal := has_qqbar_is_real hQb
  have hEqual := has_qqbar_equal hQb
  have hConj := has_qqbar_conj hQb
  have hPartEq := has_qqbar_part_equal_exact hQb
  have hRealCert : Γ.Has "qqbar_roots_fmpq_poly_real_cert"
      (qqbarCertDomEq qqbarRootsFmpqPolyRealCertFullSpec) := by
    have hMem : ⟨"qqbar_roots_fmpq_poly_real_cert", [i64, i64, i64, i64], [i64],
        qqbarRootsFmpqPolyRealCertFullSpec, false⟩ ∈ flintQqbarRootsModSpecs := by
      dsimp only [flintQqbarRootsModSpecs]
      exact List.mem_append_right _ (by simp [flintQqbarRootsFullSpecs])
    exact hDeps.has_of_noExit_false (List.mem_map_of_mem hMem) rfl
  -- Own capabilities
  have hIsRealCert : Γ.Has "qqbar_is_real_cert" qqbarIsRealCertSpec :=
    has_of_mem_qqbarCert hOwn (by simp [flintQqbarCertFullSpecs])
  have hEqualCert : Γ.Has "qqbar_equal_cert" qqbarEqualCertSpec :=
    has_of_mem_qqbarCert hOwn (by simp [flintQqbarCertFullSpecs])
  have hCmpPartCert : Γ.Has "qqbar_cmp_part_cert" qqbarCmpPartCertSpec :=
    has_of_mem_qqbarCert hOwn (by simp [flintQqbarCertFullSpecs])
  have hCmpReCert : Γ.Has "qqbar_cmp_re_cert" qqbarCmpReCertSpec :=
    has_of_mem_qqbarCert hOwn (by simp [flintQqbarCertFullSpecs])
  have hCmpImCert : Γ.Has "qqbar_cmp_im_cert" qqbarCmpImCertSpec :=
    has_of_mem_qqbarCert hOwn (by simp [flintQqbarCertFullSpecs])
  simp only [TableImpl, flintQqbarCert_fns, flintQqbarCertFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, qqbar_is_real_cert_wp Γ hIsReal hScrAlloc hAcbSet hArbZero
      hArbGt hArbLt hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_equal_cert_wp Γ hEqual hOverlaps hScrAlloc hAcbSet hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cmp_part_cert_wp Γ hArbLt hArbGt hIsReal hEqual hScrAlloc
      hAcbSet hRefine hPartEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cmp_re_cert_wp Γ hCmpPartCert⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cmp_im_cert_wp Γ hCmpPartCert⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cmp_root_order_cert_wp Γ hIsRealCert hEqualCert hCmpReCert
      hCmpImCert hScrAlloc hAcbSet hArbAbs hArbLt hArbGt hArenaAlloc hInit hConj
      hEqual hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_roots_fmpz_poly_real_cert_wp Γ hAllocQp hRealCert⟩,
    trivial⟩

theorem flintQqbarCertMod_allFns_wf : AllFns Fn.Wf flintQqbarCertMod.fns :=
  AllFns.append flintQqbarRootsMod_allFns_wf flintQqbarCert_allFns_wf

private theorem qqbarCertUpstreamSpecs_sigs :
    qqbarCertUpstreamSpecs.map SpecEntry.sig = flintQqbarRootsMod.fns.map Fn.sig := by
  have hMap : ∀ xs : List SpecEntry,
      (xs.map specEntryWithDomEq).map SpecEntry.sig = xs.map SpecEntry.sig := fun xs => by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [specEntryWithDomEq, SpecEntry.sig, ih]
  rw [qqbarCertUpstreamSpecs, hMap, flintQqbarRootsMod_sigs]

theorem flintQqbarCertMod_sigs :
    flintQqbarCertModSpecs.map SpecEntry.sig = flintQqbarCertMod.fns.map Fn.sig := by
  simp only [flintQqbarCertModSpecs, flintQqbarCertMod, List.map_append,
    qqbarCertUpstreamSpecs_sigs, flintQqbarCertFullSpecs_sigs]

theorem flintQqbarCertMod_checkAcyclicTrie : flintQqbarCertMod.checkAcyclicTrie = true := by
  decide +kernel

/-- Closed whole-module FrameCalc soundness for all `333` functions in `flintQqbarCertMod`
(`326` `flintQqbarRootsMod` + `7` `flintQqbarCert_fns`; `0` externs, `0` exits, strictly acyclic,
`<= std3`, `0` `sorry`). -/
theorem flintQqbarCertMod_ok : ModuleOk flintQqbarCertModEnv flintQqbarCertMod := by
  refine ModuleOk.ofCanonicalTrie flintQqbarCertMod_checkAcyclicTrie flintQqbarCertMod_allFns_wf
    (names_eq_of_sigs_eq flintQqbarCertMod_sigs) fun Γ hSat => ?_
  have hUp : Γ.Sat qqbarCertUpstreamSpecs := hSat.left
  have hOwn : Γ.Sat flintQqbarCertFullSpecs := hSat.right
  have hRootsImpl : TableImpl Γ flintQqbarRootsMod.fns qqbarCertUpstreamSpecs :=
    cu_tableImpl_domEq_of_moduleOk flintQqbarRootsMod_ok flintQqbarRootsMod_sigs hUp
  have hCertImpl : TableImpl Γ flintQqbarCert_fns flintQqbarCertFullSpecs :=
    flintQqbarCertSegCert Γ hUp hOwn
  exact TableImpl.append_sigs hRootsImpl qqbarCertUpstreamSpecs_sigs hCertImpl

/-- Unconditional verified arch-free `QbeUnit` for FLINT `qqbar_cert` (`333` functions). -/
@[expose] def flintQqbarCertUnit : QbeUnit :=
  ⟨flintQqbarCertMod, flintQqbarCertModEnv, flintQqbarCertMod_ok⟩

/-- Registered verified interpreter realization for `flintQqbarCertUnit`. -/
@[interp_realization]
public noncomputable def flintQqbarCertInterpReal : InterpRealization flintQqbarCertUnit :=
  InterpRealization.ofUnit flintQqbarCertUnit rfl

/-! ## 3. Unconditional Closed-Module Semantic Soundness Headlines (`BRep` Subset A) -/

private theorem flintQqbarCertModEnv_sat : flintQqbarCertModEnv.Sat flintQqbarCertModSpecs := by
  have hndM : (flintQqbarCertMod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp flintQqbarCertMod_ok.nodup).1
  have hndS : (flintQqbarCertModSpecs.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq flintQqbarCertMod_sigs]; exact hndM
  exact Env.Sat.ofTable_self hndS

private theorem flintQqbarCert_wp_of_has {fn : Fn} {S : Spec fn.as fn.rs}
    (hMem : fn ∈ flintQqbarCertMod.fns) (hHas : flintQqbarCertModEnv.Has fn.name S) :
    ∀ xs m Q X, S xs m Q X → Func.wp flintQqbarCertModEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hSplit⟩ := List.append_of_mem hMem
  have ⟨_, _, hwp⟩ := flintQqbarCertMod_ok.fnsOk pre fn post hSplit
  intro xs m Q X hS
  exact hwp xs m Q X (hHas xs m Q X hS)

private theorem flintQqbarCert_has_cert {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hMem : ⟨nm, as, rs, S, false⟩ ∈ flintQqbarCertFullSpecs) :
    flintQqbarCertModEnv.Has nm S :=
  flintQqbarCertModEnv_sat.has_of_noExit_false
    (by dsimp only [flintQqbarCertModSpecs]; exact List.mem_append_right _ hMem) rfl

/-- End-to-end closed-module soundness of `qqbar_is_real_cert` (`333` fns, `0` externs, `<= std3`):
returns `1` only when `Im(zx) = 0`, `0` only when `Im(zx) ≠ 0`, and `-2` on OOM/uncertified. -/
theorem flintQqbarCert_is_real_sound
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m) :
    Func.wp flintQqbarCertModEnv qqbar_is_real_cert.body (ctxPtr, xPtr, ()) m
      (fun r m' => ∃ st' : PoolState,
        (r.1 = BitVec.ofInt 64 (-2) ∨ r.1 = 0#64 ∨ r.1 = 1#64) ∧
        st'.Wf ∧ st.Extends st' ∧
        (r.1 = 1#64 → zx.2 = 0) ∧ (r.1 = 0#64 → zx.2 ≠ 0) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : qqbar_is_real_cert ∈ flintQqbarCertMod.fns := by
    simp [flintQqbarCertMod, flintQqbarCert_fns]
  have hHas : flintQqbarCertModEnv.Has "qqbar_is_real_cert" qqbarIsRealCertSpec :=
    flintQqbarCert_has_cert (by simp [flintQqbarCertFullSpecs])
  exact flintQqbarCert_wp_of_has hMem hHas _ m _ _
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R, hst, har, hm,
      fun rc st' m' hrc hwf' hExt h1 h0 hm' => ⟨st', hrc, hwf', hExt, h1, h0, hm'⟩⟩

/-- End-to-end closed-module soundness of `qqbar_equal_cert` (`333` fns, `0` externs, `<= std3`):
returns `1` only when `zx = zy`, `0` only when `zx ≠ zy`, and `-2` on OOM/uncertified. -/
theorem flintQqbarCert_equal_sound
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    Func.wp flintQqbarCertModEnv qqbar_equal_cert.body (ctxPtr, xPtr, yPtr, ()) m
      (fun r m' => ∃ st' : PoolState,
        (r.1 = BitVec.ofInt 64 (-2) ∨ r.1 = 0#64 ∨ r.1 = 1#64) ∧
        st'.Wf ∧ st.Extends st' ∧
        (r.1 = 1#64 → zx = zy) ∧ (r.1 = 0#64 → zx ≠ zy) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : qqbar_equal_cert ∈ flintQqbarCertMod.fns := by
    simp [flintQqbarCertMod, flintQqbarCert_fns]
  have hHas : flintQqbarCertModEnv.Has "qqbar_equal_cert" qqbarEqualCertSpec :=
    flintQqbarCert_has_cert (by simp [flintQqbarCertFullSpecs])
  exact flintQqbarCert_wp_of_has hMem hHas _ m _ _
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hst, har, hm, fun rc st' m' hrc hwf' hExt h1 h0 hm' => ⟨st', hrc, hwf', hExt, h1, h0, hm'⟩⟩

/-- End-to-end closed-module soundness of `qqbar_cmp_re_cert` (`333` fns, `0` externs, `<= std3`):
certifies exact real-part order (`-1`: `Re x < Re y`, `0`: `Re x = Re y`, `+1`: `Re y < Re x`,
`-2`: OOM/uncertified). -/
theorem flintQqbarCert_cmp_re_sound
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    Func.wp flintQqbarCertModEnv qqbar_cmp_re_cert.body (ctxPtr, xPtr, yPtr, ()) m
      (fun r m' => ∃ st' : PoolState,
        (r.1 = BitVec.ofInt 64 (-2) ∨ r.1 = BitVec.ofInt 64 (-1) ∨ r.1 = 0#64 ∨ r.1 = 1#64) ∧
        st'.Wf ∧ st.Extends st' ∧
        (r.1 = BitVec.ofInt 64 (-1) → zx.1 < zy.1) ∧
        (r.1 = 0#64 → zx.1 = zy.1) ∧
        (r.1 = 1#64 → zy.1 < zx.1) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : qqbar_cmp_re_cert ∈ flintQqbarCertMod.fns := by
    simp [flintQqbarCertMod, flintQqbarCert_fns]
  have hHas : flintQqbarCertModEnv.Has "qqbar_cmp_re_cert" qqbarCmpReCertSpec :=
    flintQqbarCert_has_cert (by simp [flintQqbarCertFullSpecs])
  exact flintQqbarCert_wp_of_has hMem hHas _ m _ _
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hst, har, hm, fun rc st' m' hrc hwf' hExt hlt heq hgt hm' =>
        ⟨st', hrc, hwf', hExt, hlt, heq, hgt, hm'⟩⟩

/-- End-to-end closed-module soundness of `qqbar_cmp_im_cert` (`333` fns, `0` externs, `<= std3`):
certifies exact imaginary-part order (`-1`: `Im x < Im y`, `0`: `Im x = Im y`, `+1`: `Im y < Im x`,
`-2`: OOM/uncertified). -/
theorem flintQqbarCert_cmp_im_sound
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    Func.wp flintQqbarCertModEnv qqbar_cmp_im_cert.body (ctxPtr, xPtr, yPtr, ()) m
      (fun r m' => ∃ st' : PoolState,
        (r.1 = BitVec.ofInt 64 (-2) ∨ r.1 = BitVec.ofInt 64 (-1) ∨ r.1 = 0#64 ∨ r.1 = 1#64) ∧
        st'.Wf ∧ st.Extends st' ∧
        (r.1 = BitVec.ofInt 64 (-1) → zx.2 < zy.2) ∧
        (r.1 = 0#64 → zx.2 = zy.2) ∧
        (r.1 = 1#64 → zy.2 < zx.2) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : qqbar_cmp_im_cert ∈ flintQqbarCertMod.fns := by
    simp [flintQqbarCertMod, flintQqbarCert_fns]
  have hHas : flintQqbarCertModEnv.Has "qqbar_cmp_im_cert" qqbarCmpImCertSpec :=
    flintQqbarCert_has_cert (by simp [flintQqbarCertFullSpecs])
  exact flintQqbarCert_wp_of_has hMem hHas _ m _ _
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hst, har, hm, fun rc st' m' hrc hwf' hExt hlt heq hgt hm' =>
        ⟨st', hrc, hwf', hExt, hlt, heq, hgt, hm'⟩⟩

/-- End-to-end closed-module soundness of `qqbar_cmp_root_order_cert` (`333` fns, `0` externs,
`<= std3`): certifies non-vacuous strict root ordering (`RootOrderCertSound r.1 zx zy`). -/
theorem flintQqbarCert_cmp_root_order_sound
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    Func.wp flintQqbarCertModEnv qqbar_cmp_root_order_cert.body (ctxPtr, xPtr, yPtr, ()) m
      (fun r m' => ∃ st' : PoolState,
        st'.Wf ∧ st.Extends st' ∧ RootOrderCertSound r.1 zx zy ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : qqbar_cmp_root_order_cert ∈ flintQqbarCertMod.fns := by
    simp [flintQqbarCertMod, flintQqbarCert_fns]
  have hHas : flintQqbarCertModEnv.Has "qqbar_cmp_root_order_cert" qqbarCmpRootOrderCertSpec :=
    flintQqbarCert_has_cert (by simp [flintQqbarCertFullSpecs])
  exact flintQqbarCert_wp_of_has hMem hHas _ m _ _
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hst, har, hm, fun rc st' m' hwf' hExt hord hm' => ⟨st', hwf', hExt, hord, hm'⟩⟩

private theorem realRootCertZ_strict_asc {P : FmpzPoly} {ivals : List (Rat × Rat)}
    {roots : List (FmpzPoly × CComplex)} (hCert : RealRootCertZ P ivals roots) :
    ∀ (i j : Nat) (hi : i < roots.length) (hj : j < roots.length),
      i < j → (roots[i]'hi).2.1 < (roots[j]'hj).2.1 := by
  obtain ⟨_, _, _, _, _, _, hIvEq, _, hEach, hAsc, _, _⟩ := hCert
  intro i j hi hj hij
  have hiIv : i < ivals.length := by omega
  have hjIv : j < ivals.length := by omega
  have h1 : (roots[i]'hi).2.1 < CReal.ofRat (ivals[i]'hiIv).2 := (hEach i hi hiIv).2.2.2.2.2.1
  have h2 : CReal.ofRat (ivals[i]'hiIv).2 < CReal.ofRat (ivals[j]'hjIv).1 :=
    (CReal.ofRat_lt_iff _ _).mpr (hAsc i j hiIv hjIv hij)
  have h3 : CReal.ofRat (ivals[j]'hjIv).1 < (roots[j]'hj).2.1 := (hEach j hj hjIv).2.2.2.2.1
  grind

/-- End-to-end closed-module soundness of `qqbar_roots_fmpz_poly_real_cert` (`333` fns, `0` externs,
`<= std3`): isolates all real roots of `P : FmpzPoly` with full `RealRootCertZ P ivals roots`
certification and strict ascending order `i < j → (roots[i]).2.1 < (roots[j]).2.1`. -/
theorem flintQqbarCert_roots_fmpz_poly_real_sound
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr : BitVec 64}
    {scrCap allocP cap : Nat} {st : PoolState} {ar : ArenaState} {P : FmpzPoly}
    {dRoots dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hPlen : P.length < 2 ^ 54)
    (hdegCap : P.length - 1 ≤ cap) (hcap : cap < 2 ^ 54)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m) :
    Func.wp flintQqbarCertModEnv qqbar_roots_fmpz_poly_real_cert.body
      (ctxPtr, rootsPtr, ivalsPtr, pPtr, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop),
        st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧
        ar.Conserves ar' (optDom rootsPtr dRoots) (optDom rootsPtr dRoots') ∧
        (r.1 ≠ qqbarErrCount →
          ∃ (roots : List (FmpzPoly × CComplex)) (ivals : List (Rat × Rat)),
            P ≠ [] ∧ roots.length = r.1.toNat ∧ ivals.length = r.1.toNat ∧ r.1.toNat ≤ cap ∧
            RealRootCertZ P ivals roots ∧
            (∀ (i j : Nat) (hi : i < roots.length) (hj : j < roots.length),
              i < j → (roots[i]'hi).2.1 < (roots[j]'hj).2.1) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
             OptQqbarIsoTailAt st' rootsPtr roots cap dRoots' ⋆
             OptQqbarIsoIntervalTailAt st' ivalsPtr ivals cap ⋆
             WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m') ∧
        (r.1 = qqbarErrCount →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
           OptQqbarAnySlotsAt rootsPtr cap dRoots' ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hMem : qqbar_roots_fmpz_poly_real_cert ∈ flintQqbarCertMod.fns := by
    simp [flintQqbarCertMod, flintQqbarCert_fns]
  have hHas : flintQqbarCertModEnv.Has "qqbar_roots_fmpz_poly_real_cert"
      qqbarRootsFmpzPolyRealCertSpec :=
    flintQqbarCert_has_cert (by simp [flintQqbarCertFullSpecs])
  refine flintQqbarCert_wp_of_has hMem hHas _ m _ _
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, allocP, cap, dRoots, dP, R,
      hst, har, hPlen, hdegCap, hcap, hm, fun cnt st' ar' dRoots' m' hwf' hExtS har' hExtA
        hCons => ⟨fun hne roots ivals hPne hRL hIL hLe hCert hm' => ?_, fun herr hm' => ?_⟩⟩
  · exact ⟨st', ar', dRoots', hwf', hExtS, har', hExtA, hCons,
      fun _ => ⟨roots, ivals, hPne, hRL, hIL, hLe, hCert, realRootCertZ_strict_asc hCert, hm'⟩,
      fun herr => absurd herr hne⟩
  · subst herr
    exact ⟨st', ar', dRoots', hwf', hExtS, har', hExtA, hCons,
      fun hne => absurd rfl hne, fun _ => hm'⟩

end

#assert_std3 flintQqbarCertMod_ok
#assert_std3 flintQqbarCertUnit
#assert_std3 flintQqbarCert_is_real_sound
#assert_std3 flintQqbarCert_equal_sound
#assert_std3 flintQqbarCert_cmp_re_sound
#assert_std3 flintQqbarCert_cmp_im_sound
#assert_std3 flintQqbarCert_cmp_root_order_sound
#assert_std3 flintQqbarCert_roots_fmpz_poly_real_sound

end LeanQbe.T.Examples.Flint.Proofs
