/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Src.FullM7
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed `644`-Function M7 Module Certificate & Infrastructure (`Proofs.FullM7Base`)

Provides (`<= std3`, `0` `public section`, `0` `sorry`, `0` `._unsafe_rec`):
1. `bsslM7CryptoBaseEnv` & `bsslM7CryptoBase_wpRoInd`: lifts all `183` CryptoBase primitives
   (`160` M6 + `23` `FiatCrypto.P384Ecc.p384BsslMod_ok`) into `Func.wpRoInd`.
2. `bsslTls13M7Env` & **`bsslTls13M7Mod_ok_core`**: universal closed `644`-function module
   soundness core (`0` externs, `0` exits, `0` mock callees, real `.data.rel.ro`, genuine
   `Expr.callInd`; wrapped into `ModuleOkRoInd` in `Proofs.FullM7`).
3. `bsslTls13M7Env_has_of_wp`, `bsslTls13M7Env_mono`, `bsslTls13M7Env_has_specMono`,
   `bsslTls13M7Env_has_cryptoBase`, `bsslTls13M7Env_has_p384`.
4. `envRoDisj` / `func_wpRoInd_roDisj`: compositional `m.inter ro.mem = ∅` framing adapter.
5. `promote_bundle_table`: generic topological promotion for `Env.ofTable` subsystem bundles.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Src.FullM7
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. `183`-Function CryptoBase + P-384 Environment, `Wf`, & `wpRoInd` Lift -/

/-- Symbol names of the `23` verified NIST P-384 functions (`p384BsslFns`). -/
@[expose] public def bsslP384Names : List Sym :=
  P384Ecc.p384BsslFns.map Fn.name

/-- Combined `183`-function CryptoBase environment (`160` M6 + `23` NIST P-384). -/
@[expose] public def bsslM7CryptoBaseEnv : Env := fun f as bs =>
  if f ∈ bsslP384Names then P384Ecc.p384BsslEnv f as bs else bsslCryptoBaseEnv f as bs

private theorem m7CryptoBase_names_nodup :
    (bsslCryptoBaseFns.map Fn.name ++ bsslP384Names).Nodup :=
  listNodup_nodup (by t_kernel_rfl)

private theorem m7_m6_not_in_p384 {f : Sym} (h : f ∈ bsslCryptoBaseFns.map Fn.name) :
    f ∉ bsslP384Names :=
  fun hx => (List.nodup_append.mp m7CryptoBase_names_nodup).2.2 f h f hx rfl

/-- PHOAS well-formedness for all `183` CryptoBase + NIST P-384 functions. -/
public theorem bsslM7CryptoBase_wf : ∀ fn ∈ bsslM7CryptoBaseFns, fn.Wf := by
  intro fn hfn
  rcases List.mem_append.mp hfn with hM6 | hP384
  · obtain ⟨pre, post, hsp⟩ := List.append_of_mem (List.mem_append_left bsslC0ppFns hM6)
    exact (bsslTls13FullMod_calls_ro_wf_ok pre fn post hsp).1
  · obtain ⟨pre, post, hsp⟩ := List.append_of_mem hP384
    exact (P384Ecc.p384BsslMod_ok.fnsOk pre fn post hsp).1

/-- PHOAS well-formedness for all `644/644` functions in `bsslTls13M7Mod`. -/
public theorem bsslTls13M7Mod_wf : ∀ fn ∈ bsslTls13M7Mod.fns, fn.Wf := by
  intro fn hfn
  rcases List.mem_append.mp hfn with hBase | hC0
  · exact bsslM7CryptoBase_wf fn hBase
  · exact bsslM7C0pp_wf fn hC0

/-- Pointwise `Wf`, `callsOk`, and `roOk` for every split of `bsslTls13M7Mod.fns`. -/
public theorem bsslTls13M7Mod_calls_ro_wf_ok :
    ∀ pre fn post, bsslTls13M7Mod.fns = pre ++ fn :: post →
      fn.Wf ∧ fn.callsOk (pre.map Fn.sig) [] ∧ fn.roOk bsslTls13M7Mod.roNames := by
  intro pre fn post hsp
  have hmem : fn ∈ bsslTls13M7Mod.fns := hsp ▸ by simp
  refine ⟨bsslTls13M7Mod_wf fn hmem, ?_, bsslTls13M7Mod_roOk fn hmem⟩
  simpa using Module.checkFnsCallsOk_ok [] [] [] bsslTls13M7Mod.fns pre fn post
    bsslTls13M7Mod_callsOk hsp

/-- Lifts all `183` CryptoBase + NIST P-384 primitive specifications (`bsslM7CryptoBaseEnv`) into
`Func.wpRoInd` over any environment `Γ` extending `bsslM7CryptoBaseEnv`. -/
public theorem bsslM7CryptoBase_wpRoInd (ro : RoState) (Ψ : CodeSpecEnv)
    {Γ : Env} (hsub : ∀ g as bs xs m P E,
      (∃ fn ∈ bsslM7CryptoBaseFns, g = fn.name ∧ as = fn.as ∧ bs = fn.rs) →
      bsslM7CryptoBaseEnv g as bs xs m P E → Γ g as bs xs m P E)
    {fn : Fn} (hfn : fn ∈ bsslM7CryptoBaseFns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost} (hspec : bsslM7CryptoBaseEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  rcases List.mem_append.mp hfn with hM6 | hP384
  · have hni := m7_m6_not_in_p384 (List.mem_map_of_mem hM6)
    have hsp6 : bsslCryptoBaseEnv fn.name fn.as fn.rs xs m Q X := by
      dsimp only [bsslM7CryptoBaseEnv] at hspec; rwa [ite_eq_right hni] at hspec
    refine bsslCryptoBase_wpRoInd ro Ψ (fun g as bs ys m' P E ⟨q, hq, h1, h2, h3⟩ hG => ?_)
      hM6 hsp6
    subst h1; subst h2; subst h3
    have hqni := m7_m6_not_in_p384 (List.mem_map_of_mem hq)
    refine hsub q.name q.as q.rs ys m' P E ⟨q, List.mem_append_left _ hq, rfl, rfl, rfl⟩ ?_
    dsimp only [bsslM7CryptoBaseEnv]; rwa [ite_eq_right hqni]
  · have hmP : fn.name ∈ bsslP384Names := List.mem_map_of_mem hP384
    have hspP : P384Ecc.p384BsslEnv fn.name fn.as fn.rs xs m Q X := by
      dsimp only [bsslM7CryptoBaseEnv] at hspec; rwa [ite_eq_left hmP] at hspec
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hP384
    have hok := P384Ecc.p384BsslMod_ok.fnsOk pre fn post hsp
    have hwp := P384Ecc.p384BsslMod_ok.wp_restrict hsp hspP
    refine wp_to_wpRoInd (wp_env_agree_of_callsOk
      (hok.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hok.2.1
      (fun g as bs hm ys m' P E ⟨_, hG⟩ => ?_) m hwp)
    simp only [P384Ecc.p384BsslMod, List.map_nil, List.append_nil] at hm
    obtain ⟨q, hq, hqs⟩ := List.mem_map.mp hm
    rcases Prod.mk.inj hqs with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
    have hqP : q ∈ P384Ecc.p384BsslFns := hsp ▸ by simp [hq]
    have hmQ : q.name ∈ bsslP384Names := List.mem_map_of_mem hqP
    refine hsub q.name q.as q.rs ys m' P E ⟨q, List.mem_append_right _ hqP, rfl, rfl, rfl⟩ ?_
    dsimp only [bsslM7CryptoBaseEnv]; rw [ite_eq_left hmQ]; exact hG

/-! ## 2. Closed `644`-Function `bsslTls13M7Env` & `ModuleOkRoInd` Certificate -/

private def emptyEnv : Env := fun _ _ _ _ _ _ _ => False

private def extendFnEnv (ro : RoState) (Ψ : CodeSpecEnv) (g : Fn) (Γ : Env) : Env :=
  fun nm as rs xs m Q X =>
    if h : nm = g.name ∧ as = g.as ∧ rs = g.rs then
      Func.wpRoInd ro Γ Ψ g.body (h.2.1 ▸ xs) m (fun r => Q (h.2.2 ▸ r)) X
    else Γ nm as rs xs m Q X

private def envChain (ro : RoState) (Ψ : CodeSpecEnv) (fs : List Fn) (Γ₀ : Env) : Env :=
  fs.foldl (fun Γ g => extendFnEnv ro Ψ g Γ) Γ₀

/-- Closed sequential environment chaining all `644` functions of `Src.FullM7.bsslTls13M7Mod`. -/
public def bsslTls13M7Env (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  envChain ro (Ψ ro) bsslTls13M7Fns emptyEnv

private theorem wp_mEnv {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ : CodeSpecEnv}
    (hle : ∀ nm as rs xs m Q X, Γ₁ nm as rs xs m Q X → Γ₂ nm as rs xs m Q X)
    {as bs : List Ty} (body : Func as bs) (xs : Tup Val as) (m : Mem 64) (Q : Post bs)
    (X : XPost) (hwp : Func.wpRoInd ro Γ₁ Ψ body xs m Q X) :
    Func.wpRoInd ro Γ₂ Ψ body xs m Q X :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) hle (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (body Val Cont xs) m hwp

section EnvAgreeM7
variable {ro : RoState} {Γ Γ' : Env} {Ψ : CodeSpecEnv} {allowed : List SigEntry}
  {exits : List Sym} {rs : List Ty}

mutual
  private theorem wp_agr {Q : Post rs} {X : XPost} {G : Ctx Val (fun _ => Unit)}
      {D : Ctx Cont (fun _ => Unit)} {e₁ : Expr Val Cont rs}
      {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
      (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
        ∀ xs m P E, Γ f as bs xs m P E → Γ' f as bs xs m P E)
      (hwf : Wf G D e₁ e₂) (hcalls : e₂.callsOk allowed exits) :
      ∀ m, wpRoInd ro Γ Ψ Q X e₁ m → wpRoInd ro Γ' Ψ Q X e₁ m := by
    cases hwf with
    | let_ _ hk =>
      exact fun m h => Op.wp_mono (fun r => wp_agr hΓ (hk r (Tup.units _)) hcalls m) h
    | roAddr _ hk | fnAddr _ hk =>
      exact fun m ⟨p, hp, h⟩ => ⟨p, hp, wp_agr hΓ (hk p ()) hcalls m h⟩
    | load _ _ hk =>
      exact fun m ⟨v, hv, h⟩ => ⟨v, hv, wp_agr hΓ (hk v ()) hcalls m h⟩
    | store _ _ hk =>
      exact fun m ⟨hok, h⟩ => ⟨hok, wp_agr hΓ hk hcalls _ h⟩
    | call f _ hk =>
      exact fun m ⟨P, E, hG, hP, hE⟩ =>
        ⟨P, E, hΓ f _ _ hcalls.1 _ m P E hG,
         fun r m' hr => wp_agr hΓ (hk r (Tup.units _)) hcalls.2 m' (hP r m' hr), hE⟩
    | callTable tbl _ _ hk =>
      exact fun m ⟨f, hg, P, E, hG, hP, hE⟩ =>
        ⟨f, hg, P, E, hΓ f _ _ (hcalls.1 f (List.mem_of_getElem? hg)) _ m P E hG,
         fun r m' hr => wp_agr hΓ (hk r (Tup.units _)) hcalls.2 m' (hP r m' hr), hE⟩
    | callInd _ _ hk =>
      exact fun m ⟨P, E, hPsi, hP, hE⟩ =>
        ⟨P, E, hPsi, fun r m' hr => wp_agr hΓ (hk r (Tup.units _)) hcalls m' (hP r m' hr), hE⟩
    | stackalloc _ _ hb hk =>
      exact fun m ⟨hok, h⟩ =>
        ⟨hok, fun p bs hal hl hro ma hm done hd =>
          wp_agr hΓ (hb p () done ()) hcalls.1 ma
            (h p bs hal hl hro ma hm done fun r mo ⟨m', hm', hk'⟩ =>
              hd r mo ⟨m', hm', wp_agr hΓ (hk r (Tup.units _)) hcalls.2 m' hk'⟩)⟩
    | jnz _ ht he =>
      exact fun m ⟨h1, h0⟩ =>
        ⟨fun hc => wp_agr hΓ ht hcalls.1 m (h1 hc),
         fun hc => wp_agr hΓ he hcalls.2 m (h0 hc)⟩
    | jump _ _ | ret _ | exit _ _ | hlt => exact fun _ h => h
    | group hb hk =>
      exact fun m h Js hcl => wp_agr hΓ (hk Js (Tup.units _)) hcalls.2 m
        (h Js (cl_agr hΓ (hb Js (Tup.units _)) hcalls.1 hcl))

  private theorem cl_agr {Q : Post rs} {X : XPost} {G : Ctx Val (fun _ => Unit)}
      {D : Ctx Cont (fun _ => Unit)} {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
      (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
        ∀ xs m P E, Γ f as bs xs m P E → Γ' f as bs xs m P E)
      (hwfb : WfB G D bs₁ bs₂) (hcalls : bs₂.callsOk allowed exits)
      {Js : Tup Cont sig} (hc : ClosedRoInd ro Γ' Ψ Q X bs₁ Js) :
      ClosedRoInd ro Γ Ψ Q X bs₁ Js := by
    cases hwfb with
    | nil => trivial
    | cons hbh hbs =>
      exact ⟨fun xs m hw => hc.1 xs m (wp_agr hΓ (hbh xs (Tup.units _)) hcalls.1 m hw),
        cl_agr hΓ hbs hcalls.2 hc.2⟩
end
end EnvAgreeM7

private theorem ext_mono {ro : RoState} {Ψ : CodeSpecEnv} {g : Fn} {Γ : Env}
    (hempty : ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → False) :
    ∀ nm as rs xs m Q X, Γ nm as rs xs m Q X → extendFnEnv ro Ψ g Γ nm as rs xs m Q X := by
  intro nm as rs xs m Q X h; dsimp only [extendFnEnv]; split
  · next hEq => rcases hEq with ⟨rfl, rfl, rfl⟩; exact absurd h (hempty xs m Q X)
  · exact h

private theorem ec_ni (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ : Env) (nm : Sym) (as rs : List Ty),
      nm ∉ fs.map Fn.name → envChain ro Ψ fs Γ nm as rs = Γ nm as rs
  | [], _, _, _, _, _ => rfl
  | x :: xs, Γ, nm, as, rs, hni => by
    have hnx : nm ≠ x.name ∧ nm ∉ xs.map Fn.name := by simpa [List.mem_cons, not_or] using hni
    change envChain ro Ψ xs (extendFnEnv ro Ψ x Γ) nm as rs = Γ nm as rs
    rw [ec_ni ro Ψ xs _ nm as rs hnx.2]; funext _ _ _ _; dsimp only [extendFnEnv]; simp [hnx.1]

private theorem ec_app (ro : RoState) (Ψ : CodeSpecEnv) (fs₁ fs₂ : List Fn) (Γ₀ : Env) :
    envChain ro Ψ (fs₁ ++ fs₂) Γ₀ = envChain ro Ψ fs₂ (envChain ro Ψ fs₁ Γ₀) := by
  simp only [envChain, List.foldl_append]

private theorem ec_step (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ : Env),
      (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → False) →
      (∀ nm as rs xs m Q X, Γ nm as rs xs m Q X → envChain ro Ψ fs Γ nm as rs xs m Q X) ∧
      (∀ f ∈ fs, ∀ xs m Q X,
        envChain ro Ψ fs Γ f.name f.as f.rs xs m Q X →
        Func.wpRoInd ro (envChain ro Ψ fs Γ) Ψ f.body xs m Q X)
  | [], _, _, _ => ⟨fun _ _ _ _ _ _ _ h => h, fun _ h => nomatch h⟩
  | g :: gs, Γ, hnd, hempty => by
    have hnd' := List.nodup_cons.mp hnd
    have hmono1 := ext_mono (ro := ro) (Ψ := Ψ) (hempty g List.mem_cons_self)
    have hempty' : ∀ f ∈ gs, ∀ xs m Q X,
        extendFnEnv ro Ψ g Γ f.name f.as f.rs xs m Q X → False :=
      fun f hf xs m Q X hext => by
        dsimp only [extendFnEnv] at hext; split at hext
        · next hEq => exact hnd'.1 (hEq.1 ▸ List.mem_map_of_mem hf)
        · exact hempty f (List.mem_cons_of_mem _ hf) xs m Q X hext
    have ih := ec_step ro Ψ gs (extendFnEnv ro Ψ g Γ) hnd'.2 hempty'
    have hle : ∀ nm as rs xs m Q X,
        Γ nm as rs xs m Q X → envChain ro Ψ (g :: gs) Γ nm as rs xs m Q X :=
      fun nm as rs xs m Q X h => ih.1 nm as rs xs m Q X (hmono1 nm as rs xs m Q X h)
    refine ⟨hle, fun f hf xs m Q X hf_in => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf_gs
    · change envChain ro Ψ gs (extendFnEnv ro Ψ f Γ) f.name f.as f.rs xs m Q X at hf_in
      rw [ec_ni ro Ψ gs _ f.name f.as f.rs hnd'.1] at hf_in
      dsimp only [extendFnEnv] at hf_in; simp only [and_self, ↓reduceDIte] at hf_in
      exact wp_mEnv hle f.body xs m Q X hf_in
    · exact ih.2 f hf_gs xs m Q X hf_in

private theorem ec_mono_post (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ : Env),
      (∀ nm as rs xs m Q Q' X X',
        (∀ r m', Q r m' → Q' r m') → (∀ f cs ys m', X f cs ys m' → X' f cs ys m') →
        Γ nm as rs xs m Q X → Γ nm as rs xs m Q' X') →
      ∀ nm as rs xs m Q Q' X X',
        (∀ r m', Q r m' → Q' r m') → (∀ f cs ys m', X f cs ys m' → X' f cs ys m') →
        envChain ro Ψ fs Γ nm as rs xs m Q X → envChain ro Ψ fs Γ nm as rs xs m Q' X'
  | [], _, hΓ => hΓ
  | g :: gs, Γ, hΓ => by
    refine ec_mono_post ro Ψ gs (extendFnEnv ro Ψ g Γ) ?_
    intro nm as rs xs m Q Q' X X' hQ hX h
    dsimp only [extendFnEnv] at h ⊢
    by_cases heq : nm = g.name ∧ as = g.as ∧ rs = g.rs
    · rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceDIte] at h ⊢
      exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ hg => hg)
        (fun _ _ _ _ _ _ _ hp => hp) hQ hX (g.body Val Cont xs) m h
    · simp only [heq, ↓reduceDIte] at h ⊢
      exact hΓ nm as rs xs m Q Q' X X' hQ hX h

public theorem m7Fns_names_nodup : (bsslTls13M7Fns.map Fn.name).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp bsslTls13M7Mod_allNamesNodup).1).1

/-- Core soundness theorem for `bsslTls13M7Mod`: `allNamesNodup`, `rodataWf`, and for every
topological split `bsslTls13M7Mod.fns = pre ++ f :: post`, `f.Wf`, `f.callsOk`, `f.roOk`, and
`Func.wpRoInd` soundness under `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Mod_ok_core (Ψ : RoState → CodeSpecEnv) :
    bsslTls13M7Mod.allNamesNodup ∧ bsslTls13M7Mod.rodataWf ∧
    ∀ (ro : RoState) pre f post, bsslTls13M7Mod.fns = pre ++ f :: post →
      f.Wf ∧ f.callsOk (pre.map Fn.sig) bsslTls13M7Mod.exits ∧ f.roOk bsslTls13M7Mod.roNames ∧
      ∀ xs m Q X, bsslTls13M7Env Ψ ro f.name f.as f.rs xs m Q X →
        Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) f.body xs m Q X := by
  refine ⟨bsslTls13M7Mod_allNamesNodup, bsslTls13M7Mod_rodataWf, fun ro pre f post hsp => ?_⟩
  have hf_mem : f ∈ bsslTls13M7Fns := by change f ∈ bsslTls13M7Mod.fns; rw [hsp]; simp
  obtain ⟨hwf, hcallsOk_0, hroOk⟩ := bsslTls13M7Mod_calls_ro_wf_ok pre f post hsp
  have hchain := ec_step ro (Ψ ro) bsslTls13M7Fns emptyEnv m7Fns_names_nodup
    (fun _ _ _ _ _ _ h => h)
  exact ⟨hwf, by simpa [bsslTls13M7Mod] using hcallsOk_0, hroOk,
    fun xs m Q X hpre => hchain.2 f hf_mem xs m Q X hpre⟩

/-- Topological capability promotion into `bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_of_wp {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {g : Fn} (hg : g ∈ bsslTls13M7Fns) {S : Spec g.as g.rs}
    (hwp : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) g.body xs m Q X) :
    (bsslTls13M7Env Ψ ro).Has g.name S := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hg
  obtain ⟨hwf, hcalls, _⟩ := bsslTls13M7Mod_calls_ro_wf_ok pre g post hsp
  have hnd : (pre.map Fn.name ++ g.name :: post.map Fn.name).Nodup := by
    have h0 := m7Fns_names_nodup; rw [hsp, List.map_append, List.map_cons] at h0; exact h0
  obtain ⟨_, hnd_tail, hdisj⟩ := List.nodup_append.mp hnd
  have hg_ni : g.name ∉ post.map Fn.name := (List.nodup_cons.mp hnd_tail).1
  intro xs m Q X hS; let Γ_pre := envChain ro (Ψ ro) pre emptyEnv
  have hwp_pre : Func.wpRoInd ro Γ_pre (Ψ ro) g.body xs m Q X :=
    wp_agr (fun f as bs hsig ys m' P E hfull => by
      obtain ⟨q, hq_mem, hq_sig⟩ := List.mem_map.mp hsig; cases hq_sig
      have hq_ni : q.name ∉ (g :: post).map Fn.name :=
        fun hm => hdisj q.name (List.mem_map_of_mem hq_mem) q.name hm rfl
      change envChain ro (Ψ ro) bsslTls13M7Fns emptyEnv q.name q.as q.rs ys m' P E at hfull
      rwa [hsp, ec_app, ec_ni ro (Ψ ro) (g :: post) Γ_pre _ _ _ hq_ni] at hfull)
      (hwf Val _ Cont _ xs (Tup.units g.as)) hcalls m (hwp xs m Q X hS)
  change envChain ro (Ψ ro) bsslTls13M7Fns emptyEnv g.name g.as g.rs xs m Q X; rw [hsp, ec_app]
  change envChain ro (Ψ ro) post (extendFnEnv ro (Ψ ro) g Γ_pre) g.name g.as g.rs xs m Q X
  rw [ec_ni ro (Ψ ro) post _ g.name g.as g.rs hg_ni]
  dsimp only [extendFnEnv]; simp only [and_self, ↓reduceDIte]; exact hwp_pre

/-- Monotonicity of `bsslTls13M7Env Ψ ro` in `(Q, X)`. -/
public theorem bsslTls13M7Env_mono (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    ∀ nm as rs xs m Q Q' X X',
      (∀ r m', Q r m' → Q' r m') → (∀ f cs ys m', X f cs ys m' → X' f cs ys m') →
      bsslTls13M7Env Ψ ro nm as rs xs m Q X → bsslTls13M7Env Ψ ro nm as rs xs m Q' X' :=
  ec_mono_post ro (Ψ ro) bsslTls13M7Fns emptyEnv (fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)

attribute [irreducible] bsslTls13M7Env

/-- Any verified contract in `bsslTls13M7Env Ψ ro` automatically lifts to `SpecMono S`. -/
public theorem bsslTls13M7Env_has_specMono {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (h : (bsslTls13M7Env Ψ ro).Has nm S) :
    (bsslTls13M7Env Ψ ro).Has nm (SpecMono S) := by
  rintro xs m Q X ⟨Q0, X0, hQ0, hX0, hS⟩
  exact bsslTls13M7Env_mono Ψ ro nm as rs xs m Q0 Q X0 X hQ0 hX0 (h xs m Q0 X0 hS)

/-- Closed-module lift of all `183` CryptoBase + NIST P-384 specs (`bsslM7CryptoBaseEnv`). -/
public theorem bsslTls13M7Env_has_cryptoBase (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    ∀ fn ∈ bsslM7CryptoBaseFns,
      (bsslTls13M7Env Ψ ro).Has fn.name (bsslM7CryptoBaseEnv fn.name fn.as fn.rs) := by
  have hind : ∀ i (hi : i < bsslM7CryptoBaseFns.length), (bsslTls13M7Env Ψ ro).Has
      (bsslM7CryptoBaseFns[i]'hi).name (bsslM7CryptoBaseEnv (bsslM7CryptoBaseFns[i]'hi).name
        (bsslM7CryptoBaseFns[i]'hi).as (bsslM7CryptoBaseFns[i]'hi).rs) := by
    intro i; induction i using Nat.strongRecOn with | ind i ih =>
      intro hi; let fn := bsslM7CryptoBaseFns[i]'hi
      have hspB : bsslM7CryptoBaseFns =
          bsslM7CryptoBaseFns.take i ++ fn :: bsslM7CryptoBaseFns.drop (i + 1) := by
        have h1 := (List.take_append_drop i bsslM7CryptoBaseFns).symm
        rwa [List.drop_eq_getElem_cons hi] at h1
      have hspFull : bsslTls13M7Mod.fns =
          bsslM7CryptoBaseFns.take i ++ fn ::
            (bsslM7CryptoBaseFns.drop (i + 1) ++ bsslM7C0ppFns) := by
        change bsslM7CryptoBaseFns ++ bsslM7C0ppFns = _
        simpa only [List.append_assoc, List.cons_append] using congrArg (· ++ bsslM7C0ppFns) hspB
      obtain ⟨hwf, hcalls, _⟩ := bsslTls13M7Mod_calls_ro_wf_ok _ fn _ hspFull
      refine bsslTls13M7Env_has_of_wp (List.mem_append_left _ (List.getElem_mem hi))
        fun xs m Q X hspec => wp_agr (fun g as bs hsig ys m' P E hG => by
          obtain ⟨q, hq_mem, hq_sig⟩ := List.mem_map.mp hsig; cases hq_sig
          obtain ⟨j, hj_lt, hqj⟩ := List.mem_iff_getElem.mp hq_mem
          have hj_len : j < i := by rw [List.length_take] at hj_lt; omega
          have hq_eq : bsslM7CryptoBaseFns[j]'(by omega) = q := by
            simpa [List.getElem_take] using hqj
          subst hq_eq; exact ih j hj_len (by omega) ys m' P E hG)
        (hwf Val _ Cont _ xs (Tup.units fn.as)) hcalls m
        (bsslM7CryptoBase_wpRoInd ro (Ψ ro) (fun _ _ _ _ _ _ _ _ h => h)
          (List.getElem_mem hi) hspec)
  intro fn hmem; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem; exact hind i hi

/-- Capability bundle for all `10` hardened BoringSSL NIST P-384 entrypoints (`p384_*`) inside
`bsslTls13M7Env Ψ ro`. -/
public theorem bsslTls13M7Env_has_p384 (Ψ : RoState → CodeSpecEnv) (ro : RoState) :
    (bsslTls13M7Env Ψ ro).Has "p384_point_on_curve" P384Ecc.p384PointOnCurveSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_scalar_valid" P384Ecc.p384ScalarValidSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_be48_swap" P384Ecc.p384Be48SwapSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_memzero" P384Ecc.p384MemzeroSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_scalarmult_checked" P384Ecc.p384ScalarmultCheckedSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_scalarmult_bytes_checked"
      P384Ecc.p384ScalarmultBytesCheckedSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_ecdh_sec1_ws" P384Ecc.p384EcdhSec1WsSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_ecdh_sec1" P384Ecc.p384EcdhSec1Spec_wp ∧
    (bsslTls13M7Env Ψ ro).Has "p384_keygen_sec1_ws" P384Ecc.p384KeygenSec1WsSpec ∧
    (bsslTls13M7Env Ψ ro).Has "p384_keygen_sec1" P384Ecc.p384KeygenSec1Spec_wp := by
  have hp : ∀ fn ∈ P384Ecc.p384BsslFns,
      (bsslTls13M7Env Ψ ro).Has fn.name (P384Ecc.p384BsslEnv fn.name fn.as fn.rs) := by
    intro fn hfn
    have h0 := bsslTls13M7Env_has_cryptoBase Ψ ro fn (List.mem_append_right _ hfn)
    have heq : bsslM7CryptoBaseEnv fn.name fn.as fn.rs =
        P384Ecc.p384BsslEnv fn.name fn.as fn.rs := by
      dsimp only [bsslM7CryptoBaseEnv]; exact ite_eq_left (List.mem_map_of_mem hfn)
    rwa [heq] at h0
  have mk : ∀ fn ∈ P384Ecc.p384BsslFns, ∀ (S : Spec fn.as fn.rs),
      P384Ecc.p384BsslEnv fn.name fn.as fn.rs = S → (bsslTls13M7Env Ψ ro).Has fn.name S :=
    fun fn hfn S hEq => hEq ▸ hp fn hfn
  exact ⟨mk P384Ecc.p384PointOnCurveFn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384ScalarValidFn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384Be48SwapFn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384MemzeroFn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384ScalarmultCheckedFn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384ScalarmultBytesCheckedFn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384EcdhSec1WsFn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384EcdhSec1Fn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384KeygenSec1WsFn (by simp [P384Ecc.p384BsslFns]) _ rfl,
    mk P384Ecc.p384KeygenSec1Fn (by simp [P384Ecc.p384BsslFns]) _ rfl⟩

/-! ## 3. Compositional `m.inter ro.mem = ∅` Framing (`func_wpRoInd_roDisj`) -/

/-- Environment transformer threading `m.inter ro.mem = ∅` into callees and out of returns. -/
@[expose] public def envRoDisj (ro : RoState) (Γ : Env) : Env :=
  fun f as bs xs m Q X =>
    m.inter ro.mem = ∅ →
    Γ f as bs xs m (fun r m' => m'.inter ro.mem = ∅ ∧ Q r m')
      (fun g cs ys m' => m'.inter ro.mem = ∅ ∧ X g cs ys m')

private theorem domEq_storeMem_m7 {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hok : storeOk m t a) : ∀ k : BitVec 64, k ∈ storeMem m t a v ↔ k ∈ m := by
  rcases hok with ⟨_, hi⟩; rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  rcases hi with ⟨bs, hbs, _⟩; intro k; dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, union_eq, mem_union_iff]
  refine ⟨fun hk => hk.elim id fun hat => ?_, Or.inl⟩
  rw [mem_At_iff] at hat; rcases hat with ⟨idx, hidx, rfl⟩
  rw [Int.toBytes_length] at hidx; exact Mem.mem_of_loadBytes hbs hidx

private theorem inter_empty_of_sub {ro : RoState} {m₁ m₂ : Mem 64}
    (hsub : ∀ k, k ∈ m₁ → k ∈ m₂) (h₂ : m₂.inter ro.mem = ∅) : m₁.inter ro.mem = ∅ := by
  rw [eq_empty_iff_forall_not_mem] at h₂ ⊢
  intro k hk; rw [inter_eq, mem_inter_iff] at hk
  exact h₂ k (by rw [inter_eq, mem_inter_iff]; exact ⟨hsub k hk.1, hk.2⟩)

private theorem inter_empty_of_sep_both {ro : RoState} {m₁ m₂ m : Mem 64}
    (hsep : (Eq m₁ ⋆ Eq m₂) m) (h₁ : m₁.inter ro.mem = ∅) (h₂ : m₂.inter ro.mem = ∅) :
    m.inter ro.mem = ∅ := by
  rcases sep_iff.mp hsep with ⟨_, _, rfl, _, rfl, rfl⟩
  rw [eq_empty_iff_forall_not_mem] at h₁ h₂ ⊢
  intro k hk; rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
  rcases hk.1 with h | h
  · exact h₁ k (by rw [inter_eq, mem_inter_iff]; exact ⟨h, hk.2⟩)
  · exact h₂ k (by rw [inter_eq, mem_inter_iff]; exact ⟨h, hk.2⟩)

private theorem ctx_zip_eq_m7 {α : Type} {f : α → Type} : ∀ {ts : List α} (xs : Tup f ts) {t : α}
    {v₁ v₂ : f t}, ⟨t, v₁, v₂⟩ ∈ Tup.zip xs xs → v₁ = v₂
  | [], (), _, _, _, h => nomatch h
  | _ :: _, (_, xs), _, _, _, h => (List.mem_cons.mp h).elim (fun h1 => by cases h1; rfl)
      (ctx_zip_eq_m7 xs)

private theorem ctx_p_m7 {G : Ctx Val Val} (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G → v₁ = v₂)
    {ts : List Ty} (xs : Tup Val ts) : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ Tup.zip xs xs ++ G → v₁ = v₂ :=
  fun t v₁ v₂ hm => (List.mem_append.mp hm).elim (ctx_zip_eq_m7 xs) (hG t v₁ v₂)

private theorem ar_eq_m7 {G : Ctx Val Val} (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G → v₁ = v₂) {t : Ty}
    {a₁ a₂ : Arg Val t} (hr : ArgRel G t a₁ a₂) : a₁.val = a₂.val := by
  cases hr with | var hm => exact hG _ _ _ hm | imm _ => rfl

private theorem tr_eq_m7 {G : Ctx Val Val} (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G → v₁ = v₂) :
    ∀ {ts : List Ty} {a₁ a₂ : Tup (Arg Val) ts}, TRel (ArgRel G) a₁ a₂ → vals a₁ = vals a₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h1 h2 => Prod.ext (ar_eq_m7 hG h1) (tr_eq_m7 hG h2)

private def liftContRoDisj (ro : RoState) : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => ((fun xs m => m.inter ro.mem = ∅ → J xs m), liftContRoDisj ro Js)

private abbrev ContRoRel (ro : RoState) (D : Ctx Cont Cont) : Prop :=
  ∀ ts j1 j2, ⟨ts, j1, j2⟩ ∈ D → ∀ xs m, m.inter ro.mem = ∅ → j1 xs m → j2 xs m

private theorem contRoRel_zip (ro : RoState) :
    ∀ {sig : List (List Ty)} (Js : Tup Cont sig),
      ContRoRel ro (Tup.zip (liftContRoDisj ro Js) Js)
  | [], (), _, _, _, h => nomatch h
  | _ :: _, (_, js), _, _, _, h => (List.mem_cons.mp h).elim
      (fun h1 => by cases h1; exact fun _ _ hd hj => hj hd) (contRoRel_zip ro js _ _ _)

section RoDisjSection
variable {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
  (hPsi : ∀ fp as bs xs m P E, m.inter ro.mem = ∅ → Ψ fp as bs xs m P E →
    Ψ fp as bs xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m')
      (fun g cs ys m' => m'.inter ro.mem = ∅ ∧ E g cs ys m'))
include hPsi

mutual
  private theorem wf_wpRoInd_roDisj {rs : List Ty} {Q : Post rs} {X : XPost}
      {G : Ctx Val Val} {D : Ctx Cont Cont}
      (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G → v₁ = v₂) (hD : ContRoRel ro D)
      {e₁ e₂ : Expr Val Cont rs} (hwf : Wf G D e₁ e₂) :
      ∀ m, m.inter ro.mem = ∅ →
        wpRoInd ro (envRoDisj ro Γ) Ψ (fun r m' => m'.inter ro.mem = ∅ → Q r m')
          (fun g cs ys m' => m'.inter ro.mem = ∅ → X g cs ys m') e₁ m →
        wpRoInd ro Γ Ψ Q X e₂ m := by
    cases hwf with
    | @let_ _ _ _ _ _ _ _ hop hk =>
      cases hop with | mk code hargs =>
      intro m hd h; dsimp only [wpRoInd, Op.wp] at h ⊢
      rw [← tr_eq_m7 hG hargs]
      exact OpCode.wp_mono code _ (fun r hr =>
        wf_wpRoInd_roDisj (ctx_p_m7 hG r) hD (hk r r) m hd hr) h
    | roAddr _ hk | fnAddr _ hk =>
      intro m hd ⟨p, hp, h⟩; exact ⟨p, hp, wf_wpRoInd_roDisj
        (fun t v₁ v₂ hm => (List.mem_cons.mp hm).elim (fun h1 => by cases h1; rfl) (hG t v₁ v₂))
        hD (hk p p) m hd h⟩
    | load _ ha hk =>
      intro m hd ⟨v, hv, h⟩
      rw [ar_eq_m7 hG ha] at hv
      exact ⟨v, hv, wf_wpRoInd_roDisj
        (fun t v₁ v₂ hm => (List.mem_cons.mp hm).elim (fun h1 => by cases h1; rfl) (hG t v₁ v₂))
        hD (hk v v) m hd h⟩
    | store hv ha hk =>
      intro m hd ⟨hok, h⟩; dsimp only [wpRoInd]
      rw [← ar_eq_m7 hG hv, ← ar_eq_m7 hG ha]
      exact ⟨hok, wf_wpRoInd_roDisj hG hD hk _
        (inter_empty_of_sub (fun k hk' => (domEq_storeMem_m7 hok k).mp hk') hd) h⟩
    | call _ hargs hk =>
      intro m hd ⟨P, E, hG0, hP, hE⟩; dsimp only [wpRoInd]
      rw [← tr_eq_m7 hG hargs]
      exact ⟨_, _, hG0 hd,
        fun r m' ⟨hd', hr⟩ => wf_wpRoInd_roDisj (ctx_p_m7 hG r) hD (hk r r) m' hd' (hP r m' hr),
        fun g cs ys m' ⟨hd', he⟩ => hE g cs ys m' he hd'⟩
    | callTable _ hidx hargs hk =>
      intro m hd ⟨f, hf, P, E, hG0, hP, hE⟩; dsimp only [wpRoInd]
      rw [← ar_eq_m7 hG hidx, ← tr_eq_m7 hG hargs]
      exact ⟨f, hf, _, _, hG0 hd,
        fun r m' ⟨hd', hr⟩ => wf_wpRoInd_roDisj (ctx_p_m7 hG r) hD (hk r r) m' hd' (hP r m' hr),
        fun g cs ys m' ⟨hd', he⟩ => hE g cs ys m' he hd'⟩
    | callInd hfn hargs hk =>
      intro m hd ⟨P, E, hP0, hP, hE⟩; dsimp only [wpRoInd]
      rw [← ar_eq_m7 hG hfn, ← tr_eq_m7 hG hargs]
      exact ⟨_, _, hPsi _ _ _ _ _ _ _ hd hP0,
        fun r m' ⟨hd', hr⟩ => wf_wpRoInd_roDisj (ctx_p_m7 hG r) hD (hk r r) m' hd' (hP r m' hr),
        fun g cs ys m' ⟨hd', he⟩ => hE g cs ys m' he hd'⟩
    | @stackalloc _ _ sz _ _ body₁ _ _ _ hb hk =>
      intro m hd ⟨hok, h⟩
      refine ⟨hok, fun p bs hal hl hro ma hm done hdone => ?_⟩
      have hma : ma.inter ro.mem = ∅ := inter_empty_of_sep_both hm hd hro
      let done1 : Cont _ := fun r mo => mo.inter ro.mem = ∅ → done r mo
      have hG' : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ (⟨i64, p, p⟩ :: G) → v₁ = v₂ :=
        fun t v₁ v₂ hm => (List.mem_cons.mp hm).elim (fun h1 => by cases h1; rfl) (hG t v₁ v₂)
      have hD' : ContRoRel ro [⟨_, done1, done⟩] := fun ts j1 j2 hm =>
        (List.mem_cons.mp hm).elim (fun h1 => by cases h1; exact fun _ _ hmo h => h hmo)
          (fun h2 => absurd h2 List.not_mem_nil)
      have h1 := h p bs hal hl hro ma hm done1 fun r mo ⟨m', hm', hk'⟩ hmo =>
        hdone r mo ⟨m', hm', by
          rcases sep_iff.mp hm' with ⟨_, _, rfl, _, rfl, _⟩
          have hm'd : m'.inter ro.mem = ∅ :=
            inter_empty_of_sub (fun k hk => by rw [union_eq, mem_union_iff]; exact Or.inl hk) hmo
          exact wf_wpRoInd_roDisj (ctx_p_m7 hG r) hD (hk r r) m' hm'd hk'⟩
      have h2 : wpRoInd ro (envRoDisj ro Γ) Ψ
          (fun r mo => mo.inter ro.mem = ∅ → ∃ m', (Eq m' ⋆ region p sz) mo ∧ Q r m')
          (fun g cs xs mo => mo.inter ro.mem = ∅ → (X g cs xs ⋆ region p sz) mo)
          (body₁ p done1) ma :=
        wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ hg => hg)
          (fun _ _ _ _ _ _ _ hp => hp)
          (fun r mo ⟨m', hm', hq⟩ hmo => ⟨m', hm', hq (by
            rcases sep_iff.mp hm' with ⟨_, _, rfl, _, rfl, _⟩
            exact inter_empty_of_sub (fun k hk => by rw [union_eq, mem_union_iff]; exact Or.inl hk)
              hmo)⟩)
          (fun g cs xs mo hxs hmo => by
            rcases sep_iff.mp hxs with ⟨m1, m2, rfl, hd12, hx1, hm2⟩
            have hm1d : m1.inter ro.mem = ∅ :=
              inter_empty_of_sub (fun k hk => by rw [union_eq, mem_union_iff]; exact Or.inl hk) hmo
            exact sep_iff.mpr ⟨m1, m2, rfl, hd12, hx1 hm1d, hm2⟩) (body₁ p done1) ma h1
      exact wf_wpRoInd_roDisj hG' hD' (hb p p done1 done) ma hma h2
    | jnz hc ht he =>
      intro m hd ⟨h1, h0⟩; dsimp only [wpRoInd]; rw [← ar_eq_m7 hG hc]
      exact ⟨fun h => wf_wpRoInd_roDisj hG hD ht m hd (h1 h),
             fun h => wf_wpRoInd_roDisj hG hD he m hd (h0 h)⟩
    | jump hmem hargs =>
      intro m hd h; dsimp only [wpRoInd] at h ⊢; rw [← tr_eq_m7 hG hargs]
      exact hD _ _ _ hmem _ m hd h
    | ret hargs =>
      intro m hd h; dsimp only [wpRoInd] at h ⊢; rw [← tr_eq_m7 hG hargs]; exact h hd
    | exit _ hargs =>
      intro m hd h; dsimp only [wpRoInd] at h ⊢; rw [← tr_eq_m7 hG hargs]; exact h hd
    | hlt => intro _ _ h; exact h
    | group hb hk =>
      intro m hd h Js hcl
      let Js1 := liftContRoDisj ro Js
      have hD' : ContRoRel ro (Tup.zip Js1 Js ++ D) := fun ts j1 j2 hm =>
        (List.mem_append.mp hm).elim (contRoRel_zip ro Js ts j1 j2) (hD ts j1 j2)
      exact wf_wpRoInd_roDisj hG hD' (hk Js1 Js) m hd
        (h Js1 (wfb_wpRoInd_roDisj hG hD' (hb Js1 Js) hcl))

  private theorem wfb_wpRoInd_roDisj {rs : List Ty} {Q : Post rs} {X : XPost}
      {G : Ctx Val Val} {D : Ctx Cont Cont}
      (hG : ∀ t v₁ v₂, ⟨t, v₁, v₂⟩ ∈ G → v₁ = v₂) (hD : ContRoRel ro D)
      {sig : List (List Ty)} {bs₁ bs₂ : Blocks Val Cont rs sig} (hwfb : WfB G D bs₁ bs₂)
      {Js : Tup Cont sig} (hcl : ClosedRoInd ro Γ Ψ Q X bs₂ Js) :
      ClosedRoInd ro (envRoDisj ro Γ) Ψ (fun r m' => m'.inter ro.mem = ∅ → Q r m')
        (fun g cs ys m' => m'.inter ro.mem = ∅ → X g cs ys m') bs₁ (liftContRoDisj ro Js) := by
    have _ := hPsi
    cases hwfb with
    | nil => trivial
    | cons hbh hbs =>
      exact ⟨fun xs m hw hd => hcl.1 xs m (wf_wpRoInd_roDisj (ctx_p_m7 hG xs) hD (hbh xs xs) m hd
        hw), wfb_wpRoInd_roDisj hG hD hbs hcl.2⟩
end
end RoDisjSection

/-- **Compositional `ro.mem` Disjointness Framing for `Func.Wf` functions:** any well-formed
function verified under `envRoDisj ro Γ` verifies under `Γ` directly whenever `m.inter ro.mem = ∅`.
-/
public theorem func_wpRoInd_roDisj {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hPsi : ∀ fp as bs xs m P E, m.inter ro.mem = ∅ → Ψ fp as bs xs m P E →
      Ψ fp as bs xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m')
        (fun g cs ys m' => m'.inter ro.mem = ∅ ∧ E g cs ys m'))
    {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hd : m.inter ro.mem = ∅)
    (hwp : Func.wpRoInd ro (envRoDisj ro Γ) Ψ f xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m')
      (fun g cs ys m' => m'.inter ro.mem = ∅ → X g cs ys m')) :
    Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wf_wpRoInd_roDisj hPsi (fun _ _ _ hm => ctx_zip_eq_m7 xs hm)
    (fun _ _ _ hm => absurd hm List.not_mem_nil) (hwf Val Val Cont Cont xs xs) m hd hwp

/-! ## 4. Generic Spec-Table Promotion into `bsslTls13M7Env` -/

private theorem ofTable_of_mem_nodup :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      (tbl.map SpecEntry.name).Nodup → e ∈ tbl →
      ∀ xs m Q X, e.eff xs m Q X → Env.ofTable tbl e.name e.as e.rs xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | e0 :: rest, e, hnd, hm, xs, m, Q, X, heff => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, by dsimp only [SpecEntry.cast]; exact heff⟩
    · refine Or.inr ⟨fun hEq => hnd.1 (hEq.1 ▸ List.mem_map_of_mem hrest), ?_⟩
      exact ofTable_of_mem_nodup hnd.2 hrest xs m Q X heff

/-- Promotes any closed-table subsystem bundle (`Ecdsa.ecdsa_ok`, `Keccak.keccak_ok`,
`MlKem.mlkem_ok`) whose functions appear contiguously inside `bsslTls13M7Fns` into
`bsslTls13M7Env Ψ ro`. -/
public theorem promote_bundle_table {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {fns : List Fn} {tbl : List SpecEntry}
    (hsigs : tbl.map SpecEntry.sig = fns.map Fn.sig)
    (hnd : (tbl.map SpecEntry.name).Nodup)
    (heff : ∀ e ∈ tbl, ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X)
    (hsub : ∃ pfx sfx, bsslTls13M7Fns = pfx ++ fns ++ sfx)
    (hOk : ∀ (Γ : Env),
      (∀ nm as rs xs m Q X, bsslTls13M7Env Ψ ro nm as rs xs m Q X → Γ nm as rs xs m Q X) →
      (∀ e ∈ tbl, Γ.Has e.name e.spec) →
      ∀ fn ∈ fns, ∀ xs m Q X,
        Env.ofTable tbl fn.name fn.as fn.rs xs m Q X →
        Func.wpRoInd ro Γ (Ψ ro) fn.body xs m Q X) :
    ∀ e ∈ tbl, (bsslTls13M7Env Ψ ro).Has e.name e.spec := by
  obtain ⟨pfx, sfx, hsplitFull⟩ := hsub
  have hlen : tbl.length = fns.length := by
    have h := congrArg List.length hsigs; simpa using h
  have hsigAt : ∀ (k : Nat) (hk : k < fns.length),
      (tbl[k]'(by omega)).sig = (fns[k]'hk).sig := fun k hk => by
    have h := congrArg (fun l => l[k]?) hsigs
    simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (show k < tbl.length by omega)] at h
    exact h
  have hind : ∀ i (hi : i < fns.length),
      (bsslTls13M7Env Ψ ro).Has (tbl[i]'(by omega)).name (tbl[i]'(by omega)).spec := by
    intro i; induction i using Nat.strongRecOn with | ind i ih =>
      intro hi
      have hiT : i < tbl.length := by omega
      let fn := fns[i]'hi
      let e := tbl[i]'hiT
      have hsi : e.sig = fn.sig := hsigAt i hi
      have hnm : e.name = fn.name := by simpa [SpecEntry.sig, Fn.sig] using congrArg Prod.fst hsi
      have has : e.as = fn.as := by
        simpa [SpecEntry.sig, Fn.sig] using congrArg (fun p => p.2.1) hsi
      have hrs : e.rs = fn.rs := by
        simpa [SpecEntry.sig, Fn.sig] using congrArg (fun p => p.2.2) hsi
      have hspFns : fns = fns.take i ++ fn :: fns.drop (i + 1) := by
        have h1 := (List.take_append_drop i fns).symm
        rwa [List.drop_eq_getElem_cons hi] at h1
      have hspMod : bsslTls13M7Mod.fns =
          (pfx ++ fns.take i) ++ fn :: (fns.drop (i + 1) ++ sfx) := by
        change bsslTls13M7Fns = _
        conv => lhs; rw [hsplitFull, hspFns]
        simp only [List.append_assoc, List.cons_append]
      obtain ⟨hwf, hcalls, _⟩ := bsslTls13M7Mod_calls_ro_wf_ok _ fn _ hspMod
      have hndSp : ((pfx ++ fns.take i).map Fn.name ++
          (fn :: (fns.drop (i + 1) ++ sfx)).map Fn.name).Nodup := by
        have h0 := m7Fns_names_nodup
        change (bsslTls13M7Mod.fns.map Fn.name).Nodup at h0
        rw [hspMod, List.map_append] at h0; exact h0
      have hdisj := (List.nodup_append.mp hndSp).2.2
      let Γ_i : Env := fun nm as rs xs m Q X =>
        bsslTls13M7Env Ψ ro nm as rs xs m Q X ∨ nm ∈ (fns.drop i).map Fn.name
      have hSelf : ∀ e' ∈ tbl, Γ_i.Has e'.name e'.spec := by
        intro e' he'
        obtain ⟨j, hjT, rfl⟩ := List.mem_iff_getElem.mp he'
        have hjF : j < fns.length := by omega
        by_cases hlt : j < i
        · exact fun xs m Q X hS => Or.inl (ih j hlt hjF xs m Q X hS)
        · have hjEq : (tbl[j]'hjT).name = (fns[j]'hjF).name := by
            simpa [SpecEntry.sig, Fn.sig] using congrArg Prod.fst (hsigAt j hjF)
          have hmemDrop : fns[j]'hjF ∈ fns.drop i := by
            have hge : i ≤ j := Nat.le_of_not_lt hlt
            rw [List.mem_iff_getElem]
            refine ⟨j - i, by rw [List.length_drop]; omega, ?_⟩
            rw [List.getElem_drop]; congr 1; omega
          exact fun _ _ _ _ _ => Or.inr (hjEq ▸ List.mem_map_of_mem hmemDrop)
      have hwp_fn : ∀ xs m Q X,
          Env.ofTable tbl fn.name fn.as fn.rs xs m Q X →
          Func.wpRoInd ro (bsslTls13M7Env Ψ ro) (Ψ ro) fn.body xs m Q X := fun xs m Q X htbl =>
        wp_agr (fun g as bs hsig ys m' P E hGi => by
          rcases hGi with hM7 | hDrop
          · exact hM7
          · exfalso
            obtain ⟨q, hq_mem, hq_sig⟩ := List.mem_map.mp hsig; cases hq_sig
            have hqInDrop : q.name ∈ (fn :: (fns.drop (i + 1) ++ sfx)).map Fn.name := by
              have hdropEq : fns.drop i = fn :: fns.drop (i + 1) := List.drop_eq_getElem_cons hi
              rw [hdropEq, List.map_cons] at hDrop
              rcases List.mem_cons.mp hDrop with h1 | h2
              · exact h1 ▸ List.mem_cons_self
              · exact List.mem_cons_of_mem _
                  (by rw [List.map_append]; exact List.mem_append_left _ h2)
            exact hdisj q.name (List.mem_map_of_mem hq_mem) q.name hqInDrop rfl)
          (hwf Val _ Cont _ xs (Tup.units fn.as)) hcalls m
          (hOk Γ_i (fun _ _ _ _ _ _ _ h => Or.inl h) hSelf fn (List.getElem_mem hi) xs m Q X htbl)
      have hfnMem : fn ∈ bsslTls13M7Fns := by
        rw [hsplitFull]
        exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hi))
      have hhas := bsslTls13M7Env_has_of_wp hfnMem hwp_fn
      have hhasE : (bsslTls13M7Env Ψ ro).Has e.name
          (fun xs m Q X => Env.ofTable tbl e.name e.as e.rs xs m Q X) := by
        have step : ∀ (nm : Sym) (as rs : List Ty),
            nm = fn.name → as = fn.as → rs = fn.rs →
            (bsslTls13M7Env Ψ ro).Has nm (fun xs m Q X => Env.ofTable tbl nm as rs xs m Q X) := by
          rintro _ _ _ rfl rfl rfl; exact hhas
        exact step e.name e.as e.rs hnm has hrs
      intro xs m Q X hS
      exact hhasE xs m Q X
        (ofTable_of_mem_nodup hnd (List.getElem_mem hiT) xs m Q X
          (heff e (List.getElem_mem hiT) xs m Q X hS))
  intro e he
  obtain ⟨i, hiT, rfl⟩ := List.mem_iff_getElem.mp he
  exact hind i (by omega)

#assert_std3 bsslM7CryptoBase_wf
#assert_std3 bsslTls13M7Mod_wf
#assert_std3 bsslTls13M7Mod_calls_ro_wf_ok
#assert_std3 bsslM7CryptoBase_wpRoInd
#assert_std3 m7Fns_names_nodup
#assert_std3 bsslTls13M7Mod_ok_core
#assert_std3 bsslTls13M7Env_has_of_wp
#assert_std3 bsslTls13M7Env_mono
#assert_std3 bsslTls13M7Env_has_specMono
#assert_std3 bsslTls13M7Env_has_cryptoBase
#assert_std3 bsslTls13M7Env_has_p384
#assert_std3 func_wpRoInd_roDisj
#assert_std3 promote_bundle_table

end LeanQbe.T.Examples.BoringSsl.Proofs.FullM7Base
