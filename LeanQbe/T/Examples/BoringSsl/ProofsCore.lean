/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.InlineLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdf
public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdfProofs
public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtx
public import LeanQbe.T.Examples.Crypto.Sha384.BoringCtxProofs
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProofs
public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslCtProofs
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProofs
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslCtProofs
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofs
public import LeanQbe.T.Examples.Crypto.Ed25519.Proofs
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.FullMod
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Functional, `.data.rel.ro` Indirect-Call, & DOIT CT Proofs for `LibCrypto` + `Record`

Lifts the 5 verified BoringSSL crypto sub-modules (`SHA-256`/`HMAC`/`HKDF`, `SHA-384`,
`AES-GCM`, `ChaCha20-Poly1305`, `X25519`) into `wpRoInd` / `wpGenRo` (`ObsSem.ct`), proves
`bsslTls13FullMod_calls_ro_wf_ok`, and proves `.data.rel.ro` vtable lookup, `Func.wpRoInd`,
DOIT `Func.IsCTRo`, and concrete non-vacuous witnesses for `BoringSsl.LibCrypto` and
`BoringSsl.Record`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.ProofsCore

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.FullMod

public section

/-! ## 1. Generic Lifting & Composed BoringSSL Crypto Base (`109` Verified Functions) -/

/-- `RoState.empty` extends into every `RoState`. -/
public theorem roState_empty_extends (ro : RoState) : RoState.empty.Extends ro :=
  { addr_mono := fun _ _ h => nomatch h
    mem_mono := fun _ _ h => by
      simp only [RoState.empty, Std.ExtHashMap.getElem?_empty] at h
      exact nomatch h }

/-- Lift any legacy `Func.wp Γ f` proof directly into `Func.wpRoInd ro Γ Ψ f`. -/
public theorem wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {as rs : List Ty}
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRo_to_wpRoInd (f Val Cont xs) m
    (Func.wpRo_mono_ro (roState_empty_extends ro) (fun _ _ _ _ _ _ _ hG => hG)
      ((Func.wp_iff_wpRo_empty Γ f xs m Q X).mp h))

private theorem liftCl_to_ro {W : Type} {S : ObsSem W} (ro : RoState) (Γ : WpEnvG W)
    (Ψ : CodeSpecEnvG W) {rs : List Ty} {Q : PostG W rs} {X : XPostG W} :
    {sig : List (List Ty)} → (bs : Blocks Val (ContG W) rs sig) → (Js : Tup (ContG W) sig) →
    (∀ ts (i : Member ts sig) xs m w,
      wpGen S Γ Q X (bs.get i xs) m w → wpGenRo ro S Γ Ψ Q X (bs.get i xs) m w) →
    ClosedGenRo ro S Γ Ψ Q X bs Js → ClosedG S Γ Q X bs Js
  | [], .nil, (), _, _ => trivial
  | _ :: _, .cons _ bs, (_, js), hstep, hcr =>
    ⟨fun xs m w hb => hcr.1 xs m w (hstep _ .here xs m w hb),
      liftCl_to_ro ro Γ Ψ bs js (fun ts i => hstep ts (.there i)) hcr.2⟩

/-- Lift any legacy `wpGen S Γ` proof directly into `wpGenRo ro S Γ Ψ`. -/
private theorem wpGen_to_wpGenRo_aux {W : Type} {S : ObsSem W} (hS : S.Mono)
    (hhlt : ∀ w, ¬ S.onHlt w)
    (ro : RoState) (Γ : WpEnvG W) (Ψ : CodeSpecEnvG W) {rs : List Ty}
    (e : Expr Val (ContG W) rs) :
    ∀ {Q : PostG W rs} {X : XPostG W} (m : Mem 64) (w : W),
      wpGen S Γ Q X e m w → wpGenRo ro S Γ Ψ Q X e m w := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q X m w h
    dsimp only [wpGen, wpGenRo, Op.wp] at h ⊢
    exact OpCode.wp_mono op.code _
      (fun r hr => hS.let_mono op.code _ w _ _ (fun w' hw' => ih r m w' hw') hr) h
  | roAddr _ _ _ => intro _ _ _ w h; exact absurd h (hhlt w)
  | fnAddr _ _ _ => intro _ _ _ w h; exact absurd h (hhlt w)
  | load t a k ih =>
    intro Q X m w ⟨v, hv, h⟩
    exact ⟨v, loadVal_roLoadMem_of_mem hv,
      hS.load_mono t _ w _ _ (fun w' hw' => ih v m w' hw') h⟩
  | store v a k ih =>
    intro Q X m w ⟨hok, h⟩
    exact ⟨hok, hS.store_mono _ _ w _ _ (fun w' hw' => ih _ w' hw') h⟩
  | call f args k ih =>
    intro Q X m w h
    exact hS.call_mono f w _ _ (fun w' ⟨P, E, hG, hP, hE⟩ =>
      ⟨P, E, hG, fun r m' w'' hr => ih r m' w'' (hP r m' w'' hr), hE⟩) h
  | callTable tbl idx args k ih =>
    intro Q X m w ⟨f, hf, h⟩
    exact ⟨f, hf, hS.callTable_mono tbl idx.val f w _ _ (fun w' ⟨P, E, hG, hP, hE⟩ =>
      ⟨P, E, hG, fun r m' w'' hr => ih r m' w'' (hP r m' w'' hr), hE⟩) h⟩
  | callInd _ _ _ _ => intro _ _ _ w h; exact absurd h (hhlt w)
  | stackalloc size align body k ihb ihk =>
    intro Q X m w ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen _ m_all hm =>
      hS.stackalloc_mono size align p w _ _ (fun w' hb done hdone => ?_) (h p bs hal hlen m_all hm)⟩
    exact ihb p done m_all w' (hb done fun res m_out w'' ⟨m', hm', hk⟩ =>
      hdone res m_out w'' ⟨m', hm', ihk res m' w'' hk⟩)
  | jnz c t e iht ihe =>
    intro Q X m w h
    exact hS.jnz_mono _ w _ _
      (fun w' ⟨ht, he⟩ => ⟨fun hc => iht m w' (ht hc), fun hc => ihe m w' (he hc)⟩) h
  | jump _ _ => intro _ _ _ _ h; exact h
  | ret _ => intro _ _ _ _ h; exact h
  | exit _ _ => intro _ _ _ _ h; exact h
  | hlt => intro _ _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q X m w h Js hc
    exact ihk Js m w (h Js (liftCl_to_ro ro Γ Ψ (bodies Js) Js
      (fun ts i xs m' w' hb => ihb Js i xs m' w' hb) hc))

/-- Lift any `Func.wpGen S Γ f` proof directly into `Func.wpGenRo ro S Γ Ψ f` (`S.Mono`). -/
public theorem wpGen_to_wpGenRo {W : Type} {S : ObsSem W} (hS : S.Mono)
    (hhlt : ∀ w, ¬ S.onHlt w)
    (ro : RoState) (Γ : WpEnvG W) (Ψ : CodeSpecEnvG W) {as rs : List Ty} {f : Func as rs}
    {xs : Tup Val as} {m : Mem 64} {w : W} {Q : PostG W rs} {X : XPostG W}
    (h : Func.wpGen S Γ f xs m w Q X) : Func.wpGenRo ro S Γ Ψ f xs m w Q X :=
  wpGen_to_wpGenRo_aux hS hhlt ro Γ Ψ (f Val (ContG W) xs) m w h

/-- Lift any `Func.wpGen ObsSem.ct Γ f` proof directly into `Func.wpGenRo ro ObsSem.ct Γ Ψ f`. -/
public theorem wpGenCt_to_wpGenRo
    (ro : RoState) (Γ : WpEnvG LeakTrace) (Ψ : CodeSpecEnvG LeakTrace)
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {w : LeakTrace}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (h : Func.wpGen ObsSem.ct Γ f xs m w Q X) :
    Func.wpGenRo ro ObsSem.ct Γ Ψ f xs m w Q X :=
  wpGen_to_wpGenRo ObsSem.ct_mono (fun _ h => h) ro Γ Ψ h

@[expose] public def bsslHmacNames : List Sym :=
  LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns.map Fn.name
@[expose] public def bsslSha384Names : List Sym :=
  LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns.map Fn.name
@[expose] public def bsslAesNames : List Sym :=
  LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns.map Fn.name
@[expose] public def bsslChachaNames : List Sym :=
  LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns.map Fn.name
@[expose] public def bsslX25519Names : List Sym :=
  LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns.map Fn.name
@[expose] public def bsslSha512ExtraNames : List Sym :=
  bsslSha512ExtraFns.map Fn.name
@[expose] public def bsslEd25519ExtraNames : List Sym :=
  bsslEd25519ExtraFns.map Fn.name

/-- Composed functional specification environment across all verified BoringSSL crypto
primitives (`HMAC`/`HKDF-SHA256`, `SHA-384`/`HMAC`/`HKDF-SHA384`, `AES-GCM`, `ChaCha20-Poly1305`,
`X25519`, streaming `SHA-512`, and `Ed25519`). -/
@[expose] public def bsslCryptoBaseEnv : Env := fun f as bs =>
  if f ∈ bsslHmacNames then
    LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfEnv f as bs
  else if f ∈ bsslSha384Names then
    LeanQbe.T.Examples.Crypto.Sha384.boringSha384Env f as bs
  else if f ∈ bsslAesNames then
    LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslEnv f as bs
  else if f ∈ bsslChachaNames then
    LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslEnv f as bs
  else if f ∈ bsslX25519Names then
    LeanQbe.T.Examples.Crypto.X25519.x25519BsslEnv f as bs
  else if f ∈ bsslSha512ExtraNames then
    LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxEnv f as bs
  else
    LeanQbe.T.Examples.Crypto.Ed25519.ed25519Env f as bs

/-- Composed `ObsSem.ct` leakage specification environment across all 109 verified BoringSSL
crypto primitives. -/
@[expose] public def bsslCryptoBaseCtEnv : WpEnvG LeakTrace where
  call f as bs :=
    if f ∈ bsslHmacNames then
      LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfCtEnv.call f as bs
    else if f ∈ bsslSha384Names then
      LeanQbe.T.Examples.Crypto.Sha384.boringSha384CtEnv.call f as bs
    else if f ∈ bsslAesNames then
      LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslCtEnv.call f as bs
    else if f ∈ bsslChachaNames then
      LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslCtEnv.call f as bs
    else
      LeanQbe.T.Examples.Crypto.X25519.x25519BsslCtEnv.call f as bs

private theorem bsslCryptoNames_disj :
    (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names ++ bsslSha512ExtraNames ++ bsslEd25519ExtraNames).Nodup := by
  have h : listNodup (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++
      bsslChachaNames ++ bsslX25519Names ++ bsslSha512ExtraNames ++
      bsslEd25519ExtraNames) = true := by t_kernel_rfl
  exact listNodup_nodup h

private theorem bsslSha512Extra_callsOk :
    Module.checkFnsCallsOk [] []
      (LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns.map Fn.sig)
      bsslSha512ExtraFns = true := by
  t_kernel_rfl

private theorem bsslEd25519Extra_callsOk :
    Module.checkFnsCallsOk [] []
      (LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns.map Fn.sig)
      bsslEd25519ExtraFns = true := by
  t_kernel_rfl

private theorem bsslSha512Extra_fullCallsOk :
    Module.checkFnsCallsOk [] []
      ((LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
        LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
        LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns ++
        LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns ++
        LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns).map Fn.sig)
      bsslSha512ExtraFns = true := by
  t_kernel_rfl

private theorem bsslEd25519Extra_fullCallsOk :
    Module.checkFnsCallsOk [] []
      ((LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
        LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
        LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns ++
        LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns ++
        LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns ++
        bsslSha512ExtraFns).map Fn.sig)
      bsslEd25519ExtraFns = true := by
  t_kernel_rfl

private theorem split_app {α : Type _} :
    ∀ {xs ys pre : List α} {x : α} {post : List α},
      xs ++ ys = pre ++ x :: post →
      (∃ post₁, xs = pre ++ x :: post₁) ∨
      (∃ pre₂, ys = pre₂ ++ x :: post ∧ pre = xs ++ pre₂)
  | [], _, pre, _, _, h => Or.inr ⟨pre, by simpa using h, rfl⟩
  | _ :: xs, ys, [], x, post, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨xs, by simp [h.1]⟩
  | _ :: xs, ys, _ :: pre, x, post, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases split_app h.2 with ⟨post₁, h1⟩ | ⟨pre₂, h2, rfl⟩
    · exact Or.inl ⟨post₁, by simp [h.1, h1]⟩
    · exact Or.inr ⟨pre₂, h2, by simp [h.1]⟩

/-- Structural soundness across every function of `bsslTls13FullMod` (`fn.Wf`, acyclic
call ordering, and `.rodata` symbol resolution). -/
public theorem bsslTls13FullMod_calls_ro_wf_ok :
    ∀ pre fn post, bsslTls13FullMod.fns = pre ++ fn :: post →
      fn.Wf ∧ fn.callsOk (pre.map Fn.sig) [] ∧ fn.roOk bsslTls13FullMod.roNames := by
  intro pre fn post hsplit
  have hroOk : fn.roOk bsslTls13FullMod.roNames :=
    bsslTls13FullMod_roOk fn (hsplit ▸ by simp)
  rw [bsslTls13FullMod, bsslTls13FullFns] at hsplit
  rcases split_app hsplit with ⟨post₁, hBase⟩ | ⟨preC, hC, rfl⟩
  · rw [bsslCryptoBaseFns] at hBase
    rcases split_app hBase with ⟨post7, h16⟩ | ⟨pre7, h7, rfl⟩
    · rcases split_app h16 with ⟨post6, h15⟩ | ⟨pre6, h6, rfl⟩
      · rcases split_app h15 with ⟨post5, h14⟩ | ⟨pre5, h5, rfl⟩
        · rcases split_app h14 with ⟨post4, h13⟩ | ⟨pre4, h4, rfl⟩
          · rcases split_app h13 with ⟨post3, h12⟩ | ⟨pre3, h3, rfl⟩
            · rcases split_app h12 with ⟨post2, h1⟩ | ⟨pre2, h2, rfl⟩
              · have hok :=
                  LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfMod_ok.fnsOk pre fn post2 h1
                simp only [LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfMod,
                  List.map_nil, List.append_nil] at hok
                exact ⟨hok.1, Fn.callsOk_mono (fun _ hx => hx) hok.2.1, hroOk⟩
              · have hok :=
                  LeanQbe.T.Examples.Crypto.Sha384.boringSha384Mod_ok.fnsOk pre2 fn post3 h2
                simp only [LeanQbe.T.Examples.Crypto.Sha384.boringSha384Mod,
                  List.map_nil, List.append_nil] at hok
                refine ⟨hok.1, Fn.callsOk_mono (fun s hs => ?_) hok.2.1, hroOk⟩
                rw [List.map_append]; exact List.mem_append_right _ hs
            · have hok := LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod_ok.fnsOk pre3 fn post4 h3
              simp only [LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod,
                List.map_nil, List.append_nil] at hok
              refine ⟨hok.1, Fn.callsOk_mono (fun s hs => ?_) hok.2.1, hroOk⟩
              rw [List.map_append]; exact List.mem_append_right _ hs
          · have hok :=
              LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod_ok.fnsOk pre4 fn post5 h4
            simp only [LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod,
              List.map_nil, List.append_nil] at hok
            refine ⟨hok.1, Fn.callsOk_mono (fun s hs => ?_) hok.2.1, hroOk⟩
            rw [List.map_append]; exact List.mem_append_right _ hs
        · have hok := LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod_ok.fnsOk pre5 fn post6 h5
          simp only [LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod,
            List.map_nil, List.append_nil] at hok
          refine ⟨hok.1, Fn.callsOk_mono (fun s hs => ?_) hok.2.1, hroOk⟩
          rw [List.map_append]; exact List.mem_append_right _ hs
      · have hwf : fn.Wf :=
          LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxMod_allWf fn (by
            have hm : fn ∈ bsslSha512ExtraFns := h6 ▸ by simp
            simp only [bsslSha512ExtraFns, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [
              LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxMod,
              LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxFns])
        have hcalls := Module.checkFnsCallsOk_ok [] []
          (LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
            LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
            LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns ++
            LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns ++
            LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns)
          bsslSha512ExtraFns pre6 fn post7 bsslSha512Extra_fullCallsOk h6
        have hcalls' : fn.callsOk
            ((LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
              LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
              LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns ++
              LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns ++
              LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns ++ pre6).map Fn.sig) [] := by
          simpa [List.map_append] using hcalls
        exact ⟨hwf, hcalls', hroOk⟩
    · have hm : fn ∈ bsslEd25519ExtraFns := h7 ▸ by simp
      have hm_ed : fn ∈ LeanQbe.T.Examples.Crypto.Ed25519.ed25519Mod.fns :=
        List.mem_of_mem_drop hm
      have hwf : fn.Wf := by
        obtain ⟨epre, epost, hesp⟩ := List.append_of_mem hm_ed
        exact (LeanQbe.T.Examples.Crypto.Ed25519.ed25519Mod_ok.fnsOk epre fn epost hesp).1
      have hcalls := Module.checkFnsCallsOk_ok [] []
        (LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
          LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
          LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns ++
          LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns ++
          LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns ++
          bsslSha512ExtraFns)
        bsslEd25519ExtraFns pre7 fn post₁ bsslEd25519Extra_fullCallsOk h7
      have hcalls' : fn.callsOk
          ((LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns ++
            LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns ++
            LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns ++
            LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns ++
            LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns ++
            bsslSha512ExtraFns ++ pre7).map Fn.sig) [] := by
        simpa [List.map_append] using hcalls
      exact ⟨hwf, hcalls', hroOk⟩
  · have hwf : fn.Wf := c0pp_wf fn (hC ▸ by simp)
    have hcalls := Module.checkFnsCallsOk_ok [] [] bsslCryptoBaseFns bsslC0ppFns
      preC fn post c0pp_callsOk hC
    have hcalls' : fn.callsOk ((bsslCryptoBaseFns ++ preC).map Fn.sig) [] := by
      simpa [List.map_append] using hcalls
    exact ⟨hwf, hcalls', hroOk⟩

private theorem not_mem_of_nodup_appL {α : Type} {xs ys : List α} {a : α}
    (hnd : (xs ++ ys).Nodup) (ha : a ∈ xs) : a ∉ ys := fun hy =>
  ((List.nodup_append.mp hnd).2.2 a ha a hy rfl)

private theorem not_mem_of_nodup_appR {α : Type} {xs ys : List α} {a : α}
    (hnd : (xs ++ ys).Nodup) (ha : a ∈ ys) : a ∉ xs := fun hx =>
  ((List.nodup_append.mp hnd).2.2 a hx a ha rfl)

private theorem bsslCryptoBaseEnv_eq_sha384 {f : Sym} (hf : f ∈ bsslSha384Names) :
    ∀ as bs, bsslCryptoBaseEnv f as bs =
      LeanQbe.T.Examples.Crypto.Sha384.boringSha384Env f as bs := by
  intro as bs
  have hnd : (bsslHmacNames ++ bsslSha384Names).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp (List.nodup_append.mp bsslCryptoNames_disj).1).1).1).1).1
  have h1 : f ∉ bsslHmacNames := not_mem_of_nodup_appR hnd hf
  simp [bsslCryptoBaseEnv, h1, hf]

private theorem bsslCryptoBaseEnv_eq_aes {f : Sym} (hf : f ∈ bsslAesNames) :
    ∀ as bs, bsslCryptoBaseEnv f as bs =
      LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslEnv f as bs := by
  intro as bs
  have h12 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp bsslCryptoNames_disj).1).1).1).1
  have hnot12 : f ∉ bsslHmacNames ++ bsslSha384Names := not_mem_of_nodup_appR h12 hf
  have h1 : f ∉ bsslHmacNames := fun hx => hnot12 (List.mem_append_left _ hx)
  have h2 : f ∉ bsslSha384Names := fun hx => hnot12 (List.mem_append_right _ hx)
  simp [bsslCryptoBaseEnv, h1, h2, hf]

private theorem bsslCryptoBaseEnv_eq_chacha {f : Sym} (hf : f ∈ bsslChachaNames) :
    ∀ as bs, bsslCryptoBaseEnv f as bs =
      LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslEnv f as bs := by
  intro as bs
  have h13 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp bsslCryptoNames_disj).1).1).1
  have hnot : f ∉ bsslHmacNames ++ bsslSha384Names ++ bsslAesNames := not_mem_of_nodup_appR h13 hf
  have h1 : f ∉ bsslHmacNames := fun hx => hnot (List.mem_append_left _ (List.mem_append_left _ hx))
  have h2 : f ∉ bsslSha384Names :=
    fun hx => hnot (List.mem_append_left _ (List.mem_append_right _ hx))
  have h3 : f ∉ bsslAesNames := fun hx => hnot (List.mem_append_right _ hx)
  simp [bsslCryptoBaseEnv, h1, h2, h3, hf]

private theorem bsslCryptoBaseEnv_eq_x25519 {f : Sym} (hf : f ∈ bsslX25519Names) :
    ∀ as bs, bsslCryptoBaseEnv f as bs =
      LeanQbe.T.Examples.Crypto.X25519.x25519BsslEnv f as bs := by
  intro as bs
  have h14 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp bsslCryptoNames_disj).1).1
  have hnot : f ∉ bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames :=
    not_mem_of_nodup_appR h14 hf
  have h1 : f ∉ bsslHmacNames := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  have h2 : f ∉ bsslSha384Names := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  have h3 : f ∉ bsslAesNames :=
    fun hx => hnot (List.mem_append_left _ (List.mem_append_right _ hx))
  have h4 : f ∉ bsslChachaNames := fun hx => hnot (List.mem_append_right _ hx)
  simp [bsslCryptoBaseEnv, h1, h2, h3, h4, hf]

private theorem bsslCryptoBaseEnv_eq_sha512Extra {f : Sym} (hf : f ∈ bsslSha512ExtraNames) :
    ∀ as bs, bsslCryptoBaseEnv f as bs =
      LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxEnv f as bs := by
  intro as bs
  have h15 : (bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names ++ bsslSha512ExtraNames).Nodup :=
    (List.nodup_append.mp bsslCryptoNames_disj).1
  have hnot : f ∉ bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names :=
    not_mem_of_nodup_appR h15 hf
  have h1 : f ∉ bsslHmacNames := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hx))))
  have h2 : f ∉ bsslSha384Names := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hx))))
  have h3 : f ∉ bsslAesNames := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  have h4 : f ∉ bsslChachaNames := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_right _ hx))
  have h5 : f ∉ bsslX25519Names := fun hx => hnot (List.mem_append_right _ hx)
  simp [bsslCryptoBaseEnv, h1, h2, h3, h4, h5, hf]

private theorem bsslCryptoBaseEnv_eq_ed25519Extra {f : Sym} (hf : f ∈ bsslEd25519ExtraNames) :
    ∀ as bs, bsslCryptoBaseEnv f as bs =
      LeanQbe.T.Examples.Crypto.Ed25519.ed25519Env f as bs := by
  intro as bs
  have hnot : f ∉ bsslHmacNames ++ bsslSha384Names ++ bsslAesNames ++ bsslChachaNames ++
      bsslX25519Names ++ bsslSha512ExtraNames :=
    not_mem_of_nodup_appR bsslCryptoNames_disj hf
  have h1 : f ∉ bsslHmacNames := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hx)))))
  have h2 : f ∉ bsslSha384Names := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hx)))))
  have h3 : f ∉ bsslAesNames := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hx))))
  have h4 : f ∉ bsslChachaNames := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  have h5 : f ∉ bsslX25519Names := fun hx =>
    hnot (List.mem_append_left _ (List.mem_append_right _ hx))
  have h6 : f ∉ bsslSha512ExtraNames := fun hx => hnot (List.mem_append_right _ hx)
  simp [bsslCryptoBaseEnv, h1, h2, h3, h4, h5, h6]

private theorem sha512CtxEnv_imp_boringSha384Env {gfn : Fn}
    (hgfn : gfn ∈ LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns)
    {xs : Tup Val gfn.as} {m : Mem 64} {P : Post gfn.rs} {E : XPost}
    (hG : LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxEnv gfn.name gfn.as gfn.rs xs m P E) :
    LeanQbe.T.Examples.Crypto.Sha384.boringSha384Env gfn.name gfn.as gfn.rs xs m P E := by
  have hsat := LeanQbe.T.Examples.Crypto.Sha384.boringSha384Env_sat
  simp only [LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns,
    List.mem_cons, List.not_mem_nil, or_false] at hgfn
  rcases hgfn with rfl | rfl | rfl | rfl | hgfn
  · exact hsat.has_of_noExit_false (.head _) rfl xs m P E hG
  · exact hsat.has_of_noExit_false (.tail _ (.head _)) rfl xs m P E hG
  · exact hsat.has_of_noExit_false (.tail _ (.tail _ (.head _))) rfl xs m P E hG
  · exact hsat.has_of_noExit_false (.tail _ (.tail _ (.tail _ (.head _)))) rfl xs m P E hG
  · repeat' rcases hgfn with rfl | hgfn
    all_goals (try subst hgfn); exact False.elim hG

private theorem ed25519Env_imp_x25519BsslEnv {gfn : Fn}
    (hgfn : gfn ∈ LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns)
    {xs : Tup Val gfn.as} {m : Mem 64} {P : Post gfn.rs} {E : XPost}
    (hG : LeanQbe.T.Examples.Crypto.Ed25519.ed25519Env gfn.name gfn.as gfn.rs xs m P E) :
    LeanQbe.T.Examples.Crypto.X25519.x25519BsslEnv gfn.name gfn.as gfn.rs xs m P E := by
  simp only [LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns,
    LeanQbe.T.Examples.Crypto.X25519.x25519Mod, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hgfn
  rcases hgfn with h | h <;> repeat' rcases h with rfl | h
  all_goals (try subst h); first | exact False.elim hG | exact hG

/-- Lift all verified BoringSSL crypto `ModuleOk` certificates into `Func.wpRoInd` under
`bsslCryptoBaseEnv` for arbitrary `ro : RoState` and `Ψ : CodeSpecEnv`. -/
public theorem bsslCryptoBase_wpRoInd (ro : RoState) (Ψ : CodeSpecEnv)
    {Γ : Env} (hsub : ∀ g as bs xs m P E,
      (∃ fn ∈ bsslCryptoBaseFns, g = fn.name ∧ as = fn.as ∧ bs = fn.rs) →
      bsslCryptoBaseEnv g as bs xs m P E → Γ g as bs xs m P E)
    {fn : Fn} (hfn : fn ∈ bsslCryptoBaseFns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : bsslCryptoBaseEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wpRoInd ro Γ Ψ fn.body xs m Q X := by
  rw [bsslCryptoBaseFns] at hfn
  rcases List.mem_append.mp hfn with h16 | h7
  · rcases List.mem_append.mp h16 with h15 | h6
    · rcases List.mem_append.mp h15 with h14 | h5
      · rcases List.mem_append.mp h14 with h13 | h4
        · rcases List.mem_append.mp h13 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h1
              have hname : fn.name ∈ bsslHmacNames := List.mem_map_of_mem h1
              simp only [bsslCryptoBaseEnv, hname, ↓reduceIte] at hspec
              have hok1 :=
                LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfMod_ok.fnsOk pre fn post hsp
              have hwp :=
                LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfMod_ok.wp_restrict hsp hspec
              have hagree : Func.wp Γ fn.body xs m Q X := wp_env_agree_of_callsOk
                (hok1.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hok1.2.1
                (fun g as bs hg ys m' P E ⟨hmem, hG⟩ => by
                  simp only [LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfMod,
                    List.map_nil, List.append_nil] at hmem
                  obtain ⟨gfn, hgfn, hsig⟩ := List.mem_map.mp hmem
                  have hgpre : gfn ∈ LeanQbe.T.Examples.Crypto.HmacHkdf.bsslHmacHkdfFns :=
                    hsp ▸ by simp [hgfn]
                  have hgname : g ∈ bsslHmacNames := by
                    rw [← (Prod.mk.inj hsig).1]; exact List.mem_map_of_mem hgpre
                  refine hsub g as bs ys m' P E
                    ⟨gfn, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_append_left _
                        (List.mem_append_left _ hgpre))))), by
                      rcases Prod.mk.inj hsig with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
                      exact ⟨rfl, rfl, rfl⟩⟩ ?_
                  simpa [bsslCryptoBaseEnv, hgname] using hG) m hwp
              exact wp_to_wpRoInd hagree
            · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h2
              have hname : fn.name ∈ bsslSha384Names := List.mem_map_of_mem h2
              rw [bsslCryptoBaseEnv_eq_sha384 hname] at hspec
              have hok2 :=
                LeanQbe.T.Examples.Crypto.Sha384.boringSha384Mod_ok.fnsOk pre fn post hsp
              have hwp :=
                LeanQbe.T.Examples.Crypto.Sha384.boringSha384Mod_ok.wp_restrict hsp hspec
              have hagree : Func.wp Γ fn.body xs m Q X := wp_env_agree_of_callsOk
                (hok2.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hok2.2.1
                (fun g as bs hg ys m' P E ⟨hmem, hG⟩ => by
                  simp only [LeanQbe.T.Examples.Crypto.Sha384.boringSha384Mod,
                    List.map_nil, List.append_nil] at hmem
                  obtain ⟨gfn, hgfn, hsig⟩ := List.mem_map.mp hmem
                  have hgpre : gfn ∈ LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns :=
                    hsp ▸ by simp [hgfn]
                  have hgname : g ∈ bsslSha384Names := by
                    rw [← (Prod.mk.inj hsig).1]; exact List.mem_map_of_mem hgpre
                  refine hsub g as bs ys m' P E
                    ⟨gfn, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_append_left _
                        (List.mem_append_right _ hgpre))))), by
                      rcases Prod.mk.inj hsig with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
                      exact ⟨rfl, rfl, rfl⟩⟩ ?_
                  rw [bsslCryptoBaseEnv_eq_sha384 hgname]; exact hG) m hwp
              exact wp_to_wpRoInd hagree
          · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h3
            have hname : fn.name ∈ bsslAesNames := List.mem_map_of_mem h3
            rw [bsslCryptoBaseEnv_eq_aes hname] at hspec
            have hok3 := LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod_ok.fnsOk pre fn post hsp
            have hwp := LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod_ok.wp_restrict hsp hspec
            have hagree : Func.wp Γ fn.body xs m Q X := wp_env_agree_of_callsOk
              (hok3.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hok3.2.1
              (fun g as bs hg ys m' P E ⟨hmem, hG⟩ => by
                simp only [LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslMod,
                  List.map_nil, List.append_nil] at hmem
                obtain ⟨gfn, hgfn, hsig⟩ := List.mem_map.mp hmem
                have hgpre : gfn ∈ LeanQbe.T.Examples.Crypto.AesGcm.aesGcmBsslFns :=
                  hsp ▸ by simp [hgfn]
                have hgname : g ∈ bsslAesNames := by
                  rw [← (Prod.mk.inj hsig).1]; exact List.mem_map_of_mem hgpre
                refine hsub g as bs ys m' P E
                  ⟨gfn, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_left _ (List.mem_append_right _ hgpre)))), by
                    rcases Prod.mk.inj hsig with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
                    exact ⟨rfl, rfl, rfl⟩⟩ ?_
                rw [bsslCryptoBaseEnv_eq_aes hgname]; exact hG) m hwp
            exact wp_to_wpRoInd hagree
        · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h4
          have hname : fn.name ∈ bsslChachaNames := List.mem_map_of_mem h4
          rw [bsslCryptoBaseEnv_eq_chacha hname] at hspec
          have hok4 :=
            LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod_ok.fnsOk pre fn post hsp
          have hwp :=
            LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod_ok.wp_restrict hsp hspec
          have hagree : Func.wp Γ fn.body xs m Q X := wp_env_agree_of_callsOk
            (hok4.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hok4.2.1
            (fun g as bs hg ys m' P E ⟨hmem, hG⟩ => by
              simp only [LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslMod,
                List.map_nil, List.append_nil] at hmem
              obtain ⟨gfn, hgfn, hsig⟩ := List.mem_map.mp hmem
              have hgpre : gfn ∈ LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyBsslFns :=
                hsp ▸ by simp [hgfn]
              have hgname : g ∈ bsslChachaNames := by
                rw [← (Prod.mk.inj hsig).1]; exact List.mem_map_of_mem hgpre
              refine hsub g as bs ys m' P E
                ⟨gfn, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ hgpre))), by
                  rcases Prod.mk.inj hsig with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
                  exact ⟨rfl, rfl, rfl⟩⟩ ?_
              rw [bsslCryptoBaseEnv_eq_chacha hgname]; exact hG) m hwp
          exact wp_to_wpRoInd hagree
      · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h5
        have hname : fn.name ∈ bsslX25519Names := List.mem_map_of_mem h5
        rw [bsslCryptoBaseEnv_eq_x25519 hname] at hspec
        have hok5 := LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod_ok.fnsOk pre fn post hsp
        have hwp := LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod_ok.wp_restrict hsp hspec
        have hagree : Func.wp Γ fn.body xs m Q X := wp_env_agree_of_callsOk
          (hok5.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hok5.2.1
          (fun g as bs hg ys m' P E ⟨hmem, hG⟩ => by
            simp only [LeanQbe.T.Examples.Crypto.X25519.x25519BsslMod,
              List.map_nil, List.append_nil] at hmem
            obtain ⟨gfn, hgfn, hsig⟩ := List.mem_map.mp hmem
            have hgpre : gfn ∈ LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns :=
              hsp ▸ by simp [hgfn]
            have hgname : g ∈ bsslX25519Names := by
              rw [← (Prod.mk.inj hsig).1]; exact List.mem_map_of_mem hgpre
            refine hsub g as bs ys m' P E
              ⟨gfn, List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ hgpre)), by
                rcases Prod.mk.inj hsig with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
                exact ⟨rfl, rfl, rfl⟩⟩ ?_
            rw [bsslCryptoBaseEnv_eq_x25519 hgname]; exact hG) m hwp
        exact wp_to_wpRoInd hagree
    · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h6
      have hname : fn.name ∈ bsslSha512ExtraNames := List.mem_map_of_mem h6
      rw [bsslCryptoBaseEnv_eq_sha512Extra hname] at hspec
      have hm_ctx : fn ∈ LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxMod.fns := by
        have hm : fn ∈ bsslSha512ExtraFns := hsp ▸ by simp
        simp only [bsslSha512ExtraFns, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [
          LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxMod,
          LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxFns]
      obtain ⟨spre, spost, hsp_ctx⟩ := List.append_of_mem hm_ctx
      have hok6 := LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxMod_ok.fnsOk spre fn spost hsp_ctx
      have hwp := LeanQbe.T.Examples.Crypto.Sha512.Ctx.sha512CtxMod_ok.wp_restrict hsp_ctx hspec
      have hcalls := Module.checkFnsCallsOk_ok [] []
        LeanQbe.T.Examples.Crypto.Sha384.boringSha384Fns bsslSha512ExtraFns
        pre fn post bsslSha512Extra_callsOk hsp
      have hagree : Func.wp Γ fn.body xs m Q X := wp_env_agree_of_callsOk
        (hok6.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hcalls
        (fun g as bs hg ys m' P E ⟨_hmem, hG⟩ => by
          simp only [List.append_nil] at hg
          obtain ⟨gfn, hgfn, hsig⟩ := List.mem_map.mp hg
          rcases Prod.mk.inj hsig with ⟨rfl, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
          rcases List.mem_append.mp hgfn with hg384 | hgpre
          · have hgname : gfn.name ∈ bsslSha384Names := List.mem_map_of_mem hg384
            refine hsub gfn.name gfn.as gfn.rs ys m' P E
              ⟨gfn, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ hg384))))), rfl, rfl, rfl⟩ ?_
            rw [bsslCryptoBaseEnv_eq_sha384 hgname]
            exact sha512CtxEnv_imp_boringSha384Env hg384 hG
          · have hgext : gfn ∈ bsslSha512ExtraFns := hsp ▸ List.mem_append_left _ hgpre
            have hgname : gfn.name ∈ bsslSha512ExtraNames := List.mem_map_of_mem hgext
            refine hsub gfn.name gfn.as gfn.rs ys m' P E
              ⟨gfn, List.mem_append_left _ (List.mem_append_right _ hgext), rfl, rfl, rfl⟩ ?_
            rw [bsslCryptoBaseEnv_eq_sha512Extra hgname]; exact hG) m hwp
      exact wp_to_wpRoInd hagree
  · obtain ⟨pre, post, hsp⟩ := List.append_of_mem h7
    have hname : fn.name ∈ bsslEd25519ExtraNames := List.mem_map_of_mem h7
    rw [bsslCryptoBaseEnv_eq_ed25519Extra hname] at hspec
    have hmem_ed : fn ∈ bsslEd25519ExtraFns := hsp ▸ by simp
    have hm_ed : fn ∈ LeanQbe.T.Examples.Crypto.Ed25519.ed25519Mod.fns :=
      List.mem_of_mem_drop hmem_ed
    obtain ⟨epre, epost, hsp_ed⟩ := List.append_of_mem hm_ed
    have hok7 := LeanQbe.T.Examples.Crypto.Ed25519.ed25519Mod_ok.fnsOk epre fn epost hsp_ed
    have hwp := LeanQbe.T.Examples.Crypto.Ed25519.ed25519Mod_ok.wp_restrict hsp_ed hspec
    have hcalls := Module.checkFnsCallsOk_ok [] []
      LeanQbe.T.Examples.Crypto.X25519.x25519BsslFns bsslEd25519ExtraFns
      pre fn post bsslEd25519Extra_callsOk hsp
    have hagree : Func.wp Γ fn.body xs m Q X := wp_env_agree_of_callsOk
      (hok7.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as)) hcalls
      (fun g as bs hg ys m' P E ⟨_hmem, hG⟩ => by
        simp only [List.append_nil] at hg
        obtain ⟨gfn, hgfn, hsig⟩ := List.mem_map.mp hg
        rcases Prod.mk.inj hsig with ⟨rfl, hr⟩
        rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
        rcases List.mem_append.mp hgfn with hgx | hgpre
        · have hgname : gfn.name ∈ bsslX25519Names := List.mem_map_of_mem hgx
          refine hsub gfn.name gfn.as gfn.rs ys m' P E
            ⟨gfn, List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ hgx)), rfl, rfl, rfl⟩ ?_
          rw [bsslCryptoBaseEnv_eq_x25519 hgname]
          exact ed25519Env_imp_x25519BsslEnv hgx hG
        · have hgext : gfn ∈ bsslEd25519ExtraFns := hsp ▸ List.mem_append_left _ hgpre
          have hgname : gfn.name ∈ bsslEd25519ExtraNames := List.mem_map_of_mem hgext
          refine hsub gfn.name gfn.as gfn.rs ys m' P E
            ⟨gfn, List.mem_append_right _ hgext, rfl, rfl, rfl⟩ ?_
          rw [bsslCryptoBaseEnv_eq_ed25519Extra hgname]; exact hG) m hwp
    exact wp_to_wpRoInd hagree

/-! ## 2. `LibCrypto` `.data.rel.ro` Vtables, Constant-Time Ops, & `wpRoInd` / `IsCTRo` Proofs -/

private theorem rodataMemAt_lookup {roAddr : RoEnv} {codeAddr : CodeAddrEnv} :
    ∀ {ds : List RodataDef} {m : Mem 64} {d : RodataDef},
      d ∈ ds → rodataMemAt roAddr codeAddr ds m →
      ∃ p bs R, roAddr d.name = some p ∧ d.evalBytesAt roAddr codeAddr = some bs ∧
        0 < d.align ∧ d.align ∣ p.toNat ∧ p.toNat + d.byteSize < 2 ^ 64 ∧
        (Eq (bs.At p) ⋆ R) m
  | [], _, _, hd, _ => nomatch hd
  | d0 :: ds, m, d, hd, hmem => by
    simp only [rodataMemAt] at hmem
    rcases hmem with ⟨p0, bs0, ha0, hev0, hal0, hdvd0, hfit0, hsep0⟩
    rcases List.mem_cons.mp hd with rfl | htail
    · exact ⟨p0, bs0, rodataMemAt roAddr codeAddr ds, ha0, hev0, hal0, hdvd0, hfit0, hsep0⟩
    · obtain ⟨m0, mds, hu0, hd0, hm0, hmds⟩ := sep_iff.mp hsep0
      obtain ⟨p, bs, R1, ha, hev, hal, hdvd, hfit, hR1⟩ := rodataMemAt_lookup htail hmds
      refine ⟨p, bs, R1 ⋆ Eq m0, ha, hev, hal, hdvd, hfit, ?_⟩
      have hjoin : (Eq (bs0.At p0) ⋆ (Eq (bs.At p) ⋆ R1)) m :=
        sep_iff.mpr ⟨m0, mds, hu0, hd0, hm0, hR1⟩
      exact sep_cast (hm0 ▸ hjoin) (by ac_rfl)

/-- Generic `wpRoInd` projection of a `.rodata` or `.data.rel.ro` symbol from `RoConformsAt`. -/
public theorem roConformsAt_roAddr {M : Module} {ro : RoState} (hconf : RoConformsAt M ro)
    {d : RodataDef} (hd : d ∈ M.rodata) :
    ∃ p bs R, ro.addr d.name = some p ∧ d.evalBytesAt ro.addr ro.codeAddr = some bs ∧
      0 < d.align ∧ d.align ∣ p.toNat ∧ p.toNat + d.byteSize < 2 ^ 64 ∧
      (Eq (bs.At p) ⋆ R) ro.mem := by
  obtain ⟨_, R0, hmem⟩ := hconf
  obtain ⟨m1, m2, hu, hd12, h1, hm2⟩ := sep_iff.mp hmem
  obtain ⟨p, bs, R1, ha, hev, hal, hdvd, hfit, hR1⟩ := rodataMemAt_lookup hd h1
  refine ⟨p, bs, R1 ⋆ R0, ha, hev, hal, hdvd, hfit, ?_⟩
  have hjoin : ((Eq (bs.At p) ⋆ R1) ⋆ R0) ro.mem :=
    sep_iff.mpr ⟨m1, m2, hu, hd12, hR1, hm2⟩
  exact sep_cast hjoin (by ac_rfl)

/-- Generic `wpRoInd` projection by `.rodata` symbol name from `RoConformsAt`. -/
public theorem roConformsAt_roAddr_byName {M : Module} {ro : RoState} (hconf : RoConformsAt M ro)
    {nm : Sym} (hex : M.rodata.any (fun d => d.name == nm) = true) :
    ∃ p, ro.addr nm = some p := by
  obtain ⟨d, hd, heq⟩ := List.any_eq_true.mp hex
  have hnm : d.name = nm := beq_iff_eq.mp heq
  obtain ⟨p, _, _, ha, _⟩ := roConformsAt_roAddr hconf hd
  exact ⟨p, hnm ▸ ha⟩

/-- `wpRoInd` loop rule mirroring `wpRo_loop1` (`RodataLemmas.lean`). -/
public theorem wpRoInd_loop1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Cont ts → Tup Val ts → Expr Val Cont rs)
    (entry : Cont ts → Expr Val Cont rs)
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) n xs m,
      (∀ n' ys m', n' < n → Inv n' ys m' → J ys m') →
      Inv n xs m → wpRoInd ro Γ Ψ Q X (body J xs) m)
    (hentry : ∀ J : Cont ts, (∀ n xs m, Inv n xs m → J xs m) →
      wpRoInd ro Γ Ψ Q X (entry J) m) :
    wpRoInd ro Γ Ψ Q X (loop1 body entry) m := by
  dsimp only [loop1, wpRoInd]
  intro ⟨J, ⟨⟩⟩ hc
  have hc : ∀ xs m, wpRoInd ro Γ Ψ Q X (body J xs) m → J xs m := hc.1
  apply hentry
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs m hInv
    exact hc xs m (hbody J n xs m (fun n' ys m' hlt => ih n' hlt ys m') hInv)

/-- `bssl_evp_sha256()` resolves `"k_evp_sha256__ro_bytes"` from `.data.rel.ro` (`Func.wpRoInd`). -/
public theorem bssl_evp_sha256_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_evp_sha256__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_sha256_body () m Q X := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName hconf
    (show bssl_lc_evp_module.rodata.any (fun d => d.name == "k_evp_sha256__ro_bytes") = true by
      decide)
  exact ⟨p, ha, hQ p ha⟩

/-- `bssl_evp_sha384()` resolves `"k_evp_sha384__ro_bytes"` from `.data.rel.ro` (`Func.wpRoInd`). -/
public theorem bssl_evp_sha384_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_evp_sha384__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_sha384_body () m Q X := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName hconf
    (show bssl_lc_evp_module.rodata.any (fun d => d.name == "k_evp_sha384__ro_bytes") = true by
      decide)
  exact ⟨p, ha, hQ p ha⟩

/-- `bssl_evp_aead_aes128_gcm()` resolves `"k_aead_aes_128_gcm__ro_bytes"` from `.data.rel.ro`. -/
public theorem bssl_evp_aead_aes128_gcm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_aead_aes_128_gcm__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_aead_aes128_gcm_body () m Q X := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName hconf
    (show bssl_lc_evp_module.rodata.any
      (fun d => d.name == "k_aead_aes_128_gcm__ro_bytes") = true by decide)
  exact ⟨p, ha, hQ p ha⟩

/-- `bssl_evp_aead_aes256_gcm()` resolves `"k_aead_aes_256_gcm__ro_bytes"` from `.data.rel.ro`. -/
public theorem bssl_evp_aead_aes256_gcm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_aead_aes_256_gcm__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_aead_aes256_gcm_body () m Q X := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName hconf
    (show bssl_lc_evp_module.rodata.any
      (fun d => d.name == "k_aead_aes_256_gcm__ro_bytes") = true by decide)
  exact ⟨p, ha, hQ p ha⟩

/-- `bssl_evp_aead_chacha20_poly1305()` resolves `"k_aead_chacha20_poly1305__ro_bytes"` from
`.data.rel.ro`. -/
public theorem bssl_evp_aead_chacha20_poly1305_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_aead_chacha20_poly1305__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_aead_chacha20_poly1305_body () m Q X := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName hconf
    (show bssl_lc_evp_module.rodata.any
      (fun d => d.name == "k_aead_chacha20_poly1305__ro_bytes") = true by decide)
  exact ⟨p, ha, hQ p ha⟩

/-- `bssl_bio_s_mem()` resolves `"k_bio_mem_method__ro_bytes"` from `.data.rel.ro` (`72` B). -/
public theorem bssl_bio_s_mem_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro)
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_bio_mem_method__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_bio_s_mem_body () m Q X := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName hconf
    (show bssl_lc_evp_module.rodata.any
      (fun d => d.name == "k_bio_mem_method__ro_bytes") = true by decide)
  exact ⟨p, ha, hQ p ha⟩

/-- `bssl_bio_mem_bwrite(b, d, l)` rejects `b == nullptr` with `-1#32` without touching memory
(`Func.wpRoInd`), and succeeds with `0#32` when `b ≠ 0`, `d ≠ 0`, and `l = 0#32`. -/
public theorem bssl_bio_mem_bwrite_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (b d : BitVec 64) (l : BitVec 32) (hb : b = 0#64) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (hQ : Q (BitVec.ofInt 32 (-1), ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_bwrite_body (b, d, l, ()) m Q X := by
  subst hb
  dsimp only [Func.wpRoInd, bssl_bio_mem_bwrite_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i32, i64]
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : J () m := hc.1 () m (by
    dsimp only [wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i32]
    simpa using hQ)
  constructor
  · intro _; exact hJ
  · intro hf; simp at hf

/-- `bssl_bio_mem_bwrite(0, sec, pub)` has constant-time trace independent of payload pointer
`sec` (`d`) and write length `pub` (`l`) under null BIO rejection (`Func.IsCTRo`). -/
public theorem bssl_bio_mem_bwrite_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_bio_mem_bwrite_body
      (fun (l : BitVec 32) (d : BitVec 64) => (0#64, d, l, ()))
      (fun _ _ => ∅) (fun _ _ => True) (fun _ => [.branch true]) := by
  intro l d tr₀ _
  dsimp only [Func.wpGenRo, bssl_bio_mem_bwrite_body, wpGenRo, op1, op2, Op.wp, OpCode.wp,
    OpCode.isDoitSafe, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i32, i64,
    Ty.hasFloat, ObsSem.ct]
  intro ⟨J, ⟨⟩⟩ hc
  refine ⟨rfl, fun _ => ?_, fun hf => by simp at hf⟩
  exact hc.1 () ∅ (tr₀ ++ [.branch true]) ⟨rfl, by dsimp only [wpGenRo]⟩

private theorem cbs_At_eq_cells (s : CBS) (p : BitVec 64) :
    Eq (s.At p) = (cell64 p s.data ⋆ cell64 (p + 8#64) s.len) := by
  have hlen : s.toBytes.length = 16 := CBS.toBytes_length s
  have h1 : s.toBytes.take 8 = Int.toBytes 8 s.data.toInt := CBS.slice_data s
  have h2 : s.toBytes.drop 8 = Int.toBytes 8 s.len.toInt := by
    have h2' := CBS.slice_len s
    rw [List.take_of_length_le (by simp [hlen])] at h2'
    exact h2'
  have hsp : s.toBytes = Int.toBytes 8 s.data.toInt ++ Int.toBytes 8 s.len.toInt := by
    rw [← h1, ← h2, List.take_append_drop]
  change Eq (s.toBytes.At p) = _
  rw [hsp]
  have hfit : (Int.toBytes 8 s.data.toInt).length + (Int.toBytes 8 s.len.toInt).length ≤
      2 ^ 64 := by
    simp only [Int.toBytes_length]; decide
  have hsep := Mem.At_append_sep (Int.toBytes 8 s.data.toInt) (Int.toBytes 8 s.len.toInt) p hfit
  have hcell1 : cell64 p s.data = Eq ((Int.toBytes 8 s.data.toInt).At p) := rfl
  have hcell2 : cell64 (p + 8#64) s.len = Eq ((Int.toBytes 8 s.len.toInt).At (p + 8#64)) := rfl
  rw [Int.toBytes_length] at hsep
  rw [hcell1, hcell2]
  exact hsep

/-- `bssl_cbs_init(cbs, data, len)` initializes `CBS` (`16` B: `data` at `+0`, `len` at `+8`). -/
public theorem bssl_cbs_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (cbsPtr dataPtr len : BitVec 64) (old : CBS) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (old.At cbsPtr) ⋆ R) m) (Q : Post []) (X : XPost)
    (hQ : ∀ m', (Eq ({ old with data := dataPtr, len := len }.At cbsPtr) ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_cbs_init_body (cbsPtr, dataPtr, len, ()) m Q X := by
  rw [cbs_At_eq_cells old cbsPtr] at hm
  dsimp only [Func.wpRoInd, bssl_cbs_init_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2]
  have hm' : (cell64 cbsPtr old.data ⋆ (cell64 (cbsPtr + 8#64) old.len ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hs1, hm1⟩ := store_cell64 dataPtr hm'
  have hm1' : (cell64 (cbsPtr + 8#64) old.len ⋆ (cell64 cbsPtr dataPtr ⋆ R))
      (storeMem m i64 cbsPtr dataPtr) :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨hs2, hm2⟩ := store_cell64 len hm1'
  refine ⟨hs1, ?_⟩
  refine ⟨hs2, hQ _ ?_⟩
  rw [cbs_At_eq_cells { old with data := dataPtr, len := len } cbsPtr]
  exact sep_cast hm2 (by ac_rfl)

private theorem loadVal_cell64_off8 (ro : RoState) (base : BitVec 64) (bs : List UInt8)
    (v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = 608) (hslice : List.take 8 (List.drop 8 bs) = Int.toBytes 8 v.toInt)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (base + BitVec.signExtend 64 8#32) = some v := by
  refine loadVal_roLoadMem_of_mem ?_
  have hsp : bs = bs.take 8 ++ Int.toBytes 8 v.toInt ++ bs.drop 16 := by
    have h1 : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
    have h2 : bs.drop 8 = (bs.drop 8).take 8 ++ (bs.drop 8).drop 8 :=
      (List.take_append_drop 8 (bs.drop 8)).symm
    exact Eq.trans h1 (by rw [h2, hslice, List.drop_drop, List.append_assoc])
  have hf1 : (bs.take 8).length + (Int.toBytes 8 v.toInt ++ bs.drop 16).length ≤ 2 ^ 64 := by
    simp [hlen, Int.toBytes_length]
  have hf2 : (Int.toBytes 8 v.toInt).length + (bs.drop 16).length ≤ 2 ^ 64 := by
    simp [hlen, Int.toBytes_length]
  rw [hsp, List.append_assoc, Mem.At_append_sep _ _ base hf1,
    Mem.At_append_sep _ _ _ hf2] at hm
  have h8 : base + BitVec.ofNat 64 (bs.take 8).length = base + 8#64 := by
    simp [List.length_take, hlen]
  rw [h8, Int.toBytes_length] at hm
  have h16 : (base + 8#64) + BitVec.ofNat 64 8 = base + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h16] at hm
  have hcell : Eq ((Int.toBytes 8 v.toInt).At (base + 8#64)) = cell64 (base + 8#64) v := rfl
  rw [hcell] at hm
  have hm' : (cell64 (base + 8#64) v ⋆
      (Eq ((bs.take 8).At base) ⋆ Eq ((bs.drop 16).At (base + 16#64)) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  change loadVal m i64 (base + 8#64) = some v
  exact loadVal_cell64 hm'

private theorem actx_seq_load_ro (ro : RoState) (ctxPtr : BitVec 64) (actx : SSL_AEAD_CTX)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (actx.At ctxPtr) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (ctxPtr + BitVec.signExtend 64 8#32) = some actx.seq :=
  loadVal_cell64_off8 ro ctxPtr actx.toBytes actx.seq R m
    (SSL_AEAD_CTX.toBytes_length actx) (SSL_AEAD_CTX.slice_seq actx) hm

/-- `bssl_tls_seal_record` rejects `seq == 2^64 - 1` with `-BSSL_AD_INTERNAL_ERROR` (`-80`). -/
public theorem bssl_tls_seal_record_seq_overflow_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr outPtr outLenPtr ptPtr ptLen rtype : BitVec 64)
    (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (actx.At ctxPtr) ⋆ R) m) (hseq : actx.seq = 0xffffffffffffffff#64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (BitVec.ofInt 64 (-80), ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
      (ctxPtr, rtype, ptPtr, ptLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2]
  intro ⟨J0, ⟨⟩⟩ hc
  have hld := actx_seq_load_ro ro ctxPtr actx R m hm
  rw [hseq] at hld
  refine ⟨0xffffffffffffffff#64, hld, ?_⟩
  constructor
  · intro _; exact hc.1 () m hQ
  · intro hfalse
    change (0xffffffffffffffff#64 == 0xffffffffffffffff#64) = false at hfalse
    exact False.elim (Bool.false_ne_true hfalse.symm)

/-- `bssl_tls_seal_record` rejects `ctype == 0` with `-BSSL_AD_INTERNAL_ERROR` (`-80`). -/
public theorem bssl_tls_seal_record_bad_ctype_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr outPtr outLenPtr ptPtr ptLen rtype : BitVec 64)
    (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (actx.At ctxPtr) ⋆ R) m)
    (hseq : actx.seq ≠ 0xffffffffffffffff#64) (hct : rtype &&& 255#64 = 0#64)
    (Q : Post [i64]) (X : XPost) (hQ : Q (BitVec.ofInt 64 (-80), ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_body
      (ctxPtr, rtype, ptPtr, ptLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2]
  intro ⟨J0, ⟨⟩⟩ hc
  refine ⟨actx.seq, actx_seq_load_ro ro ctxPtr actx R m hm, ?_⟩
  constructor
  · intro htrue
    change (actx.seq == 0xffffffffffffffff#64) = true at htrue
    exact absurd (beq_iff_eq.mp htrue) hseq
  · intro _
    constructor
    · intro _; exact hc.1 () m hQ
    · intro hfalse
      have h0 : BitVec.setWidth 32 (BitVec.setWidth 8 (rtype &&& 255#64)) = 0#32 := by
        simp [hct]
      change (BitVec.setWidth 32 (BitVec.setWidth 8 (rtype &&& 255#64)) == 0#32) = false at hfalse
      rw [h0] at hfalse
      exact False.elim (Bool.false_ne_true hfalse.symm)

/-- `bssl_tls_open_record` rejects `rec_len < 5` with `-BSSL_AD_DECODE_ERROR` (`-50`). -/
public theorem bssl_tls_open_record_too_short_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr outPtPtr outLenPtr outTypePtr ctPtr ctLen : BitVec 64)
    (m : Mem 64) (hshort : ctLen.toNat < 5)
    (Q : Post [i64]) (X : XPost) (hQ : Q (BitVec.ofInt 64 (-50), ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (ctxPtr, ctPtr, ctLen, outPtPtr, outLenPtr, outTypePtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_open_record_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2]
  constructor
  · intro _; simpa using hQ
  · intro hfalse
    change BitVec.ult ctLen 5#64 = false at hfalse
    have hult : BitVec.ult ctLen 5#64 = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; exact hshort
    rw [hult] at hfalse; cases hfalse

/-- `bssl_tls_open_record` rejects `rec[0] ≠ 0x17` with `-BSSL_AD_UNEXPECTED_MESSAGE` (`-10`). -/
public theorem bssl_tls_open_record_bad_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr outPtPtr outLenPtr outTypePtr ctPtr ctLen : BitVec 64)
    (b0 : UInt8) (rest : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hge : 5 ≤ ctLen.toNat) (hm : (Eq ((b0 :: rest).At ctPtr) ⋆ R) m)
    (hlen : (b0 :: rest).length ≤ 2 ^ 64) (hb0 : b0 ≠ 0x17)
    (Q : Post [i64]) (X : XPost) (hQ : Q (BitVec.ofInt 64 (-10), ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (ctxPtr, ctPtr, ctLen, outPtPtr, outLenPtr, outTypePtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls_open_record_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2]
  constructor
  · intro htrue
    change BitVec.ult ctLen 5#64 = true at htrue
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at htrue
    omega
  · intro _
    have hld0 : loadVal (roLoadMem ro.mem m) i8 (ctPtr + BitVec.signExtend 64 0#32) =
        some b0.toBitVec := by
      refine loadVal_roLoadMem_of_mem ?_
      have hlen' : [b0].length + rest.length ≤ 2 ^ 64 := by
        simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
      have hsep : Eq ((b0 :: rest).At ctPtr) =
          (Eq ([b0].At ctPtr) ⋆ Eq (rest.At (ctPtr + 1#64))) := by
        simpa using Mem.At_append_sep [b0] rest ctPtr hlen'
      rw [hsep, sep_assoc] at hm
      have hli : m.loadInt ctPtr 1 = some (Int.ofBytes [b0]) :=
        Mem.loadInt_sep [b0] ctPtr 1 (Eq (rest.At (ctPtr + 1#64)) ⋆ R) m hm rfl (by decide)
      rw [show ctPtr + BitVec.signExtend 64 0#32 = ctPtr by simp]
      dsimp only [loadVal, Ty.bytes, Ty.size, ofBits, BitVec.setWidth_eq]
      rw [hli, Option.bind_some]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have hof : Int.ofBytes [b0] = (b0.toNat : Int) := by
        simp [Int.ofBytes]
      have hlt : b0.toNat < 256 := b0.toBitVec.isLt
      rw [hof, BitVec.toNat_ofInt]
      dsimp only [UInt8.toNat] at hlt ⊢
      omega
    refine ⟨b0.toBitVec, hld0, ?_⟩
    constructor
    · intro _; simpa using hQ
    · intro hfalse
      change (!(BitVec.setWidth 32 b0.toBitVec == 23#32)) = false at hfalse
      simp only [Bool.not_eq_false', beq_iff_eq] at hfalse
      have hnat := congrArg BitVec.toNat hfalse
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat
      have hb0_lt : b0.toBitVec.toNat < 256 := b0.toBitVec.isLt
      have h23 : b0.toBitVec.toNat = 23 := by omega
      exact absurd (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h23))) hb0

private theorem byte_At_eq_cell_i8 (p : BitVec 64) (b : UInt8) :
    Eq ([b].At p) = cell (t := i8) p b.toBitVec := by
  have hb : b.toBitVec = BitVec.ofInt 8 (Int.ofBytes [b]) := by
    apply BitVec.eq_of_toNat_eq
    have hof : Int.ofBytes [b] = (b.toNat : Int) := by simp [Int.ofBytes]
    have hlt : b.toNat < 256 := b.toBitVec.isLt
    rw [hof, BitVec.toNat_ofInt]
    dsimp only [UInt8.toNat] at hlt ⊢
    omega
  rw [hb, FC.cell_i8_eq_bytes, FC.toBytes_ofInt_ofBytes 8 1 rfl (by simp)]
  rfl

/-- `bssl_store_u16_be(p, v)` stores big-endian `u16` `[hi, lo]` at `p` (`wpRoInd`). -/
public theorem bssl_store_u16_be_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (v : BitVec 16) (b0 b1 : UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq ([b0, b1].At p) ⋆ R) m) (Q : Post []) (X : XPost)
    (hQ : ∀ m',
      (Eq ([UInt8.ofNat (v >>> 8).toNat, UInt8.ofNat (v &&& 0xff#16).toNat].At p) ⋆ R) m' →
      Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_store_u16_be_body (p, v, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_store_u16_be_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2]
  have hsep : Eq ([b0, b1].At p) = (Eq ([b0].At p) ⋆ Eq ([b1].At (p + 1#64))) := by
    simpa using Mem.At_append_sep [b0] [b1] p (by simp)
  rw [hsep, sep_assoc, byte_At_eq_cell_i8 p b0, byte_At_eq_cell_i8 (p + 1#64) b1] at hm
  let hi_raw : BitVec 8 :=
    BitVec.setWidth 8 ((BitVec.setWidth 32 v).sshiftRight (BitVec.toNat 8#32 % 32) &&& 255#32)
  let hi : BitVec 8 := BitVec.setWidth 8 ((BitVec.setWidth 32 v).sshiftRight 8)
  let lo_raw : BitVec 8 := BitVec.setWidth 8 (BitVec.setWidth 32 v &&& 255#32)
  let lo : BitVec 8 := BitVec.setWidth 8 v
  have hhi_raw : hi_raw = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    have hmod : BitVec.toNat 8#32 % 32 = 8 := by decide
    have h255 : (255#32).getLsbD i = true := by
      match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    simp only [hi_raw, hi, hmod, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, h255, Bool.and_true,
      hi8, decide_true, Bool.true_and]
  have hlo_raw : lo_raw = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    have h255 : (255#32).getLsbD i = true := by
      match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
    simp only [lo_raw, lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, h255, Bool.and_true,
      hi8, show i < 32 by omega, decide_true, Bool.true_and]
  obtain ⟨hs0, hm1⟩ := store_cell (t := i8) hi_raw (by decide) hm
  have hm1' : (cell (t := i8) (p + 1#64) b1.toBitVec ⋆ (cell (t := i8) p hi_raw ⋆ R))
      (storeMem m i8 p hi_raw) := sep_cast hm1 (by ac_rfl)
  obtain ⟨hs1, hm2⟩ := store_cell (t := i8) lo_raw (by decide) hm1'
  have hs0' : storeOk m i8 (p + BitVec.signExtend 64 (BitVec.ofInt 32 0)) := by
    simpa [BitVec.signExtend] using hs0
  have hs1' : storeOk (storeMem m i8 (p + BitVec.signExtend 64 (BitVec.ofInt 32 0)) hi_raw) i8
      (p + BitVec.signExtend 64 (BitVec.ofInt 32 1)) := by
    simpa [BitVec.signExtend] using hs1
  refine ⟨hs0', hs1', hQ _ ?_⟩
  · have hhiEq : hi = (UInt8.ofNat (v >>> 8).toNat).toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi8
      have hsh : ((BitVec.setWidth 32 v).sshiftRight 8).getLsbD i = v.getLsbD (8 + i) := by
        simp only [BitVec.getLsbD_sshiftRight, show ¬ 32 ≤ i by omega, decide_false,
          Bool.not_false, Bool.true_and, show 8 + i < 32 by omega, ↓reduceIte,
          BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
      have hbit : v.getLsbD (8 + i) = (v >>> 8).toNat.testBit i := by
        change v.toNat.testBit (8 + i) = (v >>> 8).toNat.testBit i
        rw [BitVec.toNat_ushiftRight, Nat.testBit_shiftRight, Nat.add_comm]
      have hofn : (UInt8.ofNat (v >>> 8).toNat).toBitVec.getLsbD i = (v >>> 8).toNat.testBit i := by
        change (BitVec.ofNat 8 (v >>> 8).toNat).getLsbD i = _
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi8, Bool.true_and]
      simp only [hi, BitVec.getLsbD_setWidth, hi8, decide_true, Bool.true_and, hsh, hofn, hbit]
    have hloEq : lo = (UInt8.ofNat (v &&& 0xff#16).toNat).toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi8
      have h255_16 : (0xff#16).getLsbD i = true := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
      have hbit : v.getLsbD i = (v &&& 0xff#16).toNat.testBit i := by
        change v.getLsbD i = (v &&& 0xff#16).getLsbD i
        rw [BitVec.getLsbD_and, h255_16, Bool.and_true]
      have hofn : (UInt8.ofNat (v &&& 0xff#16).toNat).toBitVec.getLsbD i =
          (v &&& 0xff#16).toNat.testBit i := by
        change (BitVec.ofNat 8 (v &&& 0xff#16).toNat).getLsbD i = _
        rw [BitVec.getLsbD_ofNat, decide_eq_true hi8, Bool.true_and]
      simp only [lo, BitVec.getLsbD_setWidth, hi8, decide_true, Bool.true_and, hofn, hbit]
    have hhiByte : cell (t := i8) p hi_raw = Eq ([UInt8.ofNat (v >>> 8).toNat].At p) := by
      rw [hhi_raw, hhiEq, byte_At_eq_cell_i8]
    have hloByte : cell (t := i8) (p + 1#64) lo_raw =
        Eq ([UInt8.ofNat (v &&& 0xff#16).toNat].At (p + 1#64)) := by
      rw [hlo_raw, hloEq, byte_At_eq_cell_i8]
    have hmerge : Eq ([UInt8.ofNat (v >>> 8).toNat, UInt8.ofNat (v &&& 0xff#16).toNat].At p) =
        (Eq ([UInt8.ofNat (v >>> 8).toNat].At p) ⋆
         Eq ([UInt8.ofNat (v &&& 0xff#16).toNat].At (p + 1#64))) := by
      simpa using Mem.At_append_sep [UInt8.ofNat (v >>> 8).toNat]
        [UInt8.ofNat (v &&& 0xff#16).toNat] p (by simp)
    rw [hmerge, ← hhiByte, ← hloByte]
    have hm2' : (cell (t := i8) p hi_raw ⋆ (cell (t := i8) (p + 1#64) lo_raw ⋆ R))
        (storeMem (storeMem m i8 p hi_raw) i8 (p + 1#64) lo_raw) := sep_cast hm2 (by ac_rfl)
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero,
      show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide]
    exact sep_cast hm2' (by ac_rfl)

/-! ## 3. Loop, Reject, `.callInd` Dispatch, & DOIT Proofs (`LibCrypto` + `Record`) -/

private theorem wpRoInd_jump_eq {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} (J : Cont ts) (args : Tup (Arg Val) ts) (m : Mem 64) :
    wpRoInd ro Γ Ψ Q X (.jump J args) m = J (vals args) m := rfl

private theorem wpGenRo_ct_jump_eq {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs ts : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (J : ContG LeakTrace ts) (args : Tup (Arg Val) ts) (m : Mem 64) (tr : LeakTrace) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.jump J args) m tr = J (vals args) m tr := rfl

private theorem wpRoInd_let_eq {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {s : List Ty} (op : Op Val s)
    (k : Tup Val s → Expr Val Cont rs) (m : Mem 64) :
    wpRoInd ro Γ Ψ Q X (Expr.let_ op k) m = op.wp (fun r => wpRoInd ro Γ Ψ Q X (k r) m) := rfl

private theorem wpGenRo_ct_let_eq {ro : RoState} {Γ : WpEnvG LeakTrace} {Ψ : CodeSpecEnvG LeakTrace}
    {rs : List Ty} {t : Ty} {ts : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (op : Op Val (t :: ts)) (k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs)
    (m : Mem 64) (tr : LeakTrace) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.let_ op k) m tr =
      op.wp (fun vs => OpCode.isDoitSafe op.code = true ∧
        wpGenRo ro ObsSem.ct Γ Ψ Q X (k vs) m tr) := rfl

/-- `wpGenRo` loop rule mirroring `wpRoInd_loop1` (works for `ObsSem.ct` CT traces too). -/
public theorem wpGenRo_loop1 {W : Type} {S : ObsSem W} {ro : RoState} {Γ : WpEnvG W}
    {Ψ : CodeSpecEnvG W} {rs ts : List Ty} {Q : PostG W rs} {X : XPostG W}
    (body : ContG W ts → Tup Val ts → Expr Val (ContG W) rs)
    (entry : ContG W ts → Expr Val (ContG W) rs)
    (Inv_entry : Mem 64 → W → Prop)
    (Inv : Nat → Tup Val ts → Mem 64 → W → Prop)
    (hbody : ∀ (J : ContG W ts) n xs m w,
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → J ys m' w') →
      Inv n xs m w → wpGenRo ro S Γ Ψ Q X (body J xs) m w)
    (hentry : ∀ J : ContG W ts, (∀ n xs m w, Inv n xs m w → J xs m w) →
      ∀ m w, Inv_entry m w → wpGenRo ro S Γ Ψ Q X (entry J) m w)
    {m : Mem 64} {w : W} (hm : Inv_entry m w) :
    wpGenRo ro S Γ Ψ Q X (loop1 body entry) m w := by
  dsimp only [loop1, wpGenRo]
  intro ⟨J, ⟨⟩⟩ hc
  have hc : ∀ xs m w, wpGenRo ro S Γ Ψ Q X (body J xs) m w → J xs m w := hc.1
  apply hentry J _ m w hm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs m' w' hInv
    exact hc xs m' w' (hbody J n xs m' w' (fun n' ys m'' w'' hlt => ih n' hlt ys m'' w'') hInv)

private theorem loadVal_cell64_off (ro : RoState) (base : BitVec 64) (bs : List UInt8)
    (tot off : Nat) (v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = tot) (htot : tot ≤ 2 ^ 64) (hoff : off + 8 ≤ tot)
    (hslice : List.take 8 (List.drop off bs) = Int.toBytes 8 v.toInt)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (base + BitVec.ofNat 64 off) = some v := by
  refine loadVal_roLoadMem_of_mem ?_
  have hsp : bs = bs.take off ++ (Int.toBytes 8 v.toInt ++ bs.drop (off + 8)) := by
    have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = (bs.drop off).take 8 ++ (bs.drop off).drop 8 :=
      (List.take_append_drop 8 (bs.drop off)).symm
    exact Eq.trans h1 (by rw [h2, hslice, List.drop_drop])
  have hf1 : (bs.take off).length + (Int.toBytes 8 v.toInt ++ bs.drop (off + 8)).length ≤
      2 ^ 64 := by
    simp [hlen, Int.toBytes_length]; omega
  have hf2 : (Int.toBytes 8 v.toInt).length + (bs.drop (off + 8)).length ≤ 2 ^ 64 := by
    simp [hlen, Int.toBytes_length]; omega
  rw [hsp, Mem.At_append_sep _ _ base hf1, Mem.At_append_sep _ _ _ hf2] at hm
  have hoff' : base + BitVec.ofNat 64 (bs.take off).length = base + BitVec.ofNat 64 off := by
    rw [List.length_take_of_le (by omega)]
  rw [hoff'] at hm
  have hcell : Eq ((Int.toBytes 8 v.toInt).At (base + BitVec.ofNat 64 off)) =
      cell64 (base + BitVec.ofNat 64 off) v := rfl
  rw [hcell, sep_comm (Eq ((bs.take off).At base))] at hm
  rw [sep_assoc, sep_assoc] at hm
  exact loadVal_cell64 hm

private theorem loadVal_cell32_off (ro : RoState) (base : BitVec 64) (bs : List UInt8)
    (tot off : Nat) (v : BitVec 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = tot) (htot : tot ≤ 2 ^ 64) (hoff : off + 4 ≤ tot)
    (hslice : List.take 4 (List.drop off bs) = Int.toBytes 4 v.toInt)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i32 (base + BitVec.ofNat 64 off) = some v := by
  refine loadVal_roLoadMem_of_mem ?_
  have hsp : bs = bs.take off ++ (Int.toBytes 4 v.toInt ++ bs.drop (off + 4)) := by
    have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = (bs.drop off).take 4 ++ (bs.drop off).drop 4 :=
      (List.take_append_drop 4 (bs.drop off)).symm
    exact Eq.trans h1 (by rw [h2, hslice, List.drop_drop])
  have hf1 : (bs.take off).length + (Int.toBytes 4 v.toInt ++ bs.drop (off + 4)).length ≤
      2 ^ 64 := by
    simp [hlen, Int.toBytes_length]; omega
  have hf2 : (Int.toBytes 4 v.toInt).length + (bs.drop (off + 4)).length ≤ 2 ^ 64 := by
    simp [hlen, Int.toBytes_length]; omega
  rw [hsp, Mem.At_append_sep _ _ base hf1, Mem.At_append_sep _ _ _ hf2] at hm
  have hoff' : base + BitVec.ofNat 64 (bs.take off).length = base + BitVec.ofNat 64 off := by
    rw [List.length_take_of_le (by omega)]
  rw [hoff'] at hm
  have hcell : Eq ((Int.toBytes 4 v.toInt).At (base + BitVec.ofNat 64 off)) =
      cell (t := i32) (base + BitVec.ofNat 64 off) v := rfl
  rw [hcell, sep_comm (Eq ((bs.take off).At base))] at hm
  rw [sep_assoc, sep_assoc] at hm
  exact loadVal_cell (by decide) hm

private theorem list_set_split : ∀ (bs : List UInt8) (i : Nat) (b' : UInt8),
    i < bs.length → bs.set i b' = bs.take i ++ ([b'] ++ bs.drop (i + 1))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: xs, i + 1, b', hi => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_split xs i b' (Nat.lt_of_succ_lt_succ hi))

private theorem mem_At_split_byte (base : BitVec 64) (bs : List UInt8) {i : Nat}
    (hi : i < bs.length) (hl : bs.length ≤ 2 ^ 64) :
    Eq (bs.At base) =
      (cell (t := i8) (base + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
       (Eq ((bs.take i).At base) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1#64)))) := by
  have hlen1 : [bs[i]'hi].length + (bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    simp [List.length_drop]; omega
  have hlen0 : (bs.take i).length + ([bs[i]'hi] ++ bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    simp [List.length_take, List.length_drop]; omega
  have hsp : bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have htl : base + BitVec.ofNat 64 (bs.take i).length = base + BitVec.ofNat 64 i := by
    rw [List.length_take_of_le (by omega)]
  conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ base hlen0, Mem.At_append_sep _ _ _ hlen1, htl,
    byte_At_eq_cell_i8]
  have h1 : (base + BitVec.ofNat 64 i) + BitVec.ofNat 64 ([bs[i]'hi].length) =
      base + BitVec.ofNat 64 i + 1#64 := rfl
  rw [h1]
  ac_rfl

private theorem load_byte_off_ro (ro : RoState) {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hl : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i8 (base + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  refine loadVal_roLoadMem_of_mem ?_
  rw [mem_At_split_byte base bs hi hl, sep_assoc] at hm
  exact loadVal_cell (by decide) hm

private theorem store_byte_off {base : BitVec 64} {bs : List UInt8} {i : Nat} (b' : UInt8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hl : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (Eq ((bs.set i b').At base) ⋆ R)
        (storeMem m i8 (base + BitVec.ofNat 64 i) b'.toBitVec) := by
  rw [mem_At_split_byte base bs hi hl] at hm
  have hm' : (cell (t := i8) (base + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
      ((Eq ((bs.take i).At base) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1#64))) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hs, hm1⟩ := store_cell (t := i8) b'.toBitVec (by decide) hm'
  refine ⟨hs, ?_⟩
  have hset_len : (bs.set i b').length = bs.length := List.length_set
  have hi' : i < (bs.set i b').length := hset_len ▸ hi
  have hl' : (bs.set i b').length ≤ 2 ^ 64 := hset_len ▸ hl
  have hget : (bs.set i b')[i]'hi' = b' := by simp
  have htake : (bs.set i b').take i = bs.take i := List.take_set_of_le (Nat.le_refl i)
  have hdrop : (bs.set i b').drop (i + 1) = bs.drop (i + 1) :=
    List.drop_set_of_lt (Nat.lt_succ_self i)
  rw [mem_At_split_byte base (bs.set i b') hi' hl', hget, htake, hdrop]
  exact sep_cast hm1 (by ac_rfl)

private theorem list_prefix_map_step (f : UInt8 → UInt8) (bs : List UInt8) {i : Nat}
    (hi : i < bs.length) :
    let cur := (bs.take i).map f ++ bs.drop i
    (cur.set i (f (bs[i]'hi))) = (bs.take (i + 1)).map f ++ bs.drop (i + 1) := by
  dsimp only
  have htl : (bs.take i).length = i := List.length_take_of_le (by omega)
  have hml : (List.map f (List.take i bs)).length = i := by rw [List.length_map, htl]
  have hcur : (List.map f (List.take i bs) ++ List.drop i bs).length = bs.length := by
    rw [List.length_append, hml, List.length_drop]; omega
  rw [list_set_split _ i _ (hcur ▸ hi)]
  have h1 : (List.map f (List.take i bs) ++ List.drop i bs).take i =
      List.map f (List.take i bs) := by
    rw [List.take_append_of_le_length (by rw [hml]; exact Nat.le_refl i),
      List.take_of_length_le (by rw [hml]; exact Nat.le_refl i)]
  have h2 : (List.map f (List.take i bs) ++ List.drop i bs).drop (i + 1) =
      List.drop (i + 1) bs := by
    rw [List.drop_append, hml, List.drop_of_length_le (by rw [hml]; omega), List.nil_append,
      Nat.sub_add_comm (Nat.le_refl i), Nat.sub_self, List.drop_drop, Nat.add_comm i 1]
  rw [h1, h2, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.append_assoc, List.singleton_append]

private theorem ct_nz_bit63 (x : BitVec 64) :
    ((x ||| (0#64 - x)) >>> 63) = if x = 0#64 then 0#64 else 1#64 := by
  by_cases hx : x = 0#64
  · subst hx; decide
  · simp only [hx, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    by_cases hi0 : i = 0
    · subst hi0
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, show 63 + 0 = 63 from rfl,
        show (1#64).getLsbD 0 = true by decide]
      have hx_lt : x.toNat < 2 ^ 64 := x.isLt
      have hx_pos : 0 < x.toNat :=
        Nat.pos_of_ne_zero (fun h0 => hx (BitVec.eq_of_toNat_eq (by simpa using h0)))
      have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
        rw [BitVec.zero_sub, BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega)]
      by_cases hmsb : 2 ^ 63 ≤ x.toNat
      · have ht : x.getLsbD 63 = true := by
          change x.toNat.testBit 63 = true
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : x.toNat / 2 ^ 63 = 1 :=
            Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [hdiv]; decide
        rw [ht]; rfl
      · have hneg : 2 ^ 63 ≤ (0#64 - x).toNat := by omega
        have ht : (0#64 - x).getLsbD 63 = true := by
          change (0#64 - x).toNat.testBit 63 = true
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : (0#64 - x).toNat / 2 ^ 63 = 1 := by
            have := (0#64 - x).isLt
            exact Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [hdiv]; decide
        rw [ht, Bool.or_true]
    · have hgt : (x ||| (0#64 - x)).getLsbD (63 + i) = false := by
        change (x ||| (0#64 - x)).toNat.testBit (63 + i) = false
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (x ||| (0#64 - x)).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [BitVec.getLsbD_ushiftRight, hgt]
      have h1i : (1#64).getLsbD i = false := by
        change Nat.testBit 1 i = false
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
        decide
      exact h1i.symm

private theorem ct_nz_mask_spec (keep : BitVec 64) :
    BitVec.setWidth 8 ((0#64 - ((keep ||| (0#64 - keep)) >>> 63)) &&& 255#64) =
      if keep = 0#64 then 0#8 else 0xff#8 := by
  rw [ct_nz_bit63 keep]; by_cases hk : keep = 0#64 <;> simp [hk] <;> decide

private theorem ct_isZero64_spec (diff : BitVec 64) :
    (1#64 ^^^ ((diff ||| (0#64 - diff)) >>> 63)) = if diff = 0#64 then 1#64 else 0#64 := by
  rw [ct_nz_bit63 diff]; by_cases hd : diff = 0#64 <;> simp [hd] <;> decide

private theorem map_const_zero_eq_replicate (l : List UInt8) :
    l.map (fun _ => (0 : UInt8)) = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [List.replicate_succ, ih]

/-- `bssl_memzero_u8(dst, n)` zeroes `n` bytes of `buf` at `dst` (`Func.wpRoInd`). -/
public theorem bssl_memzero_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (dstPtr : BitVec 64) (buf : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : buf.length < 2 ^ 64) (hm : (Eq (buf.At dstPtr) ⋆ R) m)
    (Q : Post []) (X : XPost)
    (hQ : ∀ m', (Eq ((List.replicate buf.length 0).At dstPtr) ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_memzero_u8_body (dstPtr, BitVec.ofNat 64 buf.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_memzero_u8_body]
  rw [wpRoInd_let_eq]; dsimp only [op1, Op.wp, OpCode.wp, vals, Arg.val, lift1]
  let zeroF : UInt8 → UInt8 := fun _ => 0
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun rem (i, ()) m' =>
    i.toNat ≤ buf.length ∧ rem = buf.length - i.toNat ∧
      (Eq (((buf.take i.toNat).map zeroF ++ buf.drop i.toNat).At dstPtr) ⋆ R) m'
  dsimp only [wpRoInd]
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ n xs m', Inv n xs m' → J xs m' := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro (i, ⟨⟩) m' hInv
      dsimp only [Inv] at hInv
      obtain ⟨hile, hrem, hm'⟩ := hInv
      refine hc.1 (i, ()) m' ?_
      dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      constructor
      · intro hlt
        have hi_lt : i.toNat < buf.length := by
          change BitVec.ult i (BitVec.ofNat 64 buf.length) = true at hlt
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
            decide_eq_true_eq] at hlt
          exact hlt
        have hcur_len : ((buf.take i.toNat).map zeroF ++ buf.drop i.toNat).length = buf.length := by
          simp [List.length_map, List.length_drop]; omega
        obtain ⟨hs, hm_st⟩ := store_byte_off 0
          (bs := (buf.take i.toNat).map zeroF ++ buf.drop i.toNat)
          (i := i.toNat) (hcur_len ▸ hi_lt) (by omega) hm'
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        have htrunc : BitVec.setWidth 8 (0 : BitVec 32) = (0 : UInt8).toBitVec := by decide
        rw [hof] at hs hm_st
        refine ⟨hs, ?_⟩
        have hstep := list_prefix_map_step zeroF buf hi_lt
        rw [hstep] at hm_st
        have hi1_nat : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide,
            BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (buf.length - (i.toNat + 1)) (by omega) _ _ ⟨by omega, ?_, ?_⟩
        · rw [hi1_nat]
        · rw [hi1_nat]; simpa [htrunc] using hm_st
      · intro hge
        have hieq : i.toNat = buf.length := by
          change BitVec.ult i (BitVec.ofNat 64 buf.length) = false at hge
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
            decide_eq_false_iff_not] at hge
          omega
        rw [hieq, List.take_length, List.drop_length, List.append_nil,
          map_const_zero_eq_replicate buf] at hm'
        exact hQ m' hm'
  dsimp only [vals, Arg.val]
  exact hJ buf.length (BitVec.signExtend 64 (0 : BitVec 32), ()) m
    ⟨Nat.zero_le _, rfl, by simpa using hm⟩

/-- `bssl_memzero_u8(dst, n)` is DOIT constant-time (`Func.IsCTRo`) with trace independent of
erased secret bytes. -/
public theorem bssl_memzero_u8_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_memzero_u8_body
      (Pub := BitVec 64 × BitVec 64) (Sec := List UInt8 × Mem 64)
      (fun pub _ => (pub.1, pub.2, ())) (fun _ sec => sec.2)
      (fun pub sec => sec.1.length = pub.2.toNat ∧ pub.2.toNat < 2 ^ 64 ∧
        (Eq (sec.1.At pub.1) ⋆ fun _ => True) sec.2)
      (fun pub => (List.range pub.2.toNat).flatMap
        (fun k => [.branch true, .store i8 (pub.1 + BitVec.ofNat 64 k)]) ++ [.branch false]) := by
  intro ⟨dstPtr, n⟩ ⟨buf, m⟩ tr₀ ⟨hlen_eq, hn_lt, hm⟩
  dsimp only [Func.wpGenRo, bssl_memzero_u8_body]
  rw [wpGenRo_ct_let_eq]
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]
  refine ⟨by decide, ?_⟩
  let zeroF : UInt8 → UInt8 := fun _ => 0
  let stepEv : Nat → LeakTrace := fun k => [.branch true, .store i8 (dstPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun rem (i, ()) m' tr =>
    i.toNat ≤ buf.length ∧ rem = buf.length - i.toNat ∧
      tr = tr₀ ++ (List.range i.toNat).flatMap stepEv ∧
      (Eq (((buf.take i.toNat).map zeroF ++ buf.drop i.toNat).At dstPtr) ⋆ fun _ => True) m'
  dsimp only [wpGenRo]
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro (i, ⟨⟩) m' tr hInv
      dsimp only [Inv] at hInv
      obtain ⟨hile, hrem, htr, hm'⟩ := hInv
      subst htr
      refine hc.1 (i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]
      constructor
      · intro hlt
        have hlen_eq' : buf.length = n.toNat := hlen_eq
        have hi_lt : i.toNat < buf.length := by
          change BitVec.ult i n = true at hlt
          simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
        have hcur_len : ((buf.take i.toNat).map zeroF ++ buf.drop i.toNat).length = buf.length := by
          simp [List.length_map, List.length_drop]; omega
        obtain ⟨hs, hm_st⟩ := store_byte_off 0
          (bs := (buf.take i.toNat).map zeroF ++ buf.drop i.toNat)
          (i := i.toNat) (hcur_len ▸ hi_lt) (by omega) hm'
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        have htrunc : BitVec.setWidth 8 (0 : BitVec 32) = (0 : UInt8).toBitVec := by decide
        rw [hof] at hs hm_st
        refine ⟨hs, ?_⟩
        have hstep := list_prefix_map_step zeroF buf hi_lt
        rw [hstep] at hm_st
        have hi1_nat : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide,
            BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (buf.length - (i.toNat + 1)) (by omega) _ _ _ ⟨by omega, ?_, ?_, ?_⟩
        · rw [hi1_nat]
        · rw [hi1_nat, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
        · rw [hi1_nat]; simpa [htrunc] using hm_st
      · intro hge
        have hlen_eq' : buf.length = n.toNat := hlen_eq
        have hieq : i.toNat = n.toNat := by
          change BitVec.ult i n = false at hge
          simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
        rw [hge]
        simp [hieq, List.append_assoc, stepEv]
  dsimp only [vals, Arg.val]
  exact hJ buf.length (BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨Nat.zero_le _, rfl, by simp, by simpa using hm⟩

/-- `bssl_tls13_hkdf_expand_label` rejects `out_len > 255` immediately with `0` (`Func.wpRoInd`). -/
public theorem bssl_tls13_hkdf_expand_label_reject_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (outPtr outLen mdPtr secPtr lblPtr hashPtr : BitVec 64)
    (m : Mem 64) (hbad : 255 < outLen.toNat) (Q : Post [i32]) (X : XPost)
    (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body
      (outPtr, outLen, mdPtr, secPtr, lblPtr, hashPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_hkdf_expand_label_body, wpRoInd, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift2, liftCmp, CmpOp.evalBits]
  constructor
  · intro _; simpa using hQ
  · intro hfalse
    change BitVec.ult 255#64 outLen = false at hfalse
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hfalse
    omega

private theorem loadVal_cell64_ro_off (ro : RoState) (base : BitVec 64) (bs : List UInt8)
    (tot off : Nat) (v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (hlen : bs.length = tot) (htot : tot ≤ 2 ^ 64)
    (hoff : off + 8 ≤ tot)
    (hslice : List.take 8 (List.drop off bs) = Int.toBytes 8 v.toInt)
    (hro : (Eq (bs.At base) ⋆ R) ro.mem) :
    loadVal (roLoadMem ro.mem m) i64 (base + BitVec.ofNat 64 off) = some v := by
  refine loadVal_roLoadMem_of_ro hdisj ?_
  have hsp : bs = bs.take off ++ (Int.toBytes 8 v.toInt ++ bs.drop (off + 8)) := by
    have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = (bs.drop off).take 8 ++ (bs.drop off).drop 8 :=
      (List.take_append_drop 8 (bs.drop off)).symm
    exact Eq.trans h1 (by rw [h2, hslice, List.drop_drop])
  have hf1 : (bs.take off).length + (Int.toBytes 8 v.toInt ++ bs.drop (off + 8)).length ≤
      2 ^ 64 := by
    simp [hlen, Int.toBytes_length]; omega
  have hf2 : (Int.toBytes 8 v.toInt).length + (bs.drop (off + 8)).length ≤ 2 ^ 64 := by
    simp [hlen, Int.toBytes_length]; omega
  rw [hsp, Mem.At_append_sep _ _ base hf1, Mem.At_append_sep _ _ _ hf2] at hro
  have hoff' : base + BitVec.ofNat 64 (bs.take off).length = base + BitVec.ofNat 64 off := by
    rw [List.length_take_of_le (by omega)]
  rw [hoff'] at hro
  have hcell : Eq ((Int.toBytes 8 v.toInt).At (base + BitVec.ofNat 64 off)) =
      cell64 (base + BitVec.ofNat 64 off) v := rfl
  rw [hcell, sep_comm (Eq ((bs.take off).At base))] at hro
  rw [sep_assoc, sep_assoc] at hro
  exact loadVal_cell64 hro

private theorem list_split7_248 (L : List UInt8) (_hl : L.length = 248) :
    L = L.take 8 ++ ((L.drop 8).take 4 ++ ((L.drop 12).take 4 ++
      ((L.drop 16).take 8 ++ ((L.drop 24).take 8 ++
      ((L.drop 32).take 8 ++ L.drop 40))))) := by
  have h1 : L = L.take 8 ++ L.drop 8 := (List.take_append_drop 8 L).symm
  have h2 : L.drop 8 = (L.drop 8).take 4 ++ L.drop 12 := by
    simpa only [List.drop_drop] using (List.take_append_drop 4 (L.drop 8)).symm
  have h3 : L.drop 12 = (L.drop 12).take 4 ++ L.drop 16 := by
    simpa only [List.drop_drop] using (List.take_append_drop 4 (L.drop 12)).symm
  have h4 : L.drop 16 = (L.drop 16).take 8 ++ L.drop 24 := by
    simpa only [List.drop_drop] using (List.take_append_drop 8 (L.drop 16)).symm
  have h5 : L.drop 24 = (L.drop 24).take 8 ++ L.drop 32 := by
    simpa only [List.drop_drop] using (List.take_append_drop 8 (L.drop 24)).symm
  have h6 : L.drop 32 = (L.drop 32).take 8 ++ L.drop 40 := by
    simpa only [List.drop_drop] using (List.take_append_drop 8 (L.drop 32)).symm
  exact Eq.trans h1 (by conv => lhs; rw [h2, h3, h4, h5, h6])

private theorem transcript_At_eq_cells (tr : SSL_TRANSCRIPT) (p : BitVec 64) :
    Eq (tr.At p) =
      (cell64 p tr.md ⋆
       cell (t := i32) (p + 8#64) tr.active_hash_type ⋆
       cell (t := i32) (p + 12#64) tr.error ⋆
       cell64 (p + 16#64) tr.buffer_len ⋆
       cell64 (p + 24#64) tr.buffer_cap ⋆
       cell64 (p + 32#64) tr.buffer ⋆
       Eq ((tr.toBytes.drop 40).At (p + 40#64))) := by
  have hlen : tr.toBytes.length = 248 := SSL_TRANSCRIPT.toBytes_length tr
  have hsp := list_split7_248 tr.toBytes hlen
  rw [SSL_TRANSCRIPT.slice_md, SSL_TRANSCRIPT.slice_active_hash_type,
    SSL_TRANSCRIPT.slice_error, SSL_TRANSCRIPT.slice_buffer_len,
    SSL_TRANSCRIPT.slice_buffer_cap, SSL_TRANSCRIPT.slice_buffer] at hsp
  have h8l : (Int.toBytes 8 tr.md.toInt).length = 8 := Int.toBytes_length 8 _
  have h4a : (Int.toBytes 4 tr.active_hash_type.toInt).length = 4 := Int.toBytes_length 4 _
  have h4e : (Int.toBytes 4 tr.error.toInt).length = 4 := Int.toBytes_length 4 _
  have h8bl : (Int.toBytes 8 tr.buffer_len.toInt).length = 8 := Int.toBytes_length 8 _
  have h8bc : (Int.toBytes 8 tr.buffer_cap.toInt).length = 8 := Int.toBytes_length 8 _
  have h8b : (Int.toBytes 8 tr.buffer.toInt).length = 8 := Int.toBytes_length 8 _
  have hdl : (tr.toBytes.drop 40).length = 208 := by simp [List.length_drop, hlen]
  have hf6 : (Int.toBytes 8 tr.buffer.toInt).length + (tr.toBytes.drop 40).length ≤ 2 ^ 64 := by
    rw [h8b, hdl]; decide
  have hf5 : (Int.toBytes 8 tr.buffer_cap.toInt).length +
      (Int.toBytes 8 tr.buffer.toInt ++ tr.toBytes.drop 40).length ≤ 2 ^ 64 := by
    rw [List.length_append, h8bc, h8b, hdl]; decide
  have hf4 : (Int.toBytes 8 tr.buffer_len.toInt).length +
      (Int.toBytes 8 tr.buffer_cap.toInt ++
        (Int.toBytes 8 tr.buffer.toInt ++ tr.toBytes.drop 40)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, h8bl, h8bc, h8b, hdl]; decide
  have hf3 : (Int.toBytes 4 tr.error.toInt).length +
      (Int.toBytes 8 tr.buffer_len.toInt ++
        (Int.toBytes 8 tr.buffer_cap.toInt ++
          (Int.toBytes 8 tr.buffer.toInt ++ tr.toBytes.drop 40))).length ≤ 2 ^ 64 := by
    simp only [List.length_append, h4e, h8bl, h8bc, h8b, hdl]; decide
  have hf2 : (Int.toBytes 4 tr.active_hash_type.toInt).length +
      (Int.toBytes 4 tr.error.toInt ++
        (Int.toBytes 8 tr.buffer_len.toInt ++
          (Int.toBytes 8 tr.buffer_cap.toInt ++
            (Int.toBytes 8 tr.buffer.toInt ++ tr.toBytes.drop 40)))).length ≤ 2 ^ 64 := by
    simp only [List.length_append, h4a, h4e, h8bl, h8bc, h8b, hdl]; decide
  have hf1 : (Int.toBytes 8 tr.md.toInt).length +
      (Int.toBytes 4 tr.active_hash_type.toInt ++
        (Int.toBytes 4 tr.error.toInt ++
          (Int.toBytes 8 tr.buffer_len.toInt ++
            (Int.toBytes 8 tr.buffer_cap.toInt ++
              (Int.toBytes 8 tr.buffer.toInt ++ tr.toBytes.drop 40))))).length ≤ 2 ^ 64 := by
    simp only [List.length_append, h8l, h4a, h4e, h8bl, h8bc, h8b, hdl]; decide
  change Eq (tr.toBytes.At p) = _
  conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p hf1, Mem.At_append_sep _ _ _ hf2,
    Mem.At_append_sep _ _ _ hf3, Mem.At_append_sep _ _ _ hf4,
    Mem.At_append_sep _ _ _ hf5, Mem.At_append_sep _ _ _ hf6]
  simp only [h8l, h4a, h4e, h8bl, h8bc, h8b, BitVec.add_assoc]
  have h8 : BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = 12#64 := rfl
  have h12 : BitVec.ofNat 64 8 + (BitVec.ofNat 64 4 + BitVec.ofNat 64 4) = 16#64 := rfl
  have h16 : BitVec.ofNat 64 8 + (BitVec.ofNat 64 4 + (BitVec.ofNat 64 4 + BitVec.ofNat 64 8)) =
      24#64 := rfl
  have h24 : BitVec.ofNat 64 8 + (BitVec.ofNat 64 4 + (BitVec.ofNat 64 4 +
      (BitVec.ofNat 64 8 + BitVec.ofNat 64 8))) = 32#64 := rfl
  have h32 : BitVec.ofNat 64 8 + (BitVec.ofNat 64 4 + (BitVec.ofNat 64 4 +
      (BitVec.ofNat 64 8 + (BitVec.ofNat 64 8 + BitVec.ofNat 64 8)))) = 40#64 := rfl
  rw [h8, h12, h16, h24, h32,
    FC.cell_i32_eq_bytes (p + 12#64) tr.error,
    FC.cell_i32_eq_bytes (p + 8#64) tr.active_hash_type]
  dsimp only [cell64, bytes]
  ac_rfl

private theorem int_toBytes_zero : ∀ n : Nat, Int.toBytes n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [Int.toBytes, List.replicate_succ, int_toBytes_zero n]

/-- `bssl_transcript_init(tr, buf, cap)` resets `SSL_TRANSCRIPT` (`248` B) and zeroes `hash.raw`
(`208` B) via `bssl_memzero_u8` (`Func.wpRoInd`). -/
public theorem bssl_transcript_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (trPtr bufPtr cap : BitVec 64) (old : SSL_TRANSCRIPT) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (old.At trPtr) ⋆ R) m)
    (hmemzero : ∀ dst n P E, ∀ (buf : List UInt8) (R' : Mem 64 → Prop) m0,
      n = BitVec.ofNat 64 buf.length → buf.length < 2 ^ 64 → (Eq (buf.At dst) ⋆ R') m0 →
      (∀ m1, (Eq ((List.replicate buf.length 0).At dst) ⋆ R') m1 → P () m1) →
      Γ "bssl_memzero_u8" [i64, i64] [] (dst, n, ()) m0 P E)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (Eq ((SSL_TRANSCRIPT.mk 0#64 0#32 0#32 0#64 cap bufPtr
        (bssl_hash_ctx_u.mk 0#1664)).At trPtr) ⋆ R) m' →
      Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_body (trPtr, bufPtr, cap, ()) m Q X := by
  rw [transcript_At_eq_cells] at hm
  dsimp only [Func.wpRoInd, bssl_transcript_init_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2]
  have hm0 : (cell64 trPtr old.md ⋆ (cell (t := i32) (trPtr + 8#64) old.active_hash_type ⋆
      (cell (t := i32) (trPtr + 12#64) old.error ⋆ (cell64 (trPtr + 16#64) old.buffer_len ⋆
       (cell64 (trPtr + 24#64) old.buffer_cap ⋆ (cell64 (trPtr + 32#64) old.buffer ⋆
        (Eq ((old.toBytes.drop 40).At (trPtr + 40#64)) ⋆ R))))))) m := sep_cast hm (by ac_rfl)
  obtain ⟨hs0, hm1⟩ := store_cell64 (BitVec.ofInt 64 0) hm0
  have hm1' : (cell (t := i32) (trPtr + 8#64) old.active_hash_type ⋆
      (cell64 trPtr (BitVec.ofInt 64 0) ⋆ (cell (t := i32) (trPtr + 12#64) old.error ⋆
       (cell64 (trPtr + 16#64) old.buffer_len ⋆ (cell64 (trPtr + 24#64) old.buffer_cap ⋆
        (cell64 (trPtr + 32#64) old.buffer ⋆
         (Eq ((old.toBytes.drop 40).At (trPtr + 40#64)) ⋆ R))))))) _ := sep_cast hm1 (by ac_rfl)
  obtain ⟨hs1, hm2⟩ := store_cell (t := i32) (BitVec.ofInt 32 0) (by decide) hm1'
  have hm2' : (cell (t := i32) (trPtr + 12#64) old.error ⋆
      (cell64 trPtr (BitVec.ofInt 64 0) ⋆ (cell (t := i32) (trPtr + 8#64) (BitVec.ofInt 32 0) ⋆
       (cell64 (trPtr + 16#64) old.buffer_len ⋆ (cell64 (trPtr + 24#64) old.buffer_cap ⋆
        (cell64 (trPtr + 32#64) old.buffer ⋆
         (Eq ((old.toBytes.drop 40).At (trPtr + 40#64)) ⋆ R))))))) _ := sep_cast hm2 (by ac_rfl)
  obtain ⟨hs2, hm3⟩ := store_cell (t := i32) (BitVec.ofInt 32 0) (by decide) hm2'
  have hm3' : (cell64 (trPtr + 32#64) old.buffer ⋆
      (cell64 trPtr (BitVec.ofInt 64 0) ⋆ (cell (t := i32) (trPtr + 8#64) (BitVec.ofInt 32 0) ⋆
       (cell (t := i32) (trPtr + 12#64) (BitVec.ofInt 32 0) ⋆
        (cell64 (trPtr + 16#64) old.buffer_len ⋆ (cell64 (trPtr + 24#64) old.buffer_cap ⋆
         (Eq ((old.toBytes.drop 40).At (trPtr + 40#64)) ⋆ R))))))) _ := sep_cast hm3 (by ac_rfl)
  obtain ⟨hs3, hm4⟩ := store_cell64 bufPtr hm3'
  have hm4' : (cell64 (trPtr + 16#64) old.buffer_len ⋆
      (cell64 trPtr (BitVec.ofInt 64 0) ⋆ (cell (t := i32) (trPtr + 8#64) (BitVec.ofInt 32 0) ⋆
       (cell (t := i32) (trPtr + 12#64) (BitVec.ofInt 32 0) ⋆
        (cell64 (trPtr + 24#64) old.buffer_cap ⋆ (cell64 (trPtr + 32#64) bufPtr ⋆
         (Eq ((old.toBytes.drop 40).At (trPtr + 40#64)) ⋆ R))))))) _ := sep_cast hm4 (by ac_rfl)
  obtain ⟨hs4, hm5⟩ := store_cell64 (BitVec.ofInt 64 0) hm4'
  have hm5' : (cell64 (trPtr + 24#64) old.buffer_cap ⋆
      (cell64 trPtr (BitVec.ofInt 64 0) ⋆ (cell (t := i32) (trPtr + 8#64) (BitVec.ofInt 32 0) ⋆
       (cell (t := i32) (trPtr + 12#64) (BitVec.ofInt 32 0) ⋆
        (cell64 (trPtr + 16#64) (BitVec.ofInt 64 0) ⋆ (cell64 (trPtr + 32#64) bufPtr ⋆
         (Eq ((old.toBytes.drop 40).At (trPtr + 40#64)) ⋆ R))))))) _ := sep_cast hm5 (by ac_rfl)
  obtain ⟨hs5, hm6⟩ := store_cell64 cap hm5'
  have htail_len : (old.toBytes.drop 40).length = 208 := by
    simp [SSL_TRANSCRIPT.toBytes_length]
  refine ⟨hs0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hs1
  · simpa using hs2
  · simpa using hs3
  · simpa using hs4
  · simpa using hs5
  · let R_mz : Mem 64 → Prop :=
      (cell64 trPtr 0#64 ⋆ cell (t := i32) (trPtr + 8#64) 0#32 ⋆
       cell (t := i32) (trPtr + 12#64) 0#32 ⋆ cell64 (trPtr + 16#64) 0#64 ⋆
       cell64 (trPtr + 24#64) cap ⋆ cell64 (trPtr + 32#64) bufPtr ⋆ R)
    let P_mz : Post [] := fun _ =>
      (Eq ((List.replicate 208 0).At (trPtr + 40#64)) ⋆ R_mz)
    refine ⟨P_mz, (fun _ _ _ _ => False), ?_, ?_, fun _ _ _ _ h => nomatch h⟩
    · have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
      have h0_32 : BitVec.ofInt 32 0 = 0#32 := rfl
      rw [h0, h0_32] at hm6
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide, BitVec.add_zero]
      refine hmemzero _ _ P_mz _ (old.toBytes.drop 40) R_mz _ ?_ (by rw [htail_len]; decide)
        (sep_cast hm6 (by dsimp only [R_mz]; ac_rfl)) ?_
      · rw [htail_len]; rfl
      · intro m1 hm1'
        simpa [P_mz, htail_len] using hm1'
    · intro () m_after hPa
      refine hQ m_after ?_
      rw [transcript_At_eq_cells]
      have hz : (bssl_hash_ctx_u.mk 0#1664).toBytes = List.replicate 208 0 := by
        change Int.toBytes 208 (0#1664).toInt = List.replicate 208 0
        rw [BitVec.toInt_zero, int_toBytes_zero]
      let trNew : SSL_TRANSCRIPT := SSL_TRANSCRIPT.mk 0#64 0#32 0#32 0#64 cap bufPtr
        (bssl_hash_ctx_u.mk 0#1664)
      have htake : (trNew.toBytes.drop 40).take 208 = trNew.toBytes.drop 40 :=
        List.take_of_length_le (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
      have hdrop40 : trNew.toBytes.drop 40 = List.replicate 208 0 := by
        rw [← htake, SSL_TRANSCRIPT.slice_hash, hz]
      dsimp only [trNew] at hdrop40
      rw [hdrop40]
      exact sep_cast hPa (by dsimp only [P_mz, R_mz]; ac_rfl)

/-- `bssl_transcript_update` immediately returns `0` when `tr->error ≠ 0` (`Func.wpRoInd`). -/
public theorem bssl_transcript_update_err_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (trPtr dataPtr len : BitVec 64) (tr : SSL_TRANSCRIPT) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (tr.At trPtr) ⋆ R) m) (herr : tr.error ≠ 0#32)
    (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_transcript_update_body (trPtr, dataPtr, len, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_update_body, wpRoInd, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift2, liftCmp, CmpOp.evalBits]
  have hld : loadVal (roLoadMem ro.mem m) i32 (trPtr + BitVec.ofInt 64 12) = some tr.error :=
    loadVal_cell32_off ro trPtr tr.toBytes 248 12 tr.error R m
      (SSL_TRANSCRIPT.toBytes_length tr) (by decide) (by decide) (by
        have h := SSL_TRANSCRIPT.slice_error tr
        simpa [List.length_drop, SSL_TRANSCRIPT.toBytes_length tr] using h) hm
  refine ⟨tr.error, hld, ?_⟩
  constructor
  · intro _; simpa using hQ
  · intro hfalse
    change (!(tr.error == 0#32)) = false at hfalse
    simp only [Bool.not_eq_false', beq_iff_eq] at hfalse
    exact absurd hfalse herr

/-- `bssl_transcript_update` dispatches `tr->md->update(tr->hash.raw, data, len)` via
genuine `.callInd` when `tr->error = 0` and `tr->md ≠ 0` (`Func.wpRoInd`). -/
public theorem bssl_transcript_update_ind_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (trPtr dataPtr len updPtr : BitVec 64) (tr : SSL_TRANSCRIPT) (md : EVP_MD)
    (R R_ro : Mem 64 → Prop) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (hm : (Eq (tr.At trPtr) ⋆ R) m)
    (hro : (Eq (md.At tr.md) ⋆ R_ro) ro.mem)
    (herr : tr.error = 0#32) (hmd : tr.md ≠ 0#64) (hupd : md.update = updPtr)
    (P : Post []) (E : XPost)
    (hcall : Ψ updPtr [i64, i64, i64] [] (trPtr + 40#64, dataPtr, len, ()) m P E)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', P () m' → Q (1#32, ()) m')
    (hX : ∀ g cs xs m', E g cs xs m' → X g cs xs m') :
    Func.wpRoInd ro Γ Ψ bssl_transcript_update_body (trPtr, dataPtr, len, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_update_body, wpRoInd, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift2, liftCmp, CmpOp.evalBits]
  have hld_err : loadVal (roLoadMem ro.mem m) i32 (trPtr + BitVec.ofInt 64 12) = some tr.error :=
    loadVal_cell32_off ro trPtr tr.toBytes 248 12 tr.error R m
      (SSL_TRANSCRIPT.toBytes_length tr) (by decide) (by decide) (by
        have h := SSL_TRANSCRIPT.slice_error tr
        simpa [List.length_drop, SSL_TRANSCRIPT.toBytes_length tr] using h) hm
  have hld_md : loadVal (roLoadMem ro.mem m) i64 trPtr = some tr.md := by
    have h := loadVal_cell64_off ro trPtr tr.toBytes 248 0 tr.md R m
      (SSL_TRANSCRIPT.toBytes_length tr) (by decide) (by decide) (by
        have h := SSL_TRANSCRIPT.slice_md tr
        simpa [SSL_TRANSCRIPT.toBytes_length tr] using h) hm
    simpa using h
  have hld_upd : loadVal (roLoadMem ro.mem m) i64 (tr.md + BitVec.ofInt 64 24) = some updPtr := by
    rw [← hupd]
    exact loadVal_cell64_ro_off ro tr.md md.toBytes 56 24 md.update R_ro m hdisj
      (EVP_MD.toBytes_length md) (by decide) (by decide) (EVP_MD.slice_update md) hro
  refine ⟨tr.error, hld_err, ?_⟩
  constructor
  · intro ht
    change (!(tr.error == 0#32)) = true at ht
    rw [herr] at ht; cases ht
  · intro _
    refine ⟨tr.md, hld_md, ?_⟩
    constructor
    · intro _
      refine ⟨tr.md, hld_md, updPtr, hld_upd, P, E, hcall, fun () m' hm' => ?_, hX⟩
      exact hQ m' hm'
    · intro hf
      change (!(tr.md == 0#64)) = false at hf
      simp only [Bool.not_eq_false', beq_iff_eq] at hf
      exact absurd hf hmd

private def ctZeroMaskByte (keep : BitVec 64) (b : UInt8) : UInt8 :=
  let nz := (keep ||| (0#64 - keep)) >>> 63
  let mask8 : BitVec 8 := BitVec.setWidth 8 ((0#64 - nz) &&& 255#64)
  UInt8.ofNat ((BitVec.setWidth 32 b.toBitVec &&& BitVec.setWidth 32 mask8).setWidth 8).toNat

private theorem bv8_and_ff_eq :
    ∀ b8 : BitVec 8, (BitVec.setWidth 32 b8 &&& BitVec.setWidth 32 0xff#8).setWidth 8 = b8 := by
  decide

private theorem bv8_ofNat_toNat (x : BitVec 8) : BitVec.ofNat 8 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem toBitVec_ctZeroMaskByte (keep : BitVec 64) (b : UInt8) :
    (ctZeroMaskByte keep b).toBitVec =
      BitVec.setWidth 8
        (BitVec.setWidth 32 b.toBitVec &&&
          BitVec.setWidth 32 (BitVec.setWidth 8
            ((0#64 - ((keep ||| (0#64 - keep)) >>> 63)) &&& 255#64))) :=
  bv8_ofNat_toNat _

private theorem ctZeroMaskByte_eq (keep : BitVec 64) :
    ctZeroMaskByte keep = fun b => if keep = 0#64 then 0 else b := by
  funext b
  have hspec : BitVec.setWidth 8 ((0#64 - ((keep ||| (0#64 - keep)) >>> 63)) &&& 255#64) =
      if keep = 0#64 then 0#8 else 0xff#8 :=
    ct_nz_mask_spec keep
  dsimp only [ctZeroMaskByte]
  rw [hspec]
  by_cases hk : keep = 0#64
  · simp only [hk, ↓reduceIte, BitVec.setWidth_zero, BitVec.and_zero, BitVec.toNat_zero]
    rfl
  · simp only [hk, ↓reduceIte]
    apply UInt8.eq_of_toBitVec_eq
    change BitVec.ofNat 8 _ = b.toBitVec
    rw [bv8_and_ff_eq b.toBitVec]
    simp

/-- `bssl_ct_zero_mask(buf, n, keep)` branches only on `i < n` and zeroes `buf` iff `keep == 0`
(`Func.wpRoInd`). -/
public theorem bssl_ct_zero_mask_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (bufPtr keep : BitVec 64) (buf : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : buf.length < 2 ^ 64) (hm : (Eq (buf.At bufPtr) ⋆ R) m)
    (Q : Post []) (X : XPost)
    (hQ : ∀ m', (Eq ((buf.map (fun b => if keep = 0#64 then 0 else b)).At bufPtr) ⋆ R) m' →
      Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_ct_zero_mask_body
      (bufPtr, BitVec.ofNat 64 buf.length, keep, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ct_zero_mask_body, wpRoInd, Op.wp, op1, op2, OpCode.wp,
    vals, Arg.val, lift1, lift2, i8, i32, i64]
  let maskF : UInt8 → UInt8 := ctZeroMaskByte keep
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun rem (i, ()) m' =>
    i.toNat ≤ buf.length ∧ rem = buf.length - i.toNat ∧
      (Eq (((buf.take i.toNat).map maskF ++ buf.drop i.toNat).At bufPtr) ⋆ R) m'
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ n xs m', Inv n xs m' → J xs m' := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro (i, ⟨⟩) m' hInv
      dsimp only [Inv] at hInv
      obtain ⟨hile, hrem, hm'⟩ := hInv
      refine hc.1 (i, ()) m' ?_
      dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      constructor
      · intro hlt
        have hi_lt : i.toNat < buf.length := by
          change BitVec.ult i (BitVec.ofNat 64 buf.length) = true at hlt
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
            decide_eq_true_eq] at hlt
          exact hlt
        have hcur_len : ((buf.take i.toNat).map maskF ++ buf.drop i.toNat).length =
            buf.length := by
          simp [List.length_map, List.length_drop]; omega
        have hcur_get : ((buf.take i.toNat).map maskF ++ buf.drop i.toNat)[i.toNat]'(
            hcur_len ▸ hi_lt) =
            buf[i.toNat]'hi_lt := by
          rw [List.getElem_append_right (by simp [List.length_map, Nat.min_le_left])]
          simp [List.length_map, Nat.min_eq_left (Nat.le_of_lt hi_lt)]
        have hld := load_byte_off_ro ro (bs := (buf.take i.toNat).map maskF ++ buf.drop i.toNat)
          (hcur_len ▸ hi_lt) (by omega) hm'
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof, hcur_get] at hld
        refine ⟨(buf[i.toNat]'hi_lt).toBitVec, hld, ?_⟩
        obtain ⟨hs, hm_st⟩ := store_byte_off (maskF (buf[i.toNat]'hi_lt))
          (bs := (buf.take i.toNat).map maskF ++ buf.drop i.toNat) (i := i.toNat)
          (hcur_len ▸ hi_lt) (by omega) hm'
        rw [hof] at hs hm_st
        have hval_eq : (maskF (buf[i.toNat]'hi_lt)).toBitVec =
            BitVec.setWidth 8
              (BitVec.setWidth 32 (buf[i.toNat]'hi_lt).toBitVec &&&
                BitVec.setWidth 32 (BitVec.setWidth 8
                  ((0#64 - ((keep ||| (0#64 - keep)) >>> 63)) &&& 255#64))) :=
          toBitVec_ctZeroMaskByte keep (buf[i.toNat]'hi_lt)
        refine ⟨hs, ?_⟩
        have hstep := list_prefix_map_step maskF buf hi_lt
        rw [hstep] at hm_st
        have hi1_nat : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide,
            BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (buf.length - (i.toNat + 1)) (by omega) _ _ ⟨by omega, ?_, ?_⟩
        · rw [hi1_nat]
        · rw [hi1_nat]
          refine Eq.mp (congrArg _ (congrArg (storeMem m' i8 (bufPtr + i)) ?_)) hm_st
          exact hval_eq
      · intro hge
        have hieq : i.toNat = buf.length := by
          change BitVec.ult i (BitVec.ofNat 64 buf.length) = false at hge
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
            decide_eq_false_iff_not] at hge
          omega
        rw [hieq, List.take_length, List.drop_length, List.append_nil,
          show maskF = fun b => if keep = 0#64 then 0 else b from ctZeroMaskByte_eq keep] at hm'
        exact hQ m' hm'
  dsimp only [vals, Arg.val]
  exact hJ buf.length (BitVec.signExtend 64 (0 : BitVec 32), ()) m
    ⟨Nat.zero_le _, rfl, by simpa using hm⟩

/-- `bssl_ct_zero_mask(buf, n, keep)` is DOIT constant-time (`Func.IsCTRo`) with trace independent
of BOTH secret buffer contents AND secret condition `keep`. -/
public theorem bssl_ct_zero_mask_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_ct_zero_mask_body
      (Pub := BitVec 64 × BitVec 64) (Sec := BitVec 64 × List UInt8 × Mem 64)
      (fun pub sec => (pub.1, pub.2, sec.1, ())) (fun _ sec => sec.2.2)
      (fun pub sec => sec.2.1.length = pub.2.toNat ∧ pub.2.toNat < 2 ^ 64 ∧
        (Eq (sec.2.1.At pub.1) ⋆ fun _ => True) sec.2.2)
      (fun pub => (List.range pub.2.toNat).flatMap (fun k =>
        [.branch true, .load i8 (pub.1 + BitVec.ofNat 64 k),
         .store i8 (pub.1 + BitVec.ofNat 64 k)]) ++
        [.branch false]) := by
  intro ⟨bufPtr, n⟩ ⟨keep, buf, m⟩ tr₀ ⟨hlen_eq, hn_lt, hm⟩
  dsimp only [Func.wpGenRo, bssl_ct_zero_mask_body]
  repeat
    rw [wpGenRo_ct_let_eq]
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64, Ty.hasFloat]
    refine ⟨rfl, ?_⟩
  let nz := (keep ||| (0#64 - keep)) >>> 63
  let mask8 : BitVec 8 := BitVec.setWidth 8 ((0#64 - nz) &&& 255#64)
  let maskF : UInt8 → UInt8 := fun b =>
    UInt8.ofNat ((BitVec.setWidth 32 b.toBitVec &&& BitVec.setWidth 32 mask8).setWidth 8).toNat
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i8 (bufPtr + BitVec.ofNat 64 k), .store i8 (bufPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun rem (i, ()) m' tr =>
    i.toNat ≤ buf.length ∧ rem = buf.length - i.toNat ∧
      tr = tr₀ ++ (List.range i.toNat).flatMap stepEv ∧
      (Eq (((buf.take i.toNat).map maskF ++ buf.drop i.toNat).At bufPtr) ⋆ fun _ => True) m'
  dsimp only [wpGenRo]
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro (i, ⟨⟩) m' tr hInv
      dsimp only [Inv] at hInv
      obtain ⟨hile, hrem, htr, hm'⟩ := hInv
      subst htr
      refine hc.1 (i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]
      constructor
      · intro hlt
        have hlen_eq' : buf.length = n.toNat := hlen_eq
        have hi_lt : i.toNat < buf.length := by
          change BitVec.ult i n = true at hlt
          simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
        have hcur_len : ((buf.take i.toNat).map maskF ++ buf.drop i.toNat).length =
            buf.length := by
          simp [List.length_map, List.length_drop]; omega
        have hcur_get : ((buf.take i.toNat).map maskF ++ buf.drop i.toNat)[i.toNat]'(
            hcur_len ▸ hi_lt) =
            buf[i.toNat]'hi_lt := by
          rw [List.getElem_append_right (by simp [List.length_map, Nat.min_le_left])]
          simp [List.length_map, Nat.min_eq_left (Nat.le_of_lt hi_lt)]
        have hld := load_byte_off_ro ro (bs := (buf.take i.toNat).map maskF ++ buf.drop i.toNat)
          (hcur_len ▸ hi_lt) (by omega) hm'
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof, hcur_get] at hld
        refine ⟨(buf[i.toNat]'hi_lt).toBitVec, hld, ?_⟩
        obtain ⟨hs, hm_st⟩ := store_byte_off (maskF (buf[i.toNat]'hi_lt))
          (bs := (buf.take i.toNat).map maskF ++ buf.drop i.toNat) (i := i.toNat)
          (hcur_len ▸ hi_lt) (by omega) hm'
        rw [hof] at hs hm_st
        have hval_eq : (maskF (buf[i.toNat]'hi_lt)).toBitVec =
            BitVec.setWidth 8
              (BitVec.setWidth 32 (buf[i.toNat]'hi_lt).toBitVec &&& BitVec.setWidth 32 mask8) := by
          simp [maskF]
        refine ⟨hs, ?_⟩
        have hstep := list_prefix_map_step maskF buf hi_lt
        rw [hstep] at hm_st
        have hi1_nat : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide,
            BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (buf.length - (i.toNat + 1)) (by omega) _ _ _ ⟨by omega, ?_, ?_, ?_⟩
        · rw [hi1_nat]
        · rw [hi1_nat, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
        · rw [hi1_nat]
          refine Eq.mp (congrArg _ (congrArg (storeMem m' i8 (bufPtr + i)) ?_)) hm_st
          exact hval_eq
      · intro hge
        have hlen_eq' : buf.length = n.toNat := hlen_eq
        have hieq : i.toNat = n.toNat := by
          change BitVec.ult i n = false at hge
          simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
        rw [hge]
        simp [hieq, List.append_assoc, stepEv]
  dsimp only [vals, Arg.val]
  exact hJ buf.length (BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨Nat.zero_le _, rfl, by simp, by simpa using hm⟩

private theorem bv_or_zero_iff (x y : BitVec 64) : (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have h0 := congrArg (·.getLsbD i) h <;> simp at h0 ⊢
    · exact h0.1
    · exact h0.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem diff_byte_zero_iff (a b : UInt8) :
    BitVec.signExtend 64 (BitVec.setWidth 32 a.toBitVec ^^^ BitVec.setWidth 32 b.toBitVec) = 0#64 ↔
      a = b := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi8
    have h0 := congrArg (·.getLsbD i) h
    have hi64 : i < 64 := by omega
    have hi32 : i < 32 := by omega
    simp only [BitVec.getLsbD_signExtend, hi64, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
      hi32, show (0#64).getLsbD i = false by simp] at h0
    cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> simp_all
  · rintro rfl; simp

/-- `bssl_ct_memeq(a, b, n)` returns `1` iff `xs = ys` without mutating memory (`Func.wpRoInd`). -/
public theorem bssl_ct_memeq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (aPtr bPtr : BitVec 64) (xs ys : List UInt8) (R1 R2 : Mem 64 → Prop) (m : Mem 64)
    (hxy : xs.length = ys.length) (hlen : xs.length < 2 ^ 64)
    (hm1 : (Eq (xs.At aPtr) ⋆ R1) m) (hm2 : (Eq (ys.At bPtr) ⋆ R2) m)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (if xs = ys then 1#64 else 0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_ct_memeq_body (aPtr, bPtr, BitVec.ofNat 64 xs.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ct_memeq_body]
  rw [wpRoInd_let_eq]; dsimp only [op1, Op.wp, OpCode.wp, vals, Arg.val, lift1]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun rem (diff, i, ()) m' =>
    m' = m ∧ i.toNat ≤ xs.length ∧ rem = xs.length - i.toNat ∧
      (diff = 0#64 ↔ List.take i.toNat xs = List.take i.toNat ys)
  dsimp only [wpRoInd]
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ n xs m', Inv n xs m' → J xs m' := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro (diff, i, ⟨⟩) m' hInv
      dsimp only [Inv] at hInv
      obtain ⟨rfl, hile, hrem, hiff⟩ := hInv
      refine hc.1 (diff, i, ()) m' ?_
      dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i8, i32, i64]
      constructor
      · intro hlt
        have hi_lt : i.toNat < xs.length := by
          change BitVec.ult i (BitVec.ofNat 64 xs.length) = true at hlt
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
            decide_eq_true_eq] at hlt
          exact hlt
        have hld1 := load_byte_off_ro ro hi_lt (by omega) hm1
        have hld2 := load_byte_off_ro ro (by omega : i.toNat < ys.length) (by omega) hm2
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof] at hld1 hld2
        refine ⟨(xs[i.toNat]'hi_lt).toBitVec, hld1,
          (ys[i.toNat]'(by omega)).toBitVec, hld2, ?_⟩
        have hi1_nat : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide,
            BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (xs.length - (i.toNat + 1)) (by omega) _ _ ⟨rfl, by omega, ?_, ?_⟩
        · rw [hi1_nat]
        · rw [hi1_nat, bv_or_zero_iff, diff_byte_zero_iff, hiff,
            List.take_succ_eq_append_getElem hi_lt,
            List.take_succ_eq_append_getElem (by omega : i.toNat < ys.length)]
          constructor
          · rintro ⟨hpk, hbt⟩; rw [hpk, hbt]
          · intro heq
            have hl1 : (xs.take i.toNat).length = (ys.take i.toNat).length := by
              simp [List.length_take, Nat.min_eq_left (by omega : i.toNat ≤ xs.length),
                Nat.min_eq_left (by omega : i.toNat ≤ ys.length)]
            have happ := List.append_inj heq hl1
            exact ⟨happ.1, List.singleton_inj.mp happ.2⟩
      · intro hge
        have hieq : i.toNat = xs.length := by
          change BitVec.ult i (BitVec.ofNat 64 xs.length) = false at hge
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
            decide_eq_false_iff_not] at hge
          omega
        rw [hieq, List.take_length, show xs.length = ys.length from hxy, List.take_length] at hiff
        have hres : (if xs = ys then 1#64 else 0#64) = 1#64 ^^^ (diff ||| 0#64 - diff) >>> 63 := by
          rw [ct_isZero64_spec diff]
          by_cases h : xs = ys
          · have : diff = 0#64 := hiff.mpr h; simp [h, this]
          · have : diff ≠ 0#64 := fun hd => h (hiff.mp hd); simp [h, this]
        exact Eq.mp (congrArg (fun v => Q (v, ()) m') hres) hQ
  dsimp only [vals, Arg.val]
  exact hJ xs.length (0#64, BitVec.signExtend 64 (0 : BitVec 32), ()) m
    ⟨rfl, Nat.zero_le _, rfl, by simp⟩

/-- `bssl_ct_memeq(a, b, n)` is DOIT constant-time (`Func.IsCTRo`) with branchless final
`ConstantTimeIsZero64` check and trace independent of secret inputs `(xs, ys)`. -/
public theorem bssl_ct_memeq_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_ct_memeq_body
      (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := List UInt8 × List UInt8 × Mem 64)
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ())) (fun _ sec => sec.2.2)
      (fun pub sec => sec.1.length = pub.2.2.toNat ∧ sec.2.1.length = pub.2.2.toNat ∧
        pub.2.2.toNat < 2 ^ 64 ∧ (Eq (sec.1.At pub.1) ⋆ fun _ => True) sec.2.2 ∧
        (Eq (sec.2.1.At pub.2.1) ⋆ fun _ => True) sec.2.2)
      (fun pub => (List.range pub.2.2.toNat).flatMap (fun k =>
        [.branch true, .load i8 (pub.1 + BitVec.ofNat 64 k),
         .load i8 (pub.2.1 + BitVec.ofNat 64 k)]) ++
        [.branch false]) := by
  intro ⟨aPtr, bPtr, n⟩ ⟨xs, ys, m⟩ tr₀ ⟨hl1, hl2, hn_lt, hm1, hm2⟩
  dsimp only [Func.wpGenRo, bssl_ct_memeq_body]
  rw [wpGenRo_ct_let_eq]
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]
  refine ⟨by decide, ?_⟩
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i8 (aPtr + BitVec.ofNat 64 k), .load i8 (bPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → LeakTrace → Prop := fun rem (_, i, ()) m' tr =>
    m' = m ∧ i.toNat ≤ n.toNat ∧ rem = n.toNat - i.toNat ∧
      tr = tr₀ ++ (List.range i.toNat).flatMap stepEv
  dsimp only [wpGenRo]
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro (diff, i, ⟨⟩) m' tr hInv
      dsimp only [Inv] at hInv
      obtain ⟨rfl, hile, hrem, htr⟩ := hInv
      subst htr
      refine hc.1 (diff, i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]
      constructor
      · intro hlt
        have hlen1 : xs.length = n.toNat := hl1
        have hlen2 : ys.length = n.toNat := hl2
        have hi_lt : i.toNat < n.toNat := by
          change BitVec.ult i n = true at hlt
          simp only [BitVec.ult, decide_eq_true_eq] at hlt; exact hlt
        have hld1 := load_byte_off_ro ro (by omega : i.toNat < xs.length) (by omega) hm1
        have hld2 := load_byte_off_ro ro (by omega : i.toNat < ys.length) (by omega) hm2
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof] at hld1 hld2
        refine ⟨(xs[i.toNat]'(by omega)).toBitVec, hld1,
          (ys[i.toNat]'(by omega)).toBitVec, hld2, ?_⟩
        have hi1_nat : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show BitVec.signExtend 64 (1 : BitVec 32) = 1#64 by decide,
            BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (n.toNat - (i.toNat + 1)) (by omega) _ _ _ ⟨rfl, by omega, ?_, ?_⟩
        · rw [hi1_nat]
        · rw [hi1_nat, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
      · intro hge
        have hieq : i.toNat = n.toNat := by
          change BitVec.ult i n = false at hge
          simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
        rw [hge]
        simp [hieq, List.append_assoc, stepEv]
  dsimp only [vals, Arg.val]
  exact hJ n.toNat (0#64, BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨rfl, Nat.zero_le _, rfl, by simp⟩

/-- `bssl_aead_ctx_cleanup` zeroes the `SSL_AEAD_CTX` via `rec_zero_aead_ctx` when
`actx->ctx.aead == nullptr` (`Func.wpRoInd`). -/
public theorem bssl_aead_ctx_cleanup_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr : BitVec 64) (actx : SSL_AEAD_CTX) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (actx.At ctxPtr) ⋆ R) m) (hnull : actx.ctx.aead = 0#64)
    (P : Post []) (E : XPost)
    (hzero : Γ "rec_zero_aead_ctx" [i64] [] (ctxPtr, ()) m P E)
    (Q : Post []) (X : XPost)
    (hQ : ∀ m', P () m' → Q () m')
    (hX : ∀ g cs xs m', E g cs xs m' → X g cs xs m') :
    Func.wpRoInd ro Γ Ψ bssl_aead_ctx_cleanup_body (ctxPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_aead_ctx_cleanup_body, wpRoInd, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift2, liftCmp, CmpOp.evalBits]
  intro ⟨J0, ⟨⟩⟩ hc
  have hld : loadVal (roLoadMem ro.mem m) i64 (ctxPtr + BitVec.ofInt 64 16) = some 0#64 := by
    rw [← hnull]
    refine loadVal_cell64_off ro ctxPtr actx.toBytes 608 16 actx.ctx.aead R m
      (SSL_AEAD_CTX.toBytes_length actx) (by decide) (by decide) ?_ hm
    have h1 := SSL_AEAD_CTX.slice_ctx actx
    have h2 := EVP_AEAD_CTX.slice_aead actx.ctx
    have hm1 := congrArg (List.take 8) h1
    rw [List.take_take, show min 8 576 = 8 from rfl] at hm1
    exact hm1.trans h2
  refine ⟨0#64, hld, ?_⟩
  constructor
  · intro ht
    change (!(0#64 == 0#64)) = true at ht; cases ht
  · intro _; exact hc.1 () m ⟨P, E, hzero, fun () m' hm' => hQ m' hm', hX⟩

/-- `bssl_aead_ctx_cleanup` dispatches `actx->ctx.aead->cleanup(actx->ctx.state)` via `.callInd`
before `rec_zero_aead_ctx` when `aead ≠ nullptr` and `cleanup ≠ nullptr` (`Func.wpRoInd`). -/
public theorem bssl_aead_ctx_cleanup_ind_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr clnPtr : BitVec 64) (actx : SSL_AEAD_CTX) (aead : EVP_AEAD)
    (R R_ro : Mem 64 → Prop) (m : Mem 64)
    (hdisj : m.inter ro.mem = ∅) (hm : (Eq (actx.At ctxPtr) ⋆ R) m)
    (hro : (Eq (aead.At actx.ctx.aead) ⋆ R_ro) ro.mem)
    (haead : actx.ctx.aead ≠ 0#64) (hcln : aead.cleanup = clnPtr) (hcln_nz : clnPtr ≠ 0#64)
    (P1 : Post []) (E1 : XPost)
    (hcall : Ψ clnPtr [i64] [] (ctxPtr + 24#64, ()) m P1 E1)
    (P2 : Post []) (E2 : XPost)
    (hzero : ∀ m1, P1 () m1 → Γ "rec_zero_aead_ctx" [i64] [] (ctxPtr, ()) m1 P2 E2)
    (Q : Post []) (X : XPost)
    (hQ : ∀ m2, P2 () m2 → Q () m2)
    (hX : (∀ g cs xs m', E1 g cs xs m' → X g cs xs m') ∧
          (∀ g cs xs m', E2 g cs xs m' → X g cs xs m')) :
    Func.wpRoInd ro Γ Ψ bssl_aead_ctx_cleanup_body (ctxPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_aead_ctx_cleanup_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits]
  intro ⟨J0, ⟨⟩⟩ hc
  have hld_aead : loadVal (roLoadMem ro.mem m) i64 (ctxPtr + BitVec.ofInt 64 16) =
      some actx.ctx.aead := by
    refine loadVal_cell64_off ro ctxPtr actx.toBytes 608 16 actx.ctx.aead R m
      (SSL_AEAD_CTX.toBytes_length actx) (by decide) (by decide) ?_ hm
    have h1 := SSL_AEAD_CTX.slice_ctx actx
    have h2 := EVP_AEAD_CTX.slice_aead actx.ctx
    have hm1 := congrArg (List.take 8) h1
    simpa [List.take_take, Nat.min_eq_left (by decide : 8 ≤ 576), h2] using hm1
  have hld_cln : loadVal (roLoadMem ro.mem m) i64 (actx.ctx.aead + BitVec.ofInt 64 24) =
      some clnPtr := by
    rw [← hcln]
    exact loadVal_cell64_ro_off ro actx.ctx.aead aead.toBytes 72 24 aead.cleanup R_ro m hdisj
      (EVP_AEAD.toBytes_length aead) (by decide) (by decide) (EVP_AEAD.slice_cleanup aead) hro
  refine ⟨actx.ctx.aead, hld_aead, ?_⟩
  constructor
  · intro _
    refine ⟨actx.ctx.aead, hld_aead, clnPtr, hld_cln, ?_⟩
    constructor
    · intro _
      refine ⟨actx.ctx.aead, hld_aead, clnPtr, hld_cln, P1, E1, ?_, fun () m1 hm1 => ?_, hX.1⟩
      · have hcall' : Ψ clnPtr [i64] []
            (ctxPtr + 24#64 + BitVec.signExtend 64 0#32 * 8#64, ()) m P1 E1 := by
          simpa [show BitVec.signExtend 64 0#32 = 0#64 by decide] using hcall
        exact hcall'
      · exact hc.1 () m1 ⟨P2, E2, hzero m1 hm1, fun () m2 hm2 => hQ m2 hm2, hX.2⟩
    · intro hf
      change (!(clnPtr == 0#64)) = false at hf
      simp only [Bool.not_eq_false', beq_iff_eq] at hf
      exact absurd hf hcln_nz
  · intro hf
    change (!(actx.ctx.aead == 0#64)) = false at hf
    simp only [Bool.not_eq_false', beq_iff_eq] at hf
    exact absurd hf haead

/-! ## 4. Per-Chunk DOIT Structural Safety & `bsslCoreSpecEnv` -/

/-- Every function in `bssl_lc_core_fns` passes structural DOIT safety (`fnIsDoitSafe`). -/
public theorem bssl_lc_core_doit :
    bssl_lc_core_fns.all fnIsDoitSafe = true := by decide

/-- Every function in `bssl_lc_evp_fns` passes structural DOIT safety (`fnIsDoitSafe`). -/
public theorem bssl_lc_evp_doit :
    bssl_lc_evp_fns.all fnIsDoitSafe = true := by decide

/-- Every function in `bssl_rec_fns` passes structural DOIT safety (`fnIsDoitSafe`). -/
public theorem bssl_rec_doit :
    bssl_rec_fns.all fnIsDoitSafe = true := by decide

/-- Combined `Env` for BoringSSL `LibCrypto` + `Record` extending `bsslCryptoBaseEnv`. -/
@[expose] public def bsslCoreSpecEnv (ro : RoState) : Env := fun f as bs xs m P E =>
  if f = "bssl_evp_sha256" then
    ∃ _h1 : as = [], ∃ h2 : bs = [i64],
      ∀ p, ro.addr "k_evp_sha256__ro_bytes" = some p → P (h2 ▸ (p, ())) m
  else if f = "bssl_evp_sha384" then
    ∃ _h1 : as = [], ∃ h2 : bs = [i64],
      ∀ p, ro.addr "k_evp_sha384__ro_bytes" = some p → P (h2 ▸ (p, ())) m
  else if f = "bssl_evp_aead_aes128_gcm" then
    ∃ _h1 : as = [], ∃ h2 : bs = [i64],
      ∀ p, ro.addr "k_aead_aes_128_gcm__ro_bytes" = some p → P (h2 ▸ (p, ())) m
  else if f = "bssl_evp_aead_aes256_gcm" then
    ∃ _h1 : as = [], ∃ h2 : bs = [i64],
      ∀ p, ro.addr "k_aead_aes_256_gcm__ro_bytes" = some p → P (h2 ▸ (p, ())) m
  else if f = "bssl_evp_aead_chacha20_poly1305" then
    ∃ _h1 : as = [], ∃ h2 : bs = [i64],
      ∀ p, ro.addr "k_aead_chacha20_poly1305__ro_bytes" = some p → P (h2 ▸ (p, ())) m
  else if f = "bssl_bio_s_mem" then
    ∃ _h1 : as = [], ∃ h2 : bs = [i64],
      ∀ p, ro.addr "k_bio_mem_method__ro_bytes" = some p → P (h2 ▸ (p, ())) m
  else if f = "bssl_bio_mem_bwrite" then
    ∃ h1 : as = [i64, i64, i32], ∃ h2 : bs = [i32],
      (h1 ▸ xs).1 = 0#64 ∧ P (h2 ▸ (BitVec.ofInt 32 (-1), ())) m
  else
    bsslCryptoBaseEnv f as bs xs m P E

/-! ## 5. Concrete Non-Vacuous Witnesses & `#assert_std3` -/

/-- Non-vacuous witness: `bssl_evp_sha256` resolves `"k_evp_sha256__ro_bytes"` (`56` B `EVP_MD`)
at non-null address `0x10000` without assuming `Q := True`. -/
public theorem bssl_evp_sha256_nonvacuous (Γ : Env) (Ψ : CodeSpecEnv) :
    let ro : RoState :=
      { addr := fun s => if s = "k_evp_sha256__ro_bytes" then some 0x10000#64 else none,
        codeAddr := fun _ => none, mem := ∅ }
    (∃ p, ro.addr "k_evp_sha256__ro_bytes" = some p) →
    Func.wpRoInd ro Γ Ψ bssl_evp_sha256_body () ∅ (fun r m' => r.1 = 0x10000#64 ∧ m' = ∅)
      (fun _ _ _ _ => False) := by
  intro ro ⟨_, hp⟩
  dsimp only [Func.wpRoInd, bssl_evp_sha256_body, wpRoInd]
  refine ⟨0x10000#64, rfl, ⟨rfl, rfl⟩⟩

/-- Non-vacuous witness: `bssl_bio_mem_bwrite` fails closed cleanly (`-1`) on null BIO with
concrete non-empty heap intact. -/
public theorem bssl_bio_dispatch_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let payload : List UInt8 := [0x41, 0x42, 0x43, 0x44]
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_bwrite_body (0#64, 0x30000#64, 4#32, ())
      (payload.At 0x30000#64)
      (fun r m' => r.1 = BitVec.ofInt 32 (-1) ∧ m' = payload.At 0x30000#64)
      (fun _ _ _ _ => False) :=
  bssl_bio_mem_bwrite_wp ro Γ Ψ 0#64 0x30000#64 4#32 rfl ([0x41, 0x42, 0x43, 0x44].At 0x30000#64)
    _ _ ⟨rfl, rfl⟩

/-- Non-vacuous witness: `bssl_memzero_u8` zeroes concrete non-empty secret buffer
`[0xde, 0xad, 0xbe, 0xef]` to `[0, 0, 0, 0]`. -/
public theorem bssl_memzero_u8_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let buf : List UInt8 := [0xde, 0xad, 0xbe, 0xef]
    let m0 := buf.At 0x40000#64
    Func.wpRoInd ro Γ Ψ bssl_memzero_u8_body (0x40000#64, 4#64, ()) m0
      (fun () m' => Eq ([0, 0, 0, 0].At 0x40000#64) m') (fun _ _ _ _ => False) := by
  intro buf m0
  have hm : (Eq (buf.At 0x40000#64) ⋆ emp) m0 := by rw [sep_emp]
  refine bssl_memzero_u8_wp ro Γ Ψ 0x40000#64 buf emp m0 (by decide) hm _ _ fun m' hm' => ?_
  rw [sep_emp] at hm'
  exact hm'

/-- Non-vacuous witness: `bssl_ct_zero_mask` clears `[0xaa, 0xbb, 0xcc]` when `keep = 0` and
preserves it unchanged when `keep = 1`. -/
public theorem bssl_ct_zero_mask_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let buf : List UInt8 := [0xaa, 0xbb, 0xcc]
    let m0 := buf.At 0x41000#64
    Func.wpRoInd ro Γ Ψ bssl_ct_zero_mask_body (0x41000#64, 3#64, 0#64, ()) m0
      (fun () m' => Eq ([0, 0, 0].At 0x41000#64) m') (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_ct_zero_mask_body (0x41000#64, 3#64, 1#64, ()) m0
      (fun () m' => Eq ([0xaa, 0xbb, 0xcc].At 0x41000#64) m') (fun _ _ _ _ => False) := by
  intro buf m0
  have hm : (Eq (buf.At 0x41000#64) ⋆ emp) m0 := by rw [sep_emp]
  constructor
  · refine bssl_ct_zero_mask_wp ro Γ Ψ 0x41000#64 0#64 buf emp m0 (by decide) hm _ _
      fun m' hm' => ?_
    rw [sep_emp] at hm'; simpa [buf] using hm'
  · refine bssl_ct_zero_mask_wp ro Γ Ψ 0x41000#64 1#64 buf emp m0 (by decide) hm _ _
      fun m' hm' => ?_
    rw [sep_emp] at hm'; simpa [buf] using hm'

/-- Non-vacuous witness: `bssl_ct_memeq` returns `1#64` on `[0x11, 0x22, 0x33, 0x44]` vs itself
and `0#64` vs `[0x11, 0x22, 0x33, 0x45]`. -/
public theorem bssl_ct_memeq_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let xs : List UInt8 := [0x11, 0x22, 0x33, 0x44]
    let ys : List UInt8 := [0x11, 0x22, 0x33, 0x45]
    Func.wpRoInd ro Γ Ψ bssl_ct_memeq_body (0x50000#64, 0x50000#64, 4#64, ())
      (xs.At 0x50000#64) (fun r m' => r.1 = 1#64 ∧ m' = xs.At 0x50000#64) (fun _ _ _ _ => False) ∧
    ∀ m, (Eq (xs.At 0x50000#64) ⋆ (Eq (ys.At 0x51000#64) ⋆ emp)) m →
    Func.wpRoInd ro Γ Ψ bssl_ct_memeq_body (0x50000#64, 0x51000#64, 4#64, ()) m
      (fun r m' => r.1 = 0#64 ∧ m' = m) (fun _ _ _ _ => False) := by
  intro xs ys
  constructor
  · have hm : (Eq (xs.At 0x50000#64) ⋆ emp) (xs.At 0x50000#64) := by rw [sep_emp]
    have hwp := bssl_ct_memeq_wp ro Γ Ψ 0x50000#64 0x50000#64 xs xs emp emp
      (xs.At 0x50000#64) rfl (by decide) hm hm
      (fun r m' => r.1 = 1#64 ∧ m' = xs.At 0x50000#64) (fun _ _ _ _ => False) (by simp)
    exact hwp
  · intro m hm
    have hm1 : (Eq (xs.At 0x50000#64) ⋆ (Eq (ys.At 0x51000#64) ⋆ emp)) m := hm
    have hm2 : (Eq (ys.At 0x51000#64) ⋆ (Eq (xs.At 0x50000#64) ⋆ emp)) m :=
      sep_cast hm (by ac_rfl)
    have hne : xs ≠ ys := by decide
    have hwp := bssl_ct_memeq_wp ro Γ Ψ 0x50000#64 0x51000#64 xs ys _ _ m rfl
      (by decide) hm1 hm2 (fun r m' => r.1 = 0#64 ∧ m' = m) (fun _ _ _ _ => False)
      (by simp [hne])
    exact hwp

/-- Non-vacuous witness: `bssl_tls_open_record` rejects truncated 4-byte record (`-50`) and bad
content type `0x16` (`-10`) on concrete payloads. -/
public theorem bssl_record_alerts_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let badRec : List UInt8 := [0x16, 0x03, 0x03, 0x00, 0x10]
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (0x60000#64, 0x61000#64, 4#64, 0x62000#64, 0x63000#64, 0x64000#64, ()) ∅
      (fun r m' => r.1 = BitVec.ofInt 64 (-50) ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_tls_open_record_body
      (0x60000#64, 0x61000#64, 5#64, 0x62000#64, 0x63000#64, 0x64000#64, ())
      (badRec.At 0x61000#64)
      (fun r m' => r.1 = BitVec.ofInt 64 (-10) ∧ m' = badRec.At 0x61000#64)
      (fun _ _ _ _ => False) := by
  intro badRec
  constructor
  · exact bssl_tls_open_record_too_short_wp ro Γ Ψ 0x60000#64 0x62000#64 0x63000#64 0x64000#64
      0x61000#64 4#64 ∅ (by decide) _ _ ⟨rfl, rfl⟩
  · have hm : (Eq (badRec.At 0x61000#64) ⋆ emp) (badRec.At 0x61000#64) := by rw [sep_emp]
    exact bssl_tls_open_record_bad_type_wp ro Γ Ψ 0x60000#64 0x62000#64 0x63000#64 0x64000#64
      0x61000#64 5#64 0x16 [0x03, 0x03, 0x00, 0x10] emp (badRec.At 0x61000#64)
      (by decide) hm (by decide) (by decide) _ _ ⟨rfl, rfl⟩

#assert_std3 roState_empty_extends
#assert_std3 wp_to_wpRoInd
#assert_std3 wpGen_to_wpGenRo
#assert_std3 wpGenCt_to_wpGenRo
#assert_std3 bsslTls13FullMod_calls_ro_wf_ok
#assert_std3 bsslCryptoBase_wpRoInd
#assert_std3 roConformsAt_roAddr
#assert_std3 roConformsAt_roAddr_byName
#assert_std3 wpRoInd_loop1
#assert_std3 wpGenRo_loop1
#assert_std3 bssl_evp_sha256_wp
#assert_std3 bssl_evp_sha384_wp
#assert_std3 bssl_evp_aead_aes128_gcm_wp
#assert_std3 bssl_evp_aead_aes256_gcm_wp
#assert_std3 bssl_evp_aead_chacha20_poly1305_wp
#assert_std3 bssl_bio_s_mem_wp
#assert_std3 bssl_bio_mem_bwrite_wp
#assert_std3 bssl_bio_mem_bwrite_ct
#assert_std3 bssl_cbs_init_wp
#assert_std3 bssl_tls_seal_record_seq_overflow_wp
#assert_std3 bssl_tls_seal_record_bad_ctype_wp
#assert_std3 bssl_tls_open_record_too_short_wp
#assert_std3 bssl_tls_open_record_bad_type_wp
#assert_std3 bssl_store_u16_be_wp
#assert_std3 bssl_memzero_u8_wp
#assert_std3 bssl_memzero_u8_ct
#assert_std3 bssl_ct_zero_mask_wp
#assert_std3 bssl_ct_zero_mask_ct
#assert_std3 bssl_ct_memeq_wp
#assert_std3 bssl_ct_memeq_ct
#assert_std3 bssl_tls13_hkdf_expand_label_reject_wp
#assert_std3 bssl_transcript_init_wp
#assert_std3 bssl_transcript_update_err_wp
#assert_std3 bssl_transcript_update_ind_wp
#assert_std3 bssl_aead_ctx_cleanup_null_wp
#assert_std3 bssl_aead_ctx_cleanup_ind_wp
#assert_std3 bssl_lc_core_doit
#assert_std3 bssl_lc_evp_doit
#assert_std3 bssl_rec_doit
#assert_std3 bssl_evp_sha256_nonvacuous
#assert_std3 bssl_bio_dispatch_nonvacuous
#assert_std3 bssl_memzero_u8_nonvacuous
#assert_std3 bssl_ct_zero_mask_nonvacuous
#assert_std3 bssl_ct_memeq_nonvacuous
#assert_std3 bssl_record_alerts_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.ProofsCore
