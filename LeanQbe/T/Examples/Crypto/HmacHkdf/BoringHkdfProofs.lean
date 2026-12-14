/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdf
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Functional `ModuleOk`, Closed `ObsSem.ct` `ModuleOkG`, & `wp_and_ct` (`BoringHkdfProofs`)

Proves end-to-end functional correctness and constant-time noninterference for the 20-function
upstream BoringSSL-fidelity module `bsslHmacHkdfMod`:
- `hkdfExtractBssl_wp`, `hkdfExtractBsslOutlen_wp`, `hkdfExpandBssl_wp` (permitting all
  `0 ≤ prk_len < maxMsgBytes`, including short `prk_len < 32`), and `bsslHmacHkdfMod_ok`.
- `hkdfExtractBssl_ct`, `hkdfExtractBsslOutlen_ct`, `hkdfExpandBssl_ct`, and
  `bsslHmacHkdfMod_ct_ok`.
- SmoothCT `Func.IsCT`, 2-run `noninterference`, and `wp_and_ct` product theorems.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Crypto.HmacHkdf

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC

/-! ## 1. Functional WP Specifications & Proofs -/

@[expose] public def hkdfExtractBsslSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_key, secret, secret_len, salt, salt_len, work, ()) m Q _ =>
    if salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        secret_len.toNat = secBs.length ∧ salt_len.toNat = saltBs.length ∧
        (region out_key 32 ⋆ Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆
          region work hmacWorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((hkdfExtractBssl secBs saltBs).At out_key) ⋆ Eq (secBs.At secret) ⋆
          Eq (saltBs.At salt) ⋆ Eq ((List.replicate hmacWorkBytes 0).At work) ⋆ R) m' →
          Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem hkdfExtractBssl_wp (Γ : Env)
    (hHmac : ∀ xs m Q X, hmacSha256Spec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, hkdfExtractBsslSpec xs m Q X → Func.wp Γ hkdfExtractBsslBody xs m Q X := by
  rintro ⟨out_key, secret, secret_len, salt, salt_len, work, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExtractBsslBody]
  refine stepCall Q (hHmac _ m Q X ?_) (fun ⟨r, ⟨⟩⟩ m' hm' => by rw [wp_ret]; exact hm')
  dsimp only [hmacSha256Spec, hkdfExtractBsslSpec, vals, Arg.val] at hspec ⊢
  by_cases hok : salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec ⊢
    rcases hspec with ⟨secBs, saltBs, R, hsecl, hsaltl, hm, hQ⟩
    exact ⟨saltBs, secBs, R, hsaltl, hsecl, by fperm hm, fun m' hm' => hQ m' (by fperm hm')⟩
  · rw [ite_eq_right hok] at hspec ⊢; exact hspec

@[expose] public def hkdfExtractBsslOutlenSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, out_len, secret, secret_len, salt, salt_len, ()) m Q _ =>
    if salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes then
      ∃ (secBs saltBs : List UInt8) (R : Mem 64 → Prop),
        secret_len.toNat = secBs.length ∧ salt_len.toNat = saltBs.length ∧
        (region out_ws hkdfExtractOutlenWsBytes ⋆
          (if out_len = 0#64 then emp else region out_len 8) ⋆
          Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆ R) m ∧
        ∀ m', (Eq ((hkdfExtractBssl secBs saltBs).At out_ws) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At (out_ws + 32#64)) ⋆
          (if out_len = 0#64 then emp else cell (t := i64) out_len 32#64) ⋆
          Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem hkdfExtractBsslOutlen_wp (Γ : Env)
    (hHmac : ∀ xs m Q X, hmacSha256Spec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, hkdfExtractBsslOutlenSpec xs m Q X →
      Func.wp Γ hkdfExtractBsslOutlenBody xs m Q X := by
  rintro ⟨out_ws, out_len, secret, secret_len, salt, salt_len, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExtractBsslOutlenBody, hkdfExtractBsslOutlenSpec] at hspec ⊢
  rw [wp_let_add_eq]; dsimp only [Arg.val, Prod.fst, Prod.snd]
  by_cases hok : salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨secBs, saltBs, R, hsecl, hsaltl, hm, hQ⟩
    have hsp : region out_ws hkdfExtractOutlenWsBytes =
        (region out_ws 32 ⋆ region (out_ws + 32#64) hmacWorkBytes) :=
      region_split (a := out_ws) (n1 := 32) (n2 := hmacWorkBytes) (by decide)
    rw [hsp] at hm
    let Rlen := (if out_len = 0#64 then emp else region out_len 8) ⋆ R
    refine stepCall (fun (r, ()) m1 => r = 1#64 ∧
        (Eq ((hkdfExtractBssl secBs saltBs).At out_ws) ⋆ Eq (saltBs.At salt) ⋆
          Eq (secBs.At secret) ⋆ Eq ((List.replicate hmacWorkBytes 0).At (out_ws + 32#64)) ⋆
          Rlen) m1)
      (hHmac _ m _ X (by
        dsimp only [hmacSha256Spec, vals, Arg.val]; rw [ite_eq_left hok]
        exact ⟨saltBs, secBs, Rlen, hsaltl, hsecl, by dsimp only [Rlen]; fperm hm,
          fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
    subst hr; dsimp only [Rlen] at hm1
    sym =>
      fsteps_nogrp
      · tactic =>
          have hc' : out_len ≠ 0#64 := hc
          simp only [hc', ↓reduceIte] at hm1 hQ
          have hmC := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
            (by fperm hm1 : (region out_len 8 ⋆ (Eq ((hkdfExtractBssl secBs saltBs).At out_ws) ⋆
              Eq ((List.replicate hmacWorkBytes 0).At (out_ws + 32#64)) ⋆
              Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆ R)) m1)
          rw [sep_ex_l] at hmC; obtain ⟨v0, hv0⟩ := hmC
          obtain ⟨hokS, hm2⟩ := store_cell (t := i64) 32#64 (by decide) hv0
          rw [wp_store, wp_ret]
          exact ⟨hokS, hQ _ (by dsimp only [Arg.val, i64]; fperm hm2)⟩
      · tactic =>
          have hc' : out_len = 0#64 := by simpa using hc
          subst hc'; simp only [↓reduceIte] at hm1 ⊢
          fperm hm1
  · rw [ite_eq_right hok] at hspec
    refine stepCall (fun (r, ()) m1 => r = 0#64 ∧ m1 = m)
      (hHmac _ m _ X (by
        dsimp only [hmacSha256Spec, vals, Arg.val]; rw [ite_eq_right hok]; exact ⟨rfl, rfl⟩))
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
    subst hr hm1; sym => fsteps

@[expose] public def hkdfExpandBsslSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, okm_len, prk, prk_len, info, info_len, ()) m Q _ =>
    if hkdfExpandBsslValid okm_len prk_len info_len then
      ∃ (pbs ibs : List UInt8) (R : Mem 64 → Prop),
        prk_len.toNat = pbs.length ∧ info_len.toNat = ibs.length ∧
        (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m ∧
        ∀ m', (Eq ((hkdfExpand pbs ibs okm_len.toNat).At out_ws) ⋆
          Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + okm_len)) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem hkdfExpandBsslBody_eq_core {V : Ty → Type} {L : List Ty → Type}
    (out_ws okm_len prk prk_len info info_len : V i64) :
    hkdfExpandBsslBody V L (out_ws, okm_len, prk, prk_len, info, info_len, ()) =
      tqbe { %bad_okm:b = cugtl %okm_len, 8160
        jnz %bad_okm, { ret 0 }, {
          %big_prk:b = cugel %prk_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
          jnz %big_prk, { ret 0 }, {
            %big_info:b = cugel %info_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
            jnz %big_info, { ret 0 },
            { ⟨hkdfExpandCoreExpr out_ws okm_len prk prk_len info info_len⟩ } } } } := rfl

public theorem hkdfExpandBssl_wp (Γ : Env)
    (hInitK : ∀ xs m Q X, sha256InitKSpec xs m Q X → Γ "sha256_init_k" [i64] [] xs m Q X)
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    (hNormK : ∀ xs m Q X, hmacNormKeySpec xs m Q X →
      Γ "hmac_norm_key" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hXor : ∀ xs m Q X, hmacXorPad64Spec xs m Q X →
      Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X)
    (hUpd : ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFin : ∀ xs m Q X, sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X)
    (hOuter : ∀ xs m Q X, hmacOuterHashSpec xs m Q X →
      Γ "hmac_outer_hash" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hCopy : ∀ xs m Q X, hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, hkdfExpandBsslSpec xs m Q X → Func.wp Γ hkdfExpandBsslBody xs m Q X := by
  rintro ⟨out_ws, okm_len, prk, prk_len, info, info_len, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExpandBsslSpec] at hspec ⊢
  rw [hkdfExpandBsslBody_eq_core,
      show BitVec.ofNat 64 maxMsgBytes = 0x1000000000000000#64 from rfl]
  generalize hcore : hkdfExpandCoreExpr (V := Val) (L := Cont)
    out_ws okm_len prk prk_len info info_len = core
  by_cases hv : hkdfExpandBsslValid okm_len prk_len info_len
  · rw [ite_eq_left hv] at hspec
    rcases hspec with ⟨pbs, ibs, R, hplen, hilen, hm, hQ⟩
    rcases hv with ⟨h1, h3, h4⟩
    have h1' : okm_len.toNat ≤ 8160 := h1
    have h3' : prk_len.toNat < 1152921504606846976 := h3
    have h4' : info_len.toNat < 1152921504606846976 := h4
    sym =>
      fsteps_nogrp
      tactic =>
        subst hcore
        exact hkdfExpandCore_wp Γ hInitK hInitIv hNormK hXor hUpd hFin hOuter hCopy hZero
          h1 h3 h4 hplen hilen hm hQ
  · rw [ite_eq_right hv] at hspec
    have hnv : ¬ (okm_len.toNat ≤ 8160 ∧
        prk_len.toNat < 1152921504606846976 ∧ info_len.toNat < 1152921504606846976) := hv
    sym => fsteps_nogrp

/-- Functional `Env` extending `hmacHkdfEnv` with the 3 BoringSSL HKDF specs. -/
@[expose] public def bsslHmacHkdfEnv (f : Sym) (as bs : List Ty) : Spec as bs :=
  if f == "hkdf_extract_sha256_bssl" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExtractBsslSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "hkdf_extract_sha256_bssl_outlen" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExtractBsslOutlenSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "hkdf_expand_sha256_bssl" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExpandBsslSpec
    | _, _ => fun _ _ _ _ => False
  else hmacHkdfEnv f as bs

public theorem bsslHmacHkdfMod_ok : ModuleOk bsslHmacHkdfEnv bsslHmacHkdfMod :=
  Module.moduleOk_of_checkAcyclic bsslHmacHkdfMod_acyclic bsslHmacHkdfMod_fn_wf
    (fun _ h xs m Q X hc => by
      simp only [bsslHmacHkdfMod, bsslHmacHkdfFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha256InitK_wp bsslHmacHkdfEnv xs m Q X hc
      · exact sha256InitIv_wp bsslHmacHkdfEnv xs m Q X hc
      · exact sha256StoreBe_wp bsslHmacHkdfEnv xs m Q X hc
      · exact ctEq32_wp bsslHmacHkdfEnv xs m Q X hc
      · exact hmacMemzero_wp bsslHmacHkdfEnv xs m Q X hc
      · exact hmacCopyBytes_wp bsslHmacHkdfEnv xs m Q X hc
      · exact hmacXorPad64_wp bsslHmacHkdfEnv xs m Q X hc
      · exact sha256CompressW_wp bsslHmacHkdfEnv xs m Q X hc
      · exact sha256CompressBlocks_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxUpdate_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxFinal_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256HashK_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256Hash_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacNormKey_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacOuterHash_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha256_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha256Verify_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExtractBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExtractBsslOutlen_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExpandBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc)

/-! ## 2. Closed `ObsSem.ct` Constant-Time Proofs & `ModuleOkG` (Zero String-Matcher Split) -/

mutual
private theorem wpGen_env_agree_of_callsOk {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ Γ' : WpEnvG W} {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Q : PostG W rs} {X : XPostG W}
    {G : Ctx Val (fun _ => Unit)} {D : Ctx (ContG W) (fun _ => Unit)}
    {e₁ : Expr Val (ContG W) rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) (hcalls : e₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m w P E, Γ.call f as bs xs m w P E → Γ'.call f as bs xs m w P E) :
    ∀ m w, wpGen S Γ Q X e₁ m w → wpGen S Γ' Q X e₁ m w := by
  cases hwf with
  | let_ _ hk =>
    intro m w h; simp only [wpGen, Op.wp] at h ⊢
    exact OpCode.wp_mono _ _ (fun r hr => hS.let_mono _ _ w _ _
      (fun w' => wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls hΓ m w') hr) h
  | roAddr _ _ | fnAddr _ _ | callInd _ _ _ => intro _ _ h; exact h
  | load _ _ hk =>
    intro m w ⟨v, hv, h⟩
    exact ⟨v, hv, hS.load_mono _ _ w _ _
      (fun w' => wpGen_env_agree_of_callsOk hS (hk v ()) hcalls hΓ m w') h⟩
  | store _ _ hk =>
    intro m w ⟨hok, h⟩
    exact ⟨hok, hS.store_mono _ _ w _ _
      (fun w' => wpGen_env_agree_of_callsOk hS hk hcalls hΓ _ w') h⟩
  | call f _ hk =>
    intro m w h
    refine hS.call_mono f w _ _ (fun w' ⟨P, E, hG, hP, hE⟩ => ?_) h
    exact ⟨P, E, hΓ f _ _ hcalls.1 _ m w' P E hG,
      fun r m' w'' hr =>
        wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls.2 hΓ m' w'' (hP r m' w'' hr), hE⟩
  | callTable tbl _ _ hk =>
    intro m w ⟨f, hget, h⟩
    refine ⟨f, hget, hS.callTable_mono tbl _ f w _ _ (fun w' ⟨P, E, hG, hP, hE⟩ => ?_) h⟩
    exact ⟨P, E, hΓ f _ _ (hcalls.1 f (List.mem_of_getElem? hget)) _ m w' P E hG,
      fun r m' w'' hr =>
        wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls.2 hΓ m' w'' (hP r m' w'' hr), hE⟩
  | @stackalloc _ _ size align ts _ _ k₁ _ hbody hk =>
    intro m w ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen m_all hm => hS.stackalloc_mono size align p w _ _
      (fun w' hb done hdone => ?_) (h p bs hal hlen m_all hm)⟩
    have hdone0 : ∀ res m_out w'',
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen S Γ Q X (k₁ res) m' w'') → done res m_out w'' :=
      fun res m_out w'' ⟨m', hm', hkr⟩ => hdone res m_out w'' ⟨m', hm',
        wpGen_env_agree_of_callsOk hS (hk res (Tup.units _)) hcalls.2 hΓ m' w'' hkr⟩
    exact wpGen_env_agree_of_callsOk hS (hbody p () done ()) hcalls.1 hΓ m_all w' (hb done hdone0)
  | jnz _ ht he =>
    intro m w h
    exact hS.jnz_mono _ w _ _ (fun w' ⟨h1, h0⟩ =>
      ⟨fun hc => wpGen_env_agree_of_callsOk hS ht hcalls.1 hΓ m w' (h1 hc),
       fun hc => wpGen_env_agree_of_callsOk hS he hcalls.2 hΓ m w' (h0 hc)⟩) h
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ h; exact h
  | group hb hk =>
    intro m w h Js hc
    exact wpGen_env_agree_of_callsOk hS (hk Js (Tup.units _)) hcalls.2 hΓ m w
      (h Js (closedG_env_agree_of_callsOk hS (hb Js (Tup.units _)) hcalls.1 hΓ hc))

private theorem closedG_env_agree_of_callsOk {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ Γ' : WpEnvG W} {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Q : PostG W rs} {X : XPostG W}
    {G : Ctx Val (fun _ => Unit)} {D : Ctx (ContG W) (fun _ => Unit)}
    {sig : List (List Ty)} {bs₁ : Blocks Val (ContG W) rs sig}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
    (hwfb : WfB G D bs₁ bs₂) (hcalls : bs₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m w P E, Γ.call f as bs xs m w P E → Γ'.call f as bs xs m w P E)
    {Js : Tup (ContG W) sig} (hc : ClosedG S Γ' Q X bs₁ Js) :
    ClosedG S Γ Q X bs₁ Js := by
  cases hwfb with
  | nil => trivial
  | cons hbh hbs =>
    exact ⟨fun xs m w hwp =>
        hc.1 xs m w (wpGen_env_agree_of_callsOk hS (hbh xs (Tup.units _)) hcalls.1 hΓ m w hwp),
      closedG_env_agree_of_callsOk hS hbs hcalls.2 hΓ hc.2⟩
end

private def base17Sigs : List SigEntry :=
  [sha256InitKFn, sha256InitIvFn, sha256StoreBeFn, ctEq32Fn, hmacMemzeroFn,
   hmacCopyBytesFn, hmacXorPad64Fn, sha256CompressWFn, sha256CompressBlocksFn,
   sha256CtxUpdateFn, sha256CtxFinalFn, sha256HashKFn, sha256HashFn, hmacNormKeyFn,
   hmacOuterHashFn, hmacSha256Fn, hmacSha256VerifyFn].map Fn.sig

private theorem bsslCtEnv_agree_base17 :
    ∀ f as bs, (f, as, bs) ∈ base17Sigs →
      ∀ xs m tr P E, hmacHkdfCtEnv.call f as bs xs m tr P E →
        bsslHmacHkdfCtEnv.call f as bs xs m tr P E := by
  intro f as bs hmem
  dsimp only [base17Sigs, List.map] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; intro _ _ _ _ _ hx;
     exact hx)

private theorem lift_ct_base17 {as rs : List Ty} {fnBody : Func as rs}
    (hwf : Func.Wf fnBody) (hcalls : (fnBody (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).checkCallsOk base17Sigs [] = true) :
    ∀ xs m tr Q X, Func.wpGen ObsSem.ct hmacHkdfCtEnv fnBody xs m tr Q X →
      Func.wpGen ObsSem.ct bsslHmacHkdfCtEnv fnBody xs m tr Q X :=
  fun xs m tr _ _ h => wpGen_env_agree_of_callsOk ObsSem.ct_mono
    (hwf Val (fun _ => Unit) (ContG LeakTrace) (fun _ => Unit) xs (Tup.units as))
    (Expr.callsOk_of_checkCallsOk _ hcalls) bsslCtEnv_agree_base17 m tr h

private theorem hkdfExtractBssl_ct :
    ∀ xs m tr Q X, hkdfExtractBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct bsslHmacHkdfCtEnv hkdfExtractBsslBody xs m tr Q X := by
  rintro ⟨out_key, secret, secret_len, salt, salt_len, work, ⟨⟩⟩ m tr Q X hpre
  refine lift_ct_base17 (fnBody := hkdfExtractBsslBody) hkdfExtractBssl_wf rfl _ m tr Q X ?_
  dsimp only [Func.wpGen, hkdfExtractBsslBody]
  refine wpGen_ct_call_has (fun r m1 tr1 => Q r m1 tr1) ?_
    (fun ⟨r, ⟨⟩⟩ m1 tr1 h => by t_ct_unfold; exact h)
  rw [show hmacHkdfCtEnv.call "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] =
        hmacSha256CtSpec from rfl]
  dsimp only [hmacSha256CtSpec, hkdfExtractBsslCtSpec, ctSpecCond1, hkdfExtractBsslLeak,
    vals, Arg.val] at hpre ⊢
  by_cases hok : salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre ⊢; rcases hpre with ⟨R, hm, hQ⟩
    exact ⟨R, by fperm hm, fun m' hm' => by
      simpa only [List.append_assoc] using hQ m' (by fperm hm')⟩
  · rw [ite_eq_right hok] at hpre ⊢; simpa only [List.append_assoc] using hpre

private theorem hkdfExtractBsslOutlen_ct :
    ∀ xs m tr Q X, hkdfExtractBsslOutlenCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct bsslHmacHkdfCtEnv hkdfExtractBsslOutlenBody xs m tr Q X := by
  rintro ⟨out_ws, out_len, secret, secret_len, salt, salt_len, ⟨⟩⟩ m tr Q X hpre
  refine lift_ct_base17 (fnBody := hkdfExtractBsslOutlenBody)
    hkdfExtractBsslOutlen_wf rfl _ m tr Q X ?_
  dsimp only [Func.wpGen, hkdfExtractBsslOutlenBody, hkdfExtractBsslOutlenCtSpec, ctSpecCond1]
    at hpre ⊢
  t_ct_unfold
  by_cases hok : salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    have hsp : region out_ws hkdfExtractOutlenWsBytes =
        (region out_ws 32 ⋆ region (out_ws + 32#64) hmacWorkBytes) :=
      region_split (a := out_ws) (n1 := 32) (n2 := hmacWorkBytes) (by decide)
    have hm0 := hm; rw [hsp] at hm0
    let Rlen := (if out_len = 0#64 then emp else region out_len 8) ⋆ R
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧
        (region out_ws 32 ⋆ region salt salt_len.toNat ⋆ region secret secret_len.toNat ⋆
          region (out_ws + 32#64) hmacWorkBytes ⋆ Rlen) m1 ∧
        tr1 = (tr ++ [.call "hmac_sha256"]) ++
          hmacSha256Leak out_ws salt salt_len secret secret_len (out_ws + 32#64))
      (by rw [show hmacHkdfCtEnv.call "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] =
            hmacSha256CtSpec from rfl]
          dsimp only [hmacSha256CtSpec, ctSpecCond1, vals, Arg.val]
          rw [ite_eq_left hok]
          exact ⟨Rlen, by dsimp only [Rlen]; fperm hm0, fun _ h => ⟨rfl, h, rfl⟩⟩) ?_
    rintro _ m1 _ ⟨rfl, hm1, rfl⟩; dsimp only [Rlen] at hm1
    t_ct_unfold; dsimp only [CmpOp.evalBits]
    rw [show decide (1#64 = 1#64) = true from rfl]
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    by_cases hnull : out_len = 0#64
    · subst hnull
      simp only [↓reduceIte, decide_eq_false (by decide : ¬ (0#64 ≠ 0#64))] at hm1 hQ ⊢
      refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      have hm1M : ((region out_ws 32 ⋆ region (out_ws + 32#64) hmacWorkBytes) ⋆
          emp ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆ R) m1 := by fperm hm1
      rw [← hsp] at hm1M
      simpa [hkdfExtractBsslOutlenLeak, hok, List.append_assoc, BitVec.ofNat_eq_ofNat]
        using hQ m1 hm1M
    · simp only [hnull, ↓reduceIte, decide_eq_true (show out_len ≠ 0#64 from hnull)] at hm1 hQ ⊢
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      have hst := store_region_u64 32#64 (a := out_len) (len := 8) (off := 0) (by decide)
        (by decide) (by fperm hm1 : (region out_len 8 ⋆ (region out_ws 32 ⋆
          region (out_ws + 32#64) hmacWorkBytes ⋆ region secret secret_len.toNat ⋆
          region salt salt_len.toNat ⋆ R)) m1)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst
      refine ⟨hst.1, ?_⟩
      have hm2M : ((region out_ws 32 ⋆ region (out_ws + 32#64) hmacWorkBytes) ⋆
          region out_len 8 ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆ R)
          (storeMem m1 i64 out_len 32#64) := by fperm hst.2
      rw [← hsp] at hm2M
      simpa [hkdfExtractBsslOutlenLeak, hok, hnull, List.append_assoc, BitVec.ofNat_eq_ofNat]
        using hQ _ hm2M
  · rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ m1 = m ∧
        tr1 = (tr ++ [.call "hmac_sha256"]) ++
          hmacSha256Leak out_ws salt salt_len secret secret_len (out_ws + 32#64))
      (by rw [show hmacHkdfCtEnv.call "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] =
            hmacSha256CtSpec from rfl]
          dsimp only [hmacSha256CtSpec, ctSpecCond1, vals, Arg.val]
          rw [ite_eq_right hok]; exact ⟨rfl, rfl, by simp only [List.append_assoc]⟩) ?_
    rintro _ m1 _ ⟨rfl, rfl, rfl⟩; t_ct_unfold; dsimp only [CmpOp.evalBits]
    rw [show decide (0#64 = 1#64) = false from rfl]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    simpa [hkdfExtractBsslOutlenLeak, hok, List.append_assoc, BitVec.ofNat_eq_ofNat] using hpre

private theorem hkdfExpandBssl_ct :
    ∀ xs m tr Q X, hkdfExpandBsslCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct bsslHmacHkdfCtEnv hkdfExpandBsslBody xs m tr Q X := by
  rintro ⟨out_ws, okm_len, prk, prk_len, info, info_len, ⟨⟩⟩ m tr Q X hpre
  refine lift_ct_base17 (fnBody := hkdfExpandBsslBody) hkdfExpandBssl_wf rfl _ m tr Q X ?_
  dsimp only [Func.wpGen, hkdfExpandBsslCtSpec, ctSpecCond1] at hpre ⊢
  rw [hkdfExpandBsslBody_eq_core]
  generalize hcore : hkdfExpandCoreExpr (V := Val) (L := ContG LeakTrace)
    out_ws okm_len prk prk_len info info_len = core
  t_ct_unfold; dsimp only [CmpOp.evalBits]
  change ((8160#64).ult okm_len = true → _) ∧ ((8160#64).ult okm_len = false → _)
  by_cases h1 : (8160#64).ult okm_len = true
  · rw [h1]; have hnv : ¬ hkdfExpandBsslValid okm_len prk_len info_len := fun hv => by
      have : 8160 < okm_len.toNat := by simpa [BitVec.ult] using h1
      dsimp [hkdfExpandBsslValid, hkdfMaxOkmBytes] at hv; omega
    rw [ite_eq_right hnv] at hpre
    exact ⟨fun _ => by simpa [hkdfExpandBsslLeak, h1] using hpre, fun h => Bool.noConfusion h⟩
  · have h1F : (8160#64).ult okm_len = false := Bool.eq_false_iff.mpr h1
    have hLMax : okm_len.toNat ≤ hkdfMaxOkmBytes := by
      have : ¬ 8160 < okm_len.toNat := by simpa [BitVec.ult] using h1
      dsimp [hkdfMaxOkmBytes]; omega
    rw [h1F]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hup := bv64_ule_maxMsg prk_len
    refine ⟨fun h3 => ?_, fun h3F => ?_⟩
    · have hnp := hup.1.mp h3
      rw [ite_eq_right (fun hv => hnp hv.2.1)] at hpre
      simpa [hkdfExpandBsslLeak, h1F, h3, List.append_assoc] using hpre
    · have hpok := hup.2.mp h3F; rw [h3F]; have hui := bv64_ule_maxMsg info_len
      refine ⟨fun h4 => ?_, fun h4F => ?_⟩
      · have hni := hui.1.mp h4
        rw [ite_eq_right (fun hv => hni hv.2.2)] at hpre
        simpa [hkdfExpandBsslLeak, h1F, h3F, h4, List.append_assoc] using hpre
      · have hiok := hui.2.mp h4F; rw [h4F]
        have hvOk : hkdfExpandBsslValid okm_len prk_len info_len := ⟨hLMax, hpok, hiok⟩
        rw [ite_eq_left hvOk] at hpre; rcases hpre with ⟨R, hm, hQ⟩
        subst hcore
        refine hkdfExpandCore_ct hLMax hm fun m' hm' => ?_
        by_cases hz : okm_len = 0#64 <;>
          simpa [hkdfExpandBsslLeak, h1F, h3F, h4F, hz, List.append_assoc,
            BitVec.ofNat_eq_ofNat] using hQ m' hm'

public theorem bsslHmacHkdfMod_ct_ok : ModuleOkG ObsSem.ct bsslHmacHkdfCtEnv bsslHmacHkdfMod :=
  moduleOkG_of_checkAcyclic bsslHmacHkdfMod_acyclic bsslHmacHkdfMod_fn_wf
    (fun _ h xs m tr Q X hc => by
      simp only [bsslHmacHkdfMod, bsslHmacHkdfFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha256InitK_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact sha256InitIv_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact sha256StoreBe_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact ctEq32_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact hmacMemzero_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact hmacCopyBytes_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact hmacXorPad64_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact sha256CompressW_ct bsslHmacHkdfCtEnv xs m tr Q X hc
      · exact lift_ct_base17 sha256CompressBlocks_wf rfl xs m tr Q X
          (sha256CompressBlocks_ct xs m tr Q X hc)
      · exact lift_ct_base17 sha256CtxUpdate_wf rfl xs m tr Q X
          (sha256CtxUpdate_ct xs m tr Q X hc)
      · exact lift_ct_base17 sha256CtxFinal_wf rfl xs m tr Q X
          (sha256CtxFinal_ct xs m tr Q X hc)
      · exact lift_ct_base17 sha256HashK_wf rfl xs m tr Q X
          (sha256HashK_ct xs m tr Q X hc)
      · exact lift_ct_base17 sha256Hash_wf rfl xs m tr Q X
          (sha256Hash_ct xs m tr Q X hc)
      · exact lift_ct_base17 hmacNormKey_wf rfl xs m tr Q X
          (hmacNormKey_ct xs m tr Q X hc)
      · exact lift_ct_base17 hmacOuterHash_wf rfl xs m tr Q X
          (hmacOuterHash_ct xs m tr Q X hc)
      · exact lift_ct_base17 hmacSha256_wf rfl xs m tr Q X
          (hmacSha256_ct xs m tr Q X hc)
      · exact lift_ct_base17 hmacSha256Verify_wf rfl xs m tr Q X
          (hmacSha256Verify_ct xs m tr Q X hc)
      · exact hkdfExtractBssl_ct xs m tr Q X hc
      · exact hkdfExtractBsslOutlen_ct xs m tr Q X hc
      · exact hkdfExpandBssl_ct xs m tr Q X hc)

/-! ## 3. SmoothCT `Func.IsCT`, 2-Run Noninterference, & Product `wp_and_ct` -/

private theorem hkdfExtractBssl_isCT : Func.IsCT bsslHmacHkdfCtEnv hkdfExtractBsslBody
    (fun (out_key, secret, secret_len, salt, salt_len, work)
      (_ : Mem 64 × (Mem 64 → Prop)) => (out_key, secret, secret_len, salt, salt_len, work, ()))
    (fun _ (m, _) => m)
    (fun (out_key, secret, secret_len, salt, salt_len, work) (m, R) =>
      salt_len.toNat < maxMsgBytes ∧ secret_len.toNat < maxMsgBytes ∧
      (region out_key 32 ⋆ region secret secret_len.toNat ⋆ region salt salt_len.toNat ⋆
        region work hmacWorkBytes ⋆ R) m)
    (fun (out_key, secret, secret_len, salt, salt_len, work) =>
      hkdfExtractBsslLeak out_key secret secret_len salt salt_len work) :=
  fun (out_key, secret, secret_len, salt, salt_len, work) (m, R) tr₀ ⟨hs, hsec, hm⟩ =>
    hkdfExtractBssl_ct (out_key, secret, secret_len, salt, salt_len, work, ()) m tr₀ _ _
      (by dsimp [hkdfExtractBsslCtSpec, ctSpecCond1]; rw [ite_eq_left ⟨hs, hsec⟩]
          exact ⟨R, hm, fun _ _ => rfl⟩)

private theorem hkdfExpandBssl_isCT : Func.IsCT bsslHmacHkdfCtEnv hkdfExpandBsslBody
    (fun (out_ws, okm_len, prk, prk_len, info, info_len) (_ : Mem 64 × (Mem 64 → Prop)) =>
      (out_ws, okm_len, prk, prk_len, info, info_len, ()))
    (fun _ (m, _) => m)
    (fun (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) =>
      hkdfExpandBsslValid okm_len prk_len info_len ∧
      (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
        region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) m)
    (fun (out_ws, okm_len, prk, prk_len, info, info_len) =>
      hkdfExpandBsslLeak out_ws okm_len prk prk_len info info_len) :=
  fun (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) tr₀ ⟨hv, hm⟩ =>
    hkdfExpandBssl_ct (out_ws, okm_len, prk, prk_len, info, info_len, ()) m tr₀ _ _
      (by dsimp [hkdfExpandBsslCtSpec, ctSpecCond1]; rw [ite_eq_left hv]
          exact ⟨R, hm, fun _ _ => rfl⟩)

public theorem hkdfExtractBssl_wp_and_ct
    {out_key secret secret_len salt salt_len work : BitVec 64}
    {secBs saltBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hsecl : secret_len.toNat = secBs.length) (hsaltl : salt_len.toNat = saltBs.length)
    (hsok : salt_len.toNat < maxMsgBytes) (hsecok : secret_len.toNat < maxMsgBytes)
    (hm : (region out_key 32 ⋆ Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆
      region work hmacWorkBytes ⋆ R) m) :
    hkdfExtractBsslBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv bsslHmacHkdfEnv).Prod bsslHmacHkdfCtEnv)
      (out_key, secret, secret_len, salt, salt_len, work, ()) m ((), tr₀)
      (fun r m' w =>
        (r = (1#64, ()) ∧ (Eq ((hkdfExtractBssl secBs saltBs).At out_key) ⋆
          Eq (secBs.At secret) ⋆ Eq (saltBs.At salt) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At work) ⋆ R) m') ∧
        w.2 = tr₀ ++ hkdfExtractBsslLeak out_key secret secret_len salt salt_len work)
      (fun _ _ _ _ _ => False) := by
  have hr1 := sep_bytes_to_region hsecl.symm (by fperm hm :
    (Eq (secBs.At secret) ⋆ (region out_key 32 ⋆ Eq (saltBs.At salt) ⋆
      region work hmacWorkBytes ⋆ R)) m)
  have hr2 := sep_bytes_to_region hsaltl.symm (by fperm hr1 :
    (Eq (saltBs.At salt) ⋆ (region out_key 32 ⋆ region secret secret_len.toNat ⋆
      region work hmacWorkBytes ⋆ R)) m)
  exact wp_and_ct_conj_false hkdfExtractBssl_wf
    (hkdfExtractBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) _ m _ _
      (by dsimp only [hkdfExtractBsslSpec]; rw [ite_eq_left ⟨hsok, hsecok⟩]
          exact ⟨secBs, saltBs, R, hsecl, hsaltl, hm, fun _ h => ⟨rfl, h⟩⟩))
    (hkdfExtractBssl_isCT (out_key, secret, secret_len, salt, salt_len, work) (m, R) tr₀
      ⟨hsok, hsecok, by fperm hr2⟩)

public theorem hkdfExpandBssl_wp_and_ct
    {out_ws okm_len prk prk_len info info_len : BitVec 64}
    {pbs ibs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hv : hkdfExpandBsslValid okm_len prk_len info_len)
    (hplen : prk_len.toNat = pbs.length) (hilen : info_len.toNat = ibs.length)
    (hm : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m) :
    hkdfExpandBsslBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv bsslHmacHkdfEnv).Prod bsslHmacHkdfCtEnv)
      (out_ws, okm_len, prk, prk_len, info, info_len, ()) m ((), tr₀)
      (fun r m' w =>
        (r = (1#64, ()) ∧ (Eq ((hkdfExpand pbs ibs okm_len.toNat).At out_ws) ⋆
          Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + okm_len)) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m') ∧
        w.2 = tr₀ ++ hkdfExpandBsslLeak out_ws okm_len prk prk_len info info_len)
      (fun _ _ _ _ _ => False) := by
  have hr1 := sep_bytes_to_region hplen.symm (by fperm hm :
    (Eq (pbs.At prk) ⋆ (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      Eq (ibs.At info) ⋆ R)) m)
  have hr2 := sep_bytes_to_region hilen.symm (by fperm hr1 :
    (Eq (ibs.At info) ⋆ (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ R)) m)
  exact wp_and_ct_conj_false hkdfExpandBssl_wf
    (hkdfExpandBssl_wp bsslHmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _
      (by dsimp only [hkdfExpandBsslSpec]; rw [ite_eq_left hv]
          exact ⟨pbs, ibs, R, hplen, hilen, hm, fun _ h => ⟨rfl, h⟩⟩))
    (hkdfExpandBssl_isCT (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) tr₀
      ⟨hv, by fperm hr2⟩)

end LeanQbe.T.Examples.Crypto.HmacHkdf
