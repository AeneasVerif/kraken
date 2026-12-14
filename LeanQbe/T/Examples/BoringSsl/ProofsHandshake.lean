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
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.WireTransport
public import LeanQbe.T.Examples.BoringSsl.ServerHandshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.ProofsCore
public import LeanQbe.T.Examples.BoringSsl.Proofs.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Proofs.KeyScheduleOps
public import LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricDer
public import LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricX509
public import LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshake
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Handshake, Key Schedule, X.509 & Full-Module Certificate Facade (`ProofsHandshake`)

Thin FrameCalc V2.9 facade (`<= std3`, `0` ISA imports, `0` legacy C191 casts)
re-exporting `Proofs.{KeySchedule,KeyScheduleOps,Asymmetric,AsymmetricDer,AsymmetricX509,
ClientHandshake,Ct}`, preserving legacy `.data.rel.ro` method-getter signatures consumed by
`CertNative.lean`, and proving the universal `378`-function `ModuleOkRoInd` certificate
`bsslTls13FullMod_ok` for `bsslTls13FullMod`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.ProofsHandshake

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.ProofsCore

public section

/-! ## 1. Re-Exports from Modular `Proofs.*` Suite -/

export LeanQbe.T.Examples.BoringSsl.Proofs.Base (
  loadVal_bits_mem_off loadVal_bits_ro_off storeOk_bits_mem_off)

export LeanQbe.T.Examples.BoringSsl.Proofs.KeyScheduleOps (
  hsFailClosed_all_secrets_zero hsFailClosed_refines_zeroizeKs
  bssl_tls13_derive_handshake_secrets_wp bssl_tls13_derive_application_secrets_wp
  bssl_tls13_derive_resumption_secret_wp bssl_tls13_rotate_traffic_key_wp
  bssl_tls13_finished_mac_wp bssl_tls13_fail_closed_wp)

export LeanQbe.T.Examples.BoringSsl.Proofs.Asymmetric (
  bssl_ed25519_scalar_is_canonical_doit bssl_ed25519_scalar_is_canonical_wp
  bssl_ed25519_verify_wp bssl_ed25519_sign_wp)

export LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricDer (
  bssl_der_get_tlv_wp asym_is_ed25519_alg_seq_wp asym_time14_le_wp)

export LeanQbe.T.Examples.BoringSsl.Proofs.AsymmetricX509 (
  bssl_x509_extract_ed25519_cert_wp bssl_x509_verify_ed25519_der_wp
  bssl_x509_verify_ed25519_ca_depth_der_wp bssl_x509_verify_ed25519_ca_der_wp
  bssl_x509_subject_matches_issuer_wp)

export LeanQbe.T.Examples.BoringSsl.Proofs.ClientHandshake (
  bssl_x509_check_ca_wp bssl_x509_noop_methods_wp
  bssl_x509_verify_peer_cert_reject_short_wp bssl_x509_verify_peer_cert_no_root_wp
  bssl_x509_verify_peer_cert_chain_wp bssl_ssl_handshake_init_wp
  bssl_tls13_cert_verify_sig_input_wp bssl_tls13_fail_emit_wp
  bssl_tls13_expect_flight_wp bssl_tls13_expect_flight_dead_wp
  bssl_tls13_client_step_dead_wp bssl_tls13_client_step_step_wp
  bssl_ssl_run_handshake_dead_wp bssl_ssl_run_handshake_ind_wp hs_expect_flight_ind_wp
  bssl_hs_methods_nonvacuous bssl_x509_short_reject_nonvacuous bssl_hs_dead_absorbing_nonvacuous)

export LeanQbe.T.Examples.BoringSsl.Proofs.Ct (
  bssl_tls13_expect_flight_ct
  bssl_hs_prim_doit bssl_hs_enc_doit bssl_hs_fsm_doit bssl_asym_doit
  bssl_wire_doit bssl_srv_ch_doit bssl_srv_flight_doit bssl_srv_fsm_doit
  bsslC0ppFns_all_doit bsslC0ppFns_doit)

/-! ## 2. Compatibility Wrappers for `CertNative.lean` Method-Table Pointers -/

/-- `bssl_tls13_protocol_method()` returns the `.data.rel.ro` `SSL_PROTOCOL_METHOD*` pointer
`k_bssl_tls13_method__ro_bytes` given a direct `ro.addr` lookup (`CertNative.lean` signature). -/
public theorem bssl_tls13_protocol_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (mPtr : BitVec 64) (haddr : ro.addr "k_bssl_tls13_method__ro_bytes" = some mPtr)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (mPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_protocol_method_body () m Q X :=
  ⟨mPtr, haddr, hQ⟩

/-- `bssl_default_x509_method()` returns the `.data.rel.ro` `SSL_X509_METHOD*` pointer
`k_bssl_x509_method__ro_bytes` given a direct `ro.addr` lookup (`CertNative.lean` signature). -/
public theorem bssl_default_x509_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (xPtr : BitVec 64) (haddr : ro.addr "k_bssl_x509_method__ro_bytes" = some xPtr)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (xPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_default_x509_method_body () m Q X :=
  ⟨xPtr, haddr, hQ⟩

/-! ## 3. Universal `378`-Function `ModuleOkRoInd` Certificate (`bsslTls13FullMod_ok`) -/

private def bsslBaseFiltered : Env :=
  fun nm as rs xs m Q X =>
    (∃ fn, fn ∈ bsslCryptoBaseFns ∧ nm = fn.name ∧ as = fn.as ∧ rs = fn.rs) ∧
    bsslCryptoBaseEnv nm as rs xs m Q X

private def extendFnEnv (ro : RoState) (Ψ : CodeSpecEnv) (g : Fn) (Γ : Env) : Env :=
  fun nm as rs xs m Q X =>
    if h : nm = g.name ∧ as = g.as ∧ rs = g.rs then
      Func.wpRoInd ro Γ Ψ g.body (h.2.1 ▸ xs) m (fun r => Q (h.2.2 ▸ r)) X
    else Γ nm as rs xs m Q X

private def envChain (ro : RoState) (Ψ : CodeSpecEnv) (fs : List Fn) (Γ₀ : Env) : Env :=
  fs.foldl (fun Γ g => extendFnEnv ro Ψ g Γ) Γ₀

/-- Non-circular sequential environment extending `bsslCryptoBaseEnv` across `bsslC0ppFns` under
any indirect-dispatch contract `Ψ : RoState → CodeSpecEnv`. -/
public def bsslTls13FullEnv (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  envChain ro (Ψ ro) bsslC0ppFns bsslBaseFiltered

private theorem wpRoInd_mono_env {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ : CodeSpecEnv}
    (hle : ∀ nm as rs xs m Q X, Γ₁ nm as rs xs m Q X → Γ₂ nm as rs xs m Q X)
    {as bs : List Ty} (body : Func as bs) (xs : Tup Val as) (m : Mem 64)
    (Q : Post bs) (X : XPost) (hwp : Func.wpRoInd ro Γ₁ Ψ body xs m Q X) :
    Func.wpRoInd ro Γ₂ Ψ body xs m Q X :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) hle (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (body Val Cont xs) m hwp

private theorem extendFnEnv_mono {ro : RoState} {Ψ : CodeSpecEnv} {g : Fn} {Γ : Env}
    (hempty : ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → False) :
    ∀ nm as rs xs m Q X, Γ nm as rs xs m Q X → extendFnEnv ro Ψ g Γ nm as rs xs m Q X := by
  intro nm as rs xs m Q X h
  dsimp only [extendFnEnv]
  split
  · next hEq =>
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact absurd h (hempty xs m Q X)
  · exact h

private theorem envChain_notin (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ : Env) (nm : Sym) (as rs : List Ty),
      nm ∉ fs.map Fn.name → envChain ro Ψ fs Γ nm as rs = Γ nm as rs
  | [], _, _, _, _, _ => rfl
  | x :: xs, Γ, nm, as, rs, hni => by
    have hnx : nm ≠ x.name ∧ nm ∉ xs.map Fn.name := by
      simpa [List.map_cons, List.mem_cons, not_or] using hni
    change envChain ro Ψ xs (extendFnEnv ro Ψ x Γ) nm as rs = Γ nm as rs
    rw [envChain_notin ro Ψ xs (extendFnEnv ro Ψ x Γ) nm as rs hnx.2]
    funext a b c d
    dsimp only [extendFnEnv]
    simp [hnx.1]

private theorem envChain_step_spec (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fs : List Fn) (Γ : Env),
      (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → False) →
      (∀ nm as rs xs m Q X, Γ nm as rs xs m Q X → envChain ro Ψ fs Γ nm as rs xs m Q X) ∧
      (∀ f ∈ fs, ∀ xs m Q X, envChain ro Ψ fs Γ f.name f.as f.rs xs m Q X →
        Func.wpRoInd ro (envChain ro Ψ fs Γ) Ψ f.body xs m Q X)
  | [], Γ, _, _ => ⟨fun _ _ _ _ _ _ _ h => h, fun _ h => nomatch h⟩
  | g :: gs, Γ, hnd, hempty => by
    have hnd' := List.nodup_cons.mp hnd
    have hmono1 := extendFnEnv_mono (ro := ro) (Ψ := Ψ) (hempty g List.mem_cons_self)
    have hempty' : ∀ f ∈ gs, ∀ xs m Q X,
        extendFnEnv ro Ψ g Γ f.name f.as f.rs xs m Q X → False := by
      intro f hf xs m Q X hext
      dsimp only [extendFnEnv] at hext
      split at hext
      · next hEq => exact hnd'.1 (hEq.1 ▸ List.mem_map_of_mem hf)
      · exact hempty f (List.mem_cons_of_mem _ hf) xs m Q X hext
    have ih := envChain_step_spec ro Ψ gs (extendFnEnv ro Ψ g Γ) hnd'.2 hempty'
    have hle_tail : ∀ nm as rs xs m Q X,
        Γ nm as rs xs m Q X → envChain ro Ψ (g :: gs) Γ nm as rs xs m Q X :=
      fun nm as rs xs m Q X h => ih.1 nm as rs xs m Q X (hmono1 nm as rs xs m Q X h)
    refine ⟨hle_tail, ?_⟩
    intro f hf xs m Q X hf_in
    rcases List.mem_cons.mp hf with rfl | hf_gs
    · change envChain ro Ψ gs (extendFnEnv ro Ψ f Γ) f.name f.as f.rs xs m Q X at hf_in
      rw [envChain_notin ro Ψ gs (extendFnEnv ro Ψ f Γ) f.name f.as f.rs hnd'.1] at hf_in
      dsimp only [extendFnEnv] at hf_in
      simp only [and_self, ↓reduceDIte] at hf_in
      exact wpRoInd_mono_env hle_tail f.body xs m Q X hf_in
    · exact ih.2 f hf_gs xs m Q X hf_in

/-- Universal `378`-function `ModuleOkRoInd` certificate for `bsslTls13FullMod` under ANY indirect
call contract `Ψ : RoState → CodeSpecEnv`. -/
public theorem bsslTls13FullMod_ok (Ψ : RoState → CodeSpecEnv) :
    ModuleOkRoInd (bsslTls13FullEnv Ψ) Ψ bsslTls13FullMod := by
  refine ⟨bsslTls13FullMod_allNamesNodup, bsslTls13FullMod_rodataWf, ?_⟩
  intro ro _ _ pre f post hsplit
  have hf_mem : f ∈ bsslTls13FullMod.fns := by rw [hsplit]; simp
  obtain ⟨hwf, hcallsOk_0, hroOk⟩ := bsslTls13FullMod_calls_ro_wf_ok pre f post hsplit
  have hcallsOk : Fn.callsOk (pre.map Fn.sig ++ bsslTls13FullMod.externs.map Extern.sig)
      bsslTls13FullMod.exits f := by
    simpa [bsslTls13FullMod] using hcallsOk_0
  have hnd_fns : (bsslTls13FullMod.fns.map Fn.name).Nodup := by
    have hnd_all := bsslTls13FullMod_allNamesNodup
    dsimp only [Module.allNamesNodup, Module.allNames, bsslTls13FullMod] at hnd_all
    exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hnd_split : (bsslCryptoBaseFns.map Fn.name ++ bsslC0ppFns.map Fn.name).Nodup := by
    simpa [bsslTls13FullMod, bsslTls13FullFns, List.map_append] using hnd_fns
  obtain ⟨_, hnd_c0pp, hdisj⟩ := List.nodup_append.mp hnd_split
  have hdisj_c : ∀ c ∈ bsslC0ppFns, ∀ xs m Q X,
      bsslBaseFiltered c.name c.as c.rs xs m Q X → False := by
    intro c hc xs m Q X ⟨⟨fn, hfn, hnm, _, _⟩, _⟩
    exact hdisj fn.name (List.mem_map_of_mem hfn) c.name (List.mem_map_of_mem hc) hnm.symm
  have hchain := envChain_step_spec ro (Ψ ro) bsslC0ppFns bsslBaseFiltered hnd_c0pp hdisj_c
  simp only [bsslTls13FullMod, bsslTls13FullFns, List.mem_append] at hf_mem
  rcases hf_mem with hf_base | hf_c0pp
  · refine ⟨hwf, hcallsOk, hroOk, ?_⟩
    intro xs m Q X hpre
    have hf_notin : f.name ∉ bsslC0ppFns.map Fn.name :=
      fun hm => hdisj f.name (List.mem_map_of_mem hf_base) f.name hm rfl
    change envChain ro (Ψ ro) bsslC0ppFns bsslBaseFiltered f.name f.as f.rs xs m Q X at hpre
    rw [envChain_notin ro (Ψ ro) bsslC0ppFns bsslBaseFiltered f.name f.as f.rs hf_notin] at hpre
    exact bsslCryptoBase_wpRoInd ro (Ψ ro)
      (fun g as bs xs' m' P' E' hex hb => hchain.1 g as bs xs' m' P' E' ⟨hex, hb⟩)
      hf_base hpre.2
  · refine ⟨hwf, hcallsOk, hroOk, ?_⟩
    intro xs m Q X hpre
    exact hchain.2 f hf_c0pp xs m Q X hpre

/-! ## 4. Non-Vacuous Witnesses & `#assert_std3` Audits -/

/-- Non-vacuous witness: `bssl_ssl_run_handshake` and `bssl_tls13_expect_flight` treat dead
`SSL_HANDSHAKE` (`dead = 1#8`) as absorbing (`-80` and `0`, respectively) at `0x70000#64`. -/
public theorem bssl_dead_absorbing_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hs : SSL_HANDSHAKE) (hdead : hs.dead = 1#8) :
    let m : Mem 64 := hs.At 0x70000#64
    Func.wpRoInd ro Γ Ψ bssl_ssl_run_handshake_body
      (0x70000#64, 0#64, 0#64, 0#64, 0#64, ()) m
      (fun r _ => r.1 = -BitVec.ofInt 32 80) (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (0x70000#64, ()) m
      (fun r m' => r.1 = 0#32 ∧ m' = m) (fun _ _ _ _ => False) := by
  intro m
  have hm : (Eq (hs.At 0x70000#64) ⋆ emp) m := by rw [sep_emp]
  have hne : hs.dead ≠ 0#8 := by simp [hdead]
  exact ⟨bssl_ssl_run_handshake_dead_wp ro Γ Ψ 0x70000#64 0#64 0#64 0#64 0#64 hs emp m _ _
      (Or.inl hne) hm (fun _ _ _ => rfl),
    bssl_tls13_expect_flight_dead_wp ro Γ Ψ 0x70000#64 hs emp m _ _ hne hm (fun _ => ⟨rfl, rfl⟩)⟩

/-- Non-vacuous witness: `bssl_tls13_expect_flight` satisfies concrete DOIT `ObsSem.ct`
trace noninterference (`[.load i8 (hsPtr + 23#64), .branch false]`) on dead handshake state. -/
public theorem bssl_expect_flight_ct_nonvacuous (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (hs : SSL_HANDSHAKE) (hdead : hs.dead = 1#8) :
    let m : Mem 64 := hs.At 0x71000#64
    Func.wpGenRo ro ObsSem.ct Γ Ψ bssl_tls13_expect_flight_body (0x71000#64, ()) m []
      (fun _ _ tr => tr = [.load i8 (0x71000#64 + 23#64), .branch false])
      (fun _ _ _ _ _ => False) := by
  intro m
  have hm : (Eq (hs.At 0x71000#64) ⋆ fun _ => True) m :=
    sep_mono_r (fun _ _ => trivial) (by rw [sep_emp])
  have hct := bssl_tls13_expect_flight_ct ro Γ Ψ (0x71000#64, false) (hs, m) []
    ⟨by simp [hdead], hm⟩
  simpa using hct

#assert_std3 loadVal_bits_mem_off
#assert_std3 loadVal_bits_ro_off
#assert_std3 storeOk_bits_mem_off
#assert_std3 hsFailClosed_all_secrets_zero
#assert_std3 hsFailClosed_refines_zeroizeKs
#assert_std3 bssl_tls13_derive_handshake_secrets_wp
#assert_std3 bssl_tls13_derive_application_secrets_wp
#assert_std3 bssl_tls13_derive_resumption_secret_wp
#assert_std3 bssl_tls13_rotate_traffic_key_wp
#assert_std3 bssl_tls13_finished_mac_wp
#assert_std3 bssl_tls13_fail_closed_wp
#assert_std3 bssl_ed25519_scalar_is_canonical_doit
#assert_std3 bssl_ed25519_scalar_is_canonical_wp
#assert_std3 bssl_ed25519_verify_wp
#assert_std3 bssl_ed25519_sign_wp
#assert_std3 bssl_der_get_tlv_wp
#assert_std3 asym_is_ed25519_alg_seq_wp
#assert_std3 asym_time14_le_wp
#assert_std3 bssl_x509_extract_ed25519_cert_wp
#assert_std3 bssl_x509_verify_ed25519_der_wp
#assert_std3 bssl_x509_verify_ed25519_ca_depth_der_wp
#assert_std3 bssl_x509_verify_ed25519_ca_der_wp
#assert_std3 bssl_x509_subject_matches_issuer_wp
#assert_std3 bssl_tls13_protocol_method_wp
#assert_std3 bssl_default_x509_method_wp
#assert_std3 bssl_x509_check_ca_wp
#assert_std3 bssl_x509_noop_methods_wp
#assert_std3 bssl_x509_verify_peer_cert_reject_short_wp
#assert_std3 bssl_x509_verify_peer_cert_no_root_wp
#assert_std3 bssl_x509_verify_peer_cert_chain_wp
#assert_std3 bssl_ssl_handshake_init_wp
#assert_std3 bssl_tls13_cert_verify_sig_input_wp
#assert_std3 bssl_tls13_fail_emit_wp
#assert_std3 bssl_tls13_expect_flight_wp
#assert_std3 bssl_tls13_expect_flight_dead_wp
#assert_std3 bssl_tls13_expect_flight_ct
#assert_std3 bssl_tls13_client_step_dead_wp
#assert_std3 bssl_tls13_client_step_step_wp
#assert_std3 bssl_ssl_run_handshake_dead_wp
#assert_std3 bssl_ssl_run_handshake_ind_wp
#assert_std3 hs_expect_flight_ind_wp
#assert_std3 bssl_hs_prim_doit
#assert_std3 bssl_hs_enc_doit
#assert_std3 bssl_hs_fsm_doit
#assert_std3 bssl_asym_doit
#assert_std3 bssl_wire_doit
#assert_std3 bssl_srv_ch_doit
#assert_std3 bssl_srv_flight_doit
#assert_std3 bssl_srv_fsm_doit
#assert_std3 bsslC0ppFns_all_doit
#assert_std3 bsslC0ppFns_doit
#assert_std3 bsslTls13FullMod_ok
#assert_std3 bssl_hs_methods_nonvacuous
#assert_std3 bssl_dead_absorbing_nonvacuous
#assert_std3 bssl_hs_dead_absorbing_nonvacuous
#assert_std3 bssl_expect_flight_ct_nonvacuous
#assert_std3 bssl_x509_short_reject_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.ProofsHandshake
