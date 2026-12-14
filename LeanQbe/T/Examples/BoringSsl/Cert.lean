/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.ProofsHandshake
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Native.RealizeRoCommon
public import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.RodataLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `DirectCertGen` Bridge & Native ABI Certificates (`BoringSsl.Cert`)

Strictly architecture-free (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.X64`, `0` `Kraken.AArch64`,
`0` `sorry`/`admit`/`native_decide`/`bv_decide`/custom axioms, `<= std3`) bridge packaging the
upstream-faithful BoringSSL TLS 1.3 & modern `libcrypto` module (`bsslTls13FullMod`) for
closed dual-architecture `byteSemRoRel` realization:

1. **Native `[i64]` Entrypoints & Modules (`bsslTls13NativeMod`, `bsslTls13ArmPureMod`):**
   - `bssl_ct_memeq` (`[i64, i64, i64] → [i64]`) directly from `LibCrypto`.
   - `bssl_native_expect_flight` (`[i64] → [i64]`, calls `bssl_tls13_expect_flight`).
   - `bssl_native_expect_flight_ind` (`[i64] → [i64]`, calls `hs_expect_flight`, exercising
     `.data.rel.ro` `SSL_PROTOCOL_METHOD.expect_flight` `.callInd`).
   - `bssl_native_expect_flight_fnaddr` (`[i64] → [i64]`, exercises `Expr.fnAddr` +
     `Expr.callInd` directly on relocation-free pure `.rodata` targets).
   - `bssl_native_hs_run` (`[i64, i64, i64, i64, i64] → [i64]`, calls `bssl_ssl_run_handshake`,
     exercising two-stage `.data.rel.ro` + `Expr.callInd` dispatch into `hs_expect_flight` and
     `method->do_handshake` = `bssl_tls13_client_step`).
2. **Unified Acyclic Stratified `Env` (`bsslStratEnv`):**
   Generic `wpRoInd` agreement across `callsOk` and indirect signatures proving BOTH
   `StratifiedFnsOk` and `StratifiedBodyOk` for `bsslTls13NativeMod` and `bsslTls13ArmPureMod`.
3. **Closed End-to-End `QbeCallSpecRoAt` Contracts (`bsslCtMemeq_callSpec`,
   `bsslExpectFlight_callSpec`, `bsslExpectFlightFnAddr_callSpec`, `bsslExpectFlightInd_callSpec`,
   `bsslHsRun_callSpec`)** shared cleanly by both x86-64 and AArch64 tests.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Cert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.BoringSsl
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.ProofsCore
open LeanQbe.T.Examples.BoringSsl.ProofsHandshake

public abbrev bsslCtMemeqFn : Fn := bssl_ct_memeq

public abbrev bsslExpectFlightFn : Fn := bssl_tls13_expect_flight

public abbrev bsslHsExpectFlightFn : Fn := hs_expect_flight

public abbrev bsslTls13ProtocolMethodFn : Fn := bssl_tls13_protocol_method

public abbrev bsslSslRunHandshakeFn : Fn := bssl_ssl_run_handshake

public abbrev bsslDefaultX509MethodFn : Fn := bssl_default_x509_method

public abbrev bsslX509VerifyPeerCertFn : Fn := bssl_x509_verify_peer_cert

/-! ## 1. Native `[i64]` Entrypoints & Modules (`bsslTls13NativeMod`, `bsslTls13ArmPureMod`) -/

/-- Direct `[i64]` wrapper over `bssl_tls13_expect_flight` returning zero-extended `0#64`/`1#64`. -/
@[expose] public def bsslNativeExpectFlightBody : Func [i64] [i64] :=
  fun _ _ (hsPtr, ()) =>
    .call "bssl_tls13_expect_flight" (as := [i64]) (bs := [i32]) (.var hsPtr, ())
      fun (r, ()) => .let_ (op1 (.zext 32 64) (.var r)) fun (z, ()) => .ret (.var z, ())

/-- Indirect `[i64, i64]` wrapper initializing `(scr[23]=hs[23], scr[32]=method)` via
`bssl_tls13_protocol_method` (`.data.rel.ro`) and dispatching through `hs_expect_flight`. -/
@[expose] public def bsslNativeExpectFlightIndBody : Func [i64, i64] [i64] :=
  fun _ _ (hsPtr, scrPtr, ()) =>
    .call "bssl_tls13_protocol_method" (as := []) (bs := [i64]) () fun (mPtr, ()) =>
    .let_ (op2 (.add i64) (.var hsPtr) (.imm (BitVec.ofInt 64 23))) fun (srcDeadPtr, ()) =>
    .load i8 (.var srcDeadPtr) fun d8 =>
    .let_ (op2 (.add i64) (.var scrPtr) (.imm (BitVec.ofInt 64 23))) fun (dstDeadPtr, ()) =>
    .let_ (op2 (.add i64) (.var scrPtr) (.imm (BitVec.ofInt 64 32))) fun (dstMethPtr, ()) =>
    .store (.var d8) (.var dstDeadPtr)
      (.store (.var mPtr) (.var dstMethPtr)
        (.call "hs_expect_flight" (as := [i64]) (bs := [i32]) (.var scrPtr, ())
          fun (r, ()) => .let_ (op1 (.zext 32 64) (.var r)) fun (z, ()) => .ret (.var z, ())))

/-- Pure-`.rodata`-compatible `Expr.fnAddr "bssl_tls13_expect_flight"` + `Expr.callInd` wrapper. -/
@[expose] public def bsslNativeExpectFnAddrBody : Func [i64] [i64] :=
  fun _ _ (hsPtr, ()) =>
    .fnAddr "bssl_tls13_expect_flight" fun fp =>
      .callInd (as := [i64]) (bs := [i32]) (.var fp) (.var hsPtr, ())
        fun (r, ()) => .let_ (op1 (.zext 32 64) (.var r)) fun (z, ()) => .ret (.var z, ())

/-- Initialize a zeroed `2248`-byte `SSL_HANDSHAKE` scratch buffer with `.data.rel.ro`
`k_bssl_tls13_method`, `(cfg[0]=dead, cfg[1]=state)`, and invoke `bssl_ssl_run_handshake`
returning `sext 32 64`. -/
@[expose] public def bsslNativeHsProbeBody : Func [i64, i64, i64] [i64] :=
  fun _ _ (cfgPtr, hsScratch, outLenScratch, ()) =>
    .load i8 (.var cfgPtr) fun d8 =>
    .let_ (op2 (.add i64) (.var cfgPtr) (.imm 1#64)) fun (cfgStPtr, ()) =>
    .load i8 (.var cfgStPtr) fun st8 =>
    .let_ (op1 (.zext 8 32) (.var st8)) fun (st32, ()) =>
    .call "bssl_tls13_protocol_method" (as := []) (bs := [i64]) () fun (mPtr, ()) =>
      .let_ (op2 (.add i64) (.var hsScratch) (.imm (BitVec.ofInt 64 23))) fun (deadPtr, ()) =>
      .let_ (op2 (.add i64) (.var hsScratch) (.imm (BitVec.ofInt 64 32))) fun (methPtr, ()) =>
      .store (.var st32) (.var hsScratch)
        (.store (.var d8) (.var deadPtr)
          (.store (.var mPtr) (.var methPtr)
            (.call "bssl_ssl_run_handshake"
              (as := [i64, i64, i64, i64, i64]) (bs := [i32])
              (.var hsScratch, .imm 0#64, .imm 0#64, .imm 0#64, .var outLenScratch, ())
              fun (r, ()) =>
                .let_ (op2 (.eq i32) (.var r) (.imm 1#32)) fun (isOne, ()) =>
                .jnz (.var isOne)
                  (.call "bssl_default_x509_method" (as := []) (bs := [i64]) () fun (xmPtr, ()) =>
                    .let_ (op2 (.add i64) (.var xmPtr) (.imm (BitVec.ofInt 64 32)))
                      fun (vpSlot, ()) =>
                    .load i64 (.var vpSlot) fun vp =>
                    .callInd (as := [i64, i64, i64]) (bs := [i32]) (.var vp)
                      (.var hsScratch, .imm 0#64, .imm 9#64, ())
                      fun (xv, ()) =>
                        .let_ (op2 (.eq i32) (.var xv) (.imm 0#32)) fun (xvOk, ()) =>
                        .jnz (.var xvOk) (.ret (.imm 1#64, ()))
                          (.ret (.imm (BitVec.ofInt 64 (-80)), ())))
                  (.let_ (op1 (.sext 32 64) (.var r)) fun (s, ()) => .ret (.var s, ())))))

@[expose] public def bsslNativeExpectFlightFn : Fn :=
  ⟨"bssl_native_expect_flight", [i64], [i64], bsslNativeExpectFlightBody⟩

@[expose] public def bsslNativeExpectFlightIndFn : Fn :=
  ⟨"bssl_native_expect_flight_ind", [i64, i64], [i64], bsslNativeExpectFlightIndBody⟩

@[expose] public def bsslNativeExpectFnAddrFn : Fn :=
  ⟨"bssl_native_expect_flight_fnaddr", [i64], [i64], bsslNativeExpectFnAddrBody⟩

@[expose] public def bsslNativeHsProbeFn : Fn :=
  ⟨"bssl_native_hs_probe", [i64, i64, i64], [i64], bsslNativeHsProbeBody⟩

/-- Full BoringSSL TLS 1.3 + `.data.rel.ro` module extended with `[i64]` native ABI entrypoints. -/
@[expose] public def bsslTls13NativeMod : Module :=
  { fns := bsslTls13FullMod.fns ++
      [bsslNativeExpectFlightFn, bsslNativeExpectFlightIndFn,
       bsslNativeExpectFnAddrFn, bsslNativeHsProbeFn]
    rodata := bsslTls13FullMod.rodata }

/-- Shared indirect-dispatch stack budget (`8192` B, keeping total `maxBound ≤ 24736 ≤ 32768`). -/
@[expose] public def bsslIndBudget : Nat := 8192

/-- Target-scoped indirect-callee stack bound check (`∀ p ∈ bounds, p.1 ∈ targets → p.2 ≤ b`). -/
@[expose] public def bsslTargetsBounded (targets : List Sym) (indBudget : Nat)
    (bounds : List (Sym × Nat)) : Bool :=
  bounds.all fun p => !targets.contains p.1 || Nat.ble p.2 indBudget

/-- Shared `DirectCertGen` compilation context for `bsslTls13NativeMod`. -/
@[expose] public def bsslNativeCtx : CompileCtx :=
  CompileCtx.roInd [] bsslTls13NativeMod.roNames (bsslTls13NativeMod.fns.map Fn.name)
    bsslIndBudget

@[expose] public def bsslRelocDependentNames : List Sym :=
  [ "bssl_evp_sha256", "bssl_evp_sha384"
  , "bssl_evp_aead_aes128_gcm", "bssl_evp_aead_aes256_gcm"
  , "bssl_evp_aead_chacha20_poly1305", "bssl_bio_s_mem"
  , "bssl_tls13_protocol_method", "bssl_default_x509_method"
  , "bssl_ssl_handshake_init", "bssl_transcript_init_hash", "bssl_aead_ctx_init"
  , "bssl_hs_derive_secret", "bssl_hs_expand_empty", "bssl_tls13_advance_key_schedule"
  , "bssl_tls13_set_traffic_key", "bssl_tls13_set_read_state", "bssl_tls13_set_write_state"
  , "bssl_tls13_derive_handshake_secrets", "bssl_tls13_derive_application_secrets"
  , "bssl_tls13_derive_resumption_secret", "bssl_tls13_rotate_traffic_key"
  , "bssl_tls13_finished_mac", "hs_sh_set_read", "hs_sh_install_keys", "hs_sh_handle_hrr"
  , "hs_step_server_hello", "hs_sf_derive_app", "hs_sf_set_app_states"
  , "hs_sf_install_app", "hs_step_server_finished", "bssl_tls13_client_step"
  , "bssl_tls13_send_key_update", "cw_handle_hs_ctrl", "bssl_tls13_app_recv_record"
  , "srv_emit_fin", "srv_install_hs_keys", "srv_install_app_write", "bssl_srv_send_flight"
  , "srv_send_hrr", "srv_step_ch", "srv_fin_verify_and_switch"
  , "bssl_tls13_server_fin_step", "bssl_tls13_server_step"
  , "bssl_tls13_server_protocol_method", "bssl_tls13_server_init" ]

/-- Relocation-free BoringSSL TLS 1.3 sub-module (`192` fns = `189` core/record/hs + `3` `[i64]`
entries, `20` pure `.rodata` defs) enabling closed `Arm64.Native.realizeGenStratified` onto
`Arm64.Native.byteSemRoRel` alongside `Expr.fnAddr` + `Expr.callInd`. -/
-- -- frontend-blocked [C0PP-GAP-006]: Arm64 RoCodeImage lacks .data.rel.ro relocs
@[expose] public def bsslTls13ArmPureMod : Module :=
  { fns := (bsslTls13FullMod.fns.filter fun f => !bsslRelocDependentNames.contains f.name) ++
      [bsslNativeExpectFlightFn, bsslNativeExpectFnAddrFn]
    rodata := bsslTls13FullMod.rodata.filter fun d => !d.hasRelocs }

@[expose] public def bsslArmPureCtx : CompileCtx :=
  CompileCtx.roInd [] bsslTls13ArmPureMod.roNames (bsslTls13ArmPureMod.fns.map Fn.name)
    bsslIndBudget

public theorem bsslNativeExpectFlight_wf : bsslNativeExpectFlightFn.Wf := by t_wf_reify
public theorem bsslNativeExpectFlightInd_wf : bsslNativeExpectFlightIndFn.Wf := by t_wf_reify
public theorem bsslNativeExpectFnAddr_wf : bsslNativeExpectFnAddrFn.Wf := by t_wf_reify
public theorem bsslNativeHsProbe_wf : bsslNativeHsProbeFn.Wf := by t_wf_reify

public theorem bsslTls13ArmPureMod_noRelocs :
    bsslTls13ArmPureMod.rodata.any RodataDef.hasRelocs = false := by
  decide

/-! ## 2. Module Well-Formedness, `callsOk`, `roOk`, and Kernel Checker Audits -/

private theorem wf_calls_ro_of_fullMod (pre : List Fn) (fn : Fn) (post : List Fn)
    (hsplit : bsslTls13FullMod.fns = pre ++ fn :: post) :
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig) [] ∧ fn.roOk bsslTls13FullMod.roNames :=
  bsslTls13FullMod_calls_ro_wf_ok pre fn post hsplit

mutual
private def exprNoCallee (bad : List Sym) {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k => exprNoCallee bad (k (Tup.units _))
  | .roAddr _ k => exprNoCallee bad (k ())
  | .fnAddr _ k => exprNoCallee bad (k ())
  | .load _ _ k => exprNoCallee bad (k ())
  | .store _ _ k => exprNoCallee bad k
  | .callInd _ _ k => exprNoCallee bad (k (Tup.units _))
  | .call f _ k _ => !bad.contains f && exprNoCallee bad (k (Tup.units _))
  | .callTable tbl _ _ k =>
    tbl.targets.all (fun f => !bad.contains f) && exprNoCallee bad (k (Tup.units _))
  | .stackalloc _ _ body k => exprNoCallee bad (body () ()) && exprNoCallee bad (k (Tup.units _))
  | .jnz _ t e => exprNoCallee bad t && exprNoCallee bad e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k =>
    blocksNoCallee bad (bodies (Tup.units _)) && exprNoCallee bad (k (Tup.units _))
private def blocksNoCallee (bad : List Sym) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons b rest => exprNoCallee bad (b (Tup.units _)) && blocksNoCallee bad rest
end

mutual
private theorem expr_callsOk_filter (bad : List Sym) {al₁ al₂ : List SigEntry}
    {exits : List Sym} (hsub : ∀ s ∈ al₁, bad.contains s.1 = false → s ∈ al₂)
    {rs : List Ty} (e : Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hn : exprNoCallee bad e = true) (hc : e.callsOk al₁ exits) : e.callsOk al₂ exits := by
  cases e with
  | let_ _ k => exact expr_callsOk_filter bad hsub (k (Tup.units _)) hn hc
  | roAddr _ k | fnAddr _ k | load _ _ k =>
    exact expr_callsOk_filter bad hsub (k ()) hn hc
  | store _ _ k => exact expr_callsOk_filter bad hsub k hn hc
  | callInd _ _ k => exact expr_callsOk_filter bad hsub (k (Tup.units _)) hn hc
  | call f _ k _ =>
    simp only [exprNoCallee, Bool.and_eq_true, Bool.not_eq_true'] at hn
    exact ⟨hsub _ hc.1 hn.1, expr_callsOk_filter bad hsub (k (Tup.units _)) hn.2 hc.2⟩
  | callTable tbl _ _ k =>
    simp only [exprNoCallee, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hn
    exact ⟨fun f hf => hsub _ (hc.1 f hf) (hn.1 f hf),
      expr_callsOk_filter bad hsub (k (Tup.units _)) hn.2 hc.2⟩
  | stackalloc _ _ body k =>
    simp only [exprNoCallee, Bool.and_eq_true] at hn
    exact ⟨expr_callsOk_filter bad hsub (body () ()) hn.1 hc.1,
      expr_callsOk_filter bad hsub (k (Tup.units _)) hn.2 hc.2⟩
  | jnz _ t e =>
    simp only [exprNoCallee, Bool.and_eq_true] at hn
    exact ⟨expr_callsOk_filter bad hsub t hn.1 hc.1, expr_callsOk_filter bad hsub e hn.2 hc.2⟩
  | jump _ _ | ret _ | exit _ _ | hlt => exact hc
  | group bodies k =>
    simp only [exprNoCallee, Bool.and_eq_true] at hn
    exact ⟨blocks_callsOk_filter bad hsub (bodies (Tup.units _)) hn.1 hc.1,
      expr_callsOk_filter bad hsub (k (Tup.units _)) hn.2 hc.2⟩
private theorem blocks_callsOk_filter (bad : List Sym) {al₁ al₂ : List SigEntry}
    {exits : List Sym} (hsub : ∀ s ∈ al₁, bad.contains s.1 = false → s ∈ al₂)
    {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig)
    (hn : blocksNoCallee bad bs = true) (hc : bs.callsOk al₁ exits) : bs.callsOk al₂ exits := by
  cases bs with
  | nil => trivial
  | cons b rest =>
    simp only [blocksNoCallee, Bool.and_eq_true] at hn
    exact ⟨expr_callsOk_filter bad hsub (b (Tup.units _)) hn.1 hc.1,
      blocks_callsOk_filter bad hsub rest hn.2 hc.2⟩
end

private theorem list_filter_split_prefix {α : Type _} (p : α → Bool) :
    ∀ (xs pre post : List α) (a : α),
      xs.filter p = pre ++ a :: post →
      ∃ pre₀ post₀, xs = pre₀ ++ a :: post₀ ∧ pre₀.filter p = pre := by
  intro xs pre post a h
  induction xs generalizing pre with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp only [List.filter_cons_of_pos hx] at h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact ⟨[], xs, rfl, rfl⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, htail⟩
        obtain ⟨pre₀, post₀, hsp, hflt⟩ := ih ys htail
        exact ⟨x :: pre₀, post₀, by simp [hsp], by simp [hx, hflt]⟩
    · simp only [List.filter_cons_of_neg hx] at h
      have hfx : p x = false := Bool.eq_false_iff.mpr hx
      obtain ⟨pre₀, post₀, hsp, hflt⟩ := ih pre h
      exact ⟨x :: pre₀, post₀, by simp [hsp], by simp [hfx, hflt]⟩

private theorem list_append_split_left {α : Type _} :
    ∀ {xs ys pre post : List α} {a : α},
      xs ++ ys = pre ++ a :: post → pre.length < xs.length →
      ∃ post₀, xs = pre ++ a :: post₀
  | [], _, pre, _, _, _, hlt => by simp at hlt
  | x :: xs, ys, [], post, a, h, _ => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨xs, by simp [h.1]⟩
  | x :: xs, ys, y :: pre, post, a, h, hlt => by
    simp only [List.cons_append, List.cons.injEq] at h
    have hlt' : pre.length < xs.length := by simp at hlt; omega
    obtain ⟨post₀, hsp⟩ := list_append_split_left h.2 hlt'
    exact ⟨post₀, by simp [h.1, hsp]⟩

private theorem list_append_split_right {α : Type _} :
    ∀ {xs ys pre post : List α} {a : α},
      xs ++ ys = pre ++ a :: post → xs.length ≤ pre.length →
      ∃ rem, pre = xs ++ rem ∧ ys = rem ++ a :: post
  | [], ys, pre, post, a, h, _ =>
    ⟨pre, by simp, by simp only [List.nil_append] at h; exact h⟩
  | x :: xs, ys, [], post, a, _, hle => by simp at hle
  | x :: xs, ys, y :: pre, post, a, h, hle => by
    simp only [List.cons_append, List.cons.injEq] at h
    have hle' : xs.length ≤ pre.length := by simp at hle; omega
    obtain ⟨rem, h1, h2⟩ := list_append_split_right h.2 hle'
    exact ⟨rem, by simp [h.1, h1], h2⟩

public theorem bsslTls13NativeMod_allNamesNodup : bsslTls13NativeMod.allNamesNodup :=
  Module.allNamesNodup_of_checkAllNamesNodup (by t_kernel_rfl)

public theorem bsslTls13NativeMod_rodataWf : bsslTls13NativeMod.rodataWf :=
  Module.rodataWf_of_checkRodataWf (by t_kernel_rfl)

public theorem bsslTls13NativeMod_noCallTables :
    bsslTls13NativeMod.fns.all (fun f => f.tables.isEmpty) = true := by
  t_kernel_rfl

public theorem bsslTls13ArmPureMod_allNamesNodup : bsslTls13ArmPureMod.allNamesNodup :=
  Module.allNamesNodup_of_checkAllNamesNodup (by t_kernel_rfl)

public theorem bsslTls13ArmPureMod_rodataWf : bsslTls13ArmPureMod.rodataWf :=
  Module.rodataWf_of_checkRodataWf (by t_kernel_rfl)

public theorem bsslTls13ArmPureMod_noCallTables :
    bsslTls13ArmPureMod.fns.all (fun f => f.tables.isEmpty) = true := by
  rw [List.all_eq_true]
  intro f hf
  have hmem_nat : f ∈ bsslTls13NativeMod.fns := by
    dsimp only [bsslTls13ArmPureMod] at hf
    dsimp only [bsslTls13NativeMod]
    rcases List.mem_append.mp hf with hf1 | hf2
    · exact List.mem_append_left _ (List.mem_filter.mp hf1).1
    · exact List.mem_append_right _ (by
        rcases List.mem_cons.mp hf2 with rfl | hf3
        · exact List.mem_cons_self
        · simp only [List.mem_singleton] at hf3; subst hf3
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact List.all_eq_true.mp bsslTls13NativeMod_noCallTables f hmem_nat

/-! ## 3. Generic Stratified `wpRoInd` Environment & Agreement Proof (`StratifiedFnsOk`/`BodyOk`) -/

mutual
/-- Decidable check whether `e` executes any indirect call with signature `(as, bs)`. -/
@[expose] public def exprHasIndSig (as bs : List Ty) {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k => exprHasIndSig as bs (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k | .load _ _ k => exprHasIndSig as bs (k ())
  | .store _ _ k => exprHasIndSig as bs k
  | .call _ _ k _ | .callTable _ _ _ k => exprHasIndSig as bs (k (Tup.units _))
  | .callInd (as := cs) (bs := ds) _ _ k =>
    decide (cs = as ∧ ds = bs) || exprHasIndSig as bs (k (Tup.units _))
  | .stackalloc _ _ body k =>
    exprHasIndSig as bs (body () ()) || exprHasIndSig as bs (k (Tup.units _))
  | .jnz _ t e => exprHasIndSig as bs t || exprHasIndSig as bs e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => false
  | .group bodies k =>
    blocksHasIndSig as bs (bodies (Tup.units _)) || exprHasIndSig as bs (k (Tup.units _))
/-- Decidable check whether `bs` executes any indirect call with signature `(as, bs)`. -/
@[expose] public def blocksHasIndSig (as bs : List Ty) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => false
  | _, .cons b rest => exprHasIndSig as bs (b (Tup.units _)) || blocksHasIndSig as bs rest
end

mutual
@[expose] public def collectIndSigsExpr {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → List (List Ty × List Ty)
  | .let_ _ k | .call _ _ k _ | .callTable _ _ _ k => collectIndSigsExpr (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k | .load _ _ k => collectIndSigsExpr (k ())
  | .store _ _ k => collectIndSigsExpr k
  | .callInd (as := cs) (bs := ds) _ _ k => (cs, ds) :: collectIndSigsExpr (k (Tup.units _))
  | .stackalloc _ _ body k =>
    collectIndSigsExpr (body () ()) ++ collectIndSigsExpr (k (Tup.units _))
  | .jnz _ t e => collectIndSigsExpr t ++ collectIndSigsExpr e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => []
  | .group bodies k =>
    collectIndSigsBlocks (bodies (Tup.units _)) ++ collectIndSigsExpr (k (Tup.units _))
@[expose] public def collectIndSigsBlocks {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig →
    List (List Ty × List Ty)
  | _, .nil => []
  | _, .cons b rest => collectIndSigsExpr (b (Tup.units _)) ++ collectIndSigsBlocks rest
end

/-- Collect distinct indirect-call signatures `(as, bs)` occurring in `fn.body`. -/
@[expose] public def fnIndSigs (fn : Fn) : List (List Ty × List Ty) :=
  (collectIndSigsExpr (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))).eraseDups

mutual
/-- Fast zero-allocation boolean check whether `e` contains any `.callInd`. -/
@[expose] public def exprHasAnyIndSig {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k | .call _ _ k _ | .callTable _ _ _ k => exprHasAnyIndSig (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k | .load _ _ k => exprHasAnyIndSig (k ())
  | .store _ _ k => exprHasAnyIndSig k
  | .callInd _ _ _ => true
  | .stackalloc _ _ body k =>
    exprHasAnyIndSig (body () ()) || exprHasAnyIndSig (k (Tup.units _))
  | .jnz _ t e => exprHasAnyIndSig t || exprHasAnyIndSig e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => false
  | .group bodies k =>
    blocksHasAnyIndSig (bodies (Tup.units _)) || exprHasAnyIndSig (k (Tup.units _))
/-- Fast zero-allocation boolean check whether `bs` contains any `.callInd`. -/
@[expose] public def blocksHasAnyIndSig {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => false
  | _, .cons b rest => exprHasAnyIndSig (b (Tup.units _)) || blocksHasAnyIndSig rest
end

mutual
private theorem exprHasAnyIndSig_of_mem_collect {rs : List Ty}
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) (as bs : List Ty)
    (h : (as, bs) ∈ collectIndSigsExpr e) : exprHasAnyIndSig e = true := by
  cases e with
  | let_ _ k | call _ _ k _ | callTable _ _ _ k =>
    exact exprHasAnyIndSig_of_mem_collect (k (Tup.units _)) as bs h
  | roAddr _ k | fnAddr _ k | load _ _ k =>
    exact exprHasAnyIndSig_of_mem_collect (k ()) as bs h
  | store _ _ k => exact exprHasAnyIndSig_of_mem_collect k as bs h
  | callInd _ _ _ => rfl
  | stackalloc _ _ body k =>
    dsimp only [collectIndSigsExpr] at h
    rcases List.mem_append.mp h with hb | hk
    · simp [exprHasAnyIndSig, exprHasAnyIndSig_of_mem_collect (body () ()) as bs hb]
    · simp [exprHasAnyIndSig, exprHasAnyIndSig_of_mem_collect (k (Tup.units _)) as bs hk]
  | jnz _ t e =>
    dsimp only [collectIndSigsExpr] at h
    rcases List.mem_append.mp h with ht | he
    · simp [exprHasAnyIndSig, exprHasAnyIndSig_of_mem_collect t as bs ht]
    · simp [exprHasAnyIndSig, exprHasAnyIndSig_of_mem_collect e as bs he]
  | jump _ _ | ret _ | exit _ _ | hlt => simp [collectIndSigsExpr] at h
  | group bodies k =>
    dsimp only [collectIndSigsExpr] at h
    rcases List.mem_append.mp h with hb | hk
    · simp [exprHasAnyIndSig, blocksHasAnyIndSig_of_mem_collect (bodies (Tup.units _)) as bs hb]
    · simp [exprHasAnyIndSig, exprHasAnyIndSig_of_mem_collect (k (Tup.units _)) as bs hk]
private theorem blocksHasAnyIndSig_of_mem_collect {rs : List Ty} {sig : List (List Ty)}
    (bs₀ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) (as bs : List Ty)
    (h : (as, bs) ∈ collectIndSigsBlocks bs₀) : blocksHasAnyIndSig bs₀ = true := by
  cases bs₀ with
  | nil => simp [collectIndSigsBlocks] at h
  | cons b rest =>
    dsimp only [collectIndSigsBlocks] at h
    rcases List.mem_append.mp h with hb | hr
    · simp [blocksHasAnyIndSig, exprHasAnyIndSig_of_mem_collect (b (Tup.units _)) as bs hb]
    · simp [blocksHasAnyIndSig, blocksHasAnyIndSig_of_mem_collect rest as bs hr]
end

private theorem exprHasAnyIndSig_of_mem_fnIndSigs (fn : Fn) (as bs : List Ty)
    (h : (as, bs) ∈ fnIndSigs fn) :
    exprHasAnyIndSig (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) = true :=
  exprHasAnyIndSig_of_mem_collect _ as bs (List.mem_eraseDups.mp h)

mutual
private theorem exprHasIndSig_mem_collect {rs : List Ty}
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) (as bs : List Ty)
    (h : exprHasIndSig as bs e = true) : (as, bs) ∈ collectIndSigsExpr e := by
  cases e with
  | let_ _ k | call _ _ k _ | callTable _ _ _ k =>
    exact exprHasIndSig_mem_collect (k (Tup.units _)) as bs h
  | roAddr _ k | fnAddr _ k | load _ _ k =>
    exact exprHasIndSig_mem_collect (k ()) as bs h
  | store _ _ k => exact exprHasIndSig_mem_collect k as bs h
  | callInd _ _ k =>
    simp only [exprHasIndSig, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩ | hk
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (exprHasIndSig_mem_collect (k (Tup.units _)) as bs hk)
  | stackalloc _ _ body k =>
    simp only [exprHasIndSig, Bool.or_eq_true] at h
    rcases h with hb | hk
    · exact List.mem_append_left _ (exprHasIndSig_mem_collect (body () ()) as bs hb)
    · exact List.mem_append_right _ (exprHasIndSig_mem_collect (k (Tup.units _)) as bs hk)
  | jnz _ t e =>
    simp only [exprHasIndSig, Bool.or_eq_true] at h
    rcases h with ht | he
    · exact List.mem_append_left _ (exprHasIndSig_mem_collect t as bs ht)
    · exact List.mem_append_right _ (exprHasIndSig_mem_collect e as bs he)
  | jump _ _ | ret _ | exit _ _ | hlt => simp [exprHasIndSig] at h
  | group bodies k =>
    simp only [exprHasIndSig, Bool.or_eq_true] at h
    rcases h with hb | hk
    · exact List.mem_append_left _
        (blocksHasIndSig_mem_collect (bodies (Tup.units _)) as bs hb)
    · exact List.mem_append_right _ (exprHasIndSig_mem_collect (k (Tup.units _)) as bs hk)
private theorem blocksHasIndSig_mem_collect {rs : List Ty} {sig : List (List Ty)}
    (bs₀ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) (as bs : List Ty)
    (h : blocksHasIndSig as bs bs₀ = true) : (as, bs) ∈ collectIndSigsBlocks bs₀ := by
  cases bs₀ with
  | nil => simp [blocksHasIndSig] at h
  | cons b rest =>
    simp only [blocksHasIndSig, Bool.or_eq_true] at h
    rcases h with hb | hr
    · exact List.mem_append_left _ (exprHasIndSig_mem_collect (b (Tup.units _)) as bs hb)
    · exact List.mem_append_right _ (blocksHasIndSig_mem_collect rest as bs hr)
end

private theorem exprHasIndSig_mem_fnIndSigs (fn : Fn) (as bs : List Ty)
    (h : exprHasIndSig as bs (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) = true) :
    (as, bs) ∈ fnIndSigs fn :=
  List.mem_eraseDups.mpr (exprHasIndSig_mem_collect _ as bs h)

mutual
private theorem wpRoInd_agree_of_callsOk {ro : RoState} {Γ Γ' : Env} {Ψ Ψ' : CodeSpecEnv}
    {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
    {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) (hcalls : e₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m P E, Γ f as bs xs m P E → Γ' f as bs xs m P E)
    (hΨ : ∀ (as bs : List Ty), exprHasIndSig as bs e₂ = true →
      ∀ p xs m P E, Ψ p as bs xs m P E → Ψ' p as bs xs m P E) :
    ∀ m, wpRoInd ro Γ Ψ Q X e₁ m → wpRoInd ro Γ' Ψ' Q X e₁ m := by
  cases hwf with
  | let_ _ hk =>
    intro m h
    exact Op.wp_mono (fun r =>
      wpRoInd_agree_of_callsOk (hk r (Tup.units _)) hcalls hΓ hΨ m) h
  | roAddr _ hk =>
    intro m ⟨p, hp, h⟩
    exact ⟨p, hp, wpRoInd_agree_of_callsOk (hk p ()) hcalls hΓ hΨ m h⟩
  | fnAddr _ hk =>
    intro m ⟨p, hp, h⟩
    exact ⟨p, hp, wpRoInd_agree_of_callsOk (hk p ()) hcalls hΓ hΨ m h⟩
  | load _ _ hk =>
    intro m ⟨v, hv, h⟩
    exact ⟨v, hv, wpRoInd_agree_of_callsOk (hk v ()) hcalls hΓ hΨ m h⟩
  | store _ _ hk =>
    intro m ⟨hok, h⟩
    exact ⟨hok, wpRoInd_agree_of_callsOk hk hcalls hΓ hΨ _ h⟩
  | call f _ hk =>
    intro m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hΓ f _ _ hcalls.1 _ m P E hG,
      fun r m' hr =>
        wpRoInd_agree_of_callsOk (hk r (Tup.units _)) hcalls.2 hΓ
          (fun as bs hs => hΨ as bs hs) m' (hP r m' hr), hE⟩
  | callTable tbl _ _ hk =>
    intro m ⟨f, hget, P, E, hG, hP, hE⟩
    exact ⟨f, hget, P, E, hΓ f _ _ (hcalls.1 f (List.mem_of_getElem? hget)) _ m P E hG,
      fun r m' hr =>
        wpRoInd_agree_of_callsOk (hk r (Tup.units _)) hcalls.2 hΓ
          (fun as bs hs => hΨ as bs hs) m' (hP r m' hr), hE⟩
  | callInd _ _ hk =>
    intro m ⟨P, E, hPsi, hP, hE⟩
    refine ⟨P, E, hΨ _ _ (by simp [exprHasIndSig]) _ _ m P E hPsi, ?_, hE⟩
    intro r m' hr
    exact wpRoInd_agree_of_callsOk (hk r (Tup.units _)) hcalls hΓ
      (fun as bs hs => hΨ as bs (by simp [exprHasIndSig]; exact Or.inr hs))
      m' (hP r m' hr)
  | @stackalloc _ _ size align _ _ _ k₁ _ hbody hk =>
    intro m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRoInd ro Γ Ψ Q X (k₁ res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          wpRoInd_agree_of_callsOk (hk res (Tup.units _)) hcalls.2 hΓ
            (fun as bs hs => hΨ as bs (by simp [exprHasIndSig]; exact Or.inr hs))
            m' hkr⟩
    exact wpRoInd_agree_of_callsOk (hbody p () done ()) hcalls.1 hΓ
      (fun as bs hs => hΨ as bs (by simp [exprHasIndSig]; exact Or.inl hs))
      m_all (h p bs hal hlen hdisj m_all hm done hdone0)
  | jnz _ ht he =>
    intro m h
    exact ⟨fun hc => wpRoInd_agree_of_callsOk ht hcalls.1 hΓ
        (fun as bs hs => hΨ as bs (by simp [exprHasIndSig]; exact Or.inl hs))
        m (h.1 hc),
      fun hc => wpRoInd_agree_of_callsOk he hcalls.2 hΓ
        (fun as bs hs => hΨ as bs (by simp [exprHasIndSig]; exact Or.inr hs))
        m (h.2 hc)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ h; exact h
  | group hb hk =>
    intro m h Js hc
    exact wpRoInd_agree_of_callsOk (hk Js (Tup.units _)) hcalls.2 hΓ
      (fun as bs hs => hΨ as bs (by simp [exprHasIndSig]; exact Or.inr hs)) m
      (h Js (closedRoInd_agree_of_callsOk (hb Js (Tup.units _)) hcalls.1 hΓ
        (fun as bs hs => hΨ as bs (by simp [exprHasIndSig]; exact Or.inl hs)) hc))

private theorem closedRoInd_agree_of_callsOk {ro : RoState} {Γ Γ' : Env} {Ψ Ψ' : CodeSpecEnv}
    {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
    {sig : List (List Ty)} {bs₁ : Blocks Val Cont rs sig}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
    (hwfb : WfB G D bs₁ bs₂) (hcalls : bs₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m P E, Γ f as bs xs m P E → Γ' f as bs xs m P E)
    (hΨ : ∀ (as bs : List Ty), blocksHasIndSig as bs bs₂ = true →
      ∀ p xs m P E, Ψ p as bs xs m P E → Ψ' p as bs xs m P E)
    {Js : Tup Cont sig} (hc : ClosedRoInd ro Γ' Ψ' Q X bs₁ Js) :
    ClosedRoInd ro Γ Ψ Q X bs₁ Js := by
  cases hwfb with
  | nil => trivial
  | cons hbh hbs =>
    exact ⟨fun xs m hwp =>
        hc.1 xs m (wpRoInd_agree_of_callsOk (hbh xs (Tup.units _)) hcalls.1 hΓ
          (fun as bs hs => hΨ as bs (by simp [blocksHasIndSig]; exact Or.inl hs)) m hwp),
      closedRoInd_agree_of_callsOk hbs hcalls.2 hΓ
        (fun as bs hs => hΨ as bs (by simp [blocksHasIndSig]; exact Or.inr hs)) hc.2⟩
end

/-- Sequential non-circular `Env` builder pairing each function `g` with `(codeSpecOfBounds ...)`
where `acc` contains strictly preceding callees `(pre.zipWith ...).reverse`. -/
@[expose] public def extendStratEnv (active : Fn → Bool) (ro : RoState) (indBudget : Nat)
    (acc : List (SigEntry × Nat)) (g : Fn) (Γ : Env) : Env :=
  if active g then
    fun nm as rs xs m Q X =>
      if h : nm = g.name ∧ as = g.as ∧ rs = g.rs then
        Func.wpRoInd ro Γ (codeSpecOfBounds ro Γ indBudget acc (fun _ _ _ _ _ _ _ => False))
          g.body (h.2.1 ▸ xs) m (fun r => Q (h.2.2 ▸ r)) X
      else Γ nm as rs xs m Q X
  else Γ

@[expose] public def stratChainAux (active : Fn → Bool) (ro : RoState) (indBudget : Nat) :
    List (Fn × Nat) → List (SigEntry × Nat) → Env → Env
  | [], _, Γ => Γ
  | (g, b) :: rest, acc, Γ =>
    stratChainAux active ro indBudget rest ((g.sig, b) :: acc)
      (extendStratEnv active ro indBudget acc g Γ)

/-- Active-predicate filter excluding `bssl_parse_tls13_sh_raw` so `[i64]` indirect calls in
`bssl_tls_seal_record`/`bssl_tls_open_record` (`[6×i64] → [i32]`) stay disjoint from active
postfix functions while every native/handshake entrypoint gets its `Func.wpRoInd` spec. -/
-- -- frontend-blocked [C0PP-GAP-005]: 9-fn exclusion until call-graph target-set stratification
@[expose] public def bsslStratActive (g : Fn) : Bool :=
  !(["bssl_parse_tls13_sh_raw", "bssl_x509_extract_ed25519_cert",
     "bssl_tls13_build_client_hello_rec", "srv_append_sealed",
     "bssl_parse_tls13_ch_raw", "bssl_emit_tls13_sh_rec",
     "bssl_srv_send_flight", "srv_send_hrr",
     "bssl_tls13_server_init"].contains g.name)

/-- Unified stratified `Env` for any BoringSSL module `M` (`<= std3`, zero per-function bloat). -/
@[expose] public def bsslStratEnv (M : Module) (indBudget : Nat) (bounds : List (Sym × Nat))
    (ro : RoState) : Env :=
  stratChainAux bsslStratActive ro indBudget (M.fns.zip (bounds.map Prod.snd)) []
    (fun _ _ _ _ _ _ _ => False)

private theorem extendStratEnv_mono (active : Fn → Bool) (ro : RoState) (indBudget : Nat)
    (acc : List (SigEntry × Nat)) (g : Fn) (Γ : Env)
    (hempty : ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → False) :
    ∀ nm as rs xs m Q X, Γ nm as rs xs m Q X →
      extendStratEnv active ro indBudget acc g Γ nm as rs xs m Q X := by
  intro nm as rs xs m Q X h
  dsimp only [extendStratEnv]
  by_cases ha : active g = true
  · simp only [ha, ↓reduceIte]
    split
    · next hEq =>
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact absurd h (hempty xs m Q X)
    · exact h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    exact h

private theorem stratChainAux_notin (active : Fn → Bool) (ro : RoState) (indBudget : Nat) :
    ∀ (ps : List (Fn × Nat)) (acc : List (SigEntry × Nat)) (Γ : Env)
      (nm : Sym) (as rs : List Ty),
      nm ∉ ps.map (fun p => p.1.name) →
      stratChainAux active ro indBudget ps acc Γ nm as rs = Γ nm as rs
  | [], _, _, _, _, _, _ => rfl
  | (g, b) :: rest, acc, Γ, nm, as, rs, hni => by
    have hnx : nm ≠ g.name ∧ nm ∉ rest.map (fun p => p.1.name) := by
      simpa [List.map_cons, List.mem_cons, not_or] using hni
    change stratChainAux active ro indBudget rest ((g.sig, b) :: acc)
        (extendStratEnv active ro indBudget acc g Γ) nm as rs = Γ nm as rs
    rw [stratChainAux_notin active ro indBudget rest _ _ nm as rs hnx.2]
    dsimp only [extendStratEnv]
    split <;> funext a b c d <;> simp [hnx.1]

private theorem stratChainAux_mono (active : Fn → Bool) (ro : RoState) (indBudget : Nat) :
    ∀ (ps : List (Fn × Nat)) (acc : List (SigEntry × Nat)) (Γ : Env),
      (ps.map (fun p => p.1.name)).Nodup →
      (∀ p ∈ ps, ∀ xs m Q X, Γ p.1.name p.1.as p.1.rs xs m Q X → False) →
      (∀ nm as rs xs m Q X, Γ nm as rs xs m Q X →
        stratChainAux active ro indBudget ps acc Γ nm as rs xs m Q X)
  | [], _, _, _, _ => fun _ _ _ _ _ _ _ h => h
  | (g, b) :: rest, acc, Γ, hnd, hempty => by
    have hnd' := List.nodup_cons.mp hnd
    have hmono1 := extendStratEnv_mono active ro indBudget acc g Γ
      (hempty (g, b) List.mem_cons_self)
    have hempty' : ∀ p ∈ rest, ∀ xs m Q X,
        extendStratEnv active ro indBudget acc g Γ p.1.name p.1.as p.1.rs xs m Q X → False := by
      intro p hp xs m Q X hex
      dsimp only [extendStratEnv] at hex
      split at hex
      · split at hex
        · next hEq =>
          exact hnd'.1 (by simpa [hEq.1] using List.mem_map_of_mem (f := fun q => q.1.name) hp)
        · exact hempty p (List.mem_cons_of_mem _ hp) xs m Q X hex
      · exact hempty p (List.mem_cons_of_mem _ hp) xs m Q X hex
    have ih := stratChainAux_mono active ro indBudget rest ((g.sig, b) :: acc)
      (extendStratEnv active ro indBudget acc g Γ) hnd'.2 hempty'
    exact fun nm as rs xs m Q X h => ih nm as rs xs m Q X (hmono1 nm as rs xs m Q X h)

private theorem codeSpecOfBounds_mono_env {ro : RoState} {Γ₁ Γ₂ : Env} {indBudget : Nat}
    {entries : List (SigEntry × Nat)} {Ψ_ext : CodeSpecEnv}
    (hle : ∀ nm as rs xs m Q X, Γ₁ nm as rs xs m Q X → Γ₂ nm as rs xs m Q X) :
    ∀ p as bs xs m Q X,
      codeSpecOfBounds ro Γ₁ indBudget entries Ψ_ext p as bs xs m Q X →
      codeSpecOfBounds ro Γ₂ indBudget entries Ψ_ext p as bs xs m Q X := by
  intro p as bs xs m Q X h
  rcases h with hf | ⟨e, hm, h1, h2, h3, h4, hG⟩
  · exact Or.inl hf
  · exact Or.inr ⟨e, hm, h1, h2, h3, h4, hle _ _ _ _ _ _ _ hG⟩

private theorem stratChainAux_append (active : Fn → Bool) (ro : RoState) (indBudget : Nat) :
    ∀ (l1 l2 : List (Fn × Nat)) (acc : List (SigEntry × Nat)) (Γ : Env),
      stratChainAux active ro indBudget (l1 ++ l2) acc Γ =
      stratChainAux active ro indBudget l2 (l1.reverse.map (fun p => (p.1.sig, p.2)) ++ acc)
        (stratChainAux active ro indBudget l1 acc Γ)
  | [], _, _, _ => rfl
  | (g, b) :: gs, l2, acc, Γ => by
    simp only [List.cons_append, stratChainAux, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc]
    exact stratChainAux_append active ro indBudget gs l2 ((g.sig, b) :: acc) _

/-- Decidable check that for every `[i64]`-returning function `f`, no suffix function `g` with
`active g = true` shares an indirect-call signature `(as, bs) ∈ fnIndSigs f`. -/
@[expose] public def moduleIndPostSigDisjoint (active : Fn → Bool) : List Fn → Bool
  | [] => true
  | f :: post =>
    let okHere :=
      if f.rs == [i64] then
        if exprHasAnyIndSig (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as)) then
          let indSigs := fnIndSigs f
          (f :: post).all fun g => !active g || !indSigs.contains (g.as, g.rs)
        else true
      else true
    okHere && moduleIndPostSigDisjoint active post

private theorem moduleIndPostSigDisjoint_split (active : Fn → Bool) :
    ∀ (fns pre post : List Fn) (f : Fn),
      moduleIndPostSigDisjoint active fns = true →
      fns = pre ++ f :: post → f.rs = [i64] →
      ∀ g ∈ f :: post, active g = true → (g.as, g.rs) ∉ fnIndSigs f
  | [], pre, _, _, _, h, _ => by cases pre <;> simp at h
  | x :: xs, pre, post, f, hd, hsp, hrs => by
    simp only [moduleIndPostSigDisjoint, Bool.and_eq_true] at hd
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      simp only [hrs, beq_self_eq_true, ↓reduceIte] at hd
      intro g hg hact hmem
      have hany := exprHasAnyIndSig_of_mem_fnIndSigs x g.as g.rs hmem
      have hall := hd.1
      simp only [hany, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
      rcases hall g hg with hnot | hnoc
      · simp [hact] at hnot
      · have hcon : (fnIndSigs x).contains (g.as, g.rs) = true := List.contains_iff_mem.mpr hmem
        rw [hcon] at hnoc
        exact Bool.noConfusion hnoc
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hsp
      rcases hsp with ⟨rfl, htail⟩
      exact moduleIndPostSigDisjoint_split active xs ys post f hd.2 htail hrs

/-- One-shot generic proof of BOTH `StratifiedFnsOk` and `StratifiedBodyOk` for `bsslStratEnv M`. -/
public theorem bsslStrat_fns_and_body_ok (M : Module) (indBudget : Nat) (bounds : List (Sym × Nat))
    (hnd : (M.fns.map Fn.name).Nodup)
    (hlen : bounds.length = M.fns.length)
    (hwfCalls : ∀ pre f post, M.fns = pre ++ f :: post → f.Wf ∧ f.callsOk (pre.map Fn.sig) [])
    (hdisjPost : moduleIndPostSigDisjoint bsslStratActive M.fns = true)
    (hno_sh : M.fns.all (fun g => bsslStratActive g || !(g.rs == [i64])) = true) :
    StratifiedFnsOk M (bsslStratEnv M indBudget bounds) indBudget bounds ∧
    StratifiedBodyOk M (bsslStratEnv M indBudget bounds) indBudget bounds := by
  have hbsLen : (bounds.map Prod.snd).length = M.fns.length := by simp [hlen]
  have hchainFns : ∀ (ro : RoState) (pre post : List Fn) (f : Fn),
      M.fns = pre ++ f :: post →
      ∃ Γ_pre acc_pre,
        acc_pre = (pre.zipWith (fun g b => (g.sig, b))
          ((bounds.map Prod.snd).take pre.length)).reverse ∧
        (∀ g ∈ pre, (bsslStratEnv M indBudget bounds ro) g.name g.as g.rs =
          Γ_pre g.name g.as g.rs) ∧
        (∀ nm as rs xs m Q X, Γ_pre nm as rs xs m Q X →
          bsslStratEnv M indBudget bounds ro nm as rs xs m Q X) ∧
        (∀ g ∈ f :: post, bsslStratActive g = false →
          ∀ xs m Q X, bsslStratEnv M indBudget bounds ro g.name g.as g.rs xs m Q X → False) ∧
        bsslStratEnv M indBudget bounds ro f.name f.as f.rs =
          extendStratEnv bsslStratActive ro indBudget acc_pre f Γ_pre f.name f.as f.rs := by
    intro ro pre post f hsp
    have hsplitLen : pre.length + (f :: post).length = (bounds.map Prod.snd).length := by
      rw [hbsLen, hsp, List.length_append]
    have hzip : M.fns.zip (bounds.map Prod.snd) =
        pre.zip ((bounds.map Prod.snd).take pre.length) ++
          (f :: post).zip ((bounds.map Prod.snd).drop pre.length) := by
      rw [hsp]
      have htakeLen : pre.length = ((bounds.map Prod.snd).take pre.length).length := by
        simp; omega
      have hzipApp := List.zip_append (l₁ := pre) (r₁ := f :: post)
        (l₂ := (bounds.map Prod.snd).take pre.length)
        (r₂ := (bounds.map Prod.snd).drop pre.length) htakeLen
      simpa [List.take_append_drop] using hzipApp
    have hbdDrop : ∃ bf btail, (bounds.map Prod.snd).drop pre.length = bf :: btail := by
      cases h : (bounds.map Prod.snd).drop pre.length with
      | nil =>
        have hlenD := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at hlenD
        simp only [List.length_cons] at hsplitLen; omega
      | cons bf btail => exact ⟨bf, btail, rfl⟩
    obtain ⟨bf, btail, hbdDrop⟩ := hbdDrop
    let Γ_pre := stratChainAux bsslStratActive ro indBudget
      (pre.zip ((bounds.map Prod.snd).take pre.length)) [] (fun _ _ _ _ _ _ _ => False)
    let acc_pre := (pre.zip ((bounds.map Prod.snd).take pre.length)).reverse.map
      (fun p => (p.1.sig, p.2))
    refine ⟨Γ_pre, acc_pre, ?_, ?_, ?_, ?_, ?_⟩
    · simp [acc_pre, List.map_reverse, List.zip_eq_zipWith, List.map_zipWith]
    · intro g hg
      have hg_notin_tail : g.name ∉ ((f :: post).zip (bf :: btail)).map (fun p => p.1.name) := by
        have h1 : (pre.map Fn.name ++ (f :: post).map Fn.name).Nodup := by
          simpa [hsp, List.map_append] using hnd
        have hdisj := (List.nodup_append.mp h1).2.2
        have hg_notin_fp : g.name ∉ (f :: post).map Fn.name :=
          fun hm => hdisj g.name (List.mem_map_of_mem hg) g.name hm rfl
        intro hm
        exact hg_notin_fp (by
          obtain ⟨p, hp, hpn⟩ := List.mem_map.mp hm
          exact hpn ▸ List.mem_map_of_mem (List.of_mem_zip hp).1)
      have hfull_eq : bsslStratEnv M indBudget bounds ro =
          stratChainAux bsslStratActive ro indBudget ((f :: post).zip (bf :: btail))
            acc_pre Γ_pre := by
        dsimp only [bsslStratEnv]
        rw [hzip, hbdDrop, stratChainAux_append]
        simp only [List.append_nil]
        rfl
      rw [hfull_eq, stratChainAux_notin _ _ _ _ _ _ _ _ _ hg_notin_tail]
    · have hnd_tail : (((f :: post).zip (bf :: btail)).map (fun p => p.1.name)).Nodup := by
        have h1 : (pre.map Fn.name ++ (f :: post).map Fn.name).Nodup := by
          simpa [hsp, List.map_append] using hnd
        have hnd_fp := (List.nodup_append.mp h1).2.1
        have hmap_sub : ∀ l₁ l₂, (List.zip l₁ l₂).map (fun p : Fn × Nat => p.1.name) =
            (l₁.take l₂.length).map Fn.name := by
          intro l₁; induction l₁ with
          | nil => intro _; simp
          | cons a as ih => intro l₂; cases l₂ <;> simp [ih]
        rw [hmap_sub]
        have htake_fp : (f :: post).take (bf :: btail).length = f :: post := by
          apply List.take_of_length_le
          have hdl := congrArg List.length hbdDrop
          simp only [List.length_drop] at hdl; omega
        rwa [htake_fp]
      have hempty_tail : ∀ p ∈ (f :: post).zip (bf :: btail),
          ∀ xs m Q X, Γ_pre p.1.name p.1.as p.1.rs xs m Q X → False := by
        intro p hp xs m Q X hgp
        have hp_notin_pre : p.1.name ∉ (pre.zip ((bounds.map Prod.snd).take pre.length)).map
            (fun q => q.1.name) := by
          have h1 : (pre.map Fn.name ++ (f :: post).map Fn.name).Nodup := by
            simpa [hsp, List.map_append] using hnd
          have hdisj := (List.nodup_append.mp h1).2.2
          intro hm
          obtain ⟨q, hq, hqn⟩ := List.mem_map.mp hm
          exact hdisj q.1.name (List.mem_map_of_mem (List.of_mem_zip hq).1)
            p.1.name (List.mem_map_of_mem (List.of_mem_zip hp).1) hqn
        have hpre_bot := stratChainAux_notin bsslStratActive ro indBudget
          (pre.zip ((bounds.map Prod.snd).take pre.length)) []
          (fun _ _ _ _ _ _ _ => False) p.1.name p.1.as p.1.rs hp_notin_pre
        dsimp only [Γ_pre] at hgp
        rw [hpre_bot] at hgp
        exact hgp
      have hfull_eq : bsslStratEnv M indBudget bounds ro =
          stratChainAux bsslStratActive ro indBudget ((f :: post).zip (bf :: btail))
            acc_pre Γ_pre := by
        dsimp only [bsslStratEnv]
        rw [hzip, hbdDrop, stratChainAux_append]
        simp only [List.append_nil]
        rfl
      rw [hfull_eq]
      exact stratChainAux_mono bsslStratActive ro indBudget ((f :: post).zip (bf :: btail))
        acc_pre Γ_pre hnd_tail hempty_tail
    · intro g hg hact xs m Q X hgin
      obtain ⟨pre_g, post_g, hsp_g⟩ := List.append_of_mem (List.mem_append_right pre hg)
      rw [← hsp] at hsp_g
      have hlen_g : pre_g.length + (g :: post_g).length = (bounds.map Prod.snd).length := by
        rw [hbsLen, hsp_g, List.length_append]
      have hzip_g : M.fns.zip (bounds.map Prod.snd) =
          pre_g.zip ((bounds.map Prod.snd).take pre_g.length) ++
            (g :: post_g).zip ((bounds.map Prod.snd).drop pre_g.length) := by
        rw [hsp_g]
        have htl : pre_g.length = ((bounds.map Prod.snd).take pre_g.length).length := by
          simp; omega
        simpa [List.take_append_drop] using (List.zip_append (l₁ := pre_g) (r₁ := g :: post_g)
          (l₂ := (bounds.map Prod.snd).take pre_g.length)
          (r₂ := (bounds.map Prod.snd).drop pre_g.length) htl)
      cases hd_g : (bounds.map Prod.snd).drop pre_g.length with
      | nil =>
        have hl := congrArg List.length hd_g
        simp only [List.length_drop, List.length_nil] at hl
        simp only [List.length_cons] at hlen_g; omega
      | cons bg btail_g =>
        have hfull_g : bsslStratEnv M indBudget bounds ro =
            stratChainAux bsslStratActive ro indBudget ((g :: post_g).zip (bg :: btail_g))
              ((pre_g.zip ((bounds.map Prod.snd).take pre_g.length)).reverse.map
                (fun p => (p.1.sig, p.2)))
              (stratChainAux bsslStratActive ro indBudget
                (pre_g.zip ((bounds.map Prod.snd).take pre_g.length)) []
                (fun _ _ _ _ _ _ _ => False)) := by
          dsimp only [bsslStratEnv]
          rw [hzip_g, hd_g, stratChainAux_append]
          simp only [List.append_nil]
        have hg_notin_pg : g.name ∉ (post_g.zip btail_g).map (fun p => p.1.name) := by
          have h1 : (pre_g.map Fn.name ++ (g :: post_g).map Fn.name).Nodup := by
            simpa [hsp_g, List.map_append] using hnd
          have hnd_g := List.nodup_cons.mp (List.nodup_append.mp h1).2.1
          intro hm
          obtain ⟨q, hq, hqn⟩ := List.mem_map.mp hm
          exact hnd_g.1 (hqn ▸ List.mem_map_of_mem (List.of_mem_zip hq).1)
        have hg_notin_pre : g.name ∉
            (pre_g.zip ((bounds.map Prod.snd).take pre_g.length)).map (fun p => p.1.name) := by
          have h1 : (pre_g.map Fn.name ++ (g :: post_g).map Fn.name).Nodup := by
            simpa [hsp_g, List.map_append] using hnd
          have hdisj := (List.nodup_append.mp h1).2.2
          intro hm
          obtain ⟨q, hq, hqn⟩ := List.mem_map.mp hm
          exact hdisj q.1.name (List.mem_map_of_mem (List.of_mem_zip hq).1)
            g.name (List.mem_map_of_mem List.mem_cons_self) hqn
        rw [hfull_g, List.zip_cons_cons] at hgin
        change stratChainAux bsslStratActive ro indBudget (post_g.zip btail_g) _
          (extendStratEnv bsslStratActive ro indBudget _ g _) g.name g.as g.rs xs m Q X at hgin
        rw [stratChainAux_notin bsslStratActive ro indBudget (post_g.zip btail_g) _ _
          g.name g.as g.rs hg_notin_pg] at hgin
        dsimp only [extendStratEnv] at hgin
        simp only [hact] at hgin
        have hpre_g_bot := stratChainAux_notin bsslStratActive ro indBudget
          (pre_g.zip ((bounds.map Prod.snd).take pre_g.length)) []
          (fun _ _ _ _ _ _ _ => False) g.name g.as g.rs hg_notin_pre
        change stratChainAux bsslStratActive ro indBudget
          (pre_g.zip ((bounds.map Prod.snd).take pre_g.length)) []
          (fun _ _ _ _ _ _ _ => False) g.name g.as g.rs xs m Q X at hgin
        rw [hpre_g_bot] at hgin
        exact hgin
    · have hfull_eq : bsslStratEnv M indBudget bounds ro =
          stratChainAux bsslStratActive ro indBudget ((f :: post).zip (bf :: btail))
            acc_pre Γ_pre := by
        dsimp only [bsslStratEnv]
        rw [hzip, hbdDrop, stratChainAux_append]
        simp only [List.append_nil]
        rfl
      have hf_notin_post : f.name ∉ (post.zip btail).map (fun p => p.1.name) := by
        have h1 : (pre.map Fn.name ++ (f :: post).map Fn.name).Nodup := by
          simpa [hsp, List.map_append] using hnd
        have hnd_f := List.nodup_cons.mp (List.nodup_append.mp h1).2.1
        intro hm
        obtain ⟨q, hq, hqn⟩ := List.mem_map.mp hm
        exact hnd_f.1 (hqn ▸ List.mem_map_of_mem (List.of_mem_zip hq).1)
      rw [hfull_eq, List.zip_cons_cons]
      change stratChainAux bsslStratActive ro indBudget (post.zip btail) ((f.sig, bf) :: acc_pre)
          (extendStratEnv bsslStratActive ro indBudget acc_pre f Γ_pre) f.name f.as f.rs = _
      exact stratChainAux_notin bsslStratActive ro indBudget (post.zip btail) _ _
        f.name f.as f.rs hf_notin_post
  constructor
  · intro ro _ pre f post hsp
    obtain ⟨hwf, _⟩ := hwfCalls pre f post hsp
    refine ⟨hwf, fun xs m P E hf_in => ?_⟩
    obtain ⟨Γ_pre, acc_pre, hacc, _, hmono, hinact, hfeq⟩ := hchainFns ro pre post f hsp
    rw [hfeq] at hf_in
    dsimp only [extendStratEnv] at hf_in
    by_cases hact_f : bsslStratActive f = true
    · simp only [hact_f, ↓reduceIte, and_self, ↓reduceDIte] at hf_in
      refine wpRoInd_conseq (RoState.CodeExtends.refl ro) hmono ?_
        (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hf_in
      intro p as bs ys m' Q' X' hPsi
      rw [hacc] at hPsi
      simpa [List.map_take] using codeSpecOfBounds_mono_env hmono p as bs ys m' Q' X' hPsi
    · have hact_false : bsslStratActive f = false := Bool.eq_false_iff.mpr hact_f
      simp only [hact_false, Bool.false_eq_true, ↓reduceIte] at hf_in
      exact False.elim (hinact f List.mem_cons_self hact_false xs m P E (hmono _ _ _ _ _ _ _ hf_in))
  · intro fn as body hmem ro _ xs m Q hwp
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
    let f : Fn := ⟨fn, as, [i64], body⟩
    obtain ⟨hwf, hcalls⟩ := hwfCalls pre f post hsp
    obtain ⟨Γ_pre, acc_pre, hacc, hpre_eq, _, hinact, hfeq⟩ := hchainFns ro pre post f hsp
    have hmem_fn : f ∈ M.fns := hsp ▸ List.mem_append_right _ List.mem_cons_self
    have hactive_f : bsslStratActive f = true := by
      have h1 := List.all_eq_true.mp hno_sh f hmem_fn
      simpa [f] using h1
    rw [hfeq]
    dsimp only [extendStratEnv]
    simp only [hactive_f, ↓reduceIte, and_self, ↓reduceDIte]
    have hΓ_ok : ∀ g gs grs, (g, gs, grs) ∈ pre.map Fn.sig →
        ∀ ys m' P' E', bsslStratEnv M indBudget bounds ro g gs grs ys m' P' E' →
          Γ_pre g gs grs ys m' P' E' := by
      intro g gs grs hmem_sig ys m' P' E' hg_in
      obtain ⟨g0, hg0, hsig⟩ := List.mem_map.mp hmem_sig
      have hsig' : g0.name = g ∧ g0.as = gs ∧ g0.rs = grs := by
        cases hsig; exact ⟨rfl, rfl, rfl⟩
      rcases hsig' with ⟨rfl, rfl, rfl⟩
      rw [hpre_eq g0 hg0] at hg_in
      exact hg_in
    have hΨ_ok : ∀ (cs ds : List Ty),
        exprHasIndSig cs ds (body (fun _ => Unit) (fun _ => Unit) (Tup.units as)) = true →
        ∀ p ys m' P' E',
          stratifiedCodeSpec M (bsslStratEnv M indBudget bounds) indBudget bounds ro
            p cs ds ys m' P' E' →
          codeSpecOfBounds ro Γ_pre indBudget acc_pre (fun _ _ _ _ _ _ _ => False)
            p cs ds ys m' P' E' := by
      intro cs ds hindSig p ys m' P' E' hspec
      rcases hspec with hf | ⟨e, he_mem, had, hcs_eq, hds_eq, hle, hG⟩
      · exact False.elim hf
      · have he_zip : e ∈ (M.fns.zip (bounds.map Prod.snd)).map (fun q => (q.1.sig, q.2)) := by
          have hrev := List.mem_reverse.mp he_mem
          have hzw : M.fns.zipWith (fun g b => (g.sig, b)) (bounds.map Prod.snd) =
              (M.fns.zip (bounds.map Prod.snd)).map (fun q => (q.1.sig, q.2)) := by
            rw [List.zip_eq_zipWith, List.map_zipWith]
          rwa [← hzw]
        have htl_len : pre.length = ((bounds.map Prod.snd).take pre.length).length := by
          rw [List.length_take, List.length_map]
          have hle : pre.length ≤ bounds.length := by
            rw [hlen, hsp, List.length_append]; omega
          omega
        have hzip_sp : M.fns.zip (bounds.map Prod.snd) =
            pre.zip ((bounds.map Prod.snd).take pre.length) ++
              (f :: post).zip ((bounds.map Prod.snd).drop pre.length) := by
          rw [hsp]
          simpa [List.take_append_drop] using (List.zip_append (l₁ := pre) (r₁ := f :: post)
            (l₂ := (bounds.map Prod.snd).take pre.length)
            (r₂ := (bounds.map Prod.snd).drop pre.length) htl_len)
        rw [hzip_sp, List.map_append, List.mem_append] at he_zip
        rcases he_zip with hpre_mem | hpost_mem
        · obtain ⟨q, hq, he_eq⟩ := List.mem_map.mp hpre_mem
          subst he_eq
          have gmem := (List.of_mem_zip hq).1
          have has_eq : q.1.as = cs := had
          have hrs_eq : q.1.rs = ds := hcs_eq
          cases has_eq; cases hrs_eq
          dsimp only [Fn.sig] at hG
          rw [hpre_eq q.1 gmem] at hG
          refine Or.inr ⟨(q.1.sig, q.2), ?_, had, hcs_eq, hds_eq, hle, hG⟩
          rw [hacc]
          have hzw_pre : pre.zipWith (fun g b => (g.sig, b))
              ((bounds.map Prod.snd).take pre.length) =
              (pre.zip ((bounds.map Prod.snd).take pre.length)).map (fun r => (r.1.sig, r.2)) := by
            rw [List.zip_eq_zipWith, List.map_zipWith]
          rw [hzw_pre, List.mem_reverse]
          exact List.mem_map_of_mem hq
        · obtain ⟨q, hq, he_eq⟩ := List.mem_map.mp hpost_mem
          subst he_eq
          have gmem := (List.of_mem_zip hq).1
          by_cases hact : bsslStratActive q.1 = true
          · exfalso
            have hind_mem := exprHasIndSig_mem_fnIndSigs f cs ds hindSig
            have hdisj := moduleIndPostSigDisjoint_split bsslStratActive M.fns pre post f
              hdisjPost hsp rfl q.1 gmem hact
            have has_eq : q.1.as = cs := had
            have hrs_eq : q.1.rs = ds := hcs_eq
            have hsig_eq : (q.1.as, q.1.rs) = (cs, ds) := Prod.ext has_eq hrs_eq
            exact hdisj (hsig_eq ▸ hind_mem)
          · have hfalse : bsslStratActive q.1 = false := Bool.eq_false_iff.mpr hact
            have has_eq : q.1.as = cs := had
            have hrs_eq : q.1.rs = ds := hcs_eq
            cases has_eq; cases hrs_eq
            have hg_bot := hinact q.1 gmem hfalse ys m' P' E'
            exact False.elim (hg_bot hG)
    exact wpRoInd_agree_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units as))
      hcalls hΓ_ok hΨ_ok m hwp

private theorem hs_fsm_mem_full {g : Fn} (hg : g ∈ bssl_hs_fsm_fns) :
    g ∈ bsslTls13FullMod.fns := by
  simp only [bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns, List.mem_append]
  exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hg)))))

private theorem bsslTls13NativeMod_wf_calls :
    ∀ pre f post, bsslTls13NativeMod.fns = pre ++ f :: post →
      f.Wf ∧ f.callsOk (pre.map Fn.sig) [] := by
  intro pre f post hsp
  have hfull_eq : bsslTls13NativeMod.fns = bsslTls13FullMod.fns ++
      [bsslNativeExpectFlightFn, bsslNativeExpectFlightIndFn,
       bsslNativeExpectFnAddrFn, bsslNativeHsProbeFn] := rfl
  rw [hfull_eq] at hsp
  by_cases hlt : pre.length < bsslTls13FullMod.fns.length
  · obtain ⟨post₀, hsp₀⟩ := list_append_split_left hsp hlt
    obtain ⟨hwf, hcalls, _⟩ := bsslTls13FullMod_calls_ro_wf_ok pre f post₀ hsp₀
    exact ⟨hwf, hcalls⟩
  · obtain ⟨rem, rfl, hsuf⟩ := list_append_split_right hsp (Nat.le_of_not_lt hlt)
    have hm_expect : ("bssl_tls13_expect_flight", [i64], [i32]) ∈
        bsslTls13FullMod.fns.map Fn.sig :=
      List.mem_map_of_mem (hs_fsm_mem_full (g := bsslExpectFlightFn) (by
        dsimp only [bsslExpectFlightFn, bssl_hs_fsm_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    have hm_hsexp : ("hs_expect_flight", [i64], [i32]) ∈
        bsslTls13FullMod.fns.map Fn.sig :=
      List.mem_map_of_mem (hs_fsm_mem_full (g := bsslHsExpectFlightFn) (by
        dsimp only [bsslHsExpectFlightFn, bssl_hs_fsm_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    have hm_pm : ("bssl_tls13_protocol_method", [], [i64]) ∈
        bsslTls13FullMod.fns.map Fn.sig :=
      List.mem_map_of_mem (hs_fsm_mem_full (g := bsslTls13ProtocolMethodFn) (by
        dsimp only [bsslTls13ProtocolMethodFn, bssl_hs_fsm_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    have hm_hsrun : ("bssl_ssl_run_handshake", [i64, i64, i64, i64, i64], [i32]) ∈
        bsslTls13FullMod.fns.map Fn.sig :=
      List.mem_map_of_mem (hs_fsm_mem_full (g := bsslSslRunHandshakeFn) (by
        dsimp only [bsslSslRunHandshakeFn, bssl_hs_fsm_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    have hm_xm : ("bssl_default_x509_method", [], [i64]) ∈
        bsslTls13FullMod.fns.map Fn.sig :=
      List.mem_map_of_mem (hs_fsm_mem_full (g := bsslDefaultX509MethodFn) (by
        dsimp only [bsslDefaultX509MethodFn, bssl_hs_fsm_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    cases rem with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsuf
      rcases hsuf with ⟨hfn, _⟩
      subst hfn
      refine ⟨bsslNativeExpectFlight_wf, ?_⟩
      simp only [Fn.callsOk, Expr.callsOk, bsslNativeExpectFlightFn, bsslNativeExpectFlightBody,
        List.map_append]
      exact ⟨List.mem_append_left _ hm_expect, trivial⟩
    | cons r1 rs1 =>
      cases rs1 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
        rcases hsuf with ⟨_, hfn, _⟩
        subst hfn
        refine ⟨bsslNativeExpectFlightInd_wf, ?_⟩
        simp only [Fn.callsOk, Expr.callsOk, bsslNativeExpectFlightIndFn,
          bsslNativeExpectFlightIndBody, List.map_append]
        exact ⟨List.mem_append_left _ hm_pm, List.mem_append_left _ hm_hsexp, trivial⟩
      | cons r2 rs2 =>
        cases rs2 with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
          rcases hsuf with ⟨_, _, hfn, _⟩
          subst hfn
          refine ⟨bsslNativeExpectFnAddr_wf, ?_⟩
          simp [Fn.callsOk, Expr.callsOk, bsslNativeExpectFnAddrFn, bsslNativeExpectFnAddrBody]
        | cons r3 rs3 =>
          cases rs3 with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
            rcases hsuf with ⟨_, _, _, hfn, _⟩
            subst hfn
            refine ⟨bsslNativeHsProbe_wf, ?_⟩
            simp only [Fn.callsOk, Expr.callsOk, bsslNativeHsProbeFn, bsslNativeHsProbeBody,
              List.map_append]
            exact ⟨List.mem_append_left _ hm_pm, List.mem_append_left _ hm_hsrun,
              ⟨List.mem_append_left _ hm_xm, trivial, trivial⟩, trivial⟩
          | cons _ _ =>
            have hlen := congrArg List.length hsuf
            simp at hlen

private theorem bsslTls13ArmPureMod_noCallee :
    (bsslTls13FullMod.fns.filter fun f => !bsslRelocDependentNames.contains f.name).all
      (fun f => exprNoCallee bsslRelocDependentNames
        (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))) = true := by
  t_kernel_rfl

private theorem bsslTls13ArmPureMod_wf_calls :
    ∀ pre f post, bsslTls13ArmPureMod.fns = pre ++ f :: post →
      f.Wf ∧ f.callsOk (pre.map Fn.sig) [] := by
  intro pre f post hsp
  let pKeep : Fn → Bool := fun f => !bsslRelocDependentNames.contains f.name
  have hfull_eq : bsslTls13ArmPureMod.fns = bsslTls13FullMod.fns.filter pKeep ++
      [bsslNativeExpectFlightFn, bsslNativeExpectFnAddrFn] := rfl
  rw [hfull_eq] at hsp
  by_cases hlt : pre.length < (bsslTls13FullMod.fns.filter pKeep).length
  · obtain ⟨post₀, hsp₀⟩ := list_append_split_left hsp hlt
    obtain ⟨pre₀, post₁, hsp_full, hflt_pre⟩ := list_filter_split_prefix pKeep
      bsslTls13FullMod.fns pre post₀ f hsp₀
    obtain ⟨hwf, hcalls, _⟩ := bsslTls13FullMod_calls_ro_wf_ok pre₀ f post₁ hsp_full
    refine ⟨hwf, ?_⟩
    have hf_kept : f ∈ bsslTls13FullMod.fns.filter pKeep := by
      rw [hsp₀]; exact List.mem_append_right _ List.mem_cons_self
    have hno := List.all_eq_true.mp bsslTls13ArmPureMod_noCallee f hf_kept
    refine expr_callsOk_filter bsslRelocDependentNames (fun s hs hnot => ?_) _ hno hcalls
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
    have hnot' : bsslRelocDependentNames.contains g.name = false := hnot
    have hpg : pKeep g = true := by dsimp only [pKeep]; rw [hnot']; rfl
    have hg_flt : g ∈ pre := by
      rw [← hflt_pre]
      exact List.mem_filter.mpr ⟨hg, hpg⟩
    exact List.mem_map_of_mem hg_flt
  · obtain ⟨rem, rfl, hsuf⟩ := list_append_split_right hsp (Nat.le_of_not_lt hlt)
    have hm_expect : ("bssl_tls13_expect_flight", [i64], [i32]) ∈
        (bsslTls13FullMod.fns.filter pKeep).map Fn.sig :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hs_fsm_mem_full (g := bsslExpectFlightFn) (by
        dsimp only [bsslExpectFlightFn, bssl_hs_fsm_fns]
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem), by decide⟩)
    cases rem with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsuf
      rcases hsuf with ⟨hfn, _⟩
      subst hfn
      refine ⟨bsslNativeExpectFlight_wf, ?_⟩
      simp only [Fn.callsOk, Expr.callsOk, bsslNativeExpectFlightFn, bsslNativeExpectFlightBody,
        List.map_append]
      exact ⟨List.mem_append_left _ hm_expect, trivial⟩
    | cons r1 rs1 =>
      cases rs1 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
        rcases hsuf with ⟨_, hfn, _⟩
        subst hfn
        refine ⟨bsslNativeExpectFnAddr_wf, ?_⟩
        simp [Fn.callsOk, Expr.callsOk, bsslNativeExpectFnAddrFn, bsslNativeExpectFnAddrBody]
      | cons _ _ =>
        have hlen := congrArg List.length hsuf
        simp at hlen

public theorem bsslTls13NativeMod_indPostSigDisjoint :
    moduleIndPostSigDisjoint bsslStratActive bsslTls13NativeMod.fns = true := by
  t_kernel_rfl

public theorem bsslTls13NativeMod_noSh :
    bsslTls13NativeMod.fns.all (fun g => bsslStratActive g || !(g.rs == [i64])) = true := by
  t_kernel_rfl

public theorem bsslTls13ArmPureMod_indPostSigDisjoint :
    moduleIndPostSigDisjoint bsslStratActive bsslTls13ArmPureMod.fns = true := by
  t_kernel_rfl

public theorem bsslTls13ArmPureMod_noSh :
    bsslTls13ArmPureMod.fns.all (fun g => bsslStratActive g || !(g.rs == [i64])) = true := by
  t_kernel_rfl

/-- Stratified certification bundle for `bsslTls13NativeMod` under any compiled `bounds`. -/
public theorem bsslTls13NativeMod_strat_ok (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    StratifiedFnsOk bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds) indBudget bounds ∧
    StratifiedBodyOk bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds) indBudget bounds :=
  bsslStrat_fns_and_body_ok bsslTls13NativeMod indBudget bounds
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13NativeMod_allNamesNodup).1).1
    hlen bsslTls13NativeMod_wf_calls bsslTls13NativeMod_indPostSigDisjoint
    bsslTls13NativeMod_noSh

/-- Stratified certification bundle for `bsslTls13ArmPureMod` under any compiled `bounds`. -/
public theorem bsslTls13ArmPureMod_strat_ok (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13ArmPureMod.fns.length) :
    StratifiedFnsOk bsslTls13ArmPureMod
      (bsslStratEnv bsslTls13ArmPureMod indBudget bounds) indBudget bounds ∧
    StratifiedBodyOk bsslTls13ArmPureMod
      (bsslStratEnv bsslTls13ArmPureMod indBudget bounds) indBudget bounds :=
  bsslStrat_fns_and_body_ok bsslTls13ArmPureMod indBudget bounds
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13ArmPureMod_allNamesNodup).1).1
    hlen bsslTls13ArmPureMod_wf_calls bsslTls13ArmPureMod_indPostSigDisjoint
    bsslTls13ArmPureMod_noSh

/-! ## 4. Closed BoringSSL Handshake & Constant-Time `WP` Bridges -/

private theorem nat_mem_of_find?_eq {α : Type _} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : x ∈ xs := List.mem_of_find?_eq_some h

/-- Lift a closed `[i64]`-signature `WP` predicate into `bsslStratEnv` for ANY module `M`
containing `g` at a suffix position (`M.fns = pre ++ g :: post`). -/
public theorem bsslStratEnv_of_split {M : Module} {indBudget : Nat} {bounds : List (Sym × Nat)}
    {ro : RoState} (hnd : (M.fns.map Fn.name).Nodup) (hlen : bounds.length = M.fns.length)
    {pre post : List Fn} {g : Fn} (hsp : M.fns = pre ++ g :: post) (hact : bsslStratActive g = true)
    {xs : Tup Val g.as} {m : Mem 64} {Q : Post g.rs} {X : XPost}
    (hwp : ∀ Γ_pre acc_pre,
      acc_pre = (pre.zipWith (fun q b => (q.sig, b))
        ((bounds.map Prod.snd).take pre.length)).reverse →
      (∀ q ∈ pre, (bsslStratEnv M indBudget bounds ro) q.name q.as q.rs = Γ_pre q.name q.as q.rs) →
      Func.wpRoInd ro Γ_pre
        (codeSpecOfBounds ro Γ_pre indBudget acc_pre (fun _ _ _ _ _ _ _ => False))
        g.body xs m Q X) :
    bsslStratEnv M indBudget bounds ro g.name g.as g.rs xs m Q X := by
  have hbsLen : (bounds.map Prod.snd).length = M.fns.length := by simp [hlen]
  have hsplitLen : pre.length + (g :: post).length = (bounds.map Prod.snd).length := by
    rw [hbsLen, hsp, List.length_append]
  have hzip : M.fns.zip (bounds.map Prod.snd) =
      pre.zip ((bounds.map Prod.snd).take pre.length) ++
        (g :: post).zip ((bounds.map Prod.snd).drop pre.length) := by
    rw [hsp]
    have htl : pre.length = ((bounds.map Prod.snd).take pre.length).length := by simp; omega
    simpa [List.take_append_drop] using (List.zip_append (l₁ := pre) (r₁ := g :: post)
      (l₂ := (bounds.map Prod.snd).take pre.length)
      (r₂ := (bounds.map Prod.snd).drop pre.length) htl)
  cases hd : (bounds.map Prod.snd).drop pre.length with
  | nil =>
    have hl := congrArg List.length hd
    simp only [List.length_drop, List.length_nil] at hl
    simp only [List.length_cons] at hsplitLen; omega
  | cons bg btail =>
    let Γ_pre := stratChainAux bsslStratActive ro indBudget
      (pre.zip ((bounds.map Prod.snd).take pre.length)) [] (fun _ _ _ _ _ _ _ => False)
    let acc_pre := (pre.zip ((bounds.map Prod.snd).take pre.length)).reverse.map
      (fun p => (p.1.sig, p.2))
    have hpre_eq : ∀ q ∈ pre,
        (bsslStratEnv M indBudget bounds ro) q.name q.as q.rs = Γ_pre q.name q.as q.rs := by
      intro q hq
      have h1 : (pre.map Fn.name ++ (g :: post).map Fn.name).Nodup := by
        simpa [hsp, List.map_append] using hnd
      have hdisj := (List.nodup_append.mp h1).2.2
      have hnotin : q.name ∉ ((g :: post).zip (bg :: btail)).map (fun p => p.1.name) := by
        intro hm
        obtain ⟨p, hp, hpn⟩ := List.mem_map.mp hm
        exact hdisj q.name (List.mem_map_of_mem hq) p.1.name
          (List.mem_map_of_mem (List.of_mem_zip hp).1) hpn.symm
      have hfull : bsslStratEnv M indBudget bounds ro =
          stratChainAux bsslStratActive ro indBudget ((g :: post).zip (bg :: btail))
            acc_pre Γ_pre := by
        dsimp only [bsslStratEnv]; rw [hzip, hd, stratChainAux_append]
        simp only [List.append_nil]; rfl
      rw [hfull, stratChainAux_notin _ _ _ _ _ _ _ _ _ hnotin]
    have hg_notin : g.name ∉ (post.zip btail).map (fun p => p.1.name) := by
      have h1 : (pre.map Fn.name ++ (g :: post).map Fn.name).Nodup := by
        simpa [hsp, List.map_append] using hnd
      have hnd_g := List.nodup_cons.mp (List.nodup_append.mp h1).2.1
      intro hm
      obtain ⟨p, hp, hpn⟩ := List.mem_map.mp hm
      exact hnd_g.1 (hpn ▸ List.mem_map_of_mem (List.of_mem_zip hp).1)
    have hfull : bsslStratEnv M indBudget bounds ro =
        stratChainAux bsslStratActive ro indBudget ((g :: post).zip (bg :: btail))
          acc_pre Γ_pre := by
      dsimp only [bsslStratEnv]; rw [hzip, hd, stratChainAux_append]
      simp only [List.append_nil]; rfl
    rw [hfull, List.zip_cons_cons]
    change stratChainAux bsslStratActive ro indBudget (post.zip btail) ((g.sig, bg) :: acc_pre)
        (extendStratEnv bsslStratActive ro indBudget acc_pre g Γ_pre) g.name g.as g.rs xs m Q X
    rw [stratChainAux_notin bsslStratActive ro indBudget (post.zip btail) _ _
      g.name g.as g.rs hg_notin]
    dsimp only [extendStratEnv]
    simp only [hact, ↓reduceIte, and_self, ↓reduceDIte]
    exact hwp Γ_pre acc_pre (by simp [acc_pre, List.map_reverse, List.zip_eq_zipWith,
      List.map_zipWith]) hpre_eq

/-- `bssl_tls13_client_step` on `hs->dead == 0` and `hs->state == 14` (`BSSL_STATE_DONE`):
stores `*out_len := 0#64`, updates `hs->wait := 1#32` (`BSSL_WAIT_OK`), and returns `1#32`. -/
public theorem bssl_tls13_client_step_done_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr : BitVec 64)
    (deadB : BitVec 8) (stateV waitV : BitVec 32) (outLenBytes : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hdead : deadB = 0#8) (hstate : stateV = 14#32)
    (holen : outLenBytes.length = 8)
    (hm : (Eq (Int.toBytes 4 stateV.toInt |>.At hsPtr) ⋆
           Eq (Int.toBytes 4 waitV.toInt |>.At (hsPtr + 4#64)) ⋆
           Eq ([UInt8.ofBitVec deadB].At (hsPtr + 23#64)) ⋆
           Eq (outLenBytes.At outLenPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m1 m2,
      m1 = storeMem m i64 outLenPtr 0#64 →
      storeOk m1 i32 (hsPtr + BitVec.ofInt 64 4) →
      m2 = storeMem m1 i32 (hsPtr + BitVec.ofInt 64 4) 1#32 →
      Q (1#32, ()) m2) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_client_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  subst hdead; subst hstate
  dsimp only [Func.wpRoInd, bssl_tls13_client_step_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  have hmOut : (Eq (outLenBytes.At outLenPtr) ⋆
      (Eq (Int.toBytes 4 (14#32 : BitVec 32).toInt |>.At hsPtr) ⋆
       Eq (Int.toBytes 4 waitV.toInt |>.At (hsPtr + 4#64)) ⋆
       Eq ([UInt8.ofBitVec 0#8].At (hsPtr + 23#64)) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hstOut : storeOk m i64 outLenPtr :=
    ⟨_, Mem.loadInt_sep outLenBytes outLenPtr 8 _ m hmOut holen (by decide)⟩
  refine ⟨hstOut, ?_⟩
  let m1 := storeMem m i64 outLenPtr 0#64
  have hm1_raw : (Eq (Int.toBytes 8 (0#64 : BitVec 64).toInt |>.At outLenPtr) ⋆
      (Eq (Int.toBytes 4 (14#32 : BitVec 32).toInt |>.At hsPtr) ⋆
       Eq (Int.toBytes 4 waitV.toInt |>.At (hsPtr + 4#64)) ⋆
       Eq ([UInt8.ofBitVec 0#8].At (hsPtr + 23#64)) ⋆ R)) m1 :=
    Mem.storeInt_sep outLenPtr 8 outLenBytes _ m ⟨hmOut, holen⟩ (0#64 : BitVec 64).toInt
  have hm1_dead : (Eq ([UInt8.ofBitVec 0#8].At (hsPtr + 23#64)) ⋆
      (Eq (Int.toBytes 8 (0#64 : BitVec 64).toInt |>.At outLenPtr) ⋆
       Eq (Int.toBytes 4 (14#32 : BitVec 32).toInt |>.At hsPtr) ⋆
       Eq (Int.toBytes 4 waitV.toInt |>.At (hsPtr + 4#64)) ⋆ R)) m1 :=
    sep_cast hm1_raw (by ac_rfl)
  have hldDead : loadVal (roLoadMem ro.mem m1) i8 (hsPtr + BitVec.ofInt 64 23) = some 0#8 := by
    have h23 : hsPtr + BitVec.ofInt 64 23 = hsPtr + 23#64 := rfl
    rw [h23]
    apply loadVal_roLoadMem_of_mem
    have hb : [UInt8.ofBitVec 0#8] = Int.toBytes 1 (0#8 : BitVec 8).toInt := rfl
    have hm1' := hm1_dead
    rw [hb] at hm1'
    have hbv := loadVal_toBytes_bits (n := 8) (by decide) hm1'
    rwa [BitVec.ofInt_toInt] at hbv
  have hm1_st : (Eq (Int.toBytes 4 (14#32 : BitVec 32).toInt |>.At hsPtr) ⋆
      (Eq (Int.toBytes 8 (0#64 : BitVec 64).toInt |>.At outLenPtr) ⋆
       Eq (Int.toBytes 4 waitV.toInt |>.At (hsPtr + 4#64)) ⋆
       Eq ([UInt8.ofBitVec 0#8].At (hsPtr + 23#64)) ⋆ R)) m1 :=
    sep_cast hm1_raw (by ac_rfl)
  have hldSt : loadVal (roLoadMem ro.mem m1) i32 hsPtr = some 14#32 := by
    apply loadVal_roLoadMem_of_mem
    have hbv := loadVal_toBytes_bits (n := 32) (by decide) hm1_st
    rwa [BitVec.ofInt_toInt] at hbv
  have hm1_wait : (Eq (Int.toBytes 4 waitV.toInt |>.At (hsPtr + 4#64)) ⋆
      (Eq (Int.toBytes 8 (0#64 : BitVec 64).toInt |>.At outLenPtr) ⋆
       Eq (Int.toBytes 4 (14#32 : BitVec 32).toInt |>.At hsPtr) ⋆
       Eq ([UInt8.ofBitVec 0#8].At (hsPtr + 23#64)) ⋆ R)) m1 :=
    sep_cast hm1_raw (by ac_rfl)
  have hstWait : storeOk m1 i32 (hsPtr + BitVec.ofInt 64 4) := by
    have h4 : hsPtr + BitVec.ofInt 64 4 = hsPtr + 4#64 := rfl
    rw [h4]
    exact ⟨_, Mem.loadInt_sep (Int.toBytes 4 waitV.toInt) (hsPtr + 4#64) 4 _ m1 hm1_wait
      (Int.toBytes_length _ _) (by decide)⟩
  intro Js hc
  refine ⟨0#8, hldDead, ?_⟩
  constructor
  · intro ht
    simp at ht
  · intro _
    refine ⟨14#32, hldSt, ?_⟩
    constructor
    · intro h255
      simp at h255
    · intro _
      refine ⟨14#32, hldSt, ?_⟩
      constructor
      · intro _
        refine ⟨hstWait, hQ m1 _ rfl hstWait rfl⟩
      · intro hf
        simp at hf

/-! ## 5. Shared Arch-Neutral `NativeAbi`/`NativeDom`/`NativePost` & `QbeCallSpecRoAt` Contracts -/

/-- ABI for `bssl_ct_memeq(a, b, n)`: two read-only equal-length buffers `inBuf[0]`, `inBuf[1]`. -/
@[expose] public def bsslCtMemeqAbi : NativeAbi :=
  { args := #[.ptr 0, .ptr 1, .len 0], scratch := #[], outs := #[] }

@[expose] public def bsslCtMemeqDom : NativeDom :=
  fun ins =>
    nativeArenaDom bsslCtMemeqAbi 65536 ins &&
    decide (ins.size = 2) &&
    match ins[0]?, ins[1]? with
    | some a, some b => decide (a.length = b.length)
    | _, _ => false

@[expose] public def bsslCtMemeqPost : NativePost :=
  fun ins obs =>
    match ins[0]?, ins[1]? with
    | some a, some b => obs.rc = (if a = b then 1#64 else 0#64) ∧ obs.outs = #[]
    | _, _ => False

/-- ABI for `bssl_native_expect_flight[_ind|_fnaddr](hs)`: one `SSL_HANDSHAKE` (`2248` B) buffer. -/
@[expose] public def bsslExpectFlightAbi : NativeAbi :=
  { args := #[.ptr 0], scratch := #[], outs := #[] }

@[expose] public def bsslExpectFlightDom : NativeDom :=
  fun ins =>
    nativeArenaDom bsslExpectFlightAbi 65536 ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (bs.length = 2248)
    | none => false

@[expose] public def bsslExpectFlightPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some bs =>
      obs.rc = (if bs.getD 23 0 == 0 then 1#64 else 0#64) ∧ obs.outs = #[]
    | none => False

private theorem nativeArenaDom_65536_to_max {abi : NativeAbi} {ins : NativeInputs}
    (h : nativeArenaDom abi 65536 ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true := by
  unfold nativeArenaDom NativeAbi.guardDom at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Nat.le_trans h.2 (by unfold maxNativeArenaBytes; decide)⟩

private theorem bsslCtMemeq_callSpec_gen (M : Module) (indBudget : Nat) (bounds : List (Sym × Nat))
    (hmem : bsslCtMemeqFn ∈ M.fns) :
    QbeCallSpecRoAt M (bsslStratEnv M indBudget bounds)
      (stratifiedCodeSpec M (bsslStratEnv M indBudget bounds) indBudget bounds)
      "bssl_ct_memeq" bsslCtMemeqAbi bsslCtMemeqDom bsslCtMemeqPost := by
  refine ⟨bssl_ct_memeq_body, hmem, by decide,
    fun _ hdom => nativeArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr hnwi _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have h0 := (Bool.and_eq_true _ _).mp h1.1
  have hsz2 : ins.size = 2 := by simpa using h0.2
  have hmEq := h1.2
  have hlt0 : 0 < ins.size := by omega
  have hlt1 : 1 < ins.size := by omega
  obtain ⟨hinLen, hinElem⟩ := hin
  obtain ⟨hscrLen, _⟩ := hscr
  cases inBufs with
  | nil => simp [hsz2] at hinLen
  | cons b0 rest0 =>
    cases rest0 with
    | nil => simp [hsz2] at hinLen
    | cons b1 rest1 =>
      cases rest1 with
      | cons _ _ => simp [hsz2] at hinLen
      | nil =>
        cases scrBufs with
        | cons _ _ => simp [bsslCtMemeqAbi] at hscrLen
        | nil =>
          have hb0 : b0.2 = ins[0] := hinElem 0 hlt0
          have hb1 : b1.2 = ins[1] := hinElem 1 hlt1
          have hlen_eq : b0.2.length = b1.2.length := by
            rw [hb0, hb1]
            simpa [Array.getElem?_eq_getElem hlt0, Array.getElem?_eq_getElem hlt1] using hmEq
          have hlenLt : b0.2.length < 2 ^ 64 := by
            have hnw := hnwi b0 List.mem_cons_self; omega
          have hm1 : (Eq (b0.2.At b0.1) ⋆ Eq (b1.2.At b1.1)) m := by
            simpa [arenaMem, sep_emp, emp_sep] using hm
          have hm2 : (Eq (b1.2.At b1.1) ⋆ Eq (b0.2.At b0.1)) m :=
            sep_cast hm1 (by ac_rfl)
          dsimp only [bsslCtMemeqAbi, nativeArgs, evalNativeArg]
          have hwp := bssl_ct_memeq_wp ro (bsslStratEnv M indBudget bounds ro)
            (stratifiedCodeSpec M (bsslStratEnv M indBudget bounds) indBudget bounds ro)
            b0.1 b1.1 b0.2 b1.2 _ _ m hlen_eq hlenLt hm1 hm2
            (fun r m' => ∃ outs, ArenaReadsOuts m' [] bsslCtMemeqAbi.outs outs ∧
              bsslCtMemeqPost ins ⟨r.1, outs⟩)
            (fun _ _ _ _ => False)
            ⟨#[], ⟨rfl, fun _ hj => by simp [bsslCtMemeqAbi] at hj⟩, by
              simp only [bsslCtMemeqPost, Array.getElem?_eq_getElem hlt0,
                Array.getElem?_eq_getElem hlt1, ← hb0, ← hb1, true_and]⟩
          exact hwp

public theorem bsslCtMemeq_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat)) :
    QbeCallSpecRoAt bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (stratifiedCodeSpec bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod indBudget bounds) indBudget bounds)
      "bssl_ct_memeq" bsslCtMemeqAbi bsslCtMemeqDom bsslCtMemeqPost :=
  bsslCtMemeq_callSpec_gen bsslTls13NativeMod indBudget bounds (by
    simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
      List.mem_append, List.mem_cons]
    left; right; left; simp [bssl_lc_core_fns, bsslCtMemeqFn]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

public theorem bsslCtMemeq_armPure_callSpec (indBudget : Nat) (bounds : List (Sym × Nat)) :
    QbeCallSpecRoAt bsslTls13ArmPureMod
      (bsslStratEnv bsslTls13ArmPureMod indBudget bounds)
      (stratifiedCodeSpec bsslTls13ArmPureMod
        (bsslStratEnv bsslTls13ArmPureMod indBudget bounds) indBudget bounds)
      "bssl_ct_memeq" bsslCtMemeqAbi bsslCtMemeqDom bsslCtMemeqPost :=
  bsslCtMemeq_callSpec_gen bsslTls13ArmPureMod indBudget bounds (by
    simp only [bsslTls13ArmPureMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
      List.mem_append, List.mem_filter]
    left; refine ⟨?_, by decide⟩
    right; left; simp [bssl_lc_core_fns, bsslCtMemeqFn]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

public theorem cert_ui8_toBytes_one (b : UInt8) :
    Int.toBytes 1 (b.toNat : Int) = [b] := by
  dsimp only [Int.toBytes, Int.take]
  have hlt : (b.toNat : Int) < (2 : Int) ^ 8 := by exact_mod_cast b.toNat_lt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt, Int.toNat_natCast]
  change [UInt8.ofNat b.toNat] = [b]
  rw [UInt8.ofNat_toNat]

public theorem cert_ui8_zext32_eq_zero_iff (b : UInt8) :
    BitVec.setWidth 32 b.toBitVec = 0 ↔ b = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at hn
    have hlt : b.toBitVec.toNat < 256 := b.toBitVec.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at hn
    have hb0 : UInt8.ofNat b.toBitVec.toNat = UInt8.ofNat 0 := congrArg UInt8.ofNat hn
    change UInt8.ofNat b.toNat = 0 at hb0
    rwa [UInt8.ofNat_toNat] at hb0
  · intro h; subst h; rfl

public theorem cert_sep_slice_focus_23 (p : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = 2248)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    (Eq (((bs.drop 23).take 1).At (p + 23#64)) ⋆
      (Eq ((bs.drop 24).At (p + 23#64 + 1#64)) ⋆
        (Eq ((bs.take 23).At p) ⋆ R))) m := by
  let hpref := bs.take 23
  let mid := (bs.drop 23).take 1
  let htail := bs.drop 24
  have hsplit : bs = hpref ++ (mid ++ htail) := by
    have h1 := (List.take_append_drop 23 bs).symm
    have h2 : bs.drop 23 = mid ++ htail := by
      simpa [mid, htail, List.drop_drop, Nat.add_comm] using
        (List.take_append_drop 1 (bs.drop 23)).symm
    simpa [hpref, h2] using h1
  have hml : mid.length = 1 := by
    dsimp only [mid]; rw [List.length_take_of_le (by simp; omega)]
  have hprefl : hpref.length = 23 := List.length_take_of_le (by omega)
  have hsep1 : (Eq ((hpref ++ (mid ++ htail)).At p) ⋆ R) m := by
    have heq : (hpref ++ (mid ++ htail)).At p = bs.At p := by rw [← hsplit]
    rw [heq]; exact hm
  have ha1 := Mem.At_append_sep hpref (mid ++ htail) p (by
    have hl : (hpref ++ (mid ++ htail)).length = bs.length := congrArg List.length hsplit.symm
    rw [List.length_append] at hl; omega)
  rw [hprefl] at ha1
  have hsep2 : (Eq (hpref.At p) ⋆ Eq ((mid ++ htail).At (p + 23#64)) ⋆ R) m := by
    rw [ha1] at hsep1; exact sep_cast hsep1 (by ac_rfl)
  have h2len : mid.length + htail.length ≤ 2 ^ 64 := by
    dsimp only [mid, htail]; simp; omega
  have ha2 := Mem.At_append_sep mid htail (p + 23#64) h2len
  rw [hml] at ha2
  have h2 : ((Eq (hpref.At p) ⋆ (Eq (mid.At (p + 23#64)) ⋆
      Eq (htail.At (p + 23#64 + 1#64)))) ⋆ R) m := by
    rw [← ha2]; exact sep_cast hsep2 (by ac_rfl)
  dsimp only [hpref, mid, htail] at h2 ⊢
  exact sep_cast h2 (by ac_rfl)

private theorem bssl_tls13_expect_flight_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = 2248) (hm : (Eq (bs.At hsPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if bs.getD 23 0 == 0 then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_expect_flight_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  have htake : (bs.drop 23).take 1 = [bs.getD 23 0] := by
    have hlt : 23 < bs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    cases hd : bs.drop 23 with
    | nil =>
      have hl := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at hl; omega
    | cons b bs' =>
      have hhd : bs[23] = b := by
        have := congrArg (·[0]?) hd
        simp [List.getElem?_drop, List.getElem?_eq_getElem hlt] at this
        exact this
      simp [hhd]
  have hm_focus := cert_sep_slice_focus_23 hsPtr bs R m hlen hm
  rw [htake, ← cert_ui8_toBytes_one (bs.getD 23 0)] at hm_focus
  have hld : loadVal (roLoadMem ro.mem m) i8 (hsPtr + BitVec.ofInt 64 23) =
      some (bs.getD 23 0).toBitVec := by
    have h23 : hsPtr + BitVec.ofInt 64 23 = hsPtr + 23#64 := rfl
    rw [h23]
    apply loadVal_roLoadMem_of_mem
    have hbv := loadVal_toBytes_bits (n := 8) (by decide) hm_focus
    have hnat : BitVec.ofInt 8 ((bs.getD 23 0).toNat : Int) = (bs.getD 23 0).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp
    rwa [hnat] at hbv
  intro ⟨J, ⟨⟩⟩ hc
  refine ⟨(bs.getD 23 0).toBitVec, hld, ?_⟩
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, cert_ui8_zext32_eq_zero_iff]
  by_cases hz : bs.getD 23 0 = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte] at hQ
    exact ⟨fun _ => hc.1 (1#32, ()) m hQ, fun hne => absurd hz hne⟩
  · have hzf : (bs.getD 23 0 == 0) = false := beq_false_of_ne hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hQ
    exact ⟨fun he => absurd he hz, fun _ => hc.1 (0#32, ()) m hQ⟩

private theorem bsslExpectFlight_common (M : Module) (indBudget : Nat)
    (bounds : List (Sym × Nat)) (hnd : (M.fns.map Fn.name).Nodup)
    (hlen : bounds.length = M.fns.length)
    (hmem_w : bsslNativeExpectFlightFn ∈ M.fns)
    {pre post : List Fn} (hsp_e : M.fns = pre ++ bsslExpectFlightFn :: post) :
    QbeCallSpecRoAt M (bsslStratEnv M indBudget bounds)
      (stratifiedCodeSpec M (bsslStratEnv M indBudget bounds) indBudget bounds)
      "bssl_native_expect_flight" bsslExpectFlightAbi bsslExpectFlightDom bsslExpectFlightPost := by
  refine ⟨bsslNativeExpectFlightBody, hmem_w, by decide,
    fun _ hdom => nativeArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr _ _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have h0 := (Bool.and_eq_true _ _).mp h1.1
  have hsz1 : ins.size = 1 := by simpa using h0.2
  have h2248 := h1.2
  have hlt0 : 0 < ins.size := by omega
  obtain ⟨hinLen, hinElem⟩ := hin
  obtain ⟨hscrLen, _⟩ := hscr
  cases inBufs with
  | nil => simp [hsz1] at hinLen
  | cons b0 rest0 =>
    cases rest0 with
    | cons _ _ => simp [hsz1] at hinLen
    | nil =>
      cases scrBufs with
      | cons _ _ => simp [bsslExpectFlightAbi] at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinElem 0 hlt0
        have hlenB : b0.2.length = 2248 := by
          rw [hb0]
          simpa [Array.getElem?_eq_getElem hlt0] using h2248
        have hm1 : (Eq (b0.2.At b0.1) ⋆ emp) m := by simpa [arenaMem, sep_emp] using hm
        dsimp only [Func.wpRoInd, bsslNativeExpectFlightBody, wpRoInd, op1, Op.wp, OpCode.wp,
          vals, Arg.val, i64, bsslExpectFlightAbi, nativeArgs, evalNativeArg]
        refine ⟨fun r m' => r.1 = (if b0.2.getD 23 0 == 0 then 1#32 else 0#32) ∧ m' = m,
          fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ hf => hf⟩
        · exact bsslStratEnv_of_split hnd hlen hsp_e (by decide) (fun _ _ _ _ =>
            bssl_tls13_expect_flight_bytes_wp ro _ _ b0.1 b0.2 emp m hlenB hm1 _ _ ⟨rfl, rfl⟩)
        · rintro ⟨r, ⟨⟩⟩ m' ⟨hr, rfl⟩
          dsimp only at hr
          refine ⟨#[], ⟨rfl, fun _ hj => by simp at hj⟩, ?_⟩
          have hz_ext : BitVec.setWidth 64 r = (if b0.2.getD 23 0 == 0 then 1#64 else 0#64) := by
            rw [hr]; split <;> rfl
          simpa only [bsslExpectFlightPost, Array.getElem?_eq_getElem hlt0, ← hb0, and_true]
            using hz_ext

private theorem bsslExpectFlightFn_mem_full : bsslExpectFlightFn ∈ bsslTls13FullMod.fns :=
  hs_fsm_mem_full (g := bsslExpectFlightFn) (by
    dsimp only [bsslExpectFlightFn, bssl_hs_fsm_fns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

public theorem bsslExpectFlight_armPure_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13ArmPureMod.fns.length) :
    QbeCallSpecRoAt bsslTls13ArmPureMod
      (bsslStratEnv bsslTls13ArmPureMod indBudget bounds)
      (stratifiedCodeSpec bsslTls13ArmPureMod
        (bsslStratEnv bsslTls13ArmPureMod indBudget bounds) indBudget bounds)
      "bssl_native_expect_flight" bsslExpectFlightAbi bsslExpectFlightDom bsslExpectFlightPost := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem (by
    dsimp only [bsslTls13ArmPureMod]
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨bsslExpectFlightFn_mem_full, by decide⟩) :
      bsslExpectFlightFn ∈ bsslTls13ArmPureMod.fns)
  exact bsslExpectFlight_common bsslTls13ArmPureMod indBudget bounds
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13ArmPureMod_allNamesNodup).1).1
    hlen (by dsimp only [bsslTls13ArmPureMod]; exact List.mem_append_right _ List.mem_cons_self) hsp

public theorem bsslExpectFlight_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    QbeCallSpecRoAt bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (stratifiedCodeSpec bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod indBudget bounds) indBudget bounds)
      "bssl_native_expect_flight" bsslExpectFlightAbi bsslExpectFlightDom bsslExpectFlightPost := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem (by
    dsimp only [bsslTls13NativeMod]
    exact List.mem_append_left _ bsslExpectFlightFn_mem_full :
      bsslExpectFlightFn ∈ bsslTls13NativeMod.fns)
  exact bsslExpectFlight_common bsslTls13NativeMod indBudget bounds
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13NativeMod_allNamesNodup).1).1
    hlen (by dsimp only [bsslTls13NativeMod]; exact List.mem_append_right _ List.mem_cons_self) hsp

/-- Direct `Func.wpRoInd` specification for `bssl_native_expect_flight_fnaddr` under any
stratified module `M` once `ro.codeAddr "bssl_tls13_expect_flight" = some fp` is supplied by
the host image loader (`RoHostBuildOk.host_loaded`). -/
public theorem bsslExpectFlightFnAddr_wp (M : Module) (indBudget : Nat)
    (bounds : List (Sym × Nat)) (hnd : (M.fns.map Fn.name).Nodup)
    (hlen : bounds.length = M.fns.length)
    {pre post : List Fn} (hsp_e : M.fns = pre ++ bsslExpectFlightFn :: post)
    (hb_e : ∃ b ≤ indBudget, (bsslExpectFlightFn.sig, b) ∈
      (M.fns.zipWith (fun g bd => (g.sig, bd)) (bounds.map Prod.snd)).reverse)
    (ro : RoState) (_hconf : RoConformsAt M ro)
    (hfp_ex : ∃ fp, ro.codeAddr "bssl_tls13_expect_flight" = some fp)
    (ins : NativeInputs) (hdom : bsslExpectFlightDom ins = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs bsslExpectFlightAbi.scratch)
    (m : Mem 64) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    Func.wpRoInd ro (bsslStratEnv M indBudget bounds ro)
      (stratifiedCodeSpec M (bsslStratEnv M indBudget bounds) indBudget bounds ro)
      bsslNativeExpectFnAddrBody (nativeArgs inBufs scrBufs bsslExpectFlightAbi.args.toList) m
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs bsslExpectFlightAbi.outs outs ∧
        bsslExpectFlightPost ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have h0 := (Bool.and_eq_true _ _).mp h1.1
  have hsz1 : ins.size = 1 := by simpa using h0.2
  have h2248 := h1.2
  have hlt0 : 0 < ins.size := by omega
  obtain ⟨hinLen, hinElem⟩ := hin
  obtain ⟨hscrLen, _⟩ := hscr
  cases inBufs with
  | nil => simp [hsz1] at hinLen
  | cons b0 rest0 =>
    cases rest0 with
    | cons _ _ => simp [hsz1] at hinLen
    | nil =>
      cases scrBufs with
      | cons _ _ => simp [bsslExpectFlightAbi] at hscrLen
      | nil =>
        have hb0 : b0.2 = ins[0] := hinElem 0 hlt0
        have hlenB : b0.2.length = 2248 := by
          rw [hb0]; simpa [Array.getElem?_eq_getElem hlt0] using h2248
        have hm1 : (Eq (b0.2.At b0.1) ⋆ emp) m := by simpa [arenaMem, sep_emp] using hm
        obtain ⟨fp, hfp⟩ := hfp_ex
        obtain ⟨bd, hle, hmem_bd⟩ := hb_e
        dsimp only [Func.wpRoInd, bsslNativeExpectFnAddrBody, wpRoInd, op1, Op.wp, OpCode.wp,
          vals, Arg.val, i64, bsslExpectFlightAbi, nativeArgs, evalNativeArg]
        refine ⟨fp, hfp,
          fun r m' => r.1 = (if b0.2.getD 23 0 == 0 then 1#32 else 0#32) ∧ m' = m,
          fun _ _ _ _ => False,
          Or.inr ⟨(bsslExpectFlightFn.sig, bd), hmem_bd, rfl, rfl, hle, hfp, ?_⟩,
          ?_, fun _ _ _ _ hf => hf⟩
        · exact bsslStratEnv_of_split hnd hlen hsp_e (by decide) (fun _ _ _ _ =>
            bssl_tls13_expect_flight_bytes_wp ro _ _ b0.1 b0.2 emp m hlenB hm1 _ _ ⟨rfl, rfl⟩)
        · rintro ⟨r, ⟨⟩⟩ m' ⟨hr, rfl⟩
          dsimp only at hr
          refine ⟨#[], ⟨rfl, fun _ hj => by simp at hj⟩, ?_⟩
          have hz_ext : BitVec.setWidth 64 r = (if b0.2.getD 23 0 == 0 then 1#64 else 0#64) := by
            rw [hr]; split <;> rfl
          simpa only [bsslExpectFlightPost, Array.getElem?_eq_getElem hlt0, ← hb0, and_true]
            using hz_ext

/-- Stratified split + bound witness for `bssl_native_expect_flight_fnaddr` on
`bsslTls13ArmPureMod`, ready for direct `RoHostBuildOk.lift_roRel` realization on AArch64. -/
public theorem bsslExpectFlightFnAddr_armPure_wp (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13ArmPureMod.fns.length)
    (hb_names : bounds.map Prod.fst = bsslTls13ArmPureMod.fns.map Fn.name)
    (hb_ef : bsslTargetsBounded ["bssl_tls13_expect_flight"] indBudget bounds = true)
    (ro : RoState) (hconf : RoConformsAt bsslTls13ArmPureMod ro)
    (hfp_ex : ∃ fp, ro.codeAddr "bssl_tls13_expect_flight" = some fp)
    (ins : NativeInputs) (hdom : bsslExpectFlightDom ins = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs bsslExpectFlightAbi.scratch)
    (m : Mem 64) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    Func.wpRoInd ro (bsslStratEnv bsslTls13ArmPureMod indBudget bounds ro)
      (stratifiedCodeSpec bsslTls13ArmPureMod
        (bsslStratEnv bsslTls13ArmPureMod indBudget bounds) indBudget bounds ro)
      bsslNativeExpectFnAddrBody (nativeArgs inBufs scrBufs bsslExpectFlightAbi.args.toList) m
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs bsslExpectFlightAbi.outs outs ∧
        bsslExpectFlightPost ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem (by
    dsimp only [bsslTls13ArmPureMod]
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨bsslExpectFlightFn_mem_full, by decide⟩) :
      bsslExpectFlightFn ∈ bsslTls13ArmPureMod.fns)
  have hb_ex : ∃ b ≤ indBudget, (bsslExpectFlightFn.sig, b) ∈
      (bsslTls13ArmPureMod.fns.zipWith (fun g bd => (g.sig, bd))
        (bounds.map Prod.snd)).reverse := by
    have hm : bsslExpectFlightFn ∈ bsslTls13ArmPureMod.fns :=
      hsp ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
    have hi_bd : i < (bounds.map Prod.snd).length := by simp [hlen]; exact hi
    refine ⟨(bounds.map Prod.snd)[i], ?_, ?_⟩
    · have hnm : bounds[i].1 = "bssl_tls13_expect_flight" := by
        have hgi := congrArg (·[i]?) hb_names
        simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < bounds.length),
          List.getElem?_eq_getElem hi, heq, Option.map_some, Option.some.injEq] at hgi
        simpa [bsslExpectFlightFn, bssl_tls13_expect_flight] using hgi
      have hbt := List.all_eq_true.mp hb_ef bounds[i] (List.getElem_mem (by omega))
      simp only [hnm, List.contains_cons, List.contains_nil, Bool.or_false,
        BEq.refl, Bool.not_true, Bool.false_or] at hbt
      simpa using Nat.le_of_ble_eq_true hbt
    · rw [List.mem_reverse]
      have hmem_zw : (bsslTls13ArmPureMod.fns[i].sig, (bounds.map Prod.snd)[i]) ∈
          bsslTls13ArmPureMod.fns.zipWith (fun g bd => (g.sig, bd)) (bounds.map Prod.snd) := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_zipWith]; omega, by simp⟩
      simpa [heq] using hmem_zw
  exact bsslExpectFlightFnAddr_wp bsslTls13ArmPureMod indBudget bounds
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13ArmPureMod_allNamesNodup).1).1
    hlen hsp hb_ex ro hconf hfp_ex ins hdom inBufs scrBufs hin hscr m hm


#assert_std3 bsslNativeExpectFlight_wf
#assert_std3 bsslNativeExpectFlightInd_wf
#assert_std3 bsslNativeExpectFnAddr_wf
#assert_std3 bsslNativeHsProbe_wf
#assert_std3 bsslTls13ArmPureMod_noRelocs
#assert_std3 bsslTls13NativeMod_allNamesNodup
#assert_std3 bsslTls13NativeMod_rodataWf
#assert_std3 bsslTls13NativeMod_noCallTables
#assert_std3 bsslTls13ArmPureMod_allNamesNodup
#assert_std3 bsslTls13ArmPureMod_rodataWf
#assert_std3 bsslTls13ArmPureMod_noCallTables
#assert_std3 bsslStrat_fns_and_body_ok
#assert_std3 bsslTls13NativeMod_indPostSigDisjoint
#assert_std3 bsslTls13NativeMod_noSh
#assert_std3 bsslTls13ArmPureMod_indPostSigDisjoint
#assert_std3 bsslTls13ArmPureMod_noSh
#assert_std3 bsslTls13NativeMod_strat_ok
#assert_std3 bsslTls13ArmPureMod_strat_ok
#assert_std3 bssl_tls13_client_step_done_wp
#assert_std3 bsslCtMemeq_native_callSpec
#assert_std3 bsslCtMemeq_armPure_callSpec
#assert_std3 bsslExpectFlight_armPure_callSpec
#assert_std3 bsslExpectFlight_native_callSpec
#assert_std3 bsslExpectFlightFnAddr_wp
#assert_std3 bsslStratEnv_of_split
#assert_std3 cert_ui8_toBytes_one
#assert_std3 cert_ui8_zext32_eq_zero_iff
#assert_std3 cert_sep_slice_focus_23
#assert_std3 bsslExpectFlightFnAddr_armPure_wp

end LeanQbe.T.Examples.BoringSsl.Cert
