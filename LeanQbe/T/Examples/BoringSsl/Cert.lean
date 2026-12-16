/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.DirectCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Full
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Native.RealizeRoCommon
public import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.WPLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.RodataLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `DirectCertGen` Bridge & Native ABI Certificates (`BoringSsl.Cert`)

Strictly architecture-free (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.X64`, `0` `Kraken.AArch64`,
`0` `sorry`/`admit`/`native_decide`/`bv_decide`/custom axioms, `<= std3`) bridge packaging the
upstream-faithful BoringSSL TLS 1.3 & modern `libcrypto` module (`bsslTls13FullMod`) for
closed dual-architecture `byteSemRoRel` realization:

1. **Native `[i64]` Entrypoints & Full Module (`bsslTls13NativeMod`):**
   - `bssl_ct_memeq` (`[i64, i64, i64] → [i64]`) directly from `LibCrypto`.
   - `bssl_native_expect_flight` (`[i64] → [i64]`, calls `bssl_tls13_expect_flight`).
   - `bssl_native_expect_flight_ind` (`[i64, i64] → [i64]`, calls `hs_expect_flight`, exercising
     `.data.rel.ro` `SSL_PROTOCOL_METHOD.expect_flight` `.callInd`).
   - `bssl_native_expect_flight_fnaddr` (`[i64] → [i64]`, exercises `Expr.fnAddr` +
     `Expr.callInd`).
   - `bssl_native_hs_probe` (`[i64, i64, i64] → [i64]`, calls `bssl_ssl_run_handshake`,
     exercising two-stage `.data.rel.ro` + `Expr.callInd` dispatch).
2. **Unified Acyclic Target-Set-Scoped Stratified `Env` (`bsslStratEnv`, `addrTakenSyms`):**
   100% of `bsslTls13NativeMod.fns` active (`0` exclusions), proving BOTH `StratifiedFnsOk` and
   `StratifiedBodyOkTargets` for `bsslTls13NativeMod`.
3. **Closed End-to-End `QbeCallSpecRoAt` Contracts (`bsslCtMemeq_native_callSpec`,
   `bsslExpectFlight_native_callSpec`, plus `CertNative` contracts)** shared cleanly by both
   x86-64 and AArch64 tests.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Cert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.BoringSsl
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

export LeanQbe.T.Examples.BoringSsl.DirectCtx (bsslIndBudget bsslDirectCtx bsslTargetsBounded)

public abbrev bsslCtMemeqFn : Fn := bssl_ct_memeq

public abbrev bsslExpectFlightFn : Fn := bssl_tls13_expect_flight

public abbrev bsslHsExpectFlightFn : Fn := hs_expect_flight

public abbrev bsslTls13ProtocolMethodFn : Fn := bssl_tls13_protocol_method

public abbrev bsslSslRunHandshakeFn : Fn := bssl_ssl_run_handshake

public abbrev bsslDefaultX509MethodFn : Fn := bssl_default_x509_method

public abbrev bsslX509VerifyPeerCertFn : Fn := bssl_x509_verify_peer_cert

/-! ## 1. Native `[i64]` Entrypoints & Full Module (`bsslTls13NativeMod`) -/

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

/-- Initialize a zeroed `SSL_HANDSHAKE.sizeof`-byte `SSL_HANDSHAKE` scratch buffer with
`.data.rel.ro` `k_bssl_tls13_method`, `(cfg[0]=dead, cfg[1]=state)`, and invoke
`bssl_ssl_run_handshake` returning `sext 32 64`. -/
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

/-- Copy `src[0..n)` into `scr[0..n)` and zeroize via `bssl_memzero_u8`, returning `1#64`. -/
@[expose] public def bsslNativeMemzeroU8Body : Func [i64, i64, i64] [i64] :=
  fun _ _ (srcPtr, n, scrPtr, ()) =>
    .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
      (.var scrPtr, .var srcPtr, .var n, ()) fun () =>
    .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
      (.var scrPtr, .var n, ()) fun () =>
    .ret (.imm 1#64, ())

/-- Copy `src[0..n)` into `scr[0..n)` and apply `bssl_ct_zero_mask(scr, n, *keepPtr)`. -/
@[expose] public def bsslNativeCtZeroMaskBody : Func [i64, i64, i64, i64] [i64] :=
  fun _ _ (srcPtr, n, keepPtr, scrPtr, ()) =>
    .load i8 (.var keepPtr) fun k8 =>
    .let_ (op1 (.zext 8 64) (.var k8)) fun (k64, ()) =>
    .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
      (.var scrPtr, .var srcPtr, .var n, ()) fun () =>
    .call "bssl_ct_zero_mask" (as := [i64, i64, i64]) (bs := [])
      (.var scrPtr, .var n, .var k64, ()) fun () =>
    .ret (.var k64, ())

/-- Load 64-bit `seq` from `seqPtr` and invoke `rec_build_nonce(outPtr, fixedPtr, seq)`. -/
@[expose] public def bsslNativeRecBuildNonceBody : Func [i64, i64, i64] [i64] :=
  fun _ _ (fixedPtr, seqPtr, outPtr, ()) =>
    .load i64 (.var seqPtr) fun seq =>
    .call "rec_build_nonce" (as := [i64, i64, i64]) (bs := [])
      (.var outPtr, .var fixedPtr, .var seq, ()) fun () =>
    .ret (.imm 1#64, ())

/-- Load 16-bit `cipher_id` from `cidPtr` and return `zext 32 64 (ks_valid_cipher(cid))`. -/
@[expose] public def bsslNativeKsValidCipherBody : Func [i64] [i64] :=
  fun _ _ (cidPtr, ()) =>
    .load i16 (.var cidPtr) fun cid =>
    .call "ks_valid_cipher" (as := [i16]) (bs := [i32]) (.var cid, ()) fun (r, ()) =>
    .let_ (op1 (.zext 32 64) (.var r)) fun (z, ()) => .ret (.var z, ())

/-- Load 16-bit `cipher_id` from `cidPtr` and invoke `bssl_hs_hkdf_extract`, zero-extending rc. -/
@[expose] public def bsslNativeHsHkdfExtractBody :
    Func [i64, i64, i64, i64, i64, i64] [i64] :=
  fun _ _ (cidPtr, outPtr, secPtr, secLen, saltPtr, saltLen, ()) =>
    .load i16 (.var cidPtr) fun cid =>
    .call "bssl_hs_hkdf_extract" (as := [i16, i64, i64, i64, i64, i64]) (bs := [i32])
      (.var cid, .var outPtr, .var secPtr, .var secLen, .var saltPtr, .var saltLen, ())
      fun (r, ()) =>
    .let_ (op1 (.zext 32 64) (.var r)) fun (z, ()) => .ret (.var z, ())

@[expose] public def bsslNativeExpectFlightFn : Fn :=
  ⟨"bssl_native_expect_flight", [i64], [i64], bsslNativeExpectFlightBody⟩

@[expose] public def bsslNativeExpectFlightIndFn : Fn :=
  ⟨"bssl_native_expect_flight_ind", [i64, i64], [i64], bsslNativeExpectFlightIndBody⟩

@[expose] public def bsslNativeExpectFnAddrFn : Fn :=
  ⟨"bssl_native_expect_flight_fnaddr", [i64], [i64], bsslNativeExpectFnAddrBody⟩

@[expose] public def bsslNativeHsProbeFn : Fn :=
  ⟨"bssl_native_hs_probe", [i64, i64, i64], [i64], bsslNativeHsProbeBody⟩

@[expose] public def bsslNativeMemzeroU8Fn : Fn :=
  ⟨"bssl_native_memzero_u8", [i64, i64, i64], [i64], bsslNativeMemzeroU8Body⟩

@[expose] public def bsslNativeCtZeroMaskFn : Fn :=
  ⟨"bssl_native_ct_zero_mask", [i64, i64, i64, i64], [i64], bsslNativeCtZeroMaskBody⟩

@[expose] public def bsslNativeRecBuildNonceFn : Fn :=
  ⟨"bssl_native_rec_build_nonce", [i64, i64, i64], [i64], bsslNativeRecBuildNonceBody⟩

@[expose] public def bsslNativeKsValidCipherFn : Fn :=
  ⟨"bssl_native_ks_valid_cipher", [i64], [i64], bsslNativeKsValidCipherBody⟩

@[expose] public def bsslNativeHsHkdfExtractFn : Fn :=
  ⟨"bssl_native_hs_hkdf_extract", [i64, i64, i64, i64, i64, i64], [i64],
   bsslNativeHsHkdfExtractBody⟩

/-- Shared list of `[i64]` native ABI wrappers appended to `bsslTls13FullMod.fns`. -/
@[expose] public def bsslNativeWrapperFns : List Fn :=
  [ bsslNativeExpectFlightFn, bsslNativeExpectFlightIndFn,
    bsslNativeExpectFnAddrFn, bsslNativeHsProbeFn,
    bsslNativeMemzeroU8Fn, bsslNativeCtZeroMaskFn,
    bsslNativeRecBuildNonceFn, bsslNativeKsValidCipherFn,
    bsslNativeHsHkdfExtractFn ]

/-- Full BoringSSL TLS 1.3 + `.data.rel.ro` module extended with `[i64]` native ABI entrypoints. -/
@[expose] public def bsslTls13NativeMod : Module :=
  { fns := bsslTls13FullMod.fns ++ bsslNativeWrapperFns
    rodata := bsslTls13FullMod.rodata }

/-- Shared `DirectCertGen` compilation context for `bsslTls13NativeMod` (`= bsslDirectCtx`). -/
public abbrev bsslNativeCtx : CompileCtx := bsslDirectCtx

public theorem bsslNativeExpectFlight_wf : bsslNativeExpectFlightFn.Wf := by t_wf_reify
public theorem bsslNativeExpectFlightInd_wf : bsslNativeExpectFlightIndFn.Wf := by t_wf_reify
public theorem bsslNativeExpectFnAddr_wf : bsslNativeExpectFnAddrFn.Wf := by t_wf_reify
public theorem bsslNativeHsProbe_wf : bsslNativeHsProbeFn.Wf := by t_wf_reify
public theorem bsslNativeMemzeroU8_wf : bsslNativeMemzeroU8Fn.Wf := by t_wf_reify
public theorem bsslNativeCtZeroMask_wf : bsslNativeCtZeroMaskFn.Wf := by t_wf_reify
public theorem bsslNativeRecBuildNonce_wf : bsslNativeRecBuildNonceFn.Wf := by t_wf_reify
public theorem bsslNativeKsValidCipher_wf : bsslNativeKsValidCipherFn.Wf := by t_wf_reify
public theorem bsslNativeHsHkdfExtract_wf : bsslNativeHsHkdfExtractFn.Wf := by t_wf_reify

/-! ## 2. Module Well-Formedness, `callsOk`, `roOk`, and Kernel Checker Audits -/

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

/-! ## 3. Generic Target-Set Stratified `wpRoInd` Environment & Agreement Proof -/

mutual
/-- Accumulator-based collector of `Expr.fnAddr` target symbols in an expression. -/
@[expose] public def collectFnAddrExprAux {rs : List Ty} (acc : List Sym) :
    Expr (fun _ => Unit) (fun _ => Unit) rs → List Sym
  | .let_ _ k | .call _ _ k _ | .callTable _ _ _ k | .callInd _ _ k =>
    collectFnAddrExprAux acc (k (Tup.units _))
  | .roAddr _ k | .load _ _ k => collectFnAddrExprAux acc (k ())
  | .fnAddr sym k => collectFnAddrExprAux (sym :: acc) (k ())
  | .store _ _ k => collectFnAddrExprAux acc k
  | .stackalloc _ _ body k =>
    collectFnAddrExprAux (collectFnAddrExprAux acc (body () ())) (k (Tup.units _))
  | .jnz _ t e => collectFnAddrExprAux (collectFnAddrExprAux acc t) e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => acc
  | .group bodies k =>
    collectFnAddrExprAux (collectFnAddrBlocksAux acc (bodies (Tup.units _))) (k (Tup.units _))
/-- Accumulator-based collector of `Expr.fnAddr` target symbols in block groups. -/
@[expose] public def collectFnAddrBlocksAux {rs : List Ty} (acc : List Sym) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → List Sym
  | _, .nil => acc
  | _, .cons b rest => collectFnAddrBlocksAux (collectFnAddrExprAux acc (b (Tup.units _))) rest
end

/-- Collect all `.fnPtr` relocation target symbols occurring in `ds`. -/
@[expose] public def rodataFnPtrSyms (ds : List RodataDef) : List Sym :=
  ds.flatMap fun d => d.items.filterMap fun
    | .fnPtr s => some s
    | _ => none

/-- Computable address-taken symbol set of `M`: all `.fnPtr` targets in `M.rodata` plus all
`Expr.fnAddr` targets across `M.fns`. -/
@[expose] public def addrTakenSyms (M : Module) : List Sym :=
  let fromFns := M.fns.foldl
    (fun acc f =>
      collectFnAddrExprAux acc (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as)))
    []
  (rodataFnPtrSyms M.rodata ++ fromFns).eraseDups

/-- Any `.fnPtr s` item in `M.rodata` belongs to `addrTakenSyms M`. -/
public theorem mem_addrTakenSyms_of_rodata {M : Module} {d : RodataDef} {s : Sym}
    (hd : d ∈ M.rodata) (hit : RodataItem.fnPtr s ∈ d.items) :
    (addrTakenSyms M).contains s = true := by
  rw [List.contains_iff_mem]
  dsimp only [addrTakenSyms, rodataFnPtrSyms]
  rw [List.mem_eraseDups]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, hd,
    List.mem_filterMap.mpr ⟨.fnPtr s, hit, rfl⟩⟩)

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
public theorem wpRoInd_agree_of_callsOk {ro : RoState} {Γ Γ' : Env} {Ψ Ψ' : CodeSpecEnv}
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

/-- Sequential non-circular `Env` builder pairing every function `g` with `(codeSpecOfBounds ...)`
where `acc` contains strictly preceding callees `(pre.zipWith ...).reverse`. -/
@[expose] public def extendStratEnv (ro : RoState) (indBudget : Nat)
    (acc : List (SigEntry × Nat)) (g : Fn) (Γ : Env) : Env :=
  fun nm as rs xs m Q X =>
    if h : nm = g.name ∧ as = g.as ∧ rs = g.rs then
      Func.wpRoInd ro Γ (codeSpecOfBounds ro Γ indBudget acc (fun _ _ _ _ _ _ _ => False))
        g.body (h.2.1 ▸ xs) m (fun r => Q (h.2.2 ▸ r)) X
    else Γ nm as rs xs m Q X

@[expose] public def stratChainAux (ro : RoState) (indBudget : Nat) :
    List (Fn × Nat) → List (SigEntry × Nat) → Env → Env
  | [], _, Γ => Γ
  | (g, b) :: rest, acc, Γ =>
    stratChainAux ro indBudget rest ((g.sig, b) :: acc)
      (extendStratEnv ro indBudget acc g Γ)

/-- Unified stratified `Env` for any BoringSSL module `M` (`100%` of functions active,
`0` exclusions, `<= std3`, zero per-function bloat). -/
@[expose] public def bsslStratEnv (M : Module) (indBudget : Nat) (bounds : List (Sym × Nat))
    (ro : RoState) : Env :=
  stratChainAux ro indBudget (M.fns.zip (bounds.map Prod.snd)) []
    (fun _ _ _ _ _ _ _ => False)

private theorem extendStratEnv_mono (ro : RoState) (indBudget : Nat)
    (acc : List (SigEntry × Nat)) (g : Fn) (Γ : Env)
    (hempty : ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → False) :
    ∀ nm as rs xs m Q X, Γ nm as rs xs m Q X →
      extendStratEnv ro indBudget acc g Γ nm as rs xs m Q X := by
  intro nm as rs xs m Q X h
  dsimp only [extendStratEnv]
  split
  · next hEq =>
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact absurd h (hempty xs m Q X)
  · exact h

private theorem stratChainAux_notin (ro : RoState) (indBudget : Nat) :
    ∀ (ps : List (Fn × Nat)) (acc : List (SigEntry × Nat)) (Γ : Env)
      (nm : Sym) (as rs : List Ty),
      nm ∉ ps.map (fun p => p.1.name) →
      stratChainAux ro indBudget ps acc Γ nm as rs = Γ nm as rs
  | [], _, _, _, _, _, _ => rfl
  | (g, b) :: rest, acc, Γ, nm, as, rs, hni => by
    have hnx : nm ≠ g.name ∧ nm ∉ rest.map (fun p => p.1.name) := by
      simpa [List.map_cons, List.mem_cons, not_or] using hni
    change stratChainAux ro indBudget rest ((g.sig, b) :: acc)
        (extendStratEnv ro indBudget acc g Γ) nm as rs = Γ nm as rs
    rw [stratChainAux_notin ro indBudget rest _ _ nm as rs hnx.2]
    funext a b c d; dsimp only [extendStratEnv]; simp [hnx.1]

private theorem stratChainAux_mono (ro : RoState) (indBudget : Nat) :
    ∀ (ps : List (Fn × Nat)) (acc : List (SigEntry × Nat)) (Γ : Env),
      (ps.map (fun p => p.1.name)).Nodup →
      (∀ p ∈ ps, ∀ xs m Q X, Γ p.1.name p.1.as p.1.rs xs m Q X → False) →
      (∀ nm as rs xs m Q X, Γ nm as rs xs m Q X →
        stratChainAux ro indBudget ps acc Γ nm as rs xs m Q X)
  | [], _, _, _, _ => fun _ _ _ _ _ _ _ h => h
  | (g, b) :: rest, acc, Γ, hnd, hempty => by
    have hnd' := List.nodup_cons.mp hnd
    have hmono1 := extendStratEnv_mono ro indBudget acc g Γ
      (hempty (g, b) List.mem_cons_self)
    have hempty' : ∀ p ∈ rest, ∀ xs m Q X,
        extendStratEnv ro indBudget acc g Γ p.1.name p.1.as p.1.rs xs m Q X → False := by
      intro p hp xs m Q X hex
      dsimp only [extendStratEnv] at hex
      split at hex
      · next hEq =>
        exact hnd'.1 (by simpa [hEq.1] using List.mem_map_of_mem (f := fun q => q.1.name) hp)
      · exact hempty p (List.mem_cons_of_mem _ hp) xs m Q X hex
    have ih := stratChainAux_mono ro indBudget rest ((g.sig, b) :: acc)
      (extendStratEnv ro indBudget acc g Γ) hnd'.2 hempty'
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

private theorem stratChainAux_append (ro : RoState) (indBudget : Nat) :
    ∀ (l1 l2 : List (Fn × Nat)) (acc : List (SigEntry × Nat)) (Γ : Env),
      stratChainAux ro indBudget (l1 ++ l2) acc Γ =
      stratChainAux ro indBudget l2 (l1.reverse.map (fun p => (p.1.sig, p.2)) ++ acc)
        (stratChainAux ro indBudget l1 acc Γ)
  | [], _, _, _ => rfl
  | (g, b) :: gs, l2, acc, Γ => by
    simp only [List.cons_append, stratChainAux, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc]
    exact stratChainAux_append ro indBudget gs l2 ((g.sig, b) :: acc) _

/-- Decidable check that for every `[i64]`-returning function `f`, no suffix function
`g ∈ f :: post` in `targets` shares an indirect-call signature `(as, bs) ∈ fnIndSigs f`. -/
@[expose] public def moduleIndPostSigDisjointTargets (targets : List Sym) : List Fn → Bool
  | [] => true
  | f :: post =>
    let okHere :=
      if f.rs == [i64] then
        if exprHasAnyIndSig (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as)) then
          let indSigs := fnIndSigs f
          (f :: post).all fun g => !targets.contains g.name || !indSigs.contains (g.as, g.rs)
        else true
      else true
    okHere && moduleIndPostSigDisjointTargets targets post

private theorem moduleIndPostSigDisjointTargets_split (targets : List Sym) :
    ∀ (fns pre post : List Fn) (f : Fn),
      moduleIndPostSigDisjointTargets targets fns = true →
      fns = pre ++ f :: post → f.rs = [i64] →
      ∀ g ∈ f :: post, targets.contains g.name = true → (g.as, g.rs) ∉ fnIndSigs f
  | [], pre, _, _, _, h, _ => by cases pre <;> simp at h
  | x :: xs, pre, post, f, hd, hsp, hrs => by
    simp only [moduleIndPostSigDisjointTargets, Bool.and_eq_true] at hd
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      simp only [hrs, beq_self_eq_true, ↓reduceIte] at hd
      intro g hg htgt hmem
      have hany := exprHasAnyIndSig_of_mem_fnIndSigs x g.as g.rs hmem
      have hall := hd.1
      simp only [hany, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
      rcases hall g hg with hnot | hnoc
      · rw [htgt] at hnot; exact Bool.noConfusion hnot
      · have hcon : (fnIndSigs x).contains (g.as, g.rs) = true := List.contains_iff_mem.mpr hmem
        rw [hcon] at hnoc
        exact Bool.noConfusion hnoc
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hsp
      rcases hsp with ⟨rfl, htail⟩
      exact moduleIndPostSigDisjointTargets_split targets xs ys post f hd.2 htail hrs

/-- One-shot generic proof of BOTH `StratifiedFnsOk` and `StratifiedBodyOkTargets` for
`bsslStratEnv M` with `100%` of functions active (`0` exclusions). -/
public theorem bsslStrat_fns_and_body_ok (M : Module) (targets : List Sym) (indBudget : Nat)
    (bounds : List (Sym × Nat))
    (hnd : (M.fns.map Fn.name).Nodup)
    (hlen : bounds.length = M.fns.length)
    (hwfCalls : ∀ pre f post, M.fns = pre ++ f :: post → f.Wf ∧ f.callsOk (pre.map Fn.sig) [])
    (hdisjPost : moduleIndPostSigDisjointTargets targets M.fns = true) :
    StratifiedFnsOk M (bsslStratEnv M indBudget bounds) indBudget bounds ∧
    StratifiedBodyOkTargets M (bsslStratEnv M indBudget bounds) targets indBudget bounds := by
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
        bsslStratEnv M indBudget bounds ro f.name f.as f.rs =
          extendStratEnv ro indBudget acc_pre f Γ_pre f.name f.as f.rs := by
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
    let Γ_pre := stratChainAux ro indBudget
      (pre.zip ((bounds.map Prod.snd).take pre.length)) [] (fun _ _ _ _ _ _ _ => False)
    let acc_pre := (pre.zip ((bounds.map Prod.snd).take pre.length)).reverse.map
      (fun p => (p.1.sig, p.2))
    refine ⟨Γ_pre, acc_pre, ?_, ?_, ?_, ?_⟩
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
          stratChainAux ro indBudget ((f :: post).zip (bf :: btail)) acc_pre Γ_pre := by
        dsimp only [bsslStratEnv]
        rw [hzip, hbdDrop, stratChainAux_append]
        simp only [List.append_nil]
        rfl
      rw [hfull_eq, stratChainAux_notin _ _ _ _ _ _ _ _ hg_notin_tail]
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
        have hpre_bot := stratChainAux_notin ro indBudget
          (pre.zip ((bounds.map Prod.snd).take pre.length)) []
          (fun _ _ _ _ _ _ _ => False) p.1.name p.1.as p.1.rs hp_notin_pre
        dsimp only [Γ_pre] at hgp
        rw [hpre_bot] at hgp
        exact hgp
      have hfull_eq : bsslStratEnv M indBudget bounds ro =
          stratChainAux ro indBudget ((f :: post).zip (bf :: btail)) acc_pre Γ_pre := by
        dsimp only [bsslStratEnv]
        rw [hzip, hbdDrop, stratChainAux_append]
        simp only [List.append_nil]
        rfl
      rw [hfull_eq]
      exact stratChainAux_mono ro indBudget ((f :: post).zip (bf :: btail))
        acc_pre Γ_pre hnd_tail hempty_tail
    · have hfull_eq : bsslStratEnv M indBudget bounds ro =
          stratChainAux ro indBudget ((f :: post).zip (bf :: btail)) acc_pre Γ_pre := by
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
      change stratChainAux ro indBudget (post.zip btail) ((f.sig, bf) :: acc_pre)
          (extendStratEnv ro indBudget acc_pre f Γ_pre) f.name f.as f.rs = _
      exact stratChainAux_notin ro indBudget (post.zip btail) _ _
        f.name f.as f.rs hf_notin_post
  constructor
  · intro ro _ pre f post hsp
    obtain ⟨hwf, _⟩ := hwfCalls pre f post hsp
    refine ⟨hwf, fun xs m P E hf_in => ?_⟩
    obtain ⟨Γ_pre, acc_pre, hacc, _, hmono, hfeq⟩ := hchainFns ro pre post f hsp
    rw [hfeq] at hf_in
    dsimp only [extendStratEnv] at hf_in
    simp only [and_self, ↓reduceDIte] at hf_in
    refine wpRoInd_conseq (RoState.CodeExtends.refl ro) hmono ?_
      (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hf_in
    intro p as bs ys m' Q' X' hPsi
    rw [hacc] at hPsi
    simpa [List.map_take] using codeSpecOfBounds_mono_env hmono p as bs ys m' Q' X' hPsi
  · intro fn as body hmem ro _ xs m Q hwp
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
    let f : Fn := ⟨fn, as, [i64], body⟩
    obtain ⟨hwf, hcalls⟩ := hwfCalls pre f post hsp
    obtain ⟨Γ_pre, acc_pre, hacc, hpre_eq, _, hfeq⟩ := hchainFns ro pre post f hsp
    rw [hfeq]
    dsimp only [extendStratEnv]
    simp only [and_self, ↓reduceDIte]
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
          stratifiedCodeSpecTargets M (bsslStratEnv M indBudget bounds) targets indBudget bounds ro
            p cs ds ys m' P' E' →
          codeSpecOfBounds ro Γ_pre indBudget acc_pre (fun _ _ _ _ _ _ _ => False)
            p cs ds ys m' P' E' := by
      intro cs ds hindSig p ys m' P' E' hspec
      rcases hspec with hf | ⟨e, he_mem, had, hcs_eq, hds_eq, hle, hG⟩
      · exact False.elim hf
      · obtain ⟨he_rev, he_tgt⟩ := List.mem_filter.mp he_mem
        have he_zip : e ∈ (M.fns.zip (bounds.map Prod.snd)).map (fun q => (q.1.sig, q.2)) := by
          have hrev := List.mem_reverse.mp he_rev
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
          exfalso
          have hind_mem := exprHasIndSig_mem_fnIndSigs f cs ds hindSig
          have hdisj := moduleIndPostSigDisjointTargets_split targets M.fns pre post f
            hdisjPost hsp rfl q.1 gmem he_tgt
          have has_eq : q.1.as = cs := had
          have hrs_eq : q.1.rs = ds := hcs_eq
          have hsig_eq : (q.1.as, q.1.rs) = (cs, ds) := Prod.ext has_eq hrs_eq
          exact hdisj (hsig_eq ▸ hind_mem)
    exact wpRoInd_agree_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units as))
      hcalls hΓ_ok hΨ_ok m hwp

private theorem hs_fsm_mem_full {g : Fn} (hg : g ∈ bssl_hs_fsm_fns) :
    g ∈ bsslTls13FullMod.fns := by
  simp only [bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns, List.mem_append]
  exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hg)))))

private theorem bsslNativeWrapperFns_callsOk :
    Module.checkFnsCallsOk [] [] (bsslTls13FullMod.fns.map Fn.sig) bsslNativeWrapperFns = true := by
  t_kernel_rfl

private theorem bsslNativeWrapperFns_wf : ∀ fn ∈ bsslNativeWrapperFns, fn.Wf := by
  intro fn hmem
  simp only [bsslNativeWrapperFns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bsslNativeExpectFlight_wf
  · exact bsslNativeExpectFlightInd_wf
  · exact bsslNativeExpectFnAddr_wf
  · exact bsslNativeHsProbe_wf
  · exact bsslNativeMemzeroU8_wf
  · exact bsslNativeCtZeroMask_wf
  · exact bsslNativeRecBuildNonce_wf
  · exact bsslNativeKsValidCipher_wf
  · exact bsslNativeHsHkdfExtract_wf

private theorem bsslTls13NativeMod_wf_calls :
    ∀ pre f post, bsslTls13NativeMod.fns = pre ++ f :: post →
      f.Wf ∧ f.callsOk (pre.map Fn.sig) [] := by
  intro pre f post hsp
  have hfull_eq : bsslTls13NativeMod.fns = bsslTls13FullMod.fns ++ bsslNativeWrapperFns := rfl
  rw [hfull_eq] at hsp
  by_cases hlt : pre.length < bsslTls13FullMod.fns.length
  · obtain ⟨post₀, hsp₀⟩ := list_append_split_left hsp hlt
    obtain ⟨hwf, hcalls, _⟩ := bsslTls13FullMod_calls_ro_wf_ok pre f post₀ hsp₀
    exact ⟨hwf, hcalls⟩
  · obtain ⟨rem, rfl, hsuf⟩ := list_append_split_right hsp (Nat.le_of_not_lt hlt)
    have hc := Module.checkFnsCallsOk_ok [] [] bsslTls13FullMod.fns bsslNativeWrapperFns
      rem f post bsslNativeWrapperFns_callsOk hsuf
    exact ⟨bsslNativeWrapperFns_wf f (hsuf ▸ by simp), by simpa [List.map_append] using hc⟩

public theorem bsslTls13NativeMod_indPostSigDisjoint :
    moduleIndPostSigDisjointTargets (addrTakenSyms bsslTls13NativeMod)
      bsslTls13NativeMod.fns = true := by
  t_kernel_rfl

/-- Stratified certification bundle for `bsslTls13NativeMod` under any compiled `bounds`
(`100%` of functions active, `0` exclusions). -/
public theorem bsslTls13NativeMod_strat_ok (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    StratifiedFnsOk bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds) indBudget bounds ∧
    StratifiedBodyOkTargets bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (addrTakenSyms bsslTls13NativeMod) indBudget bounds :=
  bsslStrat_fns_and_body_ok bsslTls13NativeMod (addrTakenSyms bsslTls13NativeMod) indBudget bounds
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13NativeMod_allNamesNodup).1).1
    hlen bsslTls13NativeMod_wf_calls bsslTls13NativeMod_indPostSigDisjoint

/-! ## 4. Closed BoringSSL Handshake & Constant-Time `WP` Bridges -/

/-- Lift a closed `WP` predicate into `bsslStratEnv` for ANY module `M`
containing `g` at a suffix position (`M.fns = pre ++ g :: post`). -/
public theorem bsslStratEnv_of_split {M : Module} {indBudget : Nat} {bounds : List (Sym × Nat)}
    {ro : RoState} (hnd : (M.fns.map Fn.name).Nodup) (hlen : bounds.length = M.fns.length)
    {pre post : List Fn} {g : Fn} (hsp : M.fns = pre ++ g :: post)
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
    let Γ_pre := stratChainAux ro indBudget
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
          stratChainAux ro indBudget ((g :: post).zip (bg :: btail)) acc_pre Γ_pre := by
        dsimp only [bsslStratEnv]; rw [hzip, hd, stratChainAux_append]
        simp only [List.append_nil]; rfl
      rw [hfull, stratChainAux_notin _ _ _ _ _ _ _ _ hnotin]
    have hg_notin : g.name ∉ (post.zip btail).map (fun p => p.1.name) := by
      have h1 : (pre.map Fn.name ++ (g :: post).map Fn.name).Nodup := by
        simpa [hsp, List.map_append] using hnd
      have hnd_g := List.nodup_cons.mp (List.nodup_append.mp h1).2.1
      intro hm
      obtain ⟨p, hp, hpn⟩ := List.mem_map.mp hm
      exact hnd_g.1 (hpn ▸ List.mem_map_of_mem (List.of_mem_zip hp).1)
    have hfull : bsslStratEnv M indBudget bounds ro =
        stratChainAux ro indBudget ((g :: post).zip (bg :: btail)) acc_pre Γ_pre := by
      dsimp only [bsslStratEnv]; rw [hzip, hd, stratChainAux_append]
      simp only [List.append_nil]; rfl
    rw [hfull, List.zip_cons_cons]
    change stratChainAux ro indBudget (post.zip btail) ((g.sig, bg) :: acc_pre)
        (extendStratEnv ro indBudget acc_pre g Γ_pre) g.name g.as g.rs xs m Q X
    rw [stratChainAux_notin ro indBudget (post.zip btail) _ _ g.name g.as g.rs hg_notin]
    dsimp only [extendStratEnv]
    simp only [and_self, ↓reduceDIte]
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
       Eq ([UInt8.ofBitVec 0#8].At (hsPtr + 23#64)) ⋆ R)) m := by fperm hm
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
       Eq (Int.toBytes 4 waitV.toInt |>.At (hsPtr + 4#64)) ⋆ R)) m1 := by
    fperm hm1_raw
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
       Eq ([UInt8.ofBitVec 0#8].At (hsPtr + 23#64)) ⋆ R)) m1 := by
    fperm hm1_raw
  have hldSt : loadVal (roLoadMem ro.mem m1) i32 hsPtr = some 14#32 := by
    apply loadVal_roLoadMem_of_mem
    have hbv := loadVal_toBytes_bits (n := 32) (by decide) hm1_st
    rwa [BitVec.ofInt_toInt] at hbv
  have hm1_wait : (Eq (Int.toBytes 4 waitV.toInt |>.At (hsPtr + 4#64)) ⋆
      (Eq (Int.toBytes 8 (0#64 : BitVec 64).toInt |>.At outLenPtr) ⋆
       Eq (Int.toBytes 4 (14#32 : BitVec 32).toInt |>.At hsPtr) ⋆
       Eq ([UInt8.ofBitVec 0#8].At (hsPtr + 23#64)) ⋆ R)) m1 := by
    fperm hm1_raw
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

/-- ABI for `bssl_native_expect_flight[_ind|_fnaddr](hs)`: one `SSL_HANDSHAKE` buffer. -/
@[expose] public def bsslExpectFlightAbi : NativeAbi :=
  { args := #[.ptr 0], scratch := #[], outs := #[] }

@[expose] public def bsslExpectFlightDom : NativeDom :=
  fun ins =>
    nativeArenaDom bsslExpectFlightAbi 65536 ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (bs.length = SSL_HANDSHAKE.sizeof)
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

private theorem bsslCtMemeq_callSpec_gen (M : Module) (targets : List Sym) (indBudget : Nat)
    (bounds : List (Sym × Nat)) (hmem : bsslCtMemeqFn ∈ M.fns) :
    QbeCallSpecRoAt M (bsslStratEnv M indBudget bounds)
      (stratifiedCodeSpecTargets M (bsslStratEnv M indBudget bounds) targets indBudget bounds)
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
          have hm2 : (Eq (b1.2.At b1.1) ⋆ Eq (b0.2.At b0.1)) m := by
            fperm hm1
          dsimp only [bsslCtMemeqAbi, nativeArgs, evalNativeArg]
          have hwp := bssl_ct_memeq_wp ro (bsslStratEnv M indBudget bounds ro)
            (stratifiedCodeSpecTargets M (bsslStratEnv M indBudget bounds) targets
              indBudget bounds ro)
            (b0.1, b1.1, BitVec.ofNat 64 b0.2.length, ()) m
            (fun r m' => ∃ outs, ArenaReadsOuts m' [] bsslCtMemeqAbi.outs outs ∧
              bsslCtMemeqPost ins ⟨r.1, outs⟩)
            (fun _ _ _ _ => False)
            ⟨b0.2, b1.2, by simp [Nat.mod_eq_of_lt hlenLt],
              by rw [← hlen_eq]; simp [Nat.mod_eq_of_lt hlenLt],
              Or.inl ⟨_, hm1⟩, Or.inl ⟨_, hm2⟩,
              ⟨#[], ⟨rfl, fun _ hj => by simp [bsslCtMemeqAbi] at hj⟩, by
                simp only [bsslCtMemeqPost, Array.getElem?_eq_getElem hlt0,
                  Array.getElem?_eq_getElem hlt1, ← hb0, ← hb1, true_and]⟩⟩
          exact hwp

public theorem bsslCtMemeq_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat)) :
    QbeCallSpecRoAt bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (stratifiedCodeSpecTargets bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod indBudget bounds)
        (addrTakenSyms bsslTls13NativeMod) indBudget bounds)
      "bssl_ct_memeq" bsslCtMemeqAbi bsslCtMemeqDom bsslCtMemeqPost :=
  bsslCtMemeq_callSpec_gen bsslTls13NativeMod (addrTakenSyms bsslTls13NativeMod)
    indBudget bounds (by
    simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
      bssl_lc_core_fns, List.mem_append]
    left; right; left; left; left; left; left; left; left; left; left; left; left; left
    dsimp only [Crypto.Mem.bssl_mem_fns, bsslCtMemeqFn]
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

public theorem cert_hs_sizeof_bounds :
    40 ≤ SSL_HANDSHAKE.sizeof ∧ SSL_HANDSHAKE.sizeof ≤ 65536 := by
  decide

public theorem cert_sep_slice_focus_23 (p : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = SSL_HANDSHAKE.sizeof)
    (hm : (Eq (bs.At p) ⋆ R) m) :
    (Eq (((bs.drop 23).take 1).At (p + 23#64)) ⋆
      (Eq ((bs.drop 24).At (p + 23#64 + 1#64)) ⋆
        (Eq ((bs.take 23).At p) ⋆ R))) m := by
  have ⟨hhsLo, hhsHi⟩ := cert_hs_sizeof_bounds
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
    rw [ha1] at hsep1; fperm hsep1
  have h2len : mid.length + htail.length ≤ 2 ^ 64 := by
    dsimp only [mid, htail]; simp; omega
  have ha2 := Mem.At_append_sep mid htail (p + 23#64) h2len
  rw [hml] at ha2
  have h2 : ((Eq (hpref.At p) ⋆ (Eq (mid.At (p + 23#64)) ⋆
      Eq (htail.At (p + 23#64 + 1#64)))) ⋆ R) m := by
    rw [← ha2]; fperm hsep2
  dsimp only [hpref, mid, htail] at h2 ⊢
  fperm h2

private theorem bssl_tls13_expect_flight_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = SSL_HANDSHAKE.sizeof) (hm : (Eq (bs.At hsPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if bs.getD 23 0 == 0 then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (hsPtr, ()) m Q X := by
  have ⟨hhsLo, _⟩ := cert_hs_sizeof_bounds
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

private theorem bsslExpectFlight_common (M : Module) (targets : List Sym) (indBudget : Nat)
    (bounds : List (Sym × Nat)) (hnd : (M.fns.map Fn.name).Nodup)
    (hlen : bounds.length = M.fns.length)
    (hmem_w : bsslNativeExpectFlightFn ∈ M.fns)
    {pre post : List Fn} (hsp_e : M.fns = pre ++ bsslExpectFlightFn :: post) :
    QbeCallSpecRoAt M (bsslStratEnv M indBudget bounds)
      (stratifiedCodeSpecTargets M (bsslStratEnv M indBudget bounds) targets indBudget bounds)
      "bssl_native_expect_flight" bsslExpectFlightAbi bsslExpectFlightDom bsslExpectFlightPost := by
  refine ⟨bsslNativeExpectFlightBody, hmem_w, by decide,
    fun _ hdom => nativeArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr _ _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have h0 := (Bool.and_eq_true _ _).mp h1.1
  have hsz1 : ins.size = 1 := by simpa using h0.2
  have hhsLen := h1.2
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
        have hlenB : b0.2.length = SSL_HANDSHAKE.sizeof := by
          rw [hb0]
          simpa [Array.getElem?_eq_getElem hlt0] using hhsLen
        have hm1 : (Eq (b0.2.At b0.1) ⋆ emp) m := by simpa [arenaMem, sep_emp] using hm
        dsimp only [Func.wpRoInd, bsslNativeExpectFlightBody, wpRoInd, op1, Op.wp, OpCode.wp,
          vals, Arg.val, i64, bsslExpectFlightAbi, nativeArgs, evalNativeArg]
        refine ⟨fun r m' => r.1 = (if b0.2.getD 23 0 == 0 then 1#32 else 0#32) ∧ m' = m,
          fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ hf => hf⟩
        · exact bsslStratEnv_of_split hnd hlen hsp_e (fun _ _ _ _ =>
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
    simp only [bsslExpectFlightFn, bssl_hs_fsm_fns, List.mem_append]
    left; left; left; right
    dsimp only [Ssl.Tls13Client.bssl_tls13_client_fns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

public theorem bsslExpectFlight_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    QbeCallSpecRoAt bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (stratifiedCodeSpecTargets bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod indBudget bounds)
        (addrTakenSyms bsslTls13NativeMod) indBudget bounds)
      "bssl_native_expect_flight" bsslExpectFlightAbi bsslExpectFlightDom bsslExpectFlightPost := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem (by
    dsimp only [bsslTls13NativeMod]
    exact List.mem_append_left _ bsslExpectFlightFn_mem_full :
      bsslExpectFlightFn ∈ bsslTls13NativeMod.fns)
  exact bsslExpectFlight_common bsslTls13NativeMod (addrTakenSyms bsslTls13NativeMod)
    indBudget bounds
    (List.nodup_append.mp (List.nodup_append.mp bsslTls13NativeMod_allNamesNodup).1).1
    hlen (by dsimp only [bsslTls13NativeMod]; exact List.mem_append_right _ List.mem_cons_self) hsp

/-- Direct `Func.wpRoInd` specification for `bssl_native_expect_flight_fnaddr` under any
stratified module `M` once `ro.codeAddr "bssl_tls13_expect_flight" = some fp` is supplied. -/
public theorem bsslExpectFlightFnAddr_wp (M : Module) (targets : List Sym) (indBudget : Nat)
    (bounds : List (Sym × Nat)) (hnd : (M.fns.map Fn.name).Nodup)
    (hlen : bounds.length = M.fns.length)
    {pre post : List Fn} (hsp_e : M.fns = pre ++ bsslExpectFlightFn :: post)
    (hb_e : ∃ b ≤ indBudget, (bsslExpectFlightFn.sig, b) ∈
      ((M.fns.zipWith (fun g bd => (g.sig, bd)) (bounds.map Prod.snd)).reverse.filter
        (fun e => targets.contains e.1.1)))
    (ro : RoState) (_hconf : RoConformsAt M ro)
    (hfp_ex : ∃ fp, ro.codeAddr "bssl_tls13_expect_flight" = some fp)
    (ins : NativeInputs) (hdom : bsslExpectFlightDom ins = true)
    (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs bsslExpectFlightAbi.scratch)
    (m : Mem 64) (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    Func.wpRoInd ro (bsslStratEnv M indBudget bounds ro)
      (stratifiedCodeSpecTargets M (bsslStratEnv M indBudget bounds) targets indBudget bounds ro)
      bsslNativeExpectFnAddrBody (nativeArgs inBufs scrBufs bsslExpectFlightAbi.args.toList) m
      (fun rets m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' scrBufs bsslExpectFlightAbi.outs outs ∧
        bsslExpectFlightPost ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) := by
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have h0 := (Bool.and_eq_true _ _).mp h1.1
  have hsz1 : ins.size = 1 := by simpa using h0.2
  have hhsLen := h1.2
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
        have hlenB : b0.2.length = SSL_HANDSHAKE.sizeof := by
          rw [hb0]; simpa [Array.getElem?_eq_getElem hlt0] using hhsLen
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
        · exact bsslStratEnv_of_split hnd hlen hsp_e (fun _ _ _ _ =>
            bssl_tls13_expect_flight_bytes_wp ro _ _ b0.1 b0.2 emp m hlenB hm1 _ _ ⟨rfl, rfl⟩)
        · rintro ⟨r, ⟨⟩⟩ m' ⟨hr, rfl⟩
          dsimp only at hr
          refine ⟨#[], ⟨rfl, fun _ hj => by simp at hj⟩, ?_⟩
          have hz_ext : BitVec.setWidth 64 r = (if b0.2.getD 23 0 == 0 then 1#64 else 0#64) := by
            rw [hr]; split <;> rfl
          simpa only [bsslExpectFlightPost, Array.getElem?_eq_getElem hlt0, ← hb0, and_true]
            using hz_ext

#assert_std3 bsslNativeExpectFlight_wf
#assert_std3 bsslNativeExpectFlightInd_wf
#assert_std3 bsslNativeExpectFnAddr_wf
#assert_std3 bsslNativeHsProbe_wf
#assert_std3 bsslNativeMemzeroU8_wf
#assert_std3 bsslNativeCtZeroMask_wf
#assert_std3 bsslNativeRecBuildNonce_wf
#assert_std3 bsslNativeKsValidCipher_wf
#assert_std3 bsslNativeHsHkdfExtract_wf
#assert_std3 wpRoInd_agree_of_callsOk
#assert_std3 bsslTls13NativeMod_allNamesNodup
#assert_std3 bsslTls13NativeMod_rodataWf
#assert_std3 bsslTls13NativeMod_noCallTables
#assert_std3 mem_addrTakenSyms_of_rodata
#assert_std3 bsslStrat_fns_and_body_ok
#assert_std3 bsslTls13NativeMod_indPostSigDisjoint
#assert_std3 bsslTls13NativeMod_strat_ok
#assert_std3 bssl_tls13_client_step_done_wp
#assert_std3 bsslCtMemeq_native_callSpec
#assert_std3 bsslExpectFlight_native_callSpec
#assert_std3 bsslExpectFlightFnAddr_wp
#assert_std3 bsslStratEnv_of_split
#assert_std3 cert_ui8_toBytes_one
#assert_std3 cert_ui8_zext32_eq_zero_iff
#assert_std3 cert_hs_sizeof_bounds
#assert_std3 cert_sep_slice_focus_23

end LeanQbe.T.Examples.BoringSsl.Cert
