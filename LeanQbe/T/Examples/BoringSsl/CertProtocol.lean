/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Cert
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Native ABI Protocol Certificates (`BoringSsl.CertProtocol`)

Strictly architecture-free (`0` ISA imports, `framecalc.check true`, `0` C191, `0`
`sorry`/`admit`/`native_decide`/`bv_decide`/custom axioms, `<= std3`) FrameCalc V2.9 bridge
lifting the functional cryptographic and TLS 1.3 protocol proofs from `Proofs.{Base,LibCrypto,
Record,RecordOpenCt,KeySchedule}` onto closed `QbeCallSpecRoAt bsslTls13NativeMod` native ABI
contracts for dual-architecture `byteSemRoRel` realization:
1. `bsslCryptoBase_in_stratEnv`: lifts all 8 verified crypto-base modules into
   `bsslStratEnv bsslTls13NativeMod`.
2. `bsslMemzeroU8_native_callSpec` (`bssl_native_memzero_u8`) &
   `bsslCtZeroMask_native_callSpec` (`bssl_native_ct_zero_mask`).
3. `bsslRecBuildNonce_native_callSpec` (`bssl_native_rec_build_nonce` -> `Tls13.tls13RecordNonce`).
4. `bsslKsValidCipher_native_callSpec` (`bssl_native_ks_valid_cipher`) & direct RFC 5869/8446
   HKDF-Extract (`hkdf_extract_sha256_bssl_outlen`, `bssl_hkdf_extract_sha384`).
5. Direct `bssl_tls_seal_record` & `bssl_tls_open_record` native ABI alert-code contracts plus the
   symbolic TLS 1.3 record seal/open roundtrip bridge (`bsslTlsRecord_seal_open_roundtrip`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.CertProtocol

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Cert
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open scoped LeanQbe.T.FC

/-! ## 1. Shared Stratified Split, Crypto-Base Lifting, & Arena Helpers -/

private theorem native_nd : (bsslTls13NativeMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp bsslTls13NativeMod_allNamesNodup).1).1

private theorem protoArenaDom_65536_to_max {abi : NativeAbi} {ins : NativeInputs}
    (h : nativeArenaDom abi 65536 ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true := by
  unfold nativeArenaDom NativeAbi.guardDom at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Nat.le_trans h.2 (by unfold maxNativeArenaBytes; decide)⟩

private theorem arenaReadsOuts_singleton_eq {m' : Mem 64} {s0 : BitVec 64 × List UInt8}
    {len : Nat} {outBs : List UInt8} {R : Mem 64 → Prop}
    (hlen : outBs.length = len) (hfit : len ≤ 2 ^ 64) (hm' : (Eq (outBs.At s0.1) ⋆ R) m') :
    ArenaReadsOuts m' [s0] #[(0, len)] #[outBs] := by
  subst hlen
  exact ArenaReadsOuts.singleton (by simpa [List.getD] using loadBytes_sep_At hfit hm')

private theorem sep_eq_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : bs.length = n) (hm : (Eq (bs.At a) ⋆ R) m) :
    (region a n ⋆ R) m :=
  sep_mono (fun _ hf => ⟨bs, hn, hf.symm⟩) hm

private theorem list_take_drop_split {α : Type _} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
  have h1 := (List.take_append_drop i xs).symm
  rwa [List.drop_eq_getElem_cons hi] at h1

private theorem nat_le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := nat_le_sum_of_mem ht; omega

private theorem arena_in1 {inBufs : List (BitVec 64 × List UInt8)} {ins : NativeInputs}
    (hsz : ins.size = 1) (hin : ArenaMatchesInputs inBufs ins) :
    ∃ b0, inBufs = [b0] ∧ b0.2 = ins[0]'(by omega) := by
  obtain ⟨hL, hE⟩ := hin
  rcases inBufs with _ | ⟨b0, _ | _⟩
  · simp [hsz] at hL
  · exact ⟨b0, rfl, hE 0 (by omega)⟩
  · simp [hsz] at hL
private theorem arena_in2 {inBufs : List (BitVec 64 × List UInt8)} {ins : NativeInputs}
    (hsz : ins.size = 2) (hin : ArenaMatchesInputs inBufs ins) :
    ∃ b0 b1, inBufs = [b0, b1] ∧ b0.2 = ins[0]'(by omega) ∧ b1.2 = ins[1]'(by omega) := by
  obtain ⟨hL, hE⟩ := hin
  rcases inBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
  · simp [hsz] at hL
  · simp [hsz] at hL
  · exact ⟨b0, b1, rfl, hE 0 (by omega), hE 1 (by omega)⟩
  · simp [hsz] at hL
private theorem arena_scr0 {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[]) : scrBufs = [] := by
  obtain ⟨hL, _⟩ := hscr; cases scrBufs with | nil => rfl | cons _ _ => simp at hL
private theorem arena_scr1 {scrBufs : List (BitVec 64 × List UInt8)} {n : Nat}
    (hscr : ArenaMatchesScratch scrBufs #[n]) :
    ∃ s0, scrBufs = [s0] ∧ s0.2 = List.replicate n 0 := by
  obtain ⟨hL, hE⟩ := hscr; rcases scrBufs with _ | ⟨s0, _ | _⟩
  · simp at hL
  · exact ⟨s0, rfl, hE 0 (by simp)⟩
  · simp at hL
private theorem arena_scr2 {scrBufs : List (BitVec 64 × List UInt8)} {n0 n1 : Nat}
    (hscr : ArenaMatchesScratch scrBufs #[n0, n1]) :
    ∃ s0 s1, scrBufs = [s0, s1] ∧ s0.2 = List.replicate n0 0 ∧ s1.2 = List.replicate n1 0 := by
  obtain ⟨hL, hE⟩ := hscr; rcases scrBufs with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩
  · simp at hL
  · simp at hL
  · exact ⟨s0, s1, rfl, hE 0 (by simp), hE 1 (by simp)⟩
  · simp at hL

/-- Lift every verified crypto-base function (`8` modules including `P256Ecc`) from
`bsslCryptoBaseEnv` into `bsslStratEnv bsslTls13NativeMod`. -/
public theorem bsslCryptoBase_in_stratEnv (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) (ro : RoState) :
    ∀ fn ∈ bsslCryptoBaseFns, ∀ xs m Q X,
      bsslCryptoBaseEnv fn.name fn.as fn.rs xs m Q X →
      bsslStratEnv bsslTls13NativeMod indBudget bounds ro fn.name fn.as fn.rs xs m Q X := by
  have hind : ∀ i (hi : i < bsslCryptoBaseFns.length),
      ∀ xs m Q X,
        bsslCryptoBaseEnv (bsslCryptoBaseFns[i]'hi).name (bsslCryptoBaseFns[i]'hi).as
          (bsslCryptoBaseFns[i]'hi).rs xs m Q X →
        bsslStratEnv bsslTls13NativeMod indBudget bounds ro (bsslCryptoBaseFns[i]'hi).name
          (bsslCryptoBaseFns[i]'hi).as (bsslCryptoBaseFns[i]'hi).rs xs m Q X := by
    intro i; induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi xs m Q X hspec
      let fn := bsslCryptoBaseFns[i]'hi
      have hspB : bsslCryptoBaseFns =
          bsslCryptoBaseFns.take i ++ fn :: bsslCryptoBaseFns.drop (i + 1) :=
        list_take_drop_split bsslCryptoBaseFns hi
      have hspFull : bsslTls13FullMod.fns =
          bsslCryptoBaseFns.take i ++ fn :: (bsslCryptoBaseFns.drop (i + 1) ++ bsslC0ppFns) := by
        change bsslCryptoBaseFns ++ bsslC0ppFns = _
        have h0 := congrArg (· ++ bsslC0ppFns) hspB
        simpa only [List.append_assoc, List.cons_append] using h0
      have hspNat : bsslTls13NativeMod.fns =
          bsslCryptoBaseFns.take i ++ fn ::
            (bsslCryptoBaseFns.drop (i + 1) ++ bsslC0ppFns ++ bsslNativeWrapperFns) := by
        change bsslTls13FullMod.fns ++ bsslNativeWrapperFns = _
        have h0 := congrArg (· ++ bsslNativeWrapperFns) hspFull
        simpa only [List.append_assoc, List.cons_append] using h0
      obtain ⟨hwf, hcalls, _⟩ := bsslTls13FullMod_calls_ro_wf_ok _ fn _ hspFull
      refine bsslStratEnv_of_split native_nd hlen hspNat fun Γ_pre acc_pre _ hpre_eq => ?_
      let Ψ_pre := codeSpecOfBounds ro Γ_pre indBudget acc_pre (fun _ _ _ _ _ _ _ => False)
      have hwpBase : Func.wpRoInd ro bsslCryptoBaseEnv Ψ_pre fn.body xs m Q X :=
        bsslCryptoBase_wpRoInd ro Ψ_pre (fun _ _ _ _ _ _ _ _ h => h) (List.getElem_mem hi) hspec
      refine wpRoInd_agree_of_callsOk (hwf Val _ Cont _ xs (Tup.units fn.as)) hcalls ?_
        (fun _ _ _ _ _ _ _ _ h => h) m hwpBase
      intro g as bs hsig ys m' P E hG
      obtain ⟨q, hq_mem, hq_sig⟩ := List.mem_map.mp hsig
      cases hq_sig
      obtain ⟨j, hj_lt, hqj⟩ := List.mem_iff_getElem.mp hq_mem
      have hj_len : j < i := by rw [List.length_take] at hj_lt; omega
      have hq_eq : bsslCryptoBaseFns[j]'(by omega) = q := by
        simpa [List.getElem_take] using hqj
      subst hq_eq
      rw [← hpre_eq _ hq_mem]
      exact ih j hj_len (by omega) ys m' P E hG
  intro fn hmem xs m Q X hspec
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  exact hind i hi xs m Q X hspec

private def sfxAfterHsPrim : List Fn :=
  bssl_hs_enc_fns ++ bssl_asym_fns ++ bssl_hs_fsm_fns ++ bssl_wire_fns ++
  bssl_srv_ch_fns ++ bssl_srv_flight_fns ++ bssl_srv_fsm_fns ++ bsslNativeWrapperFns

private theorem native_split_mid (pfx mid sfx : List Fn) (k : Nat) (f : Fn)
    (hbase : bsslTls13NativeMod.fns = pfx ++ mid ++ sfx)
    (h : mid = mid.take k ++ f :: mid.drop (k + 1)) :
    bsslTls13NativeMod.fns = (pfx ++ mid.take k) ++ f :: (mid.drop (k + 1) ++ sfx) := by
  rw [hbase]
  have h0 := congrArg (fun m => pfx ++ m ++ sfx) h
  simpa only [List.append_assoc, List.cons_append] using h0

private theorem native_split_lc_core (k : Nat) (f : Fn)
    (h : bssl_lc_core_fns = bssl_lc_core_fns.take k ++ f :: bssl_lc_core_fns.drop (k + 1)) :
    bsslTls13NativeMod.fns =
      (bsslCryptoBaseFns ++ bssl_lc_core_fns.take k) ++ f ::
        (bssl_lc_core_fns.drop (k + 1) ++ bssl_lc_evp_fns ++ bssl_rec_fns ++
         bssl_hs_prim_fns ++ sfxAfterHsPrim) := by
  simpa only [List.append_assoc] using native_split_mid bsslCryptoBaseFns bssl_lc_core_fns
    (bssl_lc_evp_fns ++ bssl_rec_fns ++ bssl_hs_prim_fns ++ sfxAfterHsPrim) k f
    (by simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
      sfxAfterHsPrim, List.append_assoc]) h

private theorem native_split_rec (k : Nat) (f : Fn)
    (h : bssl_rec_fns = bssl_rec_fns.take k ++ f :: bssl_rec_fns.drop (k + 1)) :
    bsslTls13NativeMod.fns =
      (bsslCryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns.take k) ++ f ::
        (bssl_rec_fns.drop (k + 1) ++ bssl_hs_prim_fns ++ sfxAfterHsPrim) := by
  simpa only [List.append_assoc] using native_split_mid
    (bsslCryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns) bssl_rec_fns
    (bssl_hs_prim_fns ++ sfxAfterHsPrim) k f
    (by simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
      sfxAfterHsPrim, List.append_assoc]) h

private theorem native_split_hs_prim (k : Nat) (f : Fn)
    (h : bssl_hs_prim_fns = bssl_hs_prim_fns.take k ++ f :: bssl_hs_prim_fns.drop (k + 1)) :
    bsslTls13NativeMod.fns =
      (bsslCryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++
        bssl_hs_prim_fns.take k) ++ f ::
        (bssl_hs_prim_fns.drop (k + 1) ++ sfxAfterHsPrim) :=
  native_split_mid
    (bsslCryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns) bssl_hs_prim_fns
    sfxAfterHsPrim k f
    (by simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
      sfxAfterHsPrim, List.append_assoc]) h

private theorem stratEnv_has_memcpy (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) (ro : RoState) :
    (bsslStratEnv bsslTls13NativeMod indBudget bounds ro).Has "bssl_memcpy_u8"
      (bsslMemcpyU8Spec ro) := fun a m Q X hs =>
  bsslStratEnv_of_split native_nd hlen
    (native_split_lc_core 0 bssl_memcpy_u8
      (by dsimp only [bssl_lc_core_fns, Crypto.Mem.bssl_mem_fns]; rfl))
    (fun _ _ _ _ => bssl_memcpy_u8_wp ro _ _ a m Q X hs)
private theorem stratEnv_has_memzero (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) (ro : RoState) :
    (bsslStratEnv bsslTls13NativeMod indBudget bounds ro).Has "bssl_memzero_u8"
      bsslMemzeroU8Spec := fun a m Q X hs =>
  bsslStratEnv_of_split native_nd hlen
    (native_split_lc_core 1 bssl_memzero_u8
      (by dsimp only [bssl_lc_core_fns, Crypto.Mem.bssl_mem_fns]; rfl))
    (fun _ _ _ _ => bssl_memzero_u8_wp ro _ _ a m Q X hs)
private theorem stratEnv_has_ct_zero_mask (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) (ro : RoState) :
    (bsslStratEnv bsslTls13NativeMod indBudget bounds ro).Has "bssl_ct_zero_mask"
      bsslCtZeroMaskSpec := fun a m Q X hs =>
  bsslStratEnv_of_split native_nd hlen
    (native_split_lc_core 3 bssl_ct_zero_mask
      (by dsimp only [bssl_lc_core_fns, Crypto.Mem.bssl_mem_fns]; rfl))
    (fun _ _ _ _ => bssl_ct_zero_mask_wp ro _ _ a m Q X hs)
private theorem stratEnv_has_store_u64_be (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) (ro : RoState) :
    (bsslStratEnv bsslTls13NativeMod indBudget bounds ro).Has "bssl_store_u64_be"
      bsslStoreU64BeSpec := fun a m Q X hs =>
  bsslStratEnv_of_split native_nd hlen
    (native_split_lc_core 5 bssl_store_u64_be
      (by dsimp only [bssl_lc_core_fns, Crypto.Mem.bssl_mem_fns]; rfl))
    (fun _ _ _ _ => bssl_store_u64_be_wp ro _ _ a m Q X hs)

private theorem stratEnv_has_rec_build_nonce (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) (ro : RoState) :
    (bsslStratEnv bsslTls13NativeMod indBudget bounds ro).Has "rec_build_nonce"
      (recBuildNonceSpec ro) := by
  intro a m Q X hs
  refine bsslStratEnv_of_split native_nd hlen
    (native_split_rec 4 rec_build_nonce
      (by dsimp only [bssl_rec_fns, Ssl.SslAeadCtx.bssl_ssl_aead_ctx_fns]; rfl))
    fun Γ_pre _ _ hpre_eq => ?_
  have hmc_mem : bssl_memcpy_u8 ∈
      bsslCryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns.take 4 := by
    simp only [List.mem_append]; left; left; right
    simp only [bssl_lc_core_fns, List.mem_append]; left; left
    dsimp only [Crypto.Mem.bssl_mem_fns]; exact List.mem_cons_self
  have hst_mem : bssl_store_u64_be ∈
      bsslCryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns.take 4 := by
    simp only [List.mem_append]; left; left; right
    simp only [bssl_lc_core_fns, List.mem_append]; left; left
    dsimp only [Crypto.Mem.bssl_mem_fns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  refine rec_build_nonce_wp ro Γ_pre _ ?_ ?_ a m Q X hs
  · intro a' m' Q' X' hs'
    have hEq := hpre_eq bssl_memcpy_u8 hmc_mem; dsimp only [bssl_memcpy_u8] at hEq
    rw [← hEq]
    exact stratEnv_has_memcpy indBudget bounds hlen ro a' m' Q' X' hs'
  · intro a' m' Q' X' hs'
    have hEq := hpre_eq bssl_store_u64_be hst_mem; dsimp only [bssl_store_u64_be] at hEq
    rw [← hEq]
    exact stratEnv_has_store_u64_be indBudget bounds hlen ro a' m' Q' X' hs'

private theorem stratEnv_has_ks_valid_cipher (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) (ro : RoState) :
    (bsslStratEnv bsslTls13NativeMod indBudget bounds ro).Has "ks_valid_cipher"
      ksValidCipherSpec := fun a m Q X hs =>
  bsslStratEnv_of_split native_nd hlen
    (native_split_hs_prim 0 Src.Ssl.Tls13Enc.ks_valid_cipher
      (by dsimp only [bssl_hs_prim_fns, Src.Ssl.Tls13Enc.bssl_hs_prim_fns]; rfl))
    (fun _ _ _ _ => ks_valid_cipher_wp ro _ _ a m Q X hs)

/-- Shorthand for a closed `QbeCallSpecRoAt` on `bsslTls13NativeMod` under `bsslStratEnv`. -/
public abbrev BsslNativeSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (fn : Sym) (abi : NativeAbi) (dom : NativeDom) (post : NativePost) : Prop :=
  QbeCallSpecRoAt bsslTls13NativeMod
    (bsslStratEnv bsslTls13NativeMod indBudget bounds)
    (stratifiedCodeSpecTargets bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (addrTakenSyms bsslTls13NativeMod) indBudget bounds)
    fn abi dom post

/-! ## 2. `bssl_memzero_u8` & `bssl_ct_zero_mask` Native ABI Certificates -/

@[expose] public def bsslMemzeroU8Abi : NativeAbi :=
  { args := #[.ptr 0, .len 0, .scratchPtr 0], scratch := #[32], outs := #[(0, 32)] }

@[expose] public def bsslMemzeroU8Dom : NativeDom := fun ins =>
  nativeArenaDom bsslMemzeroU8Abi 65536 ins && decide (ins.size = 1) &&
    match ins[0]? with | some bs => decide (bs.length = 32) | none => false

@[expose] public def bsslMemzeroU8Post : NativePost :=
  fun _ obs => obs.rc = 1#64 ∧ obs.outs = #[List.replicate 32 0]

/-- Closed native ABI contract for `bssl_native_memzero_u8`: copies an arbitrary 32-byte secret
into scratch and zeroizes it via `bssl_memzero_u8`. -/
public theorem bsslMemzeroU8_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    BsslNativeSpec indBudget bounds "bssl_native_memzero_u8"
      bsslMemzeroU8Abi bsslMemzeroU8Dom bsslMemzeroU8Post := by
  have hmem_fn : bsslNativeMemzeroU8Fn ∈ bsslTls13NativeMod.fns := by
    dsimp only [bsslTls13NativeMod, bsslNativeWrapperFns]; apply List.mem_append_right
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  refine ⟨bsslNativeMemzeroU8Body, hmem_fn, by decide,
    fun _ hdom => protoArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr _ _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have hsz1 : ins.size = 1 := by simpa using ((Bool.and_eq_true _ _).mp h1.1).2
  have hlt0 : 0 < ins.size := by omega
  obtain ⟨b0, rfl, hb0⟩ := arena_in1 hsz1 hin
  obtain ⟨s0, rfl, hs0⟩ := arena_scr1 hscr
  have hlen32 : b0.2.length = 32 := by
    rw [hb0]; simpa [Array.getElem?_eq_getElem hlt0] using h1.2
  have hm1 : (Eq (b0.2.At b0.1) ⋆ Eq ((List.replicate 32 (0 : UInt8)).At s0.1)) m := by
    dsimp only [arenaMem] at hm; rw [hs0, sep_emp, sep_emp] at hm; exact hm
  dsimp only [Func.wpRoInd, bsslNativeMemzeroU8Body, bsslMemzeroU8Abi, nativeArgs,
    evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some]
  rw [hlen32]
  refine FC.Head.head_wpRoInd_call rfl
    (stratEnv_has_memcpy indBudget bounds hlen ro _ m _ _ ?_)
  dsimp only [vals, Arg.val]
  have hm1_r := sep_eq_to_region (R := Eq (b0.2.At b0.1) ⋆ emp)
    (by simp : (List.replicate 32 (0 : UInt8)).length = (32#64 : BitVec 64).toNat)
    (by fperm hm1 : (Eq ((List.replicate 32 (0 : UInt8)).At s0.1) ⋆
      (Eq (b0.2.At b0.1) ⋆ emp)) m)
  refine Or.inr (Or.inr ⟨b0.2, Eq (b0.2.At b0.1) ⋆ emp, by simp [hlen32], hm1_r,
    Or.inl (fun mr hmr => ⟨emp, by fperm hmr⟩), fun m1 hm1' => ?_⟩)
  refine FC.Head.head_wpRoInd_call rfl
    (stratEnv_has_memzero indBudget bounds hlen ro _ m1 _ _ ?_)
  dsimp only [vals, Arg.val]
  refine ⟨Eq (b0.2.At b0.1) ⋆ emp,
    sep_eq_to_region (R := Eq (b0.2.At b0.1) ⋆ emp) hlen32 (by fperm hm1'), fun m2 hm2' => ?_⟩
  refine ⟨#[List.replicate 32 0],
    arenaReadsOuts_singleton_eq (by simp) (by decide) hm2', rfl, rfl⟩

@[expose] public def bsslCtZeroMaskAbi : NativeAbi :=
  { args := #[.ptr 0, .len 0, .ptr 1, .scratchPtr 0], scratch := #[32], outs := #[(0, 32)] }

@[expose] public def bsslCtZeroMaskDom : NativeDom :=
  fun ins =>
    nativeArenaDom bsslCtZeroMaskAbi 65536 ins &&
    decide (ins.size = 2) &&
    match ins[0]?, ins[1]? with
    | some src, some k => decide (src.length = 32) && decide (k.length = 1)
    | _, _ => false

@[expose] public def bsslCtZeroMaskPost : NativePost :=
  fun ins obs =>
    match ins[0]?, ins[1]? with
    | some src, some k =>
      let keep := k.getD 0 0
      obs.rc = BitVec.setWidth 64 keep.toBitVec ∧
      obs.outs = #[if keep = 0 then List.replicate 32 0 else src]
    | _, _ => False

private theorem zext8_64_eq_zero_iff (b : UInt8) :
    BitVec.setWidth 64 b.toBitVec = 0#64 ↔ b = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hn
    have hlt : b.toNat < 256 := b.toNat_lt
    have hbt : b.toBitVec.toNat = b.toNat := by simp
    rw [hbt, Nat.mod_eq_of_lt (by omega)] at hn
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [hbt, hn]))
  · intro h; subst h; decide

/-- Closed native ABI contract for `bssl_native_ct_zero_mask`: branchlessly wipes a 32-byte
buffer when `keep = 0` and preserves it identically when `keep ≠ 0`. -/
public theorem bsslCtZeroMask_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    BsslNativeSpec indBudget bounds "bssl_native_ct_zero_mask"
      bsslCtZeroMaskAbi bsslCtZeroMaskDom bsslCtZeroMaskPost := by
  have hmem_fn : bsslNativeCtZeroMaskFn ∈ bsslTls13NativeMod.fns := by
    dsimp only [bsslTls13NativeMod, bsslNativeWrapperFns]; apply List.mem_append_right
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  refine ⟨bsslNativeCtZeroMaskBody, hmem_fn, by decide,
    fun _ hdom => protoArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr _ _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have hsz2 : ins.size = 2 := by simpa using ((Bool.and_eq_true _ _).mp h1.1).2
  have hlt0 : 0 < ins.size := by omega
  have hlt1 : 1 < ins.size := by omega
  obtain ⟨b0, b1, rfl, hb0, hb1⟩ := arena_in2 hsz2 hin
  obtain ⟨s0, rfl, hs0⟩ := arena_scr1 hscr
  have hLens := h1.2
  rw [Array.getElem?_eq_getElem hlt0, Array.getElem?_eq_getElem hlt1, ← hb0, ← hb1] at hLens
  have hLensP := (Bool.and_eq_true _ _).mp hLens
  have hlen32 : b0.2.length = 32 := by simpa using hLensP.1
  have hlenK : b1.2.length = 1 := by simpa using hLensP.2
  cases hk : b1.2 with
  | nil => simp [hk] at hlenK
  | cons kb krest =>
    cases krest with
    | cons _ _ => simp [hk] at hlenK
    | nil =>
      have hm1 : (Eq (b0.2.At b0.1) ⋆ Eq ([kb].At b1.1) ⋆
          Eq ((List.replicate 32 (0 : UInt8)).At s0.1)) m := by
        dsimp only [arenaMem] at hm; rw [hk, hs0, sep_emp, sep_emp] at hm; fperm hm
      have hldK : loadVal (roLoadMem ro.mem m) i8 b1.1 = some kb.toBitVec := by
        have hmK : (Eq ([kb].At b1.1) ⋆
            (Eq (b0.2.At b0.1) ⋆ Eq ((List.replicate 32 (0 : UInt8)).At s0.1))) m := by fperm hm1
        simpa using load_byte_off_ro ro b1.1 [kb] 1 0 _ m rfl (by decide) (by decide) hmK
      dsimp only [Func.wpRoInd, bsslNativeCtZeroMaskBody, bsslCtZeroMaskAbi, nativeArgs,
        evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      rw [hlen32]
      refine FC.Head.head_wpRoInd_load rfl hldK (FC.Head.head_wpRoInd_let ?_)
      dsimp only [OpCode.wp, op1, vals, Arg.val, lift1]
      refine ⟨fun _ m1 => (Eq (b0.2.At s0.1) ⋆ Eq (b0.2.At b0.1) ⋆ Eq ([kb].At b1.1)) m1,
        fun _ _ _ _ => False,
        stratEnv_has_memcpy indBudget bounds hlen ro _ m _ _ ?_, fun _ m1 hm1' => ?_,
        fun _ _ _ _ hf => hf⟩
      · dsimp only [vals, Arg.val]
        have hm1_r := sep_eq_to_region (R := Eq (b0.2.At b0.1) ⋆ Eq ([kb].At b1.1))
          (by simp : (List.replicate 32 (0 : UInt8)).length = (32#64 : BitVec 64).toNat)
          (by fperm hm1 : (Eq ((List.replicate 32 (0 : UInt8)).At s0.1) ⋆
            (Eq (b0.2.At b0.1) ⋆ Eq ([kb].At b1.1))) m)
        exact Or.inr (Or.inr ⟨b0.2, Eq (b0.2.At b0.1) ⋆ Eq ([kb].At b1.1), by simp [hlen32],
          hm1_r, Or.inl (fun mr hmr => ⟨Eq ([kb].At b1.1), hmr⟩),
          fun m1 hm1' => by dsimp only; fperm hm1'⟩)
      · refine ⟨fun _ m2 => (Eq ((if BitVec.setWidth 64 kb.toBitVec = 0#64
            then List.replicate 32 (0 : UInt8) else b0.2).At s0.1) ⋆
            (Eq (b0.2.At b0.1) ⋆ Eq ([kb].At b1.1))) m2,
          fun _ _ _ _ => False,
          stratEnv_has_ct_zero_mask indBudget bounds hlen ro _ m1 _ _ ?_, fun _ m2 hm2' => ?_,
          fun _ _ _ _ hf => hf⟩
        · dsimp only [vals, Arg.val] at hm1' ⊢
          exact ⟨b0.2, Eq (b0.2.At b0.1) ⋆ Eq ([kb].At b1.1), by simp [hlen32], by fperm hm1',
            fun m2 hm2' => by rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hm2'; exact hm2'⟩
        · dsimp only at hm2'
          have hresEq :
              (if BitVec.setWidth 64 kb.toBitVec = 0#64 then List.replicate 32 (0 : UInt8)
                else b0.2) =
              (if kb = 0 then List.replicate 32 (0 : UInt8) else b0.2) := by
            by_cases hz : kb = 0
            · simp [hz]
            · have hne : BitVec.setWidth 64 kb.toBitVec ≠ 0#64 :=
                fun h => hz ((zext8_64_eq_zero_iff kb).mp h)
              simp [hz, hne]
          have hresLen : (if kb = 0 then List.replicate 32 (0 : UInt8) else b0.2).length = 32 := by
            split <;> simp [hlen32]
          rw [hresEq] at hm2'
          refine ⟨#[if kb = 0 then List.replicate 32 0 else b0.2],
            arenaReadsOuts_singleton_eq hresLen (by decide) hm2', ?_⟩
          simp only [bsslCtZeroMaskPost, Array.getElem?_eq_getElem hlt0,
            Array.getElem?_eq_getElem hlt1, ← hb0, ← hb1, hk, List.getD_cons_zero]
          exact ⟨rfl, trivial⟩

/-! ## 3. `rec_build_nonce` -> `Tls13.tls13RecordNonce` Native ABI Certificate -/

@[expose] public def bsslRecBuildNonceAbi : NativeAbi :=
  { args := #[.ptr 0, .ptr 1, .scratchPtr 0], scratch := #[12], outs := #[(0, 12)] }
@[expose] public def bsslRecBuildNonceDom : NativeDom := fun ins =>
  nativeArenaDom bsslRecBuildNonceAbi 65536 ins && decide (ins.size = 2) &&
    match ins[0]?, ins[1]? with
    | some iv, some seqBs => decide (iv.length = 12) && decide (seqBs.length = 8)
    | _, _ => false
@[expose] public def bsslRecBuildNoncePost : NativePost := fun ins obs =>
  match ins[0]?, ins[1]? with
  | some iv, some seqBs =>
    obs.rc = 1#64 ∧ obs.outs = #[Tls13.tls13RecordNonce iv
      (UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes seqBs)))]
  | _, _ => False

/-- Closed native ABI contract for `bssl_native_rec_build_nonce`: lifts `rec_build_nonce_wp` to
RFC 8446 §5.3 `Tls13.tls13RecordNonce`. -/
public theorem bsslRecBuildNonce_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    BsslNativeSpec indBudget bounds "bssl_native_rec_build_nonce"
      bsslRecBuildNonceAbi bsslRecBuildNonceDom bsslRecBuildNoncePost := by
  have hmem_fn : bsslNativeRecBuildNonceFn ∈ bsslTls13NativeMod.fns := by
    dsimp only [bsslTls13NativeMod, bsslNativeWrapperFns]; apply List.mem_append_right
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  refine ⟨bsslNativeRecBuildNonceBody, hmem_fn, by decide,
    fun _ hdom => protoArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr _ _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have hsz2 : ins.size = 2 := by simpa using ((Bool.and_eq_true _ _).mp h1.1).2
  have hlt0 : 0 < ins.size := by omega
  have hlt1 : 1 < ins.size := by omega
  obtain ⟨b0, b1, rfl, hb0, hb1⟩ := arena_in2 hsz2 hin
  obtain ⟨s0, rfl, hs0⟩ := arena_scr1 hscr
  have hLens := h1.2
  rw [Array.getElem?_eq_getElem hlt0, Array.getElem?_eq_getElem hlt1, ← hb0, ← hb1] at hLens
  have hLensP := (Bool.and_eq_true _ _).mp hLens
  have hlen12 : b0.2.length = 12 := by simpa using hLensP.1
  have hlen8 : b1.2.length = 8 := by simpa using hLensP.2
  have hm1 : (Eq (b0.2.At b0.1) ⋆ Eq (b1.2.At b1.1) ⋆
      Eq ((List.replicate 12 (0 : UInt8)).At s0.1)) m := by
    dsimp only [arenaMem] at hm; rw [hs0, sep_emp, sep_emp] at hm; fperm hm
  let seqBv : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes b1.2)
  have hldSeq : loadVal (roLoadMem ro.mem m) i64 b1.1 = some seqBv := by
    apply loadVal_roLoadMem_of_mem
    have hmS : (Eq (b1.2.At b1.1) ⋆
        (Eq (b0.2.At b0.1) ⋆ Eq ((List.replicate 12 (0 : UInt8)).At s0.1))) m := by fperm hm1
    have hli : Mem.loadInt m b1.1 8 = some (Int.ofBytes b1.2) :=
      Mem.loadInt_sep b1.2 b1.1 8 _ m hmS hlen8 (by decide)
    unfold loadVal
    change (Mem.loadInt m b1.1 8).bind (fun i => some (BitVec.ofInt 64 i)) = some seqBv
    rw [hli, Option.bind_some]
  dsimp only [Func.wpRoInd, bsslNativeRecBuildNonceBody, bsslRecBuildNonceAbi, nativeArgs,
    evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine FC.Head.head_wpRoInd_load rfl hldSeq
    (FC.Head.head_wpRoInd_call rfl
      (stratEnv_has_rec_build_nonce indBudget bounds hlen ro _ m _ _ ?_))
  dsimp only [vals, Arg.val]
  refine ⟨b0.2, Eq (b0.2.At b0.1) ⋆ Eq (b1.2.At b1.1), hlen12,
    Or.inr ⟨sep_eq_to_region (by simp)
        (by fperm hm1 : (Eq ((List.replicate 12 (0 : UInt8)).At s0.1) ⋆
          (Eq (b0.2.At b0.1) ⋆ Eq (b1.2.At b1.1))) m),
      Or.inl (fun mr hmr => ⟨Eq (b1.2.At b1.1), hmr⟩)⟩,
    fun m1 hm1' => ?_⟩
  have hnLen : (Tls13.tls13RecordNonce b0.2 (UInt64.ofBitVec seqBv)).length = 12 :=
    Tls13.tls13RecordNonce_length b0.2 (UInt64.ofBitVec seqBv) hlen12
  refine ⟨#[Tls13.tls13RecordNonce b0.2 (UInt64.ofBitVec seqBv)],
    arenaReadsOuts_singleton_eq hnLen (by decide) hm1', ?_⟩
  simp only [bsslRecBuildNoncePost, Array.getElem?_eq_getElem hlt0,
    Array.getElem?_eq_getElem hlt1, ← hb0, ← hb1, seqBv]
  exact ⟨rfl, trivial⟩

/-! ## 4. `ks_valid_cipher` & Direct RFC 5869/8446 HKDF-Extract Native ABI Certificates -/

@[expose] public def bsslKsValidCipherAbi : NativeAbi :=
  { args := #[.ptr 0], scratch := #[], outs := #[] }
@[expose] public def bsslKsValidCipherDom : NativeDom := fun ins =>
  nativeArenaDom bsslKsValidCipherAbi 65536 ins && decide (ins.size = 1) &&
    match ins[0]? with | some bs => decide (bs.length = 2) | none => false
@[expose] public def bsslKsValidCipherPost : NativePost := fun ins obs =>
  match ins[0]? with
  | some bs =>
    let cid : BitVec 16 := BitVec.ofInt 16 (Int.ofBytes bs)
    obs.rc = (if (cipherIdToCipher? cid).isSome then 1#64 else 0#64) ∧ obs.outs = #[]
  | none => False

/-- Closed native ABI contract for `bssl_native_ks_valid_cipher`: returns `1#64` iff the 16-bit
cipher suite ID belongs to `{0x1301, 0x1302, 0x1303}` (`cipherIdToCipher? ≠ none`). -/
public theorem bsslKsValidCipher_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    BsslNativeSpec indBudget bounds "bssl_native_ks_valid_cipher"
      bsslKsValidCipherAbi bsslKsValidCipherDom bsslKsValidCipherPost := by
  have hmem_fn : bsslNativeKsValidCipherFn ∈ bsslTls13NativeMod.fns := by
    dsimp only [bsslTls13NativeMod, bsslNativeWrapperFns]; apply List.mem_append_right
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  refine ⟨bsslNativeKsValidCipherBody, hmem_fn, by decide,
    fun _ hdom => protoArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr _ _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have hsz1 : ins.size = 1 := by simpa using ((Bool.and_eq_true _ _).mp h1.1).2
  have hlt0 : 0 < ins.size := by omega
  obtain ⟨b0, rfl, hb0⟩ := arena_in1 hsz1 hin
  have hsnil := arena_scr0 hscr; subst hsnil
  have hlen2 : b0.2.length = 2 := by
    rw [hb0]; simpa [Array.getElem?_eq_getElem hlt0] using h1.2
  have hm1 : (Eq (b0.2.At b0.1) ⋆ emp) m := by simpa [arenaMem, sep_emp] using hm
  let cid : BitVec 16 := BitVec.ofInt 16 (Int.ofBytes b0.2)
  have hldCid : loadVal (roLoadMem ro.mem m) i16 b0.1 = some cid := by
    apply loadVal_roLoadMem_of_mem
    have hli : Mem.loadInt m b0.1 2 = some (Int.ofBytes b0.2) :=
      Mem.loadInt_sep b0.2 b0.1 2 _ m hm1 hlen2 (by decide)
    unfold loadVal
    change (Mem.loadInt m b0.1 2).bind (fun i => some (BitVec.ofInt 16 i)) = some cid
    rw [hli, Option.bind_some]
  dsimp only [Func.wpRoInd, bsslNativeKsValidCipherBody, bsslKsValidCipherAbi, nativeArgs,
    evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine FC.Head.head_wpRoInd_load rfl hldCid ?_
  refine FC.Head.head_wpRoInd_call rfl
    (stratEnv_has_ks_valid_cipher indBudget bounds hlen ro (cid, ()) m _ _ ?_)
  dsimp only [ksValidCipherSpec]
  refine FC.Head.head_wpRoInd_let ?_
  refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
  dsimp only [bsslKsValidCipherPost, OpCode.wp, op1, vals, Arg.val, lift1]
  rw [Array.getElem?_eq_getElem hlt0, ← hb0]
  dsimp only; refine ⟨?_, rfl⟩
  by_cases hv : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16
  · obtain ⟨c, hc⟩ := (cipherIdToCipher?_eq_some_iff cid).mpr hv
    change BitVec.setWidth 64 (if cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16
      then 1#32 else 0#32) = _
    rw [ite_eq_left hv, hc]; simp
  · have hnone : cipherIdToCipher? cid = none := by
      cases hc : cipherIdToCipher? cid with
      | none => rfl
      | some c => exact absurd ((cipherIdToCipher?_eq_some_iff cid).mp ⟨c, hc⟩) hv
    change BitVec.setWidth 64 (if cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16
      then 1#32 else 0#32) = _
    rw [ite_eq_right hv, hnone]; decide

@[expose] public def bsslHkdfExtract256Abi : NativeAbi :=
  { args := #[.scratchPtr 0, .scratchPtr 1, .ptr 0, .len 0, .ptr 1, .len 1]
    scratch := #[HmacHkdf.hkdfExtractOutlenWsBytes, 8], outs := #[(0, 32)] }
@[expose] public def bsslHkdfExtract256Dom : NativeDom :=
  fun ins => nativeArenaDom bsslHkdfExtract256Abi 65536 ins && decide (ins.size = 2)
@[expose] public def bsslHkdfExtract256Post : NativePost := fun ins obs =>
  match ins[0]?, ins[1]? with
  | some sec, some salt => obs.rc = 1#64 ∧ obs.outs = #[Tls13Hash.sha256.hkdfExtract salt sec]
  | _, _ => False

/-- Direct closed native ABI contract for `hkdf_extract_sha256_bssl_outlen` inside
`bsslTls13NativeMod`, lifting RFC 5869/8446 `Tls13Hash.sha256.hkdfExtract`. -/
public theorem bsslHkdfExtract256_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length) :
    BsslNativeSpec indBudget bounds "hkdf_extract_sha256_bssl_outlen"
      bsslHkdfExtract256Abi bsslHkdfExtract256Dom bsslHkdfExtract256Post := by
  have hmem_base : HmacHkdf.hkdfExtractBsslOutlenFn ∈ bsslCryptoBaseFns := by
    simp only [bsslCryptoBaseFns, List.mem_append]
    left; left; left; left; left; left; left; dsimp only [HmacHkdf.bsslHmacHkdfFns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have hmem_fn : HmacHkdf.hkdfExtractBsslOutlenFn ∈ bsslTls13NativeMod.fns := by
    simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, List.mem_append]
    exact Or.inl (Or.inl hmem_base)
  refine ⟨HmacHkdf.hkdfExtractBsslOutlenBody, hmem_fn, by decide,
    fun _ hdom => protoArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp hdom).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr _ _ m hm _
  have h0 := (Bool.and_eq_true _ _).mp hdom
  have hsz2 : ins.size = 2 := by simpa using h0.2
  have hlt0 : 0 < ins.size := by omega
  have hlt1 : 1 < ins.size := by omega
  have hsum : (ins.toList.map List.length).sum +
      bsslHkdfExtract256Abi.scratch.toList.sum ≤ 65536 := by
    have ha := h0.1; unfold nativeArenaDom NativeAbi.guardDom at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.2
  obtain ⟨b0, b1, rfl, hb0, hb1⟩ := arena_in2 hsz2 hin
  obtain ⟨s0, s1, rfl, hs0, hs1⟩ := arena_scr2 hscr
  have hlen0Lt : b0.2.length ≤ 65536 := by
    have hle := nat_le_sum_of_mem (x := b0.2.length) (by
      rw [hb0]; exact List.mem_map_of_mem (Array.getElem_mem_toList hlt0)); omega
  have hlen1Lt : b1.2.length ≤ 65536 := by
    have hle := nat_le_sum_of_mem (x := b1.2.length) (by
      rw [hb1]; exact List.mem_map_of_mem (Array.getElem_mem_toList hlt1)); omega
  have hm1 : (Eq (b0.2.At b0.1) ⋆ Eq (b1.2.At b1.1) ⋆
      Eq ((List.replicate HmacHkdf.hkdfExtractOutlenWsBytes (0 : UInt8)).At s0.1) ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At s1.1)) m := by
    dsimp only [arenaMem] at hm; rw [hs0, hs1, sep_emp, sep_emp] at hm; fperm hm
  dsimp only [bsslHkdfExtract256Abi, nativeArgs, evalNativeArg, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine bsslCryptoBase_wpRoInd ro _
    (fun g as bs xs m' P E hex => by
      obtain ⟨fn, hfn, rfl, rfl, rfl⟩ := hex
      exact bsslCryptoBase_in_stratEnv indBudget bounds hlen ro fn hfn xs m' P E)
    hmem_base ?_
  have hnmIn : "hkdf_extract_sha256_bssl_outlen" ∈ bsslHmacNames := by decide
  dsimp only [HmacHkdf.hkdfExtractBsslOutlenFn, bsslCryptoBaseEnv, bsslDispatch8]
  rw [ite_eq_left hnmIn]
  dsimp only [HmacHkdf.bsslHmacHkdfEnv]
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  change HmacHkdf.hkdfExtractBsslOutlenSpec _ _ _ _
  dsimp only [HmacHkdf.hkdfExtractBsslOutlenSpec]
  have hbv0 : (BitVec.ofNat 64 b0.2.length).toNat = b0.2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbv1 : (BitVec.ofNat 64 b1.2.length).toNat = b1.2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hok : (BitVec.ofNat 64 b1.2.length).toNat < HmacHkdf.maxMsgBytes ∧
      (BitVec.ofNat 64 b0.2.length).toNat < HmacHkdf.maxMsgBytes := by
    rw [hbv0, hbv1]; dsimp only [HmacHkdf.maxMsgBytes]; omega
  rw [ite_eq_left hok]
  have hprkLen : (Tls13Hash.sha256.hkdfExtract b1.2 b0.2).length = 32 := by
    simpa [Tls13Hash.hkdfExtract, ← HmacHkdf.hkdfExtractBssl_eq_hkdfExtract] using
      HmacHkdf.hkdfExtractBssl_length b0.2 b1.2
  have hpost : ∀ (F : Mem 64 → Prop) m',
      (Eq ((HmacHkdf.hkdfExtractBssl b0.2 b1.2).At s0.1) ⋆ F) m' →
      ∃ outs, ArenaReadsOuts m' [s0, s1] #[(0, 32)] outs ∧
        bsslHkdfExtract256Post ins ⟨1#64, outs⟩ := fun _ m' hm' => by
    rw [HmacHkdf.hkdfExtractBssl_eq_hkdfExtract] at hm'
    refine ⟨#[Tls13Hash.sha256.hkdfExtract b1.2 b0.2],
      ArenaReadsOuts.singleton (by
        simpa [List.getD, hprkLen] using loadBytes_sep_At (by omega : _ ≤ 2 ^ 64)
          (by exact hm' : (Eq ((Tls13Hash.sha256.hkdfExtract b1.2 b0.2).At s0.1) ⋆ _) m')), ?_⟩
    simp only [bsslHkdfExtract256Post, Array.getElem?_eq_getElem hlt0,
      Array.getElem?_eq_getElem hlt1, ← hb0, ← hb1, and_self]
  by_cases hs1z : s1.1 = 0#64
  · refine ⟨b0.2, b1.2, Eq ((List.replicate 8 (0 : UInt8)).At s1.1), hbv0, hbv1,
      ?_, fun m' hm' => hpost _ m' (by simpa [sep_assoc] using hm')⟩
    rw [ite_eq_left hs1z]
    have hr0 := sep_eq_to_region (n := HmacHkdf.hkdfExtractOutlenWsBytes) (by simp)
      (by fperm hm1 : (Eq ((List.replicate HmacHkdf.hkdfExtractOutlenWsBytes 0).At s0.1) ⋆
        (Eq (b0.2.At b0.1) ⋆ Eq (b1.2.At b1.1) ⋆ Eq ((List.replicate 8 0).At s1.1))) m)
    rw [sep_emp]; fperm hr0
  · refine ⟨b0.2, b1.2, emp, hbv0, hbv1,
      ?_, fun m' hm' => hpost _ m' (by simpa [sep_assoc] using hm')⟩
    rw [ite_eq_right hs1z]
    have hr0 := sep_eq_to_region (n := HmacHkdf.hkdfExtractOutlenWsBytes) (by simp)
      (by fperm hm1 : (Eq ((List.replicate HmacHkdf.hkdfExtractOutlenWsBytes 0).At s0.1) ⋆
        (Eq ((List.replicate 8 0).At s1.1) ⋆ Eq (b0.2.At b0.1) ⋆ Eq (b1.2.At b1.1))) m)
    have hr1 := sep_eq_to_region (n := 8) (by simp)
      (by fperm hr0 : (Eq ((List.replicate 8 0).At s1.1) ⋆
        (region s0.1 HmacHkdf.hkdfExtractOutlenWsBytes ⋆
          Eq (b0.2.At b0.1) ⋆ Eq (b1.2.At b1.1))) m)
    fperm hr1

/-! ## 5. Direct `bssl_tls_seal_record` & `bssl_tls_open_record` Native ABI Alert Contracts -/

@[expose] public def readU64LeAt (bs : List UInt8) (off : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8))
@[expose] public def readU16BeAt (bs : List UInt8) (off : Nat) : Nat :=
  (bs.getD off 0).toNat * 256 + (bs.getD (off + 1) 0).toNat
@[expose] public def bsslTlsSealErrAbi (ctypeAndPad ptLen : UInt64) : NativeAbi :=
  { args := #[.ptr 0, .imm ctypeAndPad, .imm 1, .imm ptLen, .imm 1, .imm 1]
    scratch := #[], outs := #[] }
@[expose] public def bsslTlsSealErrDom (ctypeAndPad ptLen : UInt64) : NativeDom := fun ins =>
  nativeArenaDom (bsslTlsSealErrAbi ctypeAndPad ptLen) 65536 ins && decide (ins.size = 1) &&
    match ins[0]? with
    | some actxBs =>
      let seq := readU64LeAt actxBs 8
      let aead := readU64LeAt actxBs 16
      let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad.toBitVec &&& 0xff#64)
      let padZeros : BitVec 64 := ctypeAndPad.toBitVec >>> 8
      decide (actxBs.length = SSL_AEAD_CTX.sizeof) &&
      (decide (seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ aead = 0#64) ||
       decide (16384 < ptLen.toNat ∨ 16384 - ptLen.toNat < padZeros.toNat))
    | none => false
@[expose] public def bsslTlsSealErrPost (ctypeAndPad _ptLen : UInt64) : NativePost := fun ins obs =>
  match ins[0]? with
  | some actxBs =>
    let seq := readU64LeAt actxBs 8
    let aead := readU64LeAt actxBs 16
    let ctype : BitVec 8 := BitVec.setWidth 8 (ctypeAndPad.toBitVec &&& 0xff#64)
    (if seq = 0xffffffffffffffff#64 ∨ ctype = 0#8 ∨ aead = 0#64
     then obs.rc = -(BitVec.ofNat 64 Spec.sslAdInternalError.toNat)
     else obs.rc = -(BitVec.ofNat 64 Spec.sslAdRecordOverflow.toNat) ∨
          obs.rc = -(BitVec.ofNat 64 Spec.sslAdInternalError.toNat)) ∧ obs.outs = #[]
  | none => False

private theorem sep_split_seq_aead (p : BitVec 64) (bs : List UInt8) (m : Mem 64)
    (hlen : bs.length = SSL_AEAD_CTX.sizeof) (hm : (Eq (bs.At p) ⋆ emp) m) :
    ∃ R, (cell (t := i64) (p + 8#64) (readU64LeAt bs 8) ⋆
          cell (t := i64) (p + 16#64) (readU64LeAt bs 16) ⋆ R) m := by
  have h1 := (List.take_append_drop 8 bs).symm
  have h2 := (List.take_append_drop 8 (bs.drop 8)).symm
  have h3 := (List.take_append_drop 8 (bs.drop 16)).symm
  have hsplit : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ ((bs.drop 16).take 8 ++ bs.drop 24)) := by
    rw [List.drop_drop, show 16 + 8 = 24 from rfl] at h3
    rw [List.drop_drop, show 8 + 8 = 16 from rfl, h3] at h2
    rw [h2] at h1; exact h1
  have hl0 : (bs.take 8).length = 8 := List.length_take_of_le (by rw [hlen]; decide)
  have hl1 : ((bs.drop 8).take 8).length = 8 := by rw [List.length_take_of_le]; simp [hlen]; decide
  have hl2 : ((bs.drop 16).take 8).length = 8 := by rw [List.length_take_of_le]; simp [hlen]; decide
  have hl3 : (bs.drop 24).length = SSL_AEAD_CTX.sizeof - 24 := by simp [hlen]
  have hs1 := Mem.At_append_sep (bs.take 8)
    ((bs.drop 8).take 8 ++ ((bs.drop 16).take 8 ++ bs.drop 24)) p
    (by simp [hl0, hl1, hl2, hl3]; decide)
  have hs2 := Mem.At_append_sep ((bs.drop 8).take 8) ((bs.drop 16).take 8 ++ bs.drop 24)
    (p + 8#64) (by simp [hl1, hl2, hl3]; decide)
  have hs3 := Mem.At_append_sep ((bs.drop 16).take 8) (bs.drop 24)
    (p + 16#64) (by simp [hl2, hl3]; decide)
  rw [hl0] at hs1; rw [hl1] at hs2; rw [hl2] at hs3
  have ha16 : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hm0 : (Eq ((bs.take 8 ++ ((bs.drop 8).take 8 ++
      ((bs.drop 16).take 8 ++ bs.drop 24))).At p) ⋆ emp) m := by rwa [← hsplit]
  rw [hs1, show BitVec.ofNat 64 8 = 8#64 from rfl, hs2, ha16, hs3] at hm0
  have hc1 : Eq (((bs.drop 8).take 8).At (p + 8#64)) =
      cell (t := i64) (p + 8#64) (readU64LeAt bs 8) := by
    rw [cell_i64_eq]; unfold cell64 readU64LeAt; rw [toBytes_ofInt_ofBytes 64 8 rfl hl1]
  have hc2 : Eq (((bs.drop 16).take 8).At (p + 16#64)) =
      cell (t := i64) (p + 16#64) (readU64LeAt bs 16) := by
    rw [cell_i64_eq]; unfold cell64 readU64LeAt; rw [toBytes_ofInt_ofBytes 64 8 rfl hl2]
  rw [hc1, hc2] at hm0
  exact ⟨Eq ((bs.take 8).At p) ⋆ Eq ((bs.drop 24).At (p + 16#64 + 8#64)) ⋆ emp, by fperm hm0⟩

private theorem seal_neg80 :
    -BitVec.setWidth 64 (80 : BitVec 32) = -(BitVec.ofNat 64 Spec.sslAdInternalError.toNat) := by
  decide
private theorem seal_neg22 :
    -BitVec.setWidth 64 (22 : BitVec 32) = -(BitVec.ofNat 64 Spec.sslAdRecordOverflow.toNat) := by
  decide
private theorem bv8_zext32_eq_zero_iff (d : BitVec 8) :
    BitVec.setWidth 32 d = 0#32 ↔ d = 0#8 := by
  have h := bv8_zext32_eq_zero d
  exact ⟨fun he => beq_iff_eq.mp (h.symm.trans (beq_iff_eq.mpr he)),
         fun he => beq_iff_eq.mp (h.trans (beq_iff_eq.mpr he))⟩

/-- Direct closed native ABI error contract for `"bssl_tls_seal_record"` inside
`bsslTls13NativeMod`: proves exact `-80` (`-BSSL_AD_INTERNAL_ERROR`) on sequence exhaustion,
zero content type, or null AEAD, and exact `-22` (`-BSSL_AD_RECORD_OVERFLOW`) on plaintext or
padding overflow. -/
public theorem bsslTlsSealRecordErr_native_callSpec (ctypeAndPad ptLen : UInt64)
    (indBudget : Nat) (bounds : List (Sym × Nat)) :
    BsslNativeSpec indBudget bounds "bssl_tls_seal_record"
      (bsslTlsSealErrAbi ctypeAndPad ptLen) (bsslTlsSealErrDom ctypeAndPad ptLen)
      (bsslTlsSealErrPost ctypeAndPad ptLen) := by
  have hmem_fn : bssl_tls_seal_record ∈ bsslTls13NativeMod.fns := by
    simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns, bssl_rec_fns,
      List.mem_append]
    left; right; left; left; left; left; left; left; left; left; right; right
    dsimp only [Ssl.TlsRecord.bssl_tls_record_fns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  refine ⟨bssl_tls_seal_record_body, hmem_fn,
    by dsimp only [bsslTlsSealErrAbi, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]; rfl,
    fun _ hdom => protoArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr _ _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have hsz1 : ins.size = 1 := by simpa using ((Bool.and_eq_true _ _).mp h1.1).2
  have hlt0 : 0 < ins.size := by omega
  obtain ⟨b0, rfl, hb0⟩ := arena_in1 hsz1 hin; have hsnil := arena_scr0 hscr; subst hsnil
  have hdomB := h1.2; rw [Array.getElem?_eq_getElem hlt0, ← hb0] at hdomB
  dsimp only at hdomB; have hdomP := (Bool.and_eq_true _ _).mp hdomB
  have hlenA : b0.2.length = SSL_AEAD_CTX.sizeof := by simpa using hdomP.1
  have herrDisj := hdomP.2; simp only [Bool.or_eq_true, decide_eq_true_eq] at herrDisj
  have hm1 : (Eq (b0.2.At b0.1) ⋆ emp) m := by simpa [arenaMem, sep_emp] using hm
  obtain ⟨Rsa, hmCells⟩ := sep_split_seq_aead b0.1 b0.2 m hlenA hm1
  have hret80 :
      ∃ outs, ArenaReadsOuts m [] (bsslTlsSealErrAbi ctypeAndPad ptLen).outs outs ∧
        bsslTlsSealErrPost ctypeAndPad ptLen ins ⟨-BitVec.setWidth 64 (80 : BitVec 32), outs⟩ := by
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    simp only [bsslTlsSealErrPost, Array.getElem?_eq_getElem hlt0, ← hb0, and_true]
    split
    · exact seal_neg80
    · exact Or.inr seal_neg80
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_body, bsslTlsSealErrAbi, nativeArgs,
    evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some]
  by_cases hnull : b0.1 = 0#64
  · rw [hnull]
    sym =>
      fsteps_nogrp
      all_goals ftactic =>
        first
        | exact hret80
        | (exfalso; decide)
  · by_cases hErr1 : readU64LeAt b0.2 8 = 0xffffffffffffffff#64 ∨
        BitVec.setWidth 8 (ctypeAndPad.toBitVec &&& 0xff#64) = 0#8 ∨
        readU64LeAt b0.2 16 = 0#64
    · sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | exact hret80
          | (exfalso; rcases hErr1 with h | h | h
             · exact ‹¬readU64LeAt b0.2 8 = 0xffffffffffffffff#64› h
             · exact ‹¬BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad.toBitVec &&& 255#64)) =
                 0#32› ((bv8_zext32_eq_zero_iff _).mpr h)
             · exact ‹¬readU64LeAt b0.2 16 = 0#64› h)
    · have hErr2 : 16384 < ptLen.toNat ∨
          16384 - ptLen.toNat < (ctypeAndPad.toBitVec >>> 8).toNat := herrDisj.resolve_left hErr1
      have hseqNe : readU64LeAt b0.2 8 ≠ 0xffffffffffffffff#64 := fun h => hErr1 (Or.inl h)
      have hct32Ne : BitVec.setWidth 32 (BitVec.setWidth 8 (ctypeAndPad.toBitVec &&& 255#64)) ≠
          0#32 := fun h => hErr1 (Or.inr (Or.inl ((bv8_zext32_eq_zero_iff _).mp h)))
      have haeadNe : readU64LeAt b0.2 16 ≠ 0#64 := fun h => hErr1 (Or.inr (Or.inr h))
      have hret22 :
          ∃ outs, ArenaReadsOuts m [] (bsslTlsSealErrAbi ctypeAndPad ptLen).outs outs ∧
            bsslTlsSealErrPost ctypeAndPad ptLen ins
              ⟨-BitVec.setWidth 64 (22 : BitVec 32), outs⟩ :=
        ⟨#[], ArenaReadsOuts.empty, by
          simp only [bsslTlsSealErrPost, Array.getElem?_eq_getElem hlt0, ← hb0, hErr1, ↓reduceIte,
            seal_neg22, true_or, and_self]⟩
      sym =>
        fsteps_nogrp
        all_goals ftactic =>
          first
          | exact hret22
          | exact hret80
          | (exfalso
             have hb16 : (16385 : BitVec 64).toNat = 16385 := rfl
             have hb1 : (1 : BitVec 64).toNat = 1 := rfl
             have hsh8 : (BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64 = 8 := by decide
             have hptN : ptLen.toBitVec.toNat = ptLen.toNat := by simp
             simp only [hb16, hb1, hsh8, hptN] at *
             rcases hErr2 with h | h <;> omega)

@[expose] public def bsslTlsOpenDecodeErrAbi : NativeAbi :=
  { args := #[.imm 1, .ptr 0, .len 0, .imm 1, .imm 1, .imm 1], scratch := #[], outs := #[] }
@[expose] public def bsslTlsOpenDecodeErrDom : NativeDom := fun ins =>
  nativeArenaDom bsslTlsOpenDecodeErrAbi 65536 ins && decide (ins.size = 1) &&
    match ins[0]? with
    | some recBs => decide (recBs.length < 5 ∨ 5 + readU16BeAt recBs 3 ≠ recBs.length)
    | none => false
@[expose] public def bsslTlsOpenDecodeErrPost : NativePost :=
  fun _ obs => obs.rc = -(BitVec.ofNat 64 Spec.sslAdDecodeError.toNat) ∧ obs.outs = #[]

/-- Direct closed native ABI contract for `"bssl_tls_open_record"` inside `bsslTls13NativeMod`:
proves exact `-50` (`-BSSL_AD_DECODE_ERROR`) whenever `rec_len < 5` or `5 + wire_len ≠ rec_len`,
matching `bsslOpenOutcome` / `Spec.tlsRecordOpenBssl`. -/
public theorem bsslTlsOpenDecodeErr_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat)) :
    BsslNativeSpec indBudget bounds "bssl_tls_open_record"
      bsslTlsOpenDecodeErrAbi bsslTlsOpenDecodeErrDom bsslTlsOpenDecodeErrPost := by
  have hmem_fn : bssl_tls_open_record ∈ bsslTls13NativeMod.fns := by
    simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns, bssl_rec_fns,
      List.mem_append]
    left; right; left; left; left; left; left; left; left; left; right; right
    dsimp only [Ssl.TlsRecord.bssl_tls_record_fns]
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  refine ⟨bssl_tls_open_record_body, hmem_fn, by decide,
    fun _ hdom => protoArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro _ ins hdom inBufs scrBufs hin hscr hnwi _ m hm _
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have hsz1 : ins.size = 1 := by simpa using ((Bool.and_eq_true _ _).mp h1.1).2
  have hlt0 : 0 < ins.size := by omega
  obtain ⟨b0, rfl, hb0⟩ := arena_in1 hsz1 hin; have hsnil := arena_scr0 hscr; subst hsnil
  have hbad : b0.2.length < 5 ∨ 5 + readU16BeAt b0.2 3 ≠ b0.2.length := by
    have := h1.2; rw [Array.getElem?_eq_getElem hlt0, ← hb0] at this; simpa using this
  have hlenLt : b0.2.length < 2 ^ 64 := by have hnw := hnwi b0 List.mem_cons_self; omega
  have hbvLen : (BitVec.ofNat 64 b0.2.length).toNat = b0.2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
  have hret50 :
      ∃ outs, ArenaReadsOuts m [] bsslTlsOpenDecodeErrAbi.outs outs ∧
        bsslTlsOpenDecodeErrPost ins ⟨-BitVec.setWidth 64 (50 : BitVec 32), outs⟩ :=
    ⟨#[], ArenaReadsOuts.empty, by decide, rfl⟩
  have hm1 : (Eq (b0.2.At b0.1) ⋆ emp) m := by simpa [arenaMem, sep_emp] using hm
  dsimp only [Func.wpRoInd, bssl_tls_open_record_body, bsslTlsOpenDecodeErrAbi, nativeArgs,
    evalNativeArg, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
    (fun _ => FC.Head.head_wpRoInd_let hret50) fun hge5 => ?_)
  have hge5N : 5 ≤ b0.2.length := by
    dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hge5
    simp only [BitVec.ult, decide_eq_false_iff_not, hbvLen] at hge5
    have : (5 : BitVec 64).toNat = 5 := rfl; omega
  have hneLen : 5 + readU16BeAt b0.2 3 ≠ b0.2.length := hbad.resolve_left (by omega)
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
    (fun _ => FC.Head.head_wpRoInd_let hret50) fun _ => ?_)
  have hld3 : loadVal (roLoadMem ro.mem m) i8 (b0.1 + BitVec.signExtend 64 (3 : BitVec 32)) =
      some (b0.2.getD 3 0).toBitVec := by
    rw [bv64_sext_3, list_getD_eq_getElem b0.2 3 0 (by omega)]
    exact load_byte_off_ro ro b0.1 b0.2 b0.2.length 3 emp m rfl (by omega) hlenLt hm1
  have hld4 : loadVal (roLoadMem ro.mem m) i8 (b0.1 + BitVec.signExtend 64 (4 : BitVec 32)) =
      some (b0.2.getD 4 0).toBitVec := by
    rw [bv64_sext_4, list_getD_eq_getElem b0.2 4 0 (by omega)]
    exact load_byte_off_ro ro b0.1 b0.2 b0.2.length 4 emp m rfl (by omega) hlenLt hm1
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_load rfl hld3
    (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let
      (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_load rfl hld4
        (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_let
          (FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl
            (fun _ => FC.Head.head_wpRoInd_let hret50) fun heqLen => by
              exfalso; dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits, lift1, lift2] at heqLen
              rw [bv64_sext_8_mod64, bv64_u16be_eq] at heqLen
              have heqBv := eq_of_cmp_ne_false heqLen
              have hwireLt : readU16BeAt b0.2 3 < 65536 := by
                dsimp only [readU16BeAt]; have := (b0.2.getD 3 0).toNat_lt
                have := (b0.2.getD 4 0).toNat_lt; rw [show (3 : Nat) + 1 = 4 from rfl]; omega
              have h5Add : ((5 : BitVec 64) + BitVec.ofNat 64 (readU16BeAt b0.2 3)).toNat =
                  5 + readU16BeAt b0.2 3 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (5 : BitVec 64).toNat = 5 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have ht := congrArg BitVec.toNat heqBv
              change ((5 : BitVec 64) + BitVec.ofNat 64 (readU16BeAt b0.2 3)).toNat =
                (BitVec.ofNat 64 b0.2.length).toNat at ht
              rw [h5Add, hbvLen] at ht; exact hneLen ht)))))))))))))

/-- Arch-free TLS 1.3 record seal/open protocol roundtrip theorem connecting
`Spec.tlsRecordSealBssl` / `Spec.tlsRecordOpenBssl` across all 3 RFC 8446 cipher suites. -/
public theorem bsslTlsRecord_seal_open_roundtrip (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seq : UInt64) (hseq : seq ≠ UInt64.ofNat (2 ^ 64 - 1))
    (content : List UInt8) (ctype : UInt8) (padZeros : Nat)
    (hct0 : ctype ≠ 0) (hctCcs : ctype ≠ Spec.ssl3RtChangeCipherSpec)
    (hnonEmpty : (ctype = Spec.ssl3RtAlert ∨ ctype = Spec.ssl3RtHandshake) → content ≠ [])
    (hlen : content.length + 1 + padZeros ≤ Spec.tls13MaxInnerPlainLen)
    (recBytes : List UInt8)
    (hseal : Spec.tlsRecordSealBssl c keys seq content ctype padZeros = .ok recBytes) :
    Spec.tlsRecordOpenBssl c keys seq recBytes = .ok content ctype :=
  Spec.tlsRecordOpenBssl_seal_roundtrip c keys seq hseq content ctype padZeros
    hct0 hctCcs hnonEmpty hlen recBytes hseal

#assert_std3 bsslCryptoBase_in_stratEnv
#assert_std3 bsslMemzeroU8_native_callSpec
#assert_std3 bsslCtZeroMask_native_callSpec
#assert_std3 bsslRecBuildNonce_native_callSpec
#assert_std3 bsslKsValidCipher_native_callSpec
#assert_std3 bsslHkdfExtract256_native_callSpec
#assert_std3 bsslTlsSealRecordErr_native_callSpec
#assert_std3 bsslTlsOpenDecodeErr_native_callSpec
#assert_std3 bsslTlsRecord_seal_open_roundtrip

end LeanQbe.T.Examples.BoringSsl.CertProtocol
