/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.Crypto.Tls13.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Arch-Free `QbeUnit`s, `NativeProc`s, & `Realization` Certificates (`Tls13.Cert`)

Zero ISA imports (`0` x86-64 / AArch64 target imports, `<= std3` audited via `#assert_std3`):
1. All 5 verified TLS 1.3 `QbeUnit`s & export tables:
   - `tls13KeySched256Unit` (`"tls13_key_schedule_sha256"`)
   - `tls13KeySched384Unit` (`"tls13_key_schedule_sha384"`)
   - `tls13RecordAesUnit` (`"tls13_record_seal_aes128"`, `"tls13_record_open_aes128"`)
   - `tls13RecordAes256Unit` (`"tls13_record_seal_aes256"`, `"tls13_record_open_aes256"`)
   - `tls13RecordChaChaUnit` (`"tls13_record_seal_chacha20"`, `"tls13_record_open_chacha20"`)
2. All 8 `NativeAbi` / `NativeDom` / `NativePost` / `QbeCallSpec` / `NativeProc` bundles:
   `tls13KeySched256Proc`, `tls13KeySched384Proc`, and parameterized/named record-layer
   seal & open procedures for `AES-128-GCM`, `AES-256-GCM`, and `ChaCha20-Poly1305`.
3. Arch-parametric `Realization sem U` soundness theorems (`*_realized`, `*_realized_sound`),
   `DualArchRealization`, and cross-architecture TLS 1.3 record-layer round-trip and
   tamper-rejection/zeroization theorems across all 3 RFC 8446 cipher suites.
4. Kernel `#assert_std3` audit across key-schedule, constant-time, `ModuleOk`, `QbeUnit`,
   `QbeCallSpec`, `NativeProc`, and `Realization` certificates.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Tls13

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto

/-! ## 1. Five Verified TLS 1.3 `QbeUnit`s & Export Lists -/

/-- Verified 23-function RFC 8446 §7.1 `TLS_AES_128_GCM_SHA256` key-schedule `QbeUnit`. -/
@[expose] public def tls13KeySched256Unit : QbeUnit :=
  ⟨tls13KeySched256Mod, tls13KeySched256Env, tls13KeySched256Mod_ok⟩

/-- Exported entry symbol of `tls13KeySched256Unit`. -/
@[expose] public def tls13KeySched256Exports : List Sym :=
  ["tls13_key_schedule_sha256"]

/-- Verified 24-function RFC 8446 §7.1 `TLS_AES_256_GCM_SHA384` key-schedule `QbeUnit`. -/
@[expose] public def tls13KeySched384Unit : QbeUnit :=
  ⟨tls13KeySched384Mod, tls13KeySched384Env, tls13KeySched384Mod_ok⟩

/-- Exported entry symbol of `tls13KeySched384Unit`. -/
@[expose] public def tls13KeySched384Exports : List Sym :=
  ["tls13_key_schedule_sha384"]

/-- Verified 25-function RFC 8446 §5.2/§5.4 `AES-128-GCM` record-layer `QbeUnit`. -/
@[expose] public def tls13RecordAesUnit : QbeUnit :=
  ⟨tls13RecordAesMod, tls13RecordAesEnv, tls13RecordAesMod_ok⟩

/-- Exported entry symbols of `tls13RecordAesUnit`. -/
@[expose] public def tls13RecordAesExports : List Sym :=
  ["tls13_record_seal_aes128", "tls13_record_open_aes128"]

/-- Verified 25-function RFC 8446 §5.2/§5.4 `AES-256-GCM` record-layer `QbeUnit`. -/
@[expose] public def tls13RecordAes256Unit : QbeUnit :=
  ⟨tls13RecordAes256Mod, tls13RecordAes256Env, tls13RecordAes256Mod_ok⟩

/-- Exported entry symbols of `tls13RecordAes256Unit`. -/
@[expose] public def tls13RecordAes256Exports : List Sym :=
  ["tls13_record_seal_aes256", "tls13_record_open_aes256"]

/-- Verified 21-function RFC 8446 §5.2/§5.4 `ChaCha20-Poly1305` record-layer `QbeUnit`. -/
@[expose] public def tls13RecordChaChaUnit : QbeUnit :=
  ⟨tls13RecordChaChaMod, tls13RecordChaChaEnv, tls13RecordChaChaMod_ok⟩

/-- Exported entry symbols of `tls13RecordChaChaUnit`. -/
@[expose] public def tls13RecordChaChaExports : List Sym :=
  ["tls13_record_seal_chacha20", "tls13_record_open_chacha20"]

/-! ## 2. Shared Arena, Read-Back, & Pure Record-Length Helpers -/

private theorem sep_eq_to_region {a : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : bs.length = n) (hm : (Eq (bs.At a) ⋆ R) m) :
    (region a n ⋆ R) m :=
  sep_mono (fun _ hf => ⟨bs, hn, hf.symm⟩) hm

private theorem arenaReadsOuts_eq {m' : Mem 64} {p : BitVec 64}
    {scrInit outBs : List UInt8} {R : Mem 64 → Prop} (hlen : outBs.length ≤ 2 ^ 64)
    (hm' : (Eq (outBs.At p) ⋆ R) m') :
    ArenaReadsOuts m' [(p, scrInit)] #[(0, outBs.length)] #[outBs] :=
  ArenaReadsOuts.singleton (by simpa [List.getD] using loadBytes_sep_At hlen hm')

private theorem uint8_ofNat_pack (ctype : UInt8) (padZeros : Nat) (hpad : padZeros ≤ 65535) :
    let cap := (UInt64.ofNat (ctype.toNat + 256 * padZeros)).toBitVec
    UInt8.ofNat (cap.toNat % 256) = ctype ∧ cap.toNat / 256 = padZeros ∧
      cap.toNat % 256 = ctype.toNat := by
  have hctLt : ctype.toNat < 256 := ctype.toNat_lt
  have hcap : (UInt64.ofNat (ctype.toNat + 256 * padZeros)).toBitVec.toNat =
      ctype.toNat + 256 * padZeros := by
    change (BitVec.ofNat 64 (ctype.toNat + 256 * padZeros)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by rw [hcap]; omega, by rw [hcap]; omega⟩
  rw [hcap, show (ctype.toNat + 256 * padZeros) % 256 = ctype.toNat by omega]
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (UInt8.ofNat ctype.toNat).toNat = ctype.toNat
  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt hctLt

private theorem tls13RecordSeal_length (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seqNum : UInt64) (content : List UInt8) (ctype : UInt8) (padZeros : Nat) :
    (tls13RecordSeal c keys seqNum content ctype padZeros).length =
      5 + (content.length + 1 + padZeros + 16) := by
  dsimp only [tls13RecordSeal]
  rw [List.length_append, tls13RecordAad_length, tls13AeadSeal_length,
    tls13PackInnerPlaintext_length]

private theorem tls13AeadOpen_some_length (c : Tls13Cipher) (key iv12 aad ctTag pt : List UInt8)
    (h : tls13AeadOpen c key iv12 aad ctTag = some pt) : pt.length = ctTag.length - 16 := by
  dsimp only [tls13AeadOpen] at h
  split at h
  · cases h
  · have htk : (ctTag.take (ctTag.length - 16)).length = ctTag.length - 16 :=
      List.length_take_of_le (by omega)
    cases c
    · dsimp only [AesGcm.aes128GcmOpen] at h; split at h
      · injection h with hpt; subst hpt; rw [AesGcm.gctrWithRks_length, htk]
      · cases h
    · dsimp only [AesGcm.aes256GcmOpen] at h; split at h
      · injection h with hpt; subst hpt; rw [AesGcm.gctrWithRks_length, htk]
      · cases h
    · dsimp only [ChaChaPoly.aead_chacha20_poly1305_open] at h; split at h
      · split at h
        · injection h with hpt; subst hpt; rw [ChaChaPoly.chacha20_xor_length, htk]
        · cases h
      · cases h

private theorem tls13UnpadInnerPlaintext_some_le :
    ∀ (bs content : List UInt8) (ct : UInt8),
      tls13UnpadInnerPlaintext bs = some (content, ct) → content.length + 1 ≤ bs.length
  | [], _, _, h => by cases h
  | b :: rest, content, ct, h => by
    dsimp only [tls13UnpadInnerPlaintext] at h
    cases hr : tls13UnpadInnerPlaintext rest with
    | some p =>
      rw [hr] at h; injection h with hp; injection hp with h1 h2; subst h1 h2
      have ih := tls13UnpadInnerPlaintext_some_le rest p.1 p.2 hr; simp; omega
    | none =>
      rw [hr] at h; cases hbeq : (b == 0) with
      | false => rw [hbeq] at h; injection h with hp; injection hp with h1 _; subst h1; simp
      | true => rw [hbeq] at h; cases h

private theorem tls13RecordOpen_some_le (c : Tls13Cipher) (keys : Tls13TrafficKeys)
    (seqNum : UInt64) (recBs content : List UInt8) (ct : UInt8)
    (h : tls13RecordOpen c keys seqNum recBs = some (content, ct)) :
    content.length + 1 ≤ recBs.length - 21 := by
  dsimp only [tls13RecordOpen] at h
  split at h
  · cases h
  · split at h
    · cases ha : tls13AeadOpen c keys.key (tls13RecordNonce keys.iv seqNum)
          (tls13RecordAad (recBs.length - 5)) (recBs.drop 5) with
      | none => rw [ha] at h; cases h
      | some inner =>
        rw [ha] at h
        have h1 := tls13AeadOpen_some_length c _ _ _ _ inner ha
        have h2 := tls13UnpadInnerPlaintext_some_le inner content ct h
        rw [List.length_drop] at h1; omega
    · cases h

private theorem list_take_set_of_le {α : Type _} (xs : List α) {n pos : Nat} (v : α)
    (hle : n ≤ pos) : (xs.set pos v).take n = xs.take n := by
  rw [List.take_set]
  exact List.set_eq_of_length_le (Nat.le_trans (List.length_take_le n xs) hle)

/-! ## 3. Key-Schedule `NativeAbi`, `QbeCallSpec`, & `NativeProc`s (SHA-256 & SHA-384) -/

/-- C ABI for `tls13_key_schedule_sha256(out_ws, ecdhe32, ch_sh32, ch_sf32) -> rc`:
`ins = #[ecdhe32, chSh32, chSf32]`, scratch `#[2048]`, read back `496`-byte key schedule. -/
@[expose] public def tls13KeySched256Abi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .ptr 1, .ptr 2]
    #[tls13KeySched256WorkBytes] #[(0, 496)]

/-- Decidable input domain for `tls13_key_schedule_sha256`. -/
@[expose] public def tls13KeySched256Dom : NativeDom :=
  tls13KeySched256Abi.guardDom fun ins =>
    decide ((ins.toList.map List.length).sum + tls13KeySched256Abi.scratch.toList.sum ≤
      maxNativeArenaBytes ∧ ins[0]!.length = 32 ∧ ins[1]!.length = 32 ∧ ins[2]!.length = 32)

/-- Functional postcondition for `tls13_key_schedule_sha256`. -/
@[expose] public def tls13KeySched256Post : NativePost :=
  fun ins obs =>
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 496 ∧
    obs.outs[0]! = tls13KeySched256Out ins[0]! ins[1]! ins[2]!

/-- Arch-free `QbeCallSpec` for `tls13_key_schedule_sha256`. -/
public theorem tls13KeySched256_callSpec :
    QbeCallSpec tls13KeySched256Unit "tls13_key_schedule_sha256" tls13KeySched256Abi
      tls13KeySched256Dom tls13KeySched256Post := by
  refine QbeCallSpec.ofIn ⟨⟨tls13KeySched256EntryFn, by
      dsimp only [tls13KeySched256Unit, tls13KeySched256Mod, tls13KeySched256Fns]
      exact List.mem_append_right _ (by simp), rfl⟩, rfl, fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, tls13KeySched256Abi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin3 : 3 ≤ inBufs.length := by omega
    have hscr1 : scrBufs.length = 1 := by
      simpa [tls13KeySched256Abi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
    · simp at hin3
    · simp at hin3
    · simp at hin3
    · rcases scrBufs with _ | ⟨⟨ps, ws0⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
        have hb1 : b1 = ins[1] := hinEq 1 (by omega)
        have hb2 : b2 = ins[2] := hinEq 2 (by omega)
        have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
        have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
        have hi2 : ins[2]! = b2 := by rw [hb2, getElem!_pos ins 2 (by omega)]
        have hb0L : b0.length = 32 := by rw [← hi0]; exact hex.2.1
        have hb1L : b1.length = 32 := by rw [← hi1]; exact hex.2.2.1
        have hb2L : b2.length = 32 := by rw [← hi2]; exact hex.2.2.2
        have hws0 : ws0 = List.replicate tls13KeySched256WorkBytes 0 := hscrEq 0 (by decide)
        have hwsL : ws0.length = tls13KeySched256WorkBytes := by rw [hws0, List.length_replicate]
        have hm' : (region ps tls13KeySched256WorkBytes ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆
            Eq (b2.At p2) ⋆ arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm
          have hm1 : (Eq (ws0.At ps) ⋆
              (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m := by fperm hm
          fperm (sep_eq_to_region hwsL hm1)
        dsimp only [tls13KeySched256Unit, tls13KeySched256Abi, NativeAbi.ofArgs, nativeSig,
          nativeArgs, evalNativeArg, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, tls13KeySched256Env, tls13KeySched256EntrySpec]
        refine ⟨b0, b1, b2, arenaMem inRest, hb0L, hb1L, hb2L, hm', fun m' hmOut => ?_⟩
        have houtL : (tls13KeySched256Out b0 b1 b2).length = 496 :=
          tls13KeySched256Out_length b0 b1 b2
        simp only [sep_assoc] at hmOut
        have hro := arenaReadsOuts_eq (scrInit := ws0) (by rw [houtL]; decide) hmOut
        rw [houtL] at hro
        refine ⟨#[tls13KeySched256Out b0 b1 b2], hro, rfl, rfl, houtL, ?_⟩
        rw [hi0, hi1, hi2]; rfl
      · simp at hscr1

/-- Verified arch-free `NativeProc` for `tls13_key_schedule_sha256`. -/
@[expose] public def tls13KeySched256Proc : NativeProc where
  unit := tls13KeySched256Unit
  fn := "tls13_key_schedule_sha256"
  abi := tls13KeySched256Abi
  dom := tls13KeySched256Dom
  post := tls13KeySched256Post
  spec := tls13KeySched256_callSpec

/-- C ABI for `tls13_key_schedule_sha384(out_ws, ecdhe32, ch_sh48, ch_sf48) -> rc`:
`ins = #[ecdhe32, chSh48, chSf48]`, scratch `#[3072]`, read back `520`-byte key schedule. -/
@[expose] public def tls13KeySched384Abi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .ptr 1, .ptr 2]
    #[tls13KeySched384WorkBytes] #[(0, 520)]

/-- Decidable input domain for `tls13_key_schedule_sha384`. -/
@[expose] public def tls13KeySched384Dom : NativeDom :=
  tls13KeySched384Abi.guardDom fun ins =>
    decide ((ins.toList.map List.length).sum + tls13KeySched384Abi.scratch.toList.sum ≤
      maxNativeArenaBytes ∧ ins[0]!.length = 32 ∧ ins[1]!.length = 48 ∧ ins[2]!.length = 48)

/-- Functional postcondition for `tls13_key_schedule_sha384`. -/
@[expose] public def tls13KeySched384Post : NativePost :=
  fun ins obs =>
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 520 ∧
    obs.outs[0]! = tls13KeySched384Out ins[0]! ins[1]! ins[2]!

/-- Arch-free `QbeCallSpec` for `tls13_key_schedule_sha384`. -/
public theorem tls13KeySched384_callSpec :
    QbeCallSpec tls13KeySched384Unit "tls13_key_schedule_sha384" tls13KeySched384Abi
      tls13KeySched384Dom tls13KeySched384Post := by
  refine QbeCallSpec.ofIn ⟨⟨tls13KeySched384EntryFn, by
      dsimp only [tls13KeySched384Unit, tls13KeySched384Mod, tls13KeySched384Fns]
      exact List.mem_append_right _ (by simp), rfl⟩, rfl, fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, tls13KeySched384Abi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin3 : 3 ≤ inBufs.length := by omega
    have hscr1 : scrBufs.length = 1 := by
      simpa [tls13KeySched384Abi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
    · simp at hin3
    · simp at hin3
    · simp at hin3
    · rcases scrBufs with _ | ⟨⟨ps, ws0⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
        have hb1 : b1 = ins[1] := hinEq 1 (by omega)
        have hb2 : b2 = ins[2] := hinEq 2 (by omega)
        have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
        have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
        have hi2 : ins[2]! = b2 := by rw [hb2, getElem!_pos ins 2 (by omega)]
        have hb0L : b0.length = 32 := by rw [← hi0]; exact hex.2.1
        have hb1L : b1.length = 48 := by rw [← hi1]; exact hex.2.2.1
        have hb2L : b2.length = 48 := by rw [← hi2]; exact hex.2.2.2
        have hws0 : ws0 = List.replicate tls13KeySched384WorkBytes 0 := hscrEq 0 (by decide)
        have hwsL : ws0.length = tls13KeySched384WorkBytes := by rw [hws0, List.length_replicate]
        have hm' : (region ps tls13KeySched384WorkBytes ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆
            Eq (b2.At p2) ⋆ arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm
          have hm1 : (Eq (ws0.At ps) ⋆
              (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m := by fperm hm
          fperm (sep_eq_to_region hwsL hm1)
        dsimp only [tls13KeySched384Unit, tls13KeySched384Abi, NativeAbi.ofArgs, nativeSig,
          nativeArgs, evalNativeArg, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        refine tls13KeySched384Env_has_entry _ m _ _ ?_
        dsimp only [tls13KeySched384EntrySpec]
        refine ⟨b0, b1, b2, arenaMem inRest, hb0L, hb1L, hb2L, hm', fun m' hmOut => ?_⟩
        have houtL : (tls13KeySched384Out b0 b1 b2).length = 520 :=
          tls13KeySched384Out_length b0 b1 b2
        simp only [sep_assoc] at hmOut
        have hro := arenaReadsOuts_eq (scrInit := ws0) (by rw [houtL]; decide) hmOut
        rw [houtL] at hro
        refine ⟨#[tls13KeySched384Out b0 b1 b2], hro, rfl, rfl, houtL, ?_⟩
        rw [hi0, hi1, hi2]; rfl
      · simp at hscr1

/-- Verified arch-free `NativeProc` for `tls13_key_schedule_sha384`. -/
@[expose] public def tls13KeySched384Proc : NativeProc where
  unit := tls13KeySched384Unit
  fn := "tls13_key_schedule_sha384"
  abi := tls13KeySched384Abi
  dom := tls13KeySched384Dom
  post := tls13KeySched384Post
  spec := tls13KeySched384_callSpec

/-! ## 4. Parameterized Record-Layer `NativeAbi`, `QbeCallSpec`, & `NativeProc`s (All 3 Suites) -/

/-- Select the verified record-layer `QbeUnit` for cipher suite `c`. -/
@[expose] public def tls13RecordUnit : Tls13Cipher → QbeUnit
  | .aes128GcmSha256 => tls13RecordAesUnit
  | .aes256GcmSha384 => tls13RecordAes256Unit
  | .chacha20Poly1305Sha256 => tls13RecordChaChaUnit

/-- Exported record-seal entry symbol for cipher suite `c`. -/
@[expose] public def tls13RecordSealSym : Tls13Cipher → Sym
  | .aes128GcmSha256 => "tls13_record_seal_aes128"
  | .aes256GcmSha384 => "tls13_record_seal_aes256"
  | .chacha20Poly1305Sha256 => "tls13_record_seal_chacha20"

/-- Exported record-open entry symbol for cipher suite `c`. -/
@[expose] public def tls13RecordOpenSym : Tls13Cipher → Sym
  | .aes128GcmSha256 => "tls13_record_open_aes128"
  | .aes256GcmSha384 => "tls13_record_open_aes256"
  | .chacha20Poly1305Sha256 => "tls13_record_open_chacha20"

/-- Fixed scratch overhead (beyond `5 + encLen + innerLen`) for sealing under cipher suite `c`. -/
@[expose] public def tls13RecordSealWorkBytes : Tls13Cipher → Nat
  | .aes128GcmSha256 => tls13RecordAesSealWorkBytes
  | .aes256GcmSha384 => tls13RecordAes256SealWorkBytes
  | .chacha20Poly1305Sha256 => tls13RecordChaChaSealWorkBytes

/-- Fixed scratch overhead (beyond `16 + innerLen`) for opening under cipher suite `c`. -/
@[expose] public def tls13RecordOpenWorkBytes : Tls13Cipher → Nat
  | .aes128GcmSha256 => tls13RecordAesOpenWorkBytes
  | .aes256GcmSha384 => tls13RecordAes256OpenWorkBytes
  | .chacha20Poly1305Sha256 => tls13RecordChaChaOpenWorkBytes

/-- C ABI for sealing a TLS 1.3 `TLSCiphertext` record under cipher suite `c`:
`ins = #[key_iv, content]`, scratch `#[5 + encLen + innerLen + workBytes]`, output `5 + encLen`. -/
@[expose] public def tls13RecordSealAbi (c : Tls13Cipher) (seqNum : UInt64)
    (contentLen : Nat) (ctype : UInt8) (padZeros : Nat) : NativeAbi :=
  let innerLen := contentLen + 1 + padZeros
  let encLen := innerLen + 16
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .imm seqNum, .ptr 1, .len 1,
      .imm (UInt64.ofNat (ctype.toNat + 256 * padZeros))]
    #[5 + encLen + innerLen + tls13RecordSealWorkBytes c]
    #[(0, 5 + encLen)]

/-- Decidable input domain for sealing a TLS 1.3 record under cipher suite `c`. -/
@[expose] public def tls13RecordSealDom (c : Tls13Cipher) (seqNum : UInt64)
    (contentLen : Nat) (ctype : UInt8) (padZeros : Nat) : NativeDom :=
  (tls13RecordSealAbi c seqNum contentLen ctype padZeros).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (tls13RecordSealAbi c seqNum contentLen ctype padZeros).scratch.toList.sum ≤
        maxNativeArenaBytes ∧
      ins[0]!.length = c.keyLen + 12 ∧ ins[1]!.length = contentLen ∧
      ctype ≠ 0 ∧ contentLen + 1 + padZeros + 16 ≤ 65535)

/-- Functional postcondition for sealing a TLS 1.3 record under cipher suite `c`. -/
@[expose] public def tls13RecordSealPost (c : Tls13Cipher) (seqNum : UInt64)
    (contentLen : Nat) (ctype : UInt8) (padZeros : Nat) : NativePost :=
  fun ins obs =>
    let keys : Tls13TrafficKeys := ⟨ins[0]!.take c.keyLen, ins[0]!.drop c.keyLen⟩
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧
    obs.outs[0]!.length = 5 + (contentLen + 1 + padZeros + 16) ∧
    obs.outs[0]! = tls13RecordSeal c keys seqNum ins[1]! ctype padZeros

/-- C ABI for opening a TLS 1.3 `TLSCiphertext` record under cipher suite `c`:
`ins = #[key_iv, rec]`, scratch `#[16 + (recLen - 21) + openWorkBytes]`,
output `16 + (recLen - 21)` (`meta16 || inner_plaintext`, all zeroed on valid-header reject). -/
@[expose] public def tls13RecordOpenAbi (c : Tls13Cipher) (seqNum : UInt64)
    (recLen : Nat) : NativeAbi :=
  let innerLen := recLen - 21
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .imm seqNum, .ptr 1, .len 1]
    #[16 + innerLen + tls13RecordOpenWorkBytes c]
    #[(0, 16 + innerLen)]

/-- Decidable input domain for opening a TLS 1.3 record under cipher suite `c`. -/
@[expose] public def tls13RecordOpenDom (c : Tls13Cipher) (seqNum : UInt64)
    (recLen : Nat) : NativeDom :=
  (tls13RecordOpenAbi c seqNum recLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (tls13RecordOpenAbi c seqNum recLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      ins[0]!.length = c.keyLen + 12 ∧ ins[1]!.length = recLen ∧
      21 ≤ recLen ∧ recLen < 65541)

/-- Functional postcondition for opening a TLS 1.3 record under cipher suite `c`. -/
@[expose] public def tls13RecordOpenPost (c : Tls13Cipher) (seqNum : UInt64)
    (recLen : Nat) : NativePost :=
  fun ins obs =>
    let keys : Tls13TrafficKeys := ⟨ins[0]!.take c.keyLen, ins[0]!.drop c.keyLen⟩
    let innerLen := recLen - 21
    obs.outs.size = 1 ∧ obs.outs[0]!.length = 16 + innerLen ∧
    match tls13RecordOpen c keys seqNum ins[1]! with
    | some (content, ct) =>
      obs.rc = 1#64 ∧
      obs.outs[0]! = tls13UnpadMetaBytes content.length ct ++
        tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)
    | none =>
      obs.rc = 0#64 ∧
      (ins[1]!.take 5 = tls13RecordAad (ins[1]!.length - 5) →
        obs.outs[0]! = List.replicate (16 + innerLen) 0)

private theorem recordSealAes128_env_eq :
    (tls13RecordUnit .aes128GcmSha256).env (tls13RecordSealSym .aes128GcmSha256)
      [i64, i64, i64, i64, i64, i64] [i64] = tls13RecordSealAes128Spec := rfl

private theorem recordSealAes256_env_eq :
    (tls13RecordUnit .aes256GcmSha384).env (tls13RecordSealSym .aes256GcmSha384)
      [i64, i64, i64, i64, i64, i64] [i64] = tls13RecordSealAes256Spec := rfl

private theorem recordSealChaCha_env_eq :
    (tls13RecordUnit .chacha20Poly1305Sha256).env (tls13RecordSealSym .chacha20Poly1305Sha256)
      [i64, i64, i64, i64, i64, i64] [i64] = tls13RecordSealChaCha20Spec := rfl

private theorem recordOpenAes128_env_eq :
    (tls13RecordUnit .aes128GcmSha256).env (tls13RecordOpenSym .aes128GcmSha256)
      [i64, i64, i64, i64, i64] [i64] = tls13RecordOpenAes128Spec := rfl

private theorem recordOpenAes256_env_eq :
    (tls13RecordUnit .aes256GcmSha384).env (tls13RecordOpenSym .aes256GcmSha384)
      [i64, i64, i64, i64, i64] [i64] = tls13RecordOpenAes256Spec := rfl

private theorem recordOpenChaCha_env_eq :
    (tls13RecordUnit .chacha20Poly1305Sha256).env (tls13RecordOpenSym .chacha20Poly1305Sha256)
      [i64, i64, i64, i64, i64] [i64] = tls13RecordOpenChaCha20Spec := rfl

/-- Unified arch-free `QbeCallSpec` for TLS 1.3 record sealing across all 3 cipher suites. -/
public theorem tls13RecordSeal_callSpec (c : Tls13Cipher) (seqNum : UInt64)
    (contentLen : Nat) (ctype : UInt8) (padZeros : Nat) :
    QbeCallSpec (tls13RecordUnit c) (tls13RecordSealSym c)
      (tls13RecordSealAbi c seqNum contentLen ctype padZeros)
      (tls13RecordSealDom c seqNum contentLen ctype padZeros)
      (tls13RecordSealPost c seqNum contentLen ctype padZeros) := by
  refine QbeCallSpec.ofIn ⟨?_, by
      simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, tls13RecordSealAbi,
        NativeAbi.ofArgs]; omega,
    fun ins hdom => ?_, ?_⟩
  · cases c
    · exact ⟨tls13RecordSealAes128Fn, by
        dsimp only [tls13RecordUnit, tls13RecordAesUnit, tls13RecordAesMod, tls13RecordAesFns]
        exact List.mem_append_right _ (by simp), rfl⟩
    · exact ⟨tls13RecordSealAes256Fn, by
        dsimp only [tls13RecordUnit, tls13RecordAes256Unit, tls13RecordAes256Mod,
          tls13RecordAes256Fns]
        exact List.mem_append_right _ (by simp), rfl⟩
    · exact ⟨tls13RecordSealChaCha20Fn, by
        dsimp only [tls13RecordUnit, tls13RecordChaChaUnit, tls13RecordChaChaMod,
          tls13RecordChaChaFns]
        exact List.mem_append_right _ (by simp), rfl⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins2 : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, tls13RecordSealAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin2 : 2 ≤ inBufs.length := by omega
    have hscr1 : scrBufs.length = 1 := by
      simpa [tls13RecordSealAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
    · simp at hin2
    · simp at hin2
    · rcases scrBufs with _ | ⟨⟨ps, ws0⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
        have hb1 : b1 = ins[1] := hinEq 1 (by omega)
        have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
        have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
        have hb0L : b0.length = c.keyLen + 12 := by rw [← hi0]; exact hex.2.1
        have hb1L : b1.length = contentLen := by rw [← hi1]; exact hex.2.2.1
        have hctNz : ctype ≠ 0 := hex.2.2.2.1
        have hencLe : contentLen + 1 + padZeros + 16 ≤ 65535 := hex.2.2.2.2
        have hws0 : ws0 = List.replicate (5 + (contentLen + 1 + padZeros + 16) +
            (contentLen + 1 + padZeros) + tls13RecordSealWorkBytes c) 0 :=
          hscrEq 0 (by simp [tls13RecordSealAbi, NativeAbi.ofArgs])
        have hwsL : ws0.length = 5 + (contentLen + 1 + padZeros + 16) +
            (contentLen + 1 + padZeros) + tls13RecordSealWorkBytes c := by
          rw [hws0, List.length_replicate]
        have hm' : (region ps (5 + (contentLen + 1 + padZeros + 16) +
            (contentLen + 1 + padZeros) + tls13RecordSealWorkBytes c) ⋆
            Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm
          have hm1 : (Eq (ws0.At ps) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m := by
            fperm hm
          fperm (sep_eq_to_region hwsL hm1)
        have hclBv : (BitVec.ofNat 64 b1.length).toNat = contentLen := by
          rw [hb1L, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨hctEq, hpadEq, hctMod⟩ := uint8_ofNat_pack ctype padZeros (by omega)
        have hctNatNz : ctype.toNat ≠ 0 := fun h0 => hctNz (UInt8.toBitVec_inj.mp
          (BitVec.eq_of_toNat_eq (by simpa using h0)))
        have hval : tls13SealValid (BitVec.ofNat 64 b1.length)
            (UInt64.ofNat (ctype.toNat + 256 * padZeros)).toBitVec :=
          ⟨by rw [hctMod]; exact hctNatNz, by rw [hclBv]; omega, by rw [hpadEq]; omega,
            by rw [hclBv, hpadEq]; omega⟩
        have hseqEq : UInt64.ofBitVec seqNum.toBitVec = seqNum := by cases seqNum; rfl
        have hfinish : ∀ (recBs : List UInt8),
            recBs = tls13RecordSeal c ⟨b0.take c.keyLen, b0.drop c.keyLen⟩ seqNum b1 ctype
              padZeros →
            ∀ m' Rrest, (Eq (recBs.At ps) ⋆ Rrest) m' →
              ∃ outs, ArenaReadsOuts m' [(ps, ws0)]
                  #[(0, 5 + (contentLen + 1 + padZeros + 16))] outs ∧
                tls13RecordSealPost c seqNum contentLen ctype padZeros ins ⟨1#64, outs⟩ := by
          intro recBs hrecEq m' Rrest hmOut
          have hrecL : recBs.length = 5 + (contentLen + 1 + padZeros + 16) := by
            rw [hrecEq, tls13RecordSeal_length, hb1L]
          have hro := arenaReadsOuts_eq (scrInit := ws0) (by rw [hrecL]; omega) hmOut
          rw [hrecL] at hro
          refine ⟨#[recBs], hro, rfl, rfl, hrecL, ?_⟩
          rw [hi0, hi1]; exact hrecEq
        dsimp only [tls13RecordSealAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        cases c
        · rw [recordSealAes128_env_eq]; dsimp only [tls13RecordSealAes128Spec]
          rw [ite_eq_left hval, hctEq, hpadEq, hclBv, hseqEq]
          refine ⟨b0, b1, arenaMem inRest, hb0L, hb1L.symm, hm', fun m' hmOut => ?_⟩
          simp only [sep_assoc] at hmOut; exact hfinish _ rfl m' _ hmOut
        · rw [recordSealAes256_env_eq]; dsimp only [tls13RecordSealAes256Spec]
          rw [ite_eq_left hval, hctEq, hpadEq, hclBv, hseqEq]
          refine ⟨b0, b1, arenaMem inRest, hb0L, hb1L.symm, hm', fun m' hmOut => ?_⟩
          simp only [sep_assoc] at hmOut; exact hfinish _ rfl m' _ hmOut
        · rw [recordSealChaCha_env_eq]; dsimp only [tls13RecordSealChaCha20Spec]
          rw [ite_eq_left hval, hctEq, hpadEq, hclBv, hseqEq]
          refine ⟨b0, b1, arenaMem inRest, hb0L, hb1L.symm, hm', fun m' hmOut => ?_⟩
          simp only [sep_assoc] at hmOut; exact hfinish _ rfl m' _ hmOut
      · simp at hscr1

/-- Unified arch-free `QbeCallSpec` for TLS 1.3 record opening across all 3 cipher suites. -/
public theorem tls13RecordOpen_callSpec (c : Tls13Cipher) (seqNum : UInt64) (recLen : Nat) :
    QbeCallSpec (tls13RecordUnit c) (tls13RecordOpenSym c)
      (tls13RecordOpenAbi c seqNum recLen)
      (tls13RecordOpenDom c seqNum recLen)
      (tls13RecordOpenPost c seqNum recLen) := by
  refine QbeCallSpec.ofIn ⟨?_, by
      simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, tls13RecordOpenAbi,
        NativeAbi.ofArgs],
    fun ins hdom => ?_, ?_⟩
  · cases c
    · exact ⟨tls13RecordOpenAes128Fn, by
        dsimp only [tls13RecordUnit, tls13RecordAesUnit, tls13RecordAesMod, tls13RecordAesFns]
        exact List.mem_append_right _ (by simp), rfl⟩
    · exact ⟨tls13RecordOpenAes256Fn, by
        dsimp only [tls13RecordUnit, tls13RecordAes256Unit, tls13RecordAes256Mod,
          tls13RecordAes256Fns]
        exact List.mem_append_right _ (by simp), rfl⟩
    · exact ⟨tls13RecordOpenChaCha20Fn, by
        dsimp only [tls13RecordUnit, tls13RecordChaChaUnit, tls13RecordChaChaMod,
          tls13RecordChaChaFns]
        exact List.mem_append_right _ (by simp), rfl⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins2 : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, tls13RecordOpenAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin2 : 2 ≤ inBufs.length := by omega
    have hscr1 : scrBufs.length = 1 := by
      simpa [tls13RecordOpenAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
    · simp at hin2
    · simp at hin2
    · rcases scrBufs with _ | ⟨⟨ps, ws0⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
        have hb1 : b1 = ins[1] := hinEq 1 (by omega)
        have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
        have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
        have hb0L : b0.length = c.keyLen + 12 := by rw [← hi0]; exact hex.2.1
        have hb1L : b1.length = recLen := by rw [← hi1]; exact hex.2.2.1
        have hmin : 21 ≤ recLen := hex.2.2.2.1
        have hmax : recLen < 65541 := hex.2.2.2.2
        let innerLen := recLen - 21
        have hws0 : ws0 = List.replicate (16 + innerLen + tls13RecordOpenWorkBytes c) 0 :=
          hscrEq 0 (by simp [tls13RecordOpenAbi, NativeAbi.ofArgs])
        have hwsL : ws0.length = 16 + innerLen + tls13RecordOpenWorkBytes c := by
          rw [hws0, List.length_replicate]
        have hm' : (region ps (16 + innerLen + tls13RecordOpenWorkBytes c) ⋆
            Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm
          have hm1 : (Eq (ws0.At ps) ⋆ (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m := by
            fperm hm
          fperm (sep_eq_to_region hwsL hm1)
        have hrecBv : (BitVec.ofNat 64 b1.length).toNat = recLen := by
          rw [hb1L, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hseqEq : UInt64.ofBitVec seqNum.toBitVec = seqNum := by cases seqNum; rfl
        have hworkFit : 16 + innerLen + tls13RecordOpenWorkBytes c ≤ 2 ^ 64 := by
          cases c <;> dsimp [tls13RecordOpenWorkBytes, tls13RecordAesOpenWorkBytes,
            tls13RecordAes256OpenWorkBytes, tls13RecordChaChaOpenWorkBytes,
            AesGcm.aes256GcmOpenWorkBytes, tls13RecordOpenAes256AuxBytes, innerLen] <;> omega
        have hSome : ∀ (content : List UInt8) (ct : UInt8),
            tls13RecordOpen c ⟨b0.take c.keyLen, b0.drop c.keyLen⟩ seqNum b1 =
              some (content, ct) →
            ∀ m' Rrest,
              (Eq ((tls13UnpadMetaBytes content.length ct ++
                tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)).At ps) ⋆
                Rrest) m' →
              ∃ outs, ArenaReadsOuts m' [(ps, ws0)] #[(0, 16 + innerLen)] outs ∧
                tls13RecordOpenPost c seqNum recLen ins ⟨1#64, outs⟩ := by
          intro content ct hopen m' Rrest hmOut
          have hle := tls13RecordOpen_some_le c _ seqNum b1 content ct hopen
          let outBs := tls13UnpadMetaBytes content.length ct ++
            tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)
          have houtL : outBs.length = 16 + innerLen := by
            dsimp only [outBs]
            rw [List.length_append, tls13UnpadMetaBytes_length, tls13PackInnerPlaintext_length]
            dsimp only [innerLen]; omega
          have hro := arenaReadsOuts_eq (scrInit := ws0) (by rw [houtL]; omega) hmOut
          rw [houtL] at hro
          refine ⟨#[outBs], hro, rfl, houtL, ?_⟩
          rw [hi0, hi1, hopen]; exact ⟨rfl, rfl⟩
        have hNoneHdr :
            tls13RecordOpen c ⟨b0.take c.keyLen, b0.drop c.keyLen⟩ seqNum b1 = none →
            ∀ m' Rrest, (Eq ((List.replicate (16 + innerLen) 0).At ps) ⋆ Rrest) m' →
              ∃ outs, ArenaReadsOuts m' [(ps, ws0)] #[(0, 16 + innerLen)] outs ∧
                tls13RecordOpenPost c seqNum recLen ins ⟨0#64, outs⟩ := by
          intro hopen m' Rrest hmOut
          have hrepL : (List.replicate (16 + innerLen) (0 : UInt8)).length = 16 + innerLen :=
            List.length_replicate
          have hro := arenaReadsOuts_eq (scrInit := ws0) (by rw [hrepL]; omega) hmOut
          rw [hrepL] at hro
          refine ⟨#[List.replicate (16 + innerLen) 0], hro, rfl, hrepL, ?_⟩
          rw [hi0, hi1, hopen]; exact ⟨rfl, fun _ => rfl⟩
        have hNoneBad :
            tls13RecordOpen c ⟨b0.take c.keyLen, b0.drop c.keyLen⟩ seqNum b1 = none →
            b1.take 5 ≠ tls13RecordAad (b1.length - 5) →
            ∀ m' Rrest,
              (region ps (16 + innerLen + tls13RecordOpenWorkBytes c) ⋆ Rrest) m' →
              ∃ outs, ArenaReadsOuts m' [(ps, ws0)] #[(0, 16 + innerLen)] outs ∧
                tls13RecordOpenPost c seqNum recLen ins ⟨0#64, outs⟩ := by
          intro hopen hneHdr m' Rrest hmOut
          rw [region_split (a := ps) (n1 := 16 + innerLen) (n2 := tls13RecordOpenWorkBytes c)
            hworkFit] at hmOut
          simp only [sep_assoc] at hmOut
          obtain ⟨rawOut, hrawL, hmOut'⟩ := region_sep_elim hmOut
          have hro := arenaReadsOuts_eq (scrInit := ws0) (by rw [hrawL]; omega) hmOut'
          rw [hrawL] at hro
          refine ⟨#[rawOut], hro, rfl, hrawL, ?_⟩
          rw [hi0, hi1, hopen]; exact ⟨rfl, fun h => absurd h hneHdr⟩
        have hrecRange : 21 ≤ (BitVec.ofNat 64 b1.length).toNat ∧
            (BitVec.ofNat 64 b1.length).toNat < 65541 := ⟨by omega, by omega⟩
        dsimp only [tls13RecordOpenAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        cases c
        · rw [recordOpenAes128_env_eq]; dsimp only [tls13RecordOpenAes128Spec]
          rw [ite_eq_left hrecRange, hrecBv, hseqEq]
          refine ⟨b0, b1, arenaMem inRest, hb0L, hb1L.symm, hm', ?_⟩
          cases hopen : tls13RecordOpen .aes128GcmSha256 ⟨b0.take 16, b0.drop 16⟩ seqNum b1 with
          | some p =>
            rcases p with ⟨content, ct⟩; intro m' hmOut
            simp only [sep_assoc] at hmOut; exact hSome content ct hopen m' _ hmOut
          | none =>
            dsimp only
            by_cases hhdr : b1.take 5 = tls13RecordAad (b1.length - 5)
            · rw [ite_eq_left hhdr]; intro m' hmOut
              simp only [sep_assoc] at hmOut; exact hNoneHdr hopen m' _ hmOut
            · rw [ite_eq_right hhdr]; intro m' hmOut
              simp only [sep_assoc] at hmOut; exact hNoneBad hopen hhdr m' _ hmOut
        · rw [recordOpenAes256_env_eq]; dsimp only [tls13RecordOpenAes256Spec]
          rw [ite_eq_left hrecRange, hrecBv, hseqEq]
          refine ⟨b0, b1, arenaMem inRest, hb0L, hb1L.symm, hm', ?_⟩
          cases hopen : tls13RecordOpen .aes256GcmSha384 ⟨b0.take 32, b0.drop 32⟩ seqNum b1 with
          | some p =>
            rcases p with ⟨content, ct⟩; intro m' hmOut
            simp only [sep_assoc] at hmOut; exact hSome content ct hopen m' _ hmOut
          | none =>
            dsimp only
            by_cases hhdr : b1.take 5 = tls13RecordAad (b1.length - 5)
            · rw [ite_eq_left hhdr]; intro m' hmOut
              simp only [sep_assoc] at hmOut; exact hNoneHdr hopen m' _ hmOut
            · rw [ite_eq_right hhdr]; intro m' hmOut
              simp only [sep_assoc] at hmOut; exact hNoneBad hopen hhdr m' _ hmOut
        · rw [recordOpenChaCha_env_eq]; dsimp only [tls13RecordOpenChaCha20Spec]
          rw [ite_eq_left hrecRange, hrecBv, hseqEq]
          refine ⟨b0, b1, arenaMem inRest, hb0L, hb1L.symm, hm', ?_⟩
          cases hopen : tls13RecordOpen .chacha20Poly1305Sha256 ⟨b0.take 32, b0.drop 32⟩
              seqNum b1 with
          | some p =>
            rcases p with ⟨content, ct⟩; intro m' hmOut
            simp only [sep_assoc] at hmOut; exact hSome content ct hopen m' _ hmOut
          | none =>
            dsimp only
            by_cases hhdr : b1.take 5 = tls13RecordAad (b1.length - 5)
            · rw [ite_eq_left hhdr]; intro m' hmOut
              simp only [sep_assoc] at hmOut; exact hNoneHdr hopen m' _ hmOut
            · rw [ite_eq_right hhdr]; intro m' hmOut
              simp only [sep_assoc] at hmOut; exact hNoneBad hopen hhdr m' _ hmOut
      · simp at hscr1

/-- Generic verified `NativeProc` for TLS 1.3 record sealing under cipher suite `c`. -/
@[expose] public def tls13RecordSealProc (c : Tls13Cipher) (seqNum : UInt64)
    (contentLen : Nat) (ctype : UInt8) (padZeros : Nat) : NativeProc where
  unit := tls13RecordUnit c
  fn := tls13RecordSealSym c
  abi := tls13RecordSealAbi c seqNum contentLen ctype padZeros
  dom := tls13RecordSealDom c seqNum contentLen ctype padZeros
  post := tls13RecordSealPost c seqNum contentLen ctype padZeros
  spec := tls13RecordSeal_callSpec c seqNum contentLen ctype padZeros

/-- Generic verified `NativeProc` for TLS 1.3 record opening under cipher suite `c`. -/
@[expose] public def tls13RecordOpenProc (c : Tls13Cipher) (seqNum : UInt64)
    (recLen : Nat) : NativeProc where
  unit := tls13RecordUnit c
  fn := tls13RecordOpenSym c
  abi := tls13RecordOpenAbi c seqNum recLen
  dom := tls13RecordOpenDom c seqNum recLen
  post := tls13RecordOpenPost c seqNum recLen
  spec := tls13RecordOpen_callSpec c seqNum recLen

/-! ### Named Per-Suite `NativeProc`s (AES-128-GCM, AES-256-GCM, ChaCha20-Poly1305) -/

public abbrev tls13RecordSealAes128Proc (seqNum : UInt64) (contentLen : Nat)
    (ctype : UInt8) (padZeros : Nat) : NativeProc :=
  tls13RecordSealProc .aes128GcmSha256 seqNum contentLen ctype padZeros

public abbrev tls13RecordOpenAes128Proc (seqNum : UInt64) (recLen : Nat) : NativeProc :=
  tls13RecordOpenProc .aes128GcmSha256 seqNum recLen

public abbrev tls13RecordSealAes256Proc (seqNum : UInt64) (contentLen : Nat)
    (ctype : UInt8) (padZeros : Nat) : NativeProc :=
  tls13RecordSealProc .aes256GcmSha384 seqNum contentLen ctype padZeros

public abbrev tls13RecordOpenAes256Proc (seqNum : UInt64) (recLen : Nat) : NativeProc :=
  tls13RecordOpenProc .aes256GcmSha384 seqNum recLen

public abbrev tls13RecordSealChaCha20Proc (seqNum : UInt64) (contentLen : Nat)
    (ctype : UInt8) (padZeros : Nat) : NativeProc :=
  tls13RecordSealProc .chacha20Poly1305Sha256 seqNum contentLen ctype padZeros

public abbrev tls13RecordOpenChaCha20Proc (seqNum : UInt64) (recLen : Nat) : NativeProc :=
  tls13RecordOpenProc .chacha20Poly1305Sha256 seqNum recLen

/-! ## 5. Arch-Parametric `Realization` Lifting, Dual-Arch Bundle, & Record Round-Trip / Tamper -/

/-- Any `Realization sem tls13KeySched256Unit` exporting `"tls13_key_schedule_sha256"` satisfies
`CodeImage.Spec`. -/
public theorem tls13KeySched256_realized {sem : NativeSem}
    (R : Realization sem tls13KeySched256Unit) (hExp : "tls13_key_schedule_sha256" ∈ R.exports) :
    R.image.Spec sem tls13KeySched256Dom "tls13_key_schedule_sha256"
      tls13KeySched256Abi tls13KeySched256Post :=
  R.lift hExp tls13KeySched256_callSpec

/-- Pointwise soundness for any realized `"tls13_key_schedule_sha256"` execution. -/
public theorem tls13KeySched256_realized_sound {sem : NativeSem}
    (R : Realization sem tls13KeySched256Unit) (hExp : "tls13_key_schedule_sha256" ∈ R.exports)
    {ins : NativeInputs} (hdom : tls13KeySched256Dom ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "tls13_key_schedule_sha256" tls13KeySched256Abi ins obs) :
    tls13KeySched256Post ins obs :=
  CodeImage.post_of_returns (tls13KeySched256_realized R hExp) hdom hrun

/-- Any `Realization sem tls13KeySched384Unit` exporting `"tls13_key_schedule_sha384"` satisfies
`CodeImage.Spec`. -/
public theorem tls13KeySched384_realized {sem : NativeSem}
    (R : Realization sem tls13KeySched384Unit) (hExp : "tls13_key_schedule_sha384" ∈ R.exports) :
    R.image.Spec sem tls13KeySched384Dom "tls13_key_schedule_sha384"
      tls13KeySched384Abi tls13KeySched384Post :=
  R.lift hExp tls13KeySched384_callSpec

/-- Pointwise soundness for any realized `"tls13_key_schedule_sha384"` execution. -/
public theorem tls13KeySched384_realized_sound {sem : NativeSem}
    (R : Realization sem tls13KeySched384Unit) (hExp : "tls13_key_schedule_sha384" ∈ R.exports)
    {ins : NativeInputs} (hdom : tls13KeySched384Dom ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem "tls13_key_schedule_sha384" tls13KeySched384Abi ins obs) :
    tls13KeySched384Post ins obs :=
  CodeImage.post_of_returns (tls13KeySched384_realized R hExp) hdom hrun

/-- Any `Realization sem (tls13RecordUnit c)` exporting `tls13RecordSealSym c` satisfies
`CodeImage.Spec`. -/
public theorem tls13RecordSeal_realized {sem : NativeSem} (c : Tls13Cipher)
    (R : Realization sem (tls13RecordUnit c)) (hExp : tls13RecordSealSym c ∈ R.exports)
    (seqNum : UInt64) (contentLen : Nat) (ctype : UInt8) (padZeros : Nat) :
    R.image.Spec sem (tls13RecordSealDom c seqNum contentLen ctype padZeros)
      (tls13RecordSealSym c) (tls13RecordSealAbi c seqNum contentLen ctype padZeros)
      (tls13RecordSealPost c seqNum contentLen ctype padZeros) :=
  R.lift hExp (tls13RecordSeal_callSpec c seqNum contentLen ctype padZeros)

/-- Pointwise soundness for any realized TLS 1.3 record-seal execution (`AES-128-GCM`,
`AES-256-GCM`, or `ChaCha20-Poly1305`). -/
public theorem tls13RecordSeal_realized_sound {sem : NativeSem} (c : Tls13Cipher)
    (R : Realization sem (tls13RecordUnit c)) (hExp : tls13RecordSealSym c ∈ R.exports)
    (seqNum : UInt64) (contentLen : Nat) (ctype : UInt8) (padZeros : Nat)
    {ins : NativeInputs} (hdom : tls13RecordSealDom c seqNum contentLen ctype padZeros ins = true)
    {obs : NativeObs}
    (hrun : R.image.Returns sem (tls13RecordSealSym c)
      (tls13RecordSealAbi c seqNum contentLen ctype padZeros) ins obs) :
    tls13RecordSealPost c seqNum contentLen ctype padZeros ins obs :=
  CodeImage.post_of_returns (tls13RecordSeal_realized c R hExp seqNum contentLen ctype padZeros)
    hdom hrun

/-- Any `Realization sem (tls13RecordUnit c)` exporting `tls13RecordOpenSym c` satisfies
`CodeImage.Spec`. -/
public theorem tls13RecordOpen_realized {sem : NativeSem} (c : Tls13Cipher)
    (R : Realization sem (tls13RecordUnit c)) (hExp : tls13RecordOpenSym c ∈ R.exports)
    (seqNum : UInt64) (recLen : Nat) :
    R.image.Spec sem (tls13RecordOpenDom c seqNum recLen) (tls13RecordOpenSym c)
      (tls13RecordOpenAbi c seqNum recLen) (tls13RecordOpenPost c seqNum recLen) :=
  R.lift hExp (tls13RecordOpen_callSpec c seqNum recLen)

/-- Pointwise soundness for any realized TLS 1.3 record-open execution (`AES-128-GCM`,
`AES-256-GCM`, or `ChaCha20-Poly1305`). -/
public theorem tls13RecordOpen_realized_sound {sem : NativeSem} (c : Tls13Cipher)
    (R : Realization sem (tls13RecordUnit c)) (hExp : tls13RecordOpenSym c ∈ R.exports)
    (seqNum : UInt64) (recLen : Nat) {ins : NativeInputs}
    (hdom : tls13RecordOpenDom c seqNum recLen ins = true) {obs : NativeObs}
    (hrun : R.image.Returns sem (tls13RecordOpenSym c)
      (tls13RecordOpenAbi c seqNum recLen) ins obs) :
    tls13RecordOpenPost c seqNum recLen ins obs :=
  CodeImage.post_of_returns (tls13RecordOpen_realized c R hExp seqNum recLen) hdom hrun

/-- Dual-architecture host-free realization bundle packaging closed x86-64 and AArch64
`Realization`s for any TLS 1.3 `QbeUnit` (`0` ISA imports in `Cert.lean`). -/
public structure DualArchRealization (U : QbeUnit) (exports : List Sym) where
  x64Sem : NativeSem
  arm64Sem : NativeSem
  x64 : Realization x64Sem U
  arm64 : Realization arm64Sem U
  x64_arch : x64.image.arch = .x86_64
  arm64_arch : arm64.image.arch = .aarch64
  x64_exports : exports ⊆ x64.exports
  arm64_exports : exports ⊆ arm64.exports

/-- Cross-architecture native TLS 1.3 record-layer round-trip theorem (`x86-64` -> `AArch64` or
same-arch, across all 3 RFC 8446 cipher suites): sealing `(keyIv, content)` with `(seqNum, ctype,
padZeros)` and opening `(keyIv, obsSeal.outs[0]!)` with `seqNum` succeeds with `rc = 1#64` and
recovers exact `(meta16, content, ctype)`. -/
public theorem realization_tls13Record_roundtrip
    {sem₁ sem₂ : NativeSem} (c : Tls13Cipher)
    (R₁ : Realization sem₁ (tls13RecordUnit c)) (R₂ : Realization sem₂ (tls13RecordUnit c))
    (hExp₁ : tls13RecordSealSym c ∈ R₁.exports) (hExp₂ : tls13RecordOpenSym c ∈ R₂.exports)
    {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros : Nat}
    {obsSeal obsOpen : NativeObs}
    (hdomSeal : tls13RecordSealDom c seqNum content.length ctype padZeros #[keyIv, content] = true)
    (hrunSeal : R₁.image.Returns sem₁ (tls13RecordSealSym c)
      (tls13RecordSealAbi c seqNum content.length ctype padZeros) #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom c seqNum (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, obsSeal.outs[0]!] = true)
    (hrunOpen : R₂.image.Returns sem₂ (tls13RecordOpenSym c)
      (tls13RecordOpenAbi c seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧
    obsOpen.outs[0]! = tls13UnpadMetaBytes content.length ctype ++
      tls13PackInnerPlaintext content ctype padZeros ∧
    obsOpen.outs[0]!.take 16 = tls13UnpadMetaBytes content.length ctype ∧
    (obsOpen.outs[0]!.drop 16).take content.length = content := by
  have hexS := of_decide_eq_true (NativeAbi.extra_of_guardDom hdomSeal)
  have hkivL : keyIv.length = c.keyLen + 12 := hexS.2.1
  have hctNz : ctype ≠ 0 := hexS.2.2.2.1
  have hencLe : content.length + 1 + padZeros + 16 ≤ 65535 := hexS.2.2.2.2
  have hpostS := tls13RecordSeal_realized_sound c R₁ hExp₁ seqNum content.length ctype padZeros
    hdomSeal hrunSeal
  have hpostO := tls13RecordOpen_realized_sound c R₂ hExp₂ seqNum
    (5 + (content.length + 1 + padZeros + 16)) hdomOpen hrunOpen
  dsimp only [tls13RecordSealPost] at hpostS
  dsimp only [tls13RecordOpenPost] at hpostO
  have hs0 : (#[keyIv, content] : NativeInputs)[0]! = keyIv := rfl
  have hs1 : (#[keyIv, content] : NativeInputs)[1]! = content := rfl
  have ho0 : (#[keyIv, obsSeal.outs[0]!] : NativeInputs)[0]! = keyIv := rfl
  have ho1 : (#[keyIv, obsSeal.outs[0]!] : NativeInputs)[1]! = obsSeal.outs[0]! := rfl
  rw [hs0, hs1] at hpostS; rw [ho0, ho1] at hpostO
  obtain ⟨hrcS, _, _, houtS⟩ := hpostS
  let keys : Tls13TrafficKeys := ⟨keyIv.take c.keyLen, keyIv.drop c.keyLen⟩
  have hround := tls13RecordOpen_seal_roundtrip c keys seqNum content ctype padZeros hctNz
    (List.length_take_of_le (by omega)) (by rw [List.length_drop, hkivL]; omega) (by omega)
  rw [houtS, hround] at hpostO; dsimp only at hpostO
  obtain ⟨_, _, hrcO, houtO⟩ := hpostO
  rw [show 5 + (content.length + 1 + padZeros + 16) - 21 - 1 - content.length = padZeros by omega]
    at houtO
  have hmetaL : (tls13UnpadMetaBytes content.length ctype).length = 16 :=
    tls13UnpadMetaBytes_length _ _
  refine ⟨hrcS, hrcO, houtO, ?_, ?_⟩
  · rw [houtO, ← hmetaL, List.take_left]
  · rw [houtO, ← hmetaL, List.drop_left]
    dsimp only [tls13PackInnerPlaintext]; rw [List.append_assoc, List.take_left]

/-- Cross-architecture native TLS 1.3 record-layer tamper-rejection & branchless zeroization
theorem across all 3 RFC 8446 cipher suites: flipping any non-zero bitmask in the trailing 16-byte
AEAD tag causes record open to return `rc = 0#64` AND zeroize the entire `16 + innerLen` output
buffer. -/
public theorem realization_tls13Record_tamper_reject
    {sem₁ sem₂ : NativeSem} (c : Tls13Cipher)
    (R₁ : Realization sem₁ (tls13RecordUnit c)) (R₂ : Realization sem₂ (tls13RecordUnit c))
    (hExp₁ : tls13RecordSealSym c ∈ R₁.exports) (hExp₂ : tls13RecordOpenSym c ∈ R₂.exports)
    {keyIv content : List UInt8} {seqNum : UInt64} {ctype : UInt8} {padZeros tagIdx : Nat}
    {mask : UInt8} {obsSeal obsOpen : NativeObs}
    (htag : tagIdx < 16) (hmask : mask ≠ 0)
    (hdomSeal : tls13RecordSealDom c seqNum content.length ctype padZeros #[keyIv, content] = true)
    (hrunSeal : R₁.image.Returns sem₁ (tls13RecordSealSym c)
      (tls13RecordSealAbi c seqNum content.length ctype padZeros) #[keyIv, content] obsSeal)
    (hdomOpen : tls13RecordOpenDom c seqNum (5 + (content.length + 1 + padZeros + 16))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] = true)
    (hrunOpen : R₂.image.Returns sem₂ (tls13RecordOpenSym c)
      (tls13RecordOpenAbi c seqNum (5 + (content.length + 1 + padZeros + 16)))
      #[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 0#64 ∧
    obsOpen.outs[0]! = List.replicate (16 + (content.length + 1 + padZeros)) 0 := by
  have hpostS := tls13RecordSeal_realized_sound c R₁ hExp₁ seqNum content.length ctype padZeros
    hdomSeal hrunSeal
  have hpostO := tls13RecordOpen_realized_sound c R₂ hExp₂ seqNum
    (5 + (content.length + 1 + padZeros + 16)) hdomOpen hrunOpen
  dsimp only [tls13RecordSealPost] at hpostS
  dsimp only [tls13RecordOpenPost] at hpostO
  have hs0 : (#[keyIv, content] : NativeInputs)[0]! = keyIv := rfl
  have hs1 : (#[keyIv, content] : NativeInputs)[1]! = content := rfl
  have ho0 : (#[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] : NativeInputs)[0]! =
      keyIv := rfl
  have ho1 : (#[keyIv, tamperRecordTag obsSeal.outs[0]! tagIdx mask] : NativeInputs)[1]! =
      tamperRecordTag obsSeal.outs[0]! tagIdx mask := rfl
  rw [hs0, hs1] at hpostS; rw [ho0, ho1] at hpostO
  obtain ⟨hrcS, _, _, houtS⟩ := hpostS
  let keys : Tls13TrafficKeys := ⟨keyIv.take c.keyLen, keyIv.drop c.keyLen⟩
  let recBs := tls13RecordSeal c keys seqNum content ctype padZeros
  have hnone := tls13RecordOpen_tamper_tag_reject c keys seqNum content ctype padZeros
    tagIdx mask htag hmask
  rw [houtS, hnone] at hpostO; dsimp only at hpostO
  obtain ⟨_, _, hrcO, hzero⟩ := hpostO
  have hrecL : recBs.length = 5 + (content.length + 1 + padZeros + 16) :=
    tls13RecordSeal_length c keys seqNum content ctype padZeros
  have hhdr : (tamperRecordTag recBs tagIdx mask).take 5 =
      tls13RecordAad ((tamperRecordTag recBs tagIdx mask).length - 5) := by
    dsimp only [tamperRecordTag]
    rw [list_take_set_of_le recBs (n := 5) (pos := recBs.length - 16 + tagIdx) _
        (by rw [hrecL]; omega),
      List.length_set, hrecL,
      show 5 + (content.length + 1 + padZeros + 16) - 5 =
        (tls13PackInnerPlaintext content ctype padZeros).length + 16 by
          rw [tls13PackInnerPlaintext_length]; omega]
    dsimp only [recBs, tls13RecordSeal]
    rw [← tls13RecordAad_length ((tls13PackInnerPlaintext content ctype padZeros).length + 16),
      List.take_left]
  refine ⟨hrcS, hrcO, ?_⟩
  have h := hzero hhdr
  rwa [show 5 + (content.length + 1 + padZeros + 16) - 21 = content.length + 1 + padZeros by
    omega] at h

/-! ## 6. Kernel Axiom Audit (`<= std3`) -/

#assert_std3 tls13UnpadScanCT_eq_unpad
#assert_std3 tls13RecordOpen_seal_roundtrip
#assert_std3 tls13RecordOpen_tamper_tag_reject
#assert_std3 tls13KeySched256Mod_acyclic
#assert_std3 tls13KeySched384Mod_acyclic
#assert_std3 tls13RecordAesMod_acyclic
#assert_std3 tls13RecordAes256Mod_acyclic
#assert_std3 tls13RecordChaChaMod_acyclic
#assert_std3 tls13KeySched256Mod_doitSafe
#assert_std3 tls13KeySched384Mod_doitSafe
#assert_std3 tls13RecordAesMod_doitSafe
#assert_std3 tls13RecordAes256Mod_doitSafe
#assert_std3 tls13RecordChaChaMod_doitSafe
#assert_std3 tls13EncodeHkdfLabel_wp
#assert_std3 tls13MakeNonce_wp
#assert_std3 tls13MakeNonce_isCT
#assert_std3 tls13BuildRecordAad_wp
#assert_std3 tls13BuildRecordAad_isCT
#assert_std3 tls13UnpadInnerCt_wp
#assert_std3 tls13UnpadInnerCt_isCT
#assert_std3 tls13UnpadInnerCt_noninterference
#assert_std3 tls13KeySched256Mod_ok
#assert_std3 tls13KeySched384Mod_ok
#assert_std3 tls13RecordAesMod_ok
#assert_std3 tls13RecordAes256Mod_ok
#assert_std3 tls13RecordChaChaMod_ok
#assert_std3 tls13KeySched256Unit
#assert_std3 tls13KeySched384Unit
#assert_std3 tls13RecordAesUnit
#assert_std3 tls13RecordAes256Unit
#assert_std3 tls13RecordChaChaUnit
#assert_std3 tls13KeySched256_callSpec
#assert_std3 tls13KeySched384_callSpec
#assert_std3 tls13RecordSeal_callSpec
#assert_std3 tls13RecordOpen_callSpec
#assert_std3 tls13KeySched256Proc
#assert_std3 tls13KeySched384Proc
#assert_std3 tls13RecordSealAes128Proc
#assert_std3 tls13RecordOpenAes128Proc
#assert_std3 tls13RecordSealAes256Proc
#assert_std3 tls13RecordOpenAes256Proc
#assert_std3 tls13RecordSealChaCha20Proc
#assert_std3 tls13RecordOpenChaCha20Proc
#assert_std3 tls13KeySched256_realized_sound
#assert_std3 tls13KeySched384_realized_sound
#assert_std3 tls13RecordSeal_realized_sound
#assert_std3 tls13RecordOpen_realized_sound
#assert_std3 realization_tls13Record_roundtrip
#assert_std3 realization_tls13Record_tamper_reject

end LeanQbe.T.Examples.Crypto.Tls13
