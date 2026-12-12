/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.Crypto.AesGcm.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `QbeUnit`, `NativeProc`s, & Dual-Arch `Realization` Certificates (`AesGcm.Cert`)

Zero ISA imports (`0` x86-64 / AArch64 target imports, `<= std3` verified via `#assert_std3`):
1. `aesGcmUnit : QbeUnit`: verified 20-function AES-128-GCM & AES-256-GCM compilation unit
   with `aesGcmExports := ["aes128_gcm_seal", "aes128_gcm_open", "aes256_gcm_seal",
   "aes256_gcm_open"]`.
2. Four parametric `NativeProc` entry points with `QbeCallSpec` proofs:
   - `aes128GcmSealProc (ptLen : Nat)` (`ptLen + 16 + aes128GcmWorkBytes` B scratch,
     `ptLen + 16` B `ct || tag16` output)
   - `aes128GcmOpenProc (ctLen : Nat)` (`ctLen + aes128GcmOpenWorkBytes` B scratch,
     `ctLen` B `plaintext` or zeroized buffer on tag mismatch)
   - `aes256GcmSealProc (ptLen : Nat)` (`ptLen + 16 + aes256GcmWorkBytes` B scratch,
     `ptLen + 16` B `ct || tag16` output)
   - `aes256GcmOpenProc (ctLen : Nat)` (`ctLen + aes256GcmOpenWorkBytes` B scratch,
     `ctLen` B `plaintext` or zeroized buffer on tag mismatch)
3. Arch-parametric `Realization sem aesGcmUnit` lifting (`*_realized_sound`), `DualArchRealization`,
   and lifted cross-architecture AEAD roundtrip & tamper-rejection theorems.
4. Kernel `#assert_std3` audit across functional, constant-time, conjoined, `ModuleOk`,
   `ModuleOkG`, and native certification theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.AesGcm

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.AesBitsliced

/-! ## 1. Verified `QbeUnit` & Exported Symbols -/

/-- Verified 20-function NIST SP 800-38D AES-128-GCM & AES-256-GCM `QbeUnit`. -/
@[expose] public def aesGcmUnit : QbeUnit :=
  ⟨aesGcmMod, aesGcmEnv, aesGcmMod_ok⟩

/-- The four exported C ABI entry symbols of `aesGcmUnit`. -/
@[expose] public def aesGcmExports : List Sym :=
  [ "aes128_gcm_seal"
  , "aes128_gcm_open"
  , "aes256_gcm_seal"
  , "aes256_gcm_open" ]

/-! ## 2. Arena Unpacking & Output Read-Back Helpers -/

private theorem maxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by
  unfold maxNativeArenaBytes
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 40 < 64)

private theorem arenaReadsOuts_prefix_at {m' : Mem 64} {p : BitVec 64}
    {scrInit outBs tailBs : List UInt8} {R : Mem 64 → Prop}
    (hlen : outBs.length + tailBs.length ≤ 2 ^ 64)
    (hm' : (Eq ((outBs ++ tailBs).At p) ⋆ R) m') :
    ArenaReadsOuts m' [(p, scrInit)] #[(0, outBs.length)] #[outBs] := by
  rw [eq_append_At p outBs tailBs hlen] at hm'
  have hmOut : (Eq (outBs.At p) ⋆ (Eq (tailBs.At (p + BitVec.ofNat 64 outBs.length)) ⋆ R)) m' :=
    sep_ac hm'
  exact ArenaReadsOuts.singleton (by
    simpa [List.getD] using loadBytes_sep_At (by omega : outBs.length ≤ 2 ^ 64) hmOut)

private theorem list_sum3_le {xs : List (List UInt8)} (h : 3 ≤ xs.length) :
    (xs[0]'(by omega)).length + (xs[1]'(by omega)).length + (xs[2]'(by omega)).length ≤
      (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _⟩⟩⟩ <;> simp at h ⊢
  omega

private theorem gcmOpen_out_length (is256 : Bool) (keyIv aad ctTag : List UInt8)
    {ctLen : Nat} (hct : ctTag.length = ctLen + 16) :
    let keyBytes := if is256 then 32 else 16
    let opened := if is256 then
        aes256GcmOpen (keyIv.take 32) (keyIv.drop 32) aad (ctTag.take ctLen) (ctTag.drop ctLen)
      else aes128GcmOpen (keyIv.take keyBytes) (keyIv.drop keyBytes) aad
        (ctTag.take ctLen) (ctTag.drop ctLen)
    (opened.getD (List.replicate ctLen 0)).length = ctLen := by
  have htk : (ctTag.take ctLen).length = ctLen := List.length_take_of_le (by omega)
  dsimp only; cases is256
  · by_cases h : ctTag.drop ctLen =
        gcmTagWithRks (expandKey128 (AesBlock.ofBytes (keyIv.take 16)))
          (keyIv.drop 16) aad (ctTag.take ctLen) <;>
      simp [aes128GcmOpen, h, gctrWithRks_length, htk]
  · by_cases h : ctTag.drop ctLen =
        gcmTagWithRks (expandKey256 ⟨AesBlock.ofBytes ((keyIv.take 32).take 16),
          AesBlock.ofBytes ((keyIv.take 32).drop 16)⟩) (keyIv.drop 32) aad (ctTag.take ctLen) <;>
      simp [aes256GcmOpen, h, gctrWithRks_length, htk]

/-! ## 3. Shared Parameterized Seal & Open `NativeAbi` / `QbeCallSpec` -/

/-- Parameterized `NativeAbi` for `aes128_gcm_seal` (`false`) & `aes256_gcm_seal` (`true`). -/
@[expose] public def aesGcmSealAbi (is256 : Bool) (ptLen : Nat) : NativeAbi :=
  let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .ptr 1, .len 1, .ptr 2, .len 2]
    #[ptLen + 16 + workBytes]
    #[(0, ptLen + 16)]

/-- Parameterized `NativeDom` for `aes128_gcm_seal` & `aes256_gcm_seal`. -/
@[expose] public def aesGcmSealDom (is256 : Bool) (ptLen : Nat) : NativeDom :=
  let keyBytes := if is256 then 32 else 16
  (aesGcmSealAbi is256 ptLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (aesGcmSealAbi is256 ptLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      ins[0]!.length = keyBytes + 12 ∧ ins[1]!.length ≤ gcmMaxAadBytes ∧
      ins[2]!.length = ptLen ∧ ptLen ≤ gcmMaxPtBytes)

/-- Parameterized `NativePost` for `aes128_gcm_seal` & `aes256_gcm_seal`. -/
@[expose] public def aesGcmSealPost (is256 : Bool) (ptLen : Nat) : NativePost :=
  fun ins obs =>
    obs.rc = 1#64 ∧
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = ptLen + 16 ∧
    obs.outs[0]! =
      if is256 then aes256GcmSealBytes (ins[0]!.take 32) (ins[0]!.drop 32) ins[1]! ins[2]!
      else aes128GcmSealBytes (ins[0]!.take 16) (ins[0]!.drop 16) ins[1]! ins[2]!

/-- Parameterized `NativeAbi` for `aes128_gcm_open` (`false`) & `aes256_gcm_open` (`true`). -/
@[expose] public def aesGcmOpenAbi (is256 : Bool) (ctLen : Nat) : NativeAbi :=
  let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .ptr 1, .len 1, .ptr 2, .len 2]
    #[ctLen + openWorkBytes]
    #[(0, ctLen)]

/-- Parameterized `NativeDom` for `aes128_gcm_open` & `aes256_gcm_open`. -/
@[expose] public def aesGcmOpenDom (is256 : Bool) (ctLen : Nat) : NativeDom :=
  let keyBytes := if is256 then 32 else 16
  (aesGcmOpenAbi is256 ctLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (aesGcmOpenAbi is256 ctLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      ins[0]!.length = keyBytes + 12 ∧ ins[1]!.length ≤ gcmMaxAadBytes ∧
      ins[2]!.length = ctLen + 16 ∧ ctLen ≤ gcmMaxPtBytes)

/-- Parameterized `NativePost` for `aes128_gcm_open` & `aes256_gcm_open`. -/
@[expose] public def aesGcmOpenPost (is256 : Bool) (ctLen : Nat) : NativePost :=
  fun ins obs =>
    let opened := if is256 then
        aes256GcmOpen (ins[0]!.take 32) (ins[0]!.drop 32) ins[1]!
          (ins[2]!.take ctLen) (ins[2]!.drop ctLen)
      else aes128GcmOpen (ins[0]!.take 16) (ins[0]!.drop 16) ins[1]!
          (ins[2]!.take ctLen) (ins[2]!.drop ctLen)
    obs.rc = (if opened.isSome then 1#64 else 0#64) ∧
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = ctLen ∧
    obs.outs[0]! = opened.getD (List.replicate ctLen 0)

private theorem aesGcmSeal_callSpec_aux (is256 : Bool) (ptLen : Nat) :
    QbeCallSpec aesGcmUnit (if is256 then "aes256_gcm_seal" else "aes128_gcm_seal")
      (aesGcmSealAbi is256 ptLen) (aesGcmSealDom is256 ptLen) (aesGcmSealPost is256 ptLen) := by
  let fnSym := if is256 then "aes256_gcm_seal" else "aes128_gcm_seal"
  let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
  let keyBytes := if is256 then 32 else 16
  refine ⟨aesGcmSealBody is256,
    by cases is256 <;> simp [aesGcmUnit, aesGcmMod, aesGcmFns, aes128GcmSealFn, aes256GcmSealFn,
      aes128GcmSealBody, aes256GcmSealBody, nativeSig, aesGcmSealAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, aesGcmSealAbi,
      NativeAbi.ofArgs],
    fun ins hdom => ?_, ?_⟩
  · dsimp only [aesGcmSealDom] at hdom
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    dsimp only [aesGcmSealDom] at hdom
    have hmaxLt := maxArena_lt_pow64
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum :
        (ins.toList.map List.length).sum + (ptLen + 16 + workBytes) ≤ maxNativeArenaBytes := by
      simpa [aesGcmSealAbi, NativeAbi.ofArgs, workBytes] using hex.1
    have hkivEq : ins[0]!.length = keyBytes + 12 := hex.2.1
    have haadMax : ins[1]!.length ≤ gcmMaxAadBytes := hex.2.2.1
    have hptEq : ins[2]!.length = ptLen := hex.2.2.2.1
    have hptMax : ptLen ≤ gcmMaxPtBytes := hex.2.2.2.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, aesGcmSealAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩
    rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin3 : 3 ≤ inBufs.length := by omega
    have hscr1 : scrBufs.length = 1 := by simpa [aesGcmSealAbi, NativeAbi.ofArgs] using hscrLen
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
        have hb0Len : b0.length = keyBytes + 12 := by rwa [hi0] at hkivEq
        have hb1Max : b1.length ≤ gcmMaxAadBytes := by rwa [hi1] at haadMax
        have hb2Len : b2.length = ptLen := by rwa [hi2] at hptEq
        have hws0 : ws0 = List.replicate (ptLen + 16 + workBytes) 0 := by
          simpa [aesGcmSealAbi, NativeAbi.ofArgs, workBytes] using
            hscrEq 0 (by simp [aesGcmSealAbi, NativeAbi.ofArgs])
        have hm' : (Eq (ws0.At ps) ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
        simp only [aesGcmUnit, nativeArgs, evalNativeArg, aesGcmSealAbi, NativeAbi.ofArgs,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hwp : Func.wp aesGcmEnv (aesGcmSealBody is256)
            (ps, p0, p1, BitVec.ofNat 64 b1.length, p2, BitVec.ofNat 64 b2.length, ()) m
            (fun rets m' => ∃ outs, ArenaReadsOuts m' [(ps, ws0)] #[(0, ptLen + 16)] outs ∧
              aesGcmSealPost is256 ptLen ins ⟨rets.1, outs⟩) (fun _ _ _ _ => False) := by
          let res := if is256 then aes256GcmSealBytes (b0.take 32) (b0.drop 32) b1 b2
            else aes128GcmSealBytes (b0.take 16) (b0.drop 16) b1 b2
          have hSpec : aesGcmSealSpec is256
              (ps, p0, p1, BitVec.ofNat 64 b1.length, p2, BitVec.ofNat 64 b2.length, ()) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' [(ps, ws0)] #[(0, ptLen + 16)] outs ∧
                aesGcmSealPost is256 ptLen ins ⟨rets.1, outs⟩) (fun _ _ _ _ => False) := by
            refine Or.inr ⟨ws0, b0, b1, b2, arenaMem inRest,
              by rw [hws0, List.length_replicate, hb2Len], hb0Len,
              hb1Max, by rwa [hb2Len], rfl, rfl, hm', fun m' hmOut => ?_⟩
            have hresL : res.length = ptLen + 16 := by
              cases is256
              · obtain ⟨h1, h2⟩ := aes128GcmSeal_lengths (b0.take 16) (b0.drop 16) b1 b2
                simp only [res, Bool.false_eq_true, ite_false, aes128GcmSealBytes,
                  List.length_append]
                rw [h1, h2, hb2Len]
              · obtain ⟨h1, h2⟩ := aes256GcmSeal_lengths (b0.take 32) (b0.drop 32) b1 b2
                simp only [res, ite_true, aes256GcmSealBytes, List.length_append]
                rw [h1, h2, hb2Len]
            have htotLe : res.length + (List.replicate workBytes (0 : UInt8)).length ≤ 2 ^ 64 := by
              rw [hresL, List.length_replicate]
              have := list_sum3_le (xs := ins.toList) (by simpa using hins3)
              omega
            have hmOut' : (Eq ((res ++ List.replicate workBytes 0).At ps) ⋆
                (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m' :=
              sep_ac hmOut
            have hro := arenaReadsOuts_prefix_at (scrInit := ws0) htotLe hmOut'
            rw [hresL] at hro
            refine ⟨#[res], hro, rfl, rfl, hresL, ?_⟩
            rw [hi0, hi1, hi2]; cases is256 <;> rfl
          cases is256
          · exact aes128GcmSealFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
              (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ hSpec
          · exact aes256GcmSealFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
              (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ hSpec
        cases is256 <;> exact hwp
      · simp at hscr1

private theorem aesGcmOpen_callSpec_aux (is256 : Bool) (ctLen : Nat) :
    QbeCallSpec aesGcmUnit (if is256 then "aes256_gcm_open" else "aes128_gcm_open")
      (aesGcmOpenAbi is256 ctLen) (aesGcmOpenDom is256 ctLen) (aesGcmOpenPost is256 ctLen) := by
  let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  let keyBytes := if is256 then 32 else 16
  refine ⟨aesGcmOpenBody is256,
    by cases is256 <;> simp [aesGcmUnit, aesGcmMod, aesGcmFns, aes128GcmOpenFn, aes256GcmOpenFn,
      aes128GcmOpenBody, aes256GcmOpenBody, nativeSig, aesGcmOpenAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, aesGcmOpenAbi,
      NativeAbi.ofArgs],
    fun ins hdom => ?_, ?_⟩
  · dsimp only [aesGcmOpenDom] at hdom
    have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    dsimp only [aesGcmOpenDom] at hdom
    have hmaxLt := maxArena_lt_pow64
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum :
        (ins.toList.map List.length).sum + (ctLen + openWorkBytes) ≤ maxNativeArenaBytes := by
      simpa [aesGcmOpenAbi, NativeAbi.ofArgs, openWorkBytes] using hex.1
    have hkivEq : ins[0]!.length = keyBytes + 12 := hex.2.1
    have haadMax : ins[1]!.length ≤ gcmMaxAadBytes := hex.2.2.1
    have hctTagEq : ins[2]!.length = ctLen + 16 := hex.2.2.2.1
    have hctMax : ctLen ≤ gcmMaxPtBytes := hex.2.2.2.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, aesGcmOpenAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩
    rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin3 : 3 ≤ inBufs.length := by omega
    have hscr1 : scrBufs.length = 1 := by simpa [aesGcmOpenAbi, NativeAbi.ofArgs] using hscrLen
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
        have hb0Len : b0.length = keyBytes + 12 := by rwa [hi0] at hkivEq
        have hb1Max : b1.length ≤ gcmMaxAadBytes := by rwa [hi1] at haadMax
        have hb2Len : b2.length = ctLen + 16 := by rwa [hi2] at hctTagEq
        have hws0 : ws0 = List.replicate (ctLen + openWorkBytes) 0 := by
          simpa [aesGcmOpenAbi, NativeAbi.ofArgs, openWorkBytes] using
            hscrEq 0 (by simp [aesGcmOpenAbi, NativeAbi.ofArgs])
        have hm' : (Eq (ws0.At ps) ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
        simp only [aesGcmUnit, nativeArgs, evalNativeArg, aesGcmOpenAbi, NativeAbi.ofArgs,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hwp : Func.wp aesGcmEnv (aesGcmOpenBody is256)
            (ps, p0, p1, BitVec.ofNat 64 b1.length, p2, BitVec.ofNat 64 b2.length, ()) m
            (fun rets m' => ∃ outs, ArenaReadsOuts m' [(ps, ws0)] #[(0, ctLen)] outs ∧
              aesGcmOpenPost is256 ctLen ins ⟨rets.1, outs⟩) (fun _ _ _ _ => False) := by
          let opened := if is256 then aes256GcmOpen (b0.take 32) (b0.drop 32) b1
              (b2.take ctLen) (b2.drop ctLen)
            else aes128GcmOpen (b0.take 16) (b0.drop 16) b1 (b2.take ctLen) (b2.drop ctLen)
          let ptOut := opened.getD (List.replicate ctLen 0)
          have hSpec : aesGcmOpenSpec is256
              (ps, p0, p1, BitVec.ofNat 64 b1.length, p2, BitVec.ofNat 64 b2.length, ()) m
              (fun rets m' => ∃ outs, ArenaReadsOuts m' [(ps, ws0)] #[(0, ctLen)] outs ∧
                aesGcmOpenPost is256 ctLen ins ⟨rets.1, outs⟩) (fun _ _ _ _ => False) := by
            refine Or.inr ⟨ws0, b0, b1, b2, ctLen, arenaMem inRest, hb2Len,
              by rw [hws0, List.length_replicate], hb0Len,
              hb1Max, hctMax, rfl, by rw [hb2Len], hm', fun m' hmOut => ?_⟩
            have hptOutL : ptOut.length = ctLen := by
              have h := gcmOpen_out_length is256 b0 b1 b2 hb2Len
              cases is256 <;> simpa [ptOut, opened, keyBytes] using h
            have htotLe :
                ptOut.length + (List.replicate openWorkBytes (0 : UInt8)).length ≤ 2 ^ 64 := by
              rw [hptOutL, List.length_replicate]
              have := list_sum3_le (xs := ins.toList) (by simpa using hins3)
              omega
            have hmOut' : (Eq ((ptOut ++ List.replicate openWorkBytes 0).At ps) ⋆
                (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m' :=
              sep_ac hmOut
            have hro := arenaReadsOuts_prefix_at (scrInit := ws0) htotLe hmOut'
            rw [hptOutL] at hro
            refine ⟨#[ptOut], hro, ?_⟩
            dsimp only [aesGcmOpenPost]
            rw [hi0, hi1, hi2]
            refine ⟨?_, rfl, hptOutL, ?_⟩ <;> cases is256 <;> rfl
          cases is256
          · exact aes128GcmOpenFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
              (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
              (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ hSpec
          · exact aes256GcmOpenFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
              (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
              (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ hSpec
        cases is256 <;> exact hwp
      · simp at hscr1

/-! ## 4. Four Exported `NativeAbi`, `NativeDom`, `NativePost`, `QbeCallSpec`, & `NativeProc`s -/

public abbrev aes128GcmSealAbi (ptLen : Nat) : NativeAbi := aesGcmSealAbi false ptLen
public abbrev aes128GcmSealDom (ptLen : Nat) : NativeDom := aesGcmSealDom false ptLen
public abbrev aes128GcmSealPost (ptLen : Nat) : NativePost := aesGcmSealPost false ptLen

public theorem aes128GcmSeal_callSpec (ptLen : Nat) :
    QbeCallSpec aesGcmUnit "aes128_gcm_seal" (aes128GcmSealAbi ptLen)
      (aes128GcmSealDom ptLen) (aes128GcmSealPost ptLen) :=
  aesGcmSeal_callSpec_aux false ptLen

@[expose] public def aes128GcmSealProc (ptLen : Nat) : NativeProc where
  unit := aesGcmUnit
  fn := "aes128_gcm_seal"
  abi := aes128GcmSealAbi ptLen
  dom := aes128GcmSealDom ptLen
  post := aes128GcmSealPost ptLen
  spec := aes128GcmSeal_callSpec ptLen

public abbrev aes128GcmOpenAbi (ctLen : Nat) : NativeAbi := aesGcmOpenAbi false ctLen
public abbrev aes128GcmOpenDom (ctLen : Nat) : NativeDom := aesGcmOpenDom false ctLen
public abbrev aes128GcmOpenPost (ctLen : Nat) : NativePost := aesGcmOpenPost false ctLen

public theorem aes128GcmOpen_callSpec (ctLen : Nat) :
    QbeCallSpec aesGcmUnit "aes128_gcm_open" (aes128GcmOpenAbi ctLen)
      (aes128GcmOpenDom ctLen) (aes128GcmOpenPost ctLen) :=
  aesGcmOpen_callSpec_aux false ctLen

@[expose] public def aes128GcmOpenProc (ctLen : Nat) : NativeProc where
  unit := aesGcmUnit
  fn := "aes128_gcm_open"
  abi := aes128GcmOpenAbi ctLen
  dom := aes128GcmOpenDom ctLen
  post := aes128GcmOpenPost ctLen
  spec := aes128GcmOpen_callSpec ctLen

public abbrev aes256GcmSealAbi (ptLen : Nat) : NativeAbi := aesGcmSealAbi true ptLen
public abbrev aes256GcmSealDom (ptLen : Nat) : NativeDom := aesGcmSealDom true ptLen
public abbrev aes256GcmSealPost (ptLen : Nat) : NativePost := aesGcmSealPost true ptLen

public theorem aes256GcmSeal_callSpec (ptLen : Nat) :
    QbeCallSpec aesGcmUnit "aes256_gcm_seal" (aes256GcmSealAbi ptLen)
      (aes256GcmSealDom ptLen) (aes256GcmSealPost ptLen) :=
  aesGcmSeal_callSpec_aux true ptLen

@[expose] public def aes256GcmSealProc (ptLen : Nat) : NativeProc where
  unit := aesGcmUnit
  fn := "aes256_gcm_seal"
  abi := aes256GcmSealAbi ptLen
  dom := aes256GcmSealDom ptLen
  post := aes256GcmSealPost ptLen
  spec := aes256GcmSeal_callSpec ptLen

public abbrev aes256GcmOpenAbi (ctLen : Nat) : NativeAbi := aesGcmOpenAbi true ctLen
public abbrev aes256GcmOpenDom (ctLen : Nat) : NativeDom := aesGcmOpenDom true ctLen
public abbrev aes256GcmOpenPost (ctLen : Nat) : NativePost := aesGcmOpenPost true ctLen

public theorem aes256GcmOpen_callSpec (ctLen : Nat) :
    QbeCallSpec aesGcmUnit "aes256_gcm_open" (aes256GcmOpenAbi ctLen)
      (aes256GcmOpenDom ctLen) (aes256GcmOpenPost ctLen) :=
  aesGcmOpen_callSpec_aux true ctLen

@[expose] public def aes256GcmOpenProc (ctLen : Nat) : NativeProc where
  unit := aesGcmUnit
  fn := "aes256_gcm_open"
  abi := aes256GcmOpenAbi ctLen
  dom := aes256GcmOpenDom ctLen
  post := aes256GcmOpenPost ctLen
  spec := aes256GcmOpen_callSpec ctLen

/-! ## 5. Parametric `Realization`, Dual-Arch Bundle, & Native AEAD Soundness -/

/-- Any `Realization sem aesGcmUnit` exporting `"aes128_gcm_seal"` satisfies `CodeImage.Spec`. -/
public theorem aes128GcmSeal_realized_sound {sem : NativeSem} (R : Realization sem aesGcmUnit)
    (hExp : "aes128_gcm_seal" ∈ R.exports) (ptLen : Nat) :
    R.image.Spec sem (aes128GcmSealDom ptLen) "aes128_gcm_seal"
      (aes128GcmSealAbi ptLen) (aes128GcmSealPost ptLen) :=
  R.lift hExp (aes128GcmSeal_callSpec ptLen)

/-- Any `Realization sem aesGcmUnit` exporting `"aes128_gcm_open"` satisfies `CodeImage.Spec`. -/
public theorem aes128GcmOpen_realized_sound {sem : NativeSem} (R : Realization sem aesGcmUnit)
    (hExp : "aes128_gcm_open" ∈ R.exports) (ctLen : Nat) :
    R.image.Spec sem (aes128GcmOpenDom ctLen) "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) (aes128GcmOpenPost ctLen) :=
  R.lift hExp (aes128GcmOpen_callSpec ctLen)

/-- Any `Realization sem aesGcmUnit` exporting `"aes256_gcm_seal"` satisfies `CodeImage.Spec`. -/
public theorem aes256GcmSeal_realized_sound {sem : NativeSem} (R : Realization sem aesGcmUnit)
    (hExp : "aes256_gcm_seal" ∈ R.exports) (ptLen : Nat) :
    R.image.Spec sem (aes256GcmSealDom ptLen) "aes256_gcm_seal"
      (aes256GcmSealAbi ptLen) (aes256GcmSealPost ptLen) :=
  R.lift hExp (aes256GcmSeal_callSpec ptLen)

/-- Any `Realization sem aesGcmUnit` exporting `"aes256_gcm_open"` satisfies `CodeImage.Spec`. -/
public theorem aes256GcmOpen_realized_sound {sem : NativeSem} (R : Realization sem aesGcmUnit)
    (hExp : "aes256_gcm_open" ∈ R.exports) (ctLen : Nat) :
    R.image.Spec sem (aes256GcmOpenDom ctLen) "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) (aes256GcmOpenPost ctLen) :=
  R.lift hExp (aes256GcmOpen_callSpec ctLen)

/-- Dual-architecture host-free realization bundle packaging closed x86-64 and AArch64
`Realization`s of `aesGcmUnit` (`0` ISA imports in `Cert.lean`). -/
public structure DualArchRealization (U : QbeUnit) where
  x64Sem : NativeSem
  arm64Sem : NativeSem
  x64 : Realization x64Sem U
  arm64 : Realization arm64Sem U
  x64_arch : x64.image.arch = .x86_64
  arm64_arch : arm64.image.arch = .aarch64
  x64_exports : aesGcmExports ⊆ x64.exports
  arm64_exports : aesGcmExports ⊆ arm64.exports

public theorem DualArchRealization.aes128GcmSeal_specs (R : DualArchRealization aesGcmUnit)
    (ptLen : Nat) :
    R.x64.image.Spec R.x64Sem (aes128GcmSealDom ptLen) "aes128_gcm_seal"
      (aes128GcmSealAbi ptLen) (aes128GcmSealPost ptLen) ∧
    R.arm64.image.Spec R.arm64Sem (aes128GcmSealDom ptLen) "aes128_gcm_seal"
      (aes128GcmSealAbi ptLen) (aes128GcmSealPost ptLen) :=
  ⟨aes128GcmSeal_realized_sound R.x64 (R.x64_exports (by simp [aesGcmExports])) ptLen,
   aes128GcmSeal_realized_sound R.arm64 (R.arm64_exports (by simp [aesGcmExports])) ptLen⟩

public theorem DualArchRealization.aes128GcmOpen_specs (R : DualArchRealization aesGcmUnit)
    (ctLen : Nat) :
    R.x64.image.Spec R.x64Sem (aes128GcmOpenDom ctLen) "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) (aes128GcmOpenPost ctLen) ∧
    R.arm64.image.Spec R.arm64Sem (aes128GcmOpenDom ctLen) "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) (aes128GcmOpenPost ctLen) :=
  ⟨aes128GcmOpen_realized_sound R.x64 (R.x64_exports (by simp [aesGcmExports])) ctLen,
   aes128GcmOpen_realized_sound R.arm64 (R.arm64_exports (by simp [aesGcmExports])) ctLen⟩

public theorem DualArchRealization.aes256GcmSeal_specs (R : DualArchRealization aesGcmUnit)
    (ptLen : Nat) :
    R.x64.image.Spec R.x64Sem (aes256GcmSealDom ptLen) "aes256_gcm_seal"
      (aes256GcmSealAbi ptLen) (aes256GcmSealPost ptLen) ∧
    R.arm64.image.Spec R.arm64Sem (aes256GcmSealDom ptLen) "aes256_gcm_seal"
      (aes256GcmSealAbi ptLen) (aes256GcmSealPost ptLen) :=
  ⟨aes256GcmSeal_realized_sound R.x64 (R.x64_exports (by simp [aesGcmExports])) ptLen,
   aes256GcmSeal_realized_sound R.arm64 (R.arm64_exports (by simp [aesGcmExports])) ptLen⟩

public theorem DualArchRealization.aes256GcmOpen_specs (R : DualArchRealization aesGcmUnit)
    (ctLen : Nat) :
    R.x64.image.Spec R.x64Sem (aes256GcmOpenDom ctLen) "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) (aes256GcmOpenPost ctLen) ∧
    R.arm64.image.Spec R.arm64Sem (aes256GcmOpenDom ctLen) "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) (aes256GcmOpenPost ctLen) :=
  ⟨aes256GcmOpen_realized_sound R.x64 (R.x64_exports (by simp [aesGcmExports])) ctLen,
   aes256GcmOpen_realized_sound R.arm64 (R.arm64_exports (by simp [aesGcmExports])) ctLen⟩

/-- Cross-architecture native AES-128-GCM roundtrip theorem (`x86-64` -> `AArch64` or same-arch):
sealing `(keyIv28, aad, pt)` and opening `(keyIv28, aad, obsSeal.outs[0]!)` succeeds with
`rc = 1#64` and recovers `pt` verbatim. -/
public theorem realization_aes128Gcm_roundtrip
    {sem₁ sem₂ : NativeSem} (R₁ : Realization sem₁ aesGcmUnit) (R₂ : Realization sem₂ aesGcmUnit)
    (hExp₁ : "aes128_gcm_seal" ∈ R₁.exports) (hExp₂ : "aes128_gcm_open" ∈ R₂.exports)
    {keyIv28 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aes128GcmSealDom pt.length #[keyIv28, aad, pt] = true)
    (hrunSeal : R₁.image.Returns sem₁ "aes128_gcm_seal"
      (aes128GcmSealAbi pt.length) #[keyIv28, aad, pt] obsSeal)
    (hdomOpen : aes128GcmOpenDom pt.length #[keyIv28, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : R₂.image.Returns sem₂ "aes128_gcm_open"
      (aes128GcmOpenAbi pt.length) #[keyIv28, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt := by
  have hpostS := NativeProc.post_of_returns (R₁.returns (P := aes128GcmSealProc pt.length)
    hExp₁ hdomSeal hrunSeal)
  have hpostO := NativeProc.post_of_returns (R₂.returns (P := aes128GcmOpenProc pt.length)
    hExp₂ hdomOpen hrunOpen)
  simp only [aes128GcmSealProc, aes128GcmSealPost, aesGcmSealPost, Bool.false_eq_true,
    ite_false] at hpostS
  simp only [aes128GcmOpenProc, aes128GcmOpenPost, aesGcmOpenPost, Bool.false_eq_true,
    ite_false] at hpostO
  obtain ⟨hrcS, _, _, houtS⟩ := hpostS
  let sealRes := aes128GcmSeal (keyIv28.take 16) (keyIv28.drop 16) aad pt
  have hctL : sealRes.1.length = pt.length := (aes128GcmSeal_lengths _ _ _ _).1
  have htk : (sealRes.1 ++ sealRes.2).take pt.length = sealRes.1 := by
    rw [← hctL, List.take_left]
  have hdp : (sealRes.1 ++ sealRes.2).drop pt.length = sealRes.2 := by
    rw [← hctL, List.drop_left]
  have hround := aes128Gcm_open_seal_roundtrip (keyIv28.take 16) (keyIv28.drop 16) aad pt
  rw [show (#[keyIv28, aad, pt] : NativeInputs)[0]! = keyIv28 from rfl,
    show (#[keyIv28, aad, pt] : NativeInputs)[1]! = aad from rfl,
    show (#[keyIv28, aad, pt] : NativeInputs)[2]! = pt from rfl] at houtS
  dsimp only [aes128GcmSealBytes] at houtS
  rw [show (#[keyIv28, aad, obsSeal.outs[0]!] : NativeInputs)[0]! = keyIv28 from rfl,
    show (#[keyIv28, aad, obsSeal.outs[0]!] : NativeInputs)[1]! = aad from rfl,
    show (#[keyIv28, aad, obsSeal.outs[0]!] : NativeInputs)[2]! = obsSeal.outs[0]! from rfl,
    houtS, htk, hdp, hround] at hpostO
  exact ⟨hrcS, hpostO.1, hpostO.2.2.2⟩

/-- Cross-architecture native AES-256-GCM roundtrip theorem (`x86-64` -> `AArch64` or same-arch):
sealing `(keyIv44, aad, pt)` and opening `(keyIv44, aad, obsSeal.outs[0]!)` succeeds with
`rc = 1#64` and recovers `pt` verbatim. -/
public theorem realization_aes256Gcm_roundtrip
    {sem₁ sem₂ : NativeSem} (R₁ : Realization sem₁ aesGcmUnit) (R₂ : Realization sem₂ aesGcmUnit)
    (hExp₁ : "aes256_gcm_seal" ∈ R₁.exports) (hExp₂ : "aes256_gcm_open" ∈ R₂.exports)
    {keyIv44 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aes256GcmSealDom pt.length #[keyIv44, aad, pt] = true)
    (hrunSeal : R₁.image.Returns sem₁ "aes256_gcm_seal"
      (aes256GcmSealAbi pt.length) #[keyIv44, aad, pt] obsSeal)
    (hdomOpen : aes256GcmOpenDom pt.length #[keyIv44, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : R₂.image.Returns sem₂ "aes256_gcm_open"
      (aes256GcmOpenAbi pt.length) #[keyIv44, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt := by
  have hpostS := NativeProc.post_of_returns (R₁.returns (P := aes256GcmSealProc pt.length)
    hExp₁ hdomSeal hrunSeal)
  have hpostO := NativeProc.post_of_returns (R₂.returns (P := aes256GcmOpenProc pt.length)
    hExp₂ hdomOpen hrunOpen)
  simp only [aes256GcmSealProc, aes256GcmSealPost, aesGcmSealPost, ite_true] at hpostS
  simp only [aes256GcmOpenProc, aes256GcmOpenPost, aesGcmOpenPost, ite_true] at hpostO
  obtain ⟨hrcS, _, _, houtS⟩ := hpostS
  let sealRes := aes256GcmSeal (keyIv44.take 32) (keyIv44.drop 32) aad pt
  have hctL : sealRes.1.length = pt.length := (aes256GcmSeal_lengths _ _ _ _).1
  have htk : (sealRes.1 ++ sealRes.2).take pt.length = sealRes.1 := by
    rw [← hctL, List.take_left]
  have hdp : (sealRes.1 ++ sealRes.2).drop pt.length = sealRes.2 := by
    rw [← hctL, List.drop_left]
  have hround := aes256Gcm_open_seal_roundtrip (keyIv44.take 32) (keyIv44.drop 32) aad pt
  rw [show (#[keyIv44, aad, pt] : NativeInputs)[0]! = keyIv44 from rfl,
    show (#[keyIv44, aad, pt] : NativeInputs)[1]! = aad from rfl,
    show (#[keyIv44, aad, pt] : NativeInputs)[2]! = pt from rfl] at houtS
  dsimp only [aes256GcmSealBytes] at houtS
  rw [show (#[keyIv44, aad, obsSeal.outs[0]!] : NativeInputs)[0]! = keyIv44 from rfl,
    show (#[keyIv44, aad, obsSeal.outs[0]!] : NativeInputs)[1]! = aad from rfl,
    show (#[keyIv44, aad, obsSeal.outs[0]!] : NativeInputs)[2]! = obsSeal.outs[0]! from rfl,
    houtS, htk, hdp, hround] at hpostO
  exact ⟨hrcS, hpostO.1, hpostO.2.2.2⟩

/-- Native tamper-rejection & output-zeroization theorem for `aes128_gcm_open`. -/
public theorem realization_aes128Gcm_tamper_reject
    {sem : NativeSem} (R : Realization sem aesGcmUnit)
    (hExp : "aes128_gcm_open" ∈ R.exports)
    {keyIv28 aad ctTag : List UInt8} {ctLen : Nat} {obsOpen : NativeObs}
    (hdomOpen : aes128GcmOpenDom ctLen #[keyIv28, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      gcmTagWithRks (expandKey128 (AesBlock.ofBytes (keyIv28.take 16))) (keyIv28.drop 16)
        aad (ctTag.take ctLen))
    (hrunOpen : R.image.Returns sem "aes128_gcm_open"
      (aes128GcmOpenAbi ctLen) #[keyIv28, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 := by
  have hpostO := NativeProc.post_of_returns (R.returns (P := aes128GcmOpenProc ctLen)
    hExp hdomOpen hrunOpen)
  dsimp only [aes128GcmOpenProc, aes128GcmOpenPost, aesGcmOpenPost] at hpostO
  have hnone := aes128Gcm_open_tamper_reject (keyIv28.take 16) (keyIv28.drop 16) aad
    (ctTag.take ctLen) (ctTag.drop ctLen) htamper
  simp only [show (#[keyIv28, aad, ctTag] : NativeInputs)[0]! = keyIv28 from rfl,
    show (#[keyIv28, aad, ctTag] : NativeInputs)[1]! = aad from rfl,
    show (#[keyIv28, aad, ctTag] : NativeInputs)[2]! = ctTag from rfl] at hpostO
  rw [hnone] at hpostO
  exact ⟨hpostO.1, hpostO.2.2.2⟩

/-- Native tamper-rejection & output-zeroization theorem for `aes256_gcm_open`. -/
public theorem realization_aes256Gcm_tamper_reject
    {sem : NativeSem} (R : Realization sem aesGcmUnit)
    (hExp : "aes256_gcm_open" ∈ R.exports)
    {keyIv44 aad ctTag : List UInt8} {ctLen : Nat} {obsOpen : NativeObs}
    (hdomOpen : aes256GcmOpenDom ctLen #[keyIv44, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      gcmTagWithRks (expandKey256 ⟨AesBlock.ofBytes ((keyIv44.take 32).take 16),
        AesBlock.ofBytes ((keyIv44.take 32).drop 16)⟩) (keyIv44.drop 32) aad (ctTag.take ctLen))
    (hrunOpen : R.image.Returns sem "aes256_gcm_open"
      (aes256GcmOpenAbi ctLen) #[keyIv44, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 := by
  have hpostO := NativeProc.post_of_returns (R.returns (P := aes256GcmOpenProc ctLen)
    hExp hdomOpen hrunOpen)
  dsimp only [aes256GcmOpenProc, aes256GcmOpenPost, aesGcmOpenPost] at hpostO
  have hnone := aes256Gcm_open_tamper_reject (keyIv44.take 32) (keyIv44.drop 32) aad
    (ctTag.take ctLen) (ctTag.drop ctLen) htamper
  simp only [show (#[keyIv44, aad, ctTag] : NativeInputs)[0]! = keyIv44 from rfl,
    show (#[keyIv44, aad, ctTag] : NativeInputs)[1]! = aad from rfl,
    show (#[keyIv44, aad, ctTag] : NativeInputs)[2]! = ctTag from rfl] at hpostO
  rw [hnone] at hpostO
  exact ⟨hpostO.1, hpostO.2.2.2⟩

/-! ## 6. Kernel Axiom Audit (`<= std3`) -/

#assert_std3 aes128Gcm_open_seal_roundtrip
#assert_std3 aes256Gcm_open_seal_roundtrip
#assert_std3 aes128Gcm_open_tamper_reject
#assert_std3 aes256Gcm_open_tamper_reject
#assert_std3 aesGcmMod_acyclic
#assert_std3 aesGcmMod_doitSafe
#assert_std3 aesGcmMod_ok
#assert_std3 aesGcmMod_ct_ok
#assert_std3 gcmCtEq16Fn_wf
#assert_std3 gcmMemzeroFn_wf
#assert_std3 gcmCtMaskBytesFn_wf
#assert_std3 gcmGhashStepFn_wf
#assert_std3 gcmGhashFeedFn_wf
#assert_std3 gcmGctrCoreFn_wf
#assert_std3 gcmTagCoreFn_wf
#assert_std3 aes128GcmSealFn_wf
#assert_std3 aes128GcmOpenFn_wf
#assert_std3 aes256GcmSealFn_wf
#assert_std3 aes256GcmOpenFn_wf
#assert_std3 gcmCtEq16_isCT
#assert_std3 gcmCtEq16_noninterference
#assert_std3 gcmCtEq16_wp_and_ct
#assert_std3 gcmMemzero_isCT
#assert_std3 gcmMemzero_wp_and_ct
#assert_std3 gcmCtMaskBytes_isCT
#assert_std3 gcmCtMaskBytes_noninterference
#assert_std3 gcmCtMaskBytes_wp_and_ct
#assert_std3 gcmGhashStep_isCT
#assert_std3 gcmGhashStep_noninterference
#assert_std3 gcmGhashStep_wp_and_ct
#assert_std3 gcmGhashFeed_isCT
#assert_std3 gcmGhashFeed_noninterference
#assert_std3 gcmGhashFeed_wp_and_ct
#assert_std3 gcmGctrCore_isCT
#assert_std3 gcmGctrCore_noninterference
#assert_std3 gcmGctrCore_wp_and_ct
#assert_std3 gcmTagCore_isCT
#assert_std3 gcmTagCore_noninterference
#assert_std3 gcmTagCore_wp_and_ct
#assert_std3 aes128GcmSeal_isCT
#assert_std3 aes128GcmSeal_noninterference
#assert_std3 aes128GcmSeal_wp_and_ct
#assert_std3 aes128GcmOpen_isCT
#assert_std3 aes128GcmOpen_noninterference
#assert_std3 aes128GcmOpen_wp_and_ct
#assert_std3 aes256GcmSeal_isCT
#assert_std3 aes256GcmSeal_noninterference
#assert_std3 aes256GcmSeal_wp_and_ct
#assert_std3 aes256GcmOpen_isCT
#assert_std3 aes256GcmOpen_noninterference
#assert_std3 aes256GcmOpen_wp_and_ct
#assert_std3 aesGcmUnit
#assert_std3 aes128GcmSeal_callSpec
#assert_std3 aes128GcmOpen_callSpec
#assert_std3 aes256GcmSeal_callSpec
#assert_std3 aes256GcmOpen_callSpec
#assert_std3 aes128GcmSealProc
#assert_std3 aes128GcmOpenProc
#assert_std3 aes256GcmSealProc
#assert_std3 aes256GcmOpenProc
#assert_std3 aes128GcmSeal_realized_sound
#assert_std3 aes128GcmOpen_realized_sound
#assert_std3 aes256GcmSeal_realized_sound
#assert_std3 aes256GcmOpen_realized_sound
#assert_std3 DualArchRealization.aes128GcmSeal_specs
#assert_std3 DualArchRealization.aes128GcmOpen_specs
#assert_std3 DualArchRealization.aes256GcmSeal_specs
#assert_std3 DualArchRealization.aes256GcmOpen_specs
#assert_std3 realization_aes128Gcm_roundtrip
#assert_std3 realization_aes256Gcm_roundtrip
#assert_std3 realization_aes128Gcm_tamper_reject
#assert_std3 realization_aes256Gcm_tamper_reject

end LeanQbe.T.Examples.Crypto.AesGcm
