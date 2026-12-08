/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `QbeUnit`, `NativeProc`s, & Dual-Arch `Realization` Certificates (`Cert.lean`)

Zero ISA imports (`0` `Amd64` / `Arm64` imports, `<= std3` verified via `#assert_std3`):
1. `chaChaPolyUnit : QbeUnit`: verified 16-function ChaCha20-Poly1305 compilation unit.
2. Four `NativeProc` entry points with `QbeCallSpec` proofs:
   - `poly1305MacProc` (`"poly1305_mac"`, `56` B scratch, `16` B tag output)
   - `chacha20XorProc (msgLen : Nat)` (`"chacha20_xor"`, `msgLen` + `64` B scratch)
   - `aeadSealProc (ptLen : Nat)` (`"aead_chacha20_poly1305_seal"`, `ptLen + 88` B scratch,
     `ptLen + 16` B `ciphertext || tag16` output)
   - `aeadOpenProc (ctLen : Nat)` (`"aead_chacha20_poly1305_open"`, `ctLen + 88` B scratch,
     `ctLen` B verified `plaintext` or branchlessly zeroized buffer on authentication failure)
3. `DualArchRealization`: bundles closed host-free x86-64 and AArch64 `Realization byteSem`
   certificates over `chaChaPolyUnit` and lifts functional correctness, AEAD round-trip decryption,
   and tamper-rejection theorems simultaneously to both machine ISAs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil

/-! ## 1. Verified `QbeUnit` & Exported Symbols -/

/-- Verified 16-function RFC 8439 ChaCha20-Poly1305 `QbeUnit`. -/
@[expose] public def chaChaPolyUnit : QbeUnit :=
  ⟨chaChaPolyMod, chaChaPolyEnv, chaChaPolyMod_ok⟩

/-- The four exported C ABI entry symbols of `chaChaPolyUnit`. -/
@[expose] public def chaChaPolyExports : List Sym :=
  [ "poly1305_mac"
  , "chacha20_xor"
  , "aead_chacha20_poly1305_seal"
  , "aead_chacha20_poly1305_open" ]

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

private theorem arenaReadsOuts_two_scr0 {m' : Mem 64} {p0 p1 : BitVec 64}
    {s0 s1 outBs : List UInt8} {R : Mem 64 → Prop}
    (hlen : outBs.length ≤ 2 ^ 64)
    (hm' : (Eq (outBs.At p0) ⋆ R) m') :
    ArenaReadsOuts m' [(p0, s0), (p1, s1)] #[(0, outBs.length)] #[outBs] :=
  ArenaReadsOuts.singleton (by
    simpa [List.getD] using loadBytes_sep_At hlen hm')

private theorem list_sum2_le {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    (xs[0]'(by omega)).length + (xs[1]'(by omega)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _⟩⟩ <;> simp at h ⊢

private theorem list_sum3_le {xs : List (List UInt8)} (h : 3 ≤ xs.length) :
    (xs[0]'(by omega)).length + (xs[1]'(by omega)).length + (xs[2]'(by omega)).length ≤
      (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _⟩⟩⟩ <;> simp at h ⊢
  omega

/-! ## 3. `poly1305_mac` `NativeAbi`, `QbeCallSpec`, and `NativeProc` -/

@[expose] public def poly1305MacAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1] #[56] #[(0, 16)]

@[expose] public def poly1305MacDom : NativeDom :=
  nativeArenaDom poly1305MacAbi

@[expose] public def poly1305MacPost : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = 16 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 ↔ ins[0]!.length = 32) ∧
    (obs.rc = 1#64 → obs.outs[0]! = poly1305_mac ins[0]! ins[1]!)

public theorem poly1305Mac_callSpec :
    QbeCallSpec chaChaPolyUnit "poly1305_mac" poly1305MacAbi poly1305MacDom poly1305MacPost := by
  refine ⟨poly1305MacBody,
    by simp [chaChaPolyUnit, chaChaPolyMod, chaChaPolyFns, poly1305MacFn, nativeSig,
      poly1305MacAbi, NativeAbi.ofArgs],
    rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hmaxLt := maxArena_lt_pow64
  have hdom' : poly1305MacAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        poly1305MacAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + 56 ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [poly1305MacAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hins2 : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, poly1305MacAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hin2 : 2 ≤ inBufs.length := by omega
  have hscr1 : scrBufs.length = 1 := by simpa [poly1305MacAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hin2
  · simp at hin2
  · rcases scrBufs with _ | ⟨⟨ps, ws0⟩, _ | _⟩
    · simp at hscr1
    · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
      have hb1 : b1 = ins[1] := hinEq 1 (by omega)
      have hws0 : ws0 = List.replicate 56 0 := by
        simpa [poly1305MacAbi, NativeAbi.ofArgs] using hscrEq 0 (by decide)
      have htl : 2 ≤ ins.toList.length := by simpa using hins2
      have hpair := list_sum2_le (xs := ins.toList) htl
      have hlen0 : b0.length < 2 ^ 64 := by
        rw [hb0]; change (ins.toList[0]'(by omega)).length < 2 ^ 64; omega
      have hlen1 : b1.length < 2 ^ 64 := by
        rw [hb1]; change (ins.toList[1]'(by omega)).length < 2 ^ 64; omega
      have hm' : (Eq (ws0.At ps) ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
      simp only [chaChaPolyUnit, nativeArgs, evalNativeArg, poly1305MacAbi, NativeAbi.ofArgs,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine poly1305Mac_wp _ m _ _
        ⟨ws0, b0, b1, arenaMem inRest, by simp [hws0], hlen0, hlen1, rfl, rfl, hm',
          fun rc tagOut wsTail m' htagL htailL hrc01 hiff hval hmOut => ?_⟩
      have hmOut' : (Eq ((tagOut ++ wsTail).At ps) ⋆
          (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := sep_ac hmOut
      have hro := arenaReadsOuts_prefix_at (scrInit := ws0)
        (le_pow64_of_le64 (by rw [htagL, htailL]; decide)) hmOut'
      rw [htagL] at hro
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
      refine ⟨#[tagOut], hro, rfl, htagL, hrc01, ?_, ?_⟩
      · rw [hi0]; exact hiff
      · intro h1; rw [hi0, hi1]; exact (hval h1).1
    · simp at hscr1

@[expose] public def poly1305MacProc : NativeProc where
  unit := chaChaPolyUnit
  fn := "poly1305_mac"
  abi := poly1305MacAbi
  dom := poly1305MacDom
  post := poly1305MacPost
  spec := poly1305Mac_callSpec

/-! ## 4. `chacha20_xor` `NativeAbi`, `QbeCallSpec`, and `NativeProc` -/

@[expose] public def chacha20XorAbi (msgLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .scratchPtr 1, .ptr 0, .len 0, .ptr 1, .len 1]
    #[msgLen, 64]
    #[(0, msgLen)]

@[expose] public def chacha20XorDom (msgLen : Nat) : NativeDom :=
  (chacha20XorAbi msgLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (chacha20XorAbi msgLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      ins[1]!.length = msgLen)

@[expose] public def chacha20XorPost (msgLen : Nat) : NativePost :=
  fun ins obs =>
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = msgLen ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 ↔ ins[0]!.length = 48) ∧
    (obs.rc = 1#64 →
      obs.outs[0]! = chacha20_xor (ins[0]!.take 32) (u32FromLE (ins[0]!.drop 44))
        ((ins[0]!.drop 32).take 12) ins[1]!)

public theorem chacha20Xor_callSpec (msgLen : Nat) :
    QbeCallSpec chaChaPolyUnit "chacha20_xor" (chacha20XorAbi msgLen)
      (chacha20XorDom msgLen) (chacha20XorPost msgLen) := by
  refine ⟨chacha20XorBody,
    by simp [chaChaPolyUnit, chaChaPolyMod, chaChaPolyFns, chacha20XorFn, nativeSig,
      chacha20XorAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      chacha20XorAbi, NativeAbi.ofArgs],
    fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hmaxLt := maxArena_lt_pow64
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + (msgLen + 64) ≤ maxNativeArenaBytes := by
      simpa [chacha20XorAbi, NativeAbi.ofArgs] using hex.1
    have hmsgEq : ins[1]!.length = msgLen := hex.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins2 : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, chacha20XorAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩
    rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin2 : 2 ≤ inBufs.length := by omega
    have hscr2 : scrBufs.length = 2 := by simpa [chacha20XorAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
    · simp at hin2
    · simp at hin2
    · rcases scrBufs with _ | ⟨⟨ps0, out0⟩, _ | ⟨⟨ps1, ks0⟩, _ | _⟩⟩
      · simp at hscr2
      · simp at hscr2
      · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
        have hb1 : b1 = ins[1] := hinEq 1 (by omega)
        have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
        have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
        have hb1Len : b1.length = msgLen := by rwa [hi1] at hmsgEq
        have hout0 : out0 = List.replicate msgLen 0 := by
          simpa [chacha20XorAbi, NativeAbi.ofArgs] using
            hscrEq 0 (by simp [chacha20XorAbi, NativeAbi.ofArgs])
        have hks0 : ks0 = List.replicate 64 0 := by
          simpa [chacha20XorAbi, NativeAbi.ofArgs] using
            hscrEq 1 (by simp [chacha20XorAbi, NativeAbi.ofArgs])
        have htl : 2 ≤ ins.toList.length := by simpa using hins2
        have hpair := list_sum2_le (xs := ins.toList) htl
        have hlen0 : b0.length < 2 ^ 64 := by
          rw [hb0]; change (ins.toList[0]'(by omega)).length < 2 ^ 64; omega
        have hlen1 : b1.length < 2 ^ 64 := by omega
        have hm' : (Eq (out0.At ps0) ⋆ Eq (ks0.At ps1) ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
        simp only [chaChaPolyUnit, nativeArgs, evalNativeArg, chacha20XorAbi, NativeAbi.ofArgs,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine chacha20Xor_wp _ m _ _
          ⟨out0, ks0, b0, b1, arenaMem inRest,
            by simp [hout0, hb1Len], by simp [hks0], hlen0, hlen1, rfl, rfl, hm',
            fun rc outBs ksOut m' houtL _ hrc01 hiff hval hmOut => ?_⟩
        have houtMsg : outBs.length = msgLen := houtL.trans hb1Len
        have hmOut' : (Eq (outBs.At ps0) ⋆
            (Eq (ksOut.At ps1) ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' :=
          sep_ac hmOut
        have hro := arenaReadsOuts_two_scr0 (p1 := ps1) (s0 := out0) (s1 := ks0)
          (by omega : outBs.length ≤ 2 ^ 64) hmOut'
        rw [houtMsg] at hro
        refine ⟨#[outBs], hro, rfl, houtMsg, hrc01, ?_, ?_⟩
        · rw [hi0]; exact hiff
        · intro h1; rw [hi0, hi1]; exact (hval h1).1
      · simp at hscr2

@[expose] public def chacha20XorProc (msgLen : Nat) : NativeProc where
  unit := chaChaPolyUnit
  fn := "chacha20_xor"
  abi := chacha20XorAbi msgLen
  dom := chacha20XorDom msgLen
  post := chacha20XorPost msgLen
  spec := chacha20Xor_callSpec msgLen

/-! ## 5. `aead_chacha20_poly1305_seal` `NativeAbi`, `QbeCallSpec`, and `NativeProc` -/

@[expose] public def aeadSealAbi (ptLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .ptr 1, .len 1, .ptr 2, .len 2]
    #[ptLen + 88]
    #[(0, ptLen + 16)]

@[expose] public def aeadSealDom (ptLen : Nat) : NativeDom :=
  (aeadSealAbi ptLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (aeadSealAbi ptLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      ins[0]!.length = 44 ∧ ins[2]!.length = ptLen ∧ ptLen ≤ aeadMaxPtLen)

@[expose] public def aeadSealPost (ptLen : Nat) : NativePost :=
  fun ins obs =>
    obs.rc = 1#64 ∧
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = ptLen + 16 ∧
    obs.outs[0]! = aeadSealCombined (ins[0]!.take 32) (ins[0]!.drop 32) ins[1]! ins[2]!

public theorem aeadSeal_callSpec (ptLen : Nat) :
    QbeCallSpec chaChaPolyUnit "aead_chacha20_poly1305_seal" (aeadSealAbi ptLen)
      (aeadSealDom ptLen) (aeadSealPost ptLen) := by
  refine ⟨aeadSealBody,
    by simp [chaChaPolyUnit, chaChaPolyMod, chaChaPolyFns, aeadSealFn, nativeSig,
      aeadSealAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, aeadSealAbi, NativeAbi.ofArgs],
    fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hmaxLt := maxArena_lt_pow64
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + (ptLen + 88) ≤ maxNativeArenaBytes := by
      simpa [aeadSealAbi, NativeAbi.ofArgs] using hex.1
    have hknEq : ins[0]!.length = 44 := hex.2.1
    have hptEq : ins[2]!.length = ptLen := hex.2.2.1
    have hptMax : ptLen ≤ aeadMaxPtLen := hex.2.2.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, aeadSealAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩
    rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin3 : 3 ≤ inBufs.length := by omega
    have hscr1 : scrBufs.length = 1 := by simpa [aeadSealAbi, NativeAbi.ofArgs] using hscrLen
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
        have hb0Len : b0.length = 44 := by rwa [hi0] at hknEq
        have hb2Len : b2.length = ptLen := by rwa [hi2] at hptEq
        have hws0 : ws0 = List.replicate (ptLen + 88) 0 := by
          simpa [aeadSealAbi, NativeAbi.ofArgs] using
            hscrEq 0 (by simp [aeadSealAbi, NativeAbi.ofArgs])
        have htl : 3 ≤ ins.toList.length := by simpa using hins3
        have htriple := list_sum3_le (xs := ins.toList) htl
        have haadLt : b1.length < 2 ^ 64 := by
          rw [hb1]; change (ins.toList[1]'(by omega)).length < 2 ^ 64; omega
        have hpt88Le : b2.length + 88 ≤ 2 ^ 64 := by omega
        have hm' : (Eq (ws0.At ps) ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
        simp only [chaChaPolyUnit, nativeArgs, evalNativeArg, aeadSealAbi, NativeAbi.ofArgs,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine aeadSeal_wp _ m _ _
          (Or.inr ⟨ws0, b0, b1, b2, arenaMem inRest,
            by simp [hws0, hb2Len], hb0Len, haadLt, by rwa [hb2Len], hpt88Le, rfl, rfl, hm',
            fun m' hmOut => ?_⟩)
        let outCtTag := aeadSealCombined (b0.take 32) (b0.drop 32) b1 b2
        have houtL : outCtTag.length = ptLen + 16 := by
          dsimp [outCtTag]; rw [aeadSealCombined_length, hb2Len]
        have hmOut' : (Eq ((outCtTag ++ List.replicate 72 0).At ps) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m' :=
          sep_ac hmOut
        have hro := arenaReadsOuts_prefix_at (scrInit := ws0)
          (by rw [houtL, List.length_replicate]; omega) hmOut'
        rw [houtL] at hro
        refine ⟨#[outCtTag], hro, rfl, rfl, houtL, ?_⟩
        rw [hi0, hi1, hi2]; rfl
      · simp at hscr1

@[expose] public def aeadSealProc (ptLen : Nat) : NativeProc where
  unit := chaChaPolyUnit
  fn := "aead_chacha20_poly1305_seal"
  abi := aeadSealAbi ptLen
  dom := aeadSealDom ptLen
  post := aeadSealPost ptLen
  spec := aeadSeal_callSpec ptLen

/-! ## 6. `aead_chacha20_poly1305_open` `NativeAbi`, `QbeCallSpec`, and `NativeProc` -/

@[expose] public def aeadOpenAbi (ctLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.scratchPtr 0, .ptr 0, .ptr 1, .len 1, .ptr 2, .len 2]
    #[ctLen + 88]
    #[(0, ctLen)]

@[expose] public def aeadOpenDom (ctLen : Nat) : NativeDom :=
  (aeadOpenAbi ctLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (aeadOpenAbi ctLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      ins[0]!.length = 44 ∧ ins[2]!.length = ctLen + 16 ∧ ctLen ≤ aeadMaxPtLen)

@[expose] public def aeadOpenPost (ctLen : Nat) : NativePost :=
  fun ins obs =>
    let (ok, ptOut) := aeadOpenCT (ins[0]!.take 32) (ins[0]!.drop 32) ins[1]!
      (ins[2]!.take ctLen) (ins[2]!.drop ctLen)
    obs.rc = (if ok then 1#64 else 0#64) ∧
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = ctLen ∧
    obs.outs[0]! = ptOut

public theorem aeadOpen_callSpec (ctLen : Nat) :
    QbeCallSpec chaChaPolyUnit "aead_chacha20_poly1305_open" (aeadOpenAbi ctLen)
      (aeadOpenDom ctLen) (aeadOpenPost ctLen) := by
  refine ⟨aeadOpenBody,
    by simp [chaChaPolyUnit, chaChaPolyMod, chaChaPolyFns, aeadOpenFn, nativeSig,
      aeadOpenAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, aeadOpenAbi, NativeAbi.ofArgs],
    fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hmaxLt := maxArena_lt_pow64
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + (ctLen + 88) ≤ maxNativeArenaBytes := by
      simpa [aeadOpenAbi, NativeAbi.ofArgs] using hex.1
    have hknEq : ins[0]!.length = 44 := hex.2.1
    have hctTagEq : ins[2]!.length = ctLen + 16 := hex.2.2.1
    have hctMax : ctLen ≤ aeadMaxPtLen := hex.2.2.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom
    have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, aeadOpenAbi, NativeAbi.ofArgs] at hwfAbi; omega
    rcases hin with ⟨hinLen, hinEq⟩
    rcases hscr with ⟨hscrLen, hscrEq⟩
    have hin3 : 3 ≤ inBufs.length := by omega
    have hscr1 : scrBufs.length = 1 := by simpa [aeadOpenAbi, NativeAbi.ofArgs] using hscrLen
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
        have hb0Len : b0.length = 44 := by rwa [hi0] at hknEq
        have hb2Len : b2.length = ctLen + 16 := by rwa [hi2] at hctTagEq
        have hws0 : ws0 = List.replicate (ctLen + 88) 0 := by
          simpa [aeadOpenAbi, NativeAbi.ofArgs] using
            hscrEq 0 (by simp [aeadOpenAbi, NativeAbi.ofArgs])
        have htl : 3 ≤ ins.toList.length := by simpa using hins3
        have htriple := list_sum3_le (xs := ins.toList) htl
        have haadLt : b1.length < 2 ^ 64 := by
          rw [hb1]; change (ins.toList[1]'(by omega)).length < 2 ^ 64; omega
        have hct88Le : ctLen + 88 ≤ 2 ^ 64 := by omega
        have hm' : (Eq (ws0.At ps) ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆
            arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
        simp only [chaChaPolyUnit, nativeArgs, evalNativeArg, aeadOpenAbi, NativeAbi.ofArgs,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine aeadOpen_wp _ m _ _
          (Or.inr ⟨ws0, b0, b1, b2, ctLen, arenaMem inRest,
            hb2Len, by simp [hws0], hb0Len, haadLt, hctMax, hct88Le, rfl, rfl, hm',
            fun m' hmOut => ?_⟩)
        let res := aeadOpenCT (b0.take 32) (b0.drop 32) b1 (b2.take ctLen) (b2.drop ctLen)
        have hptOutL : res.2.length = ctLen := by
          have h1 := (aeadOpenCT_spec (b0.take 32) (b0.drop 32) b1 (b2.take ctLen)
            (b2.drop ctLen)).1
          have htk : (b2.take ctLen).length = ctLen := List.length_take_of_le (by omega)
          exact h1.trans htk
        have hmOut' : (Eq ((res.2 ++ List.replicate 88 0).At ps) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m' :=
          sep_ac hmOut
        have hro := arenaReadsOuts_prefix_at (scrInit := ws0)
          (by rw [hptOutL, List.length_replicate]; exact hct88Le) hmOut'
        rw [hptOutL] at hro
        refine ⟨#[res.2], hro, ?_⟩
        dsimp only [aeadOpenPost]
        rw [hi0, hi1, hi2]
        exact ⟨rfl, rfl, hptOutL, rfl⟩
      · simp at hscr1

@[expose] public def aeadOpenProc (ctLen : Nat) : NativeProc where
  unit := chaChaPolyUnit
  fn := "aead_chacha20_poly1305_open"
  abi := aeadOpenAbi ctLen
  dom := aeadOpenDom ctLen
  post := aeadOpenPost ctLen
  spec := aeadOpen_callSpec ctLen

/-! ## 7. Dual-Arch x86-64 & AArch64 `Realization` Bundle & Lifted Soundness Theorems -/

/-- Dual-architecture host-free realization bundle packaging closed x86-64 and AArch64
`Realization`s of `chaChaPolyUnit` (`0` ISA imports in `Cert.lean`!). -/
public structure DualArchRealization (U : QbeUnit) where
  x64Sem : NativeSem
  arm64Sem : NativeSem
  x64 : Realization x64Sem U
  arm64 : Realization arm64Sem U
  x64_arch : x64.image.arch = .x86_64
  arm64_arch : arm64.image.arch = .aarch64
  x64_exports : chaChaPolyExports ⊆ x64.exports
  arm64_exports : chaChaPolyExports ⊆ arm64.exports

/-- Both x86-64 and AArch64 machine images satisfy `CodeImage.Spec` for `poly1305_mac`. -/
public theorem DualArchRealization.poly1305Mac_specs (R : DualArchRealization chaChaPolyUnit) :
    R.x64.image.Spec R.x64Sem poly1305MacDom "poly1305_mac" poly1305MacAbi poly1305MacPost ∧
    R.arm64.image.Spec R.arm64Sem poly1305MacDom "poly1305_mac" poly1305MacAbi poly1305MacPost :=
  ⟨R.x64.lift (R.x64_exports (by simp [chaChaPolyExports])) poly1305Mac_callSpec,
   R.arm64.lift (R.arm64_exports (by simp [chaChaPolyExports])) poly1305Mac_callSpec⟩

/-- Both x86-64 and AArch64 machine images satisfy `CodeImage.Spec` for `chacha20_xor`. -/
public theorem DualArchRealization.chacha20Xor_specs (R : DualArchRealization chaChaPolyUnit)
    (msgLen : Nat) :
    R.x64.image.Spec R.x64Sem (chacha20XorDom msgLen) "chacha20_xor"
      (chacha20XorAbi msgLen) (chacha20XorPost msgLen) ∧
    R.arm64.image.Spec R.arm64Sem (chacha20XorDom msgLen) "chacha20_xor"
      (chacha20XorAbi msgLen) (chacha20XorPost msgLen) :=
  ⟨R.x64.lift (R.x64_exports (by simp [chaChaPolyExports])) (chacha20Xor_callSpec msgLen),
   R.arm64.lift (R.arm64_exports (by simp [chaChaPolyExports])) (chacha20Xor_callSpec msgLen)⟩

/-- Both x86-64 and AArch64 machine images satisfy `CodeImage.Spec` for
`aead_chacha20_poly1305_seal`. -/
public theorem DualArchRealization.aeadSeal_specs (R : DualArchRealization chaChaPolyUnit)
    (ptLen : Nat) :
    R.x64.image.Spec R.x64Sem (aeadSealDom ptLen) "aead_chacha20_poly1305_seal"
      (aeadSealAbi ptLen) (aeadSealPost ptLen) ∧
    R.arm64.image.Spec R.arm64Sem (aeadSealDom ptLen) "aead_chacha20_poly1305_seal"
      (aeadSealAbi ptLen) (aeadSealPost ptLen) :=
  ⟨R.x64.lift (R.x64_exports (by simp [chaChaPolyExports])) (aeadSeal_callSpec ptLen),
   R.arm64.lift (R.arm64_exports (by simp [chaChaPolyExports])) (aeadSeal_callSpec ptLen)⟩

/-- Both x86-64 and AArch64 machine images satisfy `CodeImage.Spec` for
`aead_chacha20_poly1305_open`. -/
public theorem DualArchRealization.aeadOpen_specs (R : DualArchRealization chaChaPolyUnit)
    (ctLen : Nat) :
    R.x64.image.Spec R.x64Sem (aeadOpenDom ctLen) "aead_chacha20_poly1305_open"
      (aeadOpenAbi ctLen) (aeadOpenPost ctLen) ∧
    R.arm64.image.Spec R.arm64Sem (aeadOpenDom ctLen) "aead_chacha20_poly1305_open"
      (aeadOpenAbi ctLen) (aeadOpenPost ctLen) :=
  ⟨R.x64.lift (R.x64_exports (by simp [chaChaPolyExports])) (aeadOpen_callSpec ctLen),
   R.arm64.lift (R.arm64_exports (by simp [chaChaPolyExports])) (aeadOpen_callSpec ctLen)⟩

/-- Cross-architecture native AEAD round-trip theorem (`x86-64` -> `AArch64` or same-arch):
for any `Realization sem₁` sealing `(kn44, aad, pt)` into `obsSeal` and any `Realization sem₂`
opening `(kn44, aad, obsSeal.outs[0]!)` into `obsOpen`, `obsOpen` succeeds (`rc = 1#64`) and
recovers the exact original plaintext `pt`! -/
public theorem realization_aead_roundtrip
    {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ chaChaPolyUnit) (R₂ : Realization sem₂ chaChaPolyUnit)
    (hExp₁ : "aead_chacha20_poly1305_seal" ∈ R₁.exports)
    (hExp₂ : "aead_chacha20_poly1305_open" ∈ R₂.exports)
    {kn44 aad pt : List UInt8} {obsSeal obsOpen : NativeObs}
    (hdomSeal : aeadSealDom pt.length #[kn44, aad, pt] = true)
    (hrunSeal : R₁.image.Returns sem₁ "aead_chacha20_poly1305_seal"
      (aeadSealAbi pt.length) #[kn44, aad, pt] obsSeal)
    (hdomOpen : aeadOpenDom pt.length #[kn44, aad, obsSeal.outs[0]!] = true)
    (hrunOpen : R₂.image.Returns sem₂ "aead_chacha20_poly1305_open"
      (aeadOpenAbi pt.length) #[kn44, aad, obsSeal.outs[0]!] obsOpen) :
    obsSeal.rc = 1#64 ∧ obsOpen.rc = 1#64 ∧ obsOpen.outs[0]! = pt := by
  have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdomOpen)
  have hctMax : pt.length ≤ aeadMaxPtLen := hex.2.2.2
  have hretS := R₁.returns (P := aeadSealProc pt.length) hExp₁ hdomSeal hrunSeal
  have hpostS := NativeProc.post_of_returns hretS
  have hretO := R₂.returns (P := aeadOpenProc pt.length) hExp₂ hdomOpen hrunOpen
  have hpostO := NativeProc.post_of_returns hretO
  dsimp only [aeadSealProc, aeadSealPost] at hpostS
  dsimp only [aeadOpenProc, aeadOpenPost] at hpostO
  have hi0 : (#[kn44, aad, pt] : NativeInputs)[0]! = kn44 := rfl
  have hi1 : (#[kn44, aad, pt] : NativeInputs)[1]! = aad := rfl
  have hi2 : (#[kn44, aad, pt] : NativeInputs)[2]! = pt := rfl
  rw [hi0, hi1, hi2] at hpostS
  obtain ⟨hrcS, _, _, houtS⟩ := hpostS
  have hj0 : (#[kn44, aad, obsSeal.outs[0]!] : NativeInputs)[0]! = kn44 := rfl
  have hj1 : (#[kn44, aad, obsSeal.outs[0]!] : NativeInputs)[1]! = aad := rfl
  have hj2 : (#[kn44, aad, obsSeal.outs[0]!] : NativeInputs)[2]! = obsSeal.outs[0]! := rfl
  let ct := chacha20_xor (kn44.take 32) 1#32 (kn44.drop 32) pt
  let tag := poly1305_mac (aeadPoly1305Key (kn44.take 32) (kn44.drop 32)) (aeadMacData aad ct)
  have houtEq : obsSeal.outs[0]! = ct ++ tag := houtS
  have hctL : ct.length = pt.length := chacha20_xor_length _ _ _ _
  have htk : (ct ++ tag).take pt.length = ct := by rw [← hctL, List.take_left]
  have hdp : (ct ++ tag).drop pt.length = tag := by rw [← hctL, List.drop_left]
  rw [hj0, hj1, hj2, houtEq, htk, hdp] at hpostO
  have htagL : tag.length = 16 := poly1305_mac_length _ _
  have hctEq : ctEq16 tag tag = true := (ctEq16_iff_eq htagL htagL).mpr rfl
  have hopenVal : aeadOpenCT (kn44.take 32) (kn44.drop 32) aad ct tag = (true, pt) := by
    unfold aeadOpenCT
    rw [decide_eq_true (by rwa [hctL])]
    dsimp only
    rw [hctEq]
    simp [ct, chacha20_xor_involutive]
  rw [hopenVal] at hpostO
  exact ⟨hrcS, hpostO.1, hpostO.2.2.2⟩

/-- Native tamper-rejection & output-zeroization theorem on any `Realization sem`:
if the 16-byte trailing tag in `ctTag` does not match the authentic RFC 8439 Poly1305 MAC,
`aead_chacha20_poly1305_open` returns `rc = 0#64` AND overwrites the output slice with zeros! -/
public theorem realization_aead_tamper_reject
    {sem : NativeSem} (R : Realization sem chaChaPolyUnit)
    (hExp : "aead_chacha20_poly1305_open" ∈ R.exports)
    {kn44 aad ctTag : List UInt8} {ctLen : Nat} {obsOpen : NativeObs}
    (hdomOpen : aeadOpenDom ctLen #[kn44, aad, ctTag] = true)
    (htamper : ctTag.drop ctLen ≠
      poly1305_mac (aeadPoly1305Key (kn44.take 32) (kn44.drop 32))
        (aeadMacData aad (ctTag.take ctLen)))
    (hrunOpen : R.image.Returns sem "aead_chacha20_poly1305_open"
      (aeadOpenAbi ctLen) #[kn44, aad, ctTag] obsOpen) :
    obsOpen.rc = 0#64 ∧ obsOpen.outs[0]! = List.replicate ctLen 0 := by
  have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdomOpen)
  have hctTagL : ctTag.length = ctLen + 16 := hex.2.2.1
  have hctMax : ctLen ≤ aeadMaxPtLen := hex.2.2.2
  have hretO := R.returns (P := aeadOpenProc ctLen) hExp hdomOpen hrunOpen
  have hpostO := NativeProc.post_of_returns hretO
  dsimp only [aeadOpenProc, aeadOpenPost] at hpostO
  have hj0 : (#[kn44, aad, ctTag] : NativeInputs)[0]! = kn44 := rfl
  have hj1 : (#[kn44, aad, ctTag] : NativeInputs)[1]! = aad := rfl
  have hj2 : (#[kn44, aad, ctTag] : NativeInputs)[2]! = ctTag := rfl
  rw [hj0, hj1, hj2] at hpostO
  have htagInL : (ctTag.drop ctLen).length = 16 := by simp [hctTagL]
  have hexpL : (poly1305_mac (aeadPoly1305Key (kn44.take 32) (kn44.drop 32))
      (aeadMacData aad (ctTag.take ctLen))).length = 16 := poly1305_mac_length _ _
  have hfalse : ctEq16 (ctTag.drop ctLen)
      (poly1305_mac (aeadPoly1305Key (kn44.take 32) (kn44.drop 32))
        (aeadMacData aad (ctTag.take ctLen))) = false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    exact htamper ((ctEq16_iff_eq htagInL hexpL).mp htrue)
  have htkL : (ctTag.take ctLen).length = ctLen := List.length_take_of_le (by omega)
  have hopenFalse : aeadOpenCT (kn44.take 32) (kn44.drop 32) aad
      (ctTag.take ctLen) (ctTag.drop ctLen) = (false, List.replicate ctLen 0) := by
    unfold aeadOpenCT
    rw [decide_eq_true (by rw [htkL]; exact hctMax)]
    dsimp only
    rw [hfalse, htkL]
    rfl
  rw [hopenFalse] at hpostO
  exact ⟨hpostO.1, hpostO.2.2.2⟩

/-! ## 8. Kernel Axiom Audit (`<= std3`) -/

#assert_std3 rfc8439_sec2_5_2_poly1305_vector
#assert_std3 no_counter_wrap
#assert_std3 aead_pos_counter_no_wrap
#assert_std3 aead_seal_reject_overflow
#assert_std3 aead_open_reject_overflow
#assert_std3 rfc8439_sec2_8_2_aead_seal_vector
#assert_std3 rfc8439_sec2_8_2_aead_open_vector
#assert_std3 rfc8439_sec2_8_2_tamper_tag_reject
#assert_std3 aead_open_seal_roundtrip
#assert_std3 aead_open_tamper_reject
#assert_std3 chaChaPolyMod_ok
#assert_std3 chaChaPolyMod_ct_ok
#assert_std3 chaChaPoly_all_doitSafe
#assert_std3 ctEq16_ct_sound
#assert_std3 ctEq16_isCT
#assert_std3 ctEq16_noninterference
#assert_std3 ctEq16_functional_and_ct
#assert_std3 memzeroBytes_ct_sound
#assert_std3 memzeroBytes_isCT
#assert_std3 poly1305Blocks_ct_sound
#assert_std3 poly1305Blocks_isCT
#assert_std3 poly1305StepBlock_ct_sound
#assert_std3 poly1305StepBlock_isCT
#assert_std3 poly1305HornerTail_ct_sound
#assert_std3 poly1305HornerTail_isCT
#assert_std3 poly1305Finish_ct_sound
#assert_std3 poly1305Finish_isCT
#assert_std3 poly1305FeedPadded_ct_sound
#assert_std3 poly1305FeedPadded_isCT
#assert_std3 poly1305AeadMac_ct_sound
#assert_std3 poly1305AeadMac_isCT
#assert_std3 chachaQrMem_ct_sound
#assert_std3 chachaQrMem_isCT
#assert_std3 chacha20Block_ct_sound
#assert_std3 chacha20Block_isCT
#assert_std3 chacha20XorCore_ct_sound
#assert_std3 chacha20XorCore_isCT
#assert_std3 ctMaskBytes_ct_sound
#assert_std3 ctMaskBytes_isCT
#assert_std3 poly1305Mac_ct_sound
#assert_std3 poly1305Mac_isCT
#assert_std3 chacha20Xor_ct_sound
#assert_std3 chacha20Xor_isCT
#assert_std3 aeadSeal_ct_sound
#assert_std3 aeadSeal_isCT
#assert_std3 aeadSeal_noninterference
#assert_std3 aeadOpen_ct_sound
#assert_std3 aeadOpen_isCT
#assert_std3 aeadOpen_noninterference
#assert_std3 aeadOpen_functional_and_ct
#assert_std3 chaChaPolyUnit
#assert_std3 poly1305MacProc
#assert_std3 chacha20XorProc
#assert_std3 aeadSealProc
#assert_std3 aeadOpenProc
#assert_std3 DualArchRealization.poly1305Mac_specs
#assert_std3 DualArchRealization.chacha20Xor_specs
#assert_std3 DualArchRealization.aeadSeal_specs
#assert_std3 DualArchRealization.aeadOpen_specs
#assert_std3 realization_aead_roundtrip
#assert_std3 realization_aead_tamper_reject

end LeanQbe.T.Examples.Crypto.ChaChaPoly
