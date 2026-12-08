/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Std.Containers.GenContainers
import LeanQbe.T.Std.Alloc.Src.Header
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Program
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Spec
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.CtCoreProofs
meta import LeanQbe.T.Examples.Crypto.ChaChaPoly.Cert
meta import LeanQbe.T.Std.Containers.GenMap
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Integrated SOUND-P0-3 Regression Suite (`SoundnessP0CryptoGenMapTest`)

Validates all three P0 remediations together (`<= std3`, `0` sorry, `0` warnings):
1. `S6-02`: Closed `ModuleOkG ObsSem.ct chaChaPolyCtEnv chaChaPolyMod`, exact non-stub
   trace lengths, concrete non-vacuous `Mem 64` CT separation witnesses, and functional + CT
   correctness of `aeadOpen`.
2. `S6-04`: RFC 8439 §2.8 counter-wraparound guard `aeadMaxPtLen = 274877906880` across spec,
   `FlatInterp` negative execution tests, and early fail-closed CT trace theorems.
3. `S6-03`: Exact LP64 `GenMap` `FxMap`/`FxSet` slot sizing (`sizeof` checks, tight-page buddy
   `FlatInterp` stress & OOM bounds safety, plus `PrintC` C99 compiled & executed under
   `-fsanitize=address,undefined`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessP0CryptoGenMapTest

open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open LeanQbe.T.Std.Containers
open LeanQbe.T.Std.Alloc.Src.PageBuddy

/-! ## 1. `S6-02`: Closed `ModuleOkG`, Non-Stub Traces & Concrete Witnesses -/

/-- Closed 16-function CT module certificate re-exported for SOUND-P0-3 verification. -/
theorem mod_ct_ok_witness : ModuleOkG ObsSem.ct chaChaPolyCtEnv chaChaPolyMod :=
  chaChaPolyMod_ct_ok

/-- All 16 functions in `chaChaPolyMod` satisfy DOIT safety checks. -/
theorem all_doitSafe_witness : chaChaPolyMod.fns.all fnIsDoitSafe = true :=
  chaChaPoly_all_doitSafe

private def pSealSample : AeadSealPub :=
  { out_ws := 0x10000#64
    kn44 := 0x20000#64
    aad := 0x30000#64
    aadLen := 4
    pt := 0x40000#64
    ptLen := 16 }

private def pOpenSample : AeadOpenPub :=
  { out_ws := 0x10000#64
    kn44 := 0x20000#64
    aad := 0x30000#64
    aadLen := 4
    ct_tag := 0x40000#64
    ctLen := 16 }

#guard (ctEq16Leak 0x1000#64 0x2000#64).length == 4
#guard (memzeroBytesLeak 0x1000#64 32).length == 65
#guard (chachaQrMemLeak 0x1000#64 0 4 8 12).length == 8
#guard (chacha20BlockLeak 0x1000#64 0x2000#64 0x3000#64).length == 816
#guard (chacha20XorCoreLeak 0x1000#64 0x2000#64 0x3000#64 64 0x4000#64).length == 852
#guard (poly1305AeadMacLeak 0x1000#64 0x2000#64 0x3000#64 4 0x4000#64 16).length == 108
#guard (aeadSealLeak pSealSample).length == 1957
#guard (aeadOpenLeak pOpenSample).length == 2045

private theorem split3_At_region (a : BitVec 64)
    (b0 b1 b2 bTail : List UInt8) (n0 n1 n2 nTail : Nat)
    (h0 : b0.length = n0) (h1 : b1.length = n1) (h2 : b2.length = n2)
    (hTail : bTail.length = nTail) (hle : n0 + n1 + n2 + nTail ≤ 2 ^ 64) :
    let a1 := a + BitVec.ofNat 64 n0
    let a2 := a1 + BitVec.ofNat 64 n1
    let aTail := a2 + BitVec.ofNat 64 n2
    let m : Mem 64 := (b0 ++ b1 ++ b2 ++ bTail).At a
    (region a n0 ⋆ region a1 n1 ⋆ region a2 n2 ⋆ Eq (bTail.At aTail)) m := by
  intro a1 a2 aTail m
  have hm : Eq ((b0 ++ b1 ++ b2 ++ bTail).At a) m := rfl
  rw [eq_append_At (h := by simp [List.length_append, h0, h1, h2, hTail]; omega)] at hm
  rw [eq_append_At (h := by simp [List.length_append, h0, h1, h2]; omega)] at hm
  rw [eq_append_At (h := by simp [h0, h1]; omega)] at hm
  have hm' : (Eq (b0.At a) ⋆ (Eq (b1.At a1) ⋆ Eq (b2.At a2) ⋆ Eq (bTail.At aTail))) m := by
    simpa [a1, a2, aTail, h0, h1, h2, List.length_append, BitVec.ofNat_add, BitVec.add_assoc] using
      (sep_ac hm : (Eq (b0.At a) ⋆ (Eq (b1.At (a + BitVec.ofNat 64 b0.length)) ⋆
        Eq (b2.At (a + BitVec.ofNat 64 (b0 ++ b1).length)) ⋆
        Eq (bTail.At (a + BitVec.ofNat 64 (b0 ++ b1 ++ b2).length)))) m)
  have hr0 := eq_At_to_region h0 hm'
  have hm1 : (Eq (b1.At a1) ⋆ (region a n0 ⋆ Eq (b2.At a2) ⋆ Eq (bTail.At aTail))) m := sep_ac hr0
  have hr1 := eq_At_to_region h1 hm1
  have hm2 : (Eq (b2.At a2) ⋆ (region a n0 ⋆ region a1 n1 ⋆ Eq (bTail.At aTail))) m := sep_ac hr1
  exact sep_ac (eq_At_to_region h2 hm2)

private theorem split4_At_region (a : BitVec 64)
    (b0 b1 b2 b3 bTail : List UInt8) (n0 n1 n2 n3 nTail : Nat)
    (h0 : b0.length = n0) (h1 : b1.length = n1) (h2 : b2.length = n2) (h3 : b3.length = n3)
    (hTail : bTail.length = nTail) (hle : n0 + n1 + n2 + n3 + nTail ≤ 2 ^ 64) :
    let a1 := a + BitVec.ofNat 64 n0
    let a2 := a1 + BitVec.ofNat 64 n1
    let a3 := a2 + BitVec.ofNat 64 n2
    let aTail := a3 + BitVec.ofNat 64 n3
    let m : Mem 64 := (b0 ++ b1 ++ b2 ++ b3 ++ bTail).At a
    (region a n0 ⋆ region a1 n1 ⋆ region a2 n2 ⋆ region a3 n3 ⋆ Eq (bTail.At aTail)) m := by
  intro a1 a2 a3 aTail m
  have hm : Eq ((b0 ++ b1 ++ b2 ++ b3 ++ bTail).At a) m := rfl
  rw [eq_append_At (h := by simp [List.length_append, h0, h1, h2, h3, hTail]; omega)] at hm
  rw [eq_append_At (h := by simp [List.length_append, h0, h1, h2, h3]; omega)] at hm
  rw [eq_append_At (h := by simp [List.length_append, h0, h1, h2]; omega)] at hm
  rw [eq_append_At (h := by simp [h0, h1]; omega)] at hm
  have hm' : (Eq (b0.At a) ⋆
      (Eq (b1.At a1) ⋆ Eq (b2.At a2) ⋆ Eq (b3.At a3) ⋆ Eq (bTail.At aTail))) m := by
    simpa [a1, a2, a3, aTail, h0, h1, h2, h3, List.length_append,
      BitVec.ofNat_add, BitVec.add_assoc] using
      (sep_ac hm : (Eq (b0.At a) ⋆ (Eq (b1.At (a + BitVec.ofNat 64 b0.length)) ⋆
        Eq (b2.At (a + BitVec.ofNat 64 (b0 ++ b1).length)) ⋆
        Eq (b3.At (a + BitVec.ofNat 64 (b0 ++ b1 ++ b2).length)) ⋆
        Eq (bTail.At (a + BitVec.ofNat 64 (b0 ++ b1 ++ b2 ++ b3).length)))) m)
  have hr0 := eq_At_to_region h0 hm'
  have hm1 : (Eq (b1.At a1) ⋆
      (region a n0 ⋆ Eq (b2.At a2) ⋆ Eq (b3.At a3) ⋆ Eq (bTail.At aTail))) m := sep_ac hr0
  have hr1 := eq_At_to_region h1 hm1
  have hm2 : (Eq (b2.At a2) ⋆
      (region a n0 ⋆ region a1 n1 ⋆ Eq (b3.At a3) ⋆ Eq (bTail.At aTail))) m := sep_ac hr1
  have hr2 := eq_At_to_region h2 hm2
  have hm3 : (Eq (b3.At a3) ⋆
      (region a n0 ⋆ region a1 n1 ⋆ region a2 n2 ⋆ Eq (bTail.At aTail))) m := sep_ac hr2
  exact sep_ac (eq_At_to_region h3 hm3)

/-- Non-vacuous concrete `Mem 64` CT witness instantiating `chacha20Block_isCT`. -/
theorem chacha20Block_concrete_ct_witness (ctr : BitVec 32) :
    let a0 : BitVec 64 := 0x10000#64
    let a1 : BitVec 64 := a0 + BitVec.ofNat 64 64
    let a2 : BitVec 64 := a1 + BitVec.ofNat 64 32
    let b0 : List UInt8 := List.replicate 64 0
    let b1 : List UInt8 := List.replicate 32 1
    let b2 : List UInt8 := List.replicate 12 2
    let bTail : List UInt8 := [0xa5]
    let m : Mem 64 := (b0 ++ b1 ++ b2 ++ bTail).At a0
    ∃ (m' : Mem 64),
      m' = m ∧
      (∃ R, (region a0 64 ⋆ region a1 32 ⋆ region a2 12 ⋆ R) m') ∧
      Func.wpGen ObsSem.ct chaChaPolyCtEnv chacha20BlockBody (a0, a1, ctr, a2, ()) m []
        (fun _ _ tr => tr = chacha20BlockLeak a0 a1 a2) (fun _ _ _ _ _ => False) := by
  intro a0 a1 a2 b0 b1 b2 bTail m
  let aTail : BitVec 64 := a2 + BitVec.ofNat 64 12
  have hm : (region a0 64 ⋆ region a1 32 ⋆ region a2 12 ⋆ Eq (bTail.At aTail)) m :=
    split3_At_region a0 b0 b1 b2 bTail 64 32 12 1
      List.length_replicate List.length_replicate List.length_replicate rfl (by decide)
  exact ⟨m, rfl, ⟨Eq (bTail.At aTail), hm⟩,
    chacha20Block_isCT (a0, a1, a2) (ctr, m) [] ⟨Eq (bTail.At aTail), hm⟩⟩

/-- Non-vacuous concrete `Mem 64` CT witness instantiating `chacha20XorCore_isCT`. -/
theorem chacha20XorCore_concrete_ct_witness (ctr0 : BitVec 32) :
    let a0 : BitVec 64 := 0x10000#64
    let a1 : BitVec 64 := a0 + BitVec.ofNat 64 64
    let a2 : BitVec 64 := a1 + BitVec.ofNat 64 64
    let a3 : BitVec 64 := a2 + BitVec.ofNat 64 64
    let b0 : List UInt8 := List.replicate 64 0
    let b1 : List UInt8 := List.replicate 64 1
    let b2 : List UInt8 := List.replicate 64 2
    let b3 : List UInt8 := List.replicate 44 3
    let bTail : List UInt8 := [0xa5]
    let m : Mem 64 := (b0 ++ b1 ++ b2 ++ b3 ++ bTail).At a0
    ∃ R, (region a0 64 ⋆ region a1 64 ⋆ region a2 64 ⋆ region a3 44 ⋆ R) m ∧
      Func.wpGen ObsSem.ct chaChaPolyCtEnv chacha20XorCoreBody
        (a0, a1, a2, 64#64, a3, ctr0, ()) m []
        (fun _ _ tr => tr = chacha20XorCoreLeak a0 a1 a2 64 a3) (fun _ _ _ _ _ => False) := by
  intro a0 a1 a2 a3 b0 b1 b2 b3 bTail m
  let aTail : BitVec 64 := a3 + BitVec.ofNat 64 44
  have hm : (region a0 64 ⋆ region a1 64 ⋆ region a2 64 ⋆ region a3 44 ⋆
      Eq (bTail.At aTail)) m :=
    split4_At_region a0 b0 b1 b2 b3 bTail 64 64 64 44 1
      List.length_replicate List.length_replicate List.length_replicate List.length_replicate rfl
      (by decide)
  exact ⟨Eq (bTail.At aTail), hm,
    chacha20XorCore_isCT (a0, a1, a2, 64, a3) (ctr0, m) []
      ⟨by decide, Eq (bTail.At aTail), hm⟩⟩

/-- Non-vacuous concrete `Mem 64` CT witness instantiating `poly1305AeadMac_isCT`. -/
theorem poly1305AeadMac_concrete_ct_witness :
    let a0 : BitVec 64 := 0x10000#64
    let a1 : BitVec 64 := a0 + BitVec.ofNat 64 16
    let a2 : BitVec 64 := a1 + BitVec.ofNat 64 72
    let a3 : BitVec 64 := a2 + BitVec.ofNat 64 4
    let b0 : List UInt8 := List.replicate 16 0
    let b1 : List UInt8 := List.replicate 72 1
    let b2 : List UInt8 := List.replicate 4 2
    let b3 : List UInt8 := List.replicate 16 3
    let bTail : List UInt8 := [0xa5]
    let m : Mem 64 := (b0 ++ b1 ++ b2 ++ b3 ++ bTail).At a0
    Func.wpGen ObsSem.ct chaChaPolyCtEnv poly1305AeadMacBody (a0, a1, a2, 4#64, a3, 16#64, ())
      m [] (fun _ _ tr => tr = poly1305AeadMacLeak a0 a1 a2 4 a3 16)
      (fun _ _ _ _ _ => False) := by
  intro a0 a1 a2 a3 b0 b1 b2 b3 bTail m
  let aTail : BitVec 64 := a3 + BitVec.ofNat 64 16
  have hm : (region a0 16 ⋆ region a1 72 ⋆ region a2 4 ⋆ region a3 16 ⋆
      Eq (bTail.At aTail)) m :=
    split4_At_region a0 b0 b1 b2 b3 bTail 16 72 4 16 1
      List.length_replicate List.length_replicate List.length_replicate List.length_replicate rfl
      (by decide)
  exact poly1305AeadMac_isCT (a0, a1, a2, 4, a3, 16) m []
    ⟨by decide, by decide, Eq (bTail.At aTail), hm⟩

/-- Non-vacuous concrete `Mem 64` CT witness instantiating `aeadSeal_isCT`. -/
theorem aeadSeal_concrete_ct_witness :
    let p : AeadSealPub :=
      { out_ws := 0x10000#64
        kn44 := 0x10000#64 + BitVec.ofNat 64 104
        aad := 0x10000#64 + BitVec.ofNat 64 104 + BitVec.ofNat 64 44
        aadLen := 4
        pt := 0x10000#64 + BitVec.ofNat 64 104 + BitVec.ofNat 64 44 + BitVec.ofNat 64 4
        ptLen := 16 }
    let b0 : List UInt8 := List.replicate 104 0
    let b1 : List UInt8 := List.replicate 44 1
    let b2 : List UInt8 := List.replicate 4 2
    let b3 : List UInt8 := List.replicate 16 3
    let bTail : List UInt8 := [0xa5]
    let m : Mem 64 := (b0 ++ b1 ++ b2 ++ b3 ++ bTail).At p.out_ws
    Func.wpGen ObsSem.ct chaChaPolyCtEnv aeadSealBody
      (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ())
      m [] (fun _ _ tr => tr = aeadSealLeak p) (fun _ _ _ _ _ => False) := by
  intro p b0 b1 b2 b3 bTail m
  let aTail : BitVec 64 := p.pt + BitVec.ofNat 64 16
  have hm : (region p.out_ws 104 ⋆ region p.kn44 44 ⋆ region p.aad 4 ⋆
      region p.pt 16 ⋆ Eq (bTail.At aTail)) m :=
    split4_At_region p.out_ws b0 b1 b2 b3 bTail 104 44 4 16 1
      List.length_replicate List.length_replicate List.length_replicate List.length_replicate rfl
      (by decide)
  exact aeadSeal_isCT p m [] ⟨by decide, by decide, by decide, Eq (bTail.At aTail), hm⟩

/-- Non-vacuous concrete `Mem 64` joint functional + CT witness on `aeadOpen`. -/
theorem aeadOpen_concrete_functional_and_ct_witness :
    let p : AeadOpenPub :=
      { out_ws := 0x10000#64
        kn44 := 0x10000#64 + BitVec.ofNat 64 104
        aad := 0x10000#64 + BitVec.ofNat 64 104 + BitVec.ofNat 64 44
        aadLen := 4
        ct_tag := 0x10000#64 + BitVec.ofNat 64 104 + BitVec.ofNat 64 44 + BitVec.ofNat 64 4
        ctLen := 16 }
    let aTail : BitVec 64 := p.ct_tag + BitVec.ofNat 64 32
    let ws0 : List UInt8 := List.replicate 104 0
    let knBs : List UInt8 := List.replicate 44 1
    let aadBs : List UInt8 := List.replicate 4 2
    let ctBs : List UInt8 := List.replicate 32 3
    let tailBs : List UInt8 := [0xa5]
    let m : Mem 64 := (ws0 ++ knBs ++ aadBs ++ ctBs ++ tailBs).At p.out_ws
    Func.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv chaChaPolyEnv).Prod chaChaPolyCtEnv)
      aeadOpenBody
      (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.ct_tag,
        BitVec.ofNat 64 (p.ctLen + 16), ()) m ((), [])
      (fun (rc, _) m' w =>
        match aeadOpenCT (List.take 32 knBs) (List.drop 32 knBs) aadBs
            (List.take p.ctLen ctBs) (List.drop p.ctLen ctBs) with
        | (ok, ptOut) =>
          (rc = if ok = true then 1#64 else 0#64) ∧
          (Eq ((ptOut ++ List.replicate 88 0).At p.out_ws) ⋆ Eq (knBs.At p.kn44) ⋆
            Eq (aadBs.At p.aad) ⋆ Eq (ctBs.At p.ct_tag) ⋆ Eq (tailBs.At aTail)) m' ∧
          w.snd = aeadOpenLeak p)
      (fun _ _ _ _ _ => False) := by
  intro p aTail ws0 knBs aadBs ctBs tailBs m
  have hwsL : ws0.length = 104 := List.length_replicate
  have hknL : knBs.length = 44 := List.length_replicate
  have haadL : aadBs.length = 4 := List.length_replicate
  have hctL : ctBs.length = 32 := List.length_replicate
  have hm : (Eq (ws0.At p.out_ws) ⋆ Eq (knBs.At p.kn44) ⋆ Eq (aadBs.At p.aad) ⋆
      Eq (ctBs.At p.ct_tag) ⋆ Eq (tailBs.At aTail)) m := by
    have h0 : Eq ((ws0 ++ knBs ++ aadBs ++ ctBs ++ tailBs).At p.out_ws) m := rfl
    rw [eq_append_At (h := by simp [List.length_append, hwsL, hknL, haadL, hctL, tailBs])] at h0
    rw [eq_append_At (h := by simp [List.length_append, hwsL, hknL, haadL, hctL])] at h0
    rw [eq_append_At (h := by simp [List.length_append, hwsL, hknL, haadL])] at h0
    rw [eq_append_At (h := by simp [hwsL, hknL])] at h0
    simpa [p, aTail, hwsL, hknL, haadL, hctL, List.length_append] using h0
  exact aeadOpen_functional_and_ct p ws0 knBs aadBs ctBs (Eq (tailBs.At aTail)) m
    (by simp [p, hctL]) (by simp [p, hwsL]) hknL (by simp [p, haadL])
    (by simp [p]) (by simp [p, aeadMaxPtLen]) (by simp [p]) hm

/-! ## 2. `S6-04`: RFC 8439 §2.8 Counter-Overflow Guard -/

#guard aeadMaxPtLen == 274877906880

private def rfcTestKey : List UInt8 := List.replicate 32 0x5a
private def rfcTestNonce : List UInt8 := List.replicate 12 0x33
private def rfcTestAad : List UInt8 := [0x01, 0x02, 0x03, 0x04]
private def rfcTestPt : List UInt8 := [0x10, 0x20, 0x30, 0x40, 0x50]

#guard match aead_chacha20_poly1305_seal rfcTestKey rfcTestNonce rfcTestAad rfcTestPt with
  | none => false
  | some (ct, tag) =>
    aead_chacha20_poly1305_open rfcTestKey rfcTestNonce rfcTestAad ct tag == some rfcTestPt

#guard match aead_chacha20_poly1305_seal rfcTestKey rfcTestNonce rfcTestAad rfcTestPt with
  | none => false
  | some (ct, tag) =>
    let badTag := tag.set 0 (tag[0]! ^^^ 1)
    aead_chacha20_poly1305_open rfcTestKey rfcTestNonce rfcTestAad ct badTag == none

private def sentinelMem : Mem 64 := ([0xa5] : List UInt8).At 0x10000#64

#guard match interpModule chaChaPolyMod 20 "aead_chacha20_poly1305_seal"
    [i64, i64, i64, i64, i64, i64] [i64]
    (0x10000#64, 0x20000#64, 0x30000#64, 0#64, 0x40000#64, 274877906881#64, ())
    sentinelMem with
  | .ok (rc, ()) m' => rc == 0#64 && m'.get? 0x10000#64 == some 0xa5
  | _ => false

#guard match interpModule chaChaPolyMod 20 "aead_chacha20_poly1305_open"
    [i64, i64, i64, i64, i64, i64] [i64]
    (0x10000#64, 0x20000#64, 0x30000#64, 0#64, 0x40000#64, 274877906897#64, ())
    sentinelMem with
  | .ok (rc, ()) m' => rc == 0#64 && m'.get? 0x10000#64 == some 0xa5
  | _ => false

#guard match interpModule chaChaPolyMod 20 "aead_chacha20_poly1305_open"
    [i64, i64, i64, i64, i64, i64] [i64]
    (0x10000#64, 0x20000#64, 0x30000#64, 0#64, 0x40000#64, 15#64, ())
    sentinelMem with
  | .ok (rc, ()) m' => rc == 0#64 && m'.get? 0x10000#64 == some 0xa5
  | _ => false

/-- Overflow `pt_len > aeadMaxPtLen` on `aeadSeal` takes the fail-closed CT early-exit trace. -/
theorem aeadSeal_overflow_ct_trace (m : Mem 64) :
    Func.wpGen ObsSem.ct chaChaPolyCtEnv aeadSealBody
      (0x10000#64, 0x20000#64, 0x30000#64, 0#64, 0x40000#64, 274877906881#64, ()) m []
      (fun _ m' tr => m' = m ∧ tr = [.branch true])
      (fun _ _ _ _ _ => False) := by
  refine aeadSeal_ct_sound _ m [] _ _ ?_
  dsimp only [chaChaPolyCtEnv, ctEnvEntry]
  left
  refine ⟨by decide, fun _ => ?_⟩
  have hL : aeadSealLeakAux 0x10000#64 0x20000#64 0x30000#64 0 0x40000#64 274877906881 =
      [.branch true] := by
    simp [aeadSealLeakAux, aeadMaxPtLen]
  simp [hL]

/-- Overflow `ct_tag_len > 16 + aeadMaxPtLen` on `aeadOpen` takes the CT early-exit trace. -/
theorem aeadOpen_overflow_ct_trace (m : Mem 64) :
    Func.wpGen ObsSem.ct chaChaPolyCtEnv aeadOpenBody
      (0x10000#64, 0x20000#64, 0x30000#64, 0#64, 0x40000#64, 274877906897#64, ()) m []
      (fun _ m' tr => m' = m ∧ tr = [.branch false, .branch true])
      (fun _ _ _ _ _ => False) := by
  refine aeadOpen_ct_sound _ m [] _ _ ?_
  dsimp only [chaChaPolyCtEnv, ctEnvEntry]
  left
  refine ⟨by decide, fun _ => ?_⟩
  have hL : aeadOpenLeakAux 0x10000#64 0x20000#64 0x30000#64 0 0x40000#64 274877906897 =
      [.branch false, .branch true] := by
    simp [aeadOpenLeakAux, aeadMaxPtLen]
  simp [hL]

/-! ## 3. `S6-03`: Exact LP64 `GenMap` Sizing, Tight-Page `FlatInterp` & ASan/UBSan -/

#guard (FxSetConfig.slotLayout { name := "S_u8", keyTy := "u8" }).2 == 8
#guard (FxMapConfig.slotLayout { name := "M_u8_u8", keyTy := "u8", valTy := "u8" }).2 == 8
#guard (FxMapConfig.slotLayout { name := "M_u8_u32", keyTy := "u8", valTy := "u32" }).2 == 12
#guard (FxMapConfig.slotLayout { name := "M_u16_u64", keyTy := "u16", valTy := "u64" }).2 == 16
#guard (FxMapConfig.slotLayout { name := "M_u8_u64", keyTy := "u8", valTy := "u64" }).2 == 16
#guard (FxMapConfig.slotLayout { name := "M_u64_u64", keyTy := "u64", valTy := "u64" }).2 == 24

c0_fxmap! (c0alloc := true, header := "fxmap_u8_u32_p0.h") FxMap_u8_u32_P0 u8 u32
c0_fxmap! (c0alloc := true, header := "fxmap_u16_u64_p0.h") FxMap_u16_u64_P0 u16 u64
c0_fxset! (c0alloc := true, header := "fxset_u8_p0.h") FxSet_u8_P0 u8

c0_fxmap! FxMap_u8_u32_SizeP0 u8 u32
c0_fxmap! FxMap_u16_u64_SizeP0 u16 u64
c0_fxset! FxSet_u8_SizeP0 u8
c0_fxmap! FxMap_u8_u8_SizeP0 u8 u8
c0_fxmap! FxMap_u8_u64_SizeP0 u8 u64

#guard FxMap_u8_u32_SizeP0_Slot.sizeof == 12
#guard FxMap_u16_u64_SizeP0_Slot.sizeof == 16
#guard FxSet_u8_SizeP0_Slot.sizeof == 8
#guard FxMap_u8_u8_SizeP0_Slot.sizeof == 8
#guard FxMap_u8_u64_SizeP0_Slot.sizeof == 16

cpp0_decl! genmap_p0_drv "
#include \"fxmap_u8_u32_p0.h\"
#include \"fxmap_u16_u64_p0.h\"
#include \"fxset_u8_p0.h\"

extern \"C\" u64 c0_heap_init(u64 pool_base, u64 pool_cap);

u64 fxmap_u8_u32_p0_stress(u64 map_buf, u64 pool_base, u64 pool_cap, u32 n_keys) {
  C0Heap * h = reinterpret_cast<C0Heap *>(c0_heap_init(pool_base, pool_cap));
  if (h == nullptr) {
    return 9000ULL;
  }
  FxMap_u8_u32_P0 * mp = reinterpret_cast<FxMap_u8_u32_P0 *>(map_buf);
  if (!mp->init_heap(h, 4u)) {
    return 9001ULL;
  }
  for (u32 i = 0u; i < n_keys; i = i + 1u) {
    u8 k = static_cast<u8>(i);
    u32 v = i * 17u + 3u;
    if (!mp->insert_heap(h, k, v)) {
      mp->free_heap(h);
      return 9100ULL + static_cast<u64>(i);
    }
  }
  for (u32 i = 0u; i < n_keys; i = i + 1u) {
    optional<u32> got = mp->get(static_cast<u8>(i));
    if (!got.has_value() || got.value() != i * 17u + 3u) {
      mp->free_heap(h);
      return 9002ULL;
    }
  }
  u32 half = n_keys / 2u;
  for (u32 i = 0u; i < half; i = i + 1u) {
    if (!mp->remove(static_cast<u8>(i))) {
      mp->free_heap(h);
      return 9003ULL;
    }
  }
  for (u32 i = 0u; i < n_keys; i = i + 1u) {
    optional<u32> got = mp->get(static_cast<u8>(i));
    if (i < half) {
      if (got.has_value()) {
        mp->free_heap(h);
        return 9004ULL;
      }
    } else {
      if (!got.has_value() || got.value() != i * 17u + 3u) {
        mp->free_heap(h);
        return 9005ULL;
      }
    }
  }
  u32 cap = mp->capacity();
  mp->free_heap(h);
  return static_cast<u64>(cap);
}

u64 fxmap_u16_u64_p0_stress(u64 map_buf, u64 pool_base, u64 pool_cap, u32 n_keys) {
  C0Heap * h = reinterpret_cast<C0Heap *>(c0_heap_init(pool_base, pool_cap));
  if (h == nullptr) {
    return 9000ULL;
  }
  FxMap_u16_u64_P0 * mp = reinterpret_cast<FxMap_u16_u64_P0 *>(map_buf);
  if (!mp->init_heap(h, 4u)) {
    return 9001ULL;
  }
  for (u32 i = 0u; i < n_keys; i = i + 1u) {
    u16 k = static_cast<u16>(i);
    u64 v = static_cast<u64>(i) * 0x10001ULL + 7ULL;
    if (!mp->insert_heap(h, k, v)) {
      if (mp->size() != i) {
        mp->free_heap(h);
        return 9006ULL;
      }
      for (u32 j = 0u; j < i; j = j + 1u) {
        optional<u64> g = mp->get(static_cast<u16>(j));
        if (!g.has_value() || g.value() != static_cast<u64>(j) * 0x10001ULL + 7ULL) {
          mp->free_heap(h);
          return 9007ULL;
        }
      }
      mp->free_heap(h);
      return 10000ULL + static_cast<u64>(i);
    }
  }
  for (u32 i = 0u; i < n_keys; i = i + 1u) {
    optional<u64> got = mp->get(static_cast<u16>(i));
    if (!got.has_value() || got.value() != static_cast<u64>(i) * 0x10001ULL + 7ULL) {
      mp->free_heap(h);
      return 9002ULL;
    }
  }
  u32 cap = mp->capacity();
  mp->free_heap(h);
  return static_cast<u64>(cap);
}

u64 fxset_u8_p0_stress(u64 set_buf, u64 pool_base, u64 pool_cap, u32 n_keys) {
  C0Heap * h = reinterpret_cast<C0Heap *>(c0_heap_init(pool_base, pool_cap));
  if (h == nullptr) {
    return 9000ULL;
  }
  FxSet_u8_P0 * sp = reinterpret_cast<FxSet_u8_P0 *>(set_buf);
  if (!sp->init_heap(h, 4u)) {
    return 9001ULL;
  }
  for (u32 i = 0u; i < n_keys; i = i + 1u) {
    if (!sp->insert_heap(h, static_cast<u8>(i))) {
      sp->free_heap(h);
      return 9100ULL + static_cast<u64>(i);
    }
  }
  for (u32 i = 0u; i < n_keys; i = i + 1u) {
    if (!sp->contains(static_cast<u8>(i))) {
      sp->free_heap(h);
      return 9002ULL;
    }
  }
  for (u32 i = 0u; i < n_keys / 2u; i = i + 1u) {
    if (!sp->remove(static_cast<u8>(i))) {
      sp->free_heap(h);
      return 9003ULL;
    }
  }
  for (u32 i = 0u; i < n_keys; i = i + 1u) {
    bool has = sp->contains(static_cast<u8>(i));
    if (has != (i >= n_keys / 2u)) {
      sp->free_heap(h);
      return 9004ULL;
    }
  }
  u32 cap = sp->capacity();
  sp->free_heap(h);
  return static_cast<u64>(cap);
}
"

private def mkZeroRegion (m : Mem 64) (base : BitVec 64) (n : Nat) : Mem 64 :=
  Nat.fold n (fun i _ m' => m'.insert (base + BitVec.ofNat 64 i) 0) m

private def genmapStressMod : Module :=
  { fns := genmap_p0_drv_fns ++ c0_buddy_fns
    externs := []
    exits := [] }

#guard
  let mem := mkZeroRegion (mkZeroRegion (∅ : Mem 64) 0x80000#64 32) 0x100000#64 0x10000
  match interpModule genmapStressMod 2000000 "fxmap_u8_u32_p0_stress"
      [i64, i64, i64, i32] [i64] (0x80000#64, 0x100000#64, 0x10000#64, 200#32, ()) mem with
  | .ok (rc, ()) _ => rc == 512#64
  | _ => false

#guard
  let mem := mkZeroRegion (mkZeroRegion (∅ : Mem 64) 0x80000#64 32) 0x100000#64 0x5000
  match interpModule genmapStressMod 4000000 "fxmap_u16_u64_p0_stress"
      [i64, i64, i64, i32] [i64] (0x80000#64, 0x100000#64, 0x5000#64, 384#32, ()) mem with
  | .ok (rc, ()) _ => rc == 512#64
  | _ => false

#guard
  let mem := mkZeroRegion (mkZeroRegion (∅ : Mem 64) 0x80000#64 32) 0x100000#64 0x5000
  match interpModule genmapStressMod 4000000 "fxmap_u16_u64_p0_stress"
      [i64, i64, i64, i32] [i64] (0x80000#64, 0x100000#64, 0x5000#64, 385#32, ()) mem with
  | .ok (rc, ()) _ => rc == 10384#64
  | _ => false

#guard
  let mem := mkZeroRegion (mkZeroRegion (∅ : Mem 64) 0x80000#64 32) 0x100000#64 0x10000
  match interpModule genmapStressMod 2000000 "fxset_u8_p0_stress"
      [i64, i64, i64, i32] [i64] (0x80000#64, 0x100000#64, 0x10000#64, 200#32, ()) mem with
  | .ok (rc, ()) _ => rc == 512#64
  | _ => false

#eval show IO Unit from do
  let dir : System.FilePath := "/tmp/leanqbe_sound_p0_genmap_asan"
  IO.FS.createDirAll dir
  try
    let hdr ← IO.ofExcept (PrintC.ppTHeader genmapStressMod)
    let csrc ← IO.ofExcept (PrintC.ppTModule genmapStressMod)
    IO.FS.writeFile (dir / "gen.h") hdr
    IO.FS.writeFile (dir / "gen.c") csrc
    let mainC := String.intercalate "\n"
      [ "#include <stdint.h>"
      , "#include <stdlib.h>"
      , "#include <stdio.h>"
      , "#include \"gen.h\""
      , "int main(void) {"
      , "  uint8_t *pool64 = (uint8_t *)aligned_alloc(4096, 65536);"
      , "  uint8_t *pool20 = (uint8_t *)aligned_alloc(4096, 20480);"
      , "  uint8_t map_buf[32] = {0};"
      , "  uint64_t r1 = fxmap_u8_u32_p0_stress("
      , "      (uint64_t)(uintptr_t)map_buf, (uint64_t)(uintptr_t)pool64, 65536ULL, 240U);"
      , "  uint64_t r2 = fxmap_u16_u64_p0_stress("
      , "      (uint64_t)(uintptr_t)map_buf, (uint64_t)(uintptr_t)pool64, 65536ULL, 800U);"
      , "  uint64_t r3 = fxmap_u16_u64_p0_stress("
      , "      (uint64_t)(uintptr_t)map_buf, (uint64_t)(uintptr_t)pool20, 20480ULL, 385U);"
      , "  uint64_t r4 = fxset_u8_p0_stress("
      , "      (uint64_t)(uintptr_t)map_buf, (uint64_t)(uintptr_t)pool64, 65536ULL, 240U);"
      , "  free(pool64);"
      , "  free(pool20);"
      , "  if (r1 != 512ULL || r2 != 2048ULL || r3 != 10384ULL || r4 != 512ULL) {"
      , "    fprintf(stderr, \"bad: %llu %llu %llu %llu\\n\","
      , "        (unsigned long long)r1, (unsigned long long)r2,"
      , "        (unsigned long long)r3, (unsigned long long)r4);"
      , "    return 1;"
      , "  }"
      , "  return 0;"
      , "}"
      ]
    IO.FS.writeFile (dir / "main.c") (mainC ++ "\n")
    let ccOut ← IO.Process.output {
      cmd := "/usr/bin/gcc"
      args :=
        #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
         , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
         , "-I", "LeanQbe/T/Runtime"
         , "-I", dir.toString
         , (dir / "gen.c").toString
         , (dir / "main.c").toString
         , "-o", (dir / "run_test").toString
         ]
    }
    if ccOut.exitCode != 0 then
      throw <| IO.userError s!"ASan/UBSan compile failed:\n{ccOut.stderr}"
    let runOut ← IO.Process.output { cmd := (dir / "run_test").toString, args := #[] }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"ASan/UBSan runtime failed ({runOut.exitCode}):\n{runOut.stderr}"
  finally
    IO.FS.removeDirAll dir

/-! ## 4. Axiom Audit (`<= std3`, `0` unsafe) -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show MetaM Unit from
  checkAllowedAxioms
    [ ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.mod_ct_ok_witness
    , ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.all_doitSafe_witness
    , ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.chacha20Block_concrete_ct_witness
    , ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.chacha20XorCore_concrete_ct_witness
    , ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.poly1305AeadMac_concrete_ct_witness
    , ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.aeadSeal_concrete_ct_witness
    , ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.aeadOpen_concrete_functional_and_ct_witness
    , ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.aeadSeal_overflow_ct_trace
    , ``LeanQbeTest.T.SoundnessP0CryptoGenMapTest.aeadOpen_overflow_ct_trace
    , ``LeanQbe.T.Examples.Crypto.ChaChaPoly.chaChaPolyMod_ct_ok
    , ``LeanQbe.T.Examples.Crypto.ChaChaPoly.aeadOpen_functional_and_ct
    ]

end

#assert_std3 mod_ct_ok_witness
#assert_std3 all_doitSafe_witness
#assert_std3 chacha20Block_concrete_ct_witness
#assert_std3 chacha20XorCore_concrete_ct_witness
#assert_std3 poly1305AeadMac_concrete_ct_witness
#assert_std3 aeadSeal_concrete_ct_witness
#assert_std3 aeadOpen_concrete_functional_and_ct_witness
#assert_std3 aeadSeal_overflow_ct_trace
#assert_std3 aeadOpen_overflow_ct_trace

end LeanQbeTest.T.SoundnessP0CryptoGenMapTest
