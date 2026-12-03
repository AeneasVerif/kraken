/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.Arisca.Proofs.Full
public import LeanQbe.T.Examples.Arisca.Proofs.FullNv
import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free Verified ARiSCA Checker Native Procedure (`LeanQbe.T.Examples.Native.AriscaCheck`)

Portable, ISA-free (`0` x86-64 / AArch64 imports, `<= std3`) QBE-IR standalone `45`-function
ARiSCA ART v1.5 checker packaged once as a `QbeUnit`, `InterpRealization`, and `NativeProc`:
- `ariscaUnit`: verified `45`-function `QbeUnit` (`ariscaModule`, `ariscaEnv`, `ariscaModule_ok`).
- `ariscaInterpReal`: `@[interp_realization]` certified `InterpRealization ariscaUnit`.
- `ariscaAbi`, `ariscaDom`, `ariscaPost`: single arch-free byte-buffer ABI (`aigBytes`, `artBytes`,
  scratch `work`), length-only domain, and circuit soundness postcondition (`0#64` reject or
  `20#64` accept witnessing `parseAig ... = some g ∧ ariscaCircuitProp ... g`).
- `arisca_callSpec`, `ariscaProc`: proved once at the QBE-IR level for every scratch length
  `workLen`, shared by both x86-64 and AArch64 realizations without any per-arch obligation.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaCheck

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Build.CertCommon
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.FullNv
open LeanQbe.T.Examples.Arisca.Proofs.Driver

/-- Verified QBE unit for the standalone `45`-function ARiSCA ART v1.5 checker. -/
@[expose] public def ariscaUnit : QbeUnit :=
  ⟨ariscaModule, ariscaEnv, ariscaModule_ok⟩

/-- Certified interpreter realization of `ariscaUnit` (`0` externs, `<= std3`). -/
@[expose, interp_realization] public def ariscaInterpReal : InterpRealization ariscaUnit :=
  InterpRealization.ofUnit ariscaUnit rfl

/-- Byte-buffer C ABI for `arisca_check_bytes(aig_ptr, aig_len, art_ptr, art_len, work_ptr,
work_len)` with zero-initialized mutable scratch `#[workLen]`. -/
@[expose] public def ariscaAbi (workLen : Nat := 16000) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workLen]

/-- Decidable input domain for `arisca_check_bytes` (`aig`, `art`, total arena `≤ 2^40` B). -/
@[expose] public def ariscaDom (workLen : Nat := 16000) : NativeDom :=
  nativeArenaDom (ariscaAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition: returns `0` (reject) or `20` (accept), and `20` certifies that
`ins[0]` parses to an AIG `g` satisfying `ariscaCircuitProp` for `wordAt ins[1] 2`. -/
@[expose] public def ariscaPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 20#64) ∧
  (obs.rc = 20#64 → (h : 1 < ins.size) → ∃ g : Aig,
    parseAig (toNatBytes ins[0]) = some g ∧
    ariscaCircuitProp (BitVec.ofNat 32 (wordAt ins[1] 2)) g)

/-- Arch-free `QbeCallSpec` proof for `arisca_check_bytes` at any scratch length `workLen`. -/
public theorem arisca_callSpec (workLen : Nat := 16000) :
    QbeCallSpec ariscaUnit "arisca_check_bytes" (ariscaAbi workLen) (ariscaDom workLen)
      ariscaPost := by
  refine ⟨arisca_check_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · dsimp only [ariscaUnit, nativeSig, ariscaAbi, NativeAbi.ofArgs, List.toList_toArray, List.map]
    exact ariscaCheckBytesFn_mem
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (ariscaAbi workLen).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (ariscaAbi workLen).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : (ariscaAbi workLen).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, ariscaAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    simpa [ariscaAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
    · simp at hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) (by simp)
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hnwi (p1, b1) (by simp)
        have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) (by simp)
        have haigLen : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hartLen : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hworkLen : (BitVec.ofNat 64 b2.length).toNat = b2.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hm' : (bytes p0 b0 ⋆ bytes p1 b1 ⋆
            region p2 (BitVec.ofNat 64 b2.length).toNat ⋆ arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
          have hreg : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
              region p2 b2.length) m := sep_mono_r (fun _ hf => ⟨b2, rfl, hf.symm⟩) hm
          have hassoc : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
              region p2 b2.length) =
              (bytes p0 b0 ⋆ bytes p1 b1 ⋆ region p2 b2.length ⋆ arenaMem inRest) := by
            rw [sep_assoc (Eq (b0.At p0)), sep_assoc (Eq (b1.At p1)),
                sep_comm (arenaMem inRest) (region p2 b2.length)]
            simp only [bytes, sep_assoc]
          rw [hworkLen]; exact sep_cast hreg hassoc
        have hMain : ∀ xs m Q X, arCheckMainSpec xs m Q X →
            ariscaEnv "ar_check_main" [i64, i64, i64, i64, i64] [.bool] xs m Q X :=
          ariscaEnv_row_at 43
            ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainSpec, true⟩
            (by rfl) (by intro _ _ _ _ h; exact h)
        exact arisca_check_bytes_rc_wp ariscaEnv hMain haigLen hartLen hm'
          (fun ret m' hrc h20 _ => ⟨#[], ArenaReadsOuts.empty, hrc, fun h20' hpos => by
            have hb0 : b0 = ins[0] := hinEq 0 (by omega)
            have hb1 : b1 = ins[1] := hinEq 1 hpos
            rw [← hb0, ← hb1]; exact h20 h20'⟩)
      · simp at hscrLen1

/-- Arch-free `NativeProc` for `arisca_check_bytes` with scratch length `workLen`. -/
@[expose] public def ariscaProc (workLen : Nat := 16000) : NativeProc where
  unit := ariscaUnit
  fn := "arisca_check_bytes"
  abi := ariscaAbi workLen
  dom := ariscaDom workLen
  post := ariscaPost
  spec := arisca_callSpec workLen

private theorem ariscaDom_of_len_le {w : Nat} {a b : List UInt8}
    (ha : a.length ≤ 1000) (hb : b.length ≤ 1000) (hw : w ≤ 1000000) :
    ariscaDom w #[a, b] = true := by
  simp only [ariscaDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, ariscaAbi, NativeAbi.ofArgs], ?_⟩
  simp only [ariscaAbi, NativeAbi.ofArgs, maxNativeArenaBytes, List.toList_toArray,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- Domain validity of the concrete rejecting input pair (`nvAigBytes`, `nvArtBytes`). -/
public theorem ariscaDom_nvReject : ariscaDom 4096 #[nvAigBytes, nvArtBytes] = true :=
  ariscaDom_of_len_le (by simp [nvAigBytes]) (by simp [nvArtBytes]) (by decide)

/-- Domain validity of the concrete `2×2` unsigned multiplier accepting input pair. -/
public theorem ariscaDom_nvMul2 : ariscaDom 16000 #[nvMul2AigBytes, nvMul2ArtBytes] = true :=
  ariscaDom_of_len_le (by simp [nvMul2AigBytes_length]) (by simp [nvMul2ArtBytes_length])
    (by decide)

end LeanQbe.T.Examples.Native.AriscaCheck
