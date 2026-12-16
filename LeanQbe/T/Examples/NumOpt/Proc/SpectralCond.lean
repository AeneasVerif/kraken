/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.SpectralCond
public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Compositional
public import LeanQbe.T.Examples.NumOpt.Proc.DualShard
public import LeanQbe.T.Examples.NumOpt.Proc.L0CardChecker
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proc.SpectralCond`: Arch-Free Verified Spectral Conditioner Procedures (`<= std3`)

Packages the closed `40`-function verified Spectral Conditioner unit (`iv64.h` `18` fns +
`bwen_spectral_cond.h` `22` fns) as an arch-free `QbeUnit`, `@[interp_realization]`, and two
`NativeProc`s compatible with BOTH `InterpVM` and closed x86-64 `byteSem` JIT:

1. **`bwenSpectralApplyProc`** (`bwen_spectral_apply_banded_bytes`):
   Applies a caller-supplied `SPC1` banded lower-triangular operator `(L, w, M)` to `BWN1` `(X, y)`,
   certifies `WeightsCapValid`, `‖L L^T - M‖_F ≤ chol_err_hi`, `‖X̃ - L^T diag(w) X‖_F ≤ ax_hi`,
   and `‖ỹ - L^T diag(w) y‖_2 ≤ ay_hi` via outward-rounded `iv64.h` arithmetic, and emits a
   standard `BWN1` buffer `Ptilde` with `SameRegAndBox P Ptilde`.
2. **`bwenSpectralCondProc`** (`bwen_spectral_cond_apply_bytes`):
   Constructs the `2.5×`-capped `D_σ^{-1}` + spike mask + `AR(8)` Levinson–Durbin whitener +
   Schmid `MS`/`MS1` (`k=0,1,2`) linear-extrapolated filters + Wiener weights + banded Cholesky
   factor `L` in zero-`malloc` C0, stores `spc1_len` and `spc1_out` concretely into `work`, and
   verifies + emits the conditioned `BWN1` payload through `bwen_spectral_apply_banded_bytes`.

Top-level arch-free theorems (`<= std3`, `0` `sorry`):
- `bwen_spectral_apply_sound` & `bwen_spectral_cond_sound`
- `bwen_spectral_apply_dual_shard_e2e_archimedean` &
  `bwen_spectral_cond_dual_shard_e2e_archimedean`
- `bwen_spectral_apply_l0c1_rashomon_e2e_archimedean` &
  `bwen_spectral_cond_l0c1_rashomon_e2e_archimedean`
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Compositional
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.SpectralCond
open LeanQbe.T.Examples.GrindCheckers.Common

public section

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified `40`-function QBE unit for `iv64.h` + `bwen_spectral_cond.h`. -/
@[expose] public def bwenSpectralCondUnit : QbeUnit :=
  ⟨Src.Spectral.bwenSpectralCondMod, bwenSpectralCondEnv, bwenSpectralCondModule_ok⟩

/-- Certified interpreter realization of `bwenSpectralCondUnit`. -/
@[expose, interp_realization] public def bwenSpectralCondInterpReal :
    InterpRealization bwenSpectralCondUnit :=
  InterpRealization.ofUnit bwenSpectralCondUnit rfl

/-! ## 2. ABI, Arena Domain, & Byte-Level Postconditions -/

/-- 6-argument ABI for `bwen_spectral_apply_banded_bytes` & `bwen_spectral_cond_apply_bytes`. -/
@[expose] public def bwenSpectralCondAbi (workLen outLen : Nat) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenSpectralCondDom (workLen outLen : Nat) : NativeDom :=
  nativeArenaDom (bwenSpectralCondAbi workLen outLen) maxNativeArenaBytes

/-- Byte-level postcondition for EXPORT 1 (`bwen_spectral_apply_banded_bytes`). -/
@[expose] public def bwenSpectralApplyPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenSpectralApplyWitness ins[0] ins[1] wb')

/-- Byte-level postcondition for EXPORT 2 (`bwen_spectral_cond_apply_bytes`). -/
@[expose] public def bwenSpectralCondPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenSpectralCondWitness ins[0] wb')

/-! ## 3. Arch-Free `QbeCallSpec` & `NativeProc` Packaging -/

private theorem bwen_spectral_apply_mem :
    Src.Spectral.bwen_spectral_apply_banded_bytes ∈ bwenSpectralCondUnit.mod.fns := by
  change Src.Spectral.bwen_spectral_apply_banded_bytes ∈ Src.Spectral.bwenSpectralCondMod.fns
  rw [bwenSpectralCondFns_eq]
  simp [spectralCondFns]

private theorem bwen_spectral_cond_mem :
    Src.Spectral.bwen_spectral_cond_apply_bytes ∈ bwenSpectralCondUnit.mod.fns := by
  change Src.Spectral.bwen_spectral_cond_apply_bytes ∈ Src.Spectral.bwenSpectralCondMod.fns
  rw [bwenSpectralCondFns_eq]
  simp [spectralCondFns]

private theorem sc_sep_rearr5 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  rw [sep_comm (A ⋆ B) (C ⋆ D), sep_assoc (C ⋆ D) (A ⋆ B) E, sep_assoc C D ((A ⋆ B) ⋆ E),
    ← sep_assoc D (A ⋆ B) E, ← sep_assoc D A B]

private theorem bwenSpectralCondEnv_wp_apply :
    ∀ xs m Q X, bwenSpectralApplyBandedBytesSpec xs m Q X →
      Func.wp bwenSpectralCondEnv Src.Spectral.bwen_spectral_apply_banded_bytes_body xs m Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem bwen_spectral_apply_mem
  have hfn := (bwenSpectralCondModule_ok.fnsOk pre
    Src.Spectral.bwen_spectral_apply_banded_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenSpectralCondEnv_has_apply_banded xs m Q X hs)

private theorem bwenSpectralCondEnv_wp_cond :
    ∀ xs m Q X, bwenSpectralCondApplyBytesSpec xs m Q X →
      Func.wp bwenSpectralCondEnv Src.Spectral.bwen_spectral_cond_apply_bytes_body xs m Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem bwen_spectral_cond_mem
  have hfn := (bwenSpectralCondModule_ok.fnsOk pre
    Src.Spectral.bwen_spectral_cond_apply_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenSpectralCondEnv_has_cond_apply xs m Q X hs)

/-- Arch-free `QbeCallSpec` for EXPORT 1 (`bwen_spectral_apply_banded_bytes`). -/
public theorem bwenSpectralApply_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    QbeCallSpec bwenSpectralCondUnit "bwen_spectral_apply_banded_bytes"
      (bwenSpectralCondAbi workLen outLen) (bwenSpectralCondDom workLen outLen)
      (bwenSpectralApplyPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.Spectral.bwen_spectral_apply_banded_bytes_body) hout
    bwen_spectral_apply_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenSpectralCondEnv_wp_apply _ _ _ _
    ⟨ins[0], ins[1], List.replicate workLen 0, R, hm,
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hok =>
        ⟨wb'.take outLen,
          bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
            bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
          by rw [List.length_take, hwbL, List.length_replicate]; exact Nat.min_eq_left hout,
          by
            have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
            rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
            dsimp only [bytes] at hmOut ⊢
            rw [hsp, sc_sep_rearr5] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Arch-free `QbeCallSpec` for EXPORT 2 (`bwen_spectral_cond_apply_bytes`). -/
public theorem bwenSpectralCond_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    QbeCallSpec bwenSpectralCondUnit "bwen_spectral_cond_apply_bytes"
      (bwenSpectralCondAbi workLen outLen) (bwenSpectralCondDom workLen outLen)
      (bwenSpectralCondPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.Spectral.bwen_spectral_cond_apply_bytes_body) hout
    bwen_spectral_cond_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenSpectralCondEnv_wp_cond _ _ _ _
    ⟨ins[0], ins[1], List.replicate workLen 0, R, hm,
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hok =>
        ⟨wb'.take outLen,
          bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
            bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
          by rw [List.length_take, hwbL, List.length_replicate]; exact Nat.min_eq_left hout,
          by
            have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
            have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
            rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
            dsimp only [bytes] at hmOut ⊢
            rw [hsp, sc_sep_rearr5] at hmOut
            exact hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Packaged `NativeProc` for EXPORT 1 (`bwen_spectral_apply_banded_bytes`). -/
@[expose] public def bwenSpectralApplyProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenSpectralCondUnit
  fn := "bwen_spectral_apply_banded_bytes"
  abi := bwenSpectralCondAbi workLen outLen
  dom := bwenSpectralCondDom workLen outLen
  post := bwenSpectralApplyPost outLen
  spec := bwenSpectralApply_callSpec workLen outLen hout

/-- Packaged `NativeProc` for EXPORT 2 (`bwen_spectral_cond_apply_bytes`). -/
@[expose] public def bwenSpectralCondProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenSpectralCondUnit
  fn := "bwen_spectral_cond_apply_bytes"
  abi := bwenSpectralCondAbi workLen outLen
  dom := bwenSpectralCondDom workLen outLen
  post := bwenSpectralCondPost outLen
  spec := bwenSpectralCond_callSpec workLen outLen hout

/-! ## 4. Direct Soundness & End-to-End Compositional Transfer (`<= std3`) -/

private theorem applyWitness_of_take {pb cb wb' : List UInt8} {outLen : Nat}
    (h : BwenSpectralApplyWitness pb cb wb') (hout : spcOutHdrBytes + pb.length ≤ outLen) :
    BwenSpectralApplyWitness pb cb (wb'.take outLen) := by
  obtain ⟨pws, cws, ows, outPws, P, Ptilde, hN, hsame, b, cflags, capBit, tolBit,
    cholHiBit, axHiBit, ayHiBit, maxRowBit, lws, wws, mws,
    hpB, hcB, howsB, houtB, hfit, hrest⟩ := h
  refine ⟨pws, cws, ows, outPws, P, Ptilde, hN, hsame, b, cflags, capBit, tolBit,
    cholHiBit, axHiBit, ayHiBit, maxRowBit, lws, wws, mws,
    hpB, hcB, ?_, ?_, ?_, hrest⟩
  · rw [List.take_take, Nat.min_eq_left (by omega)]; exact howsB
  · rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact houtB
  · rw [List.length_take]; omega

/-- **Arch-Free Soundness — EXPORT 1 (`bwen_spectral_apply_banded_bytes`, `<= std3`):**
Returning `obs.rc = 1#64` directly certifies `BwenSpectralApplyWitness ins[0] ins[1] outBs` on the
observable output bytes `outBs` (whenever `64 + ins[0].length ≤ outLen`). -/
public theorem bwen_spectral_apply_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs} (hi : 1 < ins.size)
    (houtFit : spcOutHdrBytes + ins[0].length ≤ outLen)
    (hret : (bwenSpectralApplyProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ outBs : List UInt8, obs.outs = #[outBs] ∧
      BwenSpectralApplyWitness ins[0] ins[1] outBs := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ :=
    hret.2 _ (bwenSpectralApply_callSpec workLen outLen hout)
  exact ⟨outBs, houts, houtEq ▸ applyWitness_of_take (hW hrc hi) houtFit⟩

/-- **Arch-Free Soundness — EXPORT 2 (`bwen_spectral_cond_apply_bytes`, `<= std3`):**
Returning `obs.rc = 1#64` yields the concrete `SPC1` operator bytes `spc1Bs` bound at offset
`64 + ins[0].length + 8` inside `wb'` (and inside `outBs` whenever `outLen` covers it) together
with `BwenSpectralApplyWitness ins[0] spc1Bs (outBs.take (64 + ins[0].length))`. -/
public theorem bwen_spectral_cond_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs} (hi : 1 < ins.size)
    (houtFit : spcOutHdrBytes + ins[0].length ≤ outLen)
    (hret : (bwenSpectralCondProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    let outBytes := spcOutHdrBytes + ins[0].length
    ∃ (outBs wb' : List UInt8) (lenWord : BitVec 64) (spc1Bs : List UInt8),
      obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
      outBytes + 8 + lenWord.toNat ≤ wb'.length ∧
      bytes64 [lenWord] = (wb'.drop outBytes).take 8 ∧
      spc1Bs = (wb'.drop (outBytes + 8)).take lenWord.toNat ∧
      BwenSpectralApplyWitness ins[0] spc1Bs (outBs.take outBytes) := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ :=
    hret.2 _ (bwenSpectralCond_callSpec workLen outLen hout)
  obtain ⟨lenWord, spc1Bs, hfit, hlenB, hspcB, hApp⟩ := hW hrc hi
  refine ⟨outBs, wb', lenWord, spc1Bs, houts, houtEq, hfit, hlenB, hspcB, ?_⟩
  rw [houtEq, List.take_take, Nat.min_eq_left houtFit]
  exact hApp

/-- **Arch-Free End-to-End `SpectralCond` (EXPORT 1) → `DualShard` (`[ArchimedeanField R]`,
`<= std3`):** -/
public theorem bwen_spectral_apply_dual_shard_e2e_archimedean {R : Type u} [ArchimedeanField R]
    {workSc outSc workDs outDs : Nat}
    {houtSc : outSc ≤ workSc} {houtDs : outDs ≤ workDs}
    {insSc insDs : NativeInputs} {obsSc obsDs : NativeObs}
    (hiSc : 1 < insSc.size) (hiDs : 1 < insDs.size)
    (houtFitSc : spcOutHdrBytes + insSc[0].length ≤ outSc)
    {pws cws dsCws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = insSc[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = insSc[1]) (hdsBytes : bytes64 dsCws = insDs[1])
    (hretSc : (bwenSpectralApplyProc workSc outSc houtSc).Returns insSc obsSc)
    (hrcSc : obsSc.rc = 1#64)
    (hretDs : (bwenDualShardSingleProc workDs outDs houtDs).Returns insDs obsDs)
    (hrcDs : obsDs.rc = 1#64)
    (hPipe : ∀ outBsSc, obsSc.outs = #[outBsSc] →
      insDs[0] = (outBsSc.drop spcOutHdrBytes).take insSc[0].length)
    (S : SpectralStack P.n)
    (hHasM : spcHasNormalM (cws.getD 4 0#64) = true)
    (hNoW : spcHasWeights (cws.getD 4 0#64) = false)
    (hM :
      let b := (cws.getD 3 0#64).toNat
      let offM := 8 + (b + 1) * P.n
      decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hBounds :
      let b := (cws.getD 3 0#64).toNat
      let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
      ∀ β : Fin P.p → R, P.BoxFeasR β →
        normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
        normSqR (L.applyLTR (P.resR β)) ≤ sqR RL) :
    ∃ (outBsSc : List UInt8) (ows : List (BitVec 64)) (sHatR : Fin P.effNg → R),
      obsSc.outs = #[outBsSc] ∧
      bytes64 ows = outBsSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (dsCws.getD 0 0#64)
      let βHatR : Fin P.p → R :=
        fun j => ofRat (f64ValRat (((dsCws.drop 2).take P.p).getD j.val 0#64))
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      P.BoxFeasR βHatR ∧ P.NormBoundsR βHatR sHatR ∧
      ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
        unifiedMultiSpectralObjR P S βHatR sHatR - unifiedMultiSpectralObjR P S β' s' ≤
          ofRat tol + ofRat 2 * δHalf := by
  obtain ⟨outBsSc, houtsSc, hSc⟩ :=
    bwen_spectral_apply_sound workSc outSc houtSc hiSc houtFitSc hretSc hrcSc
  have hpostDs := NativeProc.post_of_returns hretDs
  obtain ⟨_, wbDs, _, _, hDs⟩ := hpostDs.2 hrcDs hiDs
  rw [hPipe outBsSc houtsSc] at hDs
  obtain ⟨ows, sHatR, howsB, howL, hrest⟩ :=
    spectral_cond_dual_shard_e2e_archimedean (R := R) hpBytes hdecP hcBytes hdsBytes hSc hDs
      S hHasM hNoW hM hRr hRL hRβ hBounds
  exact ⟨outBsSc, ows, sHatR, houtsSc, howsB, howL, hrest⟩

/-- **Arch-Free End-to-End `SpectralCond` (EXPORT 2) → `DualShard` (`[ArchimedeanField R]`,
`<= std3`):** -/
public theorem bwen_spectral_cond_dual_shard_e2e_archimedean {R : Type u} [ArchimedeanField R]
    {workSc outSc workDs outDs : Nat}
    {houtSc : outSc ≤ workSc} {houtDs : outDs ≤ workDs}
    {insSc insDs : NativeInputs} {obsSc obsDs : NativeObs}
    (hiSc : 1 < insSc.size) (hiDs : 1 < insDs.size)
    (houtFitSc : spcOutHdrBytes + insSc[0].length ≤ outSc)
    {pws dsCws : List (BitVec 64)} {P : UnifiedProb}
    (hpBytes : bytes64 pws = insSc[0]) (hdecP : decodeProbWords pws = some P)
    (hdsBytes : bytes64 dsCws = insDs[1])
    (hretSc : (bwenSpectralCondProc workSc outSc houtSc).Returns insSc obsSc)
    (hrcSc : obsSc.rc = 1#64)
    (hretDs : (bwenDualShardSingleProc workDs outDs houtDs).Returns insDs obsDs)
    (hrcDs : obsDs.rc = 1#64)
    (hPipe : ∀ outBsSc, obsSc.outs = #[outBsSc] →
      insDs[0] = (outBsSc.drop spcOutHdrBytes).take insSc[0].length)
    (S : SpectralStack P.n)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hEmitted : ∀ (cws : List (BitVec 64)) (wbSc : List UInt8) (lenWord : BitVec 64),
      obsSc.outs = #[wbSc.take outSc] →
      bytes64 [lenWord] = (wbSc.drop (spcOutHdrBytes + insSc[0].length)).take 8 →
      bytes64 cws = (wbSc.drop (spcOutHdrBytes + insSc[0].length + 8)).take lenWord.toNat →
      spcHasNormalM (cws.getD 4 0#64) = true ∧
      spcHasWeights (cws.getD 4 0#64) = false ∧
      (let b := (cws.getD 3 0#64).toNat
       let offM := 8 + (b + 1) * P.n
       decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat) ∧
      (let b := (cws.getD 3 0#64).toNat
       let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
       ∀ β : Fin P.p → R, P.BoxFeasR β →
         normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
         normSqR (L.applyLTR (P.resR β)) ≤ sqR RL)) :
    ∃ (outBsSc : List UInt8) (ows : List (BitVec 64)) (sHatR : Fin P.effNg → R),
      obsSc.outs = #[outBsSc] ∧
      bytes64 ows = outBsSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (dsCws.getD 0 0#64)
      let βHatR : Fin P.p → R :=
        fun j => ofRat (f64ValRat (((dsCws.drop 2).take P.p).getD j.val 0#64))
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      P.BoxFeasR βHatR ∧ P.NormBoundsR βHatR sHatR ∧
      ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R), P.BoxFeasR β' → P.NormBoundsR β' s' →
        unifiedMultiSpectralObjR P S βHatR sHatR - unifiedMultiSpectralObjR P S β' s' ≤
          ofRat tol + ofRat 2 * δHalf := by
  obtain ⟨outBsSc, wbSc, lenWord, spc1Bs, houtsSc, houtEq, _, hlenB, hspcB, hSc⟩ :=
    bwen_spectral_cond_sound workSc outSc houtSc hiSc houtFitSc hretSc hrcSc
  have ⟨_, cws, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcB, _⟩ := hSc
  obtain ⟨hHasM, hNoW, hM, hBounds⟩ :=
    hEmitted cws wbSc lenWord (houtEq ▸ houtsSc) hlenB (hcB.trans hspcB)
  have hpostDs := NativeProc.post_of_returns hretDs
  obtain ⟨_, wbDs, _, _, hDs⟩ := hpostDs.2 hrcDs hiDs
  have hPipe' : insDs[0] = ((outBsSc.take (spcOutHdrBytes + insSc[0].length)).drop
      spcOutHdrBytes).take insSc[0].length := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    exact hPipe outBsSc houtsSc
  rw [hPipe'] at hDs
  obtain ⟨ows, sHatR, howsB, howL, hrest⟩ :=
    spectral_cond_dual_shard_e2e_archimedean (R := R) hpBytes hdecP hcB hdsBytes hSc hDs
      S hHasM hNoW hM hRr hRL hRβ hBounds
  rw [List.take_take, Nat.min_eq_left (by omega)] at howsB
  exact ⟨outBsSc, ows, sHatR, houtsSc, howsB, howL, hrest⟩

/-- **Arch-Free End-to-End `SpectralCond` (EXPORT 1) → `L0C1` Top-`M` Rashomon
(`[ArchimedeanField R]`, `<= std3`):** -/
public theorem bwen_spectral_apply_l0c1_rashomon_e2e_archimedean {R : Type u} [ArchimedeanField R]
    {workSc outSc workL0 outL0 : Nat}
    {houtSc : outSc ≤ workSc} {houtL0 : outL0 ≤ workL0}
    {insSc insL0 : NativeInputs} {obsSc obsL0 : NativeObs}
    (hiSc : 1 < insSc.size) (hiL0 : 1 < insL0.size)
    (houtFitSc : spcOutHdrBytes + insSc[0].length ≤ outSc)
    {pws cws l0Cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = insSc[0]) (hdecP : decodeProbWords pws = some P)
    (hcBytes : bytes64 cws = insSc[1]) (hl0Bytes : bytes64 l0Cws = insL0[1])
    (hpoolM : poolM = l0c1PoolM (l0Cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (l0Cws.getD 3 0#64) = false)
    (houtFitL0 : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outL0)
    (hretSc : (bwenSpectralApplyProc workSc outSc houtSc).Returns insSc obsSc)
    (hrcSc : obsSc.rc = 1#64)
    (hretL0 : (bwenL0CardCheckerProc workL0 outL0 houtL0).Returns insL0 obsL0)
    (hrcL0 : obsL0.rc = 1#64)
    (hPipe : ∀ outBsSc, obsSc.outs = #[outBsSc] →
      insL0[0] = (outBsSc.drop spcOutHdrBytes).take insSc[0].length)
    (S : SpectralStack P.n)
    (hHasM : spcHasNormalM (cws.getD 4 0#64) = true)
    (hNoW : spcHasWeights (cws.getD 4 0#64) = false)
    (hM :
      let b := (cws.getD 3 0#64).toNat
      let offM := 8 + (b + 1) * P.n
      decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurvPt : ∀ (outPws : List (BitVec 64)) (Ptilde : UnifiedProb),
      bytes64 outPws = insL0[0] → decodeProbWords outPws = some Ptilde →
      ∀ j : Fin Ptilde.p, 0 < finSum (fun i => ratSq (Ptilde.X i j)) + Ptilde.rho j)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hBounds :
      let b := (cws.getD 3 0#64).toNat
      let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
      let flagsBit := l0Cws.getD 3 0#64
      let kBit := l0Cws.getD 4 0#64
      let dminBit := l0Cws.getD 5 0#64
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      ∀ β : Fin P.p → R, ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
        normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
        normSqR (L.applyLTR (P.resR β)) ≤ sqR RL) :
    ∃ (outBsSc outBsL0 : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      obsSc.outs = #[outBsSc] ∧ obsL0.outs = #[outBsL0] ∧
      bytes64 ows = outBsSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      bytes64 pHiWs = (outBsL0.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBsL0.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (l0Cws.getD 2 0#64)
      let flagsBit := l0Cws.getD 3 0#64
      let kBit := l0Cws.getD 4 0#64
      let dminBit := l0Cws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (l0Cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      let poolBetaR : Nat → Fin P.p → R := fun a j => ofRat (pool.beta a j)
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      (∀ a : Nat, a < poolLen →
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId (poolBetaR a)) ∧
      (∀ β' : Fin P.p → R,
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
        (∀ a : Nat, a < poolLen → ¬ suppEqR β' (poolBetaR a)) →
        poolLen = poolM ∧ 0 < poolM ∧
          unifiedL0MultiObjR P lam0 S (poolBetaR (poolM - 1)) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) ∧
      (∀ a : Nat, a < poolLen →
        ∀ β' : Fin P.p → R,
          ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          suppEqR β' (poolBetaR a) →
          unifiedL0MultiObjR P lam0 S (poolBetaR a) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) := by
  obtain ⟨outBsSc, houtsSc, hSc⟩ :=
    bwen_spectral_apply_sound workSc outSc houtSc hiSc houtFitSc hretSc hrcSc
  obtain ⟨_, outBsL0, wbL0, houtsL0, houtEqL0, hWL0⟩ :=
    hretL0.2 _ (bwenL0CardChecker_callSpec workL0 outL0 houtL0)
  have hL0 := hWL0 hrcL0 hiL0
  have hPipeEq := hPipe outBsSc houtsSc
  rw [hPipeEq] at hL0
  obtain ⟨ows, pHiWs, pBetaWs, poolLen, howsB, howL, hpHiB, hpBetaB, hrest⟩ :=
    spectral_cond_l0c1_rashomon_e2e_archimedean (R := R) hpBytes hdecP hcBytes hl0Bytes hpoolM
      hNoShard hSc hL0 S hHasM hNoW hM loVal hiVal hlo hhi
      (fun outPws Ptilde hB hD => hcurvPt outPws Ptilde (hB.trans hPipeEq.symm) hD)
      hRr hRL hRβ hBounds
  refine ⟨outBsSc, outBsL0, ows, pHiWs, pBetaWs, poolLen, houtsSc, houtsL0, howsB, howL, ?_, ?_,
    hrest⟩
  · rw [houtEqL0, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hpHiB
  · rw [houtEqL0, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hpBetaB

/-- **Arch-Free End-to-End `SpectralCond` (EXPORT 2) → `L0C1` Top-`M` Rashomon
(`[ArchimedeanField R]`, `<= std3`):** -/
public theorem bwen_spectral_cond_l0c1_rashomon_e2e_archimedean {R : Type u} [ArchimedeanField R]
    {workSc outSc workL0 outL0 : Nat}
    {houtSc : outSc ≤ workSc} {houtL0 : outL0 ≤ workL0}
    {insSc insL0 : NativeInputs} {obsSc obsL0 : NativeObs}
    (hiSc : 1 < insSc.size) (hiL0 : 1 < insL0.size)
    (houtFitSc : spcOutHdrBytes + insSc[0].length ≤ outSc)
    {pws l0Cws : List (BitVec 64)} {P : UnifiedProb} {poolM : Nat}
    (hpBytes : bytes64 pws = insSc[0]) (hdecP : decodeProbWords pws = some P)
    (hl0Bytes : bytes64 l0Cws = insL0[1])
    (hpoolM : poolM = l0c1PoolM (l0Cws.getD 3 0#64))
    (hNoShard : l0c1IsSharded (l0Cws.getD 3 0#64) = false)
    (houtFitL0 : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outL0)
    (hretSc : (bwenSpectralCondProc workSc outSc houtSc).Returns insSc obsSc)
    (hrcSc : obsSc.rc = 1#64)
    (hretL0 : (bwenL0CardCheckerProc workL0 outL0 houtL0).Returns insL0 obsL0)
    (hrcL0 : obsL0.rc = 1#64)
    (hPipe : ∀ outBsSc, obsSc.outs = #[outBsSc] →
      insL0[0] = (outBsSc.drop spcOutHdrBytes).take insSc[0].length)
    (S : SpectralStack P.n)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurvPt : ∀ (outPws : List (BitVec 64)) (Ptilde : UnifiedProb),
      bytes64 outPws = insL0[0] → decodeProbWords outPws = some Ptilde →
      ∀ j : Fin Ptilde.p, 0 < finSum (fun i => ratSq (Ptilde.X i j)) + Ptilde.rho j)
    {Rr RL Rβ : R} (hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hEmitted : ∀ (cws : List (BitVec 64)) (wbSc : List UInt8) (lenWord : BitVec 64),
      obsSc.outs = #[wbSc.take outSc] →
      bytes64 [lenWord] = (wbSc.drop (spcOutHdrBytes + insSc[0].length)).take 8 →
      bytes64 cws = (wbSc.drop (spcOutHdrBytes + insSc[0].length + 8)).take lenWord.toNat →
      spcHasNormalM (cws.getD 4 0#64) = true ∧
      spcHasWeights (cws.getD 4 0#64) = false ∧
      (let b := (cws.getD 3 0#64).toNat
       let offM := 8 + (b + 1) * P.n
       decodeSymBandMat P.n b ((cws.drop offM).take ((b + 1) * P.n)) = S.normalMat) ∧
      (let b := (cws.getD 3 0#64).toNat
       let L := decodeLowerBand P.n b ((cws.drop 8).take ((b + 1) * P.n))
       let flagsBit := l0Cws.getD 3 0#64
       let kBit := l0Cws.getD 4 0#64
       let dminBit := l0Cws.getD 5 0#64
       let compId : Fin P.p → Nat := fun j =>
         if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
         else 0
       ∀ β : Fin P.p → R, ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β →
         normSqR β ≤ sqR Rβ ∧ normSqR (P.resR β) ≤ sqR Rr ∧
         normSqR (L.applyLTR (P.resR β)) ≤ sqR RL)) :
    ∃ (outBsSc outBsL0 : List UInt8) (ows pHiWs pBetaWs : List (BitVec 64)) (poolLen : Nat),
      obsSc.outs = #[outBsSc] ∧ obsL0.outs = #[outBsL0] ∧
      bytes64 ows = outBsSc.take spcOutHdrBytes ∧ ows.length = 8 ∧
      bytes64 pHiWs = (outBsL0.drop bwenOutHdrBytes).take (8 * poolM) ∧
      bytes64 pBetaWs = (outBsL0.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
      1 ≤ poolLen ∧ poolLen ≤ poolM ∧
      let εChol : Rat := f64ValRat (ows.getD 1 0#64)
      let εX : Rat := f64ValRat (ows.getD 2 0#64)
      let εY : Rat := f64ValRat (ows.getD 3 0#64)
      let tol : Rat := f64ValRat (l0Cws.getD 2 0#64)
      let flagsBit := l0Cws.getD 3 0#64
      let kBit := l0Cws.getD 4 0#64
      let dminBit := l0Cws.getD 5 0#64
      let lam0 : RVec P.p := fun j => f64ValRat (l0Cws.getD (l0c1HdrWords + j.val) 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist flagsBit then (l0Cws.getD (l0c1HdrWords + P.p + j.val) 0#64).toNat
        else 0
      let pool := decodePool P.p pHiWs pBetaWs poolLen
      let poolBetaR : Nat → Fin P.p → R := fun a j => ofRat (pool.beta a j)
      let δApp : R := ofRat εY + ofRat εX * Rβ
      let δHalf : R :=
        δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr)
      (∀ a : Nat, a < poolLen →
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId (poolBetaR a)) ∧
      (∀ β' : Fin P.p → R,
        ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
        (∀ a : Nat, a < poolLen → ¬ suppEqR β' (poolBetaR a)) →
        poolLen = poolM ∧ 0 < poolM ∧
          unifiedL0MultiObjR P lam0 S (poolBetaR (poolM - 1)) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) ∧
      (∀ a : Nat, a < poolLen →
        ∀ β' : Fin P.p → R,
          ScL0C1FeasR P flagsBit kBit.toNat (f64ValRat dminBit) compId β' →
          suppEqR β' (poolBetaR a) →
          unifiedL0MultiObjR P lam0 S (poolBetaR a) -
            unifiedL0MultiObjR P lam0 S β' ≤ ofRat tol + ofRat 2 * δHalf) := by
  obtain ⟨outBsSc, wbSc, lenWord, spc1Bs, houtsSc, houtEq, _, hlenB, hspcB, hSc⟩ :=
    bwen_spectral_cond_sound workSc outSc houtSc hiSc houtFitSc hretSc hrcSc
  have ⟨_, cws, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcB, _⟩ := hSc
  obtain ⟨hHasM, hNoW, hM, hBounds⟩ :=
    hEmitted cws wbSc lenWord (houtEq ▸ houtsSc) hlenB (hcB.trans hspcB)
  obtain ⟨_, outBsL0, wbL0, houtsL0, houtEqL0, hWL0⟩ :=
    hretL0.2 _ (bwenL0CardChecker_callSpec workL0 outL0 houtL0)
  have hL0 := hWL0 hrcL0 hiL0
  have hPipe' : insL0[0] = ((outBsSc.take (spcOutHdrBytes + insSc[0].length)).drop
      spcOutHdrBytes).take insSc[0].length := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    exact hPipe outBsSc houtsSc
  rw [hPipe'] at hL0
  obtain ⟨ows, pHiWs, pBetaWs, poolLen, howsB, howL, hpHiB, hpBetaB, hrest⟩ :=
    spectral_cond_l0c1_rashomon_e2e_archimedean (R := R) hpBytes hdecP hcB hl0Bytes hpoolM
      hNoShard hSc hL0 S hHasM hNoW hM loVal hiVal hlo hhi
      (fun outPws Ptilde hB hD => hcurvPt outPws Ptilde (hB.trans hPipe'.symm) hD)
      hRr hRL hRβ hBounds
  rw [List.take_take, Nat.min_eq_left (by omega)] at howsB
  refine ⟨outBsSc, outBsL0, ows, pHiWs, pBetaWs, poolLen, houtsSc, houtsL0, howsB, howL, ?_, ?_,
    hrest⟩
  · rw [houtEqL0, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hpHiB
  · rw [houtEqL0, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hpBetaB

#assert_std3 bwenSpectralCondUnit
#assert_std3 bwenSpectralCondInterpReal
#assert_std3 bwenSpectralApply_callSpec
#assert_std3 bwenSpectralCond_callSpec
#assert_std3 bwenSpectralApplyProc
#assert_std3 bwenSpectralCondProc
#assert_std3 bwen_spectral_apply_sound
#assert_std3 bwen_spectral_cond_sound
#assert_std3 bwen_spectral_apply_dual_shard_e2e_archimedean
#assert_std3 bwen_spectral_cond_dual_shard_e2e_archimedean
#assert_std3 bwen_spectral_apply_l0c1_rashomon_e2e_archimedean
#assert_std3 bwen_spectral_cond_l0c1_rashomon_e2e_archimedean

end

end LeanQbe.T.Examples.NumOpt
