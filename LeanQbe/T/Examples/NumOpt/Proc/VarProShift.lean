/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Entry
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
# `NumOpt.Proc.VarProShift`: Arch-Free Verified `#6 VarPro` `SHF1` Shift Applier (`21` Fns)

Packages the closed `21`-function verified Stage-2 `SHF1` 1D wavelength-shift applier
`bwenVarProShiftUnit` (`18` `iv64.h` primitives + `3` `bwen_varpro_shift_apply.h` functions) as an
arch-free `QbeUnit`, `@[interp_realization]`, and `NativeProc` (`bwenVarProShiftProc`) compatible
with BOTH `InterpVM` and closed x86-64 `byteSem` JIT (`LeanQbe.Attest.runExec`):

- `bwenVarProShiftUnit` / `bwenVarProShiftInterpReal`
- `bwenVarProShift_callSpec` / `bwenVarProShiftProc` (`bwen_varpro_shift_apply_bytes`)
- `bwen_varpro_shift_sound`: arch-free end-to-end soundness tying raw `BWN1` `prob_buf`, 32-byte
  `SHF1` certificate, 64-byte certified output header, and emitted `BWN1` `P_shifted` directly on
  `obs.outs = #[outBs]` (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Entry
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Verified `QbeUnit` & `@[interp_realization]` -/

/-- Closed verified `21`-function QBE unit for `iv64.h` + `bwen_varpro_shift_apply.h`. -/
@[expose] public def bwenVarProShiftUnit : QbeUnit :=
  ⟨Src.Spectral.VarProShift.bwenVarProShiftMod, bwenVarProShiftEnv, bwenVarProShiftModule_ok⟩

/-- Certified interpreter realization of `bwenVarProShiftUnit`. -/
@[expose, interp_realization] public def bwenVarProShiftInterpReal :
    InterpRealization bwenVarProShiftUnit :=
  InterpRealization.ofUnit bwenVarProShiftUnit rfl

/-! ## 2. ABI, Arena Domain, & Byte-Level Postcondition -/

/-- 6-argument ABI for `bwen_varpro_shift_apply_bytes(prob_buf, plen, shf_buf, slen, work,
wlen)`. -/
@[expose] public def bwenVarProShiftAbi (workLen outLen : Nat) : NativeAbi :=
  NativeAbi.buf2Out workLen outLen

@[expose] public def bwenVarProShiftDom (workLen outLen : Nat) : NativeDom :=
  nativeArenaDom (bwenVarProShiftAbi workLen outLen) maxNativeArenaBytes

/-- Byte-level postcondition for `bwen_varpro_shift_apply_bytes`. -/
@[expose] public def bwenVarProShiftPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenVarProShiftWitness ins[0] ins[1] wb')

/-! ## 3. Arch-Free `QbeCallSpec` & `NativeProc` Packaging -/

private theorem bwen_varpro_shift_apply_bytes_mem :
    Src.Spectral.VarProShift.bwen_varpro_shift_apply_bytes ∈ bwenVarProShiftUnit.mod.fns := by
  change Src.Spectral.VarProShift.bwen_varpro_shift_apply_bytes ∈
    Src.Spectral.VarProShift.bwenVarProShiftMod.fns
  rw [bwenVarProShiftFns_eq]
  simp [varProShiftFns]

private theorem vp_sep_rearr5 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  ac_rfl

private theorem bwenVarProShiftEnv_wp_apply_bytes :
    ∀ xs m Q X, bwenVarProShiftApplyBytesSpec xs m Q X →
      Func.wp bwenVarProShiftEnv
        Src.Spectral.VarProShift.bwen_varpro_shift_apply_bytes_body xs m Q X := by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem bwen_varpro_shift_apply_bytes_mem
  have hfn := (bwenVarProShiftModule_ok.fnsOk pre
    Src.Spectral.VarProShift.bwen_varpro_shift_apply_bytes post hsp).2.2
  exact fun xs m Q X hs => hfn xs m Q X (bwenVarProShiftEnv_has_apply_bytes xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_varpro_shift_apply_bytes`. -/
public theorem bwenVarProShift_callSpec (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) :
    QbeCallSpec bwenVarProShiftUnit "bwen_varpro_shift_apply_bytes"
      (bwenVarProShiftAbi workLen outLen) (bwenVarProShiftDom workLen outLen)
      (bwenVarProShiftPost outLen) := by
  refine QbeCallSpec.ofBuf2Out
    (body := Src.Spectral.VarProShift.bwen_varpro_shift_apply_bytes_body) hout
    bwen_varpro_shift_apply_bytes_mem (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hw hm
  unfold maxNativeArenaBytes at h0 h1 hw
  exact bwenVarProShiftEnv_wp_apply_bytes _ _ _ _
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
            dsimp only [bytes] at hmOut ⊢; rw [hsp] at hmOut
            exact (vp_sep_rearr5 (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
              (Eq ((wb'.take outLen).At ps))
              (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen))) R) ▸ hmOut,
          ⟨h01, wb'.take outLen, wb', rfl, rfl, fun hrc _ => hok hrc⟩⟩⟩

/-- Packaged `NativeProc` for `bwen_varpro_shift_apply_bytes`. -/
@[expose] public def bwenVarProShiftProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenVarProShiftUnit
  fn := "bwen_varpro_shift_apply_bytes"
  abi := bwenVarProShiftAbi workLen outLen
  dom := bwenVarProShiftDom workLen outLen
  post := bwenVarProShiftPost outLen
  spec := bwenVarProShift_callSpec workLen outLen hout

/-! ## 4. Witness Transfer to `outBs` & Arch-Free Soundness (`<= std3`) -/

/-- Restricts a `BwenVarProShiftWitness` on `wb'` to its prefix `outBs = wb'.take outLen` whenever
`outLen` covers the 64-byte header + shifted `BWN1` payload (`shf1OutHdrBytes + pb.length`). -/
public theorem bwenVarProShiftWitness_take {pb sb wb' : List UInt8} {outLen : Nat}
    (houtFit : shf1OutHdrBytes + pb.length ≤ outLen)
    (hW : BwenVarProShiftWitness pb sb wb') :
    BwenVarProShiftWitness pb sb (wb'.take outLen) := by
  obtain ⟨pws, sws, ows, outPws, P, Psh, hN, hsame, mode, dHat, dMax, err2, maxErr,
    hp, hs, hows, houtPws, hlen, hrest⟩ := hW
  refine ⟨pws, sws, ows, outPws, P, Psh, hN, hsame, mode, dHat, dMax, err2, maxErr,
    hp, hs, ?_, ?_, ?_, hrest⟩
  · rw [List.take_take, Nat.min_eq_left (by omega)]; exact hows
  · rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact houtPws
  · rw [List.length_take]; omega

/-- Extracts `BwenVarProShiftWitness ins[0] ins[1] outBs` directly from `bwenVarProShiftPost`. -/
public theorem bwen_varpro_shift_witness_of_post (outLen : Nat)
    {ins : Array (List UInt8)} {obs : NativeObs} (hi : 1 < ins.size)
    (houtFit : shf1OutHdrBytes + ins[0].length ≤ outLen)
    (hpost : bwenVarProShiftPost outLen ins obs) (hrc : obs.rc = 1#64) :
    ∃ outBs : List UInt8, obs.outs = #[outBs] ∧ BwenVarProShiftWitness ins[0] ins[1] outBs := by
  obtain ⟨_, outBs, wb', houts, houtEq, hW⟩ := hpost
  refine ⟨outBs, houts, ?_⟩
  rw [houtEq]
  exact bwenVarProShiftWitness_take houtFit (hW hrc hi)

/-- **Arch-Free End-to-End `SHF1` Shift Applier Soundness (`<= std3`):**
Returning `obs.rc = 1#64` on `bwenVarProShiftProc` guarantees `obs.outs = #[outBs]` satisfying the
full standalone `BwenVarProShiftWitness` (valid decoded `P` and `P_shifted` with
`P_shifted.X = P.X`, `SameRegAndBox P P_shifted`, bound `SHF1` parameters, finite error bounds,
enclosure `‖y_out - T_{-δ} y‖₂² ≤ err2_hi` and `‖y_out - T_{-δ} y‖_∞ ≤ max_err_hi`). -/
public theorem bwen_varpro_shift_sound (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega)
    {ins : NativeInputs} {obs : NativeObs} (hi : 1 < ins.size)
    (houtFit : shf1OutHdrBytes + ins[0].length ≤ outLen)
    (hret : (bwenVarProShiftProc workLen outLen hout).Returns ins obs)
    (hrc : obs.rc = 1#64) :
    ∃ outBs : List UInt8, obs.outs = #[outBs] ∧ BwenVarProShiftWitness ins[0] ins[1] outBs :=
  bwen_varpro_shift_witness_of_post outLen hi houtFit (NativeProc.post_of_returns hret) hrc

#assert_std3 bwenVarProShiftUnit
#assert_std3 bwenVarProShiftInterpReal
#assert_std3 bwenVarProShift_callSpec
#assert_std3 bwenVarProShiftWitness_take
#assert_std3 bwen_varpro_shift_witness_of_post
#assert_std3 bwen_varpro_shift_sound

end LeanQbe.T.Examples.NumOpt
