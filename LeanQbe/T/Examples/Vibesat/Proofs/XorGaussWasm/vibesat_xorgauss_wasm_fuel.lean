/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm_fuel
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_export_vin1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_verify_vxg1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_commit_vxg1
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `vibesat_xorgauss_wasm_fuel`
(`Proofs.XorGaussWasm.vibesat_xorgauss_wasm_fuel`)

Verifies `Part2.vibesat_xorgauss_wasm_fuel_body` against
`Spec.XorGaussWasm.vibesatXorgaussWasmFuelSpec` over `SearchPrepMem` (`39` arrays + `M6HdrExt`)
and `WasmVmFrame`, delegating directly to `vibesatExportVin1Spec`, `vibesatWasmExternSpec`,
`vibesatVerifyVxg1Spec`, and `vibesatCommitVxg1Spec`
(`set_option framecalc.check true
set_option framecalc.foldPk true`, zero `Proof.*` imports, zero hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src

/-- WP soundness proof for `vibesat_xorgauss_wasm_fuel` against `vibesatXorgaussWasmFuelSpec`. -/
public theorem vibesat_xorgauss_wasm_fuel_wp (Γ : Env)
    (hExp : Γ.Has "vibesat_export_vin1" vibesatExportVin1Spec)
    (hWasm : Γ.Has "vibesat_wasm_xorgauss" vibesatWasmExternSpec)
    (hVer : Γ.Has "vibesat_verify_vxg1" vibesatVerifyVxg1Spec)
    (hCom : Γ.Has "vibesat_commit_vxg1" vibesatCommitVxg1Spec) :
    ∀ xs m Q X, vibesatXorgaussWasmFuelSpec xs m Q X →
      Func.wp Γ XorGaussWasm.Part2.vibesat_xorgauss_wasm_fuel_body xs m Q X := by
  rintro ⟨hp, vmCtx, fuel, ⟨⟩⟩ m Q X hPre
  obtain ⟨F0, h, ext, vs, memBase, memLen, memCap, R,
    _hvm, _hfuel, hm6, hb, hl, hsp, hcl, hWmem, hk⟩ := hPre
  unfold WasmVmFrame WasmMemInv at hWmem hk
  simp only [ite_true] at hWmem hk
  rcases hWmem with ⟨hLenLeCap, hFrame⟩
  change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
    (SearchPrepMem hp h ext vs ⋆ R)) m at hFrame
  unfold Func.wp XorGaussWasm.Part2.vibesat_xorgauss_wasm_fuel_body
  let ret1 : ∀ (memLen' : BitVec 64) (m' : Mem 64),
      memLen.toNat ≤ memLen'.toNat →
      memLen'.toNat ≤ memCap.toNat →
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
        (SearchPrepMem hp h ext vs ⋆ R)) m' →
      Q (1#64, ()) m' := fun memLen' m' hle hcap hFr =>
    hk 1#64 h ext vs memLen' m' hm6 rfl hb hl hle (.inr (.inl rfl)) hcl
      (Nat.le_refl _) (fun hc => absurd hc (by decide)) (fun _ => ⟨hsp, hcl⟩)
      (fun hc => absurd hc (by decide)) ⟨hcap, by
        change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
          (SearchPrepMem hp h ext vs ⋆ R)) m'
        framecalc⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact ret1 memLen m (Nat.le_refl _) hLenLeCap hFrame
    · ftactic => exact ret1 memLen m (Nat.le_refl _) hLenLeCap hFrame
    · ftactic => exact ret1 memLen m (Nat.le_refl _) hLenLeCap hFrame
    · ftactic => exact ret1 memLen m (Nat.le_refl _) hLenLeCap hFrame
    · ftactic => exact ret1 memLen m (Nat.le_refl _) hLenLeCap hFrame
    · ftactic => exact ret1 memLen m (Nat.le_refl _) hLenLeCap hFrame
    · ftactic =>
        have h524 : (524288 : BitVec 64).toNat = 524288 := rfl
        have hFff : (4294967295 : BitVec 64).toNat = 4294967295 := rfl
        have hMemLo : 524288 ≤ memLen.toNat := by omega
        refine wp_join_state (ts := [i64]) (fun mb : BitVec 64 => (mb, ()))
          (fun mb mJ => m = mJ ∧ 524288 ≤ mb.toNat ∧
            mb.toNat ≤ memLen.toNat ∧ mb.toNat ≤ 4294967295) ?_ ?_
        · intro _J mb mJ ⟨rfl, hMbLo, hMbLe, hMbHi⟩
          t_wp_unfold
          refine ⟨fun _ => ret1 memLen m (Nat.le_refl _) hLenLeCap hFrame, fun h524 => ?_⟩
          have hAndLe : (mb &&& ~~~65535).toNat ≤ mb.toNat := by
            simp only [BitVec.toNat_and]; exact Nat.and_le_left
          have hBytesLo : 524288 ≤ (mb &&& ~~~65535).toNat := by
            simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h524
            exact h524
          refine wp_call_of_spec _ _ (hExp (hp, memBase, mb &&& ~~~65535, ()) m _ X
            ⟨F0, h, ext, vs, memCap,
              (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
                cell64 (vmCtx + 16#64) memCap ⋆ R),
              hm6, hb, hl, hsp, hBytesLo, (by omega), (by omega),
              (by framecalc), ?_⟩)
          intro ok outOff outMax m1 hOkBnd hm1
          have hm1Reg : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
              cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
              (SearchPrepMem hp h ext vs ⋆ R)) m1 := by framecalc
          t_wp_unfold
          refine ⟨fun hOk => ?_, fun _ => ret1 memLen m1 (Nat.le_refl _) hLenLeCap hm1Reg⟩
          obtain ⟨hOffLo, hMaxLo, hOffMax⟩ := hOkBnd hOk
          refine wp_call_of_spec _ _ (hWasm (vmCtx, fuel, 16384#32, outOff, outMax, ())
            m1 _ X
            ⟨memBase, memLen, memCap,
              (fun mx => (SearchPrepMem hp h ext vs ⋆ R) mx),
              ⟨hLenLeCap, hm1Reg⟩, ?_⟩)
          rintro ⟨trap, cycles, outLen, ⟨⟩⟩ m2
            ⟨hTrap, _hCyc, memLen', hLenLe', hWmem2⟩
          unfold WasmMemInv at hWmem2; simp only [ite_true] at hWmem2
          rcases hWmem2 with ⟨hLenLeCap', hFrame2⟩
          change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
            cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
            (SearchPrepMem hp h ext vs ⋆ R)) m2 at hFrame2
          t_wp_unfold
          refine ⟨fun _ => ret1 memLen' m2 hLenLe' hLenLeCap' hFrame2,
            fun _ => ⟨fun _ => ret1 memLen' m2 hLenLe' hLenLeCap' hFrame2,
            fun _ => ⟨fun _ => ret1 memLen' m2 hLenLe' hLenLeCap' hFrame2, fun _ => ?_⟩⟩⟩
          rcases hsp with ⟨F_cur, hsw⟩
          have hx : XgHdrInv F0 F_cur hp h ext vs :=
            ⟨hm6, hb, hl, hsw, hcl⟩
          refine wp_call_of_spec _ _
            (hVer (hp, memBase, mb &&& ~~~65535, outOff.setWidth 64, outLen, ())
              m2 _ X
            ⟨F0, F_cur, h, ext, vs, memCap,
              (cell64 vmCtx memBase ⋆
                cell64 (vmCtx + 8#64) memLen' ⋆
                cell64 (vmCtx + 16#64) memCap ⋆ R),
              hx, (by omega), (by omega), outOff.isLt,
              (by framecalc), ?_⟩)
          intro res stepOffAddr nSteps m3 hResCases hRes0 hResNe
          t_wp_unfold
          refine ⟨fun hr0 => ?_, fun hnz => ?_⟩
          · have hm3_0 := hRes0 hr0
            exact ret1 memLen' m3 hLenLe' hLenLeCap' (by framecalc)
          · have hNe0 : res ≠ 0#32 := hnz
            obtain ⟨wmem, hwlen, hm3w, hUnsat2, hTbl⟩ :=
              hResNe hNe0
            refine wp_join_state (ts := [i32])
              (fun pu : BitVec 32 => (pu, ()))
              (fun pu mJ =>
                m3 = mJ ∧
                pu = (if res == 2#32 then 1#32 else 0#32)) ?_ ?_
            · intro _J pu mJ ⟨rfl, hPuEq⟩
              have hUnsatPu :
                  pu ≠ 0#32 → (cnfOfClauses F_cur).Unsat := by
                intro hpnz; rw [hPuEq] at hpnz
                by_cases hr2 : res = 2#32
                · exact hUnsat2 hr2
                · simp [hr2] at hpnz
              have hTblPu : pu = 0#32 → nSteps.toNat = 0 ∨
                  ∃ off, stepOffAddr =
                    memBase + BitVec.ofNat 64 off ∧
                    CommitStepTableOk wmem memCap.toNat off
                      nSteps.toNat F_cur h.cur_vars.toNat :=
                fun _ => hTbl
              refine wp_call_of_spec _ _
                (hCom (hp, memBase, stepOffAddr, nSteps, pu, ()) m3 _ X
                ⟨F0, F_cur, h, ext, vs, wmem, memCap.toNat,
                  (cell64 vmCtx memBase ⋆
                    cell64 (vmCtx + 8#64) memLen' ⋆
                    cell64 (vmCtx + 16#64) memCap ⋆ R),
                  hx, memCap.isLt, hUnsatPu, hTblPu,
                  (by framecalc), ?_⟩)
              intro r h' ext' vs' m4 hm6' hc' hb' hl' hr hcl' hfl'
                h20 h1 h10 hm4
              have hm4' : (wasmMemBytes memBase wmem ⋆
                  (cell64 vmCtx memBase ⋆
                    cell64 (vmCtx + 8#64) memLen' ⋆
                    cell64 (vmCtx + 16#64) memCap ⋆
                    (SearchPrepMem hp h' ext' vs' ⋆ R))) m4 := by
                framecalc
              have hReg4 := bytes_to_region hwlen hm4'
              t_wp_unfold
              exact hk r h' ext' vs' memLen' m4 hm6' hc' hb'
                hl' hLenLe' hr hcl' hfl' h20 h1 h10
                ⟨hLenLeCap', by
                  change (cell64 vmCtx memBase ⋆
                    cell64 (vmCtx + 8#64) memLen' ⋆
                    cell64 (vmCtx + 16#64) memCap ⋆
                    region memBase memCap.toNat ⋆
                    (SearchPrepMem hp h' ext' vs' ⋆ R)) m4
                  framecalc⟩
            · intro J hJ
              t_wp_unfold
              refine ⟨fun hr2 => hJ _ m3 ⟨rfl, by have h : res = 2#32 := hr2; rw [h]; rfl⟩,
                fun hr2 => hJ _ m3 ⟨rfl, by
                  have h : (res == 2#32) = false :=
                    Bool.eq_false_iff.mpr fun h => hr2 (beq_iff_eq.mp h)
                  rw [h]; rfl⟩⟩
        · intro J hJ
          t_wp_unfold
          refine ⟨fun hgt => ?_, fun hle => ?_⟩
          · have h1 : 4294967295 < memLen.toNat := by
              simpa only [BitVec.ult, decide_eq_true_eq,
                show ((4294967295 : BitVec 64)).toNat = 4294967295 from rfl] using hgt
            exact hJ _ m ⟨rfl, by decide, by dsimp only [Arg.val]; omega, by decide⟩
          · have h1 : memLen.toNat ≤ 4294967295 := by
              simpa only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt,
                show ((4294967295 : BitVec 64)).toNat = 4294967295 from rfl] using hle
            exact hJ _ m ⟨rfl, hMemLo, Nat.le_refl _, h1⟩

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
