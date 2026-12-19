/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: vibesat_xorgauss_wasm_fuel vibesat_xorgauss_wasm

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Spec.Lib.Wasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `vibesat_xorgauss_wasm_fuel`
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std.Internal.Sat LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
  LeanQbe.T.Examples.Kissat.Spec.Search LeanQbe.T.Examples.Vibesat.Ref
  LeanQbe.T.Examples.Vibesat.Spec LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
  LeanQbe.T.Examples.Vibesat.Src

private theorem align64k_ge_512k {mb : BitVec 64} (hlo : 524288 ≤ mb.toNat)
    (hhi : mb.toNat ≤ 4294967295) : 524288 ≤ (mb &&& ~~~65535#64).toNat := by
  have hle1 : (mb &&& ~~~65535#64).toNat ≤ mb.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hmod : (mb &&& 65535#64).toNat = mb.toNat % 65536 := by
    rw [BitVec.toNat_and, show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h1 : mb = (mb &&& ~~~65535#64) ||| (mb &&& 65535#64) :=
    BitVec.eq_of_getLsbD_eq fun k hk => by
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true,
        Bool.true_and]; cases mb.getLsbD k <;> cases (65535#64 : BitVec 64).getLsbD k <;> rfl
  have h2 : (mb &&& ~~~65535#64) &&& (mb &&& 65535#64) = 0#64 :=
    BitVec.eq_of_getLsbD_eq fun k hk => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
        Bool.true_and]; cases mb.getLsbD k <;> cases (65535#64 : BitVec 64).getLsbD k <;> rfl
  have hsum : mb.toNat = (mb &&& ~~~65535#64).toNat + mb.toNat % 65536 := by
    have hlt : (mb &&& ~~~65535#64).toNat + (mb &&& 65535#64).toNat < 2 ^ 64 := by
      rw [hmod]
      exact Nat.lt_trans (Nat.add_lt_add_of_le_of_lt (Nat.le_trans hle1 hhi)
        (Nat.mod_lt _ (by decide))) (by decide)
    have h3 := congrArg BitVec.toNat (h1.trans (BitVec.add_eq_or_of_and_eq_zero _ _ h2).symm)
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt, hmod] at h3; exact h3
  rw [Nat.add_right_cancel (hsum.symm.trans (Nat.div_add_mod mb.toNat 65536).symm)]
  exact Nat.mul_le_mul_left 65536 ((Nat.le_div_iff_mul_le (by decide : 0 < 65536)).mpr
    (by exact hlo : 8 * 65536 ≤ mb.toNat))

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
  dsimp only [Func.wp, XorGaussWasm.Part2.vibesat_xorgauss_wasm_fuel_body]
  let ret1 : ∀ (memLen' : BitVec 64) (m' : Mem 64),
      memLen.toNat ≤ memLen'.toNat →
      memLen'.toNat ≤ memCap.toNat →
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
        (SearchPrepMem hp h ext vs ⋆ R)) m' →
      Q (1#64, ()) m' := fun memLen' m' hle hcap hFr =>
    hk 1#64 h ext vs memLen' m' hm6 rfl hb hl hle (.inr (.inl rfl)) hcl
      (Nat.le_refl _) (fun hc => absurd hc (by decide)) (fun _ => ⟨hsp, hcl⟩)
      (fun hc => absurd hc (by decide)) ⟨hcap, hFr⟩
  have hRet0 : Q (1#64, ()) m := ret1 memLen m (Nat.le_refl _) hLenLeCap hFrame
  unfold SearchPrepMem at hFrame
  sym =>
    fsteps_nogrp
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic => exact hRet0
    · ftactic =>
        change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
          (SearchPrepMem hp h ext vs ⋆ R)) m at hFrame
        have hMemLo : 524288 ≤ memLen.toNat := Nat.le_of_not_lt ‹_›
        refine wp_join_state (ts := [i64]) (fun mb : BitVec 64 => (mb, ()))
          (fun mb mJ => m = mJ ∧ 524288 ≤ mb.toNat ∧
            mb.toNat ≤ memLen.toNat ∧ mb.toNat ≤ 4294967295) ?_ ?_
        · rintro _J mb mJ ⟨rfl, hMbLo, hMbLe, hMbHi⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact hRet0
            · ftactic =>
                have hAndLe : (mb &&& ~~~65535).toNat ≤ mb.toNat := by
                  simp only [BitVec.toNat_and]; exact Nat.and_le_left
                have hBytes32 : (mb &&& ~~~65535).toNat < 2 ^ 32 :=
                  Nat.lt_of_le_of_lt (Nat.le_trans hAndLe hMbHi) (by decide)
                refine wp_call_of_spec _ _ (hExp (hp, memBase, mb &&& ~~~65535, ()) m _ X
                  ⟨F0, h, ext, vs, memCap,
                    (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
                      cell64 (vmCtx + 16#64) memCap ⋆ R),
                    hm6, hb, hl, hsp, align64k_ge_512k hMbLo hMbHi,
                    Nat.le_trans hAndLe (Nat.le_trans hMbLe hLenLeCap),
                    hBytes32, (by fperm hFrame), ?_⟩)
                intro ok outOff outMax m1 hOkBnd hm1
                have hm1Reg : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
                    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
                    (SearchPrepMem hp h ext vs ⋆ R)) m1 := by fperm hm1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rcases hOkBnd ‹ok = true› with ⟨hOffLo, hMaxLo, hOffMax⟩
                      refine wp_call_of_spec _ _ (hWasm (vmCtx, fuel, 16384#32, outOff, outMax, ())
                        m1 _ X ⟨memBase, memLen, memCap,
                          (fun mx => (SearchPrepMem hp h ext vs ⋆ R) mx), ⟨hLenLeCap, hm1Reg⟩, ?_⟩)
                      rintro ⟨trap, cycles, outLen, ⟨⟩⟩ m2 ⟨hTrap, _hCyc, memLen', hLenLe', hWmem2⟩
                      unfold WasmMemInv at hWmem2; simp only [ite_true] at hWmem2
                      rcases hWmem2 with ⟨hLenLeCap', hFrame2⟩
                      change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
                        (SearchPrepMem hp h ext vs ⋆ R)) m2 at hFrame2
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ret1 memLen' m2 hLenLe' hLenLeCap' hFrame2
                        · ftactic => exact ret1 memLen' m2 hLenLe' hLenLeCap' hFrame2
                        · ftactic => exact ret1 memLen' m2 hLenLe' hLenLeCap' hFrame2
                        · ftactic =>
                            rcases hsp with ⟨F_cur, hsw⟩
                            have hx : XgHdrInv F0 F_cur hp h ext vs := ⟨hm6, hb, hl, hsw, hcl⟩
                            refine wp_call_of_spec _ _
                              (hVer (hp, memBase, mb &&& ~~~65535, outOff.setWidth 64, outLen, ())
                                m2 _ X
                              ⟨F0, F_cur, h, ext, vs, memCap,
                                (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                                  cell64 (vmCtx + 16#64) memCap ⋆ R),
                                hx, Nat.le_trans hAndLe (Nat.le_trans hMbLe
                                  (Nat.le_trans hLenLe' hLenLeCap')), hBytes32,
                                outOff.isLt, (by fperm hFrame2), ?_⟩)
                            intro res stepOffAddr nSteps m3 hResCases hRes0 hResNe
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ret1 memLen' m3 hLenLe' hLenLeCap'
                                    (by fperm (hRes0 ‹res = 0#32›))
                              · ftactic =>
                                  rcases hResNe ‹res ≠ 0#32› with ⟨wmem, hwlen, hm3w, hUnsat2, hTbl⟩
                                  refine wp_join_state (ts := [i32])
                                    (fun pu : BitVec 32 => (pu, ()))
                                    (fun pu mJ =>
                                      m3 = mJ ∧ pu = (if res == 2#32 then 1#32 else 0#32)) ?_ ?_
                                  · rintro _J pu mJ ⟨rfl, hPuEq⟩
                                    have hUnsatPu : pu ≠ 0#32 → (cnfOfClauses F_cur).Unsat := by
                                      intro hpnz; rw [hPuEq] at hpnz
                                      by_cases hr2 : res = 2#32
                                      · exact hUnsat2 hr2
                                      · simp [hr2] at hpnz
                                    refine wp_call_of_spec _ _
                                      (hCom (hp, memBase, stepOffAddr, nSteps, pu, ()) m3 _ X
                                      ⟨F0, F_cur, h, ext, vs, wmem, memCap.toNat,
                                        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                                          cell64 (vmCtx + 16#64) memCap ⋆ R),
                                        hx, memCap.isLt, hUnsatPu, fun _ => hTbl,
                                        (by fperm hm3w), ?_⟩)
                                    intro r h' ext' vs' m4 hm6' hc' hb' hl' hr hcl' hfl'
                                      h20 h1 h10 hm4
                                    have hReg4 := bytes_to_region hwlen (by fperm hm4 :
                                      (wasmMemBytes memBase wmem ⋆
                                        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                                          cell64 (vmCtx + 16#64) memCap ⋆
                                          (SearchPrepMem hp h' ext' vs' ⋆ R))) m4)
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hk r h' ext' vs' memLen' m4 hm6' hc' hb'
                                          hl' hLenLe' hr hcl' hfl' h20 h1 h10 ⟨hLenLeCap', by
                                            change (cell64 vmCtx memBase ⋆
                                              cell64 (vmCtx + 8#64) memLen' ⋆
                                              cell64 (vmCtx + 16#64) memCap ⋆
                                              region memBase memCap.toNat ⋆
                                              (SearchPrepMem hp h' ext' vs' ⋆ R)) m4
                                            fperm hReg4⟩
                                  · intro J hJ
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨rfl, by rw [‹res = 2#32›]; rfl⟩
                                      · ftactic =>
                                          have h : (res == 2#32) = false :=
                                            Bool.eq_false_iff.mpr fun h =>
                                              ‹res ≠ 2#32› (beq_iff_eq.mp h)
                                          exact ⟨rfl, by rw [h]; rfl⟩
                  · ftactic => exact ret1 memLen m1 (Nat.le_refl _) hLenLeCap hm1Reg
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, by decide, Nat.le_of_lt ‹_›, by decide⟩
            · ftactic => exact ⟨rfl, hMemLo, Nat.le_refl _, Nat.le_of_not_lt ‹_›⟩

/-- WP soundness proof for `vibesat_xorgauss_wasm` against `vibesatXorgaussWasmSpec`. -/
public theorem vibesat_xorgauss_wasm_wp (Γ : Env)
    (hFuel : Γ.Has "vibesat_xorgauss_wasm_fuel" vibesatXorgaussWasmFuelSpec) :
    ∀ xs m Q X, vibesatXorgaussWasmSpec xs m Q X →
      Func.wp Γ XorGaussWasm.Part2.vibesat_xorgauss_wasm_body xs m Q X := by
  rintro ⟨hp, vmCtx, ⟨⟩⟩ m Q X
    ⟨F0, h, ext, vs, memBase, memLen, memCap, R, hvm, hm6, hb, hl, hsp, hcl, hMem, hk⟩
  dsimp only [Func.wp, XorGaussWasm.Part2.vibesat_xorgauss_wasm_body]
  refine wp_call_of_spec _ _ (hFuel (hp, vmCtx, 200000000#64, ()) m Q X
    ⟨F0, h, ext, vs, memBase, memLen, memCap, R,
      hvm, (by decide), hm6, hb, hl, hsp, hcl, hMem, ?_⟩)
  intro r h' ext' vs' memLen' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  sym =>
    fsteps_nogrp
    ftactic => exact hk r h' ext' vs' memLen' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
