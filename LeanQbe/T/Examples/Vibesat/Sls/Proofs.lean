/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Wasm.Pipeline
public import LeanQbe.T.Examples.Vibesat.Sls.WasmBytes
public import LeanQbe.T.Examples.Vibesat.Sls.Src
public import LeanQbe.T.Examples.Vibesat.Sls.Spec
public import LeanQbe.T.Examples.Vibesat.Sls.ProofsExport
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr32
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# End-to-End FrameCalc WP & Wasm-SFI Soundness Proofs for `Vibesat.Sls` (`Vibesat.Sls.Proofs`)

Proves (`<= std3`, `0` sorry):
1. `vibesat_sls_export_vsl1_wp` (from `Vibesat.Sls.ProofsExport`): read-only export into `VSL1`.
2. `vibesat_sls_apply_vso1_wp`: bounds-checked read of `VSO1` output from Wasm linear memory,
   seeding `phases`/`phases_target`/`phases_best` and writing normalized candidate literal values
   into `walk_vals`.
3. `vibesat_sls_wasm_fuel_wp` / `vibesat_sls_wasm_wp`: end-to-end Paradigm-C Wasm-SFI host driver
   preserving `SearchMem`, `SearchSparseInv`, `ArrLensOk`, `M6Geom`, and `wasmOptFrame`.
4. `cert : TableImpl`: assembled `4`-row specification certificate for `Vibesat.Sls.Src.fns`.
5. `sls_wasmSandboxEnv_satisfies_extern`, `slsValid_semScc_satisfies_extern`, and
   `slsHostile_semScc_satisfies_extern`: `0`-guest-WP-LOC Wasm-SFI bridge connecting both the valid
   `CCAnr`/PAWS guest and the hostile guest to `vibesatSlsExternSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Vibesat.Sls.Proofs

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Sls.WasmBytes
open LeanQbe.T.Examples.Vibesat.Sls.Src
open LeanQbe.T.Examples.Vibesat.Sls.Spec
open Kraken.Bedrock2.Test

/-! ## 1. `StateLens` Workspace & `vibesat_sls_apply_vso1` WP Proof -/

private c0_state_lens! SlsAppWs (h : FullHdr) where
  [wv : u8 at h.walk_vals, ph : u8 at h.phases,
   pt : u8 at h.phases_target, pb : u8 at h.phases_best]

private abbrev SlsAppMem (hp : BitVec 64) (h : FullHdr) (s : SlsAppWs)
    (memBase : BitVec 64) (wmem : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Ws.At (SlsAppWs.lens h).toStateLens s ⋆ (Eq (h.At hp) ⋆ (bytes memBase wmem ⋆ R))

fc_unfold SlsAppMem

private theorem slsAppMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {memBase : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h slsApplyArrs vs ⋆ bytes memBase wmem ⋆ R) m) :
    SlsAppMem hp h
      (SlsAppWs.ofFields vs.walk_vals vs.phases vs.phases_target vs.phases_best)
      memBase wmem R m := by
  have heq : Ws.At (SlsAppWs.lens h).toStateLens
      (SlsAppWs.ofFields vs.walk_vals vs.phases vs.phases_target vs.phases_best) =
      ArrSet h slsApplyArrs vs := by
    simp [Ws.At, SlsAppWs.lens, SetLens.toStateLens, SlsAppWs.Tag.all,
      Ws.sepL, SlsAppWs.pred, SlsAppWs.get, SlsAppWs.ofFields,
      slsApplyArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]
  unfold SlsAppMem; rw [heq]; framecalc using hm

private theorem slsAppMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {s : SlsAppWs} {memBase : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SlsAppMem hp h s memBase wmem R m) :
    (Eq (h.At hp) ⋆ ArrSet h slsApplyArrs
      ((((vs.set .walk_vals (s.get .wv)).set .phases (s.get .ph)).set
        .phases_target (s.get .pt)).set .phases_best (s.get .pb)) ⋆
      bytes memBase wmem ⋆ R) m := by
  have heq : Ws.At (SlsAppWs.lens h).toStateLens s = ArrSet h slsApplyArrs
      ((((vs.set .walk_vals (s.get .wv)).set .phases (s.get .ph)).set
        .phases_target (s.get .pt)).set .phases_best (s.get .pb)) := by
    simp [Ws.At, SlsAppWs.lens, SetLens.toStateLens, SlsAppWs.Tag.all,
      Ws.sepL, SlsAppWs.pred, SlsAppWs.get,
      slsApplyArrs, ArrSet.cons, ArrSet.nil, arrAtom, ArrVals.set, sep_emp]
  unfold SlsAppMem at hm; rw [heq] at hm; framecalc using hm

private theorem slsApp_arrLens {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h slsApplyArrs vs) :
    vs.walk_vals.length = 2 * h.max_vars.toNat ∧
    vs.phases.length = h.max_vars.toNat ∧
    vs.phases_target.length = h.max_vars.toNat ∧
    vs.phases_best.length = h.max_vars.toNat :=
  ⟨hlen .walk_vals (by decide), hlen .phases (by decide),
   hlen .phases_target (by decide), hlen .phases_best (by decide)⟩

public theorem vibesat_sls_apply_vso1_wp (Γ : Env)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec) :
    ∀ a m Q X, slsApplyVso1Spec a m Q X →
      Func.wp Γ vibesat_sls_apply_vso1_body a m Q X := by
  rintro ⟨hp, memBase, memBytes, outOff, ⟨⟩⟩ m Q X
    ⟨h, vs, wmem, R, hb, hlen, hwlen, hmb_lt, hm_raw, hQ⟩
  let s0 := SlsAppWs.ofFields vs.walk_vals vs.phases vs.phases_target vs.phases_best
  have hm0 : SlsAppMem hp h s0 memBase wmem R m := slsAppMem_of_arrSet hm_raw
  clear hm_raw
  obtain ⟨hwv_len, hph_len, hpt_len, hpb_len⟩ := slsApp_arrLens hlen
  have hret1_init : Q (1#64, ()) m :=
    hQ 1#64 (s0.get .wv) (s0.get .ph) (s0.get .pt) (s0.get .pb) m (Or.inl rfl)
      rfl rfl rfl rfl (slsAppMem_to_arrSet hm0)
  unfold Func.wp vibesat_sls_apply_vso1_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret1_init
    · ftactic => exact hret1_init
    · ftactic => exact hret1_init
    · ftactic => exact hret1_init
    · ftactic => exact hret1_init
    · ftactic =>
        have hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat := by c0_grind
        have hoff_16 : outOff.toNat + 16 ≤ memBytes.toNat := by c0_grind
      fcall! hRd32
      fsteps_nogrp
      fcall! hRd32
      fsteps_nogrp
      fcall! hRd32
      fsteps_nogrp
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic =>
          have hoff_cv : outOff.toNat + 16 + h.cur_vars.toNat ≤ memBytes.toNat := by c0_grind
        floop_inv
          (inv := fun (v, ()) m1 => ∃ s1 : SlsAppWs,
            (s1.get .wv).length = vs.walk_vals.length ∧
            (s1.get .ph).length = vs.phases.length ∧
            (s1.get .pt).length = vs.phases_target.length ∧
            (s1.get .pb).length = vs.phases_best.length ∧
            v.toNat ≤ h.cur_vars.toNat ∧ SlsAppMem hp h s1 memBase wmem R m1)
          (μ := fun (v, ()) => h.cur_vars.toNat - v.toNat)
        · fsteps_nogrp
          · ftactic => exact ⟨s0, rfl, rfl, rfl, rfl, Nat.zero_le _, hm0⟩
        · ftactic => clear hm0
          fsteps_nogrp
          · ftactic =>
              have hv_lt : v.toNat < h.cur_vars.toNat := by c0_grind
              have hoff_v : (outOff + 16#64 + v).toNat + 1 ≤ wmem.length := by c0_grind
              have h2v : (v <<< 1#64).toNat = 2 * v.toNat := by c0_grind
            fcall! hRd8
            fjoin_same
            · fsteps_nogrp
              fjoin_same
              · ftactic => unfold SlsAppMem at *
                focus_slice [.wv, .ph, .pt, .pb]
                fsteps_nogrp
                · ftactic => c0_grind
                · unfocus_slice
                  ftactic =>
                    refine ⟨_, ?_, ?_, ?_, ?_, by c0_grind, by framecalc⟩ <;>
                      simp [SlsAppWs.lens, *]
              · fsteps_nogrp
            · fjoin0_same
              · fsteps_nogrp
              · fsteps_nogrp
          · fjoin_same (fun (r, ()) => r = 1#64 ∨ r = 10#64)
            · fsteps_nogrp
              · ftactic =>
                  exact hQ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (slsAppMem_to_arrSet (by framecalc))
            · fsteps_nogrp
              · ftactic => exact Or.inr rfl
              · ftactic => exact Or.inl rfl

/-! ## 2. `vibesat_sls_wasm_fuel` & `vibesat_sls_wasm` WP Proofs -/

fc_unfold SearchMem

private theorem searchSparseInv_set_slsApply {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {wv' ph' pt' pb' : List (BitVec 8)} (hsp : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 h
      ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set
        .phases_best pb') := by
  rcases hsp with ⟨F_cur, hw⟩
  cases vs
  exact ⟨F_cur, { hw with witness := { hw.witness with } }⟩

private theorem arrLensOk_set_slsApply {h : FullHdr} {vs : ArrVals}
    {wv' ph' pt' pb' : List (BitVec 8)}
    (hlen : ArrLensOk h searchArrs vs)
    (hwv : wv'.length = vs.walk_vals.length)
    (hph : ph'.length = vs.phases.length)
    (hpt : pt'.length = vs.phases_target.length)
    (hpb : pb'.length = vs.phases_best.length) :
    ArrLensOk h searchArrs
      ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set .phases_best pb') :=
  arrLensOk_set
    (arrLensOk_set
      (arrLensOk_set
        (arrLensOk_set hlen .walk_vals wv' (hwv.trans (hlen .walk_vals (by decide))))
        .phases ph' (hph.trans (hlen .phases (by decide))))
      .phases_target pt' (hpt.trans (hlen .phases_target (by decide))))
    .phases_best pb' (hpb.trans (hlen .phases_best (by decide)))

private theorem sls_call_export_phase {Γ : Env}
    (hExp : Γ.Has "vibesat_sls_export_vsl1" slsExportVsl1Spec)
    {hp vmCtx memBase memLen memCap : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost}
    {k : Tup Val [.bool, i32, i32] → Expr Val Cont rt}
    (hb : SearchHdrBounds h) (hlen : ArrLensOk h searchArrs vs)
    (hCapLt32 : memCap.toNat < 2 ^ 32)
    (hm : WasmMemInv true vmCtx memBase memLen memCap (SearchMem hp h ext vs ⋆ R) m)
    (hk : ∀ (okVsl : Bool) (outOff maxFlips : BitVec 32) (m1 : Mem 64),
      WasmMemInv true vmCtx memBase memLen memCap (SearchMem hp h ext vs ⋆ R) m1 →
      wp Γ Q X (k (okVsl, outOff, maxFlips, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [.bool, i32, i32])
      "vibesat_sls_export_vsl1" (Arg.var hp, Arg.var memBase, Arg.var memLen, ()) k) m := by
  have hLenLeCap := hm.1
  obtain ⟨_, wmem1, hwmem1, hm_b1⟩ :=
    FC.SliceCarve.wasmMemInv_carve_bytes (off := 0) (len := memLen.toNat) (by omega) hm
  rw [BitVec.add_zero] at hm_b1
  have hml_lt : memLen.toNat < 2 ^ 32 := by omega
  sym =>
    fcall! hExp using hm_b1
    ftactic =>
      exact hk _ _ _ _
        (FC.SliceCarve.wasmMemInv_merge_bytes (off := 0) (len := memLen.toNat)
          hLenLeCap (by omega) ‹_ = memLen.toNat›
          (by rw [BitVec.add_zero]; fcarve for slsExportArrs; framecalc))

private theorem sls_call_apply_phase {Γ : Env}
    (hApp : Γ.Has "vibesat_sls_apply_vso1" slsApplyVso1Spec)
    {hp vmCtx memBase memLen' memCap : BitVec 64} {outOff : BitVec 32} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rt}
    (hb : SearchHdrBounds h) (hlen : ArrLensOk h searchArrs vs)
    (hCapLt32 : memCap.toNat < 2 ^ 32)
    (hm2 : WasmMemInv true vmCtx memBase memLen' memCap (SearchMem hp h ext vs ⋆ R) m2)
    (hk : ∀ (r : BitVec 64) (wv' ph' pt' pb' : List (BitVec 8)) (m3 : Mem 64),
      (r = 1#64 ∨ r = 10#64) →
      wv'.length = vs.walk_vals.length → ph'.length = vs.phases.length →
      pt'.length = vs.phases_target.length → pb'.length = vs.phases_best.length →
      let vs' := ((((vs.set .walk_vals wv').set .phases ph').set .phases_target pt').set
        .phases_best pb')
      WasmMemInv true vmCtx memBase memLen' memCap (SearchMem hp h ext vs' ⋆ R) m3 →
      wp Γ Q X (k (r, ())) m3) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "vibesat_sls_apply_vso1"
      (Arg.var hp, Arg.var memBase, Arg.var memLen', Arg.var (BitVec.setWidth 64 outOff), ())
      k) m2 := by
  have hLenLeCap' := hm2.1
  obtain ⟨_, wmem2, hwmem2, hm_b2⟩ :=
    FC.SliceCarve.wasmMemInv_carve_bytes (off := 0) (len := memLen'.toNat) (by omega) hm2
  rw [BitVec.add_zero] at hm_b2
  have hml_lt' : memLen'.toNat < 2 ^ 32 := by omega
  sym =>
    fcall! hApp using hm_b2
    ftactic =>
      exact hk _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_›
        (FC.SliceCarve.wasmMemInv_merge_bytes (off := 0) (len := memLen'.toNat)
          hLenLeCap' (by omega) hwmem2
          (by rw [BitVec.add_zero]; framecalc))

public theorem vibesat_sls_wasm_fuel_wp (Γ : Env)
    (hExp : Γ.Has "vibesat_sls_export_vsl1" slsExportVsl1Spec)
    (hWasm : Γ.Has "vibesat_wasm_sls" vibesatSlsExternSpec)
    (hApp : Γ.Has "vibesat_sls_apply_vso1" slsApplyVso1Spec) :
    ∀ a m Q X, slsWasmFuelSpec a m Q X →
      Func.wp Γ vibesat_sls_wasm_fuel_body a m Q X := by
  rintro ⟨hp, vmCtx, wasmFuel, ⟨⟩⟩ m Q X
    ⟨F0, h, ext, vs, memBase, memLen, memCap, R, _hm6, hb, hlen, hsp, hvmBnd, hm, hQ⟩
  have hret1_init : Q (1#64, ()) m :=
    hQ 1#64 vs memLen m (Or.inl rfl) hlen hsp (Nat.le_refl _) (fun hnz => (hvmBnd hnz).1) hm
  by_cases hvm_eq : vmCtx = 0#64
  · subst hvm_eq; unfold Func.wp vibesat_sls_wasm_fuel_body
    sym => fsteps_nogrp; ftactic => exact hret1_init
  · obtain ⟨hLenLeCap, hCapLt32⟩ := hvmBnd hvm_eq
    have hm_vm : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
        (SearchMem hp h ext vs ⋆ R)) m := by
      unfold wasmOptFrame WasmVmCellMem at hm
      simp only [hvm_eq, ↓reduceIte] at hm; exact sep_cast hm (by ac_rfl)
    clear hm
    have toOpt : ∀ {vs' : ArrVals} {ml : BitVec 64} {m' : Mem 64},
        WasmMemInv true vmCtx memBase ml memCap (SearchMem hp h ext vs' ⋆ R) m' →
        (SearchMem hp h ext vs' ⋆ wasmOptFrame vmCtx memBase ml memCap R) m' := by
      rintro vs' ml m' ⟨_, hFr⟩
      unfold wasmOptFrame WasmVmCellMem; simp only [hvm_eq, ↓reduceIte]
      exact sep_cast hFr (by ac_rfl)
    have hret1_vm : ∀ (memLen' : BitVec 64) (m' : Mem 64),
        memLen.toNat ≤ memLen'.toNat →
        WasmMemInv true vmCtx memBase memLen' memCap (SearchMem hp h ext vs ⋆ R) m' →
        Q (1#64, ()) m' := fun memLen' m' hle hW =>
      hQ 1#64 vs memLen' m' (Or.inl rfl) hlen hsp hle (fun _ => hW.1) (toOpt hW)
    unfold Func.wp vibesat_sls_wasm_fuel_body
    sym =>
      fsteps_nogrp
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic => exact hret1_init
      · ftactic =>
          refine sls_call_export_phase hExp hb hlen hCapLt32 ⟨hLenLeCap, hm_vm⟩
            fun okVsl outOff maxFlips m1 hW1 => ?_
          clear hm_vm
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _
                  (hWasm (vmCtx, wasmFuel, 16384#32, outOff, maxFlips, ()) m1 _ X
                    ⟨memBase, memLen, memCap, _, hW1, ?_⟩)
                rintro ⟨wSt, _wRem, wLen, ⟨⟩⟩ m2 ⟨_hTrap, _hCyc, memLen', hLenLe', hW2⟩
                clear hW1
                rcases hW2 with ⟨hLenLeCap', hm2_vm⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hret1_vm memLen' m2 hLenLe' ⟨hLenLeCap', hm2_vm⟩
                  · ftactic => exact hret1_vm memLen' m2 hLenLe' ⟨hLenLeCap', hm2_vm⟩
                  · ftactic =>
                      refine sls_call_apply_phase hApp hb hlen hCapLt32 ⟨hLenLeCap', hm2_vm⟩
                        fun r wv' ph' pt' pb' m3 hr hwv' hph' hpt' hpb' hW3 => ?_
                      sym => fsteps_nogrp; ftactic =>
                      exact hQ r _ memLen' m3 hr
                        (arrLensOk_set_slsApply hlen hwv' hph' hpt' hpb')
                        (searchSparseInv_set_slsApply hsp) hLenLe' (fun _ => hW3.1) (toOpt hW3)
            · ftactic => exact hret1_vm memLen m1 (Nat.le_refl _) hW1

public theorem vibesat_sls_wasm_wp (Γ : Env)
    (hFuel : Γ.Has "vibesat_sls_wasm_fuel" slsWasmFuelSpec) :
    ∀ a m Q X, slsWasmSpec a m Q X →
      Func.wp Γ vibesat_sls_wasm_body a m Q X := by
  rintro ⟨hp, vmCtx, ⟨⟩⟩ m Q X hPre
  unfold Func.wp vibesat_sls_wasm_body
  sym =>
    fsteps_nogrp
    ftactic =>
      exact wp_call_of_spec _ _ (hFuel (hp, vmCtx, 80000000#64, ()) m Q X hPre)

/-! ## 3. Assembled `TableImpl` Certificate (`Vibesat.Sls`) -/

/-- External dependency table required by `Vibesat.Sls.Src.fns` (Kissat `arena_next`,
`vg_{rd8,rd32,wr8,wr16,wr32}`, and the Wasm-SFI guest `vibesat_wasm_sls`). -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_arena_next", [i64, i32], [i32], arenaNextSpec, true⟩
  , ⟨"vg_rd8", [i64, i64], [i32], vgRd8Spec, true⟩
  , ⟨"vg_rd32", [i64, i64], [i32], vgRd32Spec, true⟩
  , ⟨"vg_wr8", [i64, i64, i32], [], vgWr8Spec, true⟩
  , ⟨"vg_wr16", [i64, i64, i32], [], vgWr16Spec, true⟩
  , ⟨"vg_wr32", [i64, i64, i32], [], vgWr32Spec, true⟩
  , ⟨"vibesat_wasm_sls", [i64, i64, i32, i32, i32], [i32, i64, i32], vibesatSlsExternSpec, true⟩ ]

public theorem specs_sigs :
    Spec.specs.map SpecEntry.sig = Src.fns.map Fn.sig := by
  decide

public theorem cert (Γ : Env) (hDeps : Γ.Sat deps) (hSelf : Γ.Sat Spec.specs) :
    TableImpl Γ Src.fns Spec.specs := by
  have hArenaNext := Env.Sat.has hDeps (List.mem_of_getElem? (i := 0) rfl) arenaNextSpec_xfree
  have hRd8 := Env.Sat.has hDeps (List.mem_of_getElem? (i := 1) rfl) vgRd8Spec_xfree
  have hRd32 := Env.Sat.has hDeps (List.mem_of_getElem? (i := 2) rfl) vgRd32Spec_xfree
  have hWr8 := Env.Sat.has hDeps (List.mem_of_getElem? (i := 3) rfl) vgWr8Spec_xfree
  have hWr16 := Env.Sat.has hDeps (List.mem_of_getElem? (i := 4) rfl) vgWr16Spec_xfree
  have hWr32 := Env.Sat.has hDeps (List.mem_of_getElem? (i := 5) rfl) vgWr32Spec_xfree
  have hWasm := Env.Sat.has hDeps (List.mem_of_getElem? (i := 6) rfl) vibesatSlsExternSpec_xfree
  have hExp := Env.Sat.has hSelf (List.mem_of_getElem? (i := 0) rfl) slsExportVsl1Spec_xfree
  have hApp := Env.Sat.has hSelf (List.mem_of_getElem? (i := 1) rfl) slsApplyVso1Spec_xfree
  have hFuel := Env.Sat.has hSelf (List.mem_of_getElem? (i := 2) rfl) slsWasmFuelSpec_xfree
  exact ⟨⟨⟨rfl, rfl, rfl⟩, vibesat_sls_export_vsl1_wp Γ hArenaNext hWr32 hWr16 hWr8⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sls_apply_vso1_wp Γ hRd32 hRd8⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sls_wasm_fuel_wp Γ hExp hWasm hApp⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sls_wasm_wp Γ hFuel⟩,
    trivial⟩

/-! ## 5. Paradigm-C Wasm-SFI Guest Bridge (`0` Guest WP Proof LOC) -/

private theorem sls_wasmFnSpec_of_eq {hasMem : Bool} {ft : WFuncTy}
    (hm : hasMem = true)
    (ht : ft = { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (ha : [i64, i64, i32, i32, i32] = wasmAbiParams ft)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (vmCtx fuel : BitVec 64) (a b c : BitVec 32) {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vibesatSlsExternSpec (vmCtx, fuel, a, b, c, ()) m Q X) :
    WasmFnSpec hasMem ft fuel.toNat
      (ha ▸ ((vmCtx, fuel, a, b, c, ()) : Tup Val [i64, i64, i32, i32, i32]))
      m (hb ▸ Q) X := by
  subst hm ht
  have ha' : ha = rfl := rfl
  have hb' : hb = rfl := rfl
  subst ha' hb'
  rcases hspec with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  exact ⟨Nat.le_refl _, memBase, memLen, memCap, R, hinv, hpost⟩

/-- Any `vibesatSlsExternSpec` call obligation embeds directly into `WasmSandboxEnv` at
`i = fuel.toNat` (`0` guest WP LOC, independent of guest internals). -/
public theorem sls_wasmSandboxEnv_satisfies_extern (wm : WModule) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_sls") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vibesatSlsExternSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat "vibesat_wasm_sls" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a, b, c, ⟨⟩⟩
  have ha : [i64, i64, i32, i32, i32] = wasmAbiParams (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiParams, hty]
  have hb : [i32, i64, i32] = wasmAbiResults (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiResults, wasmRetSig, hty]
  exact ⟨wf, hwf, ha, hb, hnm.symm, sls_wasmFnSpec_of_eq hmem hty ha hb vmCtx fuel a b c hspec⟩

/-- End-to-end Wasm-SFI soundness for the valid `CCAnr`/PAWS SLS guest (`0` guest WP LOC). -/
public theorem slsValid_semScc_satisfies_extern {wm : WModule} {mod : Module}
    (h : slsValidLoweredRes = .ok (wm, mod))
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_sls")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hsig : ("vibesat_wasm_sls", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      mod.fns.map Fn.sig)
    (Γext : Env) :
    (Env.semScc mod Γext).Has "vibesat_wasm_sls" vibesatSlsExternSpec := by
  intro xs m Q X hspec
  have hsb := sls_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hspec
  have hle := slsValid_decodeNormalizeAndLowerWasm_semScc h Γext xs.2.1.toNat
  exact hle "vibesat_wasm_sls" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X ⟨hsig, hsb⟩

/-- End-to-end Wasm-SFI soundness for the hostile SLS guest (`0` guest WP LOC). -/
public theorem slsHostile_semScc_satisfies_extern {wm : WModule} {mod : Module}
    (h : slsHostileLoweredRes = .ok (wm, mod))
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_sls")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hsig : ("vibesat_wasm_sls", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      mod.fns.map Fn.sig)
    (Γext : Env) :
    (Env.semScc mod Γext).Has "vibesat_wasm_sls" vibesatSlsExternSpec := by
  intro xs m Q X hspec
  have hsb := sls_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hspec
  have hle := slsHostile_decodeNormalizeAndLowerWasm_semScc h Γext xs.2.1.toNat
  exact hle "vibesat_wasm_sls" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X ⟨hsig, hsb⟩

end LeanQbe.T.Examples.Vibesat.Sls.Proofs
