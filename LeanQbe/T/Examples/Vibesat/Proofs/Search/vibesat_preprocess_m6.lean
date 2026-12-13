/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Search.vibesat_preprocess_m6
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm
public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.vibesat_card_refute
public import LeanQbe.T.Examples.Vibesat.Src.Search
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_preprocess
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.CompactCall
import LeanQbe.T.Examples.Kissat.Proofs.Search.SearchCalls
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Soundness Proof for `vibesat_preprocess_m6`
(`Vibesat.Proofs.Search.vibesat_preprocess_m6`)

Verifies `vibesat_preprocess_m6_body` against `Vibesat.Spec.Search.vibesatPreprocessSpec`,
reusing `Kissat.Proofs.Search.{prepSweep_wp, prepScaleProbeTail_wp}` directly for the shared
level-0 sparse-collect/propagate loop and post-XorGauss probe/scale tail, and verifying only the
genuine `vibesat_card_refute` and `vibesat_xorgauss_wasm` extensions.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality
open LeanQbe.T.Examples.Vibesat.Src.Search

private theorem prepWasm_set_hdr {hp : BitVec 64} (h h' : FullHdr)
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hc : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆
      swpSchedRegion h ⋆ R) m) :
    (SearchPrepMem hp h' ext vs ⋆ R) m := by
  unfold SearchPrepMem
  rw [← ArrSet.congr_hdr hc, (CompactCfgCompat.of_cfgEq hc).swpSchedRegion_eq]
  framecalc

private abbrev VibesatPrepPost (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr)
    (vmCtx memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
    (memLen' : BitVec 64) (m' : Mem 64),
    M6Geom hp ext' → CompactCfgCompat h0 h' →
    SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
    memLen.toNat ≤ memLen'.toNat →
    (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
    h'.fuel.toNat ≤ h0.fuel.toNat →
    (r = 20#64 → F0.Unsat) →
    (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
    (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
    WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
      (fun hm => (SearchPrepMem hp h' ext' vs' ⋆ R) hm) m' →
    Q (r, ()) m'

private theorem toPrepPostQ
    {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr}
    {vmCtx memBase memLen memLenCur memCap : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hml : memLen.toNat ≤ memLenCur.toNat)
    (hcap : vmCtx ≠ 0#64 → memLenCur.toNat ≤ memCap.toNat)
    (hQ : VibesatPrepPost F0 hp h0 vmCtx memBase memLen memCap R Q) :
    PrepPostQ empHdrFrame F0 hp h0 (wasmOptFrame vmCtx memBase memLenCur memCap R) Q := by
  intro r h' ext' vs' m' hm6 hc hb hl hr hfl h20 h1 h10 hm'
  unfold empHdrFrame at hm'
  rw [sep_emp] at hm'
  exact hQ r h' ext' vs' memLenCur m' hm6 hc hb hl hml hr hfl h20 h1 h10
    (wasmMemInv_unpack hcap hm')

private theorem prepRet0
    {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr}
    {vmCtx memBase memLen memCap : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : VibesatPrepPost F0 hp h0 vmCtx memBase memLen memCap R Q)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (memLen' : BitVec 64) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hml : memLen.toNat ≤ memLen'.toNat)
    (hcap : vmCtx ≠ 0#64 → memLen'.toNat ≤ memCap.toNat) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hm' : (SearchPrepMem hp h ext vs ⋆ wasmOptFrame vmCtx memBase memLen' memCap R) m') :
    Q (0#64, ()) m' :=
  hQ 0#64 h ext vs memLen' m' hm6 hc hb hl hml (.inl rfl) hfl (fun x => absurd x (by decide))
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) (wasmMemInv_unpack hcap hm')

private theorem prepRet20
    {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr}
    {vmCtx memBase memLen memCap : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : VibesatPrepPost F0 hp h0 vmCtx memBase memLen memCap R Q)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (memLen' : BitVec 64) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hml : memLen.toNat ≤ memLen'.toNat)
    (hcap : vmCtx ≠ 0#64 → memLen'.toNat ≤ memCap.toNat) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hu : F0.Unsat)
    (hm' : (SearchPrepMem hp h ext vs ⋆ wasmOptFrame vmCtx memBase memLen' memCap R) m') :
    Q (20#64, ()) m' :=
  hQ 20#64 h ext vs memLen' m' hm6 hc hb hl hml (.inr (.inr (.inr rfl))) hfl (fun _ => hu)
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) (wasmMemInv_unpack hcap hm')

private theorem prepRet10
    {F0 : CNF Nat} {hp : BitVec 64} {h0 : FullHdr}
    {vmCtx memBase memLen memCap : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : VibesatPrepPost F0 hp h0 vmCtx memBase memLen memCap R Q)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (memLen' : BitVec 64) (m' : Mem 64)
    (hm6 : M6Geom hp ext) (hc : CompactCfgCompat h0 h) (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs) (hml : memLen.toNat ≤ memLen'.toNat)
    (hcap : vmCtx ≠ 0#64 → memLen'.toNat ≤ memCap.toNat) (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hex : h.extend_len.toNat ≤ h.extend_cap.toNat)
    (hm' : (SearchPrepMem hp h ext vs ⋆ wasmOptFrame vmCtx memBase memLen' memCap R) m') :
    Q (10#64, ()) m' :=
  hQ 10#64 h ext vs memLen' m' hm6 hc hb hl hml (.inr (.inr (.inl rfl))) hfl
    (fun x => absurd x (by decide)) (fun x => absurd x (by decide)) (fun _ => hex)
    (wasmMemInv_unpack hcap hm')

private theorem add_empHdrFrame {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    (SearchPrepMem hp h ext vs ⋆ empHdrFrame hp h ⋆ R) m := by
  unfold empHdrFrame; rwa [sep_assoc, sep_comm emp R, ← sep_assoc, sep_emp]

c0_subexpr! prepPostPropSub from vibesat_preprocess_m6_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, callSkip 1, letSkip 1, storeSkip 1,
  letSkip 1, jnzF, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  callSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  callSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1]

c0_subexpr! prepXgSub from vibesat_preprocess_m6_body at [
  letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, callSkip 1, letSkip 1, storeSkip 1,
  letSkip 1, jnzF, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  callSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  callSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF,
  body 0, body 0,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF,
  letSkip 1, loadSkip 1, letSkip 1, jnzF]

private theorem vibesat_prep_xg_wp {Γ : Env}
    (hXg : Γ.Has "vibesat_xorgauss_wasm" vibesatXorgaussWasmSpec)
    (hScale : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec)
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h4 : FullHdr} {ext4 : List (BitVec 64)}
    {vs4 : ArrVals} {vmCtx memBase memLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcap4 : vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    (hQ : VibesatPrepPost F0 hp h0 vmCtx memBase memLen memCap R Q)
    (hinv4 : PrepInv F0 hp h0 h4 ext4 vs4)
    (hm4 : (SearchPrepMem hp h4 ext4 vs4 ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m4) :
    wp Γ Q X (prepXgSub hp vmCtx) m4 := by
  dsimp only [prepXgSub]
  refine FC.Ext.wp_join0 (fun m5 => ∃ h5 ext5 vs5 memLen5,
      PrepInv F0 hp h0 h5 ext5 vs5 ∧ memLen.toNat ≤ memLen5.toNat ∧
        (vmCtx ≠ 0#64 → memLen5.toNat ≤ memCap.toNat) ∧
        (SearchPrepMem hp h5 ext5 vs5 ⋆ wasmOptFrame vmCtx memBase memLen5 memCap R) m5)
    ?_ ?_
  · intro _ m5 ⟨h5, ext5, vs5, memLen5, hinv5, hml5, hcap5, hm5⟩
    exact prepScaleProbeTail_wp empHdrFrame empHdrFrame_ok
      (hScale.of_le prepScaleDeltaSpecWith_of_spec)
      (hProbe.of_le (probeSpecWith_of_spec empHdrFrame_ok))
      (toPrepPostQ hml5 hcap5 hQ) hinv5 (add_empHdrFrame hm5)
  · intro Js hJs
    unfold PrepInv at hinv4
    obtain ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩ := hinv4
    unfold SearchPrepMem at hm4
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hvm : vmCtx ≠ 0#64 := by assumption
          have hvm_b : (vmCtx != 0#64) = true := bne_iff_ne.mpr hvm
          have hm_vm := wasmMemInv_unpack hcap4
            (prepWasm_set_hdr (m := m4) h4 h4 rfl (by framecalc using hm4))
          rw [hvm_b] at hm_vm
          refine wp_call_of_spec _ _ (hXg (hp, vmCtx, ()) m4 _ X
            ⟨F0, h4, ext4, vs4, memBase, memLen, memCap, R, hvm, hm64, hb4, hl4, hsp4, hcl4,
              hm_vm, fun r5 h5 ext5 vs5 memLen5 m5 hm65 hcfg5 hb5 hl5 hml5 hr5 hcl5 hfl5 h20_5 h1_5
                h10_5 hm5 => ?_⟩)
          have hc5 := hc4.trans (.of_cfgEq hcfg5)
          have hfl5_le := Nat.le_trans hfl5 hfl4
          unfold WasmVmFrame at hm5
          rw [← hvm_b] at hm5
          obtain ⟨hcap5, hm5'⟩ := wasmMemInv_pack hm5
          unfold SearchPrepMem at hm5'
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hr20 : r5 = 20#64 := by assumption
                rw [hr20]
                exact prepRet20 hQ h5 ext5 vs5 memLen5 m5 hm65 hc5 hb5 hl5 hml5 hcap5 hfl5_le
                  (h20_5 hr20) hm5'
            · ftactic =>
                have hr10 : r5 = 10#64 := by assumption
                rw [hr10]
                exact prepRet10 hQ h5 ext5 vs5 memLen5 m5 hm65 hc5 hb5 hl5 hml5 hcap5 hfl5_le
                  (h10_5 hr10) hm5'
            · ftactic =>
                exact prepRet0 hQ h5 ext5 vs5 memLen5 m5 hm65 hc5 hb5 hl5 hml5 hcap5 hfl5_le hm5'
            · ftactic =>
                have hr1 : r5 = 1#64 := by
                  rcases hr5 with rfl | rfl | rfl | rfl
                  · exact absurd rfl (by assumption)
                  · rfl
                  · exact absurd rfl (by assumption)
                  · exact absurd rfl (by assumption)
                have ⟨hsp5, _⟩ := h1_5 hr1
                exact prepRet20 hQ h5 ext5 vs5 memLen5 m5 hm65 hc5 hb5 hl5 hml5 hcap5 hfl5_le
                  (searchSparseInv_inconsistent_unsat hsp5 (by assumption)) hm5'
            · ftactic =>
                exact prepRet0 hQ h5 ext5 vs5 memLen5 m5 hm65 hc5 hb5 hl5 hml5 hcap5 hfl5_le hm5'
            · ftactic =>
                exact prepRet0 hQ h5 ext5 vs5 memLen5 m5 hm65 hc5 hb5 hl5 hml5 hcap5 hfl5_le hm5'
            · ftactic =>
                have hr1 : r5 = 1#64 := by
                  rcases hr5 with rfl | rfl | rfl | rfl
                  · exact absurd rfl (by assumption)
                  · rfl
                  · exact absurd rfl (by assumption)
                  · exact absurd rfl (by assumption)
                have ⟨⟨_, hw5⟩, _⟩ := h1_5 hr1
                exact prepRet10 hQ h5 ext5 vs5 memLen5 m5 hm65 hc5 hb5 hl5 hml5 hcap5 hfl5_le
                  hw5.extend_len_le hm5'
            · ftactic =>
                have hr1 : r5 = 1#64 := by
                  rcases hr5 with rfl | rfl | rfl | rfl
                  · exact absurd rfl (by assumption)
                  · rfl
                  · exact absurd rfl (by assumption)
                  · exact absurd rfl (by assumption)
                have ⟨hsp5, hcl5'⟩ := h1_5 hr1
                exact ⟨h5, ext5, vs5, memLen5, ⟨hm65, hc5, hb5, hl5, hsp5, hcl5', hfl5_le⟩,
                  hml5, hcap5, prepWasm_set_hdr h5 h5 rfl (by framecalc)⟩
      · ftactic =>
          exact ⟨h4, ext4, vs4, memLen, ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩,
            Nat.le_refl _, hcap4, prepWasm_set_hdr h4 h4 rfl (by framecalc)⟩
      · ftactic =>
          exact ⟨h4, ext4, vs4, memLen, ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩,
            Nat.le_refl _, hcap4, prepWasm_set_hdr h4 h4 rfl (by framecalc)⟩
      · ftactic =>
          exact ⟨h4, ext4, vs4, memLen, ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩,
            Nat.le_refl _, hcap4, prepWasm_set_hdr h4 h4 rfl (by framecalc)⟩
      · ftactic =>
          exact ⟨h4, ext4, vs4, memLen, ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩,
            Nat.le_refl _, hcap4, prepWasm_set_hdr h4 h4 rfl (by framecalc)⟩

private theorem vibesat_prep_post_prop_wp {Γ : Env}
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hSparse : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hCompact : Γ.Has "kissat_compact" compactSpec)
    (hXg : Γ.Has "vibesat_xorgauss_wasm" vibesatXorgaussWasmSpec)
    (hScale : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec)
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)}
    {vs2 : ArrVals} {vmCtx memBase memLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcap0 : vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    (hQ : VibesatPrepPost F0 hp h0 vmCtx memBase memLen memCap R Q)
    (hinv2 : PrepInv F0 hp h0 h2 ext2 vs2)
    (hm2 : (SearchPrepMem hp h2 ext2 vs2 ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m2) :
    wp Γ Q X (prepPostPropSub hp vmCtx h2.values h2.level) m2 := by
  dsimp only [prepPostPropSub]
  obtain ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ := hinv2
  have hcv2_lt := searchHdrBounds_cur_vars_lt_2p60 hb2
  have hlv2_len : vs2.level.length = h2.max_vars.toNat := hl2 .level (by decide)
  have hv2_len : vs2.values.length = 2 * h2.max_vars.toNat := hl2 .values (by decide)
  have hcv2_le := hb2.dense.cur_vars_le
  refine wp_while_state (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
    (fun st => h2.cur_vars.toNat - st.2.toNat)
    (fun st m' => m' = m2 ∧ st.2.toNat ≤ h2.cur_vars.toNat)
    (fun _ hJw => hJw (0#64, 0#64) m2 ⟨rfl, Nat.zero_le _⟩)
    (fun _ ⟨iu, fi⟩ m_fi ⟨hm_eq, hfi_le⟩ ih => ?_)
  subst m_fi
  dsimp only [Blocks.get] at hfi_le ⊢
  have hm2_pre := hm2
  unfold SearchPrepMem at hm2
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hfi_lt : fi.toNat < h2.cur_vars.toNat := by wnf_omega
        refine wp_join_state (fun iu' : BitVec 64 => (iu', ()))
          (fun _ m' => m' = m2) ?_ ?_
        · intro _ iu' m' hm'
          subst m'
          sym =>
            fsteps_nogrp
            ftactic =>
              have hfi1 : (fi + 1#64).toNat = fi.toNat + 1 := by wnf_omega
              exact ih (iu', fi + 1#64) m2 (by dsimp only; omega) ⟨rfl, by dsimp only; omega⟩
        · intro _ _
          have hm2_lv :
              (Eq (h2.At hp) ⋆ array (t := i32) h2.level vs2.level ⋆
                array (t := i8) h2.values vs2.values ⋆
                (array64 (hp - 2304#64) ext2 ⋆
                  ArrSet h2 (preprocessArrs.filter (· ∉ [.level, .values])) vs2 ⋆
                  swpSchedRegion h2 ⋆ wasmOptFrame vmCtx memBase memLen memCap R)) m2 := by
            have hm2' := hm2
            rw [ArrSet.carve [.level, .values] (by decide) preprocessArrs_nodup (by decide)] at hm2'
            simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm2'
            framecalc using hm2'
          clear hm2 hm2_pre
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic => rfl
            · ftactic => rfl
    · ftactic =>
        refine FC.Ext.wp_join0 (fun m3 => ∃ h3 ext3 vs3,
            PrepInv F0 hp h0 h3 ext3 vs3 ∧
              (SearchPrepMem hp h3 ext3 vs3 ⋆
                wasmOptFrame vmCtx memBase memLen memCap R) m3) ?_ ?_
        · intro _ m3 ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm3⟩
          have hm3_pre := hm3
          unfold SearchPrepMem at hm3
          refine FC.Ext.wp_join0 (fun m4 => ∃ h4 ext4 vs4,
              PrepInv F0 hp h0 h4 ext4 vs4 ∧
                (SearchPrepMem hp h4 ext4 vs4 ⋆
                  wasmOptFrame vmCtx memBase memLen memCap R) m4) ?_ ?_
          · intro _ m4 ⟨h4, ext4, vs4, ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩, hm4⟩
            unfold SearchPrepMem at hm4
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact prepRet20 hQ h4 ext4 vs4 memLen m4 hm64 hc4 hb4 hl4
                    (Nat.le_refl _) hcap0 hfl4
                    (searchSparseInv_inconsistent_unsat hsp4 (by assumption)) hm4
              · ftactic =>
                  exact prepRet0 hQ h4 ext4 vs4 memLen m4 hm64 hc4 hb4 hl4
                    (Nat.le_refl _) hcap0 hfl4 hm4
              · ftactic =>
                  obtain ⟨_, hw4⟩ := hsp4
                  exact prepRet10 hQ h4 ext4 vs4 memLen m4 hm64 hc4 hb4 hl4
                    (Nat.le_refl _) hcap0 hfl4 hw4.extend_len_le hm4
              · ftactic =>
                  exact vibesat_prep_xg_wp hXg hScale hProbe hcap0 hQ
                    ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩
                    (prepWasm_set_hdr h4 h4 rfl (by framecalc))
          · intro J4 hJ4
            refine FC.Ext.wp_join0 (fun m' => m' = m3) ?_ ?_
            · intro _ m' hm'
              subst m'
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_call_of_spec _ _ (Env.Has.of_le hCompact
                      (prepCompactSpecWith_of_spec empHdrFrame_ok) (hp, ()) m3 _ X
                      ⟨F0, h3, ext3, vs3, wasmOptFrame vmCtx memBase memLen memCap R,
                        hm63, hb3, hl3, hsp3,
                        (by unfold empHdrFrame SearchPrepMem; framecalc using hm3),
                        fun rc hc' extc vsc mc hm6c hcc hbc hlc hrc hflc hc20 hc1 hmc => ?_⟩)
                    · unfold empHdrFrame at hmc
                      rw [sep_emp] at hmc
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact prepRet20 hQ hc' extc vsc memLen mc hm6c (hc3.trans hcc) hbc hlc
                              (Nat.le_refl _) hcap0 (Nat.le_trans hflc hfl3)
                              (hc20 (by assumption)) hmc
                        · ftactic =>
                            exact prepRet0 hQ hc' extc vsc memLen mc hm6c (hc3.trans hcc) hbc hlc
                              (Nat.le_refl _) hcap0 (Nat.le_trans hflc hfl3) hmc
                        · ftactic =>
                            have ⟨hspc, hcl_le⟩ := hc1 (by assumption)
                            have hclc : hc'.cur_level = 0#64 := by
                              apply BitVec.eq_of_toNat_eq
                              rw [hcl3] at hcl_le
                              simpa using hcl_le
                            exact ⟨hc', extc, vsc,
                              ⟨hm6c, hc3.trans hcc, hbc, hlc, hspc, hclc,
                                Nat.le_trans hflc hfl3⟩, hmc⟩
                · ftactic =>
                    exact ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm3_pre⟩
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => rfl
                · ftactic => rfl
                · ftactic =>
                    exact ⟨h3, ext3, vs3, ⟨hm63, hc3, hb3, hl3, hsp3, hcl3, hfl3⟩, hm3_pre⟩
        · intro J3 hJ3
          exact prepSweep_wp empHdrFrame empHdrFrame_ok
            (Env.Has.of_le hSparse (sparseCollectSpecWith_of_spec empHdrFrame_ok))
            (Env.Has.of_le hProp (searchPropagateSpecWith_of_spec empHdrFrame_ok))
            (toPrepPostQ (Nat.le_refl _) hcap0 hQ)
            (fun m3 ⟨h3, ext3, vs3, hinv3, hm3⟩ => by
              unfold empHdrFrame at hm3; rw [sep_emp] at hm3
              exact hJ3 m3 ⟨h3, ext3, vs3, hinv3, hm3⟩)
            ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ (add_empHdrFrame hm2_pre)

/-- FrameCalc WP soundness proof for `vibesat_preprocess_m6` against
`Vibesat.Spec.Search.vibesatPreprocessSpec`. -/
public theorem vibesat_preprocess_m6_wp (Γ : Env)
    (hLucky : Γ.Has "kissat_lucky" luckySpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hSparse : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hCompact : Γ.Has "kissat_compact" compactSpec)
    (hXg : Γ.Has "vibesat_xorgauss_wasm" vibesatXorgaussWasmSpec)
    (hCard : Γ.Has "vibesat_card_refute" vibesatCardRefuteSpec)
    (hScale : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec) :
    ∀ xs m Q X, vibesatPreprocessSpec xs m Q X →
      Func.wp Γ vibesat_preprocess_m6_body xs m Q X := by
  rintro ⟨hp, vmCtx, ⟨⟩⟩ m Q X
    ⟨F0, h0, ext0, vs0, memBase, memLen, memCap, R, hm60, hb0, hl0, hsp0, hcl0, hm_raw, hQ⟩
  obtain ⟨hcap0, hm0⟩ := wasmMemInv_pack hm_raw
  unfold Func.wp vibesat_preprocess_m6_body
  unfold SearchPrepMem at hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact prepRet0 hQ h0 ext0 vs0 memLen m hm60 (.refl h0) hb0 hl0 (Nat.le_refl _) hcap0
          (Nat.le_refl _) hm0
    · ftactic =>
        exact prepRet0 hQ h0 ext0 vs0 memLen m hm60 (.refl h0) hb0 hl0 (Nat.le_refl _) hcap0
          (Nat.le_refl _) hm0
    · ftactic =>
        refine wp_call_of_spec _ _ (Env.Has.of_le hLucky (prepLuckySpecWith_of_spec empHdrFrame_ok)
          (hp, ()) m _ X
          ⟨F0, h0, ext0, vs0, wasmOptFrame vmCtx memBase memLen memCap R,
            hm60, hb0, hl0, hsp0, (by unfold empHdrFrame SearchPrepMem; framecalc using hm0),
            fun r1 h1 ext1 vs1 m1 hm61 hcfg1 hb1 hl1 hr1 hfl1 h20_1 h02_1 hex1 hm1 => ?_⟩)
        · unfold empHdrFrame at hm1
          rw [sep_emp] at hm1
          unfold SearchPrepMem at hm1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hr1_eq : r1 = 20#64 := by assumption
                rw [hr1_eq]
                let h1s := h1.set_search_ticks h0.search_ticks
                have hv1 : searchView h1s = searchView h1 := rfl
                exact prepRet20 hQ h1s ext1 vs1 memLen _ hm61 (.of_cfgEq hcfg1)
                  (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1)
                  (Nat.le_refl _) hcap0 hfl1 (h20_1 hr1_eq)
                  (prepWasm_set_hdr h1 h1s rfl (by framecalc))
            · ftactic =>
                have hr1_eq : r1 = 10#64 := by assumption
                rw [hr1_eq]
                let h1s := h1.set_search_ticks h0.search_ticks
                have hv1 : searchView h1s = searchView h1 := rfl
                exact prepRet10 hQ h1s ext1 vs1 memLen _ hm61 (.of_cfgEq hcfg1)
                  (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1)
                  (Nat.le_refl _) hcap0 hfl1 (hex1 hr1_eq)
                  (prepWasm_set_hdr h1 h1s rfl (by framecalc))
            · ftactic =>
                have hr02 : r1 = 0#64 ∨ r1 = 2#64 := by
                  rcases hr1 with rfl | rfl | rfl | rfl
                  · exact .inl rfl
                  · exact .inr rfl
                  · exact absurd rfl (by assumption)
                  · exact absurd rfl (by assumption)
                have ⟨hsp1, _⟩ := h02_1 hr02
                let h1s := h1.set_search_ticks h0.search_ticks
                have hv1 : searchView h1s = searchView h1 := rfl
                have hsp1s := searchSparseInv_of_view hv1 hsp1
                exact prepRet20 hQ h1s ext1 vs1 memLen _ hm61 (.of_cfgEq hcfg1)
                  (searchHdrBounds_of_view hv1 hb1) (arrLensOk_of_cfgEq rfl hl1)
                  (Nat.le_refl _) hcap0 hfl1 (searchSparseInv_inconsistent_unsat hsp1s
                    (by assumption)) (prepWasm_set_hdr h1 h1s rfl (by framecalc))
            · ftactic =>
                have hr02 : r1 = 0#64 ∨ r1 = 2#64 := by
                  rcases hr1 with rfl | rfl | rfl | rfl
                  · exact .inl rfl
                  · exact .inr rfl
                  · exact absurd rfl (by assumption)
                  · exact absurd rfl (by assumption)
                have ⟨hsp1, hcl1⟩ := h02_1 hr02
                let h1s := h1.set_search_ticks h0.search_ticks
                have hv1 : searchView h1s = searchView h1 := rfl
                have hb1s := searchHdrBounds_of_view hv1 hb1
                have hl1s := arrLensOk_of_cfgEq rfl hl1
                have hsp1s := searchSparseInv_of_view hv1 hsp1
                have hc1s : CompactCfgCompat h0 h1s := .of_cfgEq hcfg1
                obtain ⟨F_cur1, hw1s⟩ := hsp1s
                refine wp_call_of_spec _ _ (Env.Has.of_le hProp
                  (searchPropagateSpecWith_of_spec empHdrFrame_ok) (hp, ()) _ _ X
                  ⟨F0, F_cur1, h1s, ext1, vs1, wasmOptFrame vmCtx memBase memLen memCap R,
                    hm61, hb1s, hl1s, hw1s,
                    (by
                      unfold empHdrFrame SearchPrepMem
                      rw [← ArrSet.congr_hdr (h := h1) (h' := h1s) rfl,
                        show swpSchedRegion h1s = swpSchedRegion h1 from rfl]
                      framecalc),
                    fun r2 h2 ext2 vs2 m2 hm62 hcfg2 hb2 hl2 hw2 _ hcl2 hfl2 _ _ hr2 h0_2 h1_2 _
                      hm2 => ?_⟩)
                · unfold empHdrFrame at hm2
                  rw [sep_emp] at hm2
                  have hcl2s : h2.cur_level = 0#64 := hcl2.trans hcl1
                  have hc2 : CompactCfgCompat h0 h2 := hc1s.trans (.of_cfgEq hcfg2)
                  have hfl2_le : h2.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hfl2 hfl1
                  have hsp2 : SearchSparseInv F0 h2 vs2 := ⟨F_cur1, hw2⟩
                  have hm2_pre := hm2
                  unfold SearchPrepMem at hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hconfl := (h1_2 (by assumption)).2.2
                        exact prepRet20 hQ h2 ext2 vs2 memLen m2 hm62 hc2 hb2 hl2 (Nat.le_refl _)
                          hcap0 hfl2_le (level0_unsat_of_conflict hw2 hcl2s hconfl) hm2_pre
                    · ftactic =>
                        exact prepRet0 hQ h2 ext2 vs2 memLen m2 hm62 hc2 hb2 hl2 (Nat.le_refl _)
                          hcap0 hfl2_le hm2_pre
                    · ftactic =>
                        exact prepRet0 hQ h2 ext2 vs2 memLen m2 hm62 hc2 hb2 hl2 (Nat.le_refl _)
                          hcap0 hfl2_le hm2_pre
                    · ftactic =>
                        refine wp_call_of_spec _ _ (hCard (hp, ()) _ _ X
                          ⟨F0, h2, ext2, vs2, wasmOptFrame vmCtx memBase memLen memCap R,
                            hm62, hb2, hl2, hsp2, hcl2s, hm2_pre,
                            fun rC hC vsC mC hcfgC hbC hlC hrC hflC hclC hr1C hr20C hmC => ?_⟩)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hUnsat := (hr20C (by assumption)).1
                              exact prepRet20 hQ hC ext2 vsC memLen mC hm62
                                (hc2.trans (.of_cfgEq hcfgC)) hbC hlC (Nat.le_refl _) hcap0
                                (by rw [hflC]; exact hfl2_le) hUnsat hmC
                          · ftactic =>
                              have hr1 : rC = 1#64 := hrC.resolve_right (by assumption)
                              obtain ⟨rfl, hspC⟩ := hr1C hr1
                              exact vibesat_prep_post_prop_wp hProp hSparse hCompact hXg hScale
                                hProbe hcap0 hQ ⟨hm62, hc2, hbC, hlC, hspC, hclC, hfl2_le⟩ hmC

end LeanQbe.T.Examples.Vibesat.Proofs.Search
