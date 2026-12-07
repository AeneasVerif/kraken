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
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.PrepStages
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.CompactCall
import LeanQbe.T.Examples.Kissat.Proofs.Search.SearchCalls
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `vibesat_preprocess_m6`
(`Vibesat.Proofs.Search.vibesat_preprocess_m6`)

Verifies `vibesat_preprocess_m6_body` against `Vibesat.Spec.Search.vibesatPreprocessSpec`
(`SearchPrepMem` over `39` arrays + `M6HdrExt` + optional `WasmMemInv`), dispatching
level-0 propagation (`vibesat_prep_sweep_wp`), optional `vibesat_xorgauss_wasm`
(`vibesatXorgaussWasmSpec`), and the probe/compact tail (`vibesat_prep_tail_wp`).
(`set_option framecalc.check true`, `0` legacy `Kissat` Proof imports, `0` hub imports,
`0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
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
    (hm4 : (SearchPrepMem hp h4 ext4 vs4 ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m4)
    {k_xg : Expr Val Cont [i64]}
    (hk_eq : k_xg = .group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => vibesatPrepTailExpr hp) .nil)
      (fun Js =>
        .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var vmCtx, Arg.imm 0, ())) fun p7 =>
          .jnz (Arg.var p7.fst)
            (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1024)) fun p8 =>
              .load i64 (Arg.var p8.fst) fun ld =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p9 =>
                  .jnz (Arg.var p9.fst)
                    (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 160)) fun p10 =>
                      .load i64 (Arg.var p10.fst) fun ld =>
                        .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                          fun p11 =>
                          .jnz (Arg.var p11.fst)
                            (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1016)) fun p12 =>
                              .load i64 (Arg.var p12.fst) fun ld =>
                                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                                  fun p13 =>
                                  .jnz (Arg.var p13.fst)
                                    (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 792)) fun p14 =>
                                      .load i64 (Arg.var p14.fst) fun ld =>
                                        .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                          (Arg.var ld, Arg.imm 0, ())) fun p15 =>
                                          .jnz (Arg.var p15.fst)
                                            (.call (as := [i64, i64]) (bs := [i64])
                                              "vibesat_xorgauss_wasm"
                                              (Arg.var hp, Arg.var vmCtx, ()) fun p =>
                                              .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                                (Arg.var p.fst, Arg.imm 20, ())) fun p16 =>
                                                .jnz (Arg.var p16.fst) (.ret (Arg.var p.fst, ()))
                                                  (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                                    (Arg.var p.fst, Arg.imm 10, ())) fun p17 =>
                                                    .jnz (Arg.var p17.fst)
                                                      (.ret (Arg.var p.fst, ()))
                                                      (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                                        (Arg.var p.fst, Arg.imm 0, ())) fun p18 =>
                                                        .jnz (Arg.var p18.fst)
                                                          (.ret (Arg.imm 0, ()))
                                                          (.let_ (op2 (.add i64) (Arg.var hp)
                                                            (Arg.imm 1024)) fun p19 =>
                                                            .load i64 (Arg.var p19.fst) fun ld =>
                                                              .let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                                                (Arg.var ld, Arg.imm 0, ()))
                                                                fun p20 =>
                                                                .jnz (Arg.var p20.fst)
                                                                  (.ret (Arg.imm 20, ()))
                                                                  (.let_ (op2 (.add i64)
                                                                    (Arg.var hp) (Arg.imm 760))
                                                                    fun p21 =>
                                                                    .load i64 (Arg.var p21.fst)
                                                                      fun ld =>
                                                                      .let_ (Op.mk (.cmp .ne i64
                                                                        .bool rfl) (Arg.var ld,
                                                                        Arg.imm 0, ())) fun p22 =>
                                                                        .jnz (Arg.var p22.fst)
                                                                          (.ret (Arg.imm 0, ()))
                                                                          (.let_ (op2 (.add i64)
                                                                            (Arg.var hp)
                                                                            (Arg.imm 168))
                                                                            fun p23 =>
                                                                            .load i64
                                                                              (Arg.var p23.fst)
                                                                              fun ld =>
                                                                              .let_ (Op.mk
                                                                                (.cmp .eq i64 .bool
                                                                                  rfl)
                                                                                (Arg.var ld,
                                                                                  Arg.imm 0, ()))
                                                                                fun p24 =>
                                                                                .jnz
                                                                                  (Arg.var p24.fst)
                                                                                  (.ret
                                                                                    (Arg.imm 0, ()))
                                                                                  (.let_ (op2
                                                                                    (.add i64)
                                                                                    (Arg.var hp)
                                                                                    (Arg.imm 792))
                                                                                    fun p25 =>
                                                                                    .load i64
                                                                                      (Arg.var
                                                                                        p25.fst)
                                                                                      fun ld =>
                                                                                      .let_ (Op.mk
                                                                                        (.cmp .eq
                                                                                          i64 .bool
                                                                                          rfl)
                                                                                        (Arg.var ld,
                                                                                          Arg.imm 0,
                                                                                          ()))
                                                                                        fun p26 =>
                                                                                        .jnz
                                                                                          (Arg.var
                                                                                            p26.fst)
                                                                                          (.ret
                                                                                            (Arg.imm
                                                                                              10,
                                                                                              ()))
                                                                                          (.jump
                                                                                            Js.fst
                                                                                            ()))))
                                                                ))))
                                            (.jump Js.fst ()))
                                    (.jump Js.fst ()))
                            (.jump Js.fst ()))
                    (.jump Js.fst ()))
            (.jump Js.fst ()))) :
    wp Γ Q X k_xg m4 := by
  subst hk_eq
  refine FC.Ext.wp_join0 (fun m5 => ∃ h5 ext5 vs5 memLen5,
      PrepInv F0 hp h0 h5 ext5 vs5 ∧ memLen.toNat ≤ memLen5.toNat ∧
        (vmCtx ≠ 0#64 → memLen5.toNat ≤ memCap.toNat) ∧
        (SearchPrepMem hp h5 ext5 vs5 ⋆ wasmOptFrame vmCtx memBase memLen5 memCap R) m5)
    ?_ ?_
  · intro _ m5 ⟨h5, ext5, vs5, memLen5, hinv5, hml5, hcap5, hm5⟩
    exact vibesat_prep_tail_wp hScale hProbe hml5 hcap5 hQ hinv5 hm5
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
    (hm2 : (SearchPrepMem hp h2 ext2 vs2 ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m2)
    {k_m4 : Expr Val Cont [i64]}
    (hk_m4 : ∀ h4 ext4 vs4 m4,
      PrepInv F0 hp h0 h4 ext4 vs4 →
      (SearchPrepMem hp h4 ext4 vs4 ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m4 →
      wp Γ Q X k_m4 m4) :
    wp Γ Q X
      (.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun p =>
          .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 776)) fun p1 =>
            .load i64 (Arg.var p1.fst) fun ld =>
              .let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.snd.fst, Arg.var ld, ()))
                fun p2 =>
                .jnz (Arg.var p2.fst)
                  (.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun p3 =>
                      .let_ (op2 (.add i64) (Arg.var p.snd.fst) (Arg.imm 1)) fun p4 =>
                        .jump Js.fst (Arg.var p3.fst, Arg.var p4.fst, ())) .nil)
                    (fun Js1 =>
                      .let_ (op2 (.mul i64) (Arg.var p.snd.fst) (Arg.imm 4)) fun p3 =>
                        .let_ (op2 (.add i64) (Arg.var h2.level) (Arg.var p3.fst)) fun p4 =>
                          .load i32 (Arg.var p4.fst) fun ld =>
                            .let_ (Op.mk (.cmp .eq i32 .bool rfl)
                              (Arg.var ld, Arg.imm 0, ())) fun p5 =>
                              .jnz (Arg.var p5.fst)
                                (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p6 =>
                                  .let_ (op2 (.shl i64) (Arg.var p.snd.fst) (Arg.var p6.fst))
                                    fun p7 =>
                                    .let_ (op2 (.add i64) (Arg.var h2.values) (Arg.var p7.fst))
                                      fun p8 =>
                                      .load i8 (Arg.var p8.fst) fun ld =>
                                        .let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun p9 =>
                                          .let_ (Op.mk (.sext 8 32) (Arg.var ld, ())) fun p10 =>
                                            .let_ (Op.mk (.sext 8 32) (Arg.var p9.fst, ()))
                                              fun p11 =>
                                              .let_ (Op.mk (.cmp .ne i32 .bool rfl)
                                                (Arg.var p10.fst, Arg.var p11.fst, ())) fun p12 =>
                                                .jnz (Arg.var p12.fst)
                                                  (.let_ (op2 (.add i64) (Arg.var p.fst)
                                                    (Arg.imm 1)) fun p13 =>
                                                    .jump Js1.fst (Arg.var p13.fst, ()))
                                                  (.jump Js1.fst (Arg.var p.fst, ())))
                                (.jump Js1.fst (Arg.var p.fst, ()))))
                  (.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ =>
                      .group (sig := [[]])
                        (fun _ => Blocks.cons (fun _ => k_m4) .nil)
                        (fun Js4 =>
                          .group (sig := [[]])
                            (fun _ => Blocks.cons (fun _ =>
                              .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 792)) fun p1 =>
                                .load i64 (Arg.var p1.fst) fun ld =>
                                  .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                    (Arg.var ld, Arg.imm 0, ())) fun p2 =>
                                    .jnz (Arg.var p2.fst)
                                      (.call (as := [i64]) (bs := [i64]) "kissat_compact"
                                        (Arg.var hp, ()) fun p3 =>
                                        .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                          (Arg.var p3.fst, Arg.imm 20, ())) fun p4 =>
                                          .jnz (Arg.var p4.fst) (.ret (Arg.imm 20, ()))
                                            (.let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                              (Arg.var p3.fst, Arg.imm 1, ())) fun p5 =>
                                              .jnz (Arg.var p5.fst) (.ret (Arg.imm 0, ()))
                                                (.jump Js4.fst ())))
                                      (.jump Js4.fst ())) .nil)
                            (fun Js4a =>
                              .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p1 =>
                                .load i64 (Arg.var p1.fst) fun ld =>
                                  .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                    (Arg.var ld, Arg.imm 0, ())) fun p2 =>
                                    .jnz (Arg.var p2.fst) (.jump Js4a.fst ())
                                      (.let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                        (Arg.var p.fst, Arg.imm 0, ())) fun p3 =>
                                        .jnz (Arg.var p3.fst) (.jump Js4a.fst ())
                                          (.jump Js4.fst ()))))) .nil)
                    (fun J3 => vibesatPrepSweepExpr hp p.fst J3.fst))) .nil)
        (fun Js => .jump Js.fst (Arg.imm 0, Arg.imm 0, ()))) m2 := by
  have _ := hXg
  have _ := hScale
  have _ := hProbe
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
        have hfi_lt : fi.toNat < h2.cur_vars.toNat := by bv_omega
        refine wp_join_state (fun iu' : BitVec 64 => (iu', ()))
          (fun _ m' => m' = m2) ?_ ?_
        · intro _ iu' m' hm'
          subst m'
          sym =>
            fsteps_nogrp
            ftactic =>
              have hfi1 : (fi + 1#64).toNat = fi.toNat + 1 := by bv_omega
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
            simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm2'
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
          · intro _ m4 ⟨h4, ext4, vs4, hinv4, hm4⟩
            exact hk_m4 h4 ext4 vs4 m4 hinv4 hm4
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
          exact vibesat_prep_sweep_wp hSparse hProp hcap0 hQ hJ3
            ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ hm2_pre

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
                              refine vibesat_prep_post_prop_wp hProp hSparse hCompact hXg hScale
                                hProbe hcap0 hQ ⟨hm62, hc2, hbC, hlC, hspC, hclC, hfl2_le⟩ hmC
                                fun h4 ext4 vs4 m4 hinv4 hm4 => ?_
                              obtain ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩ := hinv4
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
                                      (by unfold PrepInv
                                          exact ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩)
                                      (prepWasm_set_hdr h4 h4 rfl (by framecalc)) rfl

end LeanQbe.T.Examples.Vibesat.Proofs.Search
