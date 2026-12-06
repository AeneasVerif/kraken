/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Search.vibesat_preprocess_m6
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.CompactCall
import LeanQbe.T.Examples.Kissat.Proofs.Search.SearchCalls
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# Staged FrameCalc WP Helpers for `vibesat_preprocess_m6`
(`Vibesat.Proofs.Search.PrepStages`)

Modularizes the level-0 sparse-collect/propagate loop (`vibesat_prep_sweep_wp`), the
optional `vibesat_xorgauss_wasm` stage (`vibesat_prep_xg_wp`), and the post-XorGauss
probe/compact tail (`vibesat_prep_tail_wp`) for `vibesat_preprocess_m6`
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
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

public theorem prepWasm_set_hdr {hp : BitVec 64} (h h' : FullHdr)
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hc : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆
      swpSchedRegion h ⋆ R) m) :
    (SearchPrepMem hp h' ext vs ⋆ R) m := by
  unfold SearchPrepMem
  rw [← ArrSet.congr_hdr hc, (CompactCfgCompat.of_cfgEq hc).swpSchedRegion_eq]
  framecalc

@[expose] public def PrepInv (F0 : CNF Nat) (hp : BitVec 64) (h0 h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Prop :=
  M6Geom hp ext ∧ CompactCfgCompat h0 h ∧ SearchHdrBounds h ∧ ArrLensOk h preprocessArrs vs ∧
    SearchSparseInv F0 h vs ∧ h.cur_level = 0#64 ∧ h.fuel.toNat ≤ h0.fuel.toNat

private structure PrepLoopSt where
  h : FullHdr
  ext : List (BitVec 64)
  vs : ArrVals

public abbrev VibesatPrepPost (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr)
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

public theorem prepRet0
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

public theorem prepRet20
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

public theorem prepRet10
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

public abbrev vibesatPrepSweepExpr (hp iu : Val i64) (J3 : Cont []) : Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 512)) fun p =>
          .store (t := i64) (Arg.imm 0) (Arg.var p.fst) (.jump J3 ())) .nil)
        (fun Js =>
          .group (sig := [[]]) (fun Js_2 => Blocks.cons (fun _ =>
            .jnz (Arg.imm true)
              (.call (as := [i64]) (bs := [i64]) "kissat_sparse_collect" (Arg.var hp, ()) fun p =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 2, ())) fun p1 =>
                  .jnz (Arg.var p1.fst) (.ret (Arg.imm 20, ()))
                    (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 3, ())) fun p2 =>
                      .jnz (Arg.var p2.fst) (.jump Js.fst ())
                        (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p3 =>
                          .load i64 (Arg.var p3.fst) fun ld =>
                            .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                              fun p4 =>
                              .jnz (Arg.var p4.fst) (.jump Js.fst ())
                                (.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                                  (Arg.var hp, ()) fun p5 =>
                                  .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                    (Arg.var p5.fst, Arg.imm 1, ())) fun p6 =>
                                    .jnz (Arg.var p6.fst) (.ret (Arg.imm 20, ()))
                                      (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                        (Arg.var p5.fst, Arg.imm 2, ())) fun p7 =>
                                        .jnz (Arg.var p7.fst) (.jump Js.fst ())
                                          (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                            (Arg.var p.fst, Arg.imm 0, ())) fun p8 =>
                                            .jnz (Arg.var p8.fst)
                                              (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 152))
                                                fun p9 =>
                                                .load i64 (Arg.var p9.fst) fun ld =>
                                                  .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144))
                                                    fun q =>
                                                    .load i64 (Arg.var q.fst) fun ld1 =>
                                                      .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                                                        (Arg.var ld, Arg.var ld1, ())) fun c =>
                                                        .jnz (Arg.var c.fst) (.jump Js.fst ())
                                                          (.jump Js_2.fst ()))
                                              (.jump Js_2.fst ())))))))
              (.jump Js.fst ())) .nil)
            (fun Js_2 => .jump Js_2.fst ()))) .nil)
    (fun Js =>
      .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 512)) fun p =>
        .load i64 (Arg.var p.fst) fun ld =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst ())
              (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 144)) fun p =>
                .load i64 (Arg.var p.fst) fun ld =>
                  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
                    .jnz (Arg.var p.fst) (.jump Js.fst ())
                      (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var iu, Arg.imm 0, ())) fun p =>
                        .jnz (Arg.var p.fst) (.jump Js.fst ()) (.jump J3 ()))))

public theorem vibesat_prep_sweep_wp {Γ : Env}
    (hSparse : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    {F0 : CNF Nat} {hp iu : BitVec 64} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)}
    {vs2 : ArrVals} {vmCtx memBase memLen memCap : BitVec 64} {R : Mem 64 → Prop}
    {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcap : vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    (hQ : VibesatPrepPost F0 hp h0 vmCtx memBase memLen memCap R Q)
    {J3 : Cont []}
    (hJ3 : ∀ m3, (∃ h3 ext3 vs3, PrepInv F0 hp h0 h3 ext3 vs3 ∧
        (SearchPrepMem hp h3 ext3 vs3 ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m3) → J3 () m3)
    (hinv2 : PrepInv F0 hp h0 h2 ext2 vs2)
    (hm2 : (SearchPrepMem hp h2 ext2 vs2 ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m2) :
    wp Γ Q X (vibesatPrepSweepExpr hp iu J3) m2 := by
  dsimp only [vibesatPrepSweepExpr]
  refine FC.Ext.wp_join0 (fun ms => PrepInv F0 hp h0 h2 ext2 vs2 ∧
      (SearchPrepMem hp h2 ext2 vs2 ⋆ wasmOptFrame vmCtx memBase memLen memCap R) ms) ?_ ?_
  · intro _ ms ⟨hinv_s, hms⟩
    refine FC.Ext.wp_join0 (fun mb => ∃ hb_s extb vsb,
        PrepInv F0 hp h0 hb_s extb vsb ∧
          (SearchPrepMem hp hb_s extb vsb ⋆ wasmOptFrame vmCtx memBase memLen memCap R) mb) ?_ ?_
    · intro _ mb ⟨hb_s, extb, vsb, ⟨hm6b, hcb, hbb, hlb, hspb, hclb, hflb⟩, hmb⟩
      unfold SearchPrepMem at hmb
      sym =>
        fsteps_nogrp
        ftactic =>
          let hbf := hb_s.set_unflushed 0#64
          have hvb : searchView hbf = searchView hb_s := rfl
          refine ⟨hbf, extb, vsb,
            ⟨hm6b, hcb.trans (.of_cfgEq rfl), searchHdrBounds_of_view hvb hbb,
              arrLensOk_of_cfgEq rfl hlb, searchSparseInv_of_view hvb hspb, hclb, hflb⟩, ?_⟩
          refine prepWasm_set_hdr hb_s hbf rfl ?_
          framecalc
    · intro Jb hJb
      fwhile (proj := fun _ : PrepLoopSt => ())
        (μ := fun st : PrepLoopSt =>
          2 * st.h.cur_vars.toNat - searchAssignedLitCount (2 * st.h.cur_vars.toNat) st.vs.values)
        (inv := fun st : PrepLoopSt => PrepInv F0 hp h0 st.h st.ext st.vs)
        (mem := fun st : PrepLoopSt => SearchPrepMem hp st.h st.ext st.vs)
        (R := wasmOptFrame vmCtx memBase memLen memCap R)
      · rename_i Jw hJw
        exact hJw ⟨h2, ext2, vs2⟩ _ hinv_s hms
      · rename_i _Jw st ma hinv_a hma ih
        rcases st with ⟨ha, exta, vsa⟩
        rcases hinv_a with ⟨hm6a, hca, hba, hla, hspa, hcla, hfla⟩
        dsimp only at *
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ (hSparse (hp, ()) ma _ X
              ⟨F0, ha, exta, vsa, wasmOptFrame vmCtx memBase memLen memCap R,
                hm6a, hba, hla, hspa, hcla, hma,
                fun r_s hs exts vss ms' hm6s hcfs hbs hls hsps hcvs hcls hfls hrs _ hvp_s h1u_s h20s
                  _ hms' => ?_⟩)
            have hcs := hca.trans (.of_cfgEq hcfs)
            have hfls_le := hfls ▸ hfla
            unfold SearchPrepMem at hms'
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact prepRet20 hQ hs exts vss memLen ms' hm6s hcs hbs hls (Nat.le_refl _) hcap
                    hfls_le (h20s (by assumption)) hms'
              · ftactic =>
                  exact ⟨hs, exts, vss, ⟨hm6s, hcs, hbs, hls, hsps, hcls, hfls_le⟩, hms'⟩
              · ftactic =>
                  obtain ⟨Fcs, hws⟩ := hsps
                  refine wp_call_of_spec _ _ (hProp (hp, ()) ms' _ X
                    ⟨F0, Fcs, hs, exts, vss, wasmOptFrame vmCtx memBase memLen memCap R,
                      hm6s, hbs, hls, hws, hms',
                      fun r_p hp_s extp vsp mp hm6p hcfp hbp hlp hwp hcvp hclp hflp _htep hvp_p hrp
                        h0p h1p _ hmp => ?_⟩)
                  have hcp := hcs.trans (.of_cfgEq hcfp)
                  have hclp' := hclp.trans hcls
                  have hflp_le := Nat.le_trans hflp hfls_le
                  have hspp : SearchSparseInv F0 hp_s vsp := ⟨Fcs, hwp⟩
                  unfold SearchPrepMem at hmp
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hconfl := (h1p (by assumption)).2.2
                        exact prepRet20 hQ hp_s extp vsp memLen mp hm6p hcp hbp hlp (Nat.le_refl _)
                          hcap hflp_le (level0_unsat_of_conflict hwp hclp' hconfl) hmp
                    · ftactic =>
                        exact ⟨hp_s, extp, vsp, ⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩, hmp⟩
                    · ftactic =>
                        exact ⟨hp_s, extp, vsp, ⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩, hmp⟩
                    · ftactic =>
                        have hr1s : r_s = 1#64 := by
                          rcases hrs with rfl | rfl | rfl | rfl
                          · exact absurd rfl (by assumption)
                          · rfl
                          · exact absurd rfl (by assumption)
                          · exact absurd rfl (by assumption)
                        obtain ⟨l_u, hl_u_lt, hv_u1, hv_u0⟩ := h1u_s hr1s
                        have hcv_p_s : hp_s.cur_vars.toNat = hs.cur_vars.toNat := by rw [hcvp]
                        have hcv_s_a : hs.cur_vars.toNat = ha.cur_vars.toNat := by rw [hcvs]
                        have hvp_s' : ∀ l < 2 * hs.cur_vars.toNat,
                            vsa.values[l]?.getD 0#8 ≠ 0#8 → vss.values[l]? = vsa.values[l]? := by
                          simpa [hcv_s_a] using hvp_s
                        have hvp_p' : ∀ l < 2 * hs.cur_vars.toNat,
                            vss.values[l]?.getD 0#8 ≠ 0#8 → vsp.values[l]? = vss.values[l]? := hvp_p
                        have hlt_s := searchAssignedLitCount_lt hvp_s' hl_u_lt hv_u0
                          (by rw [hv_u1]; decide)
                        have hle_p := searchAssignedLitCount_mono hvp_p'
                        have hcnt_le :=
                          searchAssignedLitCount_le (2 * hp_s.cur_vars.toNat) vsp.values
                        have hmeas :
                            2 * hp_s.cur_vars.toNat -
                                searchAssignedLitCount (2 * hp_s.cur_vars.toNat) vsp.values <
                              2 * ha.cur_vars.toNat -
                                searchAssignedLitCount (2 * ha.cur_vars.toNat) vsa.values := by
                          rw [hcv_p_s] at hcnt_le ⊢
                          rw [hcv_s_a] at hlt_s hle_p hcnt_le ⊢
                          omega
                        exact ih ⟨hp_s, extp, vsp⟩ mp hmeas
                          ⟨hm6p, hcp, hbp, hlp, hspp, hclp', hflp_le⟩ hmp
  · intro Js hJs
    obtain ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩ := hinv2
    unfold SearchPrepMem at hm2
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩
      · ftactic => exact ⟨⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩
      · ftactic => exact ⟨⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩
      · ftactic => exact ⟨h2, ext2, vs2, ⟨hm62, hc2, hb2, hl2, hsp2, hcl2s, hfl2_le⟩, hm2⟩

public abbrev vibesatPrepL50Expr (hp : Val i64) : Expr Val Cont [i64] :=
  .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1024)) fun p39 =>
    .load i64 (Arg.var p39.fst) fun ld =>
      .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p40 =>
        .jnz (Arg.var p40.fst) (.ret (Arg.imm 20, ()))
          (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p41 =>
            .load i64 (Arg.var p41.fst) fun ld =>
              .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p42 =>
                .jnz (Arg.var p42.fst) (.ret (Arg.imm 0, ()))
                  (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 792)) fun p43 =>
                    .load i64 (Arg.var p43.fst) fun ld =>
                      .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                        (Arg.var ld, Arg.imm 0, ())) fun p44 =>
                        .jnz (Arg.var p44.fst) (.ret (Arg.imm 10, ()))
                          (.call (as := [i64, i64]) (bs := [i64])
                            "kissat_scale_delta_probe" (Arg.var hp, Arg.imm 100, ()) fun p45 =>
                            .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 976)) fun p46 =>
                              .store (Arg.var p45.fst) (Arg.var p46.fst)
                                (.call (as := [i64, i64]) (bs := [i64])
                                  "kissat_scale_delta_probe"
                                  (Arg.var hp, Arg.imm 500, ()) fun p47 =>
                                  .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 992)) fun q =>
                                    .store (Arg.var p47.fst) (Arg.var q.fst)
                                      (.ret (Arg.imm 1, ()))))))

public abbrev vibesatPrepTailExpr (hp : Val i64) : Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
    (Arg.var hp, Arg.imm 100, ()) fun p26 =>
    .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 976)) fun p27 =>
      .store (Arg.var p26.fst) (Arg.var p27.fst)
        (.call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
          (Arg.var hp, Arg.imm 500, ()) fun p28 =>
          .let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 992)) fun p29 =>
            .store (Arg.var p28.fst) (Arg.var p29.fst)
              (.call (as := [i64, .bool]) (bs := [i64]) "kissat_probe"
                (Arg.var hp, Arg.imm true, ()) fun p30 =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p30.fst, Arg.imm 20, ())) fun p31 =>
                  .jnz (Arg.var p31.fst) (.ret (Arg.imm 20, ()))
                    (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 1024)) fun p32 =>
                      .load i64 (Arg.var p32.fst) fun ld =>
                        .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                          fun p33 =>
                          .jnz (Arg.var p33.fst) (.ret (Arg.imm 20, ()))
                            (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 760)) fun p34 =>
                              .load i64 (Arg.var p34.fst) fun ld =>
                                .let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                  (Arg.var ld, Arg.imm 0, ())) fun p35 =>
                                  .jnz (Arg.var p35.fst) (.ret (Arg.imm 0, ()))
                                    (.let_ (op2 (.add i64) (Arg.var hp) (Arg.imm 168)) fun p36 =>
                                      .load i64 (Arg.var p36.fst) fun ld =>
                                        .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                          (Arg.var ld, Arg.imm 0, ())) fun p37 =>
                                          .jnz (Arg.var p37.fst) (.ret (Arg.imm 0, ()))
                                            (vibesatPrepL50Expr hp))))))

public theorem vibesat_prep_tail_wp {Γ : Env}
    (hScale : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec)
    (hProbe : Γ.Has "kissat_probe" probeSpec)
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h4 : FullHdr} {ext4 : List (BitVec 64)}
    {vs4 : ArrVals} {vmCtx memBase memLen memLen4 memCap : BitVec 64} {R : Mem 64 → Prop}
    {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hml4 : memLen.toNat ≤ memLen4.toNat)
    (hcap4 : vmCtx ≠ 0#64 → memLen4.toNat ≤ memCap.toNat)
    (hQ : VibesatPrepPost F0 hp h0 vmCtx memBase memLen memCap R Q)
    (hinv4 : PrepInv F0 hp h0 h4 ext4 vs4)
    (hm4 : (SearchPrepMem hp h4 ext4 vs4 ⋆ wasmOptFrame vmCtx memBase memLen4 memCap R) m4) :
    wp Γ Q X (vibesatPrepTailExpr hp) m4 := by
  obtain ⟨hm64, hc4, hb4, hl4, hsp4, hcl4, hfl4⟩ := hinv4
  unfold SearchPrepMem at hm4
  dsimp only [vibesatPrepTailExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hScale (hp, 100#64, ()) m4 _ X
        ⟨h4, array64 (hp - 2304#64) ext4 ⋆ ArrSet h4 preprocessArrs vs4 ⋆
          swpSchedRegion h4 ⋆ wasmOptFrame vmCtx memBase memLen4 memCap R,
          by framecalc, fun d1 => ?_⟩)
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ (hScale (hp, 500#64, ()) _ _ X
            ⟨h4.set_probe_limit d1,
              array64 (hp - 2304#64) ext4 ⋆ ArrSet h4 preprocessArrs vs4 ⋆
                swpSchedRegion h4 ⋆ wasmOptFrame vmCtx memBase memLen4 memCap R,
              by framecalc, fun d2 => ?_⟩)
          let h4p := (h4.set_probe_limit d1).set_elim_limit d2
          have hv4 : searchView h4p = searchView h4 := rfl
          have hb4p := searchHdrBounds_of_view hv4 hb4
          have hl4p := arrLensOk_of_cfgEq rfl hl4
          have hsp4p := searchSparseInv_of_view hv4 hsp4
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hProbe (hp, true, ()) _ _ X
                ⟨F0, h4p, ext4, vs4, wasmOptFrame vmCtx memBase memLen4 memCap R,
                  hm64, hb4p, hl4p, hsp4p, hcl4, prepWasm_set_hdr h4 h4p rfl (by framecalc),
                  fun rp hp' extp vsp mp hm6p hcp hbp hlp hflp hrp hp20 hp1_inc hp1 hmp => ?_⟩)
              have hc_p := hc4.trans (.of_cfgEq hcp)
              have hflp_le := Nat.le_trans hflp hfl4
              unfold SearchPrepMem at hmp
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact prepRet20 hQ hp' extp vsp memLen4 mp hm6p hc_p hbp hlp hml4 hcap4
                      hflp_le (hp20 (by assumption)) hmp
                · ftactic =>
                    have hr1p : rp = 1#64 := Or.resolve_right hrp (by assumption)
                    exact prepRet20 hQ hp' extp vsp memLen4 mp hm6p hc_p hbp hlp hml4 hcap4
                      hflp_le (hp1_inc hr1p (by assumption)) hmp
                · ftactic =>
                    exact prepRet0 hQ hp' extp vsp memLen4 mp hm6p hc_p hbp hlp hml4 hcap4
                      hflp_le hmp
                · ftactic =>
                    exact prepRet0 hQ hp' extp vsp memLen4 mp hm6p hc_p hbp hlp hml4 hcap4
                      hflp_le hmp
                · ftactic =>
                    have hr1p : rp = 1#64 := Or.resolve_right hrp (by assumption)
                    have ⟨⟨_, hw5⟩, _⟩ := hp1 hr1p (by assumption)
                    exact prepRet10 hQ hp' extp vsp memLen4 mp hm6p hc_p hbp hlp hml4
                      hcap4 hflp_le hw5.extend_len_le hmp
                · ftactic =>
                    have hr1p : rp = 1#64 := Or.resolve_right hrp (by assumption)
                    have ⟨hspp, hclp⟩ := hp1 hr1p (by assumption)
                    refine wp_call_of_spec _ _ (hScale (hp, 100#64, ()) mp _ X
                      ⟨hp', array64 (hp - 2304#64) extp ⋆
                        ArrSet hp' preprocessArrs vsp ⋆ swpSchedRegion hp' ⋆
                        wasmOptFrame vmCtx memBase memLen4 memCap R,
                        by framecalc, fun e1 => ?_⟩)
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_of_spec _ _ (hScale (hp, 500#64, ()) _ _ X
                          ⟨hp'.set_probe_limit e1,
                            array64 (hp - 2304#64) extp ⋆
                              ArrSet hp' preprocessArrs vsp ⋆ swpSchedRegion hp' ⋆
                              wasmOptFrame vmCtx memBase memLen4 memCap R,
                            by framecalc, fun e2 => ?_⟩)
                        let h5p := (hp'.set_probe_limit e1).set_elim_limit e2
                        have hv5 : searchView h5p = searchView hp' := rfl
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine hQ 1#64 h5p extp vsp memLen4 _ hm6p
                              (hc_p.trans (.of_cfgEq rfl))
                              (searchHdrBounds_of_view hv5 hbp)
                              (arrLensOk_of_cfgEq rfl hlp) hml4
                              (.inr (.inl rfl)) hflp_le
                              (fun x => absurd x (by decide))
                              (fun _ => ⟨searchSparseInv_of_view hv5 hspp, hclp⟩)
                              (fun x => absurd x (by decide))
                              (wasmMemInv_unpack hcap4
                                (prepWasm_set_hdr hp' h5p rfl (by framecalc)))

end LeanQbe.T.Examples.Vibesat.Proofs.Search
