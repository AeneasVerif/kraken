/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Analyze.ShimBase
import LeanQbe.T.Logic.MemLemmas

/-!
# Extra-Frame Predicates & Bidirectional `FullM6HdrMem` Reconstructors (`Proof.Analyze.ShimFrames`)

Defines the `4` extra-frame predicates (`reasonsExtraFrame`, `restoreBumpExtraFrame`,
`failedLitExtraFrame`, `analyzeExtraFrame`) and their open/reconstruct/invariant lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Analyze
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

private theorem hdr_cap_toNat_of_cfgEq {c : FullCfg} {s : FullState} {h : FullHdr}
    (hcfg : (toFullHdr c s).CfgEq h) :
    h.max_vars.toNat = c.max_vars ∧ h.arena_cap.toNat = c.arena_cap ∧ h.wcap.toNat = c.wcap ∧
    h.delayed_cap.toNat = c.delayed_cap ∧ h.scratch_cap.toNat = c.scratch_cap ∧
    h.red_cap.toNat = c.red_cap ∧ h.extend_cap.toNat = c.extend_cap := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ := hdr_cap_toNat_eqs c s
  exact ⟨(congrArg (fun x => x.max_vars.toNat) hcfg).trans h1,
    (congrArg (fun x => x.arena_cap.toNat) hcfg).trans h2,
    (congrArg (fun x => x.wcap.toNat) hcfg).trans h3,
    (congrArg (fun x => x.delayed_cap.toNat) hcfg).trans h4,
    (congrArg (fun x => x.scratch_cap.toNat) hcfg).trans h5,
    (congrArg (fun x => x.red_cap.toNat) hcfg).trans h6,
    (congrArg (fun x => x.extend_cap.toNat) hcfg).trans h7⟩

/-! ## 5. Extra-Frame #1: `reasonsExtraFrame` (`6`-Array Footprint) -/

@[expose] public def reasonsTags : List ArrayFieldTag :=
  [.mark, .level, .reason, .tmp_lits, .arena, .work_stk1]

public theorem reasonsTags_nodup : reasonsTags.Nodup := by decide

@[expose] public def reasonsExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ reasonsTags)

@[expose] public def reasonsCoreMask (k : FullCoreState) : FullCoreState :=
  { k with mrk := [], lvl := [], rsns := [], tmp := [], arena := [], min_clr_len := 0 }

@[expose] public def reasonsExtraFrame (c : FullCfg) (s0 : FullState)
    (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop :=
  fun m =>
    ∃ (s_ex : FullState),
      hp = c.hdr ∧
      RestoreBumpHdrFrame (toFullHdr c s0) h ∧
      reasonsCoreMask s_ex.core = reasonsCoreMask s0.core ∧
      s_ex.LengthsOk c ∧
      ScratchModifies.extPres s0 s_ex ∧
      s_ex.scratch.work_stk2 = s0.scratch.work_stk2 ∧
      (ArrSet h reasonsExtraTags (toArrVals s_ex) ⋆ c.pad) m

public theorem reasonsExtraFrame_hdr (c : FullCfg) (s0 : FullState) :
    ∀ hp h h', RestoreBumpHdrFrame h h' →
      reasonsExtraFrame c s0 hp h = reasonsExtraFrame c s0 hp h' := by
  intro hp h h' hf; funext m; apply propext; constructor
  · rintro ⟨s_ex, rfl, h0, hm, hl, hex, hw2, hmem⟩
    exact ⟨s_ex, rfl, h0.trans hf, hm, hl, hex, hw2, by rwa [← ArrSet.congr_hdr hf.cfg]⟩
  · rintro ⟨s_ex, rfl, h0, hm, hl, hex, hw2, hmem⟩
    exact ⟨s_ex, rfl, h0.trans (restoreBumpHdrFrame_symm hf), hm, hl, hex, hw2,
      by rwa [ArrSet.congr_hdr hf.cfg]⟩

public theorem open_reasonsM6 {c : FullCfg} {ext : List (BitVec 64)} {s0 s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hf : RestoreBumpHdrFrame (toFullHdr c s0) (toFullHdr c s))
    (hmask : reasonsCoreMask s.core = reasonsCoreMask s0.core)
    (hlen : s.LengthsOk c) (hext : ScratchModifies.extPres s0 s)
    (hws2 : s.scratch.work_stk2 = s0.scratch.work_stk2)
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (AnalyzeReasonsMem c.hdr (toFullHdr c s) ext s.core.mrk s.core.lvl s.core.rsns s.core.tmp
      s.core.arena s.scratch.work_stk1 ⋆ reasonsExtraFrame c s0 c.hdr (toFullHdr c s) ⋆ R) m := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s reasonsTags reasonsTags_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have h6 : ArrSet (toFullHdr c s) reasonsTags (toArrVals s) =
      (array (t := i8) (toFullHdr c s).mark s.core.mrk ⋆
       array (t := i32) (toFullHdr c s).level s.core.lvl ⋆
       array (t := i32) (toFullHdr c s).reason s.core.rsns ⋆
       array (t := i32) (toFullHdr c s).tmp_lits s.core.tmp ⋆
       array (t := i32) (toFullHdr c s).arena s.core.arena ⋆
       array (t := i32) (toFullHdr c s).work_stk1 s.scratch.work_stk1) := by
    simp only [ArrSet, reasonsTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc]
  rw [h6] at hm
  have hm1 : (AnalyzeReasonsMem c.hdr (toFullHdr c s) ext s.core.mrk s.core.lvl s.core.rsns
      s.core.tmp s.core.arena s.scratch.work_stk1 ⋆
      (ArrSet (toFullHdr c s) reasonsExtraTags (toArrVals s) ⋆ c.pad) ⋆ R) m := by
    simpa only [AnalyzeReasonsMem, reasonsExtraTags, sep_assoc] using hm
  exact sep_mono_mid (fun _ h2 => ⟨s, rfl, hf, hmask, hlen, hext, hws2, h2⟩) hm1

public theorem reconstruct_reasonsM6 {c : FullCfg} {s0 : FullState} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {mrk : List (BitVec 8)} {lvl rsns tmp ar ws1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hb : AnalyzeReasonsBounds hp h ext mrk lvl rsns tmp ar ws1)
    (hm : (AnalyzeReasonsMem hp h ext mrk lvl rsns tmp ar ws1 ⋆
      reasonsExtraFrame c s0 hp h ⋆ R) m) :
    ∃ (s : FullState),
      hp = c.hdr ∧
      toFullHdr c s = h ∧
      s.LengthsOk c ∧
      s.core = { s0.core with mrk := mrk, lvl := lvl, rsns := rsns, tmp := tmp, arena := ar,
                              min_clr_len := h.min_clr_len.toNat } ∧
      s.scratch.work_stk1 = ws1 ∧
      ScratchModifies.extPres s0 s ∧
      s.scratch.work_stk2 = s0.scratch.work_stk2 ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  rw [sep_iff] at hm; rcases hm with ⟨m12, m3, hu1, hd1, hm12, h3⟩
  rw [sep_iff] at hm12
  rcases hm12 with ⟨m1, m2, hu2, hd2, h1, ⟨s_ex, rfl, hf0, hmask_ex, hlen_ex, hex_ex, hws2_ex, h2⟩⟩
  have hm : (AnalyzeReasonsMem c.hdr h ext mrk lvl rsns tmp ar ws1 ⋆
      (ArrSet h reasonsExtraTags (toArrVals s_ex) ⋆ c.pad) ⋆ R) m :=
    sep_iff.mpr ⟨m12, m3, hu1, hd1, sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, h2⟩, h3⟩
  let s1 : FullState :=
    { core := { s_ex.core with mrk := mrk, lvl := lvl, rsns := rsns, tmp := tmp, arena := ar }
      scratch := { s_ex.scratch with work_stk1 := ws1 } }
  let s := s1.withHdr h
  have hcfg1 : (toFullHdr c s1).CfgEq h := hf0.cfg
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr hcfg1
  have hcore_eq_s0 : coreHdrExceptMcl (toFullHdr c s1) = coreHdrExceptMcl (toFullHdr c s0) := by
    have hm1 := hmask_ex
    rcases s_ex with ⟨kc, _⟩; rcases s0 with ⟨k0, _⟩; cases kc; cases k0
    dsimp only [reasonsCoreMask] at hm1; simp only [FullCoreState.mk.injEq] at hm1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, _, h25, h26, h27, h28, _⟩ := hm1
    dsimp only [s1, coreHdrExceptMcl, toFullHdr, toKissatDimacs]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28]
  have hmc_ex_lt : s1.core.min_clr_len < 2 ^ 64 := by
    have hmx := c.hmaxv; unfold dimacsBound at hmx
    have := hlen_ex.core_ok.min_clr_len_le; change s_ex.core.min_clr_len < 2 ^ 64; omega
  have hs_core1 : s.core = { s1.core with min_clr_len := h.min_clr_len.toNat } :=
    withHdr_core_of_coreExceptMcl (hf0.core.trans hcore_eq_s0.symm) hmc_ex_lt
  have hs_core : s.core =
      { s0.core with mrk := mrk, lvl := lvl, rsns := rsns, tmp := tmp, arena := ar,
                     min_clr_len := h.min_clr_len.toNat } := by
    rw [hs_core1]
    rcases s_ex with ⟨kc, _⟩; rcases s0 with ⟨k0, _⟩; cases kc; cases k0
    dsimp only [reasonsCoreMask] at hmask_ex; simp only [FullCoreState.mk.injEq] at hmask_ex
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, _, h25, h26, h27, h28, h29, h30, _, h31, _, _, h32, h33, _, h34,
      h35, h36, h37, h38, h39, _, h40⟩ := hmask_ex
    dsimp only [s1]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
      h37, h38, h39, h40]
  have hel_eq : s.scratch.extend_len = s0.scratch.extend_len := by
    have h1' : h.extend_len = (toFullHdr c s1).extend_len := by
      rw [hf0.extend_len]; dsimp only [toFullHdr, s1]; rw [hex_ex.2]
    exact (withHdr_extend_len_of_eq h1').trans hex_ex.2
  have hex_s : ScratchModifies.extPres s0 s := ⟨hex_ex.1, hel_eq⟩
  obtain ⟨hmv, hac, _, _, _, _, _⟩ := hdr_cap_toNat_of_cfgEq hf0.cfg
  have hlen : s.LengthsOk c := by
    refine ⟨?_, { hlen_ex.scratch_ok with work_stk1_len := hb.ws1_len.trans (by rw [hmv]) }⟩
    rw [hs_core1]
    exact
      { hlen_ex.core_ok with
        mrk_len := hb.mrk_len.trans hmv, lvl_len := hb.lvl_len.trans hmv
        rsns_len := hb.rsns_len.trans hmv, tmp_len_arr := hb.tmp_len_arr.trans hmv
        arena_len_arr := hb.ar_len.trans hac
        min_clr_len_le := by rw [← hmv]; exact hb.min_clr_len_le }
  have hm_out : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s reasonsTags reasonsTags_nodup, hhdr]
    have h6 : ArrSet h reasonsTags (toArrVals s) =
        (array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1) := by
      simp only [ArrSet, reasonsTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc,
        s, s1, withHdr_core_mrk, withHdr_core_lvl, withHdr_core_rsns, withHdr_core_tmp,
        withHdr_core_arena, withHdr_scratch_work_stk1]
    have ha2 : ArrSet h reasonsExtraTags (toArrVals s) =
        ArrSet h reasonsExtraTags (toArrVals s_ex) :=
      ArrSet.congr_vals fun a ha => by
        cases a <;> first | rfl | exact absurd ha (by decide)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub, h6]
    change ((Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      ((array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.reason rsns ⋆ array (t := i32) h.tmp_lits tmp ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1) ⋆
       ArrSet h reasonsExtraTags (toArrVals s) ⋆ c.pad)) ⋆ R) m
    rw [ha2]; simpa only [AnalyzeReasonsMem, sep_assoc] using hm
  exact ⟨s, rfl, hhdr, hlen, hs_core, rfl, hex_s, hws2_ex, hm_out⟩

/-! ## 6. Extra-Frame #2: `restoreBumpExtraFrame` (`17`-Array Footprint) -/

@[expose] public def restoreBumpExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ restoreBumpArrays)

@[expose] public def restoreBumpCoreMask (k : FullCoreState) : FullCoreState :=
  { k with vals := [], mrk := [], flags := [], lvl := [], rsns := [], tmp := [],
           repr := [], arena := [], min_clr_len := 0 }

@[expose] public def restoreBumpExtraFrame (c : FullCfg) (s0 : FullState)
    (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop :=
  fun m =>
    ∃ (s_ex : FullState),
      hp = c.hdr ∧
      RestoreBumpHdrFrame (toFullHdr c s0) h ∧
      restoreBumpCoreMask s_ex.core = restoreBumpCoreMask s0.core ∧
      s_ex.LengthsOk c ∧
      ScratchModifies.extPres s0 s_ex ∧
      s_ex.scratch.work_stk2 = s0.scratch.work_stk2 ∧
      (ArrSet h restoreBumpExtraTags (toArrVals s_ex) ⋆ c.pad) m

public theorem restoreBumpExtraFrame_hdr (c : FullCfg) (s0 : FullState) :
    ∀ hp h h', RestoreBumpHdrFrame h h' →
      restoreBumpExtraFrame c s0 hp h = restoreBumpExtraFrame c s0 hp h' := by
  intro hp h h' hf; funext m; apply propext; constructor
  · rintro ⟨s_ex, rfl, h0, hm, hl, hex, hw2, hmem⟩
    exact ⟨s_ex, rfl, h0.trans hf, hm, hl, hex, hw2, by rwa [← ArrSet.congr_hdr hf.cfg]⟩
  · rintro ⟨s_ex, rfl, h0, hm, hl, hex, hw2, hmem⟩
    exact ⟨s_ex, rfl, h0.trans (restoreBumpHdrFrame_symm hf), hm, hl, hex, hw2,
      by rwa [ArrSet.congr_hdr hf.cfg]⟩

public theorem open_restoreBumpM6 {c : FullCfg} {ext : List (BitVec 64)} {s0 s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hf : RestoreBumpHdrFrame (toFullHdr c s0) (toFullHdr c s))
    (hmask : restoreBumpCoreMask s.core = restoreBumpCoreMask s0.core)
    (hlen : s.LengthsOk c) (hext : ScratchModifies.extPres s0 s)
    (hws2 : s.scratch.work_stk2 = s0.scratch.work_stk2)
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (RestoreBumpMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      restoreBumpExtraFrame c s0 c.hdr (toFullHdr c s) ⋆ R) m := by
  rw [fullM6HdrMem_eq_hdr,
    fullArrs_carve_arrSet c s restoreBumpArrays restoreBumpArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hm1 : (RestoreBumpMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) restoreBumpExtraTags (toArrVals s) ⋆ c.pad) ⋆ R) m := by
    simpa only [RestoreBumpMem, restoreBumpExtraTags, sep_assoc] using hm
  exact sep_mono_mid (fun _ h2 => ⟨s, rfl, hf, hmask, hlen, hext, hws2, h2⟩) hm1

public theorem reconstruct_restoreBumpM6 {c : FullCfg} {s0 : FullState} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : RestoreBumpLengthsOk h vs)
    (hm : (RestoreBumpMem hp h ext vs ⋆ restoreBumpExtraFrame c s0 hp h ⋆ R) m) :
    ∃ (s : FullState),
      hp = c.hdr ∧
      toFullHdr c s = h ∧
      s.LengthsOk c ∧
      (∀ a ∈ restoreBumpArrays, (toArrVals s) a = vs a) ∧
      s.core = { s0.core with vals := vs.values, mrk := vs.mark, flags := vs.flags,
                              lvl := vs.level, rsns := vs.reason, tmp := vs.tmp_lits,
                              repr := vs.repr, arena := vs.arena,
                              min_clr_len := h.min_clr_len.toNat } ∧
      ScratchModifies.extPres s0 s ∧
      s.scratch.work_stk2 = s0.scratch.work_stk2 ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  rw [sep_iff] at hm; rcases hm with ⟨m12, m3, hu1, hd1, hm12, h3⟩
  rw [sep_iff] at hm12
  rcases hm12 with ⟨m1, m2, hu2, hd2, h1, ⟨s_ex, rfl, hf0, hmask_ex, hlen_ex, hex_ex, hws2_ex, h2⟩⟩
  have hm : (RestoreBumpMem c.hdr h ext vs ⋆
      (ArrSet h restoreBumpExtraTags (toArrVals s_ex) ⋆ c.pad) ⋆ R) m :=
    sep_iff.mpr ⟨m12, m3, hu1, hd1, sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, h2⟩, h3⟩
  let s1 := patchState restoreBumpArrays s_ex vs
  let s := s1.withHdr h
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr hf0.cfg
  have hin : ∀ a ∈ restoreBumpArrays, (toArrVals s) a = vs a :=
    toArrVals_patchState_in restoreBumpArrays s_ex vs
  have hout : ∀ a ∉ restoreBumpArrays, (toArrVals s) a = (toArrVals s_ex) a :=
    toArrVals_patchState_out restoreBumpArrays s_ex vs
  have hcore_eq_s0 : coreHdrExceptMcl (toFullHdr c s1) = coreHdrExceptMcl (toFullHdr c s0) := by
    have hm1 := hmask_ex
    rcases s_ex with ⟨kc, _⟩; rcases s0 with ⟨k0, _⟩; cases kc; cases k0
    dsimp only [restoreBumpCoreMask] at hm1; simp only [FullCoreState.mk.injEq] at hm1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, _, h25, h26, h27, h28, _⟩ := hm1
    dsimp only [s1, patchState, coreHdrExceptMcl, toFullHdr, toKissatDimacs]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28]
  have hmc_ex_lt : s1.core.min_clr_len < 2 ^ 64 := by
    have hmx := c.hmaxv; unfold dimacsBound at hmx
    have := hlen_ex.core_ok.min_clr_len_le; change s_ex.core.min_clr_len < 2 ^ 64; omega
  have hs_core1 : s.core = { s1.core with min_clr_len := h.min_clr_len.toNat } :=
    withHdr_core_of_coreExceptMcl (hf0.core.trans hcore_eq_s0.symm) hmc_ex_lt
  have hs_core : s.core =
      { s0.core with vals := vs.values, mrk := vs.mark, flags := vs.flags, lvl := vs.level,
                     rsns := vs.reason, tmp := vs.tmp_lits, repr := vs.repr, arena := vs.arena,
                     min_clr_len := h.min_clr_len.toNat } := by
    rw [hs_core1]
    rcases s_ex with ⟨kc, _⟩; rcases s0 with ⟨k0, _⟩; cases kc; cases k0
    dsimp only [restoreBumpCoreMask] at hmask_ex; simp only [FullCoreState.mk.injEq] at hmask_ex
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, _, h25, h26, h27, h28, _, h30, _, _, _, _, h32, h33, _, h34, h35,
      h36, h37, _, h39, _, h40⟩ := hmask_ex
    dsimp only [s1, patchState, patchArrVals]
    simp only [show ArrayFieldTag.values ∈ restoreBumpArrays by decide,
      show ArrayFieldTag.mark ∈ restoreBumpArrays by decide,
      show ArrayFieldTag.flags ∈ restoreBumpArrays by decide,
      show ArrayFieldTag.level ∈ restoreBumpArrays by decide,
      show ArrayFieldTag.reason ∈ restoreBumpArrays by decide,
      show ArrayFieldTag.tmp_lits ∈ restoreBumpArrays by decide,
      show ArrayFieldTag.repr ∈ restoreBumpArrays by decide,
      show ArrayFieldTag.arena ∈ restoreBumpArrays by decide,
      show ArrayFieldTag.lit_mark ∉ restoreBumpArrays by decide,
      show ArrayFieldTag.trail ∉ restoreBumpArrays by decide,
      show ArrayFieldTag.trail_pos ∉ restoreBumpArrays by decide,
      show ArrayFieldTag.min_clr ∉ restoreBumpArrays by decide,
      show ArrayFieldTag.frame_trail ∉ restoreBumpArrays by decide,
      show ArrayFieldTag.frame_dec ∉ restoreBumpArrays by decide,
      show ArrayFieldTag.watch_vec ∉ restoreBumpArrays by decide,
      show ArrayFieldTag.min_stk ∉ restoreBumpArrays by decide,
      show ArrayFieldTag.watch_stk ∉ restoreBumpArrays by decide,
      ↓reduceIte, toArrVals, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h30, h32, h33, h34, h35,
      h36, h37, h39, h40]
  have hll_s : s.scratch.last_learned = s0.scratch.last_learned := by
    have h1' := hout .last_learned (by decide); exact h1'.trans hex_ex.1
  have hws2_s : s.scratch.work_stk2 = s0.scratch.work_stk2 := by
    have h1' := hout .work_stk2 (by decide); exact h1'.trans hws2_ex
  have hel_s : s.scratch.extend_len = s0.scratch.extend_len := by
    have h1' : h.extend_len = (toFullHdr c s1).extend_len := by
      rw [hf0.extend_len]; dsimp only [toFullHdr, s1, patchState]; rw [hex_ex.2]
    exact (withHdr_extend_len_of_eq h1').trans hex_ex.2
  obtain ⟨hmv, hac, _, _, hsc, _, _⟩ := hdr_cap_toNat_of_cfgEq hf0.cfg
  have hlen : s.LengthsOk c := by
    have hco := hlen_ex.core_ok; have hso := hlen_ex.scratch_ok
    refine ⟨?_, ?_⟩
    · have hci : s.core.cur_vars = s_ex.core.cur_vars ∧ s.core.arena_len = s_ex.core.arena_len ∧
          s.core.wlen = s_ex.core.wlen ∧ s.core.trail_end = s_ex.core.trail_end ∧
          s.core.propagated = s_ex.core.propagated ∧ s.core.tmp_len = s_ex.core.tmp_len ∧
          s.core.min_clr_len = h.min_clr_len.toNat := by
        rw [hs_core1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact
        { vals_len := eq_len (hin .values (by decide)) (hb.values_len.trans (by rw [hmv]))
          lit_mark_len := eq_len (hout .lit_mark (by decide)) hco.lit_mark_len
          mrk_len := eq_len (hin .mark (by decide)) (hb.mark_len.trans hmv)
          flags_len := eq_len (hin .flags (by decide)) (hb.flags_len.trans hmv)
          lvl_len := eq_len (hin .level (by decide)) (hb.level_len.trans hmv)
          rsns_len := eq_len (hin .reason (by decide)) (hb.reason_len.trans hmv)
          trl_len := eq_len (hout .trail (by decide)) hco.trl_len
          trail_pos_len := eq_len (hout .trail_pos (by decide)) hco.trail_pos_len
          tmp_len_arr := eq_len (hin .tmp_lits (by decide)) (hb.tmp_lits_len.trans hmv)
          min_clr_len_arr := eq_len (hout .min_clr (by decide)) hco.min_clr_len_arr
          frame_trail_len := eq_len (hout .frame_trail (by decide)) hco.frame_trail_len
          frame_dec_len := eq_len (hout .frame_dec (by decide)) hco.frame_dec_len
          wvec_len := eq_len (hout .watch_vec (by decide)) hco.wvec_len
          repr_len := eq_len (hin .repr (by decide)) (hb.repr_len.trans (by rw [hmv]))
          min_stk_len := eq_len (hout .min_stk (by decide)) hco.min_stk_len
          arena_len_arr := eq_len (hin .arena (by decide)) (hb.arena_len_arr.trans hac)
          wstk_len_arr := eq_len (hout .watch_stk (by decide)) hco.wstk_len_arr
          cur_vars_ge := by rw [hci.1]; exact hco.cur_vars_ge
          cur_vars_le := by rw [hci.1]; exact hco.cur_vars_le
          arena_len_le := by rw [hci.2.1]; exact hco.arena_len_le
          wlen_le := by rw [hci.2.2.1]; exact hco.wlen_le
          trail_end_le := by rw [hci.2.2.2.1, hci.1]; exact hco.trail_end_le
          propagated_le := by rw [hci.2.2.2.2.1, hci.2.2.2.1]; exact hco.propagated_le
          tmp_len_le := by rw [hci.2.2.2.2.2.1]; exact hco.tmp_len_le
          min_clr_len_le := by rw [hci.2.2.2.2.2.2, ← hmv]; exact hb.min_clr_len_le }
    · exact
        { walk_vals_len := eq_len (hout .walk_vals (by decide)) hso.walk_vals_len
          phases_len := eq_len (hout .phases (by decide)) hso.phases_len
          phases_target_len := eq_len (hout .phases_target (by decide)) hso.phases_target_len
          phases_best_len := eq_len (hout .phases_best (by decide)) hso.phases_best_len
          walk_best_len := eq_len (hout .walk_best (by decide)) hso.walk_best_len
          heap_len_arr := eq_len (hin .heap (by decide)) (hb.heap_len_arr.trans hmv)
          pos_len := eq_len (hin .pos (by decide)) (hb.pos_len.trans hmv)
          shrink_stk_len := eq_len (hout .shrink_stk (by decide)) hso.shrink_stk_len
          q_prev_len := eq_len (hin .q_prev (by decide)) (hb.q_prev_len.trans hmv)
          q_next_len := eq_len (hin .q_next (by decide)) (hb.q_next_len.trans hmv)
          q_stamp_len := eq_len (hin .q_stamp (by decide)) (hb.q_stamp_len.trans hmv)
          wsort_len := eq_len (hin .wsort (by decide)) (hb.wsort_len.trans (by rw [hmv]))
          work_stk1_len :=
            eq_len (hin .work_stk1 (by decide)) (hb.work_stk1_len.trans (by rw [hmv]))
          work_stk2_len := eq_len (hout .work_stk2 (by decide)) hso.work_stk2_len
          tarjan_mark_len := eq_len (hout .tarjan_mark (by decide)) hso.tarjan_mark_len
          tarjan_reach_len := eq_len (hout .tarjan_reach (by decide)) hso.tarjan_reach_len
          score_len := eq_len (hin .score (by decide)) (hb.score_len.trans hmv)
          sim_sig_len := eq_len (hout .sim_sig (by decide)) hso.sim_sig_len
          glue_used_len := eq_len (hout .glue_used (by decide)) hso.glue_used_len
          last_learned_len := eq_len (hout .last_learned (by decide)) hso.last_learned_len
          delayed_len_arr := eq_len (hout .delayed (by decide)) hso.delayed_len_arr
          red_refs_len := eq_len (hout .red_refs (by decide)) hso.red_refs_len
          extend_stk_len := eq_len (hout .extend_stk (by decide)) hso.extend_stk_len
          scratch_buf_len :=
            eq_len (hin .scratch_buf (by decide)) (hb.scratch_buf_len.trans hsc) }
  have hm_out : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s restoreBumpArrays restoreBumpArrays_nodup,
      hhdr]
    have ha1 : ArrSet h restoreBumpArrays (toArrVals s) = ArrSet h restoreBumpArrays vs :=
      ArrSet.congr_vals hin
    have ha2 : ArrSet h restoreBumpExtraTags (toArrVals s) =
        ArrSet h restoreBumpExtraTags (toArrVals s_ex) :=
      ArrSet.congr_vals fun a ha => hout a (by
        simp only [restoreBumpExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub, ha1]
    change ((Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      (ArrSet h restoreBumpArrays vs ⋆ ArrSet h restoreBumpExtraTags (toArrVals s) ⋆ c.pad)) ⋆ R) m
    rw [ha2]; simpa only [RestoreBumpMem, sep_assoc] using hm
  exact ⟨s, rfl, hhdr, hlen, hin, hs_core, ⟨hll_s, hel_s⟩, hws2_s, hm_out⟩

/-! ## 7. Extra-Frame #3: `failedLitExtraFrame` (`24`-Array Footprint) -/

@[expose] public def failedLitExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ failedLitArrays)

@[expose] public def failedLitExtraFrame (c : FullCfg) (s0 : FullState)
    (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop :=
  fun m =>
    ∃ (s_ex : FullState),
      hp = c.hdr ∧
      (toFullHdr c s_ex).CfgEq h ∧
      h.wlen.toNat ≤ c.wcap ∧
      s_ex.LengthsOk c ∧
      s_ex.core.wvec = s0.core.wvec ∧
      s_ex.core.wstk = s0.core.wstk ∧
      s_ex.core.lit_mark = s0.core.lit_mark ∧
      s_ex.scratch.last_learned = s0.scratch.last_learned ∧
      s_ex.scratch.work_stk2 = s0.scratch.work_stk2 ∧
      (ArrSet h failedLitExtraTags (toArrVals s_ex) ⋆ c.pad) m

public theorem failedLitExtraFrame_hdr (c : FullCfg) (s0 : FullState) :
    ∀ hp h₁ h₂, h₁.CfgEq h₂ → h₂.cur_vars = h₁.cur_vars → h₂.wlen = h₁.wlen →
      failedLitExtraFrame c s0 hp h₁ = failedLitExtraFrame c s0 hp h₂ := by
  intro hp h₁ h₂ hc _ hwl; funext m; apply propext; constructor
  · rintro ⟨s_ex, rfl, hcs, hwl_le, hl, hwv, hws, hlm, hll, hw2, hmem⟩
    exact ⟨s_ex, rfl, hcs.trans hc, hwl ▸ hwl_le, hl, hwv, hws, hlm, hll, hw2,
      by rwa [← ArrSet.congr_hdr hc]⟩
  · rintro ⟨s_ex, rfl, hcs, hwl_le, hl, hwv, hws, hlm, hll, hw2, hmem⟩
    exact ⟨s_ex, rfl, hcs.trans hc.symm, hwl.symm ▸ hwl_le, hl, hwv, hws, hlm,
      hll, hw2, by rwa [ArrSet.congr_hdr hc]⟩

public theorem open_failedLitM6 {c : FullCfg} {ext : List (BitVec 64)} {s0 s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : s.LengthsOk c)
    (hwv : s.core.wvec = s0.core.wvec) (hws : s.core.wstk = s0.core.wstk)
    (hlm : s.core.lit_mark = s0.core.lit_mark)
    (hll : s.scratch.last_learned = s0.scratch.last_learned)
    (hw2 : s.scratch.work_stk2 = s0.scratch.work_stk2)
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (FailedLitMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      failedLitExtraFrame c s0 c.hdr (toFullHdr c s) ⋆ R) m := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s failedLitArrays failedLitArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  obtain ⟨_, _, hwl_s, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hm1 : (FailedLitMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) failedLitExtraTags (toArrVals s) ⋆ c.pad) ⋆ R) m := by
    simpa only [FailedLitMem, failedLitExtraTags, sep_assoc] using hm
  exact sep_mono_mid (fun _ h2 =>
    ⟨s, rfl, rfl, hwl_s.symm ▸ hlen.core_ok.wlen_le, hlen, hwv, hws, hlm, hll, hw2, h2⟩) hm1

public theorem reconstruct_failedLitM6 {c : FullCfg} {s0 : FullState} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : FailedLitLengthsOk h vs)
    (hm : (FailedLitMem hp h ext vs ⋆ failedLitExtraFrame c s0 hp h ⋆ R) m) :
    ∃ (s : FullState),
      hp = c.hdr ∧
      toFullHdr c s = h ∧
      s.LengthsOk c ∧
      (∀ a ∈ failedLitArrays, (toArrVals s) a = vs a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧
      s.core.arena_len = h.arena_len.toNat ∧
      s.core.wlen = h.wlen.toNat ∧
      s.core.trail_end = h.trail_end.toNat ∧
      s.core.propagated = h.propagated.toNat ∧
      s.core.tmp_len = h.tmp_len.toNat ∧
      s.core.min_clr_len = h.min_clr_len.toNat ∧
      s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s.core.fuel = h.fuel ∧
      s.core.probing = h.probing ∧
      s.core.dense_mode = h.dense_mode ∧
      s.core.wvec = s0.core.wvec ∧
      s.core.wstk = s0.core.wstk ∧
      s.core.lit_mark = s0.core.lit_mark ∧
      s.scratch.last_learned = s0.scratch.last_learned ∧
      s.scratch.work_stk2 = s0.scratch.work_stk2 ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  rw [sep_iff] at hm; rcases hm with ⟨m12, m3, hu1, hd1, hm12, h3⟩
  rw [sep_iff] at hm12
  rcases hm12 with ⟨m1, m2, hu2, hd2, h1,
    ⟨s_ex, rfl, hcfg, hwl_le, hlen_ex, hwv_ex, hws_ex, hlm_ex, hll_ex, hw2_ex, h2⟩⟩
  have hm : (FailedLitMem c.hdr h ext vs ⋆
      (ArrSet h failedLitExtraTags (toArrVals s_ex) ⋆ c.pad) ⋆ R) m :=
    sep_iff.mpr ⟨m12, m3, hu1, hd1, sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, h2⟩, h3⟩
  let s1 := zeroNatScalars (patchState failedLitArrays s_ex vs)
  let s := s1.withHdr h
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr hcfg
  have hin : ∀ a ∈ failedLitArrays, (toArrVals s) a = vs a :=
    toArrVals_patchState_in failedLitArrays s_ex vs
  have hout : ∀ a ∉ failedLitArrays, (toArrVals s) a = (toArrVals s_ex) a :=
    toArrVals_patchState_out failedLitArrays s_ex vs
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap
  unfold dimacsBound at hmx har hwcl
  have hcv : s.core.cur_vars = h.cur_vars.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_cur_vars]
    exact keep_nat_eq (by have := hlen_ex.core_ok.cur_vars_le; omega) h.cur_vars
  have hal : s.core.arena_len = h.arena_len.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_arena_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.arena_len_le; omega) h.arena_len
  have hwl : s.core.wlen = h.wlen.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_wlen]
    exact keep_nat_eq (by have := hlen_ex.core_ok.wlen_le; omega) h.wlen
  have hte : s.core.trail_end = h.trail_end.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_trail_end]
    exact keep_nat_eq
      (by have := hlen_ex.core_ok.trail_end_le; have := hlen_ex.core_ok.cur_vars_le; omega)
      h.trail_end
  have hpr : s.core.propagated = h.propagated.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_propagated]
    exact keep_nat_eq (by
      have := hlen_ex.core_ok.propagated_le; have := hlen_ex.core_ok.trail_end_le
      have := hlen_ex.core_ok.cur_vars_le; omega)
      h.propagated
  have htl : s.core.tmp_len = h.tmp_len.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_tmp_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.tmp_len_le; omega) h.tmp_len
  have hmc : s.core.min_clr_len = h.min_clr_len.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_min_clr_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.min_clr_len_le; omega) h.min_clr_len
  have hcl : s.core.cur_level = h.cur_level.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_cur_level]
    exact keep_nat_eq (by decide) h.cur_level
  have hel : s.scratch.extend_len = h.extend_len.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_scratch_extend_len]
    exact keep_nat_eq (by decide) h.extend_len
  obtain ⟨hmv, hac, _, _, hsc, _, _⟩ := hdr_cap_toNat_of_cfgEq hcfg
  have hco := hlen_ex.core_ok; have hso := hlen_ex.scratch_ok
  have hlen : s.LengthsOk c :=
    { core_ok :=
        { vals_len := eq_len (hin .values (by decide)) (hb.values_len.trans (by rw [hmv]))
          lit_mark_len := eq_len (hout .lit_mark (by decide)) hco.lit_mark_len
          mrk_len := eq_len (hin .mark (by decide)) (hb.mark_len.trans hmv)
          flags_len := eq_len (hin .flags (by decide)) (hb.flags_len.trans hmv)
          lvl_len := eq_len (hin .level (by decide)) (hb.level_len.trans hmv)
          rsns_len := eq_len (hin .reason (by decide)) (hb.reason_len.trans hmv)
          trl_len := eq_len (hin .trail (by decide)) (hb.trail_len.trans hmv)
          trail_pos_len := eq_len (hin .trail_pos (by decide)) (hb.trail_pos_len.trans hmv)
          tmp_len_arr := eq_len (hin .tmp_lits (by decide)) (hb.tmp_lits_len.trans hmv)
          min_clr_len_arr := eq_len (hout .min_clr (by decide)) hco.min_clr_len_arr
          frame_trail_len :=
            eq_len (hin .frame_trail (by decide)) (hb.frame_trail_len.trans (by rw [hmv]))
          frame_dec_len :=
            eq_len (hin .frame_dec (by decide)) (hb.frame_dec_len.trans (by rw [hmv]))
          wvec_len := eq_len (hout .watch_vec (by decide)) hco.wvec_len
          repr_len := eq_len (hin .repr (by decide)) (hb.repr_len.trans (by rw [hmv]))
          min_stk_len := eq_len (hout .min_stk (by decide)) hco.min_stk_len
          arena_len_arr := eq_len (hin .arena (by decide)) (hb.arena_len_arr.trans hac)
          wstk_len_arr := eq_len (hout .watch_stk (by decide)) hco.wstk_len_arr
          cur_vars_ge := Nat.zero_le _
          cur_vars_le := by rw [hcv, ← hmv]; exact hb.cur_vars_le
          arena_len_le := by rw [hal, ← hac]; exact hb.arena_len_le
          wlen_le := by rw [hwl]; exact hwl_le
          trail_end_le := by rw [hte, hcv]; exact hb.trail_end_le
          propagated_le := by rw [hpr, hte]; exact hb.propagated_le
          tmp_len_le := by rw [htl, ← hmv]; exact hb.tmp_len_le
          min_clr_len_le := by rw [hmc, ← hmv]; exact hb.min_clr_len_le }
      scratch_ok :=
        { walk_vals_len := eq_len (hout .walk_vals (by decide)) hso.walk_vals_len
          phases_len := eq_len (hin .phases (by decide)) (hb.phases_len.trans hmv)
          phases_target_len :=
            eq_len (hin .phases_target (by decide)) (hb.phases_target_len.trans hmv)
          phases_best_len := eq_len (hin .phases_best (by decide)) (hb.phases_best_len.trans hmv)
          walk_best_len := eq_len (hout .walk_best (by decide)) hso.walk_best_len
          heap_len_arr := eq_len (hin .heap (by decide)) (hb.heap_len_arr.trans hmv)
          pos_len := eq_len (hin .pos (by decide)) (hb.pos_len.trans hmv)
          shrink_stk_len := eq_len (hout .shrink_stk (by decide)) hso.shrink_stk_len
          q_prev_len := eq_len (hin .q_prev (by decide)) (hb.q_prev_len.trans hmv)
          q_next_len := eq_len (hin .q_next (by decide)) (hb.q_next_len.trans hmv)
          q_stamp_len := eq_len (hin .q_stamp (by decide)) (hb.q_stamp_len.trans hmv)
          wsort_len := eq_len (hin .wsort (by decide)) (hb.wsort_len.trans (by rw [hmv]))
          work_stk1_len :=
            eq_len (hin .work_stk1 (by decide)) (hb.work_stk1_len.trans (by rw [hmv]))
          work_stk2_len := eq_len (hout .work_stk2 (by decide)) hso.work_stk2_len
          tarjan_mark_len := eq_len (hout .tarjan_mark (by decide)) hso.tarjan_mark_len
          tarjan_reach_len := eq_len (hout .tarjan_reach (by decide)) hso.tarjan_reach_len
          score_len := eq_len (hin .score (by decide)) (hb.score_len.trans hmv)
          sim_sig_len := eq_len (hout .sim_sig (by decide)) hso.sim_sig_len
          glue_used_len := eq_len (hout .glue_used (by decide)) hso.glue_used_len
          last_learned_len := eq_len (hout .last_learned (by decide)) hso.last_learned_len
          delayed_len_arr := eq_len (hout .delayed (by decide)) hso.delayed_len_arr
          red_refs_len := eq_len (hout .red_refs (by decide)) hso.red_refs_len
          extend_stk_len := eq_len (hout .extend_stk (by decide)) hso.extend_stk_len
          scratch_buf_len :=
            eq_len (hin .scratch_buf (by decide)) (hb.scratch_buf_len.trans hsc) } }
  have hm_out : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s failedLitArrays failedLitArrays_nodup, hhdr]
    have ha1 : ArrSet h failedLitArrays (toArrVals s) = ArrSet h failedLitArrays vs :=
      ArrSet.congr_vals hin
    have ha2 : ArrSet h failedLitExtraTags (toArrVals s) =
        ArrSet h failedLitExtraTags (toArrVals s_ex) :=
      ArrSet.congr_vals fun a ha => hout a (by
        simp only [failedLitExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub, ha1]
    change ((Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      (ArrSet h failedLitArrays vs ⋆ ArrSet h failedLitExtraTags (toArrVals s) ⋆ c.pad)) ⋆ R) m
    rw [ha2]; simpa only [FailedLitMem, sep_assoc] using hm
  exact ⟨s, rfl, hhdr, hlen, hin, hcv, hal, hwl, hte, hpr, htl, hmc, hcl, hel,
    rfl, rfl, rfl, (hout .watch_vec (by decide)).trans hwv_ex,
    (hout .watch_stk (by decide)).trans hws_ex, (hout .lit_mark (by decide)).trans hlm_ex,
    (hout .last_learned (by decide)).trans hll_ex, (hout .work_stk2 (by decide)).trans hw2_ex,
    hm_out⟩

/-! ## 8. Extra-Frame #4: `analyzeExtraFrame` (`35`-Array Footprint) -/

@[expose] public def analyzeExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ analyzeArrays)

@[expose] public def analyzeExtraFrame (c : FullCfg) (hp : BitVec 64) (h : FullHdr) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (s_ex : FullState),
      hp = c.hdr ∧ (toFullHdr c s_ex).CfgEq h ∧ s_ex.LengthsOk c ∧
      (ArrSet h analyzeExtraTags (toArrVals s_ex) ⋆ c.pad) m

public theorem analyzeExtraFrame_cfgEq (c : FullCfg) :
    ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars →
      analyzeExtraFrame c hp h = analyzeExtraFrame c hp h' := by
  intro hp h h' hc _; funext m; apply propext; constructor
  · rintro ⟨s_ex, rfl, hcs, hlen, hm⟩
    exact ⟨s_ex, rfl, hcs.trans hc, hlen, by rwa [← ArrSet.congr_hdr hc]⟩
  · rintro ⟨s_ex, rfl, hcs, hlen, hm⟩
    exact ⟨s_ex, rfl, hcs.trans hc.symm, hlen, by rwa [ArrSet.congr_hdr hc]⟩

public theorem open_analyzeM6 {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : s.LengthsOk c)
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (AnalyzeMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      analyzeExtraFrame c c.hdr (toFullHdr c s) ⋆ R) m := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s analyzeArrays analyzeArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hm1 : (AnalyzeMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) analyzeExtraTags (toArrVals s) ⋆ c.pad) ⋆ R) m := by
    simpa only [AnalyzeMem, analyzeExtraTags, sep_assoc] using hm
  exact sep_mono_mid (fun _ h2 => ⟨s, rfl, rfl, hlen, h2⟩) hm1

public theorem reconstruct_analyzeM6 {c : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : AnalyzeLengthsOk h vs)
    (hm : (AnalyzeMem hp h ext vs ⋆ analyzeExtraFrame c hp h ⋆ R) m) :
    ∃ (s : FullState),
      hp = c.hdr ∧
      toFullHdr c s = h ∧
      s.LengthsOk c ∧
      (∀ a ∈ analyzeArrays, (toArrVals s) a = vs a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧
      s.core.arena_len = h.arena_len.toNat ∧
      s.core.wlen = h.wlen.toNat ∧
      s.core.trail_end = h.trail_end.toNat ∧
      s.core.propagated = h.propagated.toNat ∧
      s.core.tmp_len = h.tmp_len.toNat ∧
      s.core.min_clr_len = h.min_clr_len.toNat ∧
      s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s.core.fuel = h.fuel ∧
      s.core.probing = h.probing ∧
      s.core.dense_mode = h.dense_mode ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  rw [sep_iff] at hm; rcases hm with ⟨m12, m3, hu1, hd1, hm12, h3⟩
  rw [sep_iff] at hm12
  rcases hm12 with ⟨m1, m2, hu2, hd2, h1, ⟨s_ex, rfl, hcfg, hlen_ex, h2⟩⟩
  have hm : (AnalyzeMem c.hdr h ext vs ⋆
      (ArrSet h analyzeExtraTags (toArrVals s_ex) ⋆ c.pad) ⋆ R) m :=
    sep_iff.mpr ⟨m12, m3, hu1, hd1, sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, h2⟩, h3⟩
  let s1 := zeroNatScalars (patchState analyzeArrays s_ex vs)
  let s := s1.withHdr h
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr hcfg
  have hin : ∀ a ∈ analyzeArrays, (toArrVals s) a = vs a :=
    toArrVals_patchState_in analyzeArrays s_ex vs
  have hout : ∀ a ∉ analyzeArrays, (toArrVals s) a = (toArrVals s_ex) a :=
    toArrVals_patchState_out analyzeArrays s_ex vs
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap
  unfold dimacsBound at hmx har hwcl
  have hcv : s.core.cur_vars = h.cur_vars.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_cur_vars]
    exact keep_nat_eq (by have := hlen_ex.core_ok.cur_vars_le; omega) h.cur_vars
  have hal : s.core.arena_len = h.arena_len.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_arena_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.arena_len_le; omega) h.arena_len
  have hwl : s.core.wlen = h.wlen.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_wlen]
    exact keep_nat_eq (by have := hlen_ex.core_ok.wlen_le; omega) h.wlen
  have hte : s.core.trail_end = h.trail_end.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_trail_end]
    exact keep_nat_eq
      (by have := hlen_ex.core_ok.trail_end_le; have := hlen_ex.core_ok.cur_vars_le; omega)
      h.trail_end
  have hpr : s.core.propagated = h.propagated.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_propagated]
    exact keep_nat_eq (by
      have := hlen_ex.core_ok.propagated_le; have := hlen_ex.core_ok.trail_end_le
      have := hlen_ex.core_ok.cur_vars_le; omega)
      h.propagated
  have htl : s.core.tmp_len = h.tmp_len.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_tmp_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.tmp_len_le; omega) h.tmp_len
  have hmc : s.core.min_clr_len = h.min_clr_len.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_min_clr_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.min_clr_len_le; omega) h.min_clr_len
  have hcl : s.core.cur_level = h.cur_level.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_core_cur_level]
    exact keep_nat_eq (by decide) h.cur_level
  have hel : s.scratch.extend_len = h.extend_len.toNat := by
    simp only [s, s1, zeroNatScalars, patchState, withHdr_scratch_extend_len]
    exact keep_nat_eq (by decide) h.extend_len
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec⟩ := hdr_cap_toNat_of_cfgEq hcfg
  have hco := hlen_ex.core_ok; have hso := hlen_ex.scratch_ok
  have hlen : s.LengthsOk c :=
    { core_ok :=
        { vals_len := eq_len (hin .values (by decide)) (hb.values_len.trans (by rw [hmv]))
          lit_mark_len := eq_len (hin .lit_mark (by decide)) (hb.lit_mark_len.trans (by rw [hmv]))
          mrk_len := eq_len (hin .mark (by decide)) (hb.mark_len.trans hmv)
          flags_len := eq_len (hin .flags (by decide)) (hb.flags_len.trans hmv)
          lvl_len := eq_len (hin .level (by decide)) (hb.level_len.trans hmv)
          rsns_len := eq_len (hin .reason (by decide)) (hb.reason_len.trans hmv)
          trl_len := eq_len (hin .trail (by decide)) (hb.trail_len.trans hmv)
          trail_pos_len := eq_len (hin .trail_pos (by decide)) (hb.trail_pos_len.trans hmv)
          tmp_len_arr := eq_len (hin .tmp_lits (by decide)) (hb.tmp_lits_len.trans hmv)
          min_clr_len_arr := eq_len (hin .min_clr (by decide)) (hb.min_clr_len_arr.trans hmv)
          frame_trail_len :=
            eq_len (hin .frame_trail (by decide)) (hb.frame_trail_len.trans (by rw [hmv]))
          frame_dec_len :=
            eq_len (hin .frame_dec (by decide)) (hb.frame_dec_len.trans (by rw [hmv]))
          wvec_len := eq_len (hin .watch_vec (by decide)) (hb.watch_vec_len.trans (by rw [hmv]))
          repr_len := eq_len (hin .repr (by decide)) (hb.repr_len.trans (by rw [hmv]))
          min_stk_len := eq_len (hout .min_stk (by decide)) hco.min_stk_len
          arena_len_arr := eq_len (hin .arena (by decide)) (hb.arena_len_arr.trans hac)
          wstk_len_arr := eq_len (hin .watch_stk (by decide)) (hb.watch_stk_len.trans hwc)
          cur_vars_ge := Nat.zero_le _
          cur_vars_le := by rw [hcv, ← hmv]; exact hb.cur_vars_le
          arena_len_le := by rw [hal, ← hac]; exact hb.arena_len_le
          wlen_le := by rw [hwl, ← hwc]; exact hb.wlen_le
          trail_end_le := by rw [hte, hcv]; exact hb.trail_end_le
          propagated_le := by rw [hpr, hte]; exact hb.propagated_le
          tmp_len_le := by rw [htl, ← hmv]; exact hb.tmp_len_le
          min_clr_len_le := by rw [hmc, ← hmv]; exact hb.min_clr_len_le }
      scratch_ok :=
        { walk_vals_len := eq_len (hout .walk_vals (by decide)) hso.walk_vals_len
          phases_len := eq_len (hin .phases (by decide)) (hb.phases_len.trans hmv)
          phases_target_len :=
            eq_len (hin .phases_target (by decide)) (hb.phases_target_len.trans hmv)
          phases_best_len := eq_len (hin .phases_best (by decide)) (hb.phases_best_len.trans hmv)
          walk_best_len := eq_len (hin .walk_best (by decide)) (hb.walk_best_len.trans hmv)
          heap_len_arr := eq_len (hin .heap (by decide)) (hb.heap_len_arr.trans hmv)
          pos_len := eq_len (hin .pos (by decide)) (hb.pos_len.trans hmv)
          shrink_stk_len := eq_len (hin .shrink_stk (by decide)) (hb.shrink_stk_len.trans hmv)
          q_prev_len := eq_len (hin .q_prev (by decide)) (hb.q_prev_len.trans hmv)
          q_next_len := eq_len (hin .q_next (by decide)) (hb.q_next_len.trans hmv)
          q_stamp_len := eq_len (hin .q_stamp (by decide)) (hb.q_stamp_len.trans hmv)
          wsort_len := eq_len (hin .wsort (by decide)) (hb.wsort_len.trans (by rw [hmv]))
          work_stk1_len :=
            eq_len (hin .work_stk1 (by decide)) (hb.work_stk1_len.trans (by rw [hmv]))
          work_stk2_len :=
            eq_len (hin .work_stk2 (by decide)) (hb.work_stk2_len.trans (by rw [hmv]))
          tarjan_mark_len := eq_len (hout .tarjan_mark (by decide)) hso.tarjan_mark_len
          tarjan_reach_len := eq_len (hout .tarjan_reach (by decide)) hso.tarjan_reach_len
          score_len := eq_len (hin .score (by decide)) (hb.score_len.trans hmv)
          sim_sig_len := eq_len (hout .sim_sig (by decide)) hso.sim_sig_len
          glue_used_len := eq_len (hout .glue_used (by decide)) hso.glue_used_len
          last_learned_len := eq_len (hin .last_learned (by decide)) hb.last_learned_len
          delayed_len_arr :=
            eq_len (hin .delayed (by decide)) (hb.delayed_len_arr.trans (by rw [hdc]))
          red_refs_len := eq_len (hin .red_refs (by decide)) (hb.red_refs_len.trans hrc)
          extend_stk_len := eq_len (hin .extend_stk (by decide)) (hb.extend_stk_len.trans hec)
          scratch_buf_len :=
            eq_len (hin .scratch_buf (by decide)) (hb.scratch_buf_len.trans hsc) } }
  have hm_out : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s analyzeArrays analyzeArrays_nodup, hhdr]
    have ha1 : ArrSet h analyzeArrays (toArrVals s) = ArrSet h analyzeArrays vs :=
      ArrSet.congr_vals hin
    have ha2 : ArrSet h analyzeExtraTags (toArrVals s) =
        ArrSet h analyzeExtraTags (toArrVals s_ex) :=
      ArrSet.congr_vals fun a ha => hout a (by
        simp only [analyzeExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub, ha1]
    change ((Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      (ArrSet h analyzeArrays vs ⋆ ArrSet h analyzeExtraTags (toArrVals s) ⋆ c.pad)) ⋆ R) m
    rw [ha2]; simpa only [AnalyzeMem, sep_assoc] using hm
  exact ⟨s, rfl, hhdr, hlen, hin, hcv, hal, hwl, hte, hpr, htl, hmc, hcl, hel, rfl, rfl, rfl,
    hm_out⟩

public theorem fullSparseInvW_of_analyze {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext : List (BitVec 64)} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ analyzeArrays, (toArrVals s) a = vs a)
    (hcl : s.core.cur_level = h.cur_level.toNat) (hel : s.scratch.extend_len = h.extend_len.toNat)
    (hinv : AnalyzeSparseInvW F0 F_cur c.hdr h ext vs) :
    FullSparseInvW c F0 F_cur s := by
  obtain ⟨hmv, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  have hcl_hdr : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl]
  have hcore : ReduceSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact reduceSparseCoreInvW_congr_vals_s (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) (hin .last_learned (by decide)) hinv.core
  have hfd : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have hfd_eq := hin .frame_dec (by decide); change s.core.frame_dec = vs.frame_dec at hfd_eq
    rw [hhdr, hfd_eq]; exact hinv.frame_dec_ok
  exact ⟨hlen, fullWitnessInv_of_reduceSparse hlen hcl_hdr hfd hcore,
    ⟨fun v hv => by
      have hm := hin .mark (by decide); change s.core.mrk = vs.mark at hm
      rw [hm]; exact hinv.mrk_zero v (by rw [← hhdr, hmv]; exact hv),
     fun l hl => by
      have hm := hin .lit_mark (by decide); change s.core.lit_mark = vs.lit_mark at hm
      rw [hm]; exact hinv.lit_mark_zero l (by rw [← hhdr, hmv]; exact hl)⟩,
    arenaVarsNodup_to_legacy hlen hcore.arena_nodup,
    ⟨lastLearnedWf_to_legacy hlen hcore.last_learned,
     by rw [hel, ← hec, hhdr]; exact hinv.lengths.extend_len_le⟩,
    hcore.dense_zero⟩

public theorem fullOtfsInvW_of_analyze {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext : List (BitVec 64)} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ analyzeArrays, (toArrVals s) a = vs a)
    (hcl : s.core.cur_level = h.cur_level.toNat) (hel : s.scratch.extend_len = h.extend_len.toNat)
    (hinv : AnalyzeOtfsInvW F0 F_cur c.hdr h ext vs) :
    FullOtfsInvW c F0 F_cur s := by
  obtain ⟨hmv, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  have hcl_hdr : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl]
  have hcore : LearnOtfsCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact learnOtfsCoreInvW_congr_vals_s (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hinv.core
  have hfd : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have hfd_eq := hin .frame_dec (by decide); change s.core.frame_dec = vs.frame_dec at hfd_eq
    rw [hhdr, hfd_eq]; exact hinv.frame_dec_ok
  have hll : FullLastLearnedWf s := by
    refine lastLearnedWf_to_legacy hlen ?_; rw [hhdr]
    have h1 := hin .arena (by decide); change s.core.arena = vs.arena at h1
    have h2 := hin .last_learned (by decide); change s.scratch.last_learned = vs.last_learned at h2
    rw [h1, h2]; exact hinv.last_learned
  exact ⟨hlen, fullOtfsWitnessInv_of_learnOtfs hlen hcl_hdr hfd hcore,
    ⟨fun v hv => by
      have hm := hin .mark (by decide); change s.core.mrk = vs.mark at hm
      rw [hm]; exact hinv.mrk_zero v (by rw [← hhdr, hmv]; exact hv),
     fun l hl => by
      have hm := hin .lit_mark (by decide); change s.core.lit_mark = vs.lit_mark at hm
      rw [hm]; exact hinv.lit_mark_zero l (by rw [← hhdr, hmv]; exact hl)⟩,
    arenaVarsNodup_to_legacy hlen hcore.arena_nodup,
    ⟨hll, by rw [hel, ← hec, hhdr]; exact hinv.lengths.extend_len_le⟩,
    hcore.dense_zero⟩

public theorem fullCutInvW_of_analyze {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {ext : List (BitVec 64)} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ analyzeArrays, (toArrVals s) a = vs a)
    (hcl : s.core.cur_level = h.cur_level.toNat) (hel : s.scratch.extend_len = h.extend_len.toNat)
    (hinv : AnalyzeCutInvW F0 F_cur cut c.hdr h ext vs) :
    FullCutInvW c F0 F_cur cut s := by
  have ho := fullOtfsInvW_of_analyze hhdr hlen hin hcl hel hinv.toOtfs
  have hcl_hdr : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl]
  have hcore : LearnCutCoreInvW F0 F_cur cut (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact learnCutCoreInvW_congr_vals_s (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hinv.core
  have hfd : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have hfd_eq := hin .frame_dec (by decide); change s.core.frame_dec = vs.frame_dec at hfd_eq
    rw [hhdr, hfd_eq]; exact hinv.frame_dec_ok
  exact ⟨hlen, fullWitnessCutInv_of_learnCut hlen hcl_hdr hfd hcore, ho.2.2⟩

end LeanQbe.T.Examples.Kissat.Proof.Analyze.Shim
