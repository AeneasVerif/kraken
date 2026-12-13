/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CertModeBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Ext
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.DtQuant
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.ArrayRow2Ext
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.CcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.BvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.AcCrp
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Ac
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Crp
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.CrpCheck
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LiaReplay
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.DispatchRule
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Cutsat
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Shared `AC01`, `CRP1`, `LIA1` (`Cutsat`), `SubArt` (`0x0088`), & Unified `checkCoreExtMod`

1. Assembles all 15 functions of `cpc_sub_ac_crp_lia_fns` (`cpc_check_sub_ac` `0x0081`,
   `cpc_check_sub_crp` `0x0086`, `cpc_check_sub_lia_cutsat` `0x0087` `flags = 1`,
   `cpc_check_sub_dispatch` routing `0x0088` to `cpc_check_sub_art` closing `S4-03`,
   `cpc_dispatch_rule`, `cpc_replay_one_step_ext`, `cpc_replay_loop_ext`) into
   `cpcSubAcCrpLia_tableImpl`.
2. Bridges `cpcDispatchRuleModeSpec RawCheckCoreRuleOk` to `cpcDispatchRuleSpec RawPhase1CoreRuleOk`
   so both Phase-1 `cpc_replay_loop` and Sundance `cpc_replay_loop_ext` share the single C0
   `cpc_dispatch_rule` implementation.
3. Proves whole-module FrameCalc soundness **`checkCoreExtModule_ok : ModuleOk checkCoreExtEnv
   checkCoreExtMod`** (`384` verified C0 functions = `210` linked sub-checker functions with `0`
   re-proofs + `174` CheckCore functions, `0` externs, `0` exits, `<= std3`) and packages
   `checkCoreExtUnit : QbeUnit` + `@[interp_realization] checkCoreExtInterpReal`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

/-! ## 1. Phase-1 `RawCertTablesValid` → Mode-Parameterized `RawDagCtx` Bridge -/

private theorem rawOneSortOkMode_2_of_phase1 {sr : CpcSortRec} {gid : Nat}
    (h : RawOneSortOk sr gid) : RawOneSortOkMode 2#64 sr gid := by
  rcases h with ⟨hself, hb, h0 | h1 | h3 | h5⟩
  · exact ⟨hself, hb, Or.inl h0⟩
  · exact ⟨hself, hb, Or.inr (Or.inl h1)⟩
  · exact ⟨hself, hb, Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩
  · exact ⟨hself, hb, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))⟩

private theorem rawOneSymOkMode_2_of_phase1 {bs : List UInt8}
    {poolWordOff nPool sortBound gid : Nat} {yr : CpcSymRec}
    (h : RawOneSymOk bs poolWordOff nPool sortBound gid yr) :
    RawOneSymOkMode 2#64 bs poolWordOff nPool sortBound gid yr :=
  ⟨h.1, Or.inl h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem rawDtTableOk_of_nDt_zero {in0 : List UInt8}
    (hnDt : (probHdrAt in0).toWire.nDt = 0)
    (hSorts : RawSortTableOk in0 (probHdrAt in0).toWire.layout.sortOff
      (probHdrAt in0).toWire.nSorts.toNat 0) :
    RawDtTableOk in0 := by
  have hnDtN : (probHdrAt in0).toWire.nDt.toNat = 0 := by rw [hnDt]; rfl
  have hwords0 : rawDtWords in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
      (probHdrAt in0).toWire.nDt.toNat = #[] := by
    unfold rawDtWords; simp [hnDtN]
  refine ⟨#[], by rw [hwords0]; rfl, by decide, ?_,
    fun _ hi => absurd hi (Nat.not_lt_zero _),
    ⟨fun _ => 0#64, rfl, fun _ hr => absurd hr (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  dsimp only
  intro s hs htag9
  have hsOk := hSorts s hs
  have hspEq : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s =
      ((BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).kind <<< 32) |||
        BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).a) := by
    unfold rawSortPack rawSortRec; simp [hs]
  have hlaySort : (probHdrAt in0).toWire.layout.sortOff = 64 := rfl
  rw [hlaySort, Nat.zero_add] at hsOk
  have hbit35 : (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s).getLsbD 35 =
      (sortRecAt in0 (64 + 16 * s)).kind.getLsbD 3 := by
    rw [hspEq]; simp
  have hbit3 : (sortRecAt in0 (64 + 16 * s)).kind.getLsbD 3 = true := by
    have h1 := congrArg (fun x : BitVec 64 => x.getLsbD 3) htag9
    simpa only [BitVec.getLsbD_ushiftRight, hbit35,
      show (9#64 : BitVec 64).getLsbD 3 = true by decide] using h1
  rcases hsOk.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | hk <;> (rw [hk] at hbit3; cases hbit3)

private theorem rawOneNodeOkMode_2_of_phase1 {isCert : Bool} {in0 cert : List UInt8}
    {selfId : Nat}
    (hSymKind0 : ∀ y < rawSymBound isCert in0 cert,
      ((rawSymRec in0 cert y).kind_arity &&& 0xFF#32) = 0#32)
    (h : RawOneNodeOk isCert in0 cert selfId) :
    RawOneNodeOkMode 2#64 isCert in0 cert selfId := by
  unfold RawOneNodeOkMode
  simp only [show (2#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
  rcases h with ⟨hsort, har6, ⟨har56, hsym⟩ | ⟨har4, hlit⟩ | ⟨har3, hfr, hop⟩⟩
  · refine ⟨hsort, har6, Or.inl ⟨har56, ?_⟩⟩
    rcases hsym with ⟨h5, ho, ha1, ha0, har0, hsp⟩ |
      ⟨hn5, ho, hge2, hpool, hsymLt, hcnt, hsp, hplt, hargs⟩
    · refine Or.inl ⟨h5, ho, ha1, ha0, har0, fun h1 => ?_, hsp⟩
      rw [hSymKind0 _ ha0] at h1; cases h1
    · exact Or.inr ⟨hn5, ho, hge2, hpool, hsymLt,
        Or.inl (hSymKind0 _ hsymLt), hcnt, hsp, hplt, hargs⟩
  · refine ⟨hsort, har6, Or.inr (Or.inl ⟨har4, Or.inr ⟨?_, hlit⟩⟩)⟩
    rcases hlit.2 with ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ <;> (rw [ho]; decide)
  · refine ⟨hsort, har6, Or.inr (Or.inr ⟨har3, Or.inr ⟨?_, hfr, ?_⟩⟩)⟩
    · intro hbad
      have hopGe : 0x00A0 ≤ ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32).toNat := by
        rcases hbad with ho | ho | ho | ho <;> (rw [ho]; decide)
      rcases hop with ⟨h1 | h1, _⟩ | ⟨h2 | h2 | h2, _⟩ | ⟨h3 | h3, _⟩ | ⟨h4, _⟩
      · omega
      · rw [h1] at hopGe; exact absurd hopGe (by decide)
      · omega
      · rw [h2] at hopGe; exact absurd hopGe (by decide)
      · rw [h2] at hopGe; exact absurd hopGe (by decide)
      · omega
      · rw [h3] at hopGe; exact absurd hopGe (by decide)
      · omega
    · rcases hop with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

private theorem rawCertTablesValidMode_2_of_phase1 {in0 cert : List UInt8}
    (hv : RawCertTablesValid in0 cert) :
    RawCertTablesValidMode 2#64 in0 cert := by
  rcases hv with ⟨⟨hpf, hpSorts, hpSyms, hpNodes, hpAss, hpLem, hnDt0⟩,
    hcf, htotS, htotSy, htotN, hcSorts, hcSyms, hcNodes⟩
  have hne0 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have hnoRomF : modeRequireNoRom 2#64 = false := rfl
  have hlayPSym := (probLayout_bounds hpf).2.1
  have hlayCSym := (certLayout_bounds hcf).2.1
  have hSym0P : ∀ y < rawSymBound false in0 [],
      ((rawSymRec in0 [] y).kind_arity &&& 0xFF#32) = 0#32 := by
    intro y hy
    simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at hy
    unfold rawSymRec; simp only [hy, ↓reduceIte]
    have h1 := hpSyms y hy
    rw [hlayPSym, show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat + 16 * y =
      64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + y) by omega] at h1
    exact h1.2.1
  have hSym0C : ∀ y < rawSymBound true in0 cert,
      ((rawSymRec in0 cert y).kind_arity &&& 0xFF#32) = 0#32 := by
    intro y hy
    simp only [rawSymBound, ↓reduceIte] at hy
    unfold rawSymRec
    by_cases hlt : y < (probHdrAt in0).toWire.nSyms.toNat
    · simp only [hlt, ↓reduceIte]
      have h1 := hpSyms y hlt
      rw [hlayPSym, show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat + 16 * y =
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + y) by omega] at h1
      exact h1.2.1
    · simp only [hlt, ↓reduceIte]
      have h1 := hcSyms (y - (probHdrAt in0).toWire.nSyms.toNat) (by omega)
      rw [hlayCSym, show 64 + 16 * (certHdrAt cert).toWire.nSortsX.toNat +
        16 * (y - (probHdrAt in0).toWire.nSyms.toNat) =
        64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat +
          (y - (probHdrAt in0).toWire.nSyms.toNat)) by omega] at h1
      exact h1.2.1
  unfold RawCertTablesValidMode RawProbValidMode
  simp only [hne0, ↓reduceIte]
  refine ⟨⟨⟨hpf, (fun h => by rw [hnoRomF] at h; cases h), fun _ => hnDt0⟩,
      fun i hi => rawOneSortOkMode_2_of_phase1 (hpSorts i hi),
      fun i hi => rawOneSymOkMode_2_of_phase1 (hpSyms i hi),
      fun _ => rawDtTableOk_of_nDt_zero hnDt0 hpSorts,
      fun i hi => rawOneNodeOkMode_2_of_phase1 hSym0P (hpNodes i hi),
      hpAss, hpLem⟩,
    hcf, htotS, htotSy, htotN,
    fun i hi => rawOneSortOkMode_2_of_phase1 (hcSorts i hi),
    fun i hi => rawOneSymOkMode_2_of_phase1 (hcSyms i hi),
    fun i hi => rawOneNodeOkMode_2_of_phase1 hSym0C (hcNodes i hi)⟩

private theorem rawStepLoopInvExt_of_phase1
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork}
    (h : RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c allNodes stepIdx pos ws) :
    RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
      p c stepIdx pos ws :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Bridge `Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleModeSpec RawCheckCoreRuleOk)` to the
Phase-1 replay contract `Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleSpec RawPhase1CoreRuleOk)`
(`<= std3`). -/
private theorem has_cpc_dispatch_rule_phase1_of_mode {Γ : Env}
    (h : Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleModeSpec RawCheckCoreRuleOk)) :
    Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleSpec RawPhase1CoreRuleOk) := by
  refine h.of_le fun ⟨workPtr, stepBase, pos, stepIdx, modeFlags, ⟨⟩⟩ m Q _ hpre => ?_
  rcases hpre with
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, s, F,
     hdag, hv, hsp, hdc, _hvt, hworkFit, hwlLe, hstepBase, hstepLt, hsAt, hinv, hm, hQ⟩
  rcases certTablesValid_bridge hv with
    ⟨p', rom', c', _, _, _, hsp', hdc', _, _, _, hqf, _, _⟩
  rw [hsp] at hsp'; cases Option.some.inj hsp'
  rw [hdc] at hdc'; cases Option.some.inj hdc'
  have hnDt0 : p.header.nDt = 0 := by
    rw [(probHeader_of_splitIn0 hsp).1]; exact hv.1.2.2.2.2.2.2
  let m0 : BitVec 64 := if (modeFlags &&& 2#64) != 0#64 then 2#64 else 0#64
  have hModeEq : ModeWf m0 = ModeWf modeFlags := by
    dsimp only [m0]
    by_cases hb : ((modeFlags &&& 2#64) != 0#64) = true
    · simp [hb, ModeWf]
    · simp [hb, ModeWf]
  have hvM0 : RawCertTablesValidMode m0 in0 cert := by
    dsimp only [m0]
    by_cases hb : ((modeFlags &&& 2#64) != 0#64) = true
    · simp only [hb, ↓reduceIte]; exact rawCertTablesValidMode_2_of_phase1 hv
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hv
  rcases rawDagCtx_of_rawCertTablesValidMode hdag hvM0 hsp hdc with
    ⟨allSortsM, allSymsM, allNodesM, hctxM⟩
  rw [hModeEq] at hctxM
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSortsM, allSymsM, allNodesM, ws, s, F,
    hctxM, hworkFit, hwlLe, hstepBase, hstepLt, hsAt,
    rawStepLoopInvExt_of_phase1 hinv, hm, fun r m' hr01 hr0 hr1 => ?_⟩
  refine hQ r m' hr01 hr0 fun h1 => ?_
  rcases hr1 h1 with ⟨hm1, hR⟩
  exact ⟨hm1, fun opc pt hopc h1' h2' h3' h4' hres =>
    ⟨hqf, hnDt0, modeFlags, hR opc pt hopc h1' h2' h3' h4' hres⟩⟩

/-! ## 2. `SubAcCrpLia` Segment Certificate & Whole-Module `checkCoreExtModule_ok` (`384` Fns) -/

/-- All 15 functions of `cpc_sub_ac_crp_lia_fns` satisfy `subAcCrpLiaSpecs RawCheckCoreRuleOk`
(`<= std3`). -/
private theorem cpcSubAcCrpLia_tableImpl (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hV : Γ.Sat specs) (hR : Γ.Sat rulesSpecs) (hC : Γ.Sat subCcLfkSpecs)
    (hArr : Γ.Sat rulesArraySpecs) (hB : Γ.Sat subBvpLratSpecs) (hArt : Γ.Sat subArtSpecs)
    (hA : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk))
    (hIsFalse : Γ.Has "cpc_is_false_node" cpcIsFalseNodeSpec) :
    TableImpl Γ cpc_sub_ac_crp_lia_fns (subAcCrpLiaSpecs RawCheckCoreRuleOk) :=
  ⟨SpecEntry.Impl.of (cpc_ac_op_sort_ok_wp Γ),
   SpecEntry.Impl.of (cpc_ac_match_rpn_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_bin_children hR)),
   SpecEntry.Impl.of (cpc_check_sub_ac_wp Γ hAgree (has_cpc_cert_aux_off hC)
     (has_cpc_node_addr hV) (has_cpc_node_spack hV) (has_cpc_rd_u32 hV) (has_cpc_aux_rd32 hC)
     (has_cpc_ac_op_sort_ok hA) (has_cpc_ac_match_rpn hA)),
   SpecEntry.Impl.of (cpc_crp_const_matches_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_lit_bound hC) (has_cpc_node_lit_base hC) (has_cpc_rd_u64 hV)
     (has_cpc_lin_read_const hC)),
   SpecEntry.Impl.of (cpc_crp_match_rpn_wp Γ (has_cpc_aux_rd64 hC) (has_cpc_aux_rd32 hC)
     (has_cpc_crp_const_matches hA) (has_cpc_node_addr hV) (has_cpc_bin_children hR)),
   SpecEntry.Impl.of (cpc_crp_lit_matches_wp Γ (has_cpc_unwrap_not hR) (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_aux_rd64 hC) (has_cpc_crp_match_rpn hA)
     (has_cpc_crp_const_matches hA)),
   SpecEntry.Impl.of (cpc_crp_justify_item_wp Γ (has_cpc_rd_u32 hV)
     (has_cpc_crp_lit_matches hA) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)),
   SpecEntry.Impl.of (cpc_check_sub_crp_wp Γ hAgree (has_cpc_cert_aux_off hC)
     (has_cpc_node_spack hV) (has_cpc_rd_u32 hV) (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)
     (has_cpc_crp_justify_item hA)),
   SpecEntry.Impl.of (cpc_match_lia_cutsat_atom_wp Γ (has_cpc_unwrap_not hR)
     (has_cpc_node_addr hV) (has_cpc_node_spack hV) (has_cpc_aux_rd64 hC)
     (has_cpc_lin_accum_expr hC)),
   SpecEntry.Impl.of (cpc_justify_lia_cutsat_hyp_wp Γ (has_cpc_rd_u32 hV)
     (has_cpc_match_lia_cutsat_atom hA) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)),
   SpecEntry.Impl.of (cpc_check_sub_lia_cutsat_wp Γ hAgree (has_cpc_cert_aux_off hC)
     (has_cpc_rd_u32 hV) (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)
     (has_cpc_validate_vmap hC) (has_cpc_justify_lia_cutsat_hyp hA)),
   SpecEntry.Impl.of (cpc_check_sub_dispatch_wp Γ (has_cpc_check_sub_ac hA)
     (has_cpc_check_sub_cc hC) (has_cpc_check_sub_lrat hB) (has_cpc_check_sub_lfk hC)
     (has_cpc_check_sub_bvp hB) (has_cpc_check_sub_crp hA) (has_cpc_check_sub_lia_bb hC)
     (has_cpc_check_sub_lia_cutsat hA) (has_cpc_check_sub_art hArt)),
   SpecEntry.Impl.of (cpc_dispatch_rule_wp Γ (has_cpc_node_spack hV)
     (has_cpc_check_step_prems hV) (has_cpc_check_tseitin hR)
     (has_cpc_check_sub_dispatch hA) (has_cpc_check_dt_quant hR)
     (has_cpc_check_array hArr)),
   SpecEntry.Impl.of (cpc_replay_one_step_ext_wp Γ RawCheckCoreRuleOk
     (has_cpc_valid_step_opc hV) (has_cpc_node_spack hV) (has_cpc_check_step_prems hV)
     (has_cpc_rd_u32 hV) (has_cpc_is_implies_node hV) (has_cpc_clear_facts hV)
     (has_cpc_dispatch_rule_mode hA)),
   SpecEntry.Impl.of (cpc_replay_loop_ext_wp Γ RawCheckCoreRuleOk
     (has_cpc_replay_one_step_ext hA) hIsFalse),
   trivial⟩

/-- All 188 CheckCore-local functions in `checkCoreLocalFns` satisfy `checkCoreLocalSpecs`
(`<= std3`). -/
private theorem checkCoreLocal_tableImpl (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hL : Γ.Sat checkCoreLocalSpecs) :
    TableImpl Γ checkCoreLocalFns checkCoreLocalSpecs := by
  have hExt := sat_ext_of_local hL
  have hV := sat_validate_of_local hL
  have hR := sat_rules_of_local hL
  have hC := sat_subCcLfk_of_local hL
  have hArr := sat_rulesArray_of_local hL
  have hB := sat_subBvpLrat_of_local hL
  have hArt := sat_subArt_of_local hL
  have hA := sat_subAcCrpLia_of_local hL
  have hIsFalse := has_cpc_is_false_node_local hL
  have h1 : TableImpl Γ cpcValidateExtFns extSpecs := cpcValidateExt_tableImpl Γ hExt
  have h2 := cpcRules_tableImpl Γ hExt hR
  have h3 := cpcSubCcLfk_tableImpl Γ hAgree hExt hV hR hC
  have h3a := cpcRulesArray_tableImpl Γ hV hR hC hArr
  have h4 := cpcSubBvpLrat_tableImpl Γ hAgree hV hR hC hB
  have h4a := cpcSubArt_tableImpl Γ hAgree hV hR hC hArt
  have h5 : TableImpl Γ [cpc_is_false_node]
      [⟨"cpc_is_false_node", [i64, i64, i32], [i64], cpcIsFalseNodeSpec, true⟩] :=
    ⟨SpecEntry.Impl.of (cpc_is_false_node_wp Γ (has_cpc_node_addr hV)), trivial⟩
  have h6 := cpcSubAcCrpLia_tableImpl Γ hAgree hV hR hC hArr hB hArt hA hIsFalse
  have h7 : TableImpl Γ [cpc_replay_one_step, cpc_replay_loop]
      [⟨"cpc_replay_one_step", [i64, i64, i64, i32, i64], [i64],
          cpcReplayOneStepSpec RawPhase1CoreRuleOk, true⟩,
       ⟨"cpc_replay_loop", [i64, i64], [i64],
          cpcReplayLoopSpec RawPhase1CoreRuleOk, true⟩] :=
    ⟨SpecEntry.Impl.of (cpc_replay_one_step_wp Γ RawPhase1CoreRuleOk
       (has_cpc_validate_one_step hV)
       (has_cpc_dispatch_rule_phase1_of_mode (has_cpc_dispatch_rule_mode hA))),
     SpecEntry.Impl.of (cpc_replay_loop_wp Γ RawPhase1CoreRuleOk
       (has_cpc_replay_one_step_local hL) hIsFalse),
     trivial⟩
  have h8 : TableImpl Γ Entry.cpc_core_entry_fns
      [⟨"cpc_check_phase1_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
          cpcCheckPhase1CoreBytesSpec RawPhase1CoreRuleOk, true⟩,
       ⟨"cpc_check_sundance_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
          cpcCheckSundanceCoreBytesSpec (RawCheckCoreRuleOk 7#64), true⟩] :=
    ⟨SpecEntry.Impl.of (cpc_check_phase1_core_bytes_wp Γ RawPhase1CoreRuleOk
       (has_cpc_validate_dag hV) (has_cpc_replay_loop_local hL)),
     SpecEntry.Impl.of (cpc_check_sundance_core_bytes_wp Γ RawCheckCoreRuleOk
       (has_cpc_validate_cert_mode hExt) (has_cpc_carve_work hV)
       (has_cpc_replay_loop_ext hA)),
     trivial⟩
  unfold checkCoreLocalFns checkCoreLocalSpecs
  simp only [List.append_assoc]
  exact TableImpl.append h1 rfl <|
    TableImpl.append h2 rfl <|
    TableImpl.append h3 rfl <|
    TableImpl.append h3a rfl <|
    TableImpl.append h4 rfl <|
    TableImpl.append h4a rfl <|
    TableImpl.append h5 rfl <|
    TableImpl.append h6 rfl <|
    TableImpl.append h7 rfl h8

private theorem checkCoreLocalFns_wf : ∀ fn ∈ checkCoreLocalFns, fn.Wf := by
  intro fn hfn
  simp only [checkCoreLocalFns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with ((((((((h1 | h2) | h3) | h3a) | h4) | h4a) | rfl) | h6) | (rfl | rfl)) | h8
  · exact cpcValidateExtMod_wf fn h1
  · exact cpcRulesFns_wf fn h2
  · exact cpcSubCcLfkFns_wf fn h3
  · exact cpcRulesArrayFns_wf fn h3a
  · exact cpcSubBvpLratFns_wf fn h4
  · exact Src.SubArt.cpcSubArtFns_wf fn h4a
  · exact Src.Replay.fns_wf cpc_is_false_node List.mem_cons_self
  · exact cpcSubAcCrpLiaFns_wf fn h6
  · exact Src.Replay.fns_wf cpc_replay_one_step (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact Src.Replay.fns_wf cpc_replay_loop
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact cpcCoreEntryFns_wf fn h8

public section

theorem checkCoreExtMod_len : checkCoreExtMod.fns.length = 401 := by
  change checkCoreExtFns.length = 401
  rw [checkCoreExtFns_eq_append, List.length_append, sharedSubCheckerFns_len]
  have hloc : checkCoreLocalFns.length = 191 := by
    have h1 := congrArg List.length checkCoreLocalSpecs_sigs
    rw [List.length_map, List.length_map] at h1
    rw [← h1]
    simp only [checkCoreLocalSpecs, extSpecs, specs, extSuffixSpecs, rulesSpecs,
      subCcLfkSpecs, rulesArraySpecs, subBvpLratSpecs, subArtSpecs, subAcCrpLiaSpecs,
      List.length_append, List.length_cons, List.length_nil]
  rw [hloc]

/-- Whole-module FrameCalc soundness of the closed 384-function `checkCoreExtMod`
(`210` reused sub-checker functions + `174` CheckCore functions, `0` externs, `0` exits,
`<= std3`). -/
theorem checkCoreExtModule_ok : ModuleOk checkCoreExtEnv checkCoreExtMod := by
  rcases sharedSubCheckers_ok agreesSharedSubs_checkCoreExtEnv with ⟨hwfSub, hwpSub⟩
  have hnodupAll : (checkCoreExtMod.fns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic checkCoreExtMod_checkAcyclic
  change (checkCoreExtFns.map Fn.name).Nodup at hnodupAll
  rw [checkCoreExtFns_eq_append, List.map_append] at hnodupAll
  rcases List.nodup_append.mp hnodupAll with ⟨_, hndLocal, hdisj⟩
  have hwpLocalTbl := Env.ofTable_sound hndLocal
    (checkCoreLocal_tableImpl checkCoreExtEnv
      agreesSharedSubs_checkCoreExtEnv sat_local_checkCoreExtEnv)
  refine Module.moduleOk_of_checkAcyclic checkCoreExtMod_checkAcyclic
    (fun fn hfn => ?_) (fun fn hfn xs m Q X hspec => ?_)
  · change fn ∈ checkCoreExtFns at hfn
    rw [checkCoreExtFns_eq_append, List.mem_append] at hfn
    exact hfn.elim (hwfSub fn) (checkCoreLocalFns_wf fn)
  · change fn ∈ checkCoreExtFns at hfn
    rw [checkCoreExtFns_eq_append, List.mem_append] at hfn
    rcases hfn with hsub | hloc
    · exact hwpSub fn hsub xs m Q X hspec
    · have hnotSub : fn.name ∉ sharedSubCheckerFns.map Fn.name := fun hmem =>
        hdisj fn.name hmem fn.name (List.mem_map_of_mem hloc) rfl
      exact hwpLocalTbl fn hloc xs m Q X ((Env.override_neg hnotSub).mp hspec)

/-- Closed verified 384-function `QbeUnit` unifying `cpc_check_phase1_core_bytes` and
`cpc_check_sundance_core_bytes`. -/
@[expose] noncomputable def checkCoreExtUnit : QbeUnit :=
  ⟨checkCoreExtMod, checkCoreExtEnv, checkCoreExtModule_ok⟩

/-- Certified interpreter realization of `checkCoreExtUnit` (`@[interp_realization]`). -/
@[expose, interp_realization] noncomputable def checkCoreExtInterpReal :
    InterpRealization checkCoreExtUnit :=
  InterpRealization.ofUnit checkCoreExtUnit checkCoreExtMod_externs

#assert_std3 has_cpc_dispatch_rule_phase1_of_mode
#assert_std3 cpcSubAcCrpLia_tableImpl
#assert_std3 checkCoreLocal_tableImpl
#assert_std3 checkCoreExtModule_ok
#assert_std3 checkCoreExtUnit
#assert_std3 checkCoreExtInterpReal
#assert_std3 cpc_check_sub_ac_wp
#assert_std3 cpc_check_sub_crp_wp
#assert_std3 cpc_check_sub_lia_cutsat_wp
#assert_std3 cpc_check_sub_art_wp
#assert_std3 cpc_check_sub_dispatch_wp
#assert_std3 cpc_dispatch_rule_wp
#assert_std3 cpc_check_array_wp
#assert_std3 cpcRulesArray_tableImpl
#assert_std3 cpc_check_phase1_core_bytes_wp
#assert_std3 cpc_check_sundance_core_bytes_wp

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
