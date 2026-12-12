/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeOps
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBridgeCommon
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import Init.Omega

/-!
# Mode-Parameterized Pure Decode & Typing Bridge (`Validate.ExtBridge`)

Pure `<= std3` soundness bridge connecting C0 mode-parameterized validator invariants
(`RawProbValidMode`, `RawCertTablesValidMode`) to `Wire.splitIn0`, `Wire.decodeCert`,
`Wire.DtDeclsWf`, and `Wire.validateProbTablesMode? (ModeWf mode)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt

public theorem decodeCert_of_rawCertTablesValidMode {mode : BitVec 64} {in0 cert : List UInt8}
    (hv : RawCertTablesValidMode mode in0 cert) :
    ∃ c : Cert, decodeCert cert = some c ∧ c.header = (certHdrAt cert).toWire ∧ c.WellFramed := by
  by_cases hm0 : mode = 0#64
  · subst hm0; unfold RawCertTablesValidMode at hv; simp only [↓reduceIte] at hv
    rcases decodeCert_of_rawCertTablesValid hv with ⟨c, h1, h2, h3, _⟩
    exact ⟨c, h1, h2, h3⟩
  · rcases certWireRecs_of_rawMode hm0 hv with ⟨c, h1, h2, h3, _⟩
    exact ⟨c, h1, h2, h3⟩

private theorem phase1SortPack_to_ext {s : SmtSort} {sp : BitVec 64}
    (h : phase1SortPack s = some sp) : sp = extSortPack s ∧ ExtSortOk s := by
  rcases phase1SortPack_tag_lo h with
    ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
    ⟨w, _, hwM, rfl, rfl, _, _⟩ | ⟨id, hid, rfl, rfl, _, _⟩ | ⟨id, hid, rfl, rfl, _, _⟩
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, trivial⟩
  · exact ⟨rfl, by change w < 268435456 at hwM; unfold ExtSortOk; omega⟩
  · exact ⟨rfl, hid⟩
  · exact ⟨rfl, hid⟩

/-- Top-level mode-parameterized `PROB` soundness bridge for `cpc_validate_prob_mode`. -/
private theorem resolveSortTableMode_qf (xs : List SortRec) (acc : Array SmtSort) :
    resolveSortTableMode? .qfBasic xs acc = resolveSortTable? xs acc := by
  cases xs <;> rfl

private theorem resolveSymTableMode_qf (lp : Array UInt32) (sorts : Array SmtSort)
    (xs : List SymRec) (acc : Array (SymKind × FunSig)) :
    resolveSymTableMode? .qfBasic lp sorts xs acc = resolveSymTable? lp sorts xs acc := by
  cases xs <;> rfl

private theorem validateNodeTableMode_qf (lp : Array UInt32) (ll : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec)
    (xs : List NodeRec) (acc : Array ValidNodeInfo) :
    validateNodeTableMode? .qfBasic lp ll sorts syms symRecs xs acc =
      validateNodeTable? lp ll sorts syms xs acc := by
  cases xs <;> rfl

public theorem probValidMode_bridge {mode : BitVec 64} {in0 : List UInt8}
    (hv : RawProbValidMode mode in0) :
    ∃ (p : Prob) (rom : List UInt8),
      splitIn0 in0 = some (p, rom) ∧
      (modeRequireNoRom mode = true → rom = []) ∧
      (modeAllowDtQuant mode = true → Wire.DtDeclsWf p) ∧
      (validateProbTablesMode? (ModeWf mode) p).isSome = true := by
  by_cases hm0 : mode = 0#64
  · subst hm0; unfold RawProbValidMode at hv; simp only [↓reduceIte] at hv
    rcases probValid_bridge hv with ⟨p, rom, hsp, hpwf, _, _, _⟩
    exact ⟨p, rom, hsp, fun h => absurd h (by decide), fun h => absurd h (by decide), by
      rw [show ModeWf 0#64 = .qfBasic from rfl]
      dsimp only [Prob.checkWfMode, validateProbTablesMode?]; exact hpwf⟩
  · rcases probTablesMode_of_raw hm0 hv with
      ⟨p, rom, sorts, syms, nodes, hsp, hhdr, hwf, hromEq, _, hwAss, hwLem, hwDt,
        hSortsRes, hSymsRes, hNodesRes, hSortsSz, hSymsSz, hNodesSz,
        hSortsMatch, _, hSymsMatch, hNodesMatch⟩
    unfold RawProbValidMode at hv; simp only [hm0, ↓reduceIte] at hv
    rcases hv with ⟨⟨hpf, hrom0OfReq, hdt0OfNoDt⟩, _, _, hDt, _, hAss, hLem⟩
    have hpb := probLayout_bounds hpf
    have hwfB : p.wellFramedB = true := hwf
    have hwTailSizes : p.asserts.size = (probHdrAt in0).toWire.nAsserts.toNat ∧
        p.lemmas.size = (probHdrAt in0).toWire.nLemmas.toNat ∧
        p.dt.size = (probHdrAt in0).toWire.nDt.toNat := by
      have h := hwfB; unfold Prob.wellFramedB at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [← hhdr]
      exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩
    rcases hwTailSizes with ⟨hszA, hszLm, hszDt⟩
    have mkBoolIds : ∀ (ids : Array TermId) (off : Nat),
        (∀ i (hi : i < ids.size), ids[i] = UInt32.ofNat (u32AtBytes in0 (off + i))) →
        RawBoolIdsOk in0 off ids.size (probHdrAt in0).toWire.nNodes.toNat →
        allBoolNodeIdsB nodes ids.toList = true := by
      intro ids off hids hok
      unfold allBoolNodeIdsB; rw [List.all_eq_true]; intro tid hmem
      rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
      simp only [Array.length_toList] at hk; rw [Array.getElem_toList hk] at hget; subst hget
      have htidN : ids[k].toNat = u32AtBytes in0 (off + k) := by
        rw [hids k hk, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      rcases hok k hk with ⟨hltN, hsp0⟩; rw [← htidN] at hltN hsp0
      have hltP : ids[k].toNat < nodes.size := by omega
      have hsBool := (phase1SortPack_eq_bool_iff
        (extNodesMatchP_nonArray_spack hSortsMatch hNodesMatch hltP
          (by rw [hsp0]; decide))).mp hsp0
      simp only [hltP, ↓reduceDIte, hsBool, beq_self_eq_true]
    have hassOk := mkBoolIds p.asserts ((probHdrAt in0).toWire.layout.assertOff / 4)
      (fun i hi => by rw [hwAss i hi, hhdr]) (by rwa [hszA])
    have hlemOk := mkBoolIds p.lemmas ((probHdrAt in0).toWire.layout.lemmaOff / 4)
      (fun i hi => by rw [hwLem i hi, hhdr]) (by rwa [hszLm])
    have hromReq : modeRequireNoRom mode = true → rom = [] := by
      intro hreq
      have hrb0 : (probHdrAt in0).toWire.romBytes = 0 := hrom0OfReq hreq
      have hlen : in0.length = p.header.layout.totalBytes := by
        have h1 := hpf.2.2.2.2.2.2.2.1; rw [hhdr, hrb0] at *
        change (probHdrAt in0).toWire.layout.totalBytes + 0 = in0.length at h1
        omega
      rw [hromEq, ← hlen, List.drop_length]
    have hdtBridge : modeAllowDtQuant mode = true →
        dtDeclsWfWithTablesB sorts syms p.dt = true ∧ Wire.DtDeclsWf p := by
      intro hdtEn
      have hwfF : ModeWf mode = .fullDtQuant := modeWf_eq_full_of_allowDt hdtEn
      have hmatch : DtTablesMatch in0 sorts syms := by
        refine ⟨hSortsSz, hSymsSz, fun s hs => ?_, fun y hy => ?_⟩
        · have hlt : s < (probHdrAt in0).toWire.nSorts.toNat := by omega
          have hspEq : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s =
              rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s := by
            unfold rawSortPack rawSortRec; simp only [hlt, ↓reduceIte]
          have hsrEq : rawSortRec in0 [] (probHdrAt in0).toWire.nSorts.toNat s =
              sortRecAt in0 (64 + 16 * s) := by unfold rawSortRec; simp only [hlt, ↓reduceIte]
          rcases hSortsMatch s hs with ⟨h4, _, ha, hb, hsArr⟩ | ⟨hne4, hp1⟩
          · refine Or.inl ⟨by rwa [hspEq], by rwa [← hsrEq], by rwa [← hsrEq], ?_⟩
            simpa only [← hsrEq] using hsArr
          · exact Or.inr ⟨by rwa [hspEq], by rw [hspEq]; exact (phase1SortPack_to_ext hp1).1,
              (phase1SortPack_to_ext hp1).2⟩
        · have hsm := hSymsMatch y hy
          have hyH : y < (probHdrAt in0).toWire.nSyms.toNat := by omega
          have hyrEq : rawSymRec in0 [] y =
              symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + y)) := by
            unfold rawSymRec; simp only [hyH, ↓reduceIte]
          have hslEq : rawSymPoolSlice in0 [] y = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
            unfold rawSymPoolSlice; simp only [hyH, ↓reduceIte]
          dsimp only at hsm
          rw [hyrEq, hslEq] at hsm
          exact ⟨hsm.2.2.1, hsm.2.2.2.1, hsm.2.2.2.2.2.1, hsm.2.2.2.2.2.2.1, hsm.2.2.2.2.2.2.2⟩
      have hdtB := dtDeclsWfWithTablesB_of_rawDtTableOk hmatch (hDt hdtEn)
      have hpdtEq : p.dt = rawDtWords in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
          (probHdrAt in0).toWire.nDt.toNat := by
        apply Array.ext
        · rw [hszDt, rawDtWords_size]
        · intro i h1 h2
          apply UInt32.toNat_inj.mp
          rw [hwDt i h1, hhdr, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _),
            rawDtWords_get in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
              (probHdrAt in0).toWire.nDt.toNat i (by omega)]
      rw [← hpdtEq] at hdtB
      exact ⟨hdtB, ⟨sorts, syms, hwfF ▸ hSortsRes, hwfF ▸ hSymsRes, hdtB⟩⟩
    refine ⟨p, rom, hsp, hromReq, fun hdtEn => (hdtBridge hdtEn).2, ?_⟩
    by_cases hdtEn : modeAllowDtQuant mode = true
    · have hwfF : ModeWf mode = .fullDtQuant := modeWf_eq_full_of_allowDt hdtEn
      rw [hwfF] at hSortsRes hSymsRes hNodesRes ⊢
      have hdtB := (hdtBridge hdtEn).1
      dsimp only [validateProbTablesMode?]
      simp only [hwfB, Bool.not_true, hSortsRes, hSymsRes, hdtB, hNodesRes, hassOk, hlemOk,
        Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bind.bind, Option.bind, Option.isSome_some]
    · have hdtF : modeAllowDtQuant mode = false := Bool.eq_false_iff.mpr hdtEn
      have hwfQ : ModeWf mode = .qfBasic := modeWf_eq_qf_of_not_allowDt hdtF
      have hndt0 : p.header.nDt = 0 := by rw [hhdr]; exact hdt0OfNoDt hdtF
      rw [hwfQ] at hSortsRes hSymsRes hNodesRes ⊢
      dsimp only [validateProbTablesMode?, validateProbTables?]
      rw [resolveSortTableMode_qf] at hSortsRes
      rw [resolveSymTableMode_qf] at hSymsRes
      rw [validateNodeTableMode_qf] at hNodesRes
      simp only [hwfB, hndt0, Bool.not_true, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hSortsRes, hSymsRes, hNodesRes, hassOk, hlemOk,
        Bool.and_self, Bind.bind, Option.bind, Option.isSome_some]

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
