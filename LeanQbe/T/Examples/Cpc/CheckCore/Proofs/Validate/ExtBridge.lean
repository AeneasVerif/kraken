/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeOps
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBridgeCommon

/-!
# Mode-Parameterized Pure Decode & Typing Bridge (`Validate.ExtBridge`)

Pure `<= std3` soundness bridge connecting C0 mode-parameterized validator invariants
(`RawProbValidMode`, `RawCertTablesValidMode`) to `Wire.splitIn0`, `Wire.decodeCert`,
`Wire.DtDeclsWf`, and `Wire.validateProbTablesMode? (ModeWf mode)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt

public theorem decodeCert_of_rawCertTablesValidMode {mode : BitVec 64} {in0 cert : List UInt8}
    (hv : RawCertTablesValidMode mode in0 cert) :
    ∃ c : Cert, decodeCert cert = some c ∧ c.header = (certHdrAt cert).toWire ∧ c.WellFramed := by
  by_cases hm0 : mode = 0#64
  · rcases decodeCert_of_rawCertTablesValid ((ite_eq_left hm0).mp hv) with ⟨c, h1, h2, h3, _⟩
    exact ⟨c, h1, h2, h3⟩
  · rcases certWireRecs_of_rawMode hm0 hv with ⟨c, h1, h2, h3, _⟩; exact ⟨c, h1, h2, h3⟩

private theorem ite_some_inj {p : Prop} [Decidable p] {α : Type} {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ⟨hp, Option.some.inj h⟩
  · rw [ite_eq_right hp] at h; cases h

private theorem phase1SortPack_to_ext :
    ∀ {s : SmtSort} {sp : BitVec 64}, phase1SortPack s = some sp → sp = extSortPack s ∧ ExtSortOk s
  | .bool, _, h | .int, _, h | .real, _, h => ⟨(Option.some.inj h).symm, trivial⟩
  | .bv _, _, h =>
    have h1 := ite_some_inj h
    ⟨h1.2.symm, Nat.lt_trans h1.1.2 (by decide)⟩
  | .usort _, _, h | .dt _, _, h =>
    have h1 := ite_some_inj h
    ⟨h1.2.symm, h1.1⟩
  | .array _ _, _, h | .seq _, _, h | .char, _, h | .regLan, _, h => nomatch h

private theorem resolveSortTableMode_qf (xs : List SortRec) (acc : Array SmtSort) :
    resolveSortTableMode? .qfBasic xs acc = resolveSortTable? xs acc := by cases xs <;> rfl

private theorem resolveSymTableMode_qf (lp : Array UInt32) (sorts : Array SmtSort)
    (xs : List SymRec) (acc : Array (SymKind × FunSig)) :
    resolveSymTableMode? .qfBasic lp sorts xs acc = resolveSymTable? lp sorts xs acc := by
  cases xs <;> rfl

private theorem validateNodeTableMode_qf (lp : Array UInt32) (ll : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec)
    (xs : List NodeRec) (acc : Array ValidNodeInfo) :
    validateNodeTableMode? .qfBasic lp ll sorts syms symRecs xs acc =
      validateNodeTable? lp ll sorts syms xs acc := by cases xs <;> rfl

private theorem allBoolNodeIds_of_raw {in0 : List UInt8}
    {sorts : Array SmtSort} {nodes : Array ValidNodeInfo}
    (hNodesSz : nodes.size = (probHdrAt in0).toWire.nNodes.toNat)
    (hSortsMatch : ExtSortsMatchP in0 [] sorts) (hNodesMatch : ExtNodesMatchP in0 [] sorts nodes)
    {ids : Array TermId} {off : Nat}
    (hids : ∀ i (hi : i < ids.size), ids[i] = UInt32.ofNat (u32AtBytes in0 (off + i)))
    (hok : RawBoolIdsOk in0 off ids.size (probHdrAt in0).toWire.nNodes.toNat) :
    allBoolNodeIdsB nodes ids.toList = true := by
  dsimp only [allBoolNodeIdsB]; rw [List.all_eq_true]; intro tid hmem
  rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
  have hk' : k < ids.size := Array.length_toList ▸ hk
  rw [Array.getElem_toList hk'] at hget; subst hget
  have htidN : ids[k].toNat = u32AtBytes in0 (off + k) := by
    rw [hids k hk', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  rcases hok k hk' with ⟨hltN, hsp0⟩; rw [← htidN] at hltN hsp0
  have hltP : ids[k].toNat < nodes.size := hNodesSz.symm ▸ hltN
  have hsBool := (phase1SortPack_eq_bool_iff
    (extNodesMatchP_nonArray_spack hSortsMatch hNodesMatch hltP
      (by rw [hsp0]; decide))).mp hsp0
  rw [dite_eq_left hltP, hsBool]; exact beq_self_eq_true _

private theorem dtTablesMatch_of_raw {in0 : List UInt8} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)}
    (hSortsSz : sorts.size = (probHdrAt in0).toWire.nSorts.toNat)
    (hSymsSz : syms.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hSortsMatch : ExtSortsMatchP in0 [] sorts) (hSymsMatch : ExtSymsMatch in0 [] sorts syms) :
    DtTablesMatch in0 sorts syms := by
  refine ⟨hSortsSz, hSymsSz, fun s hs => ?_, fun y hy => ?_⟩
  · have hlt : s < (probHdrAt in0).toWire.nSorts.toNat := hSortsSz ▸ hs
    have hsr : rawSortRec in0 [] (probHdrAt in0).toWire.nSorts.toNat s =
        sortRecAt in0 (64 + 16 * s) := ite_eq_left hlt
    have hspE : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s =
        rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s := by
      dsimp only [rawSortPack, rawSortRec]; rw [ite_eq_left hlt, ite_eq_left hlt]
    rcases hSortsMatch s hs with ⟨h4, _, ha, hb, hsArr⟩ | ⟨hne4, hp1⟩
    · simp only [hsr] at ha hb hsArr; exact Or.inl ⟨by rwa [hspE], ha, hb, hsArr⟩
    · rcases phase1SortPack_to_ext hp1 with ⟨hp, ho⟩
      exact Or.inr ⟨by rwa [hspE], hspE.trans hp, ho⟩
  · have hyH : y < (probHdrAt in0).toWire.nSyms.toNat := hSymsSz ▸ hy
    have hsm := hSymsMatch y hy; dsimp only at hsm
    rw [show rawSymRec in0 [] y = _ from ite_eq_left hyH,
      show rawSymPoolSlice in0 [] y = _ from ite_eq_left hyH] at hsm
    exact ⟨hsm.2.2.1, hsm.2.2.2.1, hsm.2.2.2.2.2.1, hsm.2.2.2.2.2.2.1, hsm.2.2.2.2.2.2.2⟩

private theorem prob_tables_isSome {mode : BitVec 64} {p : Prob} {sorts : Array SmtSort}
    {syms : Array (SymKind × FunSig)} {nodes : Array ValidNodeInfo}
    (hwf : p.wellFramedB = true) (hdt0 : modeAllowDtQuant mode = false → p.header.nDt = 0)
    (hDt : modeAllowDtQuant mode = true → dtDeclsWfWithTablesB sorts syms p.dt = true)
    (hS : resolveSortTableMode? (ModeWf mode) p.sorts.toList = some sorts)
    (hSy : resolveSymTableMode? (ModeWf mode) p.pool sorts p.syms.toList = some syms)
    (hN : validateNodeTableMode? (ModeWf mode) p.pool p.lits sorts syms p.syms p.nodes.toList =
      some nodes)
    (hA : allBoolNodeIdsB nodes p.asserts.toList = true)
    (hL : allBoolNodeIdsB nodes p.lemmas.toList = true) :
    (validateProbTablesMode? (ModeWf mode) p).isSome = true := by
  cases hdt : modeAllowDtQuant mode
  · rw [modeWf_eq_qf_of_not_allowDt hdt] at hS hSy hN ⊢
    rw [resolveSortTableMode_qf] at hS; rw [resolveSymTableMode_qf] at hSy
    rw [validateNodeTableMode_qf] at hN
    dsimp only [validateProbTablesMode?, validateProbTables?, Bind.bind, Option.bind]
    rw [hwf, hdt0 hdt, ite_eq_right (by decide), hS]; dsimp only
    rw [hSy]; dsimp only; rw [hN]; dsimp only; rw [hA, hL]; rfl
  · rw [modeWf_eq_full_of_allowDt hdt] at hS hSy hN ⊢
    dsimp only [validateProbTablesMode?, Bind.bind, Option.bind]
    rw [hwf, ite_eq_right (by decide), hS]; dsimp only
    rw [hSy]; dsimp only; rw [hDt hdt, ite_eq_right (by decide), hN]; dsimp only
    rw [hA, hL]; rfl

public theorem probValidMode_bridge {mode : BitVec 64} {in0 : List UInt8}
    (hv : RawProbValidMode mode in0) :
    ∃ (p : Prob) (rom : List UInt8),
      splitIn0 in0 = some (p, rom) ∧
      (modeRequireNoRom mode = true → rom = []) ∧
      (modeAllowDtQuant mode = true → Wire.DtDeclsWf p) ∧
      (validateProbTablesMode? (ModeWf mode) p).isSome = true := by
  by_cases hm0 : mode = 0#64
  · rcases probValid_bridge ((ite_eq_left hm0).mp hv) with ⟨p, rom, hsp, hpwf, _, _, _⟩
    refine ⟨p, rom, hsp, fun h => absurd (hm0 ▸ h) (by decide),
      fun h => absurd (hm0 ▸ h) (by decide), ?_⟩
    rw [hm0, show ModeWf 0#64 = .qfBasic from rfl]; exact hpwf
  · rcases probTablesMode_of_raw hm0 hv with
      ⟨p, rom, sorts, syms, nodes, hsp, hhdr, hwf, hromEq, _, hwAss, hwLem, hwDt,
        hSortsRes, hSymsRes, hNodesRes, hSortsSz, hSymsSz, hNodesSz,
        hSortsMatch, _, hSymsMatch, hNodesMatch⟩
    rcases (ite_eq_right hm0).mp hv with ⟨⟨hpf, hrom0OfReq, hdt0OfNoDt⟩, _, _, hDt, _, hAss, hLem⟩
    have hw3 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hwf).1).1
    have hw4 := (Bool.and_eq_true _ _).mp hw3.1
    have hszA : p.asserts.size = (probHdrAt in0).toWire.nAsserts.toNat :=
      hhdr ▸ beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hw4.1).2
    have hszLm : p.lemmas.size = (probHdrAt in0).toWire.nLemmas.toNat :=
      hhdr ▸ beq_iff_eq.mp hw4.2
    have hszDt : p.dt.size = (probHdrAt in0).toWire.nDt.toNat := hhdr ▸ beq_iff_eq.mp hw3.2
    have hassOk := allBoolNodeIds_of_raw hNodesSz hSortsMatch hNodesMatch
      (fun i hi => by rw [hwAss i hi, hhdr]) (hszA ▸ hAss)
    have hlemOk := allBoolNodeIds_of_raw hNodesSz hSortsMatch hNodesMatch
      (fun i hi => by rw [hwLem i hi, hhdr]) (hszLm ▸ hLem)
    have hdtB : modeAllowDtQuant mode = true → dtDeclsWfWithTablesB sorts syms p.dt = true :=
      fun hdtEn => by
        have h := dtDeclsWfWithTablesB_of_rawDtTableOk
          (dtTablesMatch_of_raw hSortsSz hSymsSz hSortsMatch hSymsMatch) (hDt hdtEn)
        have hpdt : p.dt = rawDtWords in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
            (probHdrAt in0).toWire.nDt.toNat := by
          apply Array.ext (hszDt.trans (rawDtWords_size _ _ _).symm); intro i h1 _
          apply UInt32.toNat_inj.mp
          rw [hwDt i h1, hhdr, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _),
            rawDtWords_get _ _ _ i (hszDt ▸ h1)]
        exact hpdt.symm ▸ h
    refine ⟨p, rom, hsp, fun hreq => ?_, fun hdtEn => ?_,
      prob_tables_isSome hwf (fun hF => hhdr ▸ hdt0OfNoDt hF) hdtB
        hSortsRes hSymsRes hNodesRes hassOk hlemOk⟩
    · have h1 := hpf.2.2.2.2.2.2.2.1; rw [hrom0OfReq hreq] at h1
      rw [hromEq, hhdr, (Nat.add_zero _).symm.trans h1, List.drop_length]
    · have hwfF := modeWf_eq_full_of_allowDt hdtEn
      exact ⟨sorts, syms, hwfF ▸ hSortsRes, hwfF ▸ hSymsRes, hdtB hdtEn⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
