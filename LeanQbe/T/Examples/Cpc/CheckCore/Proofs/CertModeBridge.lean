/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeOps
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBridgeCommon
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Mode-Parameterized Combined `PROB ‖ CERT` Decode & Typing Bridge (`CertModeBridge`)

Pure `<= std3` soundness bridge generalizing `Validate.ExtBridge.probValidMode_bridge` to combined
`PROB ‖ CERT` (`RawCertTablesValidMode mode in0 cert`):
1. `certTablesValidMode_bridge`: `RawCertTablesValidMode mode in0 cert` implies `Wire.splitIn0`,
   `Wire.decodeCert`, `rom = []` under `REQUIRE_NO_ROM`, `Wire.DtDeclsWf` under `ALLOW_DT_QUANT`,
   `validateDagTablesMode? (ModeWf mode) ⟨p, c⟩ = some (allSorts, allSyms, allNodes)`, and
   `({ prob := p, cert := c } : DagView).StrictBinders`.
2. `rawDagCtx_of_rawCertTablesValidMode`: constructs `RawDagCtx (ModeWf mode)` directly from
   `RawDagFramed true` and `RawCertTablesValidMode mode`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

/-! ## 1. `PROB`-to-`CERT` Closure Lifts & `StrictBinders` -/

private theorem lift_prob_ext_to_cert {mode : BitVec 64} {in0 : List UInt8} (cert : List UInt8)
    {pSorts allSorts : Array SmtSort} {pSyms : Array (SymKind × FunSig)}
    {pNodes : Array ValidNodeInfo}
    (hm0 : mode ≠ 0#64)
    (hNodesP : RawNodePrefixOkMode mode false in0 [] (probHdrAt in0).toWire.nNodes.toNat)
    (hpSymsSz : pSyms.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hpNodesSz : pNodes.size = (probHdrAt in0).toWire.nNodes.toNat)
    (hpfxS : ArrayPrefix pSorts allSorts)
    (hpSyms : ExtSymsMatch in0 [] pSorts pSyms)
    (hpNodes : ExtNodesMatchP in0 [] pSorts pNodes) :
    ExtSymsMatch in0 cert allSorts pSyms ∧ ExtNodesMatchP in0 cert allSorts pNodes := by
  have hgetPfx : ∀ idx (h : idx < pSorts.size),
      pSorts[idx]'h = allSorts[idx]'(Nat.lt_of_lt_of_le h hpfxS.1) := by
    intro idx h
    have h1 := hpfxS.2 idx h
    rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h hpfxS.1)] at h1
    exact (Option.some.inj h1).symm
  refine ⟨fun y hy => ?_, fun c hc => ?_⟩
  · have hyH : y < (probHdrAt in0).toWire.nSyms.toNat := by omega
    have hsm := hpSyms y hy
    have hyrEq : rawSymRec in0 cert y = rawSymRec in0 [] y := by unfold rawSymRec; simp [hyH]
    have hslEq : rawSymPoolSlice in0 cert y = rawSymPoolSlice in0 [] y := by
      unfold rawSymPoolSlice; simp [hyH]
    dsimp only at hsm ⊢
    rw [hyrEq, hslEq]
    rcases hps : rawSymPoolSlice in0 [] y with ⟨poolBs, poolOff⟩
    rw [hps] at hsm
    rcases hsm with ⟨h0, h1, h2, h3, hv, hlen, ⟨hrs, hret⟩, hargs⟩
    refine ⟨h0, h1, h2, h3, hv, hlen,
      ⟨Nat.lt_of_lt_of_le hrs hpfxS.1, by rw [hret, hgetPfx _ hrs]⟩, fun j hj => ?_⟩
    rcases hargs j hj with ⟨has, hdom⟩
    exact ⟨Nat.lt_of_lt_of_le has hpfxS.1, by rw [hdom, hgetPfx _ has]⟩
  · have hcH : c < (probHdrAt in0).toWire.nNodes.toNat := by omega
    have hok0 : RawOneNodeOkMode mode false in0 [] c := by simpa using hNodesP c hcH
    unfold RawOneNodeOkMode at hok0; simp only [hm0, ↓reduceIte] at hok0
    rcases hpNodes c hc with ⟨⟨hsidP, hsortP⟩, hns, hnv, hvs⟩
    have hnrEq : rawNodeRec in0 cert c = rawNodeRec in0 [] c := rawNodeRec_cert_irrel hcH
    have hsidC : (rawNodeRec in0 cert c).sort_id.toNat < allSorts.size := by
      rw [hnrEq]; exact Nat.lt_of_lt_of_le hsidP hpfxS.1
    have hsortC : pNodes[c].sort = allSorts[(rawNodeRec in0 cert c).sort_id.toNat]'hsidC := by
      rw [hsortP, hgetPfx _ hsidP]; congr 1; rw [hnrEq]
    rw [← rawNodeNatLitCode_cert_irrel (cert := cert) hcH] at hns hnv
    refine ⟨⟨hsidC, hsortC⟩, hns, hnv, fun hvC => hvs ?_⟩
    rcases hvC with ⟨hopAr, ha1, hka1⟩
    rw [hnrEq] at hopAr ha1 hka1
    have har5 : ((rawNodeRec in0 [] c).op_ar >>> 16) = 5#32 := by rw [hopAr]; decide
    rcases hok0.2.2 with ⟨_, hsymOk⟩ | ⟨har4, _⟩ | ⟨harLe3, _⟩
    · unfold RawNodeSymOkMode at hsymOk
      simp only [rawSymBound, rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte] at hsymOk
      rcases hsymOk with ⟨_, _, _, ha0Lt, _, _, _⟩ | ⟨harNe5, _⟩
      · have hyrEq : rawSymRec in0 cert (rawNodeRec in0 [] c).a0.toNat =
            rawSymRec in0 [] (rawNodeRec in0 [] c).a0.toNat := by unfold rawSymRec; simp [ha0Lt]
        rw [hyrEq] at hka1
        exact ⟨hopAr, ha1, hka1⟩
      · exact absurd har5 harNe5
    · rw [har5] at har4; exact absurd har4 (by decide)
    · rw [har5] at harLe3; exact absurd harLe3 (by decide)

private theorem strictVarRefB_of_rawOneNodeOkMode {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {nid : Nat} {r : NodeRec}
    (hm0 : mode ≠ 0#64)
    (hsp : splitIn0 in0 = some (p, rom))
    (hdc : decodeCert cert = some c)
    (hsyP : p.syms.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hsyC : c.symsX.size = (certHdrAt cert).toWire.nSymsX.toNat)
    (hnrEq : rawNodeRec in0 cert nid = rawNodeRec in0 (if isCert then cert else []) nid)
    (hsymIrrel : ∀ y < rawSymBound isCert in0 (if isCert then cert else []),
      rawSymRec in0 cert y = rawSymRec in0 (if isCert then cert else []) y)
    (hwire : (rawNodeRec in0 cert nid).toWire? = some r)
    (hok : RawOneNodeOkMode mode isCert in0 (if isCert then cert else []) nid) :
    strictVarRefB ⟨p, c⟩ r = true := by
  unfold strictVarRefB
  by_cases harB : r.ar == .symRef
  · simp only [harB, ↓reduceIte]
    have harEq : r.ar = .symRef := (arityCode_beq_iff _ _).mp harB
    unfold RawOneNodeOkMode at hok; simp only [hm0, ↓reduceIte] at hok
    rcases CpcNodeRec.toWire?_of_ar_le6 hok.2.1 with ⟨arCode, harCodeN, hwEq⟩
    have hwireLoc : (rawNodeRec in0 (if isCert then cert else []) nid).toWire? = some r := by
      rwa [← hnrEq]
    rw [hwireLoc] at hwEq; have hrEq := Option.some.inj hwEq
    have har5 : ((rawNodeRec in0 (if isCert then cert else []) nid).op_ar >>> 16) = 5#32 := by
      have h1 : r.ar = arCode := by rw [hrEq]
      rw [harEq] at h1; subst h1
      dsimp [ArityCode.toUInt16] at harCodeN
      exact BitVec.eq_of_toNat_eq harCodeN.symm
    rcases hok.2.2 with ⟨_, hsymOk⟩ | ⟨har4, _⟩ | ⟨harLe3, _⟩
    · unfold RawNodeSymOkMode at hsymOk
      rcases hsymOk with ⟨_, _, _, ha0Lt, _, hvarSort, _⟩ | ⟨harNe5, _⟩
      · have ha0N : r.a0.toNat = (rawNodeRec in0 (if isCert then cert else []) nid).a0.toNat := by
          rw [hrEq]; rfl
        have hsidEq : r.sortId =
            UInt32.ofBitVec (rawNodeRec in0 (if isCert then cert else []) nid).sort_id := by
          rw [hrEq]
        have ha0Tot : r.a0.toNat < p.syms.size + c.symsX.size := by
          rw [ha0N, hsyP, hsyC]
          cases isCert
          · simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at ha0Lt ⊢; omega
          · simp only [rawSymBound, ↓reduceIte] at ha0Lt ⊢; omega
        have hsymDec := rawSymRec_toWire?_of_decode hsp hdc ha0Tot
        cases hsr : (⟨p, c⟩ : DagView).symRec? r.a0.toNat with
        | none => rfl
        | some sym =>
          rw [hsr] at hsymDec
          rw [ha0N, hsymIrrel _ ha0Lt] at hsymDec
          rcases symRec_toWire?_fields hsymDec with ⟨hretF, hvarF⟩
          dsimp only
          by_cases hvk : sym.kind == .varSym
          · simp only [hvk, ↓reduceIte, beq_iff_eq]
            have hretRaw := hvarSort (hvarF ((symKind_beq_iff _ _).mp hvk))
            rw [hretF, hretRaw, hsidEq]
          · simp [hvk]
      · exact absurd har5 harNe5
    · rw [har5] at har4; exact absurd har4 (by decide)
    · rw [har5] at harLe3; exact absurd harLe3 (by decide)
  · simp [harB]

private theorem sortPack_inj_of_extSortsMatch {in0 cert : List UInt8}
    {nSorts : Nat} {allSorts : Array SmtSort}
    (hpsS : nSorts = (probHdrAt in0).toWire.nSorts.toNat)
    (hM : ExtSortsMatchP in0 cert allSorts) :
    ∀ i j (hi : i < allSorts.size) (hj : j < allSorts.size),
      rawSortPack in0 cert nSorts i = rawSortPack in0 cert nSorts j →
      ((rawSortPack in0 cert nSorts i >>> 32) = 4#64 → i = j) →
      allSorts[i]'hi = allSorts[j]'hj := by
  intro i j hi hj heq harr
  rw [hpsS] at heq harr
  exact extSortsMatchP_eq_of_matchExact hM hi hj ⟨heq, harr⟩

private theorem lift_certSortsMatchP_of_post {mode : BitVec 64} {in0 cert : List UInt8}
    {nCSorts : Nat} {pSorts allSorts : Array SmtSort}
    (hpSortsSz : pSorts.size = (probHdrAt in0).toWire.nSorts.toNat)
    (hallSortsSz : allSorts.size = pSorts.size + nCSorts)
    (hpfxS : ArrayPrefix pSorts allSorts)
    (hpSortsM0 : ExtSortsMatchP in0 [] pSorts)
    (hpNoArr : modeAllowSubExt mode = false →
      ∀ s < pSorts.size,
        (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hcPost : ∀ k < nCSorts,
      let sr := sortRecAt cert (64 + 16 * k)
      let sp := (BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a
      ∃ hs : pSorts.size + k < allSorts.size,
        (((sp >>> 32) = 4#64 ∧ sr.kind = 4#32 ∧ modeAllowSubExt mode = true ∧
          ∃ (ha : sr.a.toNat < pSorts.size + k) (hb : sr.b.toNat < pSorts.size + k),
            allSorts[pSorts.size + k]'hs =
              .array (allSorts[sr.a.toNat]'(by omega)) (allSorts[sr.b.toNat]'(by omega))) ∨
         ((sp >>> 32) ≠ 4#64 ∧ phase1SortPack (allSorts[pSorts.size + k]'hs) = some sp))) :
    ExtSortsMatchP in0 cert allSorts ∧
    (modeAllowSubExt mode = false →
      ∀ s < allSorts.size,
        (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64) := by
  have hgetPfxS : ∀ idx (h : idx < pSorts.size),
      allSorts[idx]'(Nat.lt_of_lt_of_le h hpfxS.1) = pSorts[idx]'h := by
    intro idx h
    have h1 := hpfxS.2 idx h
    rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h hpfxS.1)] at h1
    exact Option.some.inj h1
  refine ⟨fun s hs => ?_, fun hsubF s hs => ?_⟩
  · by_cases hlt : s < pSorts.size
    · have hltH : s < (probHdrAt in0).toWire.nSorts.toNat := by omega
      have hsrEq : rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat s =
          rawSortRec in0 [] (probHdrAt in0).toWire.nSorts.toNat s := by
        unfold rawSortRec; simp [hltH]
      have hspEq := rawSortPack_cert_irrel (cert := cert) hltH
      rcases hpSortsM0 s hlt with ⟨h4, hk4, ha, hb, hsArr⟩ | ⟨hne4, hpk⟩
      · have haC : (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat s).a.toNat < s := by
          rwa [hsrEq]
        have hbC : (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat s).b.toNat < s := by
          rwa [hsrEq]
        refine Or.inl ⟨by rwa [hspEq], by rwa [hsrEq], haC, hbC, ?_⟩
        have haP0 : (rawSortRec in0 [] (probHdrAt in0).toWire.nSorts.toNat s).a.toNat <
            pSorts.size := Nat.lt_trans ha hlt
        have hbP0 : (rawSortRec in0 [] (probHdrAt in0).toWire.nSorts.toNat s).b.toNat <
            pSorts.size := Nat.lt_trans hb hlt
        rw [hgetPfxS s hlt, hsArr, ← hgetPfxS _ haP0, ← hgetPfxS _ hbP0]
        congr 1 <;> (congr 1; rw [hsrEq])
      · rw [hgetPfxS s hlt]
        exact Or.inr ⟨fun h => hne4 (by rwa [← hspEq]), hpk.trans (congrArg some hspEq.symm)⟩
    · have hk : s - pSorts.size < nCSorts := by omega
      have hnotLt : ¬ s < (probHdrAt in0).toWire.nSorts.toNat := by omega
      have hsrEq : rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat s =
          sortRecAt cert (64 + 16 * (s - pSorts.size)) := by
        unfold rawSortRec; simp [hnotLt, hpSortsSz]
      have hspEq : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s =
          ((BitVec.setWidth 64 (sortRecAt cert (64 + 16 * (s - pSorts.size))).kind <<< 32) |||
            BitVec.setWidth 64 (sortRecAt cert (64 + 16 * (s - pSorts.size))).a) := by
        unfold rawSortPack; dsimp only; rw [hsrEq]
      rcases hcPost (s - pSorts.size) hk with ⟨_, hinfo⟩
      have hsIdx : pSorts.size + (s - pSorts.size) = s := by omega
      have hsOut : allSorts[s]'hs = allSorts[pSorts.size + (s - pSorts.size)]'(by omega) := by
        congr 1; exact hsIdx.symm
      rcases hinfo with ⟨h4, hk4, _, ha, hb, hsArr⟩ | ⟨hne4, hpk⟩
      · refine Or.inl ⟨by rwa [hspEq], by rwa [hsrEq],
          by rw [hsrEq]; omega, by rw [hsrEq]; omega, ?_⟩
        rw [hsOut, hsArr]; congr 1 <;> (congr 1; rw [hsrEq])
      · rw [hsOut]; exact Or.inr ⟨by rwa [hspEq], by rwa [hspEq]⟩
  · by_cases hlt : s < pSorts.size
    · have hltH : s < (probHdrAt in0).toWire.nSorts.toNat := by omega
      rw [rawSortPack_cert_irrel (cert := cert) hltH]
      exact hpNoArr hsubF s hlt
    · have hk : s - pSorts.size < nCSorts := by omega
      have hnotLt : ¬ s < (probHdrAt in0).toWire.nSorts.toNat := by omega
      have hspEq : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s =
          ((BitVec.setWidth 64 (sortRecAt cert (64 + 16 * (s - pSorts.size))).kind <<< 32) |||
            BitVec.setWidth 64 (sortRecAt cert (64 + 16 * (s - pSorts.size))).a) := by
        unfold rawSortPack rawSortRec; simp [hnotLt, hpSortsSz]
      rw [hspEq]
      rcases hcPost (s - pSorts.size) hk with ⟨_, ⟨_, _, hsubT, _⟩ | ⟨hne4, _⟩⟩
      · rw [hsubF] at hsubT; exact absurd hsubT Bool.false_ne_true
      · exact hne4

/-! ## 2. Public Combined `PROB ‖ CERT` Mode Soundness Bridges -/

/-- Mode-parameterized combined `PROB ‖ CERT` soundness bridge (`<= std3`):
`RawCertTablesValidMode mode in0 cert` implies `Wire.splitIn0`, `Wire.decodeCert`,
`rom = []` when `modeRequireNoRom`, `Wire.DtDeclsWf` when `modeAllowDtQuant`,
`validateDagTablesMode? (ModeWf mode) ⟨p, c⟩ = some (allSorts, allSyms, allNodes)`, and
`({ prob := p, cert := c } : DagView).StrictBinders`. -/
public theorem certTablesValidMode_bridge {mode : BitVec 64} {in0 cert : List UInt8}
    (hv : RawCertTablesValidMode mode in0 cert) :
    ∃ (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo),
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      (modeRequireNoRom mode = true → rom = []) ∧
      (modeAllowDtQuant mode = true →
        Wire.DtDeclsWf p ∧
        ∀ i j (hi : i < allSorts.size) (hj : j < allSorts.size),
          rawSortPack in0 cert p.sorts.size i = rawSortPack in0 cert p.sorts.size j →
          ((rawSortPack in0 cert p.sorts.size i >>> 32) = 4#64 → i = j) →
          allSorts[i]'hi = allSorts[j]'hj) ∧
      validateDagTablesMode? (ModeWf mode) ⟨p, c⟩ = some (allSorts, allSyms, allNodes) ∧
      ({ prob := p, cert := c } : DagView).StrictBinders := by
  by_cases hm0 : mode = 0#64
  · subst hm0; unfold RawCertTablesValidMode at hv; simp only [↓reduceIte] at hv
    rcases certTablesValid_bridge hv with
      ⟨p, rom, c, allSorts, allSyms, allNodes, hsp, hdc, _, hvt, hsb, _, _, _⟩
    exact ⟨p, rom, c, allSorts, allSyms, allNodes, hsp, hdc,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      by dsimp only [ModeWf, validateDagTablesMode?]; exact hvt, hsb⟩
  · have hvCopy := hv
    unfold RawCertTablesValidMode at hv; simp only [hm0, ↓reduceIte] at hv
    rcases hv with ⟨hpv, hcf, _, _, _, hSortsX, hSymsX, hNodesX⟩
    rcases probValidMode_bridge hpv with ⟨p, rom, hsp, hnoRom, hdtWf, hvpSome⟩
    rcases probTablesMode_of_raw hm0 hpv with
      ⟨p', rom', pSorts, pSyms, pNodes, hsp', hpHdr, hpWf, _, hwSymP, _, _, _,
        hpSortsRes, hpSymsRes, hpNodesRes, hpSortsSz, hpSymsSz, hpNodesSz,
        hpSortsM0, hpNoArr, hpSymsM0, hpNodesM0⟩
    rw [hsp] at hsp'; cases Option.some.inj hsp'
    rcases certWireRecs_of_rawMode hm0 hvCopy with
      ⟨c, hdc, hcHdr, hcWf, hwSortX, hwSymX, hwNodeX, hwPoolX, hwLitX⟩
    have hpWfB : p.wellFramedB = true := hpWf
    have hcWfB : c.wellFramedB = true := hcWf
    have hpSizes : p.sorts.size = (probHdrAt in0).toWire.nSorts.toNat ∧
        p.syms.size = (probHdrAt in0).toWire.nSyms.toNat ∧
        p.nodes.size = (probHdrAt in0).toWire.nNodes.toNat := by
      have h := hpWfB; unfold Prob.wellFramedB at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [← hpHdr]
      exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩
    have hcSizes : c.sortsX.size = (certHdrAt cert).toWire.nSortsX.toNat ∧
        c.symsX.size = (certHdrAt cert).toWire.nSymsX.toNat ∧
        c.nodesX.size = (certHdrAt cert).toWire.nNodesX.toNat ∧
        c.poolX.size = (certHdrAt cert).toWire.nPoolX.toNat ∧
        c.litsX.size = (certHdrAt cert).toWire.nLitX.toNat := by
      have h := hcWfB; unfold Cert.wellFramedB at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [← hcHdr]
      exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
        h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩
    rcases hpSizes with ⟨hpsS, hpsSy, hpsN⟩
    rcases hcSizes with ⟨hcsS, hcsSy, hcsN, hcsP, hcsL⟩
    unfold RawProbValidMode at hpv; simp only [hm0, ↓reduceIte] at hpv
    rcases hpv with ⟨hpfm, _, _, _, hNodesP, _, _⟩
    have hpb := probLayout_bounds hpfm.1; dsimp only at hpb
    have hcb := certLayout_bounds hcf; dsimp only at hcb
    -- 1. Extend `pSorts` -> `allSorts` across `c.sortsX`
    rcases resolveSortTableMode?_of_raw_buf (mode := mode) (bs := cert) (sortOff := 64)
      (baseOff := pSorts.size) c.sortsX.toList pSorts rfl (fun k hk => by
        have hk' : k < c.sortsX.size := by simpa using hk
        have hok := hSortsX k (by omega); rw [hcb.1, ← hpSortsSz] at hok
        simpa [Array.getElem_toList hk'] using And.intro (hwSortX k hk') hok) with
      ⟨allSorts, hallSortsRes, hallSortsSz, hpfxS, hcSortsPost⟩
    simp only [Array.length_toList] at hallSortsSz hcSortsPost
    rcases lift_certSortsMatchP_of_post hpSortsSz hallSortsSz hpfxS hpSortsM0 hpNoArr hcSortsPost
      with ⟨hallSortsM, hallNoArr⟩
    -- 2. Lift `pSyms` and `pNodes` across `cert` and extend `pSyms` -> `allSyms`
    rcases lift_prob_ext_to_cert cert hm0 hNodesP hpSymsSz hpNodesSz hpfxS hpSymsM0 hpNodesM0
      with ⟨hpSymsC, hpNodesC⟩
    rcases resolveSymTableMode?_of_raw_buf (mode := mode) (in0 := in0) (cert := cert)
      (poolBs := cert) (poolOff := (certHdrAt cert).toWire.layout.poolXOff)
      hcb.2.2.2.2.1 (fun i hi => by rw [hwPoolX i hi, hcHdr])
      c.symsX.toList pSyms hpSymsC
      (fun k hk => by
        have hk' : k < c.symsX.size := by simpa using hk
        simp only [Array.getElem_toList hk']
        have hnotLt : ¬ pSyms.size + k < (probHdrAt in0).toWire.nSyms.toNat := by omega
        have hsl : rawSymPoolSlice in0 cert (pSyms.size + k) =
            (cert, (certHdrAt cert).toWire.layout.poolXOff) := by
          unfold rawSymPoolSlice; simp [hnotLt]
        have hyrC : rawSymRec in0 cert (pSyms.size + k) =
            symRecAt cert ((certHdrAt cert).toWire.layout.symXOff + 16 * k) := by
          unfold rawSymRec; simp only [hnotLt, ↓reduceIte, hcb.2.1]
          exact congrArg (symRecAt cert) (by omega)
        have hw : (rawSymRec in0 cert (pSyms.size + k)).toWire? = some c.symsX[k] := by
          rw [hyrC, ← hcHdr]; exact hwSymX k hk'
        have hok := hSymsX k (by omega)
        rw [← hyrC, show (probHdrAt in0).toWire.nSyms.toNat + k = pSyms.size + k by omega,
          ← hcsP, show (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat =
            allSorts.size by omega] at hok
        exact ⟨hsl, hw, hok⟩) with ⟨allSyms, hallSymsRes, hallSymsSz, hallSymsM⟩
    simp only [Array.length_toList] at hallSymsSz
    -- 3. Extend `pNodes` -> `allNodes` across `c.nodesX`
    have hallSymRecs : ∀ y (hy : y < (p.syms ++ c.symsX).size),
        (rawSymRec in0 cert y).toWire? = some ((p.syms ++ c.symsX)[y]'hy) := by
      intro y hy
      rw [Array.size_append] at hy
      by_cases hlt : y < p.syms.size
      · have hyH : y < (probHdrAt in0).toWire.nSyms.toNat := by omega
        have hyrS : rawSymRec in0 cert y =
            symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * y) := by
          unfold rawSymRec; simp only [hyH, ↓reduceIte, hpb.2.1]
          exact congrArg (symRecAt in0) (by omega)
        rw [Array.getElem_append_left hlt, hyrS, ← hpHdr]
        exact hwSymP y hlt
      · have hnotH : ¬ y < (probHdrAt in0).toWire.nSyms.toNat := by omega
        have hltX : y - p.syms.size < c.symsX.size := by omega
        have hyrC : rawSymRec in0 cert y =
            symRecAt cert ((certHdrAt cert).toWire.layout.symXOff + 16 * (y - p.syms.size)) := by
          unfold rawSymRec; simp only [hnotH, ↓reduceIte, hcb.2.1]
          exact congrArg (symRecAt cert) (by omega)
        rw [Array.getElem_append_right (Nat.le_of_not_lt hlt), hyrC, ← hcHdr]
        exact hwSymX (y - p.syms.size) hltX
    rcases validateNodeTableMode?_of_raw_buf (mode := mode) (isCert := true) (in0 := in0)
      (cert := cert) (localPool := c.poolX) (localLits := c.litsX) (sorts := allSorts)
      (syms := allSyms) (symRecs := p.syms ++ c.symsX) hm0
      (by simp [rawSortBound, hallSortsSz, hpSortsSz, hcsS])
      (by simp [rawSymBound, hallSymsSz, hpSymsSz, hcsSy])
      (by simp [rawSymBound, Array.size_append, hpsSy, hcsSy])
      hallSymRecs hallSortsM hallNoArr hallSymsM
      (by simp [rawLocalPoolLit, hcsP])
      (by simp [rawLocalPoolLit, hcsL])
      (fun i hi => by simp only [rawLocalPoolLit, ↓reduceIte]; rw [hwPoolX i hi, hcHdr])
      (fun i hi => by simp only [rawLocalPoolLit, ↓reduceIte]; rw [hwLitX i hi, hcHdr])
      c.nodesX.toList pNodes hpNodesC
      (by intro k _; simp; omega)
      (fun k hk => by
        have hk' : k < c.nodesX.size := by simpa using hk
        simp only [Array.getElem_toList hk']
        have hnotH : ¬ pNodes.size + k < (probHdrAt in0).toWire.nNodes.toNat := by omega
        have hnrC : rawNodeRec in0 cert (pNodes.size + k) =
            nodeRecAt cert ((certHdrAt cert).toWire.layout.nodeXOff + 16 * k) := by
          unfold rawNodeRec; simp only [hnotH, ↓reduceIte, hcb.2.2.1]
          exact congrArg (nodeRecAt cert) (by omega)
        have hw : (rawNodeRec in0 cert (pNodes.size + k)).toWire? = some c.nodesX[k] := by
          rw [hnrC, ← hcHdr]; exact hwNodeX k hk'
        have hok := hNodesX k (by omega)
        simp only [↓reduceIte,
          show (probHdrAt in0).toWire.nNodes.toNat + k = pNodes.size + k by omega] at hok
        exact ⟨hw, hok⟩) with ⟨allNodes, hallNodesRes, _, _⟩
    -- 4. Match `(pSorts, pSyms, pNodes)` with `validateProbTablesMode? (ModeWf mode) p`
    rcases Option.isSome_iff_exists.mp hvpSome with ⟨⟨pS0, pSy0, pN0⟩, hvpEq⟩
    have hpTriEq : (pS0, pSy0, pN0) = (pSorts, pSyms, pNodes) := by
      cases hwf : ModeWf mode
      · rw [hwf] at hvpEq hpSortsRes hpSymsRes hpNodesRes
        unfold validateProbTablesMode? validateProbTables? at hvpEq
        simp only [resolveSortTableMode?, resolveSymTableMode?,
          validateNodeTableMode?] at hpSortsRes hpSymsRes hpNodesRes
        by_cases hbad : (!p.wellFramedB || p.header.nDt != 0) = true
        · simp [hbad] at hvpEq
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind,
            hpSortsRes, hpSymsRes, hpNodesRes] at hvpEq
          by_cases hab : (allBoolNodeIdsB pNodes p.asserts.toList &&
              allBoolNodeIdsB pNodes p.lemmas.toList) = true
          · simp only [hab, ↓reduceIte, Option.some.injEq] at hvpEq
            exact hvpEq.symm
          · simp [hab] at hvpEq
      · rw [hwf] at hvpEq hpSortsRes hpSymsRes hpNodesRes
        unfold validateProbTablesMode? at hvpEq
        simp only [hpWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind,
          hpSortsRes, hpSymsRes] at hvpEq
        by_cases hdtB : dtDeclsWfWithTablesB pSorts pSyms p.dt = true
        · simp only [hdtB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpNodesRes] at hvpEq
          by_cases hab : (allBoolNodeIdsB pNodes p.asserts.toList &&
              allBoolNodeIdsB pNodes p.lemmas.toList) = true
          · simp only [hab, ↓reduceIte, Option.some.injEq] at hvpEq
            exact hvpEq.symm
          · simp [hab] at hvpEq
        · simp [hdtB] at hvpEq
    have hpS0Eq : pS0 = pSorts := congrArg Prod.fst hpTriEq
    have hpSy0Eq : pSy0 = pSyms := congrArg (Prod.fst ∘ Prod.snd) hpTriEq
    have hpN0Eq : pN0 = pNodes := congrArg (Prod.snd ∘ Prod.snd) hpTriEq
    subst hpS0Eq hpSy0Eq hpN0Eq
    have hvtDag : validateDagTablesMode? (ModeWf mode) ⟨p, c⟩ =
        some (allSorts, allSyms, allNodes) := by
      cases hwf : ModeWf mode
      · rw [hwf] at hvpEq hallSortsRes hallSymsRes hallNodesRes
        unfold validateDagTablesMode? DagView.validateTables?
        simp only [validateProbTablesMode?] at hvpEq
        simp only [resolveSortTableMode?, resolveSymTableMode?,
          validateNodeTableMode?] at hallSortsRes hallSymsRes hallNodesRes
        simp [hcWfB, hvpEq, hallSortsRes, hallSymsRes, hallNodesRes]
      · rw [hwf] at hvpEq hallSortsRes hallSymsRes hallNodesRes
        unfold validateDagTablesMode?
        simp [hcWfB, hvpEq, hallSortsRes, hallSymsRes, hallNodesRes]
    -- 5. `StrictBinders` across `p.nodes` and `c.nodesX`
    have hsb : ({ prob := p, cert := c } : DagView).StrictBinders := by
      unfold DagView.StrictBinders DagView.strictBindersB
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun r hmem => ?_, fun r hmem => ?_⟩
      · rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
        have hkP : k < p.nodes.size := by simpa using hk
        have hkH : k < (probHdrAt in0).toWire.nNodes.toNat := by omega
        have hw := rawNodeRec_toWire?_of_decode hsp hdc (tid := k) (by omega)
        simp only [DagView.nodeRec?, hkP, ↓reduceDIte] at hw
        exact strictVarRefB_of_rawOneNodeOkMode (isCert := false) hm0 hsp hdc hpsSy hcsSy
          (rawNodeRec_cert_irrel hkH)
          (fun y hy => by
            simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at hy
            unfold rawSymRec; simp [hy])
          (by simpa using hw) (by simpa using hNodesP k hkH)
      · rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
        have hkC : k < c.nodesX.size := by simpa using hk
        have hw := rawNodeRec_toWire?_of_decode hsp hdc (tid := p.nodes.size + k) (by omega)
        have hnotP : ¬ p.nodes.size + k < p.nodes.size := by omega
        have hsub : p.nodes.size + k - p.nodes.size = k := by omega
        simp only [DagView.nodeRec?, hnotP, hsub, hkC, ↓reduceDIte] at hw
        have hok := hNodesX k (by omega)
        simp only [↓reduceIte, ← hpsN] at hok
        exact strictVarRefB_of_rawOneNodeOkMode (isCert := true) hm0 hsp hdc hpsSy hcsSy
          rfl (fun _ _ => rfl) (by simpa using hw) hok
    exact ⟨p, rom, c, allSorts, allSyms, allNodes, hsp, hdc, hnoRom,
      fun hdt => ⟨hdtWf hdt, sortPack_inj_of_extSortsMatch hpsS hallSortsM⟩,
      hvtDag, hsb⟩

/-- Construct `RawDagCtx (ModeWf mode)` directly from `RawDagFramed true` and
`RawCertTablesValidMode mode in0 cert` (`<= std3`). -/
public theorem rawDagCtx_of_rawCertTablesValidMode {mode in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hv : RawCertTablesValidMode mode in0 cert)
    (hsp : splitIn0 in0 = some (p, rom))
    (hdc : decodeCert cert = some c) :
    ∃ allSorts allSyms allNodes,
      RawDagCtx (ModeWf mode) in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes := by
  rcases certTablesValidMode_bridge hv with
    ⟨p', rom', c', allSorts, allSyms, allNodes, hsp', hdc', _, hdtWf, hvt, hsb⟩
  rw [hsp] at hsp'; cases Option.some.inj hsp'
  rw [hdc] at hdc'; cases Option.some.inj hdc'
  refine ⟨allSorts, allSyms, allNodes, hdag, hsp, hdc, hvt, hsb, fun hwfF => hdtWf ?_⟩
  unfold ModeWf at hwfF
  unfold modeAllowDtQuant
  by_cases hb : ((mode &&& 2#64) != 0#64) = true
  · exact hb
  · simp [hb] at hwfF

#assert_std3 certTablesValidMode_bridge
#assert_std3 rawDagCtx_of_rawCertTablesValidMode

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
