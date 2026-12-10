/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingBridge
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeOps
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

/-! ## 1. Record Wire-Conversion & `decodeCert` Bridge -/

private theorem CpcSortRec.toWire?_of_rawOneSortOkMode {mode : BitVec 64} {sr : CpcSortRec}
    {gid : Nat} (h : RawOneSortOkMode mode sr gid) :
    ∃ r : SortRec,
      sr.toWire? = some r ∧
      r.self.toNat = gid ∧
      ((r.b = 0 ∧
        ((r.kind = .bool ∧ r.a = 0 ∧ sr.kind = 0#32 ∧ sr.a = 0#32) ∨
         (r.kind = .int ∧ r.a = 0 ∧ sr.kind = 1#32 ∧ sr.a = 0#32) ∨
         (r.kind = .real ∧ r.a = 0 ∧ sr.kind = 2#32 ∧ sr.a = 0#32) ∨
         (r.kind = .bv ∧ r.a = UInt32.ofBitVec sr.a ∧
           1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth ∧ sr.kind = 3#32) ∨
         (r.kind = .usort ∧ r.a = UInt32.ofBitVec sr.a ∧ sr.kind = 5#32) ∨
         (r.kind = .dt ∧ r.a = UInt32.ofBitVec sr.a ∧ sr.kind = 9#32 ∧
           modeAllowDtQuant mode = true))) ∨
       (modeAllowSubExt mode = true ∧ r.kind = .array ∧
         r.a = UInt32.ofBitVec sr.a ∧ r.b = UInt32.ofBitVec sr.b ∧
         sr.kind = 4#32 ∧ sr.a.toNat < gid ∧ sr.b.toNat < gid)) := by
  have hnorm : sr.self_id.toNat = gid ∧
      ((sr.b = 0#32 ∧
        ((sr.kind = 0#32 ∧ sr.a = 0#32) ∨
         (sr.kind = 1#32 ∧ sr.a = 0#32) ∨
         (sr.kind = 2#32 ∧ modeAllowReal mode = true ∧ sr.a = 0#32) ∨
         (sr.kind = 3#32 ∧ 1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth) ∨
         sr.kind = 5#32 ∨
         (sr.kind = 9#32 ∧ modeAllowDtQuant mode = true))) ∨
       (modeAllowSubExt mode = true ∧ sr.kind = 4#32 ∧ sr.a.toNat < gid ∧ sr.b.toNat < gid)) := by
    unfold RawOneSortOkMode at h
    cases hsub : modeAllowSubExt mode
    · rw [hsub] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨h.1, Or.inl h.2⟩
    · rw [hsub] at h; simp only [↓reduceIte] at h
      rcases h with ⟨hs, h1 | ⟨hk4, ha, hb⟩⟩
      · exact ⟨hs, Or.inl h1⟩
      · exact ⟨hs, Or.inr ⟨rfl, hk4, ha, hb⟩⟩
  rcases hnorm with ⟨hself, ⟨hb0, hkind⟩ | ⟨hsub, hk4, haLt, hbLt⟩⟩
  · have hbU : UInt32.ofBitVec sr.b = 0 := by rw [hb0]; rfl
    have hselfU : (UInt32.ofBitVec sr.self_id).toNat = gid := hself
    rcases hkind with ⟨hk, ha⟩ | ⟨hk, ha⟩ | ⟨hk, _, ha⟩ | ⟨hk, hw1, hwM⟩ | hk | ⟨hk, hdt⟩
    · refine ⟨⟨UInt32.ofBitVec sr.self_id, .bool, 0, 0⟩, ?_, hselfU,
        Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, hk, ha⟩⟩⟩
      unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, ha, hbU]; rfl
    · refine ⟨⟨UInt32.ofBitVec sr.self_id, .int, 0, 0⟩, ?_, hselfU,
        Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, hk, ha⟩)⟩⟩
      unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, ha, hbU]; rfl
    · refine ⟨⟨UInt32.ofBitVec sr.self_id, .real, 0, 0⟩, ?_, hselfU,
        Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hk, ha⟩))⟩⟩
      unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, ha, hbU]; rfl
    · refine ⟨⟨UInt32.ofBitVec sr.self_id, .bv, UInt32.ofBitVec sr.a, 0⟩, ?_, hselfU,
        Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hw1, hwM, hk⟩)))⟩⟩
      unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, hbU]; rfl
    · refine ⟨⟨UInt32.ofBitVec sr.self_id, .usort, UInt32.ofBitVec sr.a, 0⟩, ?_, hselfU,
        Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hk⟩))))⟩⟩
      unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, hbU]; rfl
    · refine ⟨⟨UInt32.ofBitVec sr.self_id, .dt, UInt32.ofBitVec sr.a, 0⟩, ?_, hselfU,
        Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hk, hdt⟩))))⟩⟩
      unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk, hbU]; rfl
  · refine ⟨⟨UInt32.ofBitVec sr.self_id, .array, UInt32.ofBitVec sr.a, UInt32.ofBitVec sr.b⟩,
      ?_, hself, Or.inr ⟨hsub, rfl, rfl, rfl, hk4, haLt, hbLt⟩⟩
    unfold CpcSortRec.toWire? SortRec.ofRaw?; rw [hk4]; rfl

private theorem u32_toUInt8_of_and255 {w : BitVec 32} {k : Nat} (hk : k < 256)
    (h : (w &&& 0xFF#32) = BitVec.ofNat 32 k) :
    (UInt32.ofBitVec w).toUInt8 = UInt8.ofNat k := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))] at h1
  change (BitVec.setWidth 8 w).toNat = (BitVec.ofNat 8 k).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact h1

private theorem CpcSymRec.toWire?_of_rawOneSymOkMode {mode : BitVec 64} {bs : List UInt8}
    {poolWordOff nPool sortBound gid : Nat} {yr : CpcSymRec}
    (h : RawOneSymOkMode mode bs poolWordOff nPool sortBound gid yr) :
    ∃ sk : SymKind,
      yr.toWire? =
        some ⟨UInt32.ofBitVec yr.self_id, sk,
              (UInt32.ofBitVec yr.kind_arity) >>> 8,
              UInt32.ofBitVec yr.ret_sort,
              UInt32.ofBitVec yr.arg_pool_off⟩ ∧
      ((sk = .funSym ∧ (yr.kind_arity &&& 0xFF#32) = 0#32) ∨
       (sk = .varSym ∧ (yr.kind_arity &&& 0xFF#32) = 1#32 ∧ (yr.kind_arity >>> 8) = 0#32) ∨
       (sk = .ctorSym ∧ (yr.kind_arity &&& 0xFF#32) = 2#32 ∧ modeAllowDtQuant mode = true) ∨
       (sk = .selSym ∧ (yr.kind_arity &&& 0xFF#32) = 3#32 ∧ modeAllowDtQuant mode = true)) := by
  rcases h.2.1 with hk0 | ⟨hk1, har0⟩ | ⟨hk2 | hk3, hdt⟩
  · have hu8 := u32_toUInt8_of_and255 (k := 0) (by decide) hk0
    exact ⟨.funSym, by unfold CpcSymRec.toWire? SymRec.ofRaw?; rw [hu8]; rfl, Or.inl ⟨rfl, hk0⟩⟩
  · have hu8 := u32_toUInt8_of_and255 (k := 1) (by decide) hk1
    exact ⟨.varSym, by unfold CpcSymRec.toWire? SymRec.ofRaw?; rw [hu8]; rfl,
      Or.inr (Or.inl ⟨rfl, hk1, har0⟩)⟩
  · have hu8 := u32_toUInt8_of_and255 (k := 2) (by decide) hk2
    exact ⟨.ctorSym, by unfold CpcSymRec.toWire? SymRec.ofRaw?; rw [hu8]; rfl,
      Or.inr (Or.inr (Or.inl ⟨rfl, hk2, hdt⟩))⟩
  · have hu8 := u32_toUInt8_of_and255 (k := 3) (by decide) hk3
    exact ⟨.selSym, by unfold CpcSymRec.toWire? SymRec.ofRaw?; rw [hu8]; rfl,
      Or.inr (Or.inr (Or.inr ⟨rfl, hk3, hdt⟩))⟩

public theorem decodeCert_of_rawCertTablesValidMode {mode : BitVec 64} {in0 cert : List UInt8}
    (hv : RawCertTablesValidMode mode in0 cert) :
    ∃ c : Cert, decodeCert cert = some c ∧ c.header = (certHdrAt cert).toWire ∧ c.WellFramed := by
  by_cases hm0 : mode = 0#64
  · subst hm0; unfold RawCertTablesValidMode at hv; simp only [↓reduceIte] at hv
    rcases decodeCert_of_rawCertTablesValid hv with ⟨c, h1, h2, h3, _⟩
    exact ⟨c, h1, h2, h3⟩
  · unfold RawCertTablesValidMode at hv; simp only [hm0, ↓reduceIte] at hv
    rcases hv with ⟨_, hcf, _, _, _, hSortsX, hSymsX, hNodesX⟩
    have hcb := certLayout_bounds hcf
    rcases decodeCert_of_rawCertFramed_recs hcf
      (fun i hi => by
        have hok := hSortsX i hi; rw [hcb.1] at hok
        rcases CpcSortRec.toWire?_of_rawOneSortOkMode hok with ⟨r, hr, _⟩; exact ⟨r, hr⟩)
      (fun i hi => by
        rcases CpcSymRec.toWire?_of_rawOneSymOkMode (hSymsX i hi) with ⟨_, hr, _⟩; exact ⟨_, hr⟩)
      (fun i hi => by
        have h1 := hNodesX i hi
        simp only [↓reduceIte] at h1
        unfold RawOneNodeOkMode at h1; simp only [hm0, ↓reduceIte] at h1
        have hnr : rawNodeRec in0 cert ((probHdrAt in0).toWire.nNodes.toNat + i) =
            nodeRecAt cert ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i) := by
          unfold rawNodeRec; dsimp only
          have hnotLt : ¬ (probHdrAt in0).toWire.nNodes.toNat + i <
              (probHdrAt in0).toWire.nNodes.toNat := by omega
          simp only [hnotLt, ↓reduceIte]; congr 1; omega
        have harLe6 : ((nodeRecAt cert
            ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i)).op_ar >>> 16).toNat ≤ 6 := by
          rw [← hnr]; exact h1.2.1
        rcases CpcNodeRec.toWire?_of_ar_le6 harLe6 with ⟨_, _, hr⟩
        exact ⟨_, hr⟩) with ⟨c, h1, h2, h3, _⟩
    exact ⟨c, h1, h2, h3⟩

/-! ## 2. Mode Sort/Sym Table Resolution & `DtTablesMatch` -/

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

private theorem ofNat64_eq_setWidth64 (x : BitVec 32) :
    BitVec.ofNat 64 x.toNat = BitVec.setWidth 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem modeWf_eq_full_of_allowDt {mode : BitVec 64}
    (h : modeAllowDtQuant mode = true) : ModeWf mode = .fullDtQuant := by
  unfold ModeWf; unfold modeAllowDtQuant at h; simp only [h, ↓reduceIte]

private theorem modeWf_eq_qf_of_not_allowDt {mode : BitVec 64}
    (h : modeAllowDtQuant mode = false) : ModeWf mode = .qfBasic := by
  unfold ModeWf; unfold modeAllowDtQuant at h
  simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem resolveSortRecMode?_of_raw {mode : BitVec 64} {acc : Array SmtSort}
    {sr : CpcSortRec} {r : SortRec}
    (hwire : sr.toWire? = some r) (hok : RawOneSortOkMode mode sr acc.size) :
    let sp := (BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a
    ∃ s : SmtSort,
      resolveSortRecMode? (ModeWf mode) acc r = some s ∧
      (((sp >>> 32) = 4#64 ∧ sr.kind = 4#32 ∧ modeAllowSubExt mode = true ∧
        ∃ (ha : sr.a.toNat < acc.size) (hb : sr.b.toNat < acc.size),
          s = .array (acc[sr.a.toNat]'ha) (acc[sr.b.toNat]'hb)) ∨
       ((sp >>> 32) ≠ 4#64 ∧ phase1SortPack s = some sp)) := by
  dsimp only
  have hhi (hkNe4 : sr.kind ≠ 4#32) :
      (((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a) >>> 32) ≠ 4#64 := by
    rw [bv64_pack_hi32]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans sr.kind.isLt (by decide))] at h1
    exact hkNe4 (BitVec.eq_of_toNat_eq h1)
  rcases CpcSortRec.toWire?_of_rawOneSortOkMode hok with
    ⟨r', hr', hself, ⟨hb0, hbr⟩ | ⟨hsub, hk, ha, hb, hk4, haLt, hbLt⟩⟩
  · rw [hwire] at hr'; cases Option.some.inj hr'
    have hselfB : (r.self.toNat != acc.size) = false := bne_eq_false_iff_eq.mpr hself
    have hdtCheck : ∀ wf : WfMode,
        (wf = .fullDtQuant ∨ r.kind ≠ .dt) →
        (∃ s, resolveSortRecMode? wf acc r = some s ∧
          (((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a) >>> 32) ≠ 4#64 ∧
          phase1SortPack s =
            some ((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a)) := by
      intro wf hokWf
      rcases hbr with ⟨hk, ha, hkS, haS⟩ | ⟨hk, ha, hkS, haS⟩ | ⟨hk, ha, hkS, haS⟩ |
        ⟨hk, ha, hw1, hwM, hkS⟩ | ⟨hk, ha, hkS⟩ | ⟨hk, ha, hkS, _⟩
      · refine ⟨.bool, ?_, hhi (by rw [hkS]; decide), by
          simp only [phase1SortPack, hkS, haS, BitVec.setWidth_zero, BitVec.or_zero]; rfl⟩
        cases wf <;> simp only [resolveSortRecMode?, resolveSortRec?, hselfB, hk, ha, hb0,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
      · refine ⟨.int, ?_, hhi (by rw [hkS]; decide), by
          simp only [phase1SortPack, hkS, haS, BitVec.setWidth_zero, BitVec.or_zero]; rfl⟩
        cases wf <;> simp only [resolveSortRecMode?, resolveSortRec?, hselfB, hk, ha, hb0,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
      · refine ⟨.real, ?_, hhi (by rw [hkS]; decide), by
          simp only [phase1SortPack, hkS, haS, BitVec.setWidth_zero, BitVec.or_zero]; rfl⟩
        cases wf <;> simp only [resolveSortRecMode?, resolveSortRec?, hselfB, hk, ha, hb0,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
      · refine ⟨.bv sr.a.toNat, ?_, hhi (by rw [hkS]; decide), ?_⟩
        · have hra : r.a.toNat = sr.a.toNat := by rw [ha]; rfl
          cases wf <;> simp only [resolveSortRecMode?, resolveSortRec?, hselfB, hk, hb0, hra,
            decide_eq_true hw1, decide_eq_true hwM, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.and_self]
        · simp only [phase1SortPack, hw1, hwM, and_self, ↓reduceIte, hkS, Option.some.injEq]
          rw [ofNat64_eq_setWidth64]; rfl
      · refine ⟨.usort sr.a.toNat, ?_, hhi (by rw [hkS]; decide), ?_⟩
        · have hra : r.a.toNat = sr.a.toNat := by rw [ha]; rfl
          cases wf <;> simp only [resolveSortRecMode?, resolveSortRec?, hselfB, hk, hb0, hra,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        · simp only [phase1SortPack, sr.a.isLt, ↓reduceIte, hkS, Option.some.injEq]
          rw [ofNat64_eq_setWidth64]; rfl
      · have hwfF : wf = .fullDtQuant := hokWf.resolve_right fun h => absurd hk h
        subst hwfF
        refine ⟨.dt sr.a.toNat, ?_, hhi (by rw [hkS]; decide), ?_⟩
        · have hra : r.a.toNat = sr.a.toNat := by rw [ha]; rfl
          simp only [resolveSortRecMode?, hselfB, hk, hb0, hra, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true]
        · simp only [phase1SortPack, sr.a.isLt, ↓reduceIte, hkS, Option.some.injEq]
          rw [ofNat64_eq_setWidth64]; rfl
    have hwfOk : ModeWf mode = .fullDtQuant ∨ r.kind ≠ .dt := by
      rcases hbr with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, _, _, hdt⟩
      · exact Or.inr (by rw [hk]; decide)
      · exact Or.inr (by rw [hk]; decide)
      · exact Or.inr (by rw [hk]; decide)
      · exact Or.inr (by rw [hk]; decide)
      · exact Or.inr (by rw [hk]; decide)
      · exact Or.inl (modeWf_eq_full_of_allowDt hdt)
    rcases hdtCheck (ModeWf mode) hwfOk with ⟨s, hs, hne4, hpk⟩
    exact ⟨s, hs, Or.inr ⟨hne4, hpk⟩⟩
  · rw [hwire] at hr'; cases Option.some.inj hr'
    have hselfB : (r.self.toNat != acc.size) = false := bne_eq_false_iff_eq.mpr hself
    have hra : r.a.toNat = sr.a.toNat := by rw [ha]; rfl
    have hrb : r.b.toNat = sr.b.toNat := by rw [hb]; rfl
    have hhi4 : (((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a) >>> 32) =
        4#64 := by
      rw [bv64_pack_hi32, hk4]; rfl
    refine ⟨.array (acc[sr.a.toNat]'haLt) (acc[sr.b.toNat]'hbLt), ?_,
      Or.inl ⟨hhi4, hk4, hsub, haLt, hbLt, rfl⟩⟩
    cases (ModeWf mode) <;> (
      unfold resolveSortRecMode? resolveSortRec?
      simp only [hselfB, hk, Bool.false_eq_true, ↓reduceIte]
      simp only [hra, hrb, haLt, hbLt, ↓reduceDIte])

private theorem resolveSortTableMode?_of_raw {mode : BitVec 64} {in0 : List UInt8}
    {sortOff : Nat} (rs : List SortRec) (acc : Array SmtSort)
    (hrec : ∀ k (hk : k < rs.length),
      (sortRecAt in0 (sortOff + 16 * (acc.size + k))).toWire? = some (rs[k]'hk) ∧
      RawOneSortOkMode mode (sortRecAt in0 (sortOff + 16 * (acc.size + k))) (acc.size + k)) :
    ∃ out : Array SmtSort,
      resolveSortTableMode? (ModeWf mode) rs acc = some out ∧
      out.size = acc.size + rs.length ∧
      (∀ i (hi : i < acc.size), out[i]? = some (acc[i]'hi)) ∧
      (∀ k < rs.length,
        let sr := sortRecAt in0 (sortOff + 16 * (acc.size + k))
        let sp := (BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a
        ∃ (hs : acc.size + k < out.size),
          (((sp >>> 32) = 4#64 ∧ sr.kind = 4#32 ∧ modeAllowSubExt mode = true ∧
            ∃ (ha : sr.a.toNat < acc.size + k) (hb : sr.b.toNat < acc.size + k),
              out[acc.size + k]'hs =
                .array (out[sr.a.toNat]'(by omega)) (out[sr.b.toNat]'(by omega))) ∨
           ((sp >>> 32) ≠ 4#64 ∧ phase1SortPack (out[acc.size + k]'hs) = some sp))) := by
  induction rs generalizing acc with
  | nil =>
    refine ⟨acc, by cases (ModeWf mode) <;> rfl, by simp only [List.length_nil, Nat.add_zero],
      fun i hi => Array.getElem?_eq_getElem hi, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons r rest ih =>
    have h0 := hrec 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rcases resolveSortRecMode?_of_raw h0.1 h0.2 with ⟨s, hsRes, hsInfo⟩
    have hstep : ∀ wf : WfMode,
        resolveSortRecMode? wf acc r = some s →
        resolveSortTableMode? wf (r :: rest) acc = resolveSortTableMode? wf rest (acc.push s) := by
      intro wf h
      cases wf with
      | qfBasic =>
        change resolveSortRec? acc r = some s at h
        change (match resolveSortRec? acc r with
          | none => none | some s => resolveSortTable? rest (acc.push s)) = _
        rw [h]; simp only [resolveSortTableMode?]
      | fullDtQuant =>
        change (match resolveSortRecMode? .fullDtQuant acc r with
          | none => none | some s => resolveSortTableMode? .fullDtQuant rest (acc.push s)) = _
        rw [h]
    rcases ih (acc.push s) (fun k hk => by
      have hk' := hrec (k + 1) (Nat.succ_lt_succ hk)
      simp only [Array.size_push, List.getElem_cons_succ,
        show acc.size + 1 + k = acc.size + (k + 1) by omega] at hk' ⊢
      exact hk') with ⟨out, houtRes, houtSz, houtPre, houtNew⟩
    have houtEqAcc : ∀ i (hi : i < acc.size), out[i]'(by simp [Array.size_push] at houtSz; omega) =
        acc[i]'hi := by
      intro i hi
      have h1 := houtPre i (by simp only [Array.size_push]; omega)
      rw [Array.getElem?_eq_getElem (by simp [Array.size_push] at houtSz; omega),
        Array.getElem_push_lt hi] at h1
      exact Option.some.inj h1
    refine ⟨out, by rw [hstep _ hsRes]; exact houtRes,
      by simp only [Array.size_push, List.length_cons] at houtSz ⊢; omega,
      fun i hi => by
        have h1 := houtPre i (by simp only [Array.size_push]; omega)
        simpa only [Array.getElem_push_lt hi] using h1,
      fun k hk => ?_⟩
    cases k with
    | zero =>
      have hsLt : acc.size < out.size := by
        simp only [Array.size_push] at houtSz; omega
      have h1 := houtPre acc.size (by simp only [Array.size_push]; omega)
      simp only [Array.getElem_push_eq, Array.getElem?_eq_getElem hsLt] at h1
      have houtS : out[acc.size]'hsLt = s := Option.some.inj h1
      simp only [Nat.add_zero]
      refine ⟨hsLt, ?_⟩
      rcases hsInfo with ⟨h4, hk4, hsub, ha, hb, hsArr⟩ | ⟨hne4, hpk⟩
      · refine Or.inl ⟨h4, hk4, hsub, ha, hb, ?_⟩
        rw [houtS, hsArr, ← houtEqAcc _ ha, ← houtEqAcc _ hb]
      · rw [houtS]; exact Or.inr ⟨hne4, hpk⟩
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have h1 := houtNew k' hk'
      simp only [Array.size_push, show acc.size + 1 + k' = acc.size + (k' + 1) by omega] at h1 ⊢
      exact h1

private theorem resolvePoolSorts?_of_raw {poolBs : List UInt8} {poolWordOff : Nat}
    {localPool : Array UInt32} {sorts : Array SmtSort}
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes poolBs (poolWordOff + i)))
    (off cnt : Nat) (hbnd : off + cnt ≤ localPool.size)
    (hplt : RawPoolLt poolBs (poolWordOff + off) cnt sorts.size) :
    ∃ argSorts : List SmtSort,
      resolvePoolSorts? localPool sorts off cnt = some argSorts ∧
      argSorts.length = cnt ∧
      (∀ j < cnt,
        ∃ hs : u32AtBytes poolBs (poolWordOff + off + j) < sorts.size,
          argSorts[j]? = some (sorts[u32AtBytes poolBs (poolWordOff + off + j)]'hs)) := by
  induction cnt generalizing off with
  | zero => exact ⟨[], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ c ih =>
    have h0Lt : off < localPool.size := by omega
    have hsid0 : localPool[off].toNat = u32AtBytes poolBs (poolWordOff + off) := by
      rw [hpool off h0Lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have h0S : localPool[off].toNat < sorts.size := by
      rw [hsid0]
      have h0 := hplt 0 (Nat.zero_lt_succ _)
      rwa [Nat.add_zero] at h0
    rcases ih (off + 1) (by omega) (fun j hj => by
      have h := hplt (j + 1) (Nat.succ_lt_succ hj)
      rw [show poolWordOff + (off + 1) + j = poolWordOff + off + (j + 1) by omega]
      exact h) with ⟨rest, hrest, hlen, hget⟩
    refine ⟨sorts[localPool[off].toNat]'h0S :: rest, ?_,
      by simp only [List.length_cons, hlen], fun j hj => ?_⟩
    · unfold resolvePoolSorts?; simp only [h0Lt, ↓reduceDIte, h0S, hrest]
    · cases j with
      | zero =>
        have hs0 : u32AtBytes poolBs (poolWordOff + off + 0) < sorts.size := by
          rw [Nat.add_zero, ← hsid0]; exact h0S
        refine ⟨hs0, ?_⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq]
        congr 1
      | succ j' =>
        rcases hget j' (Nat.lt_of_succ_lt_succ hj) with ⟨hs, hgj⟩
        have hidx : poolWordOff + (off + 1) + j' = poolWordOff + off + (j' + 1) := by omega
        refine ⟨by rwa [← hidx], ?_⟩
        simp only [List.getElem?_cons_succ, hgj, Option.some.injEq]
        congr 1; exact congrArg (u32AtBytes poolBs) hidx

private def ExtSymsMatch (in0 : List UInt8) (sorts : Array SmtSort)
    (syms : Array (SymKind × FunSig)) : Prop :=
  let ph := (probHdrAt in0).toWire
  ∀ y (hy : y < syms.size),
    let yr := symRecAt in0 (ph.layout.symOff + 16 * y)
    let (sk, fsig) := syms[y]'hy
    ((yr.kind_arity &&& 0xFF#32) = 0#32 → sk = .funSym) ∧
    ((yr.kind_arity &&& 0xFF#32) = 1#32 → sk = .varSym) ∧
    ((yr.kind_arity &&& 0xFF#32) = 2#32 → sk = .ctorSym) ∧
    ((yr.kind_arity &&& 0xFF#32) = 3#32 → sk = .selSym) ∧
    (sk = .varSym → (yr.kind_arity &&& 0xFF#32) = 1#32) ∧
    fsig.args.length = (yr.kind_arity >>> 8).toNat ∧
    (∃ hrs : yr.ret_sort.toNat < sorts.size, fsig.ret = sorts[yr.ret_sort.toNat]'hrs) ∧
    (∀ j (hj : j < fsig.args.length),
      ∃ has : u32AtBytes in0 (ph.layout.poolOff / 4 + yr.arg_pool_off.toNat + j) < sorts.size,
        fsig.args[j]'hj =
          sorts[u32AtBytes in0 (ph.layout.poolOff / 4 + yr.arg_pool_off.toNat + j)]'has)

private theorem symKind_beq_iff (a b : SymKind) : (a == b) = true ↔ a = b :=
  ⟨symKind_beq_eq_true, fun h => by subst h; cases a <;> rfl⟩

private theorem resolveSymRecMode?_of_raw {mode : BitVec 64} {in0 : List UInt8}
    {localPool : Array UInt32} {sorts : Array SmtSort}
    {acc : Array (SymKind × FunSig)} {yr : CpcSymRec} {r : SymRec}
    (hpoolSz : localPool.size = (probHdrAt in0).toWire.nPool.toNat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + i)))
    (hsortsSz : sorts.size = (probHdrAt in0).toWire.nSorts.toNat)
    (hwire : yr.toWire? = some r)
    (hok : RawOneSymOkMode mode in0 ((probHdrAt in0).toWire.layout.poolOff / 4)
      (probHdrAt in0).toWire.nPool.toNat (probHdrAt in0).toWire.nSorts.toNat acc.size yr) :
    ∃ entry : SymKind × FunSig,
      resolveSymRecMode? (ModeWf mode) localPool sorts acc r = some entry ∧
      ((yr.kind_arity &&& 0xFF#32) = 0#32 → entry.1 = .funSym) ∧
      ((yr.kind_arity &&& 0xFF#32) = 1#32 → entry.1 = .varSym) ∧
      ((yr.kind_arity &&& 0xFF#32) = 2#32 → entry.1 = .ctorSym) ∧
      ((yr.kind_arity &&& 0xFF#32) = 3#32 → entry.1 = .selSym) ∧
      (entry.1 = .varSym → (yr.kind_arity &&& 0xFF#32) = 1#32) ∧
      entry.2.args.length = (yr.kind_arity >>> 8).toNat ∧
      (∃ hrs : yr.ret_sort.toNat < sorts.size, entry.2.ret = sorts[yr.ret_sort.toNat]'hrs) ∧
      (∀ j (hj : j < entry.2.args.length),
        ∃ has : u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
            yr.arg_pool_off.toNat + j) < sorts.size,
          entry.2.args[j]'hj = sorts[u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
            yr.arg_pool_off.toNat + j)]'has) := by
  rcases CpcSymRec.toWire?_of_rawOneSymOkMode hok with ⟨sk, hr', hskCases⟩
  rw [hwire] at hr'
  have hrEq : r = ⟨UInt32.ofBitVec yr.self_id, sk, (UInt32.ofBitVec yr.kind_arity) >>> 8,
      UInt32.ofBitVec yr.ret_sort, UInt32.ofBitVec yr.arg_pool_off⟩ := Option.some.inj hr'
  rcases hok with ⟨hself, _, hretLt, hpoolBnd, hplt⟩
  have hselfN : r.self.toNat = acc.size := by rw [hrEq]; exact hself
  have hselfB : (r.self.toNat != acc.size) = false := bne_eq_false_iff_eq.mpr hselfN
  have hkindEq : r.kind = sk := by rw [hrEq]
  have harEq : r.arity.toNat = (yr.kind_arity >>> 8).toNat := by rw [hrEq]; rfl
  have hretN : r.retSort.toNat = yr.ret_sort.toNat := by rw [hrEq]; rfl
  have hoffN : r.argPoolOff.toNat = yr.arg_pool_off.toNat := by rw [hrEq]; rfl
  have harValid : SymRec.arityValid r.arity = true := by
    unfold SymRec.arityValid
    have hlt : (yr.kind_arity >>> 8).toNat < 2 ^ 24 := by
      rw [BitVec.toNat_ushiftRight]; have := yr.kind_arity.isLt; omega
    exact decide_eq_true (show r.arity.toNat < (16777216 : UInt32).toNat by
      change r.arity.toNat < 16777216; omega)
  have hretLtS : r.retSort.toNat < sorts.size := by omega
  have hpoolBndL : r.argPoolOff.toNat + r.arity.toNat ≤ localPool.size := by omega
  rcases resolvePoolSorts?_of_raw hpool r.argPoolOff.toNat r.arity.toNat hpoolBndL
      (by rw [hoffN, harEq, hsortsSz]; exact hplt) with ⟨argSorts, hresPool, hargLen, hargGet⟩
  have hresEntry : resolveSymRecMode? (ModeWf mode) localPool sorts acc r =
      some (sk, { args := argSorts, ret := sorts[r.retSort.toNat]'hretLtS }) := by
    have hfunT : (SymKind.funSym == SymKind.funSym) = true := rfl
    have hfunV : (SymKind.funSym == SymKind.varSym) = false := rfl
    have hvarF : (SymKind.varSym == SymKind.funSym) = false := rfl
    have hvarT : (SymKind.varSym == SymKind.varSym) = true := rfl
    have hctV : (SymKind.ctorSym == SymKind.varSym) = false := rfl
    have hselV : (SymKind.selSym == SymKind.varSym) = false := rfl
    rcases hskCases with ⟨rfl, _⟩ | ⟨rfl, _, har0⟩ | ⟨rfl, _, hdt⟩ | ⟨rfl, _, hdt⟩
    · cases (ModeWf mode) <;>
        (unfold resolveSymRecMode?; try unfold resolveSymRec?
         simp only [hselfB, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, harValid, Bool.not_true,
           hkindEq, hfunT, hfunV, Bool.true_or, Bool.false_and, Bool.or_self, hretLtS, hpoolBndL,
           hresPool])
    · have harU0 : r.arity = 0 := by apply UInt32.toNat_inj.mp; rw [harEq, har0]; rfl
      have harEq0 : (r.arity == 0) = true := by rw [harU0]; rfl
      have harNe0 : (r.arity != 0) = false := by rw [harU0]; rfl
      cases (ModeWf mode) <;>
        (unfold resolveSymRecMode?; try unfold resolveSymRec?
         simp only [hselfB, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, harValid, Bool.not_true,
           hkindEq, hvarF, hvarT, harEq0, harNe0, Bool.and_self, Bool.and_false, Bool.false_or,
           Bool.or_self, hretLtS, hpoolBndL, hresPool])
    · have hwfF : ModeWf mode = .fullDtQuant := modeWf_eq_full_of_allowDt hdt
      rw [hwfF]; unfold resolveSymRecMode?
      simp only [hselfB, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, harValid, Bool.not_true,
        hkindEq, hctV, Bool.false_and, Bool.or_self, hretLtS, hpoolBndL, hresPool]
    · have hwfF : ModeWf mode = .fullDtQuant := modeWf_eq_full_of_allowDt hdt
      rw [hwfF]; unfold resolveSymRecMode?
      simp only [hselfB, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, harValid, Bool.not_true,
        hkindEq, hselV, Bool.false_and, Bool.or_self, hretLtS, hpoolBndL, hresPool]
  refine ⟨(sk, { args := argSorts, ret := sorts[r.retSort.toNat]'hretLtS }), hresEntry,
    ?_, ?_, ?_, ?_, ?_, by rw [hargLen, harEq],
    ⟨by omega, by dsimp only; congr 1⟩, fun j hj => ?_⟩
  · intro h0; rcases hskCases with ⟨rfl, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · rfl
    · rw [h0] at h; exact absurd h (by decide)
    · rw [h0] at h; exact absurd h (by decide)
    · rw [h0] at h; exact absurd h (by decide)
  · intro h1; rcases hskCases with ⟨_, h⟩ | ⟨rfl, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · rw [h1] at h; exact absurd h (by decide)
    · rfl
    · rw [h1] at h; exact absurd h (by decide)
    · rw [h1] at h; exact absurd h (by decide)
  · intro h2; rcases hskCases with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨rfl, _, _⟩ | ⟨_, h, _⟩
    · rw [h2] at h; exact absurd h (by decide)
    · rw [h2] at h; exact absurd h (by decide)
    · rfl
    · rw [h2] at h; exact absurd h (by decide)
  · intro h3; rcases hskCases with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨rfl, _, _⟩
    · rw [h3] at h; exact absurd h (by decide)
    · rw [h3] at h; exact absurd h (by decide)
    · rw [h3] at h; exact absurd h (by decide)
    · rfl
  · intro hvar; rcases hskCases with ⟨h, _⟩ | ⟨_, h1, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · cases hvar.symm.trans h
    · exact h1
    · cases hvar.symm.trans h
    · cases hvar.symm.trans h
  · have hjA : j < r.arity.toNat := by rw [← hargLen]; exact hj
    rcases hargGet j hjA with ⟨has, hgj⟩
    rw [List.getElem?_eq_getElem hj] at hgj
    have hgj' : argSorts[j]'hj =
        sorts[u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + r.argPoolOff.toNat +
          j)]'has :=
      Option.some.inj hgj
    refine ⟨by rwa [← hoffN], ?_⟩
    rw [hgj']; congr 1; exact congrArg (u32AtBytes in0) (by omega)

private theorem resolveSymTableMode?_of_raw {mode : BitVec 64} {in0 : List UInt8}
    {localPool : Array UInt32} {sorts : Array SmtSort}
    (hpoolSz : localPool.size = (probHdrAt in0).toWire.nPool.toNat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + i)))
    (hsortsSz : sorts.size = (probHdrAt in0).toWire.nSorts.toNat)
    (rs : List SymRec) (acc : Array (SymKind × FunSig))
    (hacc : ExtSymsMatch in0 sorts acc)
    (hrec : ∀ k (hk : k < rs.length),
      let yr := symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * (acc.size + k))
      yr.toWire? = some (rs[k]'hk) ∧
      RawOneSymOkMode mode in0 ((probHdrAt in0).toWire.layout.poolOff / 4)
        (probHdrAt in0).toWire.nPool.toNat (probHdrAt in0).toWire.nSorts.toNat (acc.size + k) yr) :
    ∃ out : Array (SymKind × FunSig),
      resolveSymTableMode? (ModeWf mode) localPool sorts rs acc = some out ∧
      out.size = acc.size + rs.length ∧
      ExtSymsMatch in0 sorts out := by
  induction rs generalizing acc with
  | nil => exact ⟨acc, by cases (ModeWf mode) <;> rfl,
      by simp only [List.length_nil, Nat.add_zero], hacc⟩
  | cons r rest ih =>
    have h0 := hrec 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rcases resolveSymRecMode?_of_raw hpoolSz hpool hsortsSz h0.1 h0.2 with
      ⟨entry, hres, hk0, hk1, hk2, hk3, hvar, hlen, hret, hargs⟩
    have hstep : ∀ wf : WfMode,
        resolveSymRecMode? wf localPool sorts acc r = some entry →
        resolveSymTableMode? wf localPool sorts (r :: rest) acc =
          resolveSymTableMode? wf localPool sorts rest (acc.push entry) := by
      intro wf h
      cases wf with
      | qfBasic =>
        change resolveSymRec? localPool sorts acc r = some entry at h
        change (match resolveSymRec? localPool sorts acc r with
          | none => none | some entry => resolveSymTable? localPool sorts rest (acc.push entry)) = _
        rw [h]; simp only [resolveSymTableMode?]
      | fullDtQuant =>
        change (match resolveSymRecMode? .fullDtQuant localPool sorts acc r with
          | none => none
          | some entry =>
            resolveSymTableMode? .fullDtQuant localPool sorts rest (acc.push entry)) = _
        rw [h]
    have hacc' : ExtSymsMatch in0 sorts (acc.push entry) := by
      intro y hy
      rw [Array.size_push] at hy
      by_cases hlt : y < acc.size
      · simp only [Array.getElem_push_lt hlt]; exact hacc y hlt
      · have heq : y = acc.size := by omega
        subst heq; simp only [Array.getElem_push_eq]
        exact ⟨hk0, hk1, hk2, hk3, hvar, hlen, hret, hargs⟩
    rcases ih (acc.push entry) hacc' (fun k hk => by
      have hk' := hrec (k + 1) (Nat.succ_lt_succ hk)
      simp only [Array.size_push, List.getElem_cons_succ,
        show acc.size + 1 + k = acc.size + (k + 1) by omega] at hk' ⊢
      exact hk') with ⟨out, houtRes, houtSz, houtM⟩
    exact ⟨out, by rw [hstep _ hres]; exact houtRes,
      by simp only [Array.size_push, List.length_cons] at houtSz ⊢; omega, houtM⟩

/-! ## 3. Mode Node-Table Helpers & Top-Level `probValidMode_bridge` -/

local macro "chk_op_typing" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    dsimp only [checkOpTypingB]
    simp only [List.isEmpty_nil, List.map_cons, List.map_nil, ↓reduceDIte, ↓reduceIte,
      beq_self_eq_true, Bool.and_self, Bool.and_true, Bool.true_and, $hs,*]))

private theorem splitInitLast?_snoc {α : Type} :
    ∀ (xs : List α) (y : α), xs ≠ [] → splitInitLast? (xs ++ [y]) = some (xs, y)
  | [], _, h => absurd rfl h
  | [x], y, _ => rfl
  | x :: x' :: rest, y, _ => by
    have ih := splitInitLast?_snoc (x' :: rest) y (List.cons_ne_nil _ _)
    simp only [List.cons_append]
    change (match splitInitLast? (x' :: (rest ++ [y])) with
      | some (init, last) => some (x :: init, last) | none => none) = _
    simp only [List.cons_append] at ih
    rw [ih]

private theorem symAppArgsMatchB_of_raw_ext {acc : Array ValidNodeInfo}
    (argIds : List Nat) (domSorts : List SmtSort) (hlen : argIds.length = domSorts.length)
    (hmatch : ∀ j (hj : j < argIds.length),
      ∃ hc : argIds[j]'hj < acc.size,
        acc[argIds[j]'hj].sort = domSorts[j]'(by omega)) :
    symAppArgsMatchB acc argIds domSorts = true := by
  induction argIds generalizing domSorts with
  | nil =>
    cases domSorts with
    | nil => rfl
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hlen; cases hlen
  | cons a rest ih =>
    cases domSorts with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; cases hlen
    | cons d ds =>
      rcases hmatch 0 (Nat.zero_lt_succ _) with ⟨hc0, hs0⟩
      simp only [List.getElem_cons_zero] at hc0 hs0
      unfold symAppArgsMatchB
      simp only [hc0, ↓reduceDIte, hs0, beq_self_eq_true, Bool.true_and]
      exact ih ds (Nat.succ.inj hlen) (fun j hj => hmatch (j + 1) (Nat.succ_lt_succ hj))

private theorem symRec_ofRaw?_retSort {yr : CpcSymRec} {r : SymRec} (h : yr.toWire? = some r) :
    r.retSort = UInt32.ofBitVec yr.ret_sort := by
  unfold CpcSymRec.toWire? SymRec.ofRaw? at h
  simp only [Bind.bind, Option.bind] at h
  cases hsk : SymKind.ofUInt8? (UInt32.ofBitVec yr.kind_arity).toUInt8 <;>
    simp only [hsk] at h <;> cases h; rfl

private theorem nodeOp_beq_dtTester_false {op : NodeOp} (h : op ≠ .dtTester) :
    (op == .dtTester) = false := by cases op <;> first | exact absurd rfl h | rfl

private theorem nodeOp_beq_dtUpdater_false {op : NodeOp} (h : op ≠ .dtUpdater) :
    (op == .dtUpdater) = false := by cases op <;> first | exact absurd rfl h | rfl

private theorem rawNodeNatLitCode_none {in0 : List UInt8} {idx : Nat} {nr : CpcNodeRec}
    (hnr : rawNodeRec in0 [] idx = nr)
    (hne : (nr.op_ar >>> 16) ≠ 4#32 ∨ (nr.op_ar &&& 0xFFFF#32) = 0x003E#32) :
    rawNodeNatLitCode in0 [] idx = 0xFFFFFFFFFFFFFFFF#64 := by
  unfold rawNodeNatLitCode; dsimp only; rw [hnr]
  rcases hne with hne4 | hop3e
  · simp only [bne_iff_ne.mpr hne4, Bool.true_or, ↓reduceIte]
  · simp only [hop3e, show (0x003E#32 != (0x0004#32 : BitVec 32)) = true from rfl,
      Bool.or_true, ↓reduceIte]

private theorem extNodesMatchP_push_nonLitVar {in0 : List UInt8} {sorts : Array SmtSort}
    {acc : Array ValidNodeInfo} {info : ValidNodeInfo}
    (hacc : ExtNodesMatchP in0 [] sorts acc)
    (hsid : (rawNodeRec in0 [] acc.size).sort_id.toNat < sorts.size)
    (hsort : info.sort = sorts[(rawNodeRec in0 [] acc.size).sort_id.toNat]'hsid)
    (hnotLit : rawNodeNatLitCode in0 [] acc.size = 0xFFFFFFFFFFFFFFFF#64)
    (hnotVar : ¬ RawIsVarSymNode in0 [] acc.size) :
    ExtNodesMatchP in0 [] sorts (acc.push info) :=
  extNodesMatchP_push hacc hsid hsort
    (fun hne => absurd hnotLit hne)
    (fun hlt => by rw [hnotLit] at hlt; exact absurd hlt (by decide))
    (fun h => absurd h hnotVar)

private theorem rawSortMatchExact_of_mode_prob {mode : BitVec 64} {in0 : List UInt8}
    {sorts : Array SmtSort} {sid1 sid2 : Nat}
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hsid1 : sid1 < sorts.size)
    (hm : RawSortMatchMode mode in0 [] (probHdrAt in0).toWire.nSorts.toNat sid1 sid2) :
    RawSortMatchExact in0 [] (probHdrAt in0).toWire.nSorts.toNat sid1 sid2 := by
  unfold RawSortMatchMode at hm
  cases hsub : modeAllowSubExt mode
  · rw [hsub] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact ⟨hm, fun h4 => absurd h4 (hnoArr hsub sid1 hsid1)⟩
  · rw [hsub] at hm; simp only [↓reduceIte] at hm; exact hm

private theorem validateNodeRecMode?_sym_of_raw {mode : BitVec 64} {in0 : List UInt8}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec} {nr : CpcNodeRec}
    (hsymOffEq : (probHdrAt in0).toWire.layout.symOff =
      64 + 16 * (probHdrAt in0).toWire.nSorts.toNat)
    (_hsortsSz : sorts.size = (probHdrAt in0).toWire.nSorts.toNat)
    (hsymsSz : syms.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hsymRecsSz : symRecs.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hsymRecs : ∀ y (hy : y < symRecs.size),
      (symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * y)).toWire? = some (symRecs[y]'hy))
    (hsorts : ExtSortsMatchP in0 [] sorts)
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hsyms : ExtSymsMatch in0 sorts syms)
    (hnodes : ExtNodesMatchP in0 [] sorts acc)
    (hpoolSz : localPool.size = (probHdrAt in0).toWire.nPool.toNat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + i)))
    (hnr : rawNodeRec in0 [] acc.size = nr)
    (hsortLt : r.sortId.toNat < sorts.size)
    (ha0Eq : r.a0 = UInt32.ofBitVec nr.a0) (ha1Eq : r.a1 = UInt32.ofBitVec nr.a1)
    (hsidEq : r.sortId = UInt32.ofBitVec nr.sort_id)
    (hopEq : r.op = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat)
    (har5Eq : (nr.op_ar >>> 16) = 5#32 → r.ar = .symRef)
    (har6Eq : (nr.op_ar >>> 16) = 6#32 → r.ar = .symApp)
    (har56 : (nr.op_ar >>> 16) = 5#32 ∨ (nr.op_ar >>> 16) = 6#32)
    (hsymOk : RawNodeSymOkMode mode false in0 [] acc.size) :
    ∃ info : ValidNodeInfo,
      validateNodeRecMode? (ModeWf mode) localPool localLits sorts syms symRecs acc r = some info ∧
      ExtNodesMatchP in0 [] sorts (acc.push info) := by
  have hsymRecEq : ∀ y < (probHdrAt in0).toWire.nSyms.toNat,
      rawSymRec in0 [] y = symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * y) := by
    intro y hy; unfold rawSymRec; simp only [hy, ↓reduceIte, hsymOffEq]; congr 1; omega
  have hsymPoolEq : ∀ y < (probHdrAt in0).toWire.nSyms.toNat,
      rawSymPoolSlice in0 [] y = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
    intro y hy; unfold rawSymPoolSlice; simp only [hy, ↓reduceIte]
  have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hsidN : r.sortId.toNat = nr.sort_id.toNat := by rw [hsidEq]; rfl
  have hsidSelfLt : (rawNodeRec in0 [] acc.size).sort_id.toNat < sorts.size := by
    rw [hnr, ← hsidN]; exact hsortLt
  have hselfSortEq : sorts[r.sortId.toNat]'hsortLt =
      sorts[(rawNodeRec in0 [] acc.size).sort_id.toNat]'hsidSelfLt := by
    congr 1; rw [hnr]; exact hsidN
  have hnotLitNat (hne4 : (nr.op_ar >>> 16) ≠ 4#32) :
      rawNodeNatLitCode in0 [] acc.size = 0xFFFFFFFFFFFFFFFF#64 :=
    rawNodeNatLitCode_none hnr (Or.inl hne4)
  dsimp only [RawNodeSymOkMode, rawSymBound, rawLocalPoolLit] at hsymOk
  simp only [Bool.false_eq_true, ↓reduceIte] at hsymOk
  rw [hnr] at hsymOk
  rcases hsymOk with
    ⟨har5, hop0, ha1_0, ha0Lt, harYr0, hvarSort, hretM⟩ |
    ⟨harNe5, hop1, ha1Ge2, ha01Le, hsymLt, hskOk, harYrEq, hretM, hplt, hargM⟩
  · have harEq5 : r.ar = .symRef := har5Eq har5
    have hrOp : r.op = 0x0000 := by rw [hopEq, hop0]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .symRef := by rw [hrOp]; rfl
    have hrA1 : r.a1 = 0 := by rw [ha1Eq, ha1_0]; rfl
    have hsymLt' : r.a0.toNat < syms.size := by omega
    have hyrR : symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * r.a0.toNat) =
        rawSymRec in0 [] nr.a0.toNat := by rw [ha0N, hsymRecEq nr.a0.toNat ha0Lt]
    have hsm := hsyms r.a0.toNat hsymLt'
    dsimp only at hsm
    rw [hyrR] at hsm
    rcases hsm with ⟨hk0, hk1, _, _, hvarInv, hargsLen, ⟨hrs, hretEq⟩, _⟩
    have hargsNil : (syms[r.a0.toNat]'hsymLt').2.args.isEmpty = true := by
      rw [List.isEmpty_iff_length_eq_zero, hargsLen, harYr0]; rfl
    have hretSortEq : (syms[r.a0.toNat]'hsymLt').2.ret = sorts[r.sortId.toNat]'hsortLt := by
      rw [hretEq]
      exact extSortsMatchP_eq_of_matchExact hsorts hrs hsortLt
        (by rw [hsidN]; exact rawSortMatchExact_of_mode_prob hnoArr hrs hretM)
    let vId? := if (syms[r.a0.toNat]'hsymLt').1 == .varSym then some r.a0.toNat else none
    have hvarSortOk :
        (if (syms[r.a0.toNat]'hsymLt').1 == .varSym then
          match symRecs[r.a0.toNat]? with | some sr => sr.retSort == r.sortId | none => false
        else true) = true := by
      by_cases hvs : (syms[r.a0.toNat]'hsymLt').1 = .varSym
      · have hvb : ((syms[r.a0.toNat]'hsymLt').1 == .varSym) = true := (symKind_beq_iff _ _).mpr hvs
        simp only [hvb, ↓reduceIte]
        have hyLtR : r.a0.toNat < symRecs.size := by omega
        rw [Array.getElem?_eq_getElem hyLtR]
        have hwr := hsymRecs r.a0.toNat hyLtR; rw [hyrR] at hwr
        have hretRec := symRec_ofRaw?_retSort hwr
        have hretEq' : (rawSymRec in0 [] nr.a0.toNat).ret_sort = nr.sort_id :=
          hvarSort (hvarInv hvs)
        dsimp only; rw [hretRec, hretEq', hsidEq]; exact beq_self_eq_true _
      · have hvb : ((syms[r.a0.toNat]'hsymLt').1 == .varSym) = false := by
          cases hb : ((syms[r.a0.toNat]'hsymLt').1 == .varSym)
          · rfl
          · exact absurd ((symKind_beq_iff _ _).mp hb) hvs
        simp only [hvb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt, varSymId? := vId? }, ?_,
      extNodesMatchP_push hnodes hsidSelfLt hselfSortEq
        (fun hne => absurd (hnotLitNat (by rw [har5]; decide)) hne)
        (fun hlt => by rw [hnotLitNat (by rw [har5]; decide)] at hlt; exact absurd hlt (by decide))
        (fun hvs => by
          rcases hvs with ⟨_, _, hka1⟩; rw [hnr] at hka1
          have hskV : (syms[r.a0.toNat]'hsymLt').1 = .varSym := hk1 hka1
          have hvb : ((syms[r.a0.toNat]'hsymLt').1 == .varSym) = true :=
            (symKind_beq_iff _ _).mpr hskV
          simp only [vId?, hvb, ↓reduceIte, Option.isSome_some])⟩
    have hopNeRef : (NodeOp.symRef != NodeOp.symRef) = false := by decide
    cases (ModeWf mode)
    · unfold validateNodeRecMode? validateNodeRec?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq5, hrA1, hopNeRef,
        bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hsymLt', hargsNil,
        hretSortEq, beq_self_eq_true, Bool.true_and, vId?]
    · unfold validateNodeRecMode?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq5, hrA1, hopNeRef,
        bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hsymLt', hargsNil,
        hretSortEq, beq_self_eq_true, Bool.and_true, vId?]
      exact ite_eq_left_iff.mpr fun h => absurd hvarSortOk h
  · have harEq6 : r.ar = .symApp := har56.resolve_left harNe5 |> har6Eq
    have hrOp : r.op = 0x0001 := by rw [hopEq, hop1]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .symApp := by rw [hrOp]; rfl
    have hOff : r.a0.toNat < localPool.size := by omega
    let symId := u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat)
    have hsymIdEq : localPool[r.a0.toNat].toNat = symId := by
      rw [hpool r.a0.toNat hOff, ha0N, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hsymLt' : symId < syms.size := by omega
    have hyrS : symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * symId) =
        rawSymRec in0 [] symId := (hsymRecEq symId hsymLt).symm
    have hsm := hsyms symId hsymLt'
    dsimp only at hsm
    rw [hyrS] at hsm
    rcases hsm with ⟨hk0, _, hk2, hk3, _, hargsLen, ⟨hrs, hretEq⟩, hargSorts⟩
    have hretSortEq : (syms[symId]'hsymLt').2.ret = sorts[r.sortId.toNat]'hsortLt := by
      rw [hretEq]
      exact extSortsMatchP_eq_of_matchExact hsorts hrs hsortLt
        (by rw [hsidN]; exact rawSortMatchExact_of_mode_prob hnoArr hrs hretM)
    have hext := extractPoolChildren?_of_rawPoolLt ((probHdrAt in0).toWire.layout.poolOff / 4)
      hpool (nr.a1.toNat - 1) (nr.a0.toNat + 1) acc.size (by omega)
      (by simpa only [Nat.add_assoc] using hplt)
    let argIds := (List.range (nr.a1.toNat - 1)).map fun j =>
      u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + (nr.a0.toNat + 1) + j)
    have hmatchArgs : symAppArgsMatchB acc argIds (syms[symId]'hsymLt').2.args = true := by
      apply symAppArgsMatchB_of_raw_ext argIds _
        (by simp only [argIds, List.length_map, List.length_range, hargsLen]; exact harYrEq.symm)
      intro j hj
      have hjC : j < nr.a1.toNat - 1 := by
        simp only [argIds, List.length_map, List.length_range] at hj; exact hj
      have hcidLt : u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat + 1 +
        j) < acc.size := hplt j hjC
      rcases hargSorts j (by rw [hargsLen, harYrEq]; exact hjC) with ⟨has, hdomEq⟩
      have hspJ := hargM j hjC; rw [hsymPoolEq symId hsymLt] at hspJ
      have hcidEq : argIds[j]'hj =
          u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat + 1 + j) := by
        simp only [argIds, List.getElem_map, List.getElem_range, Nat.add_assoc]
      refine ⟨by rw [hcidEq]; exact hcidLt, ?_⟩
      have haccEq : acc[argIds[j]'hj]'(by rw [hcidEq]; exact hcidLt) =
          acc[u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat + 1 +
            j)]'hcidLt := by congr 1
      rcases (hnodes _ hcidLt).1 with ⟨hsidC, hsortC⟩
      rw [haccEq, hsortC, hdomEq]
      exact extSortsMatchP_eq_of_matchExact hsorts hsidC has
        (rawSortMatchExact_of_mode_prob hnoArr hsidC hspJ)
    have hkindOk :
        (match ModeWf mode with
         | .qfBasic => (syms[symId]'hsymLt').1 == .funSym
         | .fullDtQuant => (syms[symId]'hsymLt').1 == .funSym ||
             (syms[symId]'hsymLt').1 == .ctorSym || (syms[symId]'hsymLt').1 == .selSym) = true := by
      rcases hskOk with h0 | ⟨hdt, h2 | h3⟩
      · have hsk0 : (syms[symId]'hsymLt').1 = .funSym := hk0 h0
        cases (ModeWf mode) <;> simp only [hsk0] <;> decide
      · have hwfF : ModeWf mode = .fullDtQuant := modeWf_eq_full_of_allowDt hdt
        have hsk2 : (syms[symId]'hsymLt').1 = .ctorSym := hk2 h2
        rw [hwfF]; simp only [hsk2]; decide
      · have hwfF : ModeWf mode = .fullDtQuant := modeWf_eq_full_of_allowDt hdt
        have hsk3 : (syms[symId]'hsymLt').1 = .selSym := hk3 h3
        rw [hwfF]; simp only [hsk3]; decide
    have hnotVar : ¬ RawIsVarSymNode in0 [] acc.size := by
      intro hv; have h1 := hv.1; rw [hnr] at h1; exact harNe5 (by rw [h1]; decide)
    refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
      extNodesMatchP_push_nonLitVar hnodes hsidSelfLt hselfSortEq
        (hnotLitNat (by rcases har56 with h | h <;> (rw [h]; decide))) hnotVar⟩
    have hlenNe : ¬ (r.a1.toNat < 2) := by omega
    have hpoolLe : ¬ (localPool.size < r.a0.toNat + r.a1.toNat) := by omega
    have hargCntEq : (syms[symId]'hsymLt').2.args.length = r.a1.toNat - 1 := by
      rw [hargsLen, harYrEq, ha1N]
    have hretB : ((syms[symId]'hsymLt').2.ret != sorts[r.sortId.toNat]'hsortLt) = false :=
      bne_eq_false_iff_eq.mpr hretSortEq
    have hlenB : ((syms[symId]'hsymLt').2.args.length != r.a1.toNat - 1) = false :=
      bne_eq_false_iff_eq.mpr hargCntEq
    have hextR : extractPoolChildren? localPool acc.size (r.a0.toNat + 1) (r.a1.toNat - 1) =
        some argIds := by rw [ha0N, ha1N]; exact hext
    have hopNeApp : (NodeOp.symApp != NodeOp.symApp) = false := by decide
    cases hwf : ModeWf mode
    · rw [hwf] at hkindOk
      have hskF : (syms[symId]'hsymLt').1 = .funSym := (symKind_beq_iff _ _).mp hkindOk
      have hskNe : ((syms[symId]'hsymLt').1 != .funSym) = false := by rw [hskF]; decide
      unfold validateNodeRecMode? validateNodeRec?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq6, hopNeApp,
        Bool.false_or, hlenNe, decide_false, hpoolLe, Bool.false_eq_true, ↓reduceIte, hOff,
        hsymIdEq, hsymLt', hskNe, hlenB, hretB, hextR, hmatchArgs]
    · rw [hwf] at hkindOk
      unfold validateNodeRecMode?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq6, hopNeApp,
        Bool.false_or, hlenNe, decide_false, hpoolLe, Bool.false_eq_true, ↓reduceIte, hOff,
        hsymIdEq, hsymLt', hkindOk, Bool.not_true, hlenB, hretB, hextR, hmatchArgs]

private theorem validateNodeRecMode?_dtQuant_of_raw {mode : BitVec 64} {in0 : List UInt8}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec} {nr : CpcNodeRec}
    (hsymOffEq : (probHdrAt in0).toWire.layout.symOff =
      64 + 16 * (probHdrAt in0).toWire.nSorts.toNat)
    (_hsortsSz : sorts.size = (probHdrAt in0).toWire.nSorts.toNat)
    (hsymsSz : syms.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hsorts : ExtSortsMatchP in0 [] sorts)
    (hsyms : ExtSymsMatch in0 sorts syms)
    (hnodes : ExtNodesMatchP in0 [] sorts acc)
    (hpoolSz : localPool.size = (probHdrAt in0).toWire.nPool.toNat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + i)))
    (hnr : rawNodeRec in0 [] acc.size = nr)
    (hsortLt : r.sortId.toNat < sorts.size)
    (hsidN : r.sortId.toNat = nr.sort_id.toNat)
    (ha0Eq : r.a0 = UInt32.ofBitVec nr.a0) (ha1Eq : r.a1 = UInt32.ofBitVec nr.a1)
    (hopEq : r.op = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat)
    (har2Eq : (nr.op_ar >>> 16) = 2#32 → r.ar = .inline2)
    (har3Eq : (nr.op_ar >>> 16) = 3#32 → r.ar = .pooled)
    (harLe3 : (nr.op_ar >>> 16).toNat ≤ 3)
    (hdtM : modeAllowDtQuant mode = true)
    (hdtq : RawNodeDtQuantOk false in0 [] acc.size) :
    ∃ info : ValidNodeInfo,
      validateNodeRecMode? (ModeWf mode) localPool localLits sorts syms symRecs acc r = some info ∧
      ExtNodesMatchP in0 [] sorts (acc.push info) := by
  have hwfF : ModeWf mode = .fullDtQuant := modeWf_eq_full_of_allowDt hdtM
  have hsymRecEq : ∀ y < (probHdrAt in0).toWire.nSyms.toNat,
      rawSymRec in0 [] y = symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * y) := by
    intro y hy; unfold rawSymRec; simp only [hy, ↓reduceIte, hsymOffEq]; congr 1; omega
  have hsymPoolEq : ∀ y < (probHdrAt in0).toWire.nSyms.toNat,
      rawSymPoolSlice in0 [] y = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
    intro y hy; unfold rawSymPoolSlice; simp only [hy, ↓reduceIte]
  have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hsidSelfLt : (rawNodeRec in0 [] acc.size).sort_id.toNat < sorts.size := by
    rw [hnr, ← hsidN]; exact hsortLt
  have hselfSortEq : sorts[r.sortId.toNat]'hsortLt =
      sorts[(rawNodeRec in0 [] acc.size).sort_id.toNat]'hsidSelfLt := by
    congr 1; rw [hnr]; exact hsidN
  have hdPackOf (hne4 : (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat
      nr.sort_id.toNat >>> 32) ≠ 4#64) :
      phase1SortPack (sorts[r.sortId.toNat]'hsortLt) =
        some (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat) := by
    have h1 := extSortsMatchP_nonArray hsorts hsortLt (by rwa [hsidN])
    simpa only [hsidN] using h1
  have hnotLitNat : rawNodeNatLitCode in0 [] acc.size = 0xFFFFFFFFFFFFFFFF#64 :=
    rawNodeNatLitCode_none hnr
      (Or.inl (fun h => by rw [h] at harLe3; exact absurd harLe3 (by decide)))
  have hnotVar : ¬ RawIsVarSymNode in0 [] acc.size := by
    intro hv; have h1 := hv.1; rw [hnr] at h1
    have h5 : (nr.op_ar >>> 16) = 5#32 := by rw [h1]; decide
    rw [h5] at harLe3; exact absurd harLe3 (by decide)
  dsimp only [RawNodeDtQuantOk, rawSymBound, rawLocalPoolLit] at hdtq
  simp only [Bool.false_eq_true, ↓reduceIte] at hdtq
  rw [hnr] at hdtq
  rcases hdtq with
    ⟨hopT, har2, hdB, ha0Lt, ha1Lt, hctorK, hdtTag, hsp1⟩ |
    ⟨hopU, har3, ha1_3, ha03Le, hselLt, hscrLt, hnvLt, hselK, har1,
      hdtTag, hdScr, hargSp, hretExact⟩ |
    ⟨hopQ, har3, ha1Ge2, ha01Le, hdB, hplt, hvars, hbodyB⟩
  · have harEq2 : r.ar = .inline2 := har2Eq har2
    have hrOp : r.op = 0x00A3 := by rw [hopEq, hopT]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .dtTester := by rw [hrOp]; rfl
    have hdEq : sorts[r.sortId.toNat]'hsortLt = .bool :=
      (phase1SortPack_eq_bool_iff (hdPackOf (by rw [hdB]; decide))).mp hdB
    have ha1LtA : r.a1.toNat < acc.size := by omega
    have hsymLt' : r.a0.toNat < syms.size := by omega
    have hyrR : symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * r.a0.toNat) =
        rawSymRec in0 [] nr.a0.toNat := by rw [ha0N, hsymRecEq nr.a0.toNat ha0Lt]
    have hsm := hsyms r.a0.toNat hsymLt'
    dsimp only at hsm
    rcases hsm with ⟨_, _, hk2, _, _, _, ⟨hrs, hretEq⟩, _⟩
    have hretPack : phase1SortPack (syms[r.a0.toNat]'hsymLt').2.ret =
        some (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat
          (rawSymRec in0 [] nr.a0.toNat).ret_sort.toNat) := by
      have h1 := extSortsMatchP_nonArray hsorts hrs (by rw [hyrR, hdtTag]; decide)
      rw [← hretEq] at h1; rwa [hyrR] at h1
    rcases (phase1SortPack_dt_tag_iff hretPack).mp hdtTag with ⟨d, _, hretDt, _, _⟩
    have hscrDt : acc[r.a1.toNat].sort = .dt d := by
      have h1 := extNodesMatchP_nonArray_spack hsorts hnodes ha1Lt
        (by rw [hsp1, hdtTag]; decide)
      rw [hsp1] at h1
      have h2 : acc[r.a1.toNat]'ha1LtA = acc[nr.a1.toNat]'ha1Lt := by congr 1
      rw [h2]; exact (phase1SortPack_inj h1 hretPack).trans hretDt
    have hskC : (syms[r.a0.toNat]'hsymLt').1 = .ctorSym := hk2 (by rwa [hyrR])
    refine ⟨{ sort := .bool }, ?_,
      extNodesMatchP_push_nonLitVar hnodes hsidSelfLt (hdEq.symm.trans hselfSortEq)
        hnotLitNat hnotVar⟩
    rcases hsp : syms[r.a0.toNat]'hsymLt' with ⟨sk, sig⟩
    rw [hsp] at hskC hretDt; dsimp only at hskC hretDt; subst hskC
    rw [hwfF]; unfold validateNodeRecMode?
    simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq2,
      show (NodeOp.dtTester == NodeOp.dtTester) = true from rfl, ↓reduceIte, ha1LtA,
      Array.getElem?_eq_getElem hsymLt', hsp, hretDt, hscrDt, hdEq,
      beq_self_eq_true, Bool.and_self]
  · have harEq3 : r.ar = .pooled := har3Eq har3
    have hrOp : r.op = 0x00A4 := by rw [hopEq, hopU]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .dtUpdater := by rw [hrOp]; rfl
    have ha1N3 : r.a1.toNat = 3 := by rw [ha1N, ha1_3]; rfl
    have h02Lt : r.a0.toNat + 2 < localPool.size := by omega
    let selSym := u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat)
    let scrut := u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat + 1)
    let newVal := u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat + 2)
    have hp0 : localPool[r.a0.toNat].toNat = selSym := by
      rw [hpool r.a0.toNat (by omega), ha0N, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hp1 : localPool[r.a0.toNat + 1].toNat = scrut := by
      rw [hpool (r.a0.toNat + 1) (by omega), ha0N, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (u32AtBytes_lt _ _), ← Nat.add_assoc]
    have hp2 : localPool[r.a0.toNat + 2].toNat = newVal := by
      rw [hpool (r.a0.toNat + 2) (by omega), ha0N, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (u32AtBytes_lt _ _), ← Nat.add_assoc]
    have hsymLt' : selSym < syms.size := by omega
    have hyrS : symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * selSym) =
        rawSymRec in0 [] selSym := (hsymRecEq selSym hselLt).symm
    have hsm := hsyms selSym hsymLt'
    dsimp only at hsm
    rcases hsm with ⟨_, _, _, hk3, _, hargsLen, ⟨hrs, hretEq⟩, hargSorts⟩
    have hlen1 : (syms[selSym]'hsymLt').2.args.length = 1 := by
      rw [hargsLen, hyrS, har1]; rfl
    have hscrPk := extNodesMatchP_nonArray_spack hsorts hnodes hscrLt (by rw [hdtTag]; decide)
    rcases (phase1SortPack_dt_tag_iff hscrPk).mp hdtTag with ⟨d, _, hscrDt, _, _⟩
    have hdDt : sorts[r.sortId.toNat]'hsortLt = .dt d :=
      (phase1SortPack_inj (by have h := hdPackOf (by rw [hdScr, hdtTag]; decide); rwa [hdScr] at h)
        hscrPk).trans hscrDt
    have harg0Eq : (syms[selSym]'hsymLt').2.args = [.dt d] := by
      rcases hargSorts 0 (by omega) with ⟨has, hdomEq⟩
      rw [hsymPoolEq selSym hselLt] at hargSp
      have h0Dt : (syms[selSym]'hsymLt').2.args[0]'(by omega) = .dt d := by
        have h1 := extSortsMatchP_nonArray hsorts has
          (by rw [hyrS, Nat.add_zero, hargSp, hdtTag]; decide)
        rw [← hdomEq] at h1; rw [hyrS, Nat.add_zero] at h1
        exact (phase1SortPack_inj (by rwa [hargSp] at h1) hscrPk).trans hscrDt
      cases haL : (syms[selSym]'hsymLt').2.args with
      | nil => simp only [haL, List.length_nil] at hlen1; cases hlen1
      | cons a rest =>
        cases rest with
        | cons _ _ => simp only [haL, List.length_cons] at hlen1; cases hlen1
        | nil => simp only [haL, List.getElem_cons_zero] at h0Dt; rw [h0Dt]
    have hretVal : (syms[selSym]'hsymLt').2.ret = acc[newVal].sort := by
      rcases (hnodes newVal hnvLt).1 with ⟨hsidNv, hsortNv⟩
      rw [hretEq, hsortNv]
      have hretEx' : RawSortMatchExact in0 [] (probHdrAt in0).toWire.nSorts.toNat
          (symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * selSym)).ret_sort.toNat
          (rawNodeRec in0 [] newVal).sort_id.toNat := by rwa [hyrS]
      exact extSortsMatchP_eq_of_matchExact hsorts hrs hsidNv hretEx'
    have hskS : (syms[selSym]'hsymLt').1 = .selSym := hk3 (by rwa [hyrS])
    refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
      extNodesMatchP_push_nonLitVar hnodes hsidSelfLt hselfSortEq hnotLitNat hnotVar⟩
    rcases hsp : syms[selSym]'hsymLt' with ⟨sk, sig⟩
    rw [hsp] at hskS harg0Eq hretVal; dsimp only at hskS harg0Eq hretVal; subst hskS
    rw [hwfF]; unfold validateNodeRecMode?
    simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq3,
      show (NodeOp.dtUpdater == NodeOp.dtUpdater) = true from rfl, ↓reduceIte,
      ha1N3, bne_self_eq_false, Bool.false_or, show ¬ (localPool.size < r.a0.toNat + 3) by omega,
      decide_false, Bool.false_eq_true, h02Lt, hp0, hp1, hp2,
      Array.getElem?_eq_getElem hsymLt', hsp, hdDt]
    dsimp only [scrut, newVal] at hscrDt hretVal ⊢
    simp only [hscrLt, hnvLt, ↓reduceDIte, hscrDt, harg0Eq, hretVal,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · have harEq3 : r.ar = .pooled := har3Eq har3
    have hdEq : sorts[r.sortId.toNat]'hsortLt = .bool :=
      (phase1SortPack_eq_bool_iff (hdPackOf (by rw [hdB]; decide))).mp hdB
    have hext := extractPoolChildren?_of_rawPoolLt ((probHdrAt in0).toWire.layout.poolOff / 4)
      hpool nr.a1.toNat nr.a0.toNat acc.size (by omega) hplt
    let chs := (List.range nr.a1.toNat).map fun j =>
      u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat + j)
    let vars := (List.range (nr.a1.toNat - 1)).map fun j =>
      u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat + j)
    let body := u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat +
      (nr.a1.toNat - 1))
    have hchsEq : chs = vars ++ [body] := by
      dsimp only [chs, vars, body]
      conv => lhs; rw [show nr.a1.toNat = (nr.a1.toNat - 1) + 1 by omega]
      rw [List.range_succ, List.map_append]; rfl
    have hspIL : splitInitLast? chs = some (vars, body) := by
      rw [hchsEq]; exact splitInitLast?_snoc vars body (by
        intro hz; have := congrArg List.length hz
        simp only [vars, List.length_map, List.length_range, List.length_nil] at this; omega)
    have hvarsNe : vars.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]; intro hz
      have := congrArg List.length hz
      simp only [vars, List.length_map, List.length_range, List.length_nil] at this; omega
    have hallVars : allVarSymNodesB acc vars = true := by
      have aux : ∀ vs : List Nat,
          (∀ v ∈ vs, ∃ hv : v < acc.size, (acc[v]'hv).varSymId?.isSome = true) →
          allVarSymNodesB acc vs = true := by
        intro vs; induction vs with
        | nil => intro _; rfl
        | cons v tl ih =>
          intro h
          rcases h v List.mem_cons_self with ⟨hv, hvs⟩
          unfold allVarSymNodesB; simp only [hv, ↓reduceDIte, hvs, Bool.true_and]
          exact ih (fun w hw => h w (List.mem_cons_of_mem v hw))
      apply aux
      intro vid hmem; rw [List.mem_map] at hmem; rcases hmem with ⟨j, hjR, rfl⟩
      rw [List.mem_range] at hjR; have hlt := hplt j (by omega)
      exact ⟨hlt, (hnodes _ hlt).2.2.2 (hvars j hjR)⟩
    have hbodyLt : body < acc.size := hplt (nr.a1.toNat - 1) (by omega)
    have hbodyBool : acc[body].sort = .bool :=
      (phase1SortPack_eq_bool_iff
        (extNodesMatchP_nonArray_spack hsorts hnodes hbodyLt (by rw [hbodyB]; decide))).mp hbodyB
    have hvalB : ∀ op : NodeOp, (op = .forallOp ∨ op = .existsOp) →
        NodeOp.ofUInt16? r.op = some op →
        validateNodeRec? localPool localLits sorts syms acc r = some { sort := .bool } := by
      intro op hopFE hopSome
      have hchk : checkOpTypingB acc op chs .bool = true := by
        have hlenGe2 : ¬ (chs.length < 2) := by
          simp only [chs, List.length_map, List.length_range]; omega
        rcases hopFE with rfl | rfl <;>
          chk_op_typing [hlenGe2, Bool.not_false, hspIL, hvarsNe, hallVars, hbodyLt, hbodyBool]
      have hnb : isBinderNodeOp op = true := by rcases hopFE with rfl | rfl <;> rfl
      have hno : isNonOpNodeTag op = false := by rcases hopFE with rfl | rfl <;> rfl
      dsimp only [chs] at hchk
      unfold validateNodeRec?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq3, hno, hnb,
        Bool.false_eq_true, ↓reduceIte, ha1N, decide_eq_true (show 2 ≤ nr.a1.toNat by omega),
        Bool.not_true, ha0N, show ¬ (localPool.size < nr.a0.toNat + nr.a1.toNat) by omega,
        decide_false, Bool.false_or, hext, hchk, hdEq]
    rcases hopQ with hA0 | hA1
    · have hopSome : NodeOp.ofUInt16? r.op = some .forallOp := by rw [hopEq, hA0]; rfl
      refine ⟨{ sort := .bool }, ?_,
        extNodesMatchP_push_nonLitVar hnodes hsidSelfLt (hdEq.symm.trans hselfSortEq)
          hnotLitNat hnotVar⟩
      rw [hwfF]; unfold validateNodeRecMode?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq3,
        show (NodeOp.forallOp == NodeOp.dtUpdater) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hvalB .forallOp (Or.inl rfl) hopSome]
    · have hopSome : NodeOp.ofUInt16? r.op = some .existsOp := by rw [hopEq, hA1]; rfl
      refine ⟨{ sort := .bool }, ?_,
        extNodesMatchP_push_nonLitVar hnodes hsidSelfLt (hdEq.symm.trans hselfSortEq)
          hnotLitNat hnotVar⟩
      rw [hwfF]; unfold validateNodeRecMode?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq3,
        show (NodeOp.existsOp == NodeOp.dtUpdater) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hvalB .existsOp (Or.inr rfl) hopSome]

private theorem validateNodeRecMode?_op_of_raw {mode : BitVec 64} {in0 : List UInt8}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec} {nr : CpcNodeRec}
    (hsorts : ExtSortsMatchP in0 [] sorts)
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hnodes : ExtNodesMatchP in0 [] sorts acc)
    (hpoolSz : localPool.size = (probHdrAt in0).toWire.nPool.toNat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + i)))
    (hnr : rawNodeRec in0 [] acc.size = nr)
    (hsortLt : r.sortId.toNat < sorts.size)
    (hsidN : r.sortId.toNat = nr.sort_id.toNat)
    (ha0Eq : r.a0 = UInt32.ofBitVec nr.a0) (ha1Eq : r.a1 = UInt32.ofBitVec nr.a1)
    (hopEq : r.op = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat)
    (har0Eq : (nr.op_ar >>> 16) = 0#32 → r.ar = .inline0)
    (har1Eq : (nr.op_ar >>> 16) = 1#32 → r.ar = .inline1)
    (har2Eq : (nr.op_ar >>> 16) = 2#32 → r.ar = .inline2)
    (har3Eq : (nr.op_ar >>> 16) = 3#32 → r.ar = .pooled)
    (harLe3 : (nr.op_ar >>> 16).toNat ≤ 3)
    (harShape :
      ((nr.op_ar >>> 16) = 0#32 ∧ nr.a0 = 0#32 ∧ nr.a1 = 0#32) ∨
      ((nr.op_ar >>> 16) = 1#32 ∧ nr.a0.toNat < acc.size ∧ nr.a1 = 0#32) ∨
      ((nr.op_ar >>> 16) = 2#32 ∧ nr.a0.toNat < acc.size ∧ nr.a1.toNat < acc.size) ∨
      ((nr.op_ar >>> 16) = 3#32 ∧ 3 ≤ nr.a1.toNat ∧
        nr.a0.toNat + nr.a1.toNat ≤ (probHdrAt in0).toWire.nPool.toNat ∧
        RawPoolLt in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
          nr.a0.toNat) nr.a1.toNat acc.size))
    (hopCases :
      let op := nr.op_ar &&& 0xFFFF#32
      let declSp := rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat
      let children := rawOpChildren in0 ((probHdrAt in0).toWire.layout.poolOff / 4) nr
      if modeAllowSubExt mode then
        ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) ∧
           RawOpCoreOk in0 [] children op declSp ∧
           RawOpCoreArrGuardOk in0 [] children op declSp nr.sort_id.toNat ∨
         ((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) ∧
           RawOpIntOk in0 [] children op declSp ∨
         (((0x0030 ≤ op.toNat ∧ op.toNat ≤ 0x003D) ∨ op = 0x0093#32) ∧
           modeAllowReal mode = true ∧ RawOpRealOk in0 [] children op declSp) ∨
         ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) ∧
           RawOpBvIdxOk in0 [] children op declSp ∨
         (0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
           ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) ∧
           RawOpBvSimpleOk in0 [] children op declSp ∨
         ((0x0080 ≤ op.toNat ∧ op.toNat ≤ 0x0082) ∨ op = 0x0094#32) ∧
           RawOpArrayOk in0 [] children op nr.sort_id.toNat)
      else
        ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) ∧ RawOpCoreOk in0 [] children op declSp ∨
         ((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) ∧
           RawOpIntOk in0 [] children op declSp ∨
         (((0x0030 ≤ op.toNat ∧ op.toNat ≤ 0x003D) ∨ op = 0x0093#32) ∧
           modeAllowReal mode = true ∧ RawOpRealOk in0 [] children op declSp) ∨
         ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) ∧
           RawOpBvIdxOk in0 [] children op declSp ∨
         (0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
           ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) ∧
           RawOpBvSimpleOk in0 [] children op declSp)) :
    ∃ info : ValidNodeInfo,
      validateNodeRecMode? (ModeWf mode) localPool localLits sorts syms symRecs acc r = some info ∧
      ExtNodesMatchP in0 [] sorts (acc.push info) := by
  have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hnrSidLt : nr.sort_id.toNat < sorts.size := by omega
  have hsidSelfLt : (rawNodeRec in0 [] acc.size).sort_id.toNat < sorts.size := by
    rw [hnr]; exact hnrSidLt
  have hselfSortEq : sorts[r.sortId.toNat]'hsortLt =
      sorts[(rawNodeRec in0 [] acc.size).sort_id.toNat]'hsidSelfLt := by
    congr 1; rw [hnr]; exact hsidN
  have hnrSortEq : sorts[nr.sort_id.toNat]'hnrSidLt = sorts[r.sortId.toNat]'hsortLt := by
    congr 1; exact hsidN.symm
  have hnotLitNat : rawNodeNatLitCode in0 [] acc.size = 0xFFFFFFFFFFFFFFFF#64 :=
    rawNodeNatLitCode_none hnr
      (Or.inl (fun h => by rw [h] at harLe3; exact absurd harLe3 (by decide)))
  have hnotVar : ¬ RawIsVarSymNode in0 [] acc.size := by
    intro hv; have h1 := hv.1; rw [hnr] at h1
    have h5 : (nr.op_ar >>> 16) = 5#32 := by rw [h1]; decide
    rw [h5] at harLe3; exact absurd harLe3 (by decide)
  let children := rawOpChildren in0 ((probHdrAt in0).toWire.layout.poolOff / 4) nr
  have hchLt : ∀ c ∈ children, c < acc.size := by
    intro c hc; unfold children rawOpChildren at hc; rw [List.mem_map] at hc
    rcases hc with ⟨k, hkR, rfl⟩; rw [List.mem_range] at hkR
    rcases harShape with ⟨h0, _, _⟩ | ⟨h1, ha0, _⟩ | ⟨h2, ha0, ha1⟩ | ⟨h3, _, _, hplt⟩
    · simp only [h0] at hkR
      cases hkR
    · simp only [h1, show (1#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte] at hkR
      have hk0 : k = 0 := by change k < 1 at hkR; omega
      subst hk0
      simp only [rawOpChildAt, h1, ↓reduceIte]; exact ha0
    · simp only [h2, show (2#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte] at hkR
      have hk01 : k = 0 ∨ k = 1 := by change k < 2 at hkR; omega
      rcases hk01 with rfl | rfl <;>
        simp only [rawOpChildAt, h2, ↓reduceIte]
      · exact ha0
      · exact ha1
    · simp only [h3, ↓reduceIte] at hkR
      have h1 := hplt k hkR
      unfold rawOpChildAt
      simp only [h3, show (3#32 : BitVec 32) ≠ 1#32 by decide,
        show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      exact h1
  have hOpRes : ∃ op : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat) = some op ∧
      isNonOpNodeTag op = false ∧ isBinderNodeOp op = false ∧
      checkOpTypingB acc op children (sorts[r.sortId.toNat]'hsortLt) = true := by
    rw [← hnrSortEq]
    dsimp only at hopCases
    cases hsub : modeAllowSubExt mode
    · rw [hsub] at hopCases; simp only [Bool.false_eq_true, ↓reduceIte] at hopCases
      have hguardVac : RawOpCoreArrGuardOk in0 [] children (nr.op_ar &&& 0xFFFF#32)
          (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat)
          nr.sort_id.toNat := by
        refine ⟨fun _ h4 => absurd h4 (hnoArr hsub _ hnrSidLt),
          fun _ h4 => absurd h4 (hnoArr hsub _ hnrSidLt),
          fun _ c0 rest hcons h4 => ?_⟩
        have hc0Lt : c0 < acc.size := hchLt c0 (by rw [hcons]; exact List.mem_cons_self ..)
        rcases (hnodes c0 hc0Lt).1 with ⟨hsid0, _⟩
        exact absurd h4 (hnoArr hsub _ hsid0)
      rcases hopCases with ⟨_, hc⟩ | ⟨_, hi⟩ | ⟨_, _, hr⟩ | ⟨_, hbi⟩ | ⟨_, hbs⟩
      · exact checkOpTypingB_of_rawOpCore_ext hnrSidLt hsorts hnodes hchLt hc hguardVac
      · exact checkOpTypingB_of_rawOpInt_ext hnrSidLt hsorts hnodes hchLt hi
      · exact checkOpTypingB_of_rawOpReal_ext hnrSidLt hsorts hnodes hchLt hr
      · exact checkOpTypingB_of_rawOpBvIdx_ext hnrSidLt hsorts hnodes hchLt hbi
      · exact checkOpTypingB_of_rawOpBvSimple_ext hnrSidLt hsorts hnodes hchLt hbs
    · rw [hsub] at hopCases; simp only [↓reduceIte] at hopCases
      rcases hopCases with
        ⟨_, hc, hg⟩ | ⟨_, hi⟩ | ⟨_, _, hr⟩ | ⟨_, hbi⟩ | ⟨_, hbs⟩ | ⟨_, harr⟩
      · exact checkOpTypingB_of_rawOpCore_ext hnrSidLt hsorts hnodes hchLt hc hg
      · exact checkOpTypingB_of_rawOpInt_ext hnrSidLt hsorts hnodes hchLt hi
      · exact checkOpTypingB_of_rawOpReal_ext hnrSidLt hsorts hnodes hchLt hr
      · exact checkOpTypingB_of_rawOpBvIdx_ext hnrSidLt hsorts hnodes hchLt hbi
      · exact checkOpTypingB_of_rawOpBvSimple_ext hnrSidLt hsorts hnodes hchLt hbs
      · exact checkOpTypingB_of_rawOpArrayOk hnrSidLt hsorts hnodes hchLt harr
  rcases hOpRes with ⟨op, hopSome, hno, hnb, hchk⟩
  have hopSomeR : NodeOp.ofUInt16? r.op = some op := by rw [hopEq]; exact hopSome
  have hneT : op ≠ .dtTester := by
    intro h; subst h; dsimp only [checkOpTypingB] at hchk; exact absurd hchk Bool.false_ne_true
  have hneU : op ≠ .dtUpdater := by
    intro h; subst h; dsimp only [checkOpTypingB] at hchk; exact absurd hchk Bool.false_ne_true
  have hvalQ : validateNodeRec? localPool localLits sorts syms acc r =
      some { sort := sorts[r.sortId.toNat]'hsortLt } := by
    rcases harShape with ⟨h0, ha0z, ha1z⟩ | ⟨h1, ha0Lt, ha1z⟩ | ⟨h2, ha0Lt, ha1Lt⟩ |
      ⟨h3, ha1Ge3, ha01Le, hplt⟩
    · have harEq : r.ar = .inline0 := har0Eq h0
      have hchE : children = [] := by
        unfold children rawOpChildren
        simp only [h0, show (0#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte,
          show (0#32 : BitVec 32).toNat = 0 from rfl, List.range_zero, List.map_nil]
      rw [hchE] at hchk
      have ha0U : r.a0 = 0 := by rw [ha0Eq, ha0z]; rfl
      have ha1U : r.a1 = 0 := by rw [ha1Eq, ha1z]; rfl
      unfold validateNodeRec?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSomeR, harEq, hno,
        Bool.false_eq_true, ↓reduceIte, hnb, ha0U, ha1U, bne_self_eq_false, Bool.or_self, hchk]
    · have harEq : r.ar = .inline1 := har1Eq h1
      have hchE : children = [nr.a0.toNat] := by
        unfold children rawOpChildren
        simp only [h1, show (1#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte,
          show (1#32 : BitVec 32).toNat = 1 from rfl, List.range_one, List.map_cons, List.map_nil,
          rawOpChildAt]
      rw [hchE] at hchk
      have ha1U : r.a1 = 0 := by rw [ha1Eq, ha1z]; rfl
      unfold validateNodeRec?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSomeR, harEq, hno,
        Bool.false_eq_true, ↓reduceIte, hnb, ha0N, ha1U, bne_self_eq_false,
        Nat.not_le_of_gt ha0Lt, decide_false, Bool.or_self, hchk]
    · have harEq : r.ar = .inline2 := har2Eq h2
      have hchE : children = [nr.a0.toNat, nr.a1.toNat] := by
        unfold children rawOpChildren
        simp only [h2, show (2#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte,
          show (2#32 : BitVec 32).toNat = 2 from rfl, List.range_succ, List.range_zero,
          List.map_append, List.map_cons, List.map_nil, List.nil_append, rawOpChildAt]; rfl
      rw [hchE] at hchk
      unfold validateNodeRec?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSomeR, harEq, hno,
        Bool.false_eq_true, ↓reduceIte, hnb, ha0N, ha1N,
        Nat.not_le_of_gt ha0Lt, Nat.not_le_of_gt ha1Lt, decide_false, Bool.or_self, hchk]
    · have harEq : r.ar = .pooled := har3Eq h3
      have hext := extractPoolChildren?_of_rawPoolLt ((probHdrAt in0).toWire.layout.poolOff / 4)
        hpool nr.a1.toNat nr.a0.toNat acc.size (by omega) hplt
      have hchE : children = (List.range nr.a1.toNat).map fun j =>
          u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + nr.a0.toNat + j) := by
        unfold children rawOpChildren; simp only [h3, ↓reduceIte]
        apply List.map_congr_left; intro k _
        simp only [rawOpChildAt, show (3#32 : BitVec 32) ≠ 1#32 by decide,
          show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      rw [hchE] at hchk
      unfold validateNodeRec?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSomeR, harEq, hno,
        Bool.false_eq_true, ↓reduceIte, hnb, ha0N, ha1N, decide_eq_true ha1Ge3, Bool.not_true,
        decide_eq_false (show ¬ (localPool.size < nr.a0.toNat + nr.a1.toNat) by omega),
        Bool.false_or, hext, hchk]
  refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
    extNodesMatchP_push_nonLitVar hnodes hsidSelfLt hselfSortEq hnotLitNat hnotVar⟩
  cases hwf : ModeWf mode
  · unfold validateNodeRecMode?; exact hvalQ
  · rcases harShape with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _, _⟩
    · unfold validateNodeRecMode?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSomeR, har0Eq h0]; exact hvalQ
    · unfold validateNodeRecMode?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSomeR, har1Eq h1]; exact hvalQ
    · unfold validateNodeRecMode?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSomeR, har2Eq h2,
        nodeOp_beq_dtTester_false hneT, Bool.false_eq_true, ↓reduceIte]
      exact hvalQ
    · unfold validateNodeRecMode?
      simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSomeR, har3Eq h3,
        nodeOp_beq_dtUpdater_false hneU, Bool.false_eq_true, ↓reduceIte]
      exact hvalQ

private theorem validateNodeRecMode?_of_raw {mode : BitVec 64} {in0 : List UInt8}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec}
    (hmodeNe0 : mode ≠ 0#64)
    (hsymOffEq : (probHdrAt in0).toWire.layout.symOff =
      64 + 16 * (probHdrAt in0).toWire.nSorts.toNat)
    (hsortsSz : sorts.size = (probHdrAt in0).toWire.nSorts.toNat)
    (hsymsSz : syms.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hsymRecsSz : symRecs.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hsymRecs : ∀ y (hy : y < symRecs.size),
      (symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * y)).toWire? = some (symRecs[y]'hy))
    (hsorts : ExtSortsMatchP in0 [] sorts)
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hsyms : ExtSymsMatch in0 sorts syms)
    (hnodes : ExtNodesMatchP in0 [] sorts acc)
    (hpoolSz : localPool.size = (probHdrAt in0).toWire.nPool.toNat)
    (hlitsSz : localLits.size = (probHdrAt in0).toWire.nLit.toNat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + i)))
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff i))
    (hselfLt : acc.size < (probHdrAt in0).toWire.nNodes.toNat)
    (hwire : (rawNodeRec in0 [] acc.size).toWire? = some r)
    (hok : RawOneNodeOkMode mode false in0 [] acc.size) :
    ∃ info : ValidNodeInfo,
      validateNodeRecMode? (ModeWf mode) localPool localLits sorts syms symRecs acc r = some info ∧
      ExtNodesMatchP in0 [] sorts (acc.push info) := by
  unfold RawOneNodeOkMode at hok; simp only [hmodeNe0, ↓reduceIte] at hok
  dsimp only [rawSortBound, rawLocalPoolLit] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hspSelf : rawNodeSpack in0 [] acc.size =
      rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat (rawNodeRec in0 []
        acc.size).sort_id.toNat := rfl
  generalize hnr : rawNodeRec in0 [] acc.size = nr at hok hwire hspSelf
  rcases hok with ⟨hsidBnd, harLe6, hbody⟩
  rcases CpcNodeRec.toWire?_of_ar_le6 (nr := nr) harLe6 with ⟨arCode, harCodeN, hwEq⟩
  rw [hwire] at hwEq; have hrEq := Option.some.inj hwEq
  have ha0Eq : r.a0 = UInt32.ofBitVec nr.a0 := by rw [hrEq]
  have ha1Eq : r.a1 = UInt32.ofBitVec nr.a1 := by rw [hrEq]
  have hsidEq : r.sortId = UInt32.ofBitVec nr.sort_id := by rw [hrEq]
  have hopEq : r.op = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat := by
    rw [hrEq]; exact nr_op_toUInt16_eq nr
  have harR : r.ar = arCode := by rw [hrEq]
  have hsidN : r.sortId.toNat = nr.sort_id.toNat := by rw [hsidEq]; rfl
  have hsortLt : r.sortId.toNat < sorts.size := by omega
  have hsidSelfLt : (rawNodeRec in0 [] acc.size).sort_id.toNat < sorts.size := by
    rw [hnr, ← hsidN]; exact hsortLt
  have hselfSortEq : sorts[r.sortId.toNat]'hsortLt =
      sorts[(rawNodeRec in0 [] acc.size).sort_id.toNat]'hsidSelfLt := by
    congr 1; rw [hnr]; exact hsidN
  have hdPackOf (hne4 : (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat
      nr.sort_id.toNat >>> 32) ≠ 4#64) :
      phase1SortPack (sorts[r.sortId.toNat]'hsortLt) =
        some (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat) := by
    have h1 := extSortsMatchP_nonArray hsorts hsortLt (by rwa [hsidN])
    simpa only [hsidN] using h1
  have harCases := arityCode_of_toUInt16_toNat harCodeN
  rcases hbody with ⟨har56, hsymOk⟩ | ⟨har4, hlitOk⟩ | ⟨harLe3, hdtOrOp⟩
  · exact validateNodeRecMode?_sym_of_raw hsymOffEq hsortsSz hsymsSz hsymRecsSz hsymRecs hsorts
      hnoArr hsyms hnodes hpoolSz hpool hnr hsortLt ha0Eq ha1Eq hsidEq hopEq
      (fun h => by rw [harR]; exact harCases.2.2.2.2.2.1 (by rw [h]; rfl))
      (fun h => by rw [harR]; exact harCases.2.2.2.2.2.2 (by rw [h]; rfl))
      har56 hsymOk
  · have harEq4 : r.ar = .literal := by rw [harR]; exact harCases.2.2.2.2.1 (by rw [har4]; rfl)
    have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
    have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
    have hnotVar : ¬ RawIsVarSymNode in0 [] acc.size := by
      intro hv; have h1 := hv.1; rw [hnr] at h1
      have h5 : (nr.op_ar >>> 16) = 5#32 := by rw [h1]; decide
      rw [har4] at h5; exact absurd h5 (by decide)
    rcases hlitOk with ⟨hopRl, _, hdR, hrlOk⟩ | ⟨_, hlit⟩
    · have hrOp : r.op = 0x003E := by rw [hopEq, hopRl]; rfl
      have hopSome : NodeOp.ofUInt16? r.op = some .realLit := by rw [hrOp]; rfl
      have hdPack := hdPackOf (by rw [hdR]; decide)
      have hdEq : sorts[r.sortId.toNat]'hsortLt = .real :=
        (phase1SortPack_eq_real_iff hdPack).mp hdR
      have hbnd : r.a0.toNat + r.a1.toNat ≤ localLits.size :=
        by rw [ha0N, ha1N, hlitsSz]; exact hrlOk.1
      have hext := extractLitLimbs?_of_raw (bs := in0) (litOff :=
        (probHdrAt in0).toWire.layout.litOff)
        hlits r.a0.toNat r.a1.toNat hbnd
      have hrat := limbsToRat?_isSome_of_rawRealLitOk hrlOk
      rw [← ha0N, ← ha1N] at hrat
      have hbadNat : rawNodeNatLitCode in0 [] acc.size = 0xFFFFFFFFFFFFFFFF#64 :=
        rawNodeNatLitCode_none hnr (Or.inr hopRl)
      refine ⟨{ sort := .real }, ?_,
        extNodesMatchP_push_nonLitVar hnodes hsidSelfLt (hdEq.symm.trans hselfSortEq)
          hbadNat hnotVar⟩
      have hvalQ : validateNodeRec? localPool localLits sorts syms acc r = some { sort :=
        .real } := by
        unfold validateNodeRec?
        simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq4,
          show ¬ (localLits.size < r.a0.toNat + r.a1.toNat) by omega, ↓reduceIte, hext, hdEq,
          beq_self_eq_true, hrat, Bool.and_self]
      cases (ModeWf mode) <;>
        (unfold validateNodeRecMode?;
         try simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopSome, harEq4]; exact hvalQ)
    · have hlitNe4 : (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat
          nr.sort_id.toNat >>> 32) ≠ 4#64 := by
        rcases hlit.2 with ⟨_, hdI, _⟩ | ⟨_, hdI, _⟩ | ⟨_, hbv3, _⟩
        · rw [hdI]; decide
        · rw [hdI]; decide
        · rw [hbv3]; decide
      have hdPack := hdPackOf hlitNe4
      rcases validateNodeRec?_lit_of_raw (in0 := in0) (cert := []) (localPool := localPool)
        (syms := syms) (acc := acc) hlits hsortLt rfl hdPack harEq4 ha0Eq ha1Eq hopEq hspSelf
        hnr har4 (by simp only [↓reduceIte, hselfLt])
        (by rwa [hlitsSz]) with ⟨info, hvalQ, _, hspI, _, hnsI, hnvI⟩
      have hinfoSort : info.sort = sorts[(rawNodeRec in0 [] acc.size).sort_id.toNat]'hsidSelfLt :=
        (phase1SortPack_inj hspI (by rwa [hspSelf])).trans hselfSortEq
      have hopS : (NodeOp.ofUInt16? r.op).isSome = true := by
        cases hopt : NodeOp.ofUInt16? r.op with
        | none =>
          unfold validateNodeRec? at hvalQ
          simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopt] at hvalQ; cases hvalQ
        | some _ => rfl
      rcases Option.isSome_iff_exists.mp hopS with ⟨opL, hopL⟩
      refine ⟨info, ?_,
        extNodesMatchP_push hnodes hsidSelfLt hinfoSort hnsI hnvI (fun h => absurd h hnotVar)⟩
      cases (ModeWf mode) <;>
        (unfold validateNodeRecMode?;
         try simp only [Bind.bind, Option.bind, hsortLt, ↓reduceDIte, hopL, harEq4]; exact hvalQ)
  · rcases hdtOrOp with ⟨hdtM, _, hdtq⟩ | ⟨_, harShape, hopCases⟩
    · exact validateNodeRecMode?_dtQuant_of_raw hsymOffEq hsortsSz hsymsSz hsorts hsyms hnodes
        hpoolSz hpool hnr hsortLt hsidN ha0Eq ha1Eq hopEq
        (fun h => by rw [harR]; exact harCases.2.2.1 (by rw [h]; rfl))
        (fun h => by rw [harR]; exact harCases.2.2.2.1 (by rw [h]; rfl))
        harLe3 hdtM hdtq
    · exact validateNodeRecMode?_op_of_raw hsorts hnoArr hnodes hpoolSz hpool hnr hsortLt hsidN
        ha0Eq ha1Eq hopEq
        (fun h => by rw [harR]; exact harCases.1 (by rw [h]; rfl))
        (fun h => by rw [harR]; exact harCases.2.1 (by rw [h]; rfl))
        (fun h => by rw [harR]; exact harCases.2.2.1 (by rw [h]; rfl))
        (fun h => by rw [harR]; exact harCases.2.2.2.1 (by rw [h]; rfl))
        harLe3 harShape hopCases

private theorem validateNodeTableMode?_of_raw {mode : BitVec 64} {in0 : List UInt8}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    (hmodeNe0 : mode ≠ 0#64)
    (hsymOffEq : (probHdrAt in0).toWire.layout.symOff =
      64 + 16 * (probHdrAt in0).toWire.nSorts.toNat)
    (hsortsSz : sorts.size = (probHdrAt in0).toWire.nSorts.toNat)
    (hsymsSz : syms.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hsymRecsSz : symRecs.size = (probHdrAt in0).toWire.nSyms.toNat)
    (hsymRecs : ∀ y (hy : y < symRecs.size),
      (symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * y)).toWire? = some (symRecs[y]'hy))
    (hsorts : ExtSortsMatchP in0 [] sorts)
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hsyms : ExtSymsMatch in0 sorts syms)
    (hpoolSz : localPool.size = (probHdrAt in0).toWire.nPool.toNat)
    (hlitsSz : localLits.size = (probHdrAt in0).toWire.nLit.toNat)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + i)))
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff i))
    (rs : List NodeRec) (acc : Array ValidNodeInfo)
    (hlenBnd : acc.size + rs.length ≤ (probHdrAt in0).toWire.nNodes.toNat)
    (hacc : ExtNodesMatchP in0 [] sorts acc)
    (hrec : ∀ k (hk : k < rs.length),
      (rawNodeRec in0 [] (acc.size + k)).toWire? = some (rs[k]'hk) ∧
      RawOneNodeOkMode mode false in0 [] (acc.size + k)) :
    ∃ out : Array ValidNodeInfo,
      validateNodeTableMode? (ModeWf mode) localPool localLits sorts syms symRecs rs acc =
        some out ∧
      out.size = acc.size + rs.length ∧
      ExtNodesMatchP in0 [] sorts out := by
  induction rs generalizing acc with
  | nil => exact ⟨acc, by cases (ModeWf mode) <;> rfl,
      by simp only [List.length_nil, Nat.add_zero], hacc⟩
  | cons r rest ih =>
    have h0 := hrec 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rcases validateNodeRecMode?_of_raw hmodeNe0 hsymOffEq hsortsSz hsymsSz hsymRecsSz hsymRecs
      hsorts hnoArr hsyms hacc hpoolSz hlitsSz hpool hlits
        (by simp only [List.length_cons] at hlenBnd; omega) h0.1 h0.2 with
      ⟨info, hres, hacc'⟩
    have hstep : ∀ wf : WfMode,
        validateNodeRecMode? wf localPool localLits sorts syms symRecs acc r = some info →
        validateNodeTableMode? wf localPool localLits sorts syms symRecs (r :: rest) acc =
          validateNodeTableMode? wf localPool localLits sorts syms symRecs rest (acc.push info) :=
            by
      intro wf h
      cases wf with
      | qfBasic =>
        change validateNodeRec? localPool localLits sorts syms acc r = some info at h
        change (match validateNodeRec? localPool localLits sorts syms acc r with
          | none => none
          | some info => validateNodeTable? localPool localLits sorts syms rest (acc.push info)) = _
        rw [h]; simp only [validateNodeTableMode?]
      | fullDtQuant =>
        change (match validateNodeRecMode? .fullDtQuant localPool localLits sorts syms symRecs acc
          r with
          | none => none
          | some info =>
            validateNodeTableMode? .fullDtQuant localPool localLits sorts syms symRecs rest
              (acc.push info)) = _
        rw [h]
    rcases ih (acc.push info) (by simp only [Array.size_push, List.length_cons] at hlenBnd ⊢; omega)
      hacc' (fun k hk => by
        have hk' := hrec (k + 1) (Nat.succ_lt_succ hk)
        simp only [Array.size_push, List.getElem_cons_succ,
          show acc.size + 1 + k = acc.size + (k + 1) by omega] at hk' ⊢
        exact hk') with ⟨out, houtRes, houtSz, houtM⟩
    exact ⟨out, by rw [hstep _ hres]; exact houtRes,
      by simp only [Array.size_push, List.length_cons] at houtSz ⊢; omega, houtM⟩

/-- Top-level mode-parameterized `PROB` soundness bridge for `cpc_validate_prob_mode`. -/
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
  · unfold RawProbValidMode at hv; simp only [hm0, ↓reduceIte] at hv
    rcases hv with ⟨hpfm, hSorts, hSyms, hDt, hNodes, hAss, hLem⟩
    rcases hpfm with ⟨hpf, hrom0OfReq, hdt0OfNoDt⟩
    have hpb := probLayout_bounds hpf
    rcases splitIn0_of_rawProbFramed_recs hpf
      (fun i hi => by
        have hok := hSorts i hi; rw [hpb.1] at hok
        rcases CpcSortRec.toWire?_of_rawOneSortOkMode hok with ⟨r, hr, _⟩; exact ⟨r, hr⟩)
      (fun i hi => by
        rcases CpcSymRec.toWire?_of_rawOneSymOkMode (hSyms i hi) with ⟨_, hr, _⟩; exact ⟨_, hr⟩)
      (fun i hi => by
        have h1 := hNodes i hi
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
        unfold RawOneNodeOkMode at h1; simp only [hm0, ↓reduceIte] at h1
        have hnr : rawNodeRec in0 [] i =
            nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * i) := by
          unfold rawNodeRec; dsimp only; simp only [hi, ↓reduceIte]; congr 1; omega
        have harLe6 : ((nodeRecAt in0
            ((probHdrAt in0).toWire.layout.nodeOff + 16 * i)).op_ar >>> 16).toNat ≤ 6 := by
          rw [← hnr]; exact h1.2.1
        rcases CpcNodeRec.toWire?_of_ar_le6 harLe6 with ⟨_, _, hr⟩
        exact ⟨_, hr⟩) with
      ⟨p, rom, hsp, hhdr, hwf, hromEq, hwSort, hwSym, hwNode, hwPool, hwLit, hwAss, hwLem, hwDt⟩
    have hwfB : p.wellFramedB = true := hwf
    have hwSizes : p.sorts.size = p.header.nSorts.toNat ∧
        p.syms.size = p.header.nSyms.toNat ∧
        p.nodes.size = p.header.nNodes.toNat ∧
        p.pool.size = p.header.nPool.toNat ∧
        p.lits.size = p.header.nLit.toNat ∧
        p.asserts.size = p.header.nAsserts.toNat ∧
        p.lemmas.size = p.header.nLemmas.toNat ∧
        p.dt.size = p.header.nDt.toNat := by
      have h := hwfB; unfold Prob.wellFramedB at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
        h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩
    have hszS : p.sorts.size = (probHdrAt in0).toWire.nSorts.toNat :=
      by rw [← hhdr]; exact hwSizes.1
    have hszSy : p.syms.size = (probHdrAt in0).toWire.nSyms.toNat :=
      by rw [← hhdr]; exact hwSizes.2.1
    have hszN : p.nodes.size = (probHdrAt in0).toWire.nNodes.toNat :=
      by rw [← hhdr]; exact hwSizes.2.2.1
    have hszP : p.pool.size = (probHdrAt in0).toWire.nPool.toNat :=
      by rw [← hhdr]; exact hwSizes.2.2.2.1
    have hszL : p.lits.size = (probHdrAt in0).toWire.nLit.toNat :=
      by rw [← hhdr]; exact hwSizes.2.2.2.2.1
    have hszA : p.asserts.size = (probHdrAt in0).toWire.nAsserts.toNat := by
      rw [← hhdr]; exact hwSizes.2.2.2.2.2.1
    have hszLm : p.lemmas.size = (probHdrAt in0).toWire.nLemmas.toNat := by
      rw [← hhdr]; exact hwSizes.2.2.2.2.2.2.1
    have hszDt : p.dt.size = (probHdrAt in0).toWire.nDt.toNat := by
      rw [← hhdr]; exact hwSizes.2.2.2.2.2.2.2
    -- 1. Sorts
    rcases resolveSortTableMode?_of_raw (mode := mode) (in0 := in0) (sortOff := 64)
        p.sorts.toList #[] (fun k hk => by
          have hk' : k < p.sorts.size := by rwa [Array.length_toList] at hk
          simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList hk']
          have hok := hSorts k (by omega); rw [hpb.1, Nat.zero_add] at hok
          exact ⟨hwSort k hk', hok⟩) with ⟨sorts, hSortsRes, hSortsSz, _, hSortsPack⟩
    simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszS] at hSortsSz
    have hSortsMatch : ExtSortsMatchP in0 [] sorts := by
      intro s hs
      have hlt : s < (probHdrAt in0).toWire.nSorts.toNat := by omega
      rcases hSortsPack s (by simp only [Array.length_toList]; omega) with ⟨hs', hinfo⟩
      simp only [Array.size_empty, Nat.zero_add] at hinfo
      have hsrEq : rawSortRec in0 [] (probHdrAt in0).toWire.nSorts.toNat s =
          sortRecAt in0 (64 + 16 * s) := by unfold rawSortRec; simp only [hlt, ↓reduceIte]
      have hspEq : rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s =
          ((BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).kind <<< 32) |||
            BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).a) := by
        unfold rawSortPack; dsimp only; rw [hsrEq]
      rcases hinfo with ⟨h4, hk4, _, ha, hb, hsArr⟩ | ⟨hne4, hpk⟩
      · exact Or.inl ⟨by rwa [hspEq], by rwa [hsrEq], by rwa [hsrEq], by rwa [hsrEq], by
          simpa only [hsrEq] using hsArr⟩
      · exact Or.inr ⟨by rwa [hspEq], by rwa [hspEq]⟩
    have hNoArr : modeAllowSubExt mode = false →
        ∀ s < sorts.size,
          (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64 := by
      intro hsubF s hs
      have hlt : s < (probHdrAt in0).toWire.nSorts.toNat := by omega
      rcases hSortsPack s (by simp only [Array.length_toList]; omega) with ⟨_, hinfo⟩
      simp only [Array.size_empty, Nat.zero_add] at hinfo
      have hspEq : rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s =
          ((BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).kind <<< 32) |||
            BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).a) := by
        unfold rawSortPack rawSortRec; simp only [hlt, ↓reduceIte]
      rw [hspEq]
      rcases hinfo with ⟨_, _, hsubT, _⟩ | ⟨hne4, _⟩
      · rw [hsubF] at hsubT; exact absurd hsubT Bool.false_ne_true
      · exact hne4
    -- 2. Syms
    rcases resolveSymTableMode?_of_raw (mode := mode) (in0 := in0) hszP
        (fun i hi => by rw [hwPool i hi, hhdr]) hSortsSz p.syms.toList #[]
        (fun _ hy => absurd hy (Nat.not_lt_zero _)) (fun k hk => by
          have hk' : k < p.syms.size := by rwa [Array.length_toList] at hk
          simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList hk']
          have hok := hSyms k (by omega); rw [Nat.zero_add] at hok
          exact ⟨by rw [← hhdr]; exact hwSym k hk', hok⟩) with
      ⟨syms, hSymsRes, hSymsSz, hSymsMatch⟩
    simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszSy] at hSymsSz
    -- 3. Nodes
    rcases validateNodeTableMode?_of_raw (mode := mode) (in0 := in0) hm0 hpb.2.1 hSortsSz hSymsSz
        hszSy (fun y hy => by rw [← hhdr]; exact hwSym y hy) hSortsMatch hNoArr hSymsMatch hszP hszL
        (fun i hi => by rw [hwPool i hi, hhdr]) (fun i hi => by rw [hwLit i hi, hhdr])
        p.nodes.toList #[]
        (by simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszN]
            exact Nat.le_refl _)
        (fun _ hc => absurd hc (Nat.not_lt_zero _))
        (fun k hk => by
          have hk' : k < p.nodes.size := by rwa [Array.length_toList] at hk
          simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList hk']
          have hnr : rawNodeRec in0 [] k =
              nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * k) := by
            unfold rawNodeRec; dsimp only
            simp only [show k < (probHdrAt in0).toWire.nNodes.toNat by omega, ↓reduceIte]
            congr 1; omega
          exact ⟨by rw [hnr, ← hhdr]; exact hwNode k hk', by
            have h1 := hNodes k (by omega)
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1; exact h1⟩) with
      ⟨nodes, hNodesRes, hNodesSz, hNodesMatch⟩
    simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszN] at hNodesSz
    -- 4. Bool asserts & lemmas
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
    -- 5. ROM emptiness when `REQUIRE_NO_ROM`
    have hromReq : modeRequireNoRom mode = true → rom = [] := by
      intro hreq
      have hrb0 : (probHdrAt in0).toWire.romBytes = 0 := hrom0OfReq hreq
      have hlen : in0.length = p.header.layout.totalBytes := by
        have h1 := hpf.2.2.2.2.2.2.2.1; rw [hhdr, hrb0] at *
        change (probHdrAt in0).toWire.layout.totalBytes + 0 = in0.length at h1
        omega
      rw [hromEq, ← hlen, List.drop_length]
    -- 6. DT well-formedness when `ALLOW_DT_QUANT`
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
          have hsymOffEq : (probHdrAt in0).toWire.layout.symOff =
              64 + 16 * (probHdrAt in0).toWire.nSorts.toNat := hpb.2.1
          rw [hsymOffEq, show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat + 16 * y =
              64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + y) by omega] at hsm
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
      unfold validateProbTablesMode?
      simp only [hwfB, Bool.not_true, hSortsRes, hSymsRes, hdtB, hNodesRes, hassOk, hlemOk,
        Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bind.bind, Option.bind, Option.isSome_some]
    · have hdtF : modeAllowDtQuant mode = false := Bool.eq_false_iff.mpr hdtEn
      have hwfQ : ModeWf mode = .qfBasic := modeWf_eq_qf_of_not_allowDt hdtF
      have hndt0 : p.header.nDt = 0 := by rw [hhdr]; exact hdt0OfNoDt hdtF
      rw [hwfQ] at hSortsRes hSymsRes hNodesRes ⊢
      unfold validateProbTablesMode? validateProbTables?
      simp only [resolveSortTableMode?, resolveSymTableMode?,
        validateNodeTableMode?] at hSortsRes hSymsRes hNodesRes
      simp only [hwfB, hndt0, Bool.not_true, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hSortsRes, hSymsRes, hNodesRes, hassOk, hlemOk,
        Bool.and_self, Bind.bind, Option.bind, Option.isSome_some]

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
