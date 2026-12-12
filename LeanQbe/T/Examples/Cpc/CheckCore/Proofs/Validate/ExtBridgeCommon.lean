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
# Shared Mode-Parameterized Decode & Table-Validation Lemmas (`Validate.ExtBridgeCommon`)

Shared `<= std3` lemmas over `(in0, cert, isCert)` backing both `Validate.ExtBridge`
(`PROB`-only `probValidMode_bridge`, `decodeCert_of_rawCertTablesValidMode`) and
`CertModeBridge` (`PROB ‖ CERT` `certTablesValidMode_bridge`).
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

/-! ## 1. Record Wire-Conversion & Combined Table Match Invariants -/

private theorem sortRec_toWire?_of_rawMode {mode : BitVec 64} {sr : CpcSortRec}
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

private theorem symRec_toWire?_of_rawMode {mode : BitVec 64} {bs : List UInt8}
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

public theorem symRec_toWire?_fields {yr : CpcSymRec} {r : SymRec} (h : yr.toWire? = some r) :
    r.retSort = UInt32.ofBitVec yr.ret_sort ∧
    (r.kind = .varSym → (yr.kind_arity &&& 0xFF#32) = 1#32) := by
  dsimp only [CpcSymRec.toWire?, SymRec.ofRaw?, Bind.bind, Option.bind] at h
  cases hsk : SymKind.ofUInt8? (UInt32.ofBitVec yr.kind_arity).toUInt8 with
  | none => rw [hsk] at h; cases h
  | some sk =>
    rw [hsk] at h; cases Option.some.inj h
    refine ⟨rfl, fun hv => ?_⟩
    dsimp only at hv; subst hv
    have hu8 : (UInt32.ofBitVec yr.kind_arity).toUInt8 = 1 := by
      generalize (UInt32.ofBitVec yr.kind_arity).toUInt8 = u at hsk ⊢
      rcases u with ⟨⟨⟨n, _⟩⟩⟩
      rcases n with _ | _ | _ | _ | n <;> first | rfl | cases hsk
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg UInt8.toNat hu8
    change yr.kind_arity.toNat % 256 = 1 at h1
    rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h1

private theorem symKind_beq_iff (a b : SymKind) : (a == b) = true ↔ a = b :=
  ⟨symKind_beq_eq_true, fun h => by subst h; cases a <;> rfl⟩

public theorem modeWf_eq_full_of_allowDt {mode : BitVec 64}
    (h : modeAllowDtQuant mode = true) : ModeWf mode = .fullDtQuant := by
  unfold ModeWf; unfold modeAllowDtQuant at h; simp only [h, ↓reduceIte]

public theorem modeWf_eq_qf_of_not_allowDt {mode : BitVec 64}
    (h : modeAllowDtQuant mode = false) : ModeWf mode = .qfBasic := by
  unfold ModeWf; unfold modeAllowDtQuant at h
  simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem ofNat64_eq_setWidth64 (x : BitVec 32) :
    BitVec.ofNat 64 x.toNat = BitVec.setWidth 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

@[expose] public def ExtSymsMatch (in0 cert : List UInt8) (sorts : Array SmtSort)
    (syms : Array (SymKind × FunSig)) : Prop :=
  ∀ y (hy : y < syms.size),
    let yr := rawSymRec in0 cert y
    let (poolBs, poolOff) := rawSymPoolSlice in0 cert y
    let (sk, fsig) := syms[y]'hy
    ((yr.kind_arity &&& 0xFF#32) = 0#32 → sk = .funSym) ∧
    ((yr.kind_arity &&& 0xFF#32) = 1#32 → sk = .varSym) ∧
    ((yr.kind_arity &&& 0xFF#32) = 2#32 → sk = .ctorSym) ∧
    ((yr.kind_arity &&& 0xFF#32) = 3#32 → sk = .selSym) ∧
    (sk = .varSym → (yr.kind_arity &&& 0xFF#32) = 1#32) ∧
    fsig.args.length = (yr.kind_arity >>> 8).toNat ∧
    (∃ hrs : yr.ret_sort.toNat < sorts.size, fsig.ret = sorts[yr.ret_sort.toNat]'hrs) ∧
    (∀ j (hj : j < fsig.args.length),
      ∃ has : u32AtBytes poolBs (poolOff / 4 + yr.arg_pool_off.toNat + j) < sorts.size,
        fsig.args[j]'hj =
          sorts[u32AtBytes poolBs (poolOff / 4 + yr.arg_pool_off.toNat + j)]'has)

/-! ## 2. Mode-Parameterized Sort & Symbol Table Resolution (`PROB` and `CERT`) -/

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
  rcases sortRec_toWire?_of_rawMode hok with
    ⟨r', hr', hself, ⟨hb0, hbr⟩ | ⟨hsub, hk, ha, hb, hk4, haLt, hbLt⟩⟩
  · rw [hwire] at hr'; cases Option.some.inj hr'
    have hdtCheck : ∀ wf : WfMode,
        (wf = .fullDtQuant ∨ r.kind ≠ .dt) →
        (∃ s, resolveSortRecMode? wf acc r = some s ∧
          (((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a) >>> 32) ≠ 4#64 ∧
          phase1SortPack s =
            some ((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a)) := by
      intro wf hokWf
      rcases hbr with ⟨hk, ha, hkS, haS⟩ | ⟨hk, ha, hkS, haS⟩ | ⟨hk, ha, hkS, haS⟩ |
        ⟨hk, ha, hw1, hwM, hkS⟩ | ⟨hk, ha, hkS⟩ | ⟨hk, ha, hkS, _⟩
      · refine ⟨.bool, ?_, hhi (by rw [hkS]; decide), by rw [hkS, haS]; rfl⟩
        cases wf <;> (
          dsimp only [resolveSortRecMode?, resolveSortRec?]
          rw [hk]; dsimp only; simp [hself, ha, hb0])
      · refine ⟨.int, ?_, hhi (by rw [hkS]; decide), by rw [hkS, haS]; rfl⟩
        cases wf <;> (
          dsimp only [resolveSortRecMode?, resolveSortRec?]
          rw [hk]; dsimp only; simp [hself, ha, hb0])
      · refine ⟨.real, ?_, hhi (by rw [hkS]; decide), by rw [hkS, haS]; rfl⟩
        cases wf <;> (
          dsimp only [resolveSortRecMode?, resolveSortRec?]
          rw [hk]; dsimp only; simp [hself, ha, hb0])
      · refine ⟨.bv sr.a.toNat, ?_, hhi (by rw [hkS]; decide), ?_⟩
        · have hra : r.a.toNat = sr.a.toNat := by rw [ha]; rfl
          cases wf <;> (
            dsimp only [resolveSortRecMode?, resolveSortRec?]
            rw [hk]; dsimp only; simp [hself, hb0, hra, hw1, hwM])
        · dsimp only [phase1SortPack]
          simp only [hw1, hwM, and_self, ↓reduceIte, hkS, Option.some.injEq]
          rw [ofNat64_eq_setWidth64]; rfl
      · refine ⟨.usort sr.a.toNat, ?_, hhi (by rw [hkS]; decide), ?_⟩
        · have hra : r.a.toNat = sr.a.toNat := by rw [ha]; rfl
          cases wf <;> (
            dsimp only [resolveSortRecMode?, resolveSortRec?]
            rw [hk]; dsimp only; simp [hself, hb0, hra])
        · dsimp only [phase1SortPack]
          simp only [sr.a.isLt, ↓reduceIte, hkS, Option.some.injEq]
          rw [ofNat64_eq_setWidth64]; rfl
      · have hwfF : wf = .fullDtQuant := hokWf.resolve_right fun h => absurd hk h
        subst hwfF
        refine ⟨.dt sr.a.toNat, ?_, hhi (by rw [hkS]; decide), ?_⟩
        · have hra : r.a.toNat = sr.a.toNat := by rw [ha]; rfl
          dsimp only [resolveSortRecMode?]
          rw [hk]; dsimp only; simp [hself, hb0, hra]
        · dsimp only [phase1SortPack]
          simp only [sr.a.isLt, ↓reduceIte, hkS, Option.some.injEq]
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
    have hra : r.a.toNat = sr.a.toNat := by rw [ha]; rfl
    have hrb : r.b.toNat = sr.b.toNat := by rw [hb]; rfl
    have hhi4 : (((BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a) >>> 32) =
        4#64 := by rw [bv64_pack_hi32, hk4]; rfl
    refine ⟨.array (acc[sr.a.toNat]'haLt) (acc[sr.b.toNat]'hbLt), ?_,
      Or.inl ⟨hhi4, hk4, hsub, haLt, hbLt, rfl⟩⟩
    cases (ModeWf mode) <;> (
      dsimp only [resolveSortRecMode?, resolveSortRec?]
      rw [hk]; dsimp only; simp [hself, hra, hrb, haLt, hbLt])

public theorem resolveSortTableMode?_of_raw_buf {mode : BitVec 64} {bs : List UInt8}
    {sortOff baseOff : Nat} (rs : List SortRec) (acc : Array SmtSort)
    (hbase : baseOff = acc.size)
    (hrec : ∀ k (hk : k < rs.length),
      (sortRecAt bs (sortOff + 16 * k)).toWire? = some (rs[k]'hk) ∧
      RawOneSortOkMode mode (sortRecAt bs (sortOff + 16 * k)) (acc.size + k)) :
    ∃ out : Array SmtSort,
      resolveSortTableMode? (ModeWf mode) rs acc = some out ∧
      out.size = acc.size + rs.length ∧
      ArrayPrefix acc out ∧
      (∀ k < rs.length,
        let sr := sortRecAt bs (sortOff + 16 * k)
        let sp := (BitVec.setWidth 64 sr.kind <<< 32) ||| BitVec.setWidth 64 sr.a
        ∃ (hs : baseOff + k < out.size),
          (((sp >>> 32) = 4#64 ∧ sr.kind = 4#32 ∧ modeAllowSubExt mode = true ∧
            ∃ (ha : sr.a.toNat < baseOff + k) (hb : sr.b.toNat < baseOff + k),
              out[baseOff + k]'hs =
                .array (out[sr.a.toNat]'(by omega)) (out[sr.b.toNat]'(by omega))) ∨
           ((sp >>> 32) ≠ 4#64 ∧ phase1SortPack (out[baseOff + k]'hs) = some sp))) := by
  subst hbase
  induction rs generalizing acc sortOff with
  | nil =>
    refine ⟨acc, by cases (ModeWf mode) <;> rfl, by simp,
      ⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons r rest ih =>
    have h0 := hrec 0 (Nat.zero_lt_succ _)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h0
    rcases resolveSortRecMode?_of_raw h0.1 h0.2 with ⟨s, hsRes, hsInfo⟩
    have hstep : ∀ wf : WfMode,
        resolveSortRecMode? wf acc r = some s →
        resolveSortTableMode? wf (r :: rest) acc = resolveSortTableMode? wf rest (acc.push s) := by
      intro wf h
      cases wf with
      | qfBasic =>
        dsimp only [resolveSortRecMode?] at h
        dsimp only [resolveSortTableMode?, resolveSortTable?]; rw [h]; cases rest <;> rfl
      | fullDtQuant =>
        dsimp only [resolveSortTableMode?]; rw [h]
    rcases ih (sortOff := sortOff + 16) (acc.push s) (fun k hk => by
      have hk' := hrec (k + 1) (Nat.succ_lt_succ hk)
      simp only [Array.size_push, List.getElem_cons_succ,
        show sortOff + 16 * (k + 1) = sortOff + 16 + 16 * k by omega,
        show acc.size + (k + 1) = acc.size + 1 + k by omega] at hk' ⊢
      exact hk') with ⟨out, houtRes, houtSz, hpfx1, houtNew⟩
    have hpfx0 : ArrayPrefix acc (acc.push s) :=
      ⟨by rw [Array.size_push]; omega, fun i hi => by
        have hi' : i < (acc.push s).size := by rw [Array.size_push]; omega
        rw [Array.getElem?_eq_getElem hi', Array.getElem_push_lt hi]⟩
    have hpfxAll := arrayPrefix_trans hpfx0 hpfx1
    have houtEqAcc : ∀ i (hi : i < acc.size), out[i]'(Nat.lt_of_lt_of_le hi hpfxAll.1) =
        acc[i]'hi := by
      intro i hi
      have h1 := hpfxAll.2 i hi
      rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hpfxAll.1)] at h1
      exact Option.some.inj h1
    refine ⟨out, by rw [hstep _ hsRes]; exact houtRes,
      by simp only [Array.size_push, List.length_cons] at houtSz ⊢; omega,
      hpfxAll, fun k hk => ?_⟩
    cases k with
    | zero =>
      have hsLt : acc.size < out.size := by
        simp only [Array.size_push] at houtSz; omega
      have h1 := hpfx1.2 acc.size (by simp only [Array.size_push]; omega)
      simp only [Array.getElem_push_eq, Array.getElem?_eq_getElem hsLt] at h1
      have houtS : out[acc.size]'hsLt = s := Option.some.inj h1
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨hsLt, ?_⟩
      rcases hsInfo with ⟨h4, hk4, hsub, ha, hb, hsArr⟩ | ⟨hne4, hpk⟩
      · refine Or.inl ⟨h4, hk4, hsub, ha, hb, ?_⟩
        rw [houtS, hsArr, ← houtEqAcc _ ha, ← houtEqAcc _ hb]
      · rw [houtS]; exact Or.inr ⟨hne4, hpk⟩
    | succ k' =>
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have h1 := houtNew k' hk'
      simp only [Array.size_push,
        show sortOff + 16 + 16 * k' = sortOff + 16 * (k' + 1) by omega,
        show acc.size + 1 + k' = acc.size + (k' + 1) by omega] at h1 ⊢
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
      rw [hsid0]; simpa using hplt 0 (Nat.zero_lt_succ _)
    rcases ih (off + 1) (by omega) (fun j hj => by
      have h := hplt (j + 1) (Nat.succ_lt_succ hj)
      rw [show poolWordOff + (off + 1) + j = poolWordOff + off + (j + 1) by omega]
      exact h) with ⟨rest, hrest, hlen, hget⟩
    refine ⟨sorts[localPool[off].toNat]'h0S :: rest, ?_, by simp [hlen], fun j hj => ?_⟩
    · dsimp only [resolvePoolSorts?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left h0Lt, dite_eq_left h0S, hrest]
    · cases j with
      | zero =>
        have hs0 : u32AtBytes poolBs (poolWordOff + off + 0) < sorts.size := by
          rw [Nat.add_zero, ← hsid0]; exact h0S
        refine ⟨hs0, ?_⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq]; congr 1
      | succ j' =>
        rcases hget j' (Nat.lt_of_succ_lt_succ hj) with ⟨hs, hgj⟩
        have hidx : poolWordOff + (off + 1) + j' = poolWordOff + off + (j' + 1) := by omega
        refine ⟨by rwa [← hidx], ?_⟩
        simp only [List.getElem?_cons_succ, hgj, Option.some.injEq]
        congr 1; exact congrArg (u32AtBytes poolBs) hidx

private theorem resolveSymRecMode?_of_raw_buf {mode : BitVec 64} {poolBs : List UInt8}
    {poolWordOff : Nat} {localPool : Array UInt32} {sorts : Array SmtSort}
    {acc : Array (SymKind × FunSig)} {yr : CpcSymRec} {r : SymRec}
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes poolBs (poolWordOff + i)))
    (hwire : yr.toWire? = some r)
    (hok : RawOneSymOkMode mode poolBs poolWordOff localPool.size sorts.size acc.size yr) :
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
        ∃ has : u32AtBytes poolBs (poolWordOff + yr.arg_pool_off.toNat + j) < sorts.size,
          entry.2.args[j]'hj =
            sorts[u32AtBytes poolBs (poolWordOff + yr.arg_pool_off.toNat + j)]'has) := by
  rcases symRec_toWire?_of_rawMode hok with ⟨sk, hr', hskCases⟩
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
      (by rw [hoffN, harEq]; exact hplt) with ⟨argSorts, hresPool, hargLen, hargGet⟩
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
         simp [hselfB, harValid, hkindEq, hfunT, hfunV, hretLtS, hpoolBndL, hresPool])
    · have harU0 : r.arity = 0 := by apply UInt32.toNat_inj.mp; rw [harEq, har0]; rfl
      have harEq0 : (r.arity == 0) = true := by rw [harU0]; rfl
      have harNe0 : (r.arity != 0) = false := by rw [harU0]; rfl
      cases (ModeWf mode) <;>
        (unfold resolveSymRecMode?; try unfold resolveSymRec?
         simp [hselfB, harValid, hkindEq, hvarF, hvarT, harEq0, harNe0, hretLtS, hpoolBndL,
           hresPool])
    · rw [modeWf_eq_full_of_allowDt hdt]; unfold resolveSymRecMode?
      simp [hselfB, harValid, hkindEq, hctV, hretLtS, hpoolBndL, hresPool]
    · rw [modeWf_eq_full_of_allowDt hdt]; unfold resolveSymRecMode?
      simp [hselfB, harValid, hkindEq, hselV, hretLtS, hpoolBndL, hresPool]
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
        sorts[u32AtBytes poolBs (poolWordOff + r.argPoolOff.toNat + j)]'has :=
      Option.some.inj hgj
    refine ⟨by rwa [← hoffN], ?_⟩
    rw [hgj']; congr 1; exact congrArg (u32AtBytes poolBs) (by omega)

public theorem resolveSymTableMode?_of_raw_buf {mode : BitVec 64} {in0 cert poolBs : List UInt8}
    {poolOff : Nat} {localPool : Array UInt32} {sorts : Array SmtSort}
    (hpoolMod : poolOff % 4 = 0)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes poolBs (poolOff / 4 + i)))
    (rs : List SymRec) (acc : Array (SymKind × FunSig))
    (hacc : ExtSymsMatch in0 cert sorts acc)
    (hrec : ∀ k (hk : k < rs.length),
      let yr := rawSymRec in0 cert (acc.size + k)
      rawSymPoolSlice in0 cert (acc.size + k) = (poolBs, poolOff) ∧
      yr.toWire? = some (rs[k]'hk) ∧
      RawOneSymOkMode mode poolBs (poolOff / 4) localPool.size sorts.size (acc.size + k) yr) :
    ∃ out : Array (SymKind × FunSig),
      resolveSymTableMode? (ModeWf mode) localPool sorts rs acc = some out ∧
      out.size = acc.size + rs.length ∧
      ExtSymsMatch in0 cert sorts out := by
  have _ := hpoolMod
  induction rs generalizing acc with
  | nil => exact ⟨acc, by cases (ModeWf mode) <;> rfl, by simp, hacc⟩
  | cons r rest ih =>
    have h0 := hrec 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rcases h0 with ⟨hslice0, hw0, hok0⟩
    rcases resolveSymRecMode?_of_raw_buf hpool hw0 hok0 with
      ⟨entry, hres, hk0, hk1, hk2, hk3, hvar, hlen, hret, hargs⟩
    have hstep : ∀ wf : WfMode,
        resolveSymRecMode? wf localPool sorts acc r = some entry →
        resolveSymTableMode? wf localPool sorts (r :: rest) acc =
          resolveSymTableMode? wf localPool sorts rest (acc.push entry) := by
      intro wf h
      cases wf with
      | qfBasic =>
        dsimp only [resolveSymRecMode?] at h
        dsimp only [resolveSymTableMode?, resolveSymTable?]; rw [h]; cases rest <;> rfl
      | fullDtQuant =>
        dsimp only [resolveSymTableMode?]; rw [h]
    have hacc' : ExtSymsMatch in0 cert sorts (acc.push entry) := by
      intro y hy; rw [Array.size_push] at hy
      by_cases hlt : y < acc.size
      · simp only [Array.getElem_push_lt hlt]; exact hacc y hlt
      · have heq : y = acc.size := by omega
        subst heq; simp only [Array.getElem_push_eq]
        rw [hslice0]
        exact ⟨hk0, hk1, hk2, hk3, hvar, hlen, hret, hargs⟩
    rcases ih (acc.push entry) hacc' (fun k hk => by
      have hk' := hrec (k + 1) (Nat.succ_lt_succ hk)
      simp only [Array.size_push, List.getElem_cons_succ,
        show acc.size + 1 + k = acc.size + (k + 1) by omega] at hk' ⊢
      exact hk') with ⟨out, houtRes, houtSz, houtM⟩
    exact ⟨out, by rw [hstep _ hres]; exact houtRes,
      by simp only [Array.size_push, List.length_cons] at houtSz ⊢; omega, houtM⟩

/-! ## 3. Mode-Parameterized Operator & Node Table Validation (`PROB ‖ CERT`) -/

private theorem extNodesMatchP_push_nonLitVar_buf {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo} {info : ValidNodeInfo}
    (hacc : ExtNodesMatchP in0 cert sorts acc)
    (hsid : (rawNodeRec in0 cert acc.size).sort_id.toNat < sorts.size)
    (hsort : info.sort = sorts[(rawNodeRec in0 cert acc.size).sort_id.toNat]'hsid)
    (hnotLit : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64)
    (hnotVar : ¬ RawIsVarSymNode in0 cert acc.size) :
    ExtNodesMatchP in0 cert sorts (acc.push info) :=
  extNodesMatchP_push hacc hsid hsort
    (fun hne => absurd hnotLit hne)
    (fun hlt => by rw [hnotLit] at hlt; exact absurd hlt (by decide))
    (fun h => absurd h hnotVar)

private theorem rawSortMatchExact_of_mode_buf {mode : BitVec 64} {in0 cert : List UInt8}
    {sorts : Array SmtSort} {sid1 sid2 : Nat}
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hsid1 : sid1 < sorts.size)
    (hm : RawSortMatchMode mode in0 cert (probHdrAt in0).toWire.nSorts.toNat sid1 sid2) :
    RawSortMatchExact in0 cert (probHdrAt in0).toWire.nSorts.toNat sid1 sid2 := by
  unfold RawSortMatchMode at hm
  cases hsub : modeAllowSubExt mode
  · rw [hsub] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    exact ⟨hm, fun h4 => absurd h4 (hnoArr hsub sid1 hsid1)⟩
  · rw [hsub] at hm; simp only [↓reduceIte] at hm; exact hm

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
  | nil => cases domSorts with | nil => rfl | cons _ _ => simp at hlen
  | cons a rest ih =>
    cases domSorts with
    | nil => simp at hlen
    | cons d ds =>
      rcases hmatch 0 (Nat.zero_lt_succ _) with ⟨hc0, hs0⟩
      simp only [List.getElem_cons_zero] at hc0 hs0
      dsimp only [symAppArgsMatchB]; rw [dite_eq_left hc0]
      simp only [hs0, beq_self_eq_true, Bool.true_and]
      exact ih ds (by simpa using hlen) (fun j hj => hmatch (j + 1) (Nat.succ_lt_succ hj))

private instance : LawfulBEq NodeOp where
  eq_of_beq {a b} h :=
    have hidx : a.ctorIdx = b.ctorIdx := _root_.of_decide_eq_true h
    (NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat hidx).trans (NodeOp.ofNat_ctorIdx b))
  rfl {a} := by change decide (a.ctorIdx = a.ctorIdx) = true; simp

private theorem nodeOp_beq_dtTester_false {op : NodeOp} (h : op ≠ .dtTester) :
    (op == .dtTester) = false := beq_false_of_ne h

private theorem nodeOp_beq_dtUpdater_false {op : NodeOp} (h : op ≠ .dtUpdater) :
    (op == .dtUpdater) = false := beq_false_of_ne h

private theorem validateNodeRecMode?_sym_of_raw_buf {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec} {nr : CpcNodeRec}
    (hsymsSz : syms.size = rawSymBound isCert in0 cert)
    (hsymRecsSz : symRecs.size = rawSymBound isCert in0 cert)
    (hsymRecs : ∀ y (hy : y < symRecs.size),
      (rawSymRec in0 cert y).toWire? = some (symRecs[y]'hy))
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hsyms : ExtSymsMatch in0 cert sorts syms)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hpoolSz : localPool.size = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + i)))
    (hnr : rawNodeRec in0 cert acc.size = nr)
    (hsortLt : r.sortId.toNat < sorts.size)
    (ha0Eq : r.a0 = UInt32.ofBitVec nr.a0) (ha1Eq : r.a1 = UInt32.ofBitVec nr.a1)
    (hsidEq : r.sortId = UInt32.ofBitVec nr.sort_id)
    (hopEq : r.op = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat)
    (har5Eq : (nr.op_ar >>> 16) = 5#32 → r.ar = .symRef)
    (har6Eq : (nr.op_ar >>> 16) = 6#32 → r.ar = .symApp)
    (har56 : (nr.op_ar >>> 16) = 5#32 ∨ (nr.op_ar >>> 16) = 6#32)
    (hsymOk : RawNodeSymOkMode mode isCert in0 cert acc.size) :
    ∃ info : ValidNodeInfo,
      validateNodeRecMode? (ModeWf mode) localPool localLits sorts syms symRecs acc r = some info ∧
      ExtNodesMatchP in0 cert sorts (acc.push info) := by
  have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hsidN : r.sortId.toNat = nr.sort_id.toNat := by rw [hsidEq]; rfl
  have hsidSelfLt : (rawNodeRec in0 cert acc.size).sort_id.toNat < sorts.size := by
    rw [hnr, ← hsidN]; exact hsortLt
  have hselfSortEq : sorts[r.sortId.toNat]'hsortLt =
      sorts[(rawNodeRec in0 cert acc.size).sort_id.toNat]'hsidSelfLt := by
    congr 1; rw [hnr]; exact hsidN
  have hnotLitNat (hne4 : (nr.op_ar >>> 16) ≠ 4#32) :
      rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
    unfold rawNodeNatLitCode; dsimp only; simp [hnr, hne4]
  rcases hrl : rawLocalPoolLit isCert in0 cert with ⟨poolBs, poolOff, nPool, litOff, nLit⟩
  unfold RawNodeSymOkMode at hsymOk
  rw [hrl, hnr] at hsymOk
  rw [hrl] at hpoolSz hpool
  dsimp only at hsymOk hpoolSz hpool
  rcases hsymOk with
    ⟨har5, hop0, ha1_0, ha0Lt, harYr0, hvarSort, hretM⟩ |
    ⟨harNe5, hop1, ha1Ge2, ha01Le, hsymLt, hskOk, harYrEq, hretM, hplt, hargM⟩
  · have harEq5 : r.ar = .symRef := har5Eq har5
    have hrOp : r.op = 0x0000 := by rw [hopEq, hop0]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .symRef := by rw [hrOp]; rfl
    have hrA1 : r.a1 = 0 := by rw [ha1Eq, ha1_0]; rfl
    have hsymLt' : r.a0.toNat < syms.size := by omega
    have hsm := hsyms r.a0.toNat hsymLt'
    dsimp only at hsm
    rcases hsm with ⟨_, hk1, _, _, hvarInv, hargsLen, ⟨hrs, hretEq⟩, _⟩
    have hargsNil : (syms[r.a0.toNat]'hsymLt').2.args.isEmpty = true := by
      rw [List.isEmpty_iff_length_eq_zero, hargsLen, ha0N, harYr0]; rfl
    have hretSortEq : (syms[r.a0.toNat]'hsymLt').2.ret = sorts[r.sortId.toNat]'hsortLt := by
      rw [hretEq]
      exact extSortsMatchP_eq_of_matchExact hsorts hrs hsortLt
        (by rw [ha0N, hsidN]; exact rawSortMatchExact_of_mode_buf hnoArr (by rwa [← ha0N]) hretM)
    let vId? := if (syms[r.a0.toNat]'hsymLt').1 == .varSym then some r.a0.toNat else none
    have hvarSortOk :
        (if (syms[r.a0.toNat]'hsymLt').1 == .varSym then
          match symRecs[r.a0.toNat]? with | some sr => sr.retSort == r.sortId | none => false
        else true) = true := by
      by_cases hvs : (syms[r.a0.toNat]'hsymLt').1 = .varSym
      · have hvb : ((syms[r.a0.toNat]'hsymLt').1 == .varSym) = true :=
          (symKind_beq_iff _ _).mpr hvs
        simp only [hvb, ↓reduceIte]
        have hyLtR : r.a0.toNat < symRecs.size := by omega
        rw [Array.getElem?_eq_getElem hyLtR]
        have hwr := hsymRecs r.a0.toNat hyLtR
        have hretRec := (symRec_toWire?_fields hwr).1
        have hretEq' : (rawSymRec in0 cert nr.a0.toNat).ret_sort = nr.sort_id :=
          hvarSort (by rw [← ha0N]; exact hvarInv hvs)
        dsimp only; rw [hretRec, ha0N, hretEq', hsidEq]; exact beq_self_eq_true _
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
          rcases hvs with ⟨_, _, hka1⟩; rw [hnr, ← ha0N] at hka1
          have hskV : (syms[r.a0.toNat]'hsymLt').1 = .varSym := hk1 hka1
          have hvb : ((syms[r.a0.toNat]'hsymLt').1 == .varSym) = true :=
            (symKind_beq_iff _ _).mpr hskV
          simp only [vId?, hvb, ↓reduceIte, Option.isSome_some])⟩
    have hopNeRef : (NodeOp.symRef != NodeOp.symRef) = false := by decide
    cases (ModeWf mode)
    · dsimp only [validateNodeRecMode?, validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq5]; dsimp only
      simp only [hrA1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [dite_eq_left hsymLt']
      simp only [hargsNil, hretSortEq, beq_self_eq_true, Bool.true_and, ↓reduceIte, vId?]
    · dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq5]; dsimp only
      simp only [hrA1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [dite_eq_left hsymLt']
      simp only [hargsNil, hretSortEq, beq_self_eq_true, Bool.and_true, vId?]
      exact ite_eq_left_iff.mpr fun h => absurd hvarSortOk h
  · have harEq6 : r.ar = .symApp := by
      rcases har56 with h5 | h6
      · exact absurd h5 harNe5
      · exact har6Eq h6
    have hrOp : r.op = 0x0001 := by rw [hopEq, hop1]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .symApp := by rw [hrOp]; rfl
    have hOff : r.a0.toNat < localPool.size := by omega
    let symId := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat)
    have hsymIdEq : localPool[r.a0.toNat].toNat = symId := by
      rw [hpool r.a0.toNat hOff, ha0N, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hsymLt' : symId < syms.size := by omega
    have hsm := hsyms symId hsymLt'
    rcases hps : rawSymPoolSlice in0 cert symId with ⟨symPoolBs, symPoolOff⟩
    dsimp only at hsm
    rw [hps] at hsm hargM
    rcases hsm with ⟨hk0, _, hk2, hk3, _, hargsLen, ⟨hrs, hretEq⟩, hargSorts⟩
    have hretSortEq : (syms[symId]'hsymLt').2.ret = sorts[r.sortId.toNat]'hsortLt := by
      rw [hretEq]
      exact extSortsMatchP_eq_of_matchExact hsorts hrs hsortLt
        (by rw [hsidN]; exact rawSortMatchExact_of_mode_buf hnoArr hrs hretM)
    have hext := extractPoolChildren?_of_rawPoolLt (poolOff / 4)
      hpool (nr.a1.toNat - 1) (nr.a0.toNat + 1) acc.size (by omega)
      (by simpa only [Nat.add_assoc] using hplt)
    let argIds := (List.range (nr.a1.toNat - 1)).map fun j =>
      u32AtBytes poolBs (poolOff / 4 + (nr.a0.toNat + 1) + j)
    have hmatchArgs : symAppArgsMatchB acc argIds (syms[symId]'hsymLt').2.args = true := by
      apply symAppArgsMatchB_of_raw_ext argIds _
        (by simp only [argIds, List.length_map, List.length_range, hargsLen]; exact harYrEq.symm)
      intro j hj
      have hjC : j < nr.a1.toNat - 1 := by simpa [argIds] using hj
      have hcidLt : u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1 + j) < acc.size :=
        hplt j hjC
      rcases hargSorts j (by rw [hargsLen, harYrEq]; exact hjC) with ⟨has, hdomEq⟩
      have hspJ := hargM j hjC
      have hcidEq : argIds[j]'hj = u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1 + j) := by
        simp [argIds, Nat.add_assoc]
      refine ⟨by rw [hcidEq]; exact hcidLt, ?_⟩
      have haccEq : acc[argIds[j]'hj]'(by rw [hcidEq]; exact hcidLt) =
          acc[u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1 + j)]'hcidLt := by congr 1
      rcases (hnodes _ hcidLt).1 with ⟨hsidC, hsortC⟩
      rw [haccEq, hsortC, hdomEq]
      exact extSortsMatchP_eq_of_matchExact hsorts hsidC has
        (rawSortMatchExact_of_mode_buf hnoArr hsidC hspJ)
    have hkindOk :
        (match ModeWf mode with
         | .qfBasic => (syms[symId]'hsymLt').1 == .funSym
         | .fullDtQuant => (syms[symId]'hsymLt').1 == .funSym ||
             (syms[symId]'hsymLt').1 == .ctorSym || (syms[symId]'hsymLt').1 == .selSym) = true := by
      rcases hskOk with h0 | ⟨hdt, h2 | h3⟩
      · have hsk0 : (syms[symId]'hsymLt').1 = .funSym := hk0 h0
        cases (ModeWf mode) <;> simp [hsk0] <;> decide
      · rw [modeWf_eq_full_of_allowDt hdt]; simp [hk2 h2]; decide
      · rw [modeWf_eq_full_of_allowDt hdt]; simp [hk3 h3]; decide
    have hnotVar : ¬ RawIsVarSymNode in0 cert acc.size := by
      intro hv; have h1 := hv.1; rw [hnr] at h1; exact harNe5 (by rw [h1]; decide)
    refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
      extNodesMatchP_push_nonLitVar_buf hnodes hsidSelfLt hselfSortEq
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
      dsimp only [validateNodeRecMode?, validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq6]; dsimp only
      simp only [hopNeApp, Bool.false_or, hlenNe, decide_false, hpoolLe, Bool.false_eq_true,
        ↓reduceIte, hOff, ↓reduceDIte, hsymIdEq, hsymLt', hskNe, hlenB, hretB]
      rw [hextR]; dsimp only [bind, Bind.bind, Option.bind]; rw [ite_eq_left hmatchArgs]
    · rw [hwf] at hkindOk
      dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq6]; dsimp only
      simp only [hopNeApp, Bool.false_or, hlenNe, decide_false, hpoolLe, Bool.false_eq_true,
        ↓reduceIte, hOff, ↓reduceDIte, hsymIdEq, hsymLt', hkindOk, Bool.not_true, hlenB, hretB]
      rw [hextR]; dsimp only [bind, Bind.bind, Option.bind]; rw [ite_eq_left hmatchArgs]

private theorem validateNodeRecMode?_dtQuant_of_raw_buf {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec} {nr : CpcNodeRec}
    (hsymsSz : syms.size = rawSymBound isCert in0 cert)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hsyms : ExtSymsMatch in0 cert sorts syms)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hpoolSz : localPool.size = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + i)))
    (hnr : rawNodeRec in0 cert acc.size = nr)
    (hsortLt : r.sortId.toNat < sorts.size)
    (hsidN : r.sortId.toNat = nr.sort_id.toNat)
    (ha0Eq : r.a0 = UInt32.ofBitVec nr.a0) (ha1Eq : r.a1 = UInt32.ofBitVec nr.a1)
    (hopEq : r.op = UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat)
    (har2Eq : (nr.op_ar >>> 16) = 2#32 → r.ar = .inline2)
    (har3Eq : (nr.op_ar >>> 16) = 3#32 → r.ar = .pooled)
    (harLe3 : (nr.op_ar >>> 16).toNat ≤ 3)
    (hdtM : modeAllowDtQuant mode = true)
    (hdtq : RawNodeDtQuantOk isCert in0 cert acc.size) :
    ∃ info : ValidNodeInfo,
      validateNodeRecMode? (ModeWf mode) localPool localLits sorts syms symRecs acc r = some info ∧
      ExtNodesMatchP in0 cert sorts (acc.push info) := by
  have hwfF : ModeWf mode = .fullDtQuant := modeWf_eq_full_of_allowDt hdtM
  have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hsidSelfLt : (rawNodeRec in0 cert acc.size).sort_id.toNat < sorts.size := by
    rw [hnr, ← hsidN]; exact hsortLt
  have hselfSortEq : sorts[r.sortId.toNat]'hsortLt =
      sorts[(rawNodeRec in0 cert acc.size).sort_id.toNat]'hsidSelfLt := by
    congr 1; rw [hnr]; exact hsidN
  have hdPackOf (hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
      nr.sort_id.toNat >>> 32) ≠ 4#64) :
      phase1SortPack (sorts[r.sortId.toNat]'hsortLt) =
        some (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat) := by
    have h1 := extSortsMatchP_nonArray hsorts hsortLt (by rwa [hsidN])
    simpa only [hsidN] using h1
  have hnotLitNat : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
    unfold rawNodeNatLitCode; dsimp only
    have hne4 : (nr.op_ar >>> 16) ≠ 4#32 :=
      fun h => by rw [h] at harLe3; exact absurd harLe3 (by decide)
    simp [hnr, hne4]
  have hnotVar : ¬ RawIsVarSymNode in0 cert acc.size := by
    intro hv; have h1 := hv.1; rw [hnr] at h1
    have h5 : (nr.op_ar >>> 16) = 5#32 := by rw [h1]; decide
    rw [h5] at harLe3; exact absurd harLe3 (by decide)
  rcases hrl : rawLocalPoolLit isCert in0 cert with ⟨poolBs, poolOff, nPool, litOff, nLit⟩
  unfold RawNodeDtQuantOk at hdtq
  rw [hrl, hnr] at hdtq
  rw [hrl] at hpoolSz hpool
  dsimp only at hdtq hpoolSz hpool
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
    have hsm := hsyms r.a0.toNat hsymLt'
    dsimp only at hsm
    rcases hsm with ⟨_, _, hk2, _, _, _, ⟨hrs, hretEq⟩, _⟩
    have hretPack : phase1SortPack (syms[r.a0.toNat]'hsymLt').2.ret =
        some (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
          (rawSymRec in0 cert nr.a0.toNat).ret_sort.toNat) := by
      have h1 := extSortsMatchP_nonArray hsorts hrs (by rw [ha0N, hdtTag]; decide)
      rw [← hretEq] at h1; exact h1.trans (by rw [ha0N])
    rcases (phase1SortPack_dt_tag_iff hretPack).mp hdtTag with ⟨d, _, hretDt, _, _⟩
    have hscrDt : acc[r.a1.toNat].sort = .dt d := by
      have h1 := extNodesMatchP_nonArray_spack hsorts hnodes ha1Lt
        (by rw [hsp1, hdtTag]; decide)
      rw [hsp1] at h1
      have h2 : acc[r.a1.toNat]'ha1LtA = acc[nr.a1.toNat]'ha1Lt := by congr 1
      rw [h2]; exact (phase1SortPack_inj h1 hretPack).trans hretDt
    have hskC : (syms[r.a0.toNat]'hsymLt').1 = .ctorSym := hk2 (by rwa [ha0N])
    refine ⟨{ sort := .bool }, ?_,
      extNodesMatchP_push_nonLitVar_buf hnodes hsidSelfLt (hdEq.symm.trans hselfSortEq)
        hnotLitNat hnotVar⟩
    rcases hsp : syms[r.a0.toNat]'hsymLt' with ⟨sk, sig⟩
    rw [hsp] at hskC hretDt; dsimp only at hskC hretDt; subst hskC
    rw [hwfF]; dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
    rw [dite_eq_left hsortLt, hopSome, harEq2]; dsimp only
    rw [dite_eq_left ha1LtA, Array.getElem?_eq_getElem hsymLt', hsp, hscrDt]; dsimp only
    simp only [hretDt, hdEq, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · have harEq3 : r.ar = .pooled := har3Eq har3
    have hrOp : r.op = 0x00A4 := by rw [hopEq, hopU]; rfl
    have hopSome : NodeOp.ofUInt16? r.op = some .dtUpdater := by rw [hrOp]; rfl
    have ha1N3 : r.a1.toNat = 3 := by rw [ha1N, ha1_3]; rfl
    have h02Lt : r.a0.toNat + 2 < localPool.size := by omega
    let selSym := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat)
    let scrut := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 1)
    let newVal := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + 2)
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
    have hsm := hsyms selSym hsymLt'
    rcases hps : rawSymPoolSlice in0 cert selSym with ⟨symPoolBs, symPoolOff⟩
    dsimp only at hsm
    rw [hps] at hsm hargSp
    rcases hsm with ⟨_, _, _, hk3, _, hargsLen, ⟨hrs, hretEq⟩, hargSorts⟩
    have hlen1 : (syms[selSym]'hsymLt').2.args.length = 1 := by
      rw [hargsLen, har1]; rfl
    have hscrPk := extNodesMatchP_nonArray_spack hsorts hnodes hscrLt (by rw [hdtTag]; decide)
    rcases (phase1SortPack_dt_tag_iff hscrPk).mp hdtTag with ⟨d, _, hscrDt, _, _⟩
    have hdDt : sorts[r.sortId.toNat]'hsortLt = .dt d :=
      (phase1SortPack_inj (by have h := hdPackOf (by rw [hdScr, hdtTag]; decide); rwa [hdScr] at h)
        hscrPk).trans hscrDt
    have harg0Eq : (syms[selSym]'hsymLt').2.args = [.dt d] := by
      rcases hargSorts 0 (by omega) with ⟨has, hdomEq⟩
      have h0Dt : (syms[selSym]'hsymLt').2.args[0]'(by omega) = .dt d := by
        have h1 := extSortsMatchP_nonArray hsorts has
          (by rw [Nat.add_zero, hargSp, hdtTag]; decide)
        rw [← hdomEq] at h1; rw [Nat.add_zero] at h1
        exact (phase1SortPack_inj (by rwa [hargSp] at h1) hscrPk).trans hscrDt
      cases haL : (syms[selSym]'hsymLt').2.args with
      | nil => simp [haL] at hlen1
      | cons a rest =>
        cases rest with
        | cons _ _ => simp [haL] at hlen1
        | nil => simp only [haL, List.getElem_cons_zero] at h0Dt; simp [h0Dt]
    have hretVal : (syms[selSym]'hsymLt').2.ret = acc[newVal].sort := by
      rcases (hnodes newVal hnvLt).1 with ⟨hsidNv, hsortNv⟩
      rw [hretEq, hsortNv]
      exact extSortsMatchP_eq_of_matchExact hsorts hrs hsidNv hretExact
    have hskS : (syms[selSym]'hsymLt').1 = .selSym := hk3 hselK
    refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
      extNodesMatchP_push_nonLitVar_buf hnodes hsidSelfLt hselfSortEq hnotLitNat hnotVar⟩
    rcases hsp : syms[selSym]'hsymLt' with ⟨sk, sig⟩
    rw [hsp] at hskS harg0Eq hretVal; dsimp only at hskS harg0Eq hretVal; subst hskS
    rw [hwfF]; dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
    rw [dite_eq_left hsortLt, hopSome, harEq3]; dsimp only
    simp only [ha1N3, bne_self_eq_false, Bool.false_or,
      show ¬ (localPool.size < r.a0.toNat + 3) by omega, decide_false, Bool.false_eq_true,
      ↓reduceIte, h02Lt, ↓reduceDIte, hp0, hp1, hp2]
    dsimp only [scrut, newVal] at hscrDt hretVal ⊢
    rw [dite_eq_left hscrLt, dite_eq_left hnvLt, Array.getElem?_eq_getElem hsymLt', hsp, hscrDt]
    dsimp only
    simp only [harg0Eq, hretVal, hdDt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · have harEq3 : r.ar = .pooled := har3Eq har3
    have hdEq : sorts[r.sortId.toNat]'hsortLt = .bool :=
      (phase1SortPack_eq_bool_iff (hdPackOf (by rw [hdB]; decide))).mp hdB
    have hext := extractPoolChildren?_of_rawPoolLt (poolOff / 4)
      hpool nr.a1.toNat nr.a0.toNat acc.size (by omega) hplt
    let chs := (List.range nr.a1.toNat).map fun j =>
      u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + j)
    let vars := (List.range (nr.a1.toNat - 1)).map fun j =>
      u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + j)
    let body := u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + (nr.a1.toNat - 1))
    have hchsEq : chs = vars ++ [body] := by
      dsimp only [chs, vars, body]
      conv => lhs; rw [show nr.a1.toNat = (nr.a1.toNat - 1) + 1 by omega]
      rw [List.range_succ, List.map_append]; rfl
    have hspIL : splitInitLast? chs = some (vars, body) := by
      rw [hchsEq]; exact splitInitLast?_snoc vars body (by
        intro hz; have := congrArg List.length hz; simp [vars] at this; omega)
    have hvarsNe : vars.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]; intro hz
      have := congrArg List.length hz; simp [vars] at this; omega
    have hallVars : allVarSymNodesB acc vars = true := by
      have aux : ∀ vs : List Nat,
          (∀ v ∈ vs, ∃ hv : v < acc.size, (acc[v]'hv).varSymId?.isSome = true) →
          allVarSymNodesB acc vs = true := by
        intro vs; induction vs with
        | nil => intro _; rfl
        | cons v tl ih =>
          intro h
          rcases h v List.mem_cons_self with ⟨hv, hvs⟩
          dsimp only [allVarSymNodesB]; rw [dite_eq_left hv]; simp only [hvs, Bool.true_and]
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
        rcases hopFE with rfl | rfl <;>
          (dsimp only [checkOpTypingB]
           simp only [show ¬ (chs.length < 2) by simp [chs]; omega, ↓reduceIte,
             hspIL, hvarsNe, Bool.not_false, Bool.true_and, hallVars, hbodyLt, ↓reduceDIte,
             hbodyBool, beq_self_eq_true])
      have hnb : isBinderNodeOp op = true := by rcases hopFE with rfl | rfl <;> rfl
      have hno : isNonOpNodeTag op = false := by rcases hopFE with rfl | rfl <;> rfl
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq3]; dsimp only
      simp only [hno, hnb, ↓reduceIte, ha1N, ha0N, show 2 ≤ nr.a1.toNat from ha1Ge2, decide_true,
        Bool.not_true, show ¬ (localPool.size < nr.a0.toNat + nr.a1.toNat) by omega, decide_false,
        Bool.or_self, Bool.false_eq_true]
      rw [hext]; dsimp only [bind, Bind.bind, Option.bind]
      change (if checkOpTypingB acc op chs (sorts[r.sortId.toNat]'hsortLt) = true then _
        else none) = _
      rw [hdEq, ite_eq_left hchk]
    rcases hopQ with hA0 | hA1
    · have hopSome : NodeOp.ofUInt16? r.op = some .forallOp := by rw [hopEq, hA0]; rfl
      refine ⟨{ sort := .bool }, ?_,
        extNodesMatchP_push_nonLitVar_buf hnodes hsidSelfLt (hdEq.symm.trans hselfSortEq)
          hnotLitNat hnotVar⟩
      rw [hwfF]; dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq3]; exact hvalB .forallOp (Or.inl rfl) hopSome
    · have hopSome : NodeOp.ofUInt16? r.op = some .existsOp := by rw [hopEq, hA1]; rfl
      refine ⟨{ sort := .bool }, ?_,
        extNodesMatchP_push_nonLitVar_buf hnodes hsidSelfLt (hdEq.symm.trans hselfSortEq)
          hnotLitNat hnotVar⟩
      rw [hwfF]; dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSome, harEq3]; exact hvalB .existsOp (Or.inr rfl) hopSome

private theorem validateNodeRecMode?_op_of_raw_buf {mode : BitVec 64}
    {in0 cert poolBs : List UInt8} {poolOff nPool : Nat}
    {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec} {nr : CpcNodeRec}
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hpoolSz : localPool.size = nPool)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes poolBs (poolOff / 4 + i)))
    (hnr : rawNodeRec in0 cert acc.size = nr)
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
        nr.a0.toNat + nr.a1.toNat ≤ nPool ∧
        RawPoolLt poolBs (poolOff / 4 + nr.a0.toNat) nr.a1.toNat acc.size))
    (hopCases :
      let op := nr.op_ar &&& 0xFFFF#32
      let declSp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat
      let children := rawOpChildren poolBs (poolOff / 4) nr
      if modeAllowSubExt mode then
        ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) ∧
           RawOpCoreOk in0 cert children op declSp ∧
           RawOpCoreArrGuardOk in0 cert children op declSp nr.sort_id.toNat ∨
         ((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) ∧
           RawOpIntOk in0 cert children op declSp ∨
         (((0x0030 ≤ op.toNat ∧ op.toNat ≤ 0x003D) ∨ op = 0x0093#32) ∧
           modeAllowReal mode = true ∧ RawOpRealOk in0 cert children op declSp) ∨
         ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) ∧
           RawOpBvIdxOk in0 cert children op declSp ∨
         (0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
           ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) ∧
           RawOpBvSimpleOk in0 cert children op declSp ∨
         ((0x0080 ≤ op.toNat ∧ op.toNat ≤ 0x0082) ∨ op = 0x0094#32) ∧
           RawOpArrayOk in0 cert children op nr.sort_id.toNat)
      else
        ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) ∧ RawOpCoreOk in0 cert children op declSp ∨
         ((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) ∧
           RawOpIntOk in0 cert children op declSp ∨
         (((0x0030 ≤ op.toNat ∧ op.toNat ≤ 0x003D) ∨ op = 0x0093#32) ∧
           modeAllowReal mode = true ∧ RawOpRealOk in0 cert children op declSp) ∨
         ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) ∧
           RawOpBvIdxOk in0 cert children op declSp ∨
         (0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
           ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) ∧
           RawOpBvSimpleOk in0 cert children op declSp)) :
    ∃ info : ValidNodeInfo,
      validateNodeRecMode? (ModeWf mode) localPool localLits sorts syms symRecs acc r = some info ∧
      ExtNodesMatchP in0 cert sorts (acc.push info) := by
  have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
  have hnrSidLt : nr.sort_id.toNat < sorts.size := by omega
  have hsidSelfLt : (rawNodeRec in0 cert acc.size).sort_id.toNat < sorts.size := by
    rw [hnr]; exact hnrSidLt
  have hselfSortEq : sorts[r.sortId.toNat]'hsortLt =
      sorts[(rawNodeRec in0 cert acc.size).sort_id.toNat]'hsidSelfLt := by
    congr 1; rw [hnr]; exact hsidN
  have hnrSortEq : sorts[nr.sort_id.toNat]'hnrSidLt = sorts[r.sortId.toNat]'hsortLt := by
    congr 1; exact hsidN.symm
  have hnotLitNat : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
    unfold rawNodeNatLitCode; dsimp only
    have hne4 : (nr.op_ar >>> 16) ≠ 4#32 :=
      fun h => by rw [h] at harLe3; exact absurd harLe3 (by decide)
    simp [hnr, hne4]
  have hnotVar : ¬ RawIsVarSymNode in0 cert acc.size := by
    intro hv; have h1 := hv.1; rw [hnr] at h1
    have h5 : (nr.op_ar >>> 16) = 5#32 := by rw [h1]; decide
    rw [h5] at harLe3; exact absurd harLe3 (by decide)
  let children := rawOpChildren poolBs (poolOff / 4) nr
  have hchLt : ∀ c ∈ children, c < acc.size := by
    intro c hc; unfold children rawOpChildren at hc; rw [List.mem_map] at hc
    rcases hc with ⟨k, hkR, rfl⟩; rw [List.mem_range] at hkR
    rcases harShape with ⟨h0, _, _⟩ | ⟨h1, ha0, _⟩ | ⟨h2, ha0, ha1⟩ | ⟨h3, _, _, hplt⟩
    · simp [h0] at hkR
    · simp only [h1, show (1#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte] at hkR
      have hk0 : k = 0 := by change k < 1 at hkR; omega
      subst hk0; simp [rawOpChildAt, h1, ha0]
    · simp only [h2, show (2#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte] at hkR
      have hk01 : k = 0 ∨ k = 1 := by change k < 2 at hkR; omega
      rcases hk01 with rfl | rfl <;> simp [rawOpChildAt, h2, ha0, ha1]
    · simp only [h3, ↓reduceIte] at hkR
      have h1 := hplt k hkR
      simpa [rawOpChildAt, h3, Nat.add_assoc, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] using h1
  have hOpRes : ∃ op : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat (nr.op_ar &&& 0xFFFF#32).toNat) = some op ∧
      isNonOpNodeTag op = false ∧ isBinderNodeOp op = false ∧
      checkOpTypingB acc op children (sorts[r.sortId.toNat]'hsortLt) = true := by
    rw [← hnrSortEq]
    dsimp only at hopCases
    cases hsub : modeAllowSubExt mode
    · rw [hsub] at hopCases; simp only [Bool.false_eq_true, ↓reduceIte] at hopCases
      have hguardVac : RawOpCoreArrGuardOk in0 cert children (nr.op_ar &&& 0xFFFF#32)
          (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat)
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
  have hneT : op ≠ .dtTester := by intro h; subst h; cases hchk
  have hneU : op ≠ .dtUpdater := by intro h; subst h; cases hchk
  have hvalQ : validateNodeRec? localPool localLits sorts syms acc r =
      some { sort := sorts[r.sortId.toNat]'hsortLt } := by
    rcases harShape with ⟨h0, ha0z, ha1z⟩ | ⟨h1, ha0Lt, ha1z⟩ | ⟨h2, ha0Lt, ha1Lt⟩ |
      ⟨h3, ha1Ge3, ha01Le, hplt⟩
    · have harEq : r.ar = .inline0 := har0Eq h0
      have hchE : children = [] := by unfold children rawOpChildren; simp [h0]
      rw [hchE] at hchk
      have ha0U : r.a0 = 0 := by rw [ha0Eq, ha0z]; rfl
      have ha1U : r.a1 = 0 := by rw [ha1Eq, ha1z]; rfl
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSomeR, harEq]; dsimp only
      simp only [hno, hnb, ha0U, ha1U, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, hchk]
    · have harEq : r.ar = .inline1 := har1Eq h1
      have hchE : children = [nr.a0.toNat] := by
        unfold children rawOpChildren; simp [h1, rawOpChildAt]
      rw [hchE] at hchk
      have ha1U : r.a1 = 0 := by rw [ha1Eq, ha1z]; rfl
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSomeR, harEq]; dsimp only
      simp only [hno, hnb, ha0N, show ¬ (acc.size ≤ nr.a0.toNat) by omega, decide_false, ha1U,
        bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hchk]
    · have harEq : r.ar = .inline2 := har2Eq h2
      have hchE : children = [nr.a0.toNat, nr.a1.toNat] := by
        unfold children rawOpChildren; simp [h2, rawOpChildAt, List.range_succ]
      rw [hchE] at hchk
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSomeR, harEq]; dsimp only
      simp only [hno, hnb, ha0N, ha1N, show ¬ (acc.size ≤ nr.a0.toNat) by omega,
        show ¬ (acc.size ≤ nr.a1.toNat) by omega, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hchk]
    · have harEq : r.ar = .pooled := har3Eq h3
      have hext := extractPoolChildren?_of_rawPoolLt (poolOff / 4)
        hpool nr.a1.toNat nr.a0.toNat acc.size (by omega) hplt
      have hchE : children = (List.range nr.a1.toNat).map fun j =>
          u32AtBytes poolBs (poolOff / 4 + nr.a0.toNat + j) := by
        unfold children rawOpChildren; simp only [h3, ↓reduceIte]
        apply List.map_congr_left; intro k _
        simp [rawOpChildAt, Nat.add_assoc, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
      rw [hchE] at hchk
      dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSomeR, harEq]; dsimp only
      simp only [hno, hnb, Bool.false_eq_true, ↓reduceIte, ha0N, ha1N,
        show 3 ≤ nr.a1.toNat from ha1Ge3, decide_true, Bool.not_true,
        show ¬ (localPool.size < nr.a0.toNat + nr.a1.toNat) by omega, decide_false, Bool.or_self]
      rw [hext]; dsimp only [bind, Bind.bind, Option.bind]; rw [ite_eq_left hchk]
  refine ⟨{ sort := sorts[r.sortId.toNat]'hsortLt }, ?_,
    extNodesMatchP_push_nonLitVar_buf hnodes hsidSelfLt hselfSortEq hnotLitNat hnotVar⟩
  cases hwf : ModeWf mode
  · dsimp only [validateNodeRecMode?]; exact hvalQ
  · rcases harShape with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _, _⟩
    · dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSomeR, har0Eq h0]; exact hvalQ
    · dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSomeR, har1Eq h1]; exact hvalQ
    · dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSomeR, har2Eq h2]; dsimp only
      rw [ite_eq_right (by rw [nodeOp_beq_dtTester_false hneT]; decide)]; exact hvalQ
    · dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
      rw [dite_eq_left hsortLt, hopSomeR, har3Eq h3]; dsimp only
      rw [ite_eq_right (by rw [nodeOp_beq_dtUpdater_false hneU]; decide)]; exact hvalQ

private theorem validateNodeRecMode?_of_raw_buf {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    {acc : Array ValidNodeInfo} {r : NodeRec}
    (hmodeNe0 : mode ≠ 0#64)
    (hsortsSz : sorts.size = rawSortBound isCert in0 cert)
    (hsymsSz : syms.size = rawSymBound isCert in0 cert)
    (hsymRecsSz : symRecs.size = rawSymBound isCert in0 cert)
    (hsymRecs : ∀ y (hy : y < symRecs.size),
      (rawSymRec in0 cert y).toWire? = some (symRecs[y]'hy))
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hsyms : ExtSymsMatch in0 cert sorts syms)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hpoolSz : localPool.size = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (hlitsSz : localLits.size = (rawLocalPoolLit isCert in0 cert).2.2.2.2)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + i)))
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff (rawLocalPoolLit isCert in0 cert).1
        (rawLocalPoolLit isCert in0 cert).2.2.2.1 i))
    (hselfSide : if isCert then (probHdrAt in0).toWire.nNodes.toNat ≤ acc.size
                 else acc.size < (probHdrAt in0).toWire.nNodes.toNat)
    (hwire : (rawNodeRec in0 cert acc.size).toWire? = some r)
    (hok : RawOneNodeOkMode mode isCert in0 cert acc.size) :
    ∃ info : ValidNodeInfo,
      validateNodeRecMode? (ModeWf mode) localPool localLits sorts syms symRecs acc r = some info ∧
      ExtNodesMatchP in0 cert sorts (acc.push info) := by
  have hlitMatch0 :
      if acc.size < (probHdrAt in0).toWire.nNodes.toNat then
        ∀ idx, u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff idx =
          u64AtByteOff (rawLocalPoolLit isCert in0 cert).1
            (rawLocalPoolLit isCert in0 cert).2.2.2.1 idx
      else
        ∀ idx, u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff idx =
          u64AtByteOff (rawLocalPoolLit isCert in0 cert).1
            (rawLocalPoolLit isCert in0 cert).2.2.2.1 idx := by
    cases isCert with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hselfSide
      simp [hselfSide, rawLocalPoolLit]
    | true =>
      simp only [↓reduceIte] at hselfSide
      have hnotLt : ¬ acc.size < (probHdrAt in0).toWire.nNodes.toNat := by omega
      simp [hnotLt, rawLocalPoolLit]
  unfold RawOneNodeOkMode at hok; simp only [hmodeNe0, ↓reduceIte] at hok
  have hspSelf : rawNodeSpack in0 cert acc.size =
      rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 cert acc.size).sort_id.toNat := rfl
  generalize hnr : rawNodeRec in0 cert acc.size = nr at hok hwire hspSelf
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
  have hsidSelfLt : (rawNodeRec in0 cert acc.size).sort_id.toNat < sorts.size := by
    rw [hnr, ← hsidN]; exact hsortLt
  have hselfSortEq : sorts[r.sortId.toNat]'hsortLt =
      sorts[(rawNodeRec in0 cert acc.size).sort_id.toNat]'hsidSelfLt := by
    congr 1; rw [hnr]; exact hsidN
  have hdPackOf (hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
      nr.sort_id.toNat >>> 32) ≠ 4#64) :
      phase1SortPack (sorts[r.sortId.toNat]'hsortLt) =
        some (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat) := by
    have h1 := extSortsMatchP_nonArray hsorts hsortLt (by rwa [hsidN])
    simpa only [hsidN] using h1
  have harCases := arityCode_of_toUInt16_toNat harCodeN
  rcases hbody with ⟨har56, hsymOk⟩ | ⟨har4, hlitOk⟩ | ⟨harLe3, hdtOrOp⟩
  · exact validateNodeRecMode?_sym_of_raw_buf hsymsSz hsymRecsSz hsymRecs hsorts hnoArr hsyms
      hnodes hpoolSz hpool hnr hsortLt ha0Eq ha1Eq hsidEq hopEq
      (fun h => by rw [harR]; exact harCases.2.2.2.2.2.1 (by rw [h]; rfl))
      (fun h => by rw [harR]; exact harCases.2.2.2.2.2.2 (by rw [h]; rfl))
      har56 hsymOk
  · have harEq4 : r.ar = .literal := by rw [harR]; exact harCases.2.2.2.2.1 (by rw [har4]; rfl)
    have ha0N : r.a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
    have ha1N : r.a1.toNat = nr.a1.toNat := by rw [ha1Eq]; rfl
    have hnotVar : ¬ RawIsVarSymNode in0 cert acc.size := by
      intro hv; have h1 := hv.1; rw [hnr] at h1
      have h5 : (nr.op_ar >>> 16) = 5#32 := by rw [h1]; decide
      rw [har4] at h5; exact absurd h5 (by decide)
    rcases hrl : rawLocalPoolLit isCert in0 cert with ⟨poolBs, poolOff, nPool, litOff, nLit⟩
    rw [hrl] at hlitOk hlitsSz hlits hlitMatch0
    dsimp only at hlitOk hlitsSz hlits hlitMatch0
    rcases hlitOk with ⟨hopRl, _, hdR, hrlOk⟩ | ⟨_, hlit⟩
    · have hrOp : r.op = 0x003E := by rw [hopEq, hopRl]; rfl
      have hopSome : NodeOp.ofUInt16? r.op = some .realLit := by rw [hrOp]; rfl
      have hdPack := hdPackOf (by rw [hdR]; decide)
      have hdEq : sorts[r.sortId.toNat]'hsortLt = .real :=
        (phase1SortPack_eq_real_iff hdPack).mp hdR
      have hbnd : r.a0.toNat + r.a1.toNat ≤ localLits.size := by
        rw [ha0N, ha1N, hlitsSz]; exact hrlOk.1
      have hext := extractLitLimbs?_of_raw (bs := poolBs) (litOff := litOff)
        hlits r.a0.toNat r.a1.toNat hbnd
      have hrat := limbsToRat?_isSome_of_rawRealLitOk hrlOk
      rw [← ha0N, ← ha1N] at hrat
      have hbadNat : rawNodeNatLitCode in0 cert acc.size = 0xFFFFFFFFFFFFFFFF#64 := by
        unfold rawNodeNatLitCode; dsimp only; simp [hnr, har4, hopRl]
      refine ⟨{ sort := .real }, ?_,
        extNodesMatchP_push_nonLitVar_buf hnodes hsidSelfLt (hdEq.symm.trans hselfSortEq)
          hbadNat hnotVar⟩
      have hvalQ : validateNodeRec? localPool localLits sorts syms acc r =
          some { sort := .real } := by
        dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind]
        rw [dite_eq_left hsortLt, hopSome, harEq4]; dsimp only
        rw [ite_eq_right (show ¬ (localLits.size < r.a0.toNat + r.a1.toNat) by omega), hext]
        dsimp only [bind, Bind.bind, Option.bind]
        simp only [hdEq, beq_self_eq_true, hrat, Bool.and_self, ↓reduceIte]
      cases (ModeWf mode)
      · dsimp only [validateNodeRecMode?]; exact hvalQ
      · dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
        rw [dite_eq_left hsortLt, hopSome, harEq4]; exact hvalQ
    · have hlitNe4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
          nr.sort_id.toNat >>> 32) ≠ 4#64 := by
        rcases hlit.2 with ⟨_, hdI, _⟩ | ⟨_, hdI, _⟩ | ⟨_, hbv3, _⟩
        · rw [hdI]; decide
        · rw [hdI]; decide
        · rw [hbv3]; decide
      have hdPack := hdPackOf hlitNe4
      have hlitMatch :
          if acc.size < (probHdrAt in0).toWire.nNodes.toNat then
            u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff nr.a0.toNat =
              u64AtByteOff poolBs litOff nr.a0.toNat
          else
            u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff nr.a0.toNat =
              u64AtByteOff poolBs litOff nr.a0.toNat := by
        split at hlitMatch0 <;> rename_i hc <;> simp [hc, hlitMatch0 nr.a0.toNat]
      rcases validateNodeRec?_lit_of_raw (in0 := in0) (cert := cert) (localPool := localPool)
        (syms := syms) (acc := acc) hlits hsortLt rfl hdPack harEq4 ha0Eq ha1Eq hopEq hspSelf hnr
        har4 hlitMatch (by rwa [hlitsSz]) with ⟨info, hvalQ, _, hspI, _, hnsI, hnvI⟩
      have hinfoSort : info.sort =
          sorts[(rawNodeRec in0 cert acc.size).sort_id.toNat]'hsidSelfLt :=
        (phase1SortPack_inj hspI (by rwa [hspSelf])).trans hselfSortEq
      have hopS : (NodeOp.ofUInt16? r.op).isSome = true := by
        cases hopt : NodeOp.ofUInt16? r.op with
        | none =>
          dsimp only [validateNodeRec?, bind, Bind.bind, Option.bind] at hvalQ
          rw [dite_eq_left hsortLt, hopt] at hvalQ; cases hvalQ
        | some _ => rfl
      rcases Option.isSome_iff_exists.mp hopS with ⟨opL, hopL⟩
      refine ⟨info, ?_,
        extNodesMatchP_push hnodes hsidSelfLt hinfoSort hnsI hnvI (fun h => absurd h hnotVar)⟩
      cases (ModeWf mode)
      · dsimp only [validateNodeRecMode?]; exact hvalQ
      · dsimp only [validateNodeRecMode?, bind, Bind.bind, Option.bind]
        rw [dite_eq_left hsortLt, hopL, harEq4]; exact hvalQ
  · rcases hdtOrOp with ⟨hdtM, _, hdtq⟩ | ⟨_, harShape, hopCases⟩
    · exact validateNodeRecMode?_dtQuant_of_raw_buf hsymsSz hsorts hsyms hnodes hpoolSz hpool hnr
        hsortLt hsidN ha0Eq ha1Eq hopEq
        (fun h => by rw [harR]; exact harCases.2.2.1 (by rw [h]; rfl))
        (fun h => by rw [harR]; exact harCases.2.2.2.1 (by rw [h]; rfl))
        harLe3 hdtM hdtq
    · rcases hrl : rawLocalPoolLit isCert in0 cert with ⟨poolBs, poolOff, nPool, litOff, nLit⟩
      rw [hrl] at hpoolSz hpool harShape hopCases
      dsimp only at hpoolSz hpool harShape hopCases
      exact validateNodeRecMode?_op_of_raw_buf hsorts hnoArr hnodes hpoolSz hpool hnr hsortLt
        hsidN ha0Eq ha1Eq hopEq
        (fun h => by rw [harR]; exact harCases.1 (by rw [h]; rfl))
        (fun h => by rw [harR]; exact harCases.2.1 (by rw [h]; rfl))
        (fun h => by rw [harR]; exact harCases.2.2.1 (by rw [h]; rfl))
        (fun h => by rw [harR]; exact harCases.2.2.2.1 (by rw [h]; rfl))
        harLe3 harShape hopCases

public theorem validateNodeTableMode?_of_raw_buf {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {localPool : Array UInt32} {localLits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {symRecs : Array SymRec}
    (hmodeNe0 : mode ≠ 0#64)
    (hsortsSz : sorts.size = rawSortBound isCert in0 cert)
    (hsymsSz : syms.size = rawSymBound isCert in0 cert)
    (hsymRecsSz : symRecs.size = rawSymBound isCert in0 cert)
    (hsymRecs : ∀ y (hy : y < symRecs.size),
      (rawSymRec in0 cert y).toWire? = some (symRecs[y]'hy))
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnoArr : modeAllowSubExt mode = false →
      ∀ s < sorts.size,
        (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64)
    (hsyms : ExtSymsMatch in0 cert sorts syms)
    (hpoolSz : localPool.size = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (hlitsSz : localLits.size = (rawLocalPoolLit isCert in0 cert).2.2.2.2)
    (hpool : ∀ i (hi : i < localPool.size),
      localPool[i] = UInt32.ofNat (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + i)))
    (hlits : ∀ i (hi : i < localLits.size),
      localLits[i] = UInt64.ofBitVec (u64AtByteOff (rawLocalPoolLit isCert in0 cert).1
        (rawLocalPoolLit isCert in0 cert).2.2.2.1 i))
    (rs : List NodeRec) (acc : Array ValidNodeInfo)
    (hacc : ExtNodesMatchP in0 cert sorts acc)
    (hside : ∀ k < rs.length,
      if isCert then (probHdrAt in0).toWire.nNodes.toNat ≤ acc.size + k
      else acc.size + k < (probHdrAt in0).toWire.nNodes.toNat)
    (hrec : ∀ k (hk : k < rs.length),
      (rawNodeRec in0 cert (acc.size + k)).toWire? = some (rs[k]'hk) ∧
      RawOneNodeOkMode mode isCert in0 cert (acc.size + k)) :
    ∃ out : Array ValidNodeInfo,
      validateNodeTableMode? (ModeWf mode) localPool localLits sorts syms symRecs rs acc =
        some out ∧
      out.size = acc.size + rs.length ∧
      ExtNodesMatchP in0 cert sorts out := by
  induction rs generalizing acc with
  | nil => exact ⟨acc, by cases (ModeWf mode) <;> rfl, by simp, hacc⟩
  | cons r rest ih =>
    have h0 := hrec 0 (Nat.zero_lt_succ _)
    have hs0 := hside 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0 hs0
    rcases validateNodeRecMode?_of_raw_buf hmodeNe0 hsortsSz hsymsSz hsymRecsSz hsymRecs hsorts
      hnoArr hsyms hacc hpoolSz hlitsSz hpool hlits hs0 h0.1 h0.2 with ⟨info, hres, hacc'⟩
    have hstep : ∀ wf : WfMode,
        validateNodeRecMode? wf localPool localLits sorts syms symRecs acc r = some info →
        validateNodeTableMode? wf localPool localLits sorts syms symRecs (r :: rest) acc =
          validateNodeTableMode? wf localPool localLits sorts syms symRecs rest (acc.push info) :=
            by
      intro wf h
      cases wf with
      | qfBasic =>
        dsimp only [validateNodeRecMode?] at h
        dsimp only [validateNodeTableMode?, validateNodeTable?]; rw [h]; cases rest <;> rfl
      | fullDtQuant =>
        dsimp only [validateNodeTableMode?]; rw [h]
    rcases ih (acc.push info) hacc'
      (fun k hk => by
        have hs' := hside (k + 1) (Nat.succ_lt_succ hk)
        simp only [Array.size_push, show acc.size + 1 + k = acc.size + (k + 1) by omega] at hs' ⊢
        exact hs')
      (fun k hk => by
        have hk' := hrec (k + 1) (Nat.succ_lt_succ hk)
        simp only [Array.size_push, List.getElem_cons_succ,
          show acc.size + 1 + k = acc.size + (k + 1) by omega] at hk' ⊢
        exact hk') with ⟨out, houtRes, houtSz, houtM⟩
    exact ⟨out, by rw [hstep _ hres]; exact houtRes,
      by simp only [Array.size_push, List.length_cons] at houtSz ⊢; omega, houtM⟩

/-! ## 4. Shared `PROB` & `CERT` Non-Zero Mode Table Packaging -/

public theorem certWireRecs_of_rawMode {mode : BitVec 64} {in0 cert : List UInt8}
    (hm0 : mode ≠ 0#64) (hv : RawCertTablesValidMode mode in0 cert) :
    ∃ c : Cert,
      decodeCert cert = some c ∧
      c.header = (certHdrAt cert).toWire ∧
      c.WellFramed ∧
      (∀ i (hi : i < c.sortsX.size),
        (sortRecAt cert (64 + 16 * i)).toWire? = some (c.sortsX[i]'hi)) ∧
      (∀ i (hi : i < c.symsX.size),
        (symRecAt cert (c.header.layout.symXOff + 16 * i)).toWire? = some (c.symsX[i]'hi)) ∧
      (∀ i (hi : i < c.nodesX.size),
        (nodeRecAt cert (c.header.layout.nodeXOff + 16 * i)).toWire? = some (c.nodesX[i]'hi)) ∧
      (∀ i (hi : i < c.poolX.size),
        c.poolX[i] = UInt32.ofNat (u32AtBytes cert (c.header.layout.poolXOff / 4 + i))) ∧
      (∀ i (hi : i < c.litsX.size),
        c.litsX[i] = UInt64.ofBitVec (u64AtByteOff cert c.header.layout.litXOff i)) := by
  unfold RawCertTablesValidMode at hv; simp only [hm0, ↓reduceIte] at hv
  rcases hv with ⟨_, hcf, _, _, _, hSortsX, hSymsX, hNodesX⟩
  have hcb := certLayout_bounds hcf
  exact decodeCert_of_rawCertFramed_recs hcf
    (fun i hi => by
      have hok := hSortsX i hi; rw [hcb.1] at hok
      rcases sortRec_toWire?_of_rawMode hok with ⟨r, hr, _⟩; exact ⟨r, hr⟩)
    (fun i hi => by
      rcases symRec_toWire?_of_rawMode (hSymsX i hi) with ⟨_, hr, _⟩; exact ⟨_, hr⟩)
    (fun i hi => by
      have h1 := hNodesX i hi; simp only [↓reduceIte] at h1
      unfold RawOneNodeOkMode at h1; simp only [hm0, ↓reduceIte] at h1
      have hnr : rawNodeRec in0 cert ((probHdrAt in0).toWire.nNodes.toNat + i) =
          nodeRecAt cert ((certHdrAt cert).toWire.layout.nodeXOff + 16 * i) := by
        unfold rawNodeRec; dsimp only
        have hnotLt : ¬ (probHdrAt in0).toWire.nNodes.toNat + i <
            (probHdrAt in0).toWire.nNodes.toNat := by omega
        simp only [hnotLt, ↓reduceIte]; exact congrArg (nodeRecAt cert) (by omega)
      rw [hnr] at h1
      rcases CpcNodeRec.toWire?_of_ar_le6 h1.2.1 with ⟨_, _, hr⟩; exact ⟨_, hr⟩)

public theorem probTablesMode_of_raw {mode : BitVec 64} {in0 : List UInt8}
    (hm0 : mode ≠ 0#64) (hv : RawProbValidMode mode in0) :
    ∃ (p : Prob) (rom : List UInt8) (pSorts : Array SmtSort)
      (pSyms : Array (SymKind × FunSig)) (pNodes : Array ValidNodeInfo),
      splitIn0 in0 = some (p, rom) ∧
      p.header = (probHdrAt in0).toWire ∧
      p.WellFramed ∧
      rom = in0.drop p.header.layout.totalBytes ∧
      (∀ i (hi : i < p.syms.size),
        (symRecAt in0 (p.header.layout.symOff + 16 * i)).toWire? = some (p.syms[i]'hi)) ∧
      (∀ i (hi : i < p.asserts.size),
        p.asserts[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.assertOff / 4 + i))) ∧
      (∀ i (hi : i < p.lemmas.size),
        p.lemmas[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.lemmaOff / 4 + i))) ∧
      (∀ i (hi : i < p.dt.size),
        p.dt[i] = UInt32.ofNat (u32AtBytes in0 (p.header.layout.dtOff / 4 + i))) ∧
      resolveSortTableMode? (ModeWf mode) p.sorts.toList #[] = some pSorts ∧
      resolveSymTableMode? (ModeWf mode) p.pool pSorts p.syms.toList #[] = some pSyms ∧
      validateNodeTableMode? (ModeWf mode) p.pool p.lits pSorts pSyms p.syms
        p.nodes.toList #[] = some pNodes ∧
      pSorts.size = (probHdrAt in0).toWire.nSorts.toNat ∧
      pSyms.size = (probHdrAt in0).toWire.nSyms.toNat ∧
      pNodes.size = (probHdrAt in0).toWire.nNodes.toNat ∧
      ExtSortsMatchP in0 [] pSorts ∧
      (modeAllowSubExt mode = false →
        ∀ s < pSorts.size,
          (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64) ∧
      ExtSymsMatch in0 [] pSorts pSyms ∧
      ExtNodesMatchP in0 [] pSorts pNodes := by
  unfold RawProbValidMode at hv; simp only [hm0, ↓reduceIte] at hv
  rcases hv with ⟨hpfm, hSorts, hSyms, _, hNodes, _, _⟩
  have hpb := probLayout_bounds hpfm.1; dsimp only at hpb
  rcases splitIn0_of_rawProbFramed_recs hpfm.1
    (fun i hi => by
      have hok := hSorts i hi; rw [hpb.1] at hok
      rcases sortRec_toWire?_of_rawMode hok with ⟨r, hr, _⟩; exact ⟨r, hr⟩)
    (fun i hi => by
      rcases symRec_toWire?_of_rawMode (hSyms i hi) with ⟨_, hr, _⟩; exact ⟨_, hr⟩)
    (fun i hi => by
      have h1 : RawOneNodeOkMode mode false in0 [] i := by simpa using hNodes i hi
      unfold RawOneNodeOkMode at h1; simp only [hm0, ↓reduceIte] at h1
      have hnr : rawNodeRec in0 [] i =
          nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * i) := by
        unfold rawNodeRec; dsimp only; simp only [hi, ↓reduceIte]
        exact congrArg (nodeRecAt in0) (by omega)
      rw [hnr] at h1
      rcases CpcNodeRec.toWire?_of_ar_le6 h1.2.1 with ⟨_, _, hr⟩; exact ⟨_, hr⟩) with
    ⟨p, rom, hsp, hhdr, hwf, hromEq, hwSort, hwSym, hwNode, hwPool, hwLit, hwAss, hwLem, hwDt⟩
  have hwfB : p.wellFramedB = true := hwf
  have hwSizes : p.sorts.size = (probHdrAt in0).toWire.nSorts.toNat ∧
      p.syms.size = (probHdrAt in0).toWire.nSyms.toNat ∧
      p.nodes.size = (probHdrAt in0).toWire.nNodes.toNat ∧
      p.pool.size = (probHdrAt in0).toWire.nPool.toNat ∧
      p.lits.size = (probHdrAt in0).toWire.nLit.toNat := by
    have h := hwfB; unfold Prob.wellFramedB at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [← hhdr]
    exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩
  rcases hwSizes with ⟨hszS, hszSy, hszN, hszP, hszL⟩
  rcases resolveSortTableMode?_of_raw_buf (mode := mode) (bs := in0) (sortOff := 64)
    (baseOff := 0) p.sorts.toList #[] rfl (fun k hk => by
      have hk' : k < p.sorts.size := by simpa using hk
      have hok := hSorts k (by omega); rw [hpb.1, Nat.zero_add] at hok
      simpa [Array.getElem_toList hk'] using And.intro (hwSort k hk') hok) with
    ⟨pSorts, hpSortsRes, hpSortsSz, _, hpSortsPost⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszS] at hpSortsSz hpSortsPost
  have hpSortsM0 : ExtSortsMatchP in0 [] pSorts := by
    intro s hs
    have hlt : s < (probHdrAt in0).toWire.nSorts.toNat := by omega
    rcases hpSortsPost s (by omega) with ⟨_, hinfo⟩
    have hsrEq : rawSortRec in0 [] (probHdrAt in0).toWire.nSorts.toNat s =
        sortRecAt in0 (64 + 16 * s) := by unfold rawSortRec; simp [hlt]
    have hspEq : rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s =
        ((BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).kind <<< 32) |||
          BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).a) := by
      unfold rawSortPack; dsimp only; rw [hsrEq]
    rcases hinfo with ⟨h4, hk4, _, ha, hb, hsArr⟩ | ⟨hne4, hpk⟩
    · exact Or.inl ⟨by rwa [hspEq], by rwa [hsrEq], by rwa [hsrEq], by rwa [hsrEq], by
        simpa only [hsrEq] using hsArr⟩
    · exact Or.inr ⟨by rwa [hspEq], by rwa [hspEq]⟩
  have hpNoArr : modeAllowSubExt mode = false →
      ∀ s < pSorts.size,
        (rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64 := by
    intro hsubF s hs
    have hlt : s < (probHdrAt in0).toWire.nSorts.toNat := by omega
    rcases hpSortsPost s (by omega) with ⟨_, hinfo⟩
    have hspEq : rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat s =
        ((BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).kind <<< 32) |||
          BitVec.setWidth 64 (sortRecAt in0 (64 + 16 * s)).a) := by
      unfold rawSortPack rawSortRec; simp [hlt]
    rw [hspEq]
    rcases hinfo with ⟨_, _, hsubT, _⟩ | ⟨hne4, _⟩
    · rw [hsubF] at hsubT; exact absurd hsubT Bool.false_ne_true
    · exact hne4
  rcases resolveSymTableMode?_of_raw_buf (mode := mode) (in0 := in0) (cert := [])
    (poolBs := in0) (poolOff := (probHdrAt in0).toWire.layout.poolOff)
    hpb.2.2.2.2.1 (fun i hi => by rw [hwPool i hi, hhdr])
    p.syms.toList #[] (fun _ hy => absurd hy (Nat.not_lt_zero _))
    (fun k hk => by
      have hk' : k < p.syms.size := by simpa using hk
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList hk']
      have hkH : k < (probHdrAt in0).toWire.nSyms.toNat := by omega
      have hsl : rawSymPoolSlice in0 [] k = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
        unfold rawSymPoolSlice; simp [hkH]
      have hyrS : rawSymRec in0 [] k =
          symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * k) := by
        unfold rawSymRec; simp only [hkH, ↓reduceIte, hpb.2.1]
        exact congrArg (symRecAt in0) (by omega)
      have hw : (rawSymRec in0 [] k).toWire? = some p.syms[k] := by
        rw [hyrS, ← hhdr]; exact hwSym k hk'
      have hok := hSyms k hkH; rw [Nat.zero_add, ← hyrS, ← hszP, ← hpSortsSz] at hok
      exact ⟨hsl, hw, hok⟩) with ⟨pSyms, hpSymsRes, hpSymsSz, hpSymsM0⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszSy] at hpSymsSz
  rcases validateNodeTableMode?_of_raw_buf (mode := mode) (isCert := false) (in0 := in0)
    (cert := []) (localPool := p.pool) (localLits := p.lits) (sorts := pSorts) (syms := pSyms)
    (symRecs := p.syms) hm0
    (by simp [rawSortBound, hpSortsSz])
    (by simp [rawSymBound, hpSymsSz])
    (by simp [rawSymBound, hszSy])
    (fun y hy => by
      have hyH : y < (probHdrAt in0).toWire.nSyms.toNat := by omega
      have hyrS : rawSymRec in0 [] y =
          symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * y) := by
        unfold rawSymRec; simp only [hyH, ↓reduceIte, hpb.2.1]
        exact congrArg (symRecAt in0) (by omega)
      rw [hyrS, ← hhdr]; exact hwSym y hy)
    hpSortsM0 hpNoArr hpSymsM0
    (by simp [rawLocalPoolLit, hszP])
    (by simp [rawLocalPoolLit, hszL])
    (fun i hi => by
      simp only [rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte]; rw [hwPool i hi, hhdr])
    (fun i hi => by
      simp only [rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte]; rw [hwLit i hi, hhdr])
    p.nodes.toList #[] (fun _ hc => absurd hc (Nat.not_lt_zero _))
    (by intro k hk; simp only [Array.length_toList] at hk; simp; omega)
    (fun k hk => by
      have hk' : k < p.nodes.size := by simpa using hk
      simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList hk']
      have hkH : k < (probHdrAt in0).toWire.nNodes.toNat := by omega
      have hnr : rawNodeRec in0 [] k =
          nodeRecAt in0 ((probHdrAt in0).toWire.layout.nodeOff + 16 * k) := by
        unfold rawNodeRec; simp only [hkH, ↓reduceIte, hpb.2.2.1]
        exact congrArg (nodeRecAt in0) (by omega)
      have hw : (rawNodeRec in0 [] k).toWire? = some p.nodes[k] := by
        rw [hnr, ← hhdr]; exact hwNode k hk'
      exact ⟨hw, by simpa using hNodes k hkH⟩) with ⟨pNodes, hpNodesRes, hpNodesSz, hpNodesM0⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList, hszN] at hpNodesSz
  exact ⟨p, rom, pSorts, pSyms, pNodes, hsp, hhdr, hwf, hromEq, hwSym, hwAss, hwLem, hwDt,
    hpSortsRes, hpSymsRes, hpNodesRes, hpSortsSz, hpSymsSz, hpNodesSz,
    hpSortsM0, hpNoArr, hpSymsM0, hpNodesM0⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
