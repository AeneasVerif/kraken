/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium Decision Engine (`Flint/Proofs/CaDecide.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_ext_is_i` (Fn 53), `ca_simplify_logs_is_zero` (Fn 55), `ca_check_is_zero` (Fn 56), and
`ca_check_equal` (Fn 57) of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

public section

private theorem acbAt_to_slotC {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (h : AcbAt st p v m) : AcbSlot p m := by
  have hArb : ∀ {q : BitVec 64} {u : ArbVal} {m0 : Mem 64}, ArbAt st q u m0 → ArbSlot q m0 := by
    rintro q u m0 ⟨mv, rv, _, hm0⟩
    obtain ⟨m1, m2, rfl, hd, ⟨a, b, c, _, h1⟩, ⟨d, e, _, _, h2⟩⟩ := sep_iff.mp hm0
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨a, b, c, h1⟩, ⟨d, e, h2⟩⟩
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, hArb h1, hArb h2⟩

private theorem caExtArrayAt_split_elem {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ F) m := by
  have hsp : es = es.take i ++ (es[i]'hi) :: es.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  dsimp only [CaExtArrayAt] at h1
  exact ⟨_, fperm% (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩)⟩

private theorem creal_mul_eq_zero {a b : CReal} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right; have hinv := CReal.mul_inv_cancel ha
    have h0 : a⁻¹ * (a * b) = 0 := by rw [h]; grind
    have h1 : a⁻¹ * (a * b) = b := by grind
    exact h1 ▸ h0

private theorem evalZPolyC_one_zero_one_roots {z : CComplex}
    (h : evalZPolyC [1, 0, 1] z = (0, 0)) : z = (0, 1) ∨ z = (0, -1) := by
  simp only [evalZPolyC] at h
  have hr : (1 : CReal) + (z.1 * z.1 - z.2 * z.2) = 0 := by
    have := congrArg Prod.fst h
    simp only [CComplex.cAdd, CComplex.cMul] at this; grind
  have hi : z.1 * z.2 + z.2 * z.1 = 0 := by
    have := congrArg Prod.snd h
    simp only [CComplex.cAdd, CComplex.cMul] at this; grind
  have hx0 : z.1 = 0 := by
    apply Classical.byContradiction; intro hne
    have h2x : (2 : CReal) * z.1 ≠ 0 := by grind
    have hy0 : z.2 = 0 := by
      have : ((2 : CReal) * z.1) * z.2 = 0 := by grind
      rcases creal_mul_eq_zero this with h1 | h2
      · exact absurd h1 h2x
      · exact h2
    rw [hy0] at hr
    have hsq : (0 : CReal) ≤ z.1 * z.1 := by
      rcases CReal.le_total 0 z.1 with hge | hle
      · exact CReal.mul_nonneg hge hge
      · have hneg : (0 : CReal) ≤ -z.1 := by grind
        have := CReal.mul_nonneg hneg hneg; grind
    have h1lt : (0 : CReal) < 1 := by
      have := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
      simpa only [CReal.ofRat_zero, CReal.ofRat_one] using this
    have hge1 : (1 : CReal) ≤ 1 + z.1 * z.1 := by grind
    rw [show 1 + z.1 * z.1 = 0 by grind] at hge1
    exact h1lt.2 (CReal.le_antisymm h1lt.1 hge1)
  rw [hx0] at hr
  have hy2 : (z.2 - 1) * (z.2 + 1) = 0 := by grind
  rcases creal_mul_eq_zero hy2 with h1 | h2
  · exact Or.inl (by apply CComplex.ext <;> dsimp only <;> grind)
  · exact Or.inr (by apply CComplex.ext <;> dsimp only <;> grind)

private theorem cmpInt64_eq_zero_iff {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64; split
  · constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · split
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · constructor
      · intro _; omega
      · intro _; rfl

private theorem bigInt_denotes_zero_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

private theorem bv64_ofNat_eq_zero_absurd_cd {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64)
    (h0 : BitVec.ofNat 64 n = 0#64) : False := by
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
  omega

private theorem caFullAt_load_fields {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : cs.Wf L) (hx : CaElemWf cs x) (hm : (CaFullAt st p x ⋆ R) m) :
    ∃ sp fi qn : BitVec 64,
      loadVal m i64 (p + 8#64) = some sp ∧
      loadVal m i64 p = some fi ∧
      loadVal m i64 (p + 16#64) = some qn ∧
      (sp = 0#64 → fi = 0#64 → ∃ q : Rat, x = .rat q ∧ (qn = 1#64 ↔ q = 0)) ∧
      (sp ≠ 0#64 → ∃ tag, x = .special tag) := by
  have hRd := caFullAt_to_caReads hm
  have hfl : cs.fields.length < 2 ^ 64 := by
    have := hwf.1.2.2.2.2.2.2.1; have := hwf.2.2.1; omega
  cases x with
  | rat q =>
    dsimp only [CaReads] at hRd
    obtain ⟨mSub, hSub, hn, hd, hCells, hDenN, _⟩ := hRd.2.2
    have hldN : loadVal m i64 (p + 16#64) = some hn :=
      loadVal_of_memSub hSub (loadVal_cell64 (R := cell64 _ hd) (fperm% hCells))
    refine ⟨0#64, 0#64, hn, hRd.2.1, hRd.1, hldN, fun _ _ => ⟨q, rfl, ?_⟩, fun h => absurd rfl h⟩
    rw [bigInt_denotes_zero_iff hDenN]; simp [BigRat.ofRat]
  | nf fi poly =>
    dsimp only [CaReads] at hRd
    obtain ⟨qn, _, hqn, _⟩ := hRd.2.2.1
    rcases hx with ⟨hlt, ⟨_, _, hget⟩, _⟩
    have hpos : 0 < fi := by
      cases fi with
      | zero => rw [hwf.2.2.2.2.1] at hget; cases hget
      | succ _ => exact Nat.zero_lt_succ _
    exact ⟨0#64, BitVec.ofNat 64 fi, qn, hRd.2.1, hRd.1, hqn,
      fun _ hfi0 => (bv64_ofNat_eq_zero_absurd_cd hpos (Nat.lt_trans hlt hfl) hfi0).elim,
      fun h => absurd rfl h⟩
  | mpolyQ fi num den =>
    dsimp only [CaReads] at hRd
    obtain ⟨qn, _, hqn, _⟩ := hRd.2.2.1
    rcases hx with ⟨_, _, _, _, _, hget, _⟩
    have hlt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hget).1
    have hpos : 0 < fi := by
      cases fi with
      | zero => rw [hwf.2.2.2.2.1] at hget; cases hget
      | succ _ => exact Nat.zero_lt_succ _
    exact ⟨0#64, BitVec.ofNat 64 fi, qn, hRd.2.1, hRd.1, hqn,
      fun _ hfi0 => (bv64_ofNat_eq_zero_absurd_cd hpos (Nat.lt_trans hlt hfl) hfi0).elim,
      fun h => absurd rfl h⟩
  | special tag =>
    dsimp only [CaReads] at hRd
    obtain ⟨fi, hfi⟩ := hRd.1
    obtain ⟨qn, _, hqn, _⟩ := hRd.2.2
    exact ⟨BitVec.ofNat 64 tag, fi, qn, hRd.2.1, hfi, hqn,
      fun hsp0 _ => (bv64_ofNat_eq_zero_absurd_cd hx.1 hx.2 hsp0).elim, fun _ => ⟨tag, rfl⟩⟩

private theorem caLog_reads_load_special {st : PoolState} {m : Mem 64} {p : BitVec 64}
    {x : CaElemRef}
    (hx : match x with | .special tag => 0 < tag ∧ tag < 2 ^ 64 | _ => True)
    (hRd : CaReads st m p x) :
    ∃ sp : BitVec 64, loadVal m i64 (p + 8#64) = some sp ∧
      (sp ≠ 0#64 ↔ ∃ tag, x = .special tag) := by
  cases x with
  | rat _ => exact ⟨0#64, hRd.2.1, ⟨fun h => absurd rfl h, fun ⟨_, h⟩ => nomatch h⟩⟩
  | nf _ _ => exact ⟨0#64, hRd.2.1, ⟨fun h => absurd rfl h, fun ⟨_, h⟩ => nomatch h⟩⟩
  | mpolyQ _ _ _ => exact ⟨0#64, hRd.2.1, ⟨fun h => absurd rfl h, fun ⟨_, h⟩ => nomatch h⟩⟩
  | special tag =>
    refine ⟨BitVec.ofNat 64 tag, hRd.2.1, ⟨fun _ => ⟨tag, rfl⟩, fun _ h0 => ?_⟩⟩
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.2, show (0#64 : BitVec 64).toNat = 0 from rfl]
      at this
    have := hx.1; omega


private theorem bv64_mul_96_dc (n : Nat) :
    BitVec.ofNat 64 n * 96#64 = BitVec.ofNat 64 (96 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96#64 : BitVec 64).toNat = 96 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]


private theorem mpolyIsCanonical_one_dc (nv : Nat) :
    mpolyIsCanonical ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ :=
  ⟨fun t ht => by simp at ht; subst ht; exact ⟨by simp, by simp⟩,
   by simp [mpolyTermsSorted]⟩

private theorem mem_of_memSub {m1 m2 : Mem 64} {a : BitVec 64} (h : memSub m1 m2)
  (ha : a ∈ m1) : a ∈ m2 := by
  have his := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha
  cases hv : m1[a]? with
  | none => simp [hv] at his
  | some v => exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h a v hv]; rfl)

private theorem memSub_union_both {m1 m2 m : Mem 64} (h1 : memSub m1 m) (h2 : memSub m2 m) :
    memSub (m1.union m2) m := fun k v hkv => by
  rw [union_eq, getElem?_union] at hkv
  cases h2k : m2[k]? with
  | some v2 => simp [h2k] at hkv; exact h2 k v (by rw [h2k, hkv])
  | none => simp [h2k] at hkv; exact h1 k v hkv

private theorem mpolyQIsCanonical_over_one {Nx : FmpzMpoly} (hCan : mpolyIsCanonical Nx) :
    mpolyQIsCanonical ⟨Nx, ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩⟩ :=
  ⟨rfl, hCan, mpolyIsCanonical_one_dc Nx.nvars, by simp, fun _ => rfl, by simp⟩

private theorem caFieldArrayAt_split_elem_dc {st : PoolState} {p : BitVec 64}
  {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  dsimp only [CaFieldArrayAt] at h1
  exact ⟨_, fperm% (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩)⟩

private theorem caLogCand_fmpzMpolyAt_rehead {st : PoolState} {pSrc pDst cPtr ePtr : BitVec 64}
    {P : FmpzMpoly} {alloc : Nat} {mH mSrc : Mem 64}
    (hDisj : mH.inter mSrc = ∅)
    (hSrc : FmpzMpolyReads st mSrc pSrc P)
    (hEqC : loadVal mSrc i64 pSrc = some cPtr)
    (hEqE : loadVal mSrc i64 (pSrc + 8#64) = some ePtr)
    (hEqA : loadVal mSrc i64 (pSrc + 24#64) = some (BitVec.ofNat 64 alloc))
    (hH : (cell64 pDst cPtr ⋆ cell64 (pDst + 8#64) ePtr ⋆
           cell64 (pDst + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (pDst + 24#64) (BitVec.ofNat 64 alloc) ⋆
           cell64 (pDst + 32#64) (BitVec.ofNat 64 P.nvars)) mH) :
    FmpzMpolyReads st (mH.union mSrc) pDst P := by
  obtain ⟨mSub, hSub, cP', eP', hs, cTail, eTail, hCan, hU32, hhsL, halL, hetL, hLD, hCells⟩ := hSrc
  have hcEq : cP' = cPtr := Option.some.inj
    ((loadVal_of_memSub hSub
      (loadVal_cell64 (fperm% hCells : (cell64 pSrc cP' ⋆ _) mSub))).symm.trans hEqC)
  have heEq : eP' = ePtr := Option.some.inj
    ((loadVal_of_memSub hSub
      (loadVal_cell64 (fperm% hCells : (cell64 (pSrc + 8#64) eP' ⋆ _) mSub))).symm.trans hEqE)
  have haEq : BitVec.ofNat 64 (hs.length + cTail.length) = BitVec.ofNat 64 alloc := Option.some.inj
    ((loadVal_of_memSub hSub (loadVal_cell64 (fperm% hCells :
      (cell64 (pSrc + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆ _) mSub))).symm.trans
      hEqA)
  subst hcEq; subst heEq
  obtain ⟨mArr, _, huS, hdS, hArr, _⟩ := sep_iff.mp
    (fperm% hCells :
      ((array64 cP' (hs ++ cTail) ⋆ array (t := i32) eP' (mpolyEncodeExps P.terms ++ eTail)) ⋆ _)
        mSub)
  have hSubArr : memSub mArr mSrc := memSub_trans (by rw [← huS]; exact memSub_union_left hdS) hSub
  have hDisjHA : mH.inter mArr = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    have haSrc : a ∈ mSrc := mem_of_memSub hSubArr ha.2
    exact (eq_empty_iff_forall_not_mem.mp hDisj a)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, haSrc⟩)
  refine
    ⟨mH.union mArr,
      memSub_union_both (memSub_union_left hDisj) (memSub_trans hSubArr memSub_union_right),
    cP', eP', hs, cTail, eTail, hCan, hU32, hhsL, halL, hetL, hLD, ?_⟩
  rw [haEq]
  exact fperm% (sep_iff.mpr ⟨mH, mArr, rfl, hDisjHA, hH, hArr⟩)


/-! ### Helper 2b: Shared `CaCtxNoAr` / `caReads_of_argArray` & `caLogCand_arb_cert` -/

private theorem caReads_of_argArray {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {zPtr : BitVec 64} {x : CaElemRef} {R F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ F) ⋆
           CaReadPre L st cs zPtr x R) m) :
    CaReads st m zPtr x := by
  obtain ⟨mC, mZ, rfl, hdCZ, hC, ⟨hRdZ, _⟩⟩ := sep_iff.mp hm
  rcases hRdZ with hRd | ⟨aidx, haLt, hPtrEq, hArgGet⟩ | hSh
  · exact CaReads.mono_mem memSub_union_right hRd
  · obtain ⟨hSubSnap, hArgFull⟩ := caArgArrayAt_extract_snap haLt hC
    have hArgEq : cs.args[aidx]'haLt = x :=
      Option.some.inj ((List.getElem?_eq_getElem haLt).symm.trans hArgGet)
    rw [hArgEq] at hArgFull
    have hRdA : CaReads st (cs.argSnap aidx) (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) x :=
      caFullAt_to_caReads (R := emp) (fperm% hArgFull)
    rw [← hPtrEq] at hRdA
    exact CaReads.mono_mem (memSub_trans hSubSnap (memSub_union_left hdCZ)) hRdA
  · obtain ⟨fi, aidx, _, _, P, haLt, _, _, hEqZ, hld0, hld8, hldR, hCanS, hDenS, hNumFn⟩ := hSh
    subst hEqZ
    obtain ⟨hSubSnap, _⟩ := caArgArrayAt_extract_snap haLt hC
    have hdSZ : (cs.argSnap aidx).inter mZ = ∅ := by
      rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
      exact (eq_empty_iff_forall_not_mem.mp hdCZ a)
        (by rw [inter_eq, mem_inter_iff]; exact ⟨mem_of_memSub hSubSnap ha.1, ha.2⟩)
    obtain ⟨mS, hS, hAt⟩ := hNumFn hdSZ
    obtain ⟨mSD, hSD, hAtD⟩ := hDenS
    exact ⟨loadVal_of_memSub memSub_union_right hld0, loadVal_of_memSub memSub_union_right hld8,
      by rcases hldR with ⟨qn, qd, h1, h2⟩
         exact ⟨qn, qd, loadVal_of_memSub memSub_union_right h1,
           loadVal_of_memSub memSub_union_right h2⟩,
      hCanS,
      ⟨mS, memSub_trans hS (memSub_union_both
        (memSub_trans hSubSnap (memSub_union_left hdCZ)) memSub_union_right), hAt⟩,
      ⟨mSD, memSub_trans hSD memSub_union_right, by
        simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
          using hAtD⟩⟩

private def CaCtxNoAr (L : CaCtxLayout) (ctx : BitVec 64) (st : PoolState) (cs : CaCtxState) :
    Mem 64 → Prop :=
  cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 (ctx + 16#64) L.qctxPtr ⋆
  cell64 (ctx + 24#64) L.extsPtr ⋆ cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
  cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctx + 48#64) L.fieldsPtr ⋆
  cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
  cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
  cell64 (ctx + 72#64) L.argsPtr ⋆ cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
  cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctx + 96#64) cs.precLim ⋆
  cell64 (ctx + 104#64) cs.vietaLim ⋆ cell64 (ctx + 112#64) cs.trigForm ⋆
  cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
  cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
  cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
  cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
  BiPool.At L.poolPtr st ⋆ region L.scrPtr L.scrCap ⋆
  CaExtArrayAt st L.extsPtr cs.exts ⋆
  region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
    (224 * (L.extCap - cs.exts.length)) ⋆
  CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
  region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
    (96 * (L.fieldCap - cs.fields.length)) ⋆
  CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
  region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
    (144 * (L.argCap - cs.args.length))

private theorem caCtxFullAt_split_noAr {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m) :
    (FlintArenaAt L.arenaPtr ar ⋆ CaCtxNoAr L ctx st cs ⋆ R) m ∧
    (∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
      (FlintArenaAt L.arenaPtr ar' ⋆ CaCtxNoAr L ctx st cs ⋆ R') m' →
      (CaCtxFullAt L ctx st ar' cs ⋆ R') m') := by
  obtain ⟨hwf, hU⟩ := caCtxFullAt_unpack hm
  obtain ⟨hq1, hq2, hq3, hUQ⟩ := caQqbarCtxPtrs_unpack (fperm% hU :
    (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
      _) m)
  refine ⟨fperm% [CaCtxNoAr] hUQ, fun ar' R' m' hm' => ?_⟩
  unfold CaCtxNoAr at hm'
  have hq := caQqbarCtxPtrs_pack hq1 hq2 hq3 (fperm% hm' :
    (cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
     cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
     cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
     cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
     BiPool.At L.poolPtr st ⋆ FlintArenaAt L.arenaPtr ar' ⋆ region L.scrPtr L.scrCap ⋆ _) m')
  exact caCtxFullAt_pack hwf (fperm% hq)


/-! ## 3. Shared Denominator Nonzero Certification Toolkit (`caCertDenNz_wp`) -/

private theorem caCtxFullAt_split_pool_reads {L : CaCtxLayout} {ctx zPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {R PExtra : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaReadPre L st cs zPtr x R ⋆ PExtra) m) :
    ∃ F : Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆ (fun mR => CaReads st mR zPtr x ∧ F mR)) m := by
  obtain ⟨_, hU⟩ := caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  obtain ⟨_, _, _, hUQ⟩ := caQqbarCtxPtrs_unpack (fperm% hU :
    (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
      _) m)
  obtain ⟨mP, mR, hu, hd, hP, hR⟩ := sep_iff.mp (fperm% hUQ :
    (BiPool.At L.poolPtr st ⋆ ((CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) ⋆
      CaReadPre L st cs zPtr x R)) m)
  exact ⟨_, sep_iff.mpr ⟨mP, mR, hu, hd, hP, ⟨caReads_of_argArray hR, hR⟩⟩⟩

private theorem evalMpolyC_one_cd (nv : Nat) (env : Nat → CComplex) :
    evalMpolyC ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ env = (1, 0) := by
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros]
  have h1 : CReal.ofRat ((1 : Int) : Rat) = 1 := CReal.ofRat_one
  rw [h1]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind

private theorem evalMpolyC_is_one_ne_zero (Dx : FmpzMpoly) (env : Nat → CComplex)
    (h1 : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩]) :
    evalMpolyC Dx env ≠ (0, 0) := by
  have hVal : evalMpolyC Dx env = (1, 0) := by
    have : Dx = ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ := by cases Dx; simp_all
    rw [this]; exact evalMpolyC_one_cd _ _
  rw [hVal]; exact CComplex.zero_ne_one.symm

private theorem caDecide_mpoly_den_hdr_loads {st : PoolState} {zPtr cPtr ePtr : BitVec 64}
    {Dx : FmpzMpoly} {alloc : Nat} {mX m : Mem 64}
    (hDR : FmpzMpolyReads st mX (zPtr + 104#64) Dx) (hSub : memSub mX m)
    (hLdC : loadVal m i64 (zPtr + 104#64) = some cPtr)
    (hLdE : loadVal m i64 (zPtr + 112#64) = some ePtr)
    (hLdA : loadVal m i64 (zPtr + 128#64) = some (BitVec.ofNat 64 alloc)) :
    loadVal mX i64 (zPtr + 104#64) = some cPtr ∧
    loadVal mX i64 (zPtr + 104#64 + 8#64) = some ePtr ∧
    loadVal mX i64 (zPtr + 104#64 + 24#64) = some (BitVec.ofNat 64 alloc) := by
  obtain ⟨mS, hS, cP', eP', hs, cT, _, _, _, _, _, _, _, hC⟩ := hDR
  have hC0 : loadVal mX i64 (zPtr + 104#64) = some cPtr := by
    have hv :=
      loadVal_of_memSub hS (loadVal_cell64 (fperm% hC : (cell64 (zPtr + 104#64) cP' ⋆ _) mS))
    rw [Option.some.inj ((loadVal_of_memSub hSub hv).symm.trans hLdC)] at hv; exact hv
  have hE0 : loadVal mX i64 (zPtr + 104#64 + 8#64) = some ePtr := by
    have hv :=
      loadVal_of_memSub hS (loadVal_cell64 (fperm% hC : (cell64 (zPtr + 104#64 + 8#64) eP' ⋆ _) mS))
    have hvM := loadVal_of_memSub hSub hv
    rw [show zPtr + 104#64 + 8#64 = zPtr + 112#64 by rw [BitVec.add_assoc]; rfl] at hvM
    rw [Option.some.inj (hvM.symm.trans hLdE)] at hv; exact hv
  have hA0 : loadVal mX i64 (zPtr + 104#64 + 24#64) = some (BitVec.ofNat 64 alloc) := by
    have hv := loadVal_of_memSub hS (loadVal_cell64 (fperm% hC :
      (cell64 (zPtr + 104#64 + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) mS))
    have hvM := loadVal_of_memSub hSub hv
    rw [show zPtr + 104#64 + 24#64 = zPtr + 128#64 by rw [BitVec.add_assoc]; rfl] at hvM
    rw [Option.some.inj (hvM.symm.trans hLdA)] at hv; exact hv
  exact ⟨hC0, hE0, hA0⟩

private theorem caLogCand_sden_readable {L : CaCtxLayout} {ctxPtr zPtr sDen cPtr ePtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {fi alloc : Nat} {Nx Dx : FmpzMpoly} {R FOut F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆
           cell64 sDen (BitVec.ofNat 64 fi) ⋆ cell64 (sDen + 8#64) 0#64 ⋆
           BigRat.AtRat st (sDen + 16#64) 0 ⋆ FmpqPolyEmptySlot (sDen + 32#64) ⋆
           cell64 (sDen + 64#64) cPtr ⋆ cell64 (sDen + 72#64) ePtr ⋆
           cell64 (sDen + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
           cell64 (sDen + 88#64) (BitVec.ofNat 64 alloc) ⋆
           cell64 (sDen + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
           FmpzMpolyAt st (sDen + 104#64) ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ ⋆
           CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F) m)
    (hCanD : mpolyIsCanonical Dx)
    (hLdC : loadVal m i64 (zPtr + 104#64) = some cPtr)
    (hLdE : loadVal m i64 (zPtr + 112#64) = some ePtr)
    (hLdA : loadVal m i64 (zPtr + 128#64) = some (BitVec.ofNat 64 alloc)) :
    ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆
      CaReadPre L st cs sDen (.mpolyQ fi Dx ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩)
        (cell64 sDen (BitVec.ofNat 64 fi) ⋆ cell64 (sDen + 8#64) 0#64 ⋆
         BigRat.AtRat st (sDen + 16#64) 0 ⋆ FmpqPolyEmptySlot (sDen + 32#64) ⋆
         cell64 (sDen + 64#64) cPtr ⋆ cell64 (sDen + 72#64) ePtr ⋆
         cell64 (sDen + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
         cell64 (sDen + 88#64) (BitVec.ofNat 64 alloc) ⋆
         cell64 (sDen + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
         FmpzMpolyAt st (sDen + 104#64) ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ ⋆
         CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F)) m := by
  let P1 : FmpzMpoly := ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩
  let Rest : Mem 64 → Prop :=
    cell64 sDen (BitVec.ofNat 64 fi) ⋆ cell64 (sDen + 8#64) 0#64 ⋆
    BigRat.AtRat st (sDen + 16#64) 0 ⋆ FmpqPolyEmptySlot (sDen + 32#64) ⋆
    cell64 (sDen + 64#64) cPtr ⋆ cell64 (sDen + 72#64) ePtr ⋆
    cell64 (sDen + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
    cell64 (sDen + 88#64) (BitVec.ofNat 64 alloc) ⋆
    cell64 (sDen + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
    FmpzMpolyAt st (sDen + 104#64) P1 ⋆ CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F
  obtain ⟨mCtx, mRest, huCR, hdCR, hCtx, hRest⟩ := sep_iff.mp
    (by dsimp only [Rest]; fperm hm : ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆ Rest) m)
  have hRest' : (cell64 sDen (BitVec.ofNat 64 fi) ⋆ cell64 (sDen + 8#64) 0#64 ⋆
      BigRat.AtRat st (sDen + 16#64) 0 ⋆ FmpqPolyEmptySlot (sDen + 32#64) ⋆
      cell64 (sDen + 64#64) cPtr ⋆ cell64 (sDen + 72#64) ePtr ⋆
      cell64 (sDen + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
      cell64 (sDen + 88#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (sDen + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
      FmpzMpolyAt st (sDen + 104#64) P1 ⋆ CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F) mRest :=
    hRest
  obtain ⟨mSD, mZF, huSZ, hdSZ, hSD, hZF⟩ := sep_iff.mp
    (fperm% hRest' :
      ((cell64 sDen (BitVec.ofNat 64 fi) ⋆ cell64 (sDen + 8#64) 0#64 ⋆
        BigRat.AtRat st (sDen + 16#64) 0 ⋆ FmpqPolyEmptySlot (sDen + 32#64) ⋆
        cell64 (sDen + 64#64) cPtr ⋆ cell64 (sDen + 72#64) ePtr ⋆
        cell64 (sDen + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
        cell64 (sDen + 88#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (sDen + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
        FmpzMpolyAt st (sDen + 104#64) P1) ⋆
       (CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F)) mRest)
  obtain ⟨mZ, _, huZF, hdZF, ⟨hRdZ, _⟩, _⟩ := sep_iff.mp hZF
  have hldFi : loadVal mRest i64 sDen = some (BitVec.ofNat 64 fi) :=
    loadVal_cell64 (fperm% hRest')
  have hldSp : loadVal mRest i64 (sDen + 8#64) = some 0#64 :=
    loadVal_cell64 (fperm% hRest')
  have hldRat : ∃ qn qd, loadVal mRest i64 (sDen + 16#64) = some qn ∧
      loadVal mRest i64 (sDen + 24#64) = some qd := by
    obtain ⟨mRat, mOR, huR, hdR, ⟨qn, qd, hRC, _, _⟩, hOR⟩ := sep_iff.mp
      (fperm% hRest' : (BigRat.AtRat st (sDen + 16#64) 0 ⋆ _) mRest)
    have hF1 := sep_iff.mpr ⟨mRat, mOR, huR, hdR, hRC, hOR⟩
    refine ⟨qn, qd, loadVal_cell64 (fperm% hF1), ?_⟩
    have h2 := loadVal_cell64 (fperm% hF1 : (cell64 (sDen + 16#64 + 8#64) qd ⋆ _) mRest)
    rwa [show sDen + 16#64 + 8#64 = sDen + 24#64 by rw [BitVec.add_assoc]; rfl] at h2
  have hDenR : FmpzMpolyReads st mRest (sDen + 104#64) P1 := by
    obtain ⟨mP1, _, hu1, hd1, hP1, _⟩ := sep_iff.mp
      (fperm% hRest' : (FmpzMpolyAt st (sDen + 104#64) P1 ⋆ _) mRest)
    exact ⟨mP1, by rw [← hu1]; exact memSub_union_left hd1, hP1⟩
  obtain ⟨mDH, _, huDH, hdDH, hDH, _⟩ := sep_iff.mp
    (fperm% hSD :
      ((cell64 (sDen + 64#64) cPtr ⋆ cell64 (sDen + 72#64) ePtr ⋆
        cell64 (sDen + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
        cell64 (sDen + 88#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (sDen + 96#64) (BitVec.ofNat 64 Dx.nvars)) ⋆ _) mSD)
  have hDH' : (cell64 (sDen + 64#64) cPtr ⋆ cell64 (sDen + 64#64 + 8#64) ePtr ⋆
      cell64 (sDen + 64#64 + 16#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
      cell64 (sDen + 64#64 + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (sDen + 64#64 + 32#64) (BitVec.ofNat 64 Dx.nvars)) mDH := by
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide,
      show (64#64 : BitVec 64) + 16#64 = 80#64 by decide,
      show (64#64 : BitVec 64) + 24#64 = 88#64 by decide,
      show (64#64 : BitVec 64) + 32#64 = 96#64 by decide] using hDH
  have hSubDH_SD : memSub mDH mSD := by rw [← huDH]; exact memSub_union_left hdDH
  have hSubSD_Rest : memSub mSD mRest := by rw [← huSZ]; exact memSub_union_left hdSZ
  have hSubDH_Rest : memSub mDH mRest := memSub_trans hSubDH_SD hSubSD_Rest
  have hSubZ_ZF : memSub mZ mZF := by rw [← huZF]; exact memSub_union_left hdZF
  have hSubZF_Rest : memSub mZF mRest := by rw [← huSZ]; exact memSub_union_right
  have hSubZ_Rest : memSub mZ mRest := memSub_trans hSubZ_ZF hSubZF_Rest
  have hDisjDH_Z : mDH.inter mZ = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
    exact (eq_empty_iff_forall_not_mem.mp hdSZ a)
      (by rw [inter_eq, mem_inter_iff]; exact
        ⟨mem_of_memSub hSubDH_SD ha.1, mem_of_memSub hSubZ_ZF ha.2⟩)
  have hSubZ_m : memSub mZ m := memSub_trans hSubZ_Rest (by rw [← huCR]; exact memSub_union_right)
  have hFromDen : FmpzMpolyReads st mZ (zPtr + 104#64) Dx →
      CaReadable L st cs mRest sDen (.mpolyQ fi Dx P1) := fun hDR => by
    obtain ⟨hC0, hE0, hA0⟩ := caDecide_mpoly_den_hdr_loads hDR hSubZ_m hLdC hLdE hLdA
    have hNumM := caLogCand_fmpzMpolyAt_rehead hDisjDH_Z hDR hC0 hE0 hA0 hDH'
    obtain ⟨mS, hS, hAt⟩ := hNumM
    exact Or.inl ⟨hldFi, hldSp, hldRat, mpolyQIsCanonical_over_one hCanD,
      ⟨mS, memSub_trans hS (memSub_union_both hSubDH_Rest hSubZ_Rest), hAt⟩,
      by simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
           using hDenR⟩
  have hRdSD : CaReadable L st cs mRest sDen (.mpolyQ fi Dx P1) := by
    rcases hRdZ with hRd | ⟨aidx, haLt, hPtrEq, hArgGet⟩ | hSh
    · exact hFromDen (by simpa only [BitVec.add_assoc,
        show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using hRd.2.2.2.2.2)
    · refine Or.inr (Or.inr ⟨fi, aidx, Nx, Dx, Dx, haLt, hArgGet, Or.inr rfl, rfl,
        hldFi, hldSp, hldRat, mpolyQIsCanonical_over_one hCanD, hDenR, fun hDisjSnap => ?_⟩)
      obtain ⟨_, hUnpCtx⟩ :=
        caCtxFullAt_unpack (fperm% hCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) mCtx)
      obtain ⟨hSubSnapCtx, hArgFull⟩ := caArgArrayAt_extract_snap haLt
        (fperm% hUnpCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
      have hArgEq : cs.args[aidx]'haLt = .mpolyQ fi Nx Dx :=
        Option.some.inj ((List.getElem?_eq_getElem haLt).symm.trans hArgGet)
      rw [hArgEq] at hArgFull
      have hArgRd : CaReads st (cs.argSnap aidx) (L.argsPtr + BitVec.ofNat 64 (144 * aidx))
          (.mpolyQ fi Nx Dx) := caFullAt_to_caReads (R := emp) (fperm% hArgFull)
      rw [← hPtrEq] at hArgRd
      have hArgDR : FmpzMpolyReads st (cs.argSnap aidx) (zPtr + 104#64) Dx := by
        simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
          using hArgRd.2.2.2.2.2
      have hSubSnapM : memSub (cs.argSnap aidx) m :=
        memSub_trans hSubSnapCtx (by rw [← huCR]; exact memSub_union_left hdCR)
      obtain ⟨hC0, hE0, hA0⟩ := caDecide_mpoly_den_hdr_loads hArgDR hSubSnapM hLdC hLdE hLdA
      have hDisjDHSnap : mDH.inter (cs.argSnap aidx) = ∅ := by
        rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
        exact (eq_empty_iff_forall_not_mem.mp hDisjSnap a)
          (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.2, mem_of_memSub hSubDH_Rest ha.1⟩)
      have hNumM := caLogCand_fmpzMpolyAt_rehead hDisjDHSnap hArgDR hC0 hE0 hA0 hDH'
      obtain ⟨mS, hS, hAt⟩ := hNumM
      exact ⟨mS, memSub_trans hS (memSub_union_both (memSub_trans hSubDH_Rest memSub_union_right)
        (memSub_union_left hDisjSnap)), hAt⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hEqZ, _, _, _, _, hDenZ, _⟩ := hSh
      cases hEqZ; exact hFromDen hDenZ
  exact sep_iff.mpr ⟨mCtx, mRest, huCR, hdCR, hCtx, ⟨hRdSD, hRest⟩⟩

private def CaLogKeepDen (P : Mem 64 → Prop) (zPtr cPtr ePtr : BitVec 64) (fi len alloc : Nat)
    (m0 : Mem 64) : Prop :=
  P m0 ∧
  loadVal m0 i64 zPtr = some (BitVec.ofNat 64 fi) ∧
  loadVal m0 i64 (zPtr + 104#64) = some cPtr ∧
  loadVal m0 i64 (zPtr + 112#64) = some ePtr ∧
  loadVal m0 i64 (zPtr + 120#64) = some (BitVec.ofNat 64 len) ∧
  loadVal m0 i64 (zPtr + 128#64) = some (BitVec.ofNat 64 alloc)

private theorem caLogKeepDen_fst {P : Mem 64 → Prop} {z c e : BitVec 64} {fi l a : Nat}
    {m : Mem 64} (h : CaLogKeepDen P z c e fi l a m) : P m := h.1

private theorem caReadPre_snd_cd {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {P : Mem 64 → Prop} {m : Mem 64}
    (h : CaReadPre L st cs p x P m) : P m := h.2

private theorem caReadPre_mono_cd {L : CaCtxLayout} {st1 st2 : PoolState} {cs1 cs2 : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st1.Extends st2) (hcs : cs1.Extends cs2) (h : CaReadPre L st1 cs1 p x R m) :
    CaReadPre L st2 cs2 p x R m := ⟨CaReadable.mono hst hcs h.1, h.2⟩

private theorem caReadPairPre_mono_cd {L : CaCtxLayout} {st1 st2 : PoolState}
    {cs1 cs2 : CaCtxState} {px py : BitVec 64} {x y : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st1.Extends st2) (hcs : cs1.Extends cs2) (h : CaReadPairPre L st1 cs1 px py x y R m) :
    CaReadPairPre L st2 cs2 px py x y R m :=
  ⟨CaReadable.mono hst hcs h.1, CaReadable.mono hst hcs h.2.1, h.2.2⟩

private theorem caFullSlot_of_reg144_cd {p : BitVec 64} {m : Mem 64} (h : region p 144 m) :
    CaFullSlot p m := caHdrSlot_to_caFullSlot h

private theorem wp_store_cell64_cd {Γ : Env} {Q : Post [i64]} {X : XPost} {p v0 v : BitVec 64}
    {R : Mem 64 → Prop} {e : Expr Val Cont [i64]} {m : Mem 64}
    (hm : (cell64 p v0 ⋆ R) m)
    (hk : ∀ m', (cell64 p v ⋆ R) m' → wp Γ Q X e m') :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) e) m := by
  obtain ⟨hs, hm'⟩ := store_cell64 v hm
  exact ⟨hs, hk _ hm'⟩

private theorem bv64_shl_one_gt_cd {pr lim : BitVec 64}
    (hge : 64 ≤ pr.toNat) (hle : pr.toNat ≤ lim.toNat) (hlim : lim.toNat ≤ 16777216) :
    pr.toNat < (pr <<< (1 : BitVec 64)).toNat := by
  have hsh : (pr <<< (1 : BitVec 64)).toNat = (pr.toNat * 2) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hsh, Nat.mod_eq_of_lt (by omega)]; omega

private theorem creal_neg_one_not_pos_cd (h : (0 : CReal) < -1) : False :=
  CReal.zero_lt_one.2 (CReal.le_antisymm CReal.zero_lt_one.1 (by grind))

private theorem cComplex_mul_i_eq_zero_cd {z : CComplex}
    (h : CComplex.cMul (0, 1) z = (0, 0)) : z = (0, 0) := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [CComplex.cMul] at h1 h2; apply CComplex.ext <;> dsimp only <;> grind

private theorem cComplex_sub_eq_zero_cd {a b : CComplex}
    (h : CComplex.cSub a b = (0, 0)) : a = b := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [CComplex.cSub] at h1 h2; apply CComplex.ext <;> grind

private theorem cComplex_sub_self_cd (a : CComplex) : CComplex.cSub a a = (0, 0) := by
  apply CComplex.ext <;> simp only [CComplex.cSub] <;> grind

private theorem ca_eval_acb_pre_of_full {L : CaCtxLayout} {ctx tmp ball xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {tmpE x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st tmp tmpE ⋆ AcbSlot ball ⋆
           CaReadPre L st cs xPtr x R) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ AcbSlot ball ⋆
      CaReadPre L st cs tmp tmpE (CaFullAt st tmp tmpE ⋆ CaReadPre L st cs xPtr x R)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp (fperm% hm :
    (CaCtxFullAt L ctx st ar cs ⋆
      (AcbSlot ball ⋆ (CaFullAt st tmp tmpE ⋆ CaReadPre L st cs xPtr x R))) m)
  obtain ⟨mBall, mO, rfl, hdB, hBall, hO⟩ := sep_iff.mp hB
  have hRdT : CaReadPre L st cs tmp tmpE (CaFullAt st tmp tmpE ⋆ CaReadPre L st cs xPtr x R) mO :=
    ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), hO⟩
  exact fperm% (sep_iff.mpr ⟨mCtx, mBall.union mO, hu, hd, hCtx,
    sep_iff.mpr ⟨mBall, mO, rfl, hdB, hBall, hRdT⟩⟩)

private noncomputable abbrev caCertDenNzExpr
    (ctx zPtr sDen db arenaPtr poolPtr : BitVec 64) (nv : Nat)
    (limArg : Arg Val i64) (failRet : BitVec 64) (JCont : Cont []) :
    Expr Val Cont [i64] :=
  (.call (as := [i64]) (bs := []) "ca_init" (Arg.var sDen, ()) fun _ =>
   .load i64 (Arg.var zPtr) fun ldFi =>
   .store (t := i64) (Arg.var ldFi) (Arg.var sDen)
   (.let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 104, ()) } fun p1 =>
    .load i64 (Arg.var p1.1) fun ldC =>
    .let_ { code := .add i64, args := (Arg.var sDen, Arg.imm 64, ()) } fun p2 =>
    .store (t := i64) (Arg.var ldC) (Arg.var p2.1)
    (.let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 112, ()) } fun p3 =>
     .load i64 (Arg.var p3.1) fun ldE =>
     .let_ { code := .add i64, args := (Arg.var sDen, Arg.imm 72, ()) } fun p4 =>
     .store (t := i64) (Arg.var ldE) (Arg.var p4.1)
     (.let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 120, ()) } fun p5 =>
      .load i64 (Arg.var p5.1) fun ldL =>
      .let_ { code := .add i64, args := (Arg.var sDen, Arg.imm 80, ()) } fun p6 =>
      .store (t := i64) (Arg.var ldL) (Arg.var p6.1)
      (.let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 128, ()) } fun p7 =>
       .load i64 (Arg.var p7.1) fun ldA =>
       .let_ { code := .add i64, args := (Arg.var sDen, Arg.imm 88, ()) } fun p8 =>
       .store (t := i64) (Arg.var ldA) (Arg.var p8.1)
       (.let_ { code := .add i64, args := (Arg.var sDen, Arg.imm 96, ()) } fun p9 =>
        .store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var p9.1)
        (.let_ { code := .add i64, args := (Arg.var sDen, Arg.imm 136, ()) } fun p10 =>
         .store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var p10.1)
         (.let_ { code := .add i64, args := (Arg.var sDen, Arg.imm 104, ()) } fun p11 =>
          .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_one"
            (Arg.var arenaPtr, Arg.var p11.1, ()) fun p12 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p12.1, Arg.imm 0, ()) }
            fun p13 =>
          .jnz (Arg.var p13.1) (.ret (Arg.imm failRet, ()))
            (.group (sig := [[i64, i64]]) (fun _Js1 => Blocks.cons (fun p =>
              .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) }
                fun b =>
              .jnz (Arg.var b.1) (.ret (Arg.imm failRet, ())) (.jump JCont ())) Blocks.nil)
             fun Jdone =>
             .group (sig := [[i64]]) (fun Jlp => Blocks.cons (fun pd =>
               .let_ { code := .cmp .ule i64 .bool rfl, args := (Arg.var pd.1, limArg, ()) }
                 fun bLe =>
               .jnz (Arg.var bLe.1)
                 (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
                    (Arg.var ctx, Arg.var db, Arg.var sDen, Arg.var pd.1, ()) fun rE =>
                  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rE.1, Arg.imm 0, ()) }
                    fun bE =>
                  .jnz (Arg.var bE.1) (.ret (Arg.imm failRet, ()))
                    (.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
                       (Arg.var poolPtr, Arg.var db, ()) fun rZ =>
                     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rZ.1, Arg.imm 0, ()) }
                       fun bZ =>
                     .jnz (Arg.var bZ.1)
                       (.jump Jdone.1 (Arg.imm 1, Arg.var pd.1, ()))
                       (.let_ { code := .shl i64, args := (Arg.var pd.1, Arg.imm 1, ()) } fun pn =>
                        .jump Jlp.1 (Arg.var pn.1, ()))))
                 (.jump Jdone.1 (Arg.imm 0, Arg.var pd.1, ()))) Blocks.nil)
             fun Jlp => .jump Jlp.1 (Arg.imm 64, ()))))))))))

private theorem caCertDenNz_loop (Γ : Env)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    {L : CaCtxLayout} {ctx sDen db failRet : BitVec 64} {limArg : Arg Val i64}
    {st stI : PoolState} {ar ar1 : ArenaState} {cs csI : CaCtxState}
    {Dx : FmpzMpoly} {env : Nat → CComplex} {sDenE : CaElemRef}
    {DFrame : PoolState → CaCtxState → Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {JCont : Cont []} {m1 : Mem 64}
    (hStep1 : CaStep st stI ar ar1 cs csI) (har1 : ar1.Wf) (hcsIWf : csI.Wf L)
    (hLimLe : limArg.val.toNat ≤ 16777216) (hwfSD : CaElemWf csI sDenE)
    (hDenSD : caDen csI.toRef sDenE = some (evalMpolyC Dx env))
    (hRdMono : ∀ {st1 st2 : PoolState} {cs1 cs2 : CaCtxState} {m0 : Mem 64},
      st1.Extends st2 → cs1.Extends cs2 →
      CaReadPre L st1 cs1 sDen sDenE (DFrame st1 cs1) m0 →
      CaReadPre L st2 cs2 sDen sDenE (DFrame st2 cs2) m0)
    (hFailP : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
      CaStep st stP ar ar1 cs csP →
      (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ CaReadPre L stP csP sDen sDenE (DFrame stP csP)) m' →
      Q (failRet, ()) m')
    (hOkP : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
      CaStep st stP ar ar1 cs csP → evalMpolyC Dx env ≠ (0, 0) →
      (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ DFrame stP csP) m' → JCont () m')
    (hm1 : (CaCtxFullAt L ctx stI ar1 csI ⋆ AcbSlot db ⋆
            CaReadPre L stI csI sDen sDenE (DFrame stI csI)) m1) :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun _Js1 => Blocks.cons (fun p =>
        .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) } fun b =>
        .jnz (Arg.var b.1) (.ret (Arg.imm failRet, ())) (.jump JCont ())) Blocks.nil)
       fun Jdone =>
       .group (sig := [[i64]]) (fun Jlp => Blocks.cons (fun pd =>
         .let_ { code := .cmp .ule i64 .bool rfl, args := (Arg.var pd.1, limArg, ()) } fun bLe =>
         .jnz (Arg.var bLe.1)
           (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
              (Arg.var ctx, Arg.var db, Arg.var sDen, Arg.var pd.1, ()) fun rE =>
            .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rE.1, Arg.imm 0, ()) }
              fun bE =>
            .jnz (Arg.var bE.1) (.ret (Arg.imm failRet, ()))
              (.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
                 (Arg.var L.poolPtr, Arg.var db, ()) fun rZ =>
               .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rZ.1, Arg.imm 0, ()) }
                 fun bZ =>
               .jnz (Arg.var bZ.1)
                 (.jump Jdone.1 (Arg.imm 1, Arg.var pd.1, ()))
                 (.let_ { code := .shl i64, args := (Arg.var pd.1, Arg.imm 1, ()) } fun pn =>
                  .jump Jlp.1 (Arg.var pn.1, ()))))
           (.jump Jdone.1 (Arg.imm 0, Arg.var pd.1, ()))) Blocks.nil)
       fun Jlp => .jump Jlp.1 (Arg.imm 64, ())) m1 := by
  refine wp_join_state (α := BitVec 64 × BitVec 64 × PoolState × CaCtxState)
    (proj := fun s => (s.1, s.2.1, ()))
    (fun ⟨dnz, _, stD, csD⟩ mD => CaStep st stD ar ar1 cs csD ∧
      (dnz ≠ 0#64 → evalMpolyC Dx env ≠ (0, 0)) ∧
      (CaCtxFullAt L ctx stD ar1 csD ⋆ AcbSlot db ⋆
        CaReadPre L stD csD sDen sDenE (DFrame stD csD)) mD)
    (fun _ ⟨dnz, _, stD, csD⟩ mD ⟨hStepD, hNzD, hmD⟩ => by
      dsimp only [Blocks.get]
      fguard_split _ hNz
      · fsteps_straight; exact hFailP stD csD _ mD hStepD (fperm% hmD)
      · fsteps_straight; fsep_apply [caReadPre_snd_cd] at hmD
        exact hOkP stD csD _ mD hStepD (hNzD hNz) (fperm% hmD))
    (fun Jdone hJdone => ?_)
  let InvD : BitVec 64 × PoolState × CaCtxState → Prop := fun ⟨pr, stP, csP⟩ =>
    64 ≤ pr.toNat ∧ CaStep st stP ar ar1 cs csP ∧ csI.Extends csP ∧ stI.Extends stP
  let MemD : BitVec 64 × PoolState × CaCtxState → Mem 64 → Prop := fun ⟨_, stP, csP⟩ =>
    CaCtxFullAt L ctx stP ar1 csP ⋆ AcbSlot db ⋆ CaReadPre L stP csP sDen sDenE (DFrame stP csP)
  refine wp_while_record
    (α := BitVec 64 × PoolState × CaCtxState) (proj := fun s => (s.1, ()))
    (μ := fun s => 2 ^ 64 - s.1.toNat) InvD MemD emp
    (fun Jlp hJlp => by
      fsteps_straight
      exact hJlp (64#64, stI, csI) m1
        ⟨by decide, hStep1, CaCtxState.Extends.refl csI, PoolState.Extends.refl stI⟩
        (by dsimp only [MemD]; fperm hm1))
    (fun Jlp ⟨pr, stP, csP⟩ mlP ⟨hprGe, hStepP, hcsIP, hstIP⟩ hmlP ihP => ?_)
  dsimp only [Blocks.get]; dsimp only [MemD] at hmlP
  fguard_split hLeLim _
  · have hEvalPre : (CaCtxFullAt L ctx stP ar1 csP ⋆ AcbSlot db ⋆
        CaReadPre L stP csP sDen sDenE (CaReadPre L stP csP sDen sDenE (DFrame stP csP))) mlP := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (fperm% hmlP :
        ((CaCtxFullAt L ctx stP ar1 csP ⋆ AcbSlot db) ⋆
          CaReadPre L stP csP sDen sDenE (DFrame stP csP)) mlP)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨hO.1, hO⟩⟩
    refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stP, ar1, csP, sDenE, _, hStepP.1, har1, caElemWf_mono_ctx hcsIP hwfSD,
      fperm% hEvalPre, fun rcE stE csE vrE mE hrcE hStepE => ?_⟩
    dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
    · subst h1E; fguard
      have hStep0E := CaStep.trans hStepP hStepE
      have hcsIE := CaCtxState.Extends.trans hcsIP hStepE.2.2.2.2.1
      have hstIE := PoolState.Extends.trans hstIP hStepE.2.1
      fsep_apply [hRdMono hStepE.2.1 hStepE.2.2.2.2.1] at hmE
      obtain ⟨FpE, hSpPE, _, _⟩ :=
        caCtxFullAt_split_pool (fperm% hmE : (CaCtxFullAt L ctx stE ar1 csE ⋆ _) mE)
      refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
      refine ⟨stE, vrE, _, hStep0E.1, fperm% hSpPE, fun rcZ hrcZ hNot0 => ?_⟩
      dsimp only
      fsep_apply [acbAt_to_slotC] at hmE
      fguard_split hz0 _
      · subst hz0; fsteps_straight
        refine hJdone (1#64, pr, stE, csE) mE ⟨hStep0E, fun _ hEq0 => ?_, fperm% hmE⟩
        have hC := hContE (evalMpolyC Dx env) (caDen_mono_ctx hcsIWf hcsIE hDenSD)
        rw [hEq0] at hC; exact hNot0 rfl hC
      · fsteps_straight
        have hShiftGt := bv64_shl_one_gt_cd hprGe hLeLim hLimLe
        exact ihP (pr <<< (1 : BitVec 64), stE, csE) mE (by dsimp only; omega)
          ⟨by omega, hStep0E, hcsIE, hstIE⟩ (by dsimp only [MemD]; fperm hmE)
    · subst h0E; fguard; fsteps_straight
      fsep_apply [hRdMono hStepE.2.1 hStepE.2.2.2.2.1] at hmE
      exact hFailP stE csE _ mE (CaStep.trans hStepP hStepE) (fperm% hmE)
  · fsteps_straight
    exact hJdone (0#64, pr, stP, csP) mlP ⟨hStepP, fun h => absurd rfl h, fperm% hmlP⟩

private theorem caCertDenNz_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    {L : CaCtxLayout} {ctx zPtr sDen db failRet : BitVec 64} {limArg : Arg Val i64}
    {st stI : PoolState} {ar arE : ArenaState} {cs csI : CaCtxState}
    {fi : Nat} {Nx Dx : FmpzMpoly} {es : List Nat} {ideal : List FmpzMpoly}
    {isVieta : Bool} {sc : Int} {vp : FmpzPoly}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {JCont : Cont []} {mE : Mem 64}
    (hStepE : CaStep st stI ar arE cs csI)
    (hGetFI : csI.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hnvD : Dx.nvars = es.length) (hnvLt : Dx.nvars < 2 ^ 24)
    (hCanD : mpolyIsCanonical Dx) (hU32D : mpolyExpsU32 Dx.terms)
    (hesLt : ∀ i ∈ es, i < cs.exts.length) (hLimLe : limArg.val.toNat ≤ 16777216)
    (hmE : (CaCtxFullAt L ctx stI arE csI ⋆ region sDen 144 ⋆ region db 80 ⋆
            CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R ⋆ PExtra) mE)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (failRet, ()) m')
    (hJCont : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      evalMpolyC Dx ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env ≠ (0, 0) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R ⋆ PExtra) m' →
      JCont () m') :
    wp Γ Q X (caCertDenNzExpr ctx zPtr sDen db L.arenaPtr L.poolPtr Dx.nvars limArg failRet JCont)
      mE := by
  dsimp only [caCertDenNzExpr]
  have hcsIWf : csI.Wf L :=
    (caCtxFullAt_unpack (fperm% hmE : (CaCtxFullAt L ctx stI arE csI ⋆ _) mE)).1
  let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨stI, _, hStepE.1, fperm% [CaHdrSlot] hmE, fun mIn hmIn => ?_⟩
  dsimp only
  have hRdIn : CaReads stI mIn zPtr (.mpolyQ fi Nx Dx) := by
    obtain ⟨mL, _, rfl, hdO, hL, _⟩ := sep_iff.mp (fperm% hmIn :
      ((CaCtxFullAt L ctx stI arE csI ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) ⋆ _) mIn)
    exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
  have hDRIn : FmpzMpolyReads stI mIn (zPtr + 104#64) Dx := by
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
      using hRdIn.2.2.2.2.2
  obtain ⟨mSubIn, hSubIn, cPtrIn, ePtrIn, hsIn, cTailIn, _, _, _, _, _, _, _, hCellsIn⟩ := hDRIn
  let allocIn := hsIn.length + cTailIn.length
  have hldCIn : loadVal mIn i64 (zPtr + 104#64) = some cPtrIn :=
    loadVal_of_memSub hSubIn
      (loadVal_cell64 (fperm% hCellsIn : (cell64 (zPtr + 104#64) cPtrIn ⋆ _) mSubIn))
  have hldEIn : loadVal mIn i64 (zPtr + 112#64) = some ePtrIn := by
    have h := loadVal_of_memSub hSubIn
      (loadVal_cell64 (fperm% hCellsIn : (cell64 (zPtr + 104#64 + 8#64) ePtrIn ⋆ _) mSubIn))
    rwa [show zPtr + 104#64 + 8#64 = zPtr + 112#64 by rw [BitVec.add_assoc]; rfl] at h
  have hldAIn : loadVal mIn i64 (zPtr + 128#64) = some (BitVec.ofNat 64 allocIn) := by
    have h := loadVal_of_memSub hSubIn (loadVal_cell64 (fperm% hCellsIn :
      (cell64 (zPtr + 104#64 + 24#64) (BitVec.ofNat 64 allocIn) ⋆ _) mSubIn))
    rwa [show zPtr + 104#64 + 24#64 = zPtr + 128#64 by rw [BitVec.add_assoc]; rfl] at h
  let CtxNoAr : Mem 64 → Prop := CaCtxNoAr L ctx stI csI
  obtain ⟨hUInQ, hRepackAr⟩ :=
    caCtxFullAt_split_noAr (fperm% hmIn : (CaCtxFullAt L ctx stI arE csI ⋆ _) mIn)
  have hKeep0 : (FlintArenaAt L.arenaPtr arE ⋆
      CaLogKeepDen (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R)
        zPtr cPtrIn ePtrIn fi Dx.terms.length allocIn ⋆
      CaInitAt stI sDen ⋆ region db 80 ⋆ PExtra) mIn := by
    obtain ⟨mKZ, mRest, hu, hd, hKZ, hRest⟩ := sep_iff.mp
      (by dsimp only [CtxNoAr]; fperm hUInQ :
        ((CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) ⋆
        (FlintArenaAt L.arenaPtr arE ⋆ CaInitAt stI sDen ⋆ region db 80 ⋆ PExtra)) mIn)
    have hSubKZ : memSub mKZ mIn := by rw [← hu]; exact memSub_union_left hd
    have hRdKZ : CaReads stI mKZ zPtr (.mpolyQ fi Nx Dx) :=
      caReads_of_argArray (by dsimp only [CtxNoAr, CaCtxNoAr] at hKZ; fperm hKZ)
    have hDRKZ : FmpzMpolyReads stI mKZ (zPtr + 104#64) Dx := by
      simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
        using hRdKZ.2.2.2.2.2
    obtain ⟨hC_KZ, hE_KZ', hA_KZ'⟩ :=
      caDecide_mpoly_den_hdr_loads hDRKZ hSubKZ hldCIn hldEIn hldAIn
    have hE_KZ : loadVal mKZ i64 (zPtr + 112#64) = some ePtrIn := by
      rwa [show zPtr + 104#64 + 8#64 = zPtr + 112#64 by rw [BitVec.add_assoc]; rfl] at hE_KZ'
    have hA_KZ : loadVal mKZ i64 (zPtr + 128#64) = some (BitVec.ofNat 64 allocIn) := by
      rwa [show zPtr + 104#64 + 24#64 = zPtr + 128#64 by rw [BitVec.add_assoc]; rfl] at hA_KZ'
    have hL_KZ : loadVal mKZ i64 (zPtr + 120#64) = some (BitVec.ofNat 64 Dx.terms.length) := by
      obtain ⟨mS, hS, _, _, _, _, _, _, _, _, _, _, _, hC'⟩ := hDRKZ
      have hv := loadVal_of_memSub hS (loadVal_cell64 (fperm% hC' :
        (cell64 (zPtr + 104#64 + 16#64) (BitVec.ofNat 64 Dx.terms.length) ⋆ _) mS))
      rwa [show zPtr + 104#64 + 16#64 = zPtr + 120#64 by rw [BitVec.add_assoc]; rfl] at hv
    have hKZ' : CaLogKeepDen (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R)
        zPtr cPtrIn ePtrIn fi Dx.terms.length allocIn mKZ :=
      ⟨hKZ, hRdKZ.1, hC_KZ, hE_KZ, hL_KZ, hA_KZ⟩
    exact fperm% (sep_iff.mpr ⟨mKZ, mRest, hu, hd, hKZ', hRest⟩)
  have hLdK : ∀ {m0 : Mem 64} {F0 : Mem 64 → Prop},
      (CaLogKeepDen (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R)
        zPtr cPtrIn ePtrIn fi Dx.terms.length allocIn ⋆ F0) m0 →
      loadVal m0 i64 zPtr = some (BitVec.ofNat 64 fi) ∧
      loadVal m0 i64 (zPtr + 104#64) = some cPtrIn ∧
      loadVal m0 i64 (zPtr + 112#64) = some ePtrIn ∧
      loadVal m0 i64 (zPtr + 120#64) = some (BitVec.ofNat 64 Dx.terms.length) ∧
      loadVal m0 i64 (zPtr + 128#64) = some (BitVec.ofNat 64 allocIn) := fun h => by
    obtain ⟨_, _, rfl, hd, ⟨_, h1, h2, h3, h4, h5⟩, _⟩ := sep_iff.mp h
    exact ⟨loadVal_of_memSub (memSub_union_left hd) h1, loadVal_of_memSub (memSub_union_left hd) h2,
      loadVal_of_memSub (memSub_union_left hd) h3, loadVal_of_memSub (memSub_union_left hd) h4,
      loadVal_of_memSub (memSub_union_left hd) h5⟩
  unfold CaInitAt at hKeep0
  refine ⟨BitVec.ofNat 64 fi, (hLdK (fperm% hKeep0)).1, ?_⟩
  refine wp_store_cell64_cd (fperm% hKeep0 : (cell64 sDen 0#64 ⋆ _) mIn) fun ms1 hm1 => ?_
  fsteps_straight; refine ⟨cPtrIn, (hLdK (fperm% hm1)).2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_cd (fperm% hm1 : (cell64 (sDen + 64#64) 0#64 ⋆ _) ms1) fun ms2 hm2 => ?_
  fsteps_straight; refine ⟨ePtrIn, (hLdK (fperm% hm2)).2.2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_cd (fperm% hm2 : (cell64 (sDen + 72#64) 0#64 ⋆ _) ms2) fun ms3 hm3 => ?_
  fsteps_straight; refine ⟨BitVec.ofNat 64 Dx.terms.length, (hLdK (fperm% hm3)).2.2.2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_cd (fperm% hm3 : (cell64 (sDen + 80#64) 0#64 ⋆ _) ms3) fun ms4 hm4 => ?_
  fsteps_straight; refine ⟨BitVec.ofNat 64 allocIn, (hLdK (fperm% hm4)).2.2.2.2, ?_⟩
  fsteps_straight
  refine wp_store_cell64_cd (fperm% hm4 : (cell64 (sDen + 88#64) 0#64 ⋆ _) ms4) fun ms5 hm5 => ?_
  fsteps_straight
  refine wp_store_cell64_cd (fperm% hm5 : (cell64 (sDen + 96#64) 0#64 ⋆ _) ms5) fun ms6 hm6 => ?_
  fsteps_straight
  refine wp_store_cell64_cd (fperm% hm6 : (cell64 (sDen + 136#64) 0#64 ⋆ _) ms6) fun ms7 hm7 => ?_
  fsteps_straight
  obtain ⟨mL0, mOD0, huD0, hdD0, hL0, hOD0⟩ := sep_iff.mp (fperm% hm7 :
    ((FlintArenaAt L.arenaPtr arE ⋆
      (cell64 (sDen + 104#64) 0#64 ⋆ cell64 (sDen + 112#64) 0#64 ⋆
       cell64 (sDen + 120#64) 0#64 ⋆ cell64 (sDen + 128#64) 0#64 ⋆
       cell64 (sDen + 136#64) (BitVec.ofNat 64 Dx.nvars))) ⋆ _) ms7)
  obtain ⟨mAr0, mDen0, huA0, hdA0, hAr0, hDen0⟩ := sep_iff.mp hL0
  have hDen0' : (fun m0 => ∃ c e : BitVec 64,
      (cell64 (sDen + 104#64) c ⋆ cell64 (sDen + 104#64 + 8#64) e ⋆
       cell64 (sDen + 104#64 + 16#64) 0#64 ⋆ cell64 (sDen + 104#64 + 24#64) 0#64 ⋆
       cell64 (sDen + 104#64 + 32#64) (BitVec.ofNat 64 Dx.nvars)) m0) mDen0 :=
    ⟨0#64, 0#64, by
      simpa only [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide,
        show (104#64 : BitVec 64) + 16#64 = 120#64 by decide,
        show (104#64 : BitVec 64) + 24#64 = 128#64 by decide,
        show (104#64 : BitVec 64) + 32#64 = 136#64 by decide] using hDen0⟩
  have hMpPre : ((FlintArenaAt L.arenaPtr arE ⋆ fun m0 => ∃ c e : BitVec 64,
      (cell64 (sDen + 104#64) c ⋆ cell64 (sDen + 104#64 + 8#64) e ⋆
       cell64 (sDen + 104#64 + 16#64) 0#64 ⋆ cell64 (sDen + 104#64 + 24#64) 0#64 ⋆
       cell64 (sDen + 104#64 + 32#64) (BitVec.ofNat 64 Dx.nvars)) m0) ⋆ _) ms7 :=
    sep_iff.mpr ⟨mL0, mOD0, huD0, hdD0, sep_iff.mpr ⟨mAr0, mDen0, huA0, hdA0, hAr0, hDen0'⟩, hOD0⟩
  refine wp_call_spec hMpOne ?_; dsimp only [vals, Arg.val]
  refine ⟨stI, arE, Dx.nvars, _, hStepE.1, hStepE.2.2.1, hnvLt, hMpPre,
    fun rc1 ar1 m1 hrc1 har1 hExt1 => ?_⟩
  dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fguard
    have hLd1 := hLdK (fperm% hm1 :
      (CaLogKeepDen (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R)
        zPtr cPtrIn ePtrIn fi Dx.terms.length allocIn ⋆ _) m1)
    fsep_apply [caLogKeepDen_fst] at hm1
    have hm1Ctx := hRepackAr ar1 _ m1 (by dsimp only [CtxNoAr] at hm1; fperm hm1)
    have hStep1 := CaStep.trans hStepE (CaStep.of_arena hStepE.1 har1 hExt1)
    fsep_apply [caTail_region80_to_acbSlot] at hm1Ctx
    have hRdSD1 := caLogCand_sden_readable (FOut := AcbSlot db) (F := PExtra)
      (fperm% hm1Ctx) hCanD hLd1.2.1 hLd1.2.2.1 hLd1.2.2.2.2
    let sDenE : CaElemRef := .mpolyQ fi Dx ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩
    have hwfSD : CaElemWf csI sDenE := by
      refine ⟨es, ideal, isVieta, sc, vp, hGetFI, hnvD, hnvD, mpolyQIsCanonical_over_one hCanD,
        hU32D, ?_⟩
      intro t ht e he; simp at ht; subst ht; simp at he; rcases he with ⟨_, rfl⟩; decide
    have hDenSD : caDen csI.toRef sDenE = some (evalMpolyC Dx env) := by
      have hGetRef : csI.toRef.fields[fi]? =
          some ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef csI.exts) := by
        simp [CaCtxState.toRef, hGetFI]
      have hEnvEq : ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef csI.exts).env = env := by
        funext k; simp only [env, CaFieldEntry.toRef, CaFieldRef.env]
        by_cases hk : k < es.length
        · have hek : es[k]'hk < cs.exts.length := hesLt _ (List.getElem_mem hk)
          obtain ⟨e0, eI, h0, hI, hke, _, _, _⟩ := hStepE.2.2.2.2.1.2.2.2.1 (es[k]'hk) hek
          cases isVieta <;> simp [List.getElem?_eq_getElem hk, h0, hI, hke]
        · cases isVieta <;> simp [List.getElem?_eq_none (Nat.not_lt.mp hk)]
      simp only [caDen, sDenE, hGetRef, hEnvEq, evalMpolyC_one_cd]
      split
      · rw [hEnvEq, evalMpolyC_one_cd] at ‹_›; exact absurd ‹_› CComplex.zero_ne_one.symm
      · congr 1; exact cComplex_cDiv_one _
    let DFrame : PoolState → CaCtxState → Mem 64 → Prop := fun stP csP =>
      cell64 sDen (BitVec.ofNat 64 fi) ⋆ cell64 (sDen + 8#64) 0#64 ⋆
      BigRat.AtRat stI (sDen + 16#64) 0 ⋆ FmpqPolyEmptySlot (sDen + 32#64) ⋆
      cell64 (sDen + 64#64) cPtrIn ⋆ cell64 (sDen + 72#64) ePtrIn ⋆
      cell64 (sDen + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
      cell64 (sDen + 88#64) (BitVec.ofNat 64 allocIn) ⋆
      cell64 (sDen + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
      FmpzMpolyAt stI (sDen + 104#64) ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ ⋆
      CaReadPre L stP csP zPtr (.mpolyQ fi Nx Dx) R ⋆ PExtra
    have hRdMono : ∀ {st1 st2 : PoolState} {cs1 cs2 : CaCtxState} {m0 : Mem 64},
        st1.Extends st2 → cs1.Extends cs2 →
        CaReadPre L st1 cs1 sDen sDenE (DFrame st1 cs1) m0 →
        CaReadPre L st2 cs2 sDen sDenE (DFrame st2 cs2) m0 := by
      rintro st1 st2 cs1 cs2 m0 hst12 hcs12 ⟨hRd, hDF⟩
      refine ⟨CaReadable.mono hst12 hcs12 hRd, ?_⟩
      dsimp only [DFrame] at hDF ⊢
      fsep_apply [caReadPre_mono_cd hst12 hcs12] at hDF
      exact fperm% hDF
    have hFailP : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
        CaStep st stP ar ar1 cs csP →
        (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ CaReadPre L stP csP sDen sDenE (DFrame stP csP)) m' →
        Q (failRet, ()) m' := fun stP csP P' m' hStP hm' => by
      fsep_apply [caReadPre_snd_cd] at hm'
      dsimp only [DFrame] at hm'
      exact hFail stP ar1 csP _ m' hStP (fperm% hm')
    have hOkP : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
        CaStep st stP ar ar1 cs csP → evalMpolyC Dx env ≠ (0, 0) →
        (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ DFrame stP csP) m' → JCont () m' :=
      fun stP csP P' m' hStP hNz hm' => by
        dsimp only [DFrame] at hm'
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m')
          (P := P' ⋆ cell64 sDen (BitVec.ofNat 64 fi) ⋆ cell64 (sDen + 8#64) 0#64 ⋆
            BigRat.AtRat stI (sDen + 16#64) 0 ⋆ FmpqPolyEmptySlot (sDen + 32#64) ⋆
            cell64 (sDen + 64#64) cPtrIn ⋆ cell64 (sDen + 72#64) ePtrIn ⋆
            cell64 (sDen + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
            cell64 (sDen + 88#64) (BitVec.ofNat 64 allocIn) ⋆
            cell64 (sDen + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
            FmpzMpolyAt stI (sDen + 104#64) ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩)
          har1 (fperm% hm')
        exact hJCont stP arF csP m' (CaStep.trans hStP (CaStep.of_arena hStP.1 harF hExtF))
          hNz (fperm% hmF)
    exact caCertDenNz_loop Γ hEvalAcb hAcbZ hStep1 har1 hcsIWf hLimLe hwfSD hDenSD hRdMono
      hFailP hOkP (by dsimp only [DFrame]; fperm hRdSD1)
  · subst h01; fguard; fsteps_straight
    fsep_apply [caLogKeepDen_fst] at hm1
    have hm1Ctx := hRepackAr ar1 _ m1 (by dsimp only [CtxNoAr] at hm1; fperm hm1)
    exact hFail stI ar1 csI _ m1 (CaStep.trans hStepE (CaStep.of_arena hStepE.1 har1 hExt1))
      (fperm% hm1Ctx)

/-! ## 1. `ca_ext_is_i_wp` (Fn 53) -/

theorem ca_ext_is_i_wp (Γ : Env) (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec) :
    ∀ xs m Q X, caExtIsIFullSpec xs m Q X → Func.wp Γ ca_ext_is_i.body xs m Q X := by
  rintro ⟨ctx, extIdx, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, e, R, hst, har, hGet, hm, hQ⟩
  obtain ⟨hcsWf, hUnp⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, _, _, hUnpQ⟩ := caQqbarCtxPtrs_unpack (fperm% hUnp :
    (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
      _) m)
  have hlt : extIdx.toNat < cs.exts.length := (List.getElem?_eq_some_iff.mp hGet).1
  have heEq : cs.exts[extIdx.toNat]'hlt = e :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hGet)
  have heWf : e.WfAt cs extIdx.toNat := by
    rw [← heEq]; exact hcsWf.2.2.2.2.2.1 extIdx.toNat hlt
  have heBv : BitVec.ofNat 64 extIdx.toNat = extIdx :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt extIdx.isLt])
  have hmul224 : extIdx * 224 = BitVec.ofNat 64 (224 * extIdx.toNat) := by
    conv => lhs; rw [← heBv]
    exact bv64_mul_224_eq extIdx.toNat
  obtain ⟨mEx, mPoolRest, huEx, hdEx, hExArr, hPoolRest⟩ := sep_iff.mp (fperm% hUnpQ :
    (CaExtArrayAt st L.extsPtr cs.exts ⋆ (BiPool.At L.poolPtr st ⋆ _)) m)
  obtain ⟨F1, hEx1⟩ := caExtArrayAt_split_elem hlt (fperm% hExArr :
    (CaExtArrayAt st L.extsPtr cs.exts ⋆ emp) mEx)
  rw [heEq] at hEx1
  have hExt0 : ∃ FR : Mem 64 → Prop,
      (CaExtFullAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)) e ⋆
        (BiPool.At L.poolPtr st ⋆ FR)) m :=
    ⟨_, fperm% (sep_iff.mpr ⟨mEx, mPoolRest, huEx, hdEx, hEx1, hPoolRest⟩)⟩
  obtain ⟨_, hExt0'⟩ := hExt0
  obtain ⟨mE, mF, huE, hdE, ⟨hash, auxFlag, hECells⟩, hF⟩ := sep_iff.mp hExt0'
  have hExtFlat := sep_iff.mpr ⟨mE, mF, huE, hdE, hECells, hF⟩
  have hldKind : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)) =
      some (caExtTag e.kind) := loadVal_cell64 (fperm% hExtFlat)
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, ca_ext_is_i, ca_ext_is_i_body]
  fsteps_straight; refine ⟨L.extsPtr, caCtxFullAt_load_exts hm, ?_⟩
  fsteps_straight; rw [hmul224]
  refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, ?_⟩
  fsteps_straight; refine ⟨L.poolPtr, caCtxFullAt_load_pool hm, ?_⟩
  fsteps_straight; refine ⟨caExtTag e.kind, hldKind, ?_⟩
  cases hKind : e.kind with
  | constPi | constLog2 | expOf _ | sqrtOf _ | logOf _ | atanOf _ | atanhOf _ =>
    dsimp only [caExtTag]; fguard; fsteps_straight; exact hRet0
  | qqbar poly z =>
    dsimp only [caExtTag]; fguard
    rw [hKind] at hExtFlat; dsimp only at hExtFlat
    obtain ⟨mPoly, mOP, huP, hdP, ⟨_, cPtr, hs, tail, hhsLen, htotLt, hListDen, hPolyCells⟩, hOP⟩ :=
      sep_iff.mp (fperm% hExtFlat :
        (FmpzPolyAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64) poly ⋆ _) m)
    have hPFlat := sep_iff.mpr ⟨mPoly, mOP, huP, hdP, hPolyCells, hOP⟩
    have hldLen : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 40#64) =
        some (BitVec.ofNat 64 poly.length) := by
      have h := loadVal_cell64 (fperm% hPFlat :
        (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 + 8#64)
          (BitVec.ofNat 64 poly.length) ⋆ _) m)
      rwa [show L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 + 8#64 =
        L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 40#64 by rw [BitVec.add_assoc]; rfl] at h
    fsteps_straight; refine ⟨BitVec.ofNat 64 poly.length, hldLen, ?_⟩
    fguard_ok hRet0 => hlenEq3
    have hlen3 : poly.length = 3 := by
      have := congrArg BitVec.toNat hlenEq3
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (3#64 : BitVec 64).toNat = 3 from rfl] at this
    have hldCPtr : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64) =
        some cPtr := loadVal_cell64 (fperm% hPFlat)
    have hldH0 : loadVal m i64 (cPtr + 0#64) = some (hs[0]'(by omega)) := by
      have h := loadVal_array64 (i := 0) (by simp; omega : 0 < (hs ++ tail).length)
        (fperm% hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
      rw [List.getElem_append_left (by omega)] at h
      simpa only [Nat.mul_zero] using h
    have hldH1 : loadVal m i64 (cPtr + 8#64) = some (hs[1]'(by omega)) := by
      have h := loadVal_array64 (i := 1) (by simp; omega : 1 < (hs ++ tail).length)
        (fperm% hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
      rw [List.getElem_append_left (by omega)] at h
      simpa only [show 8 * 1 = 8 by decide] using h
    have hldH2 : loadVal m i64 (cPtr + 16#64) = some (hs[2]'(by omega)) := by
      have h := loadVal_array64 (i := 2) (by simp; omega : 2 < (hs ++ tail).length)
        (fperm% hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
      rw [List.getElem_append_left (by omega)] at h
      simpa only [show 8 * 2 = 16 by decide] using h
    obtain ⟨Fp, hSpP, _, _⟩ := caCtxFullAt_split_pool hm
    have hOneDen : BigInt.Denotes st 3#64 1 :=
      Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
    fsteps_straight; refine ⟨cPtr, hldCPtr, ?_⟩
    fsteps_straight; refine ⟨hs[0]'(by omega), hldH0, ?_⟩
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st, poly[0]'(by omega), 1, _, hst,
      bigIntListDenotes_getElem hListDen 0 (by omega) (by omega), hOneDen, fperm% hSpP, ?_⟩
    dsimp only; fguard_split hc0Eq _
    · have hp0 : poly[0]'(by omega) = 1 := cmpInt64_eq_zero_iff.mp hc0Eq
      fsteps_straight; refine ⟨cPtr, hldCPtr, ?_⟩
      fsteps_straight; refine ⟨hs[1]'(by omega), hldH1, ?_⟩
      fguard_split hh1Eq _
      · have hp1 : poly[1]'(by omega) = 0 :=
          (bigInt_denotes_zero_iff
            (bigIntListDenotes_getElem hListDen 1 (by omega) (by omega))).mp hh1Eq
        fsteps_straight; refine ⟨cPtr, hldCPtr, ?_⟩
        fsteps_straight; refine ⟨hs[2]'(by omega), hldH2, ?_⟩
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st, poly[2]'(by omega), 1, _, hst,
          bigIntListDenotes_getElem hListDen 2 (by omega) (by omega), hOneDen, fperm% hSpP, ?_⟩
        dsimp only; fguard_split hc2Eq _
        · have hp2 : poly[2]'(by omega) = 1 := cmpInt64_eq_zero_iff.mp hc2Eq
          obtain ⟨mAcb, mOA, huA, hdA, hAcb, hOA⟩ := sep_iff.mp (fperm% hExtFlat :
            (AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 136#64) e.enc ⋆ _) m)
          unfold AcbAt at hAcb
          have hAFlat := sep_iff.mpr ⟨mAcb, mOA, huA, hdA, hAcb, hOA⟩
          have hArbIm : ∃ FIm : Mem 64 → Prop, (BiPool.At L.poolPtr st ⋆
              ArbAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 176#64) e.enc.2 ⋆
              FIm) m := by
            have h1 : ∃ FIm : Mem 64 → Prop, (BiPool.At L.poolPtr st ⋆
                ArbAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 136#64 + 40#64)
                  e.enc.2 ⋆ FIm) m := ⟨_, fperm% hAFlat⟩
            rwa [show L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 136#64 + 40#64 =
              L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 176#64 by
                rw [BitVec.add_assoc]; rfl] at h1
          obtain ⟨FIm, hArbIm'⟩ := hArbIm
          fsteps_straight; refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
          refine ⟨st, e.enc.2, FIm, hst, hArbIm', fun rcP hrcP hPos => ?_⟩
          dsimp only; fguard_split hPosNz _
          · fsteps_straight
            have hrc1 : rcP = 1#64 := by rcases hrcP with rfl | rfl; exact absurd rfl hPosNz; rfl
            refine hQ 1#64 (Or.inr rfl) (fun _ => ?_)
            have hPolyEq : poly = [1, 0, 1] := by
              rcases poly with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
              simp at hp0 hp1 hp2; rw [hp0, hp1, hp2]
            have hRoot : evalZPolyC [1, 0, 1] z = (0, 0) := by
              have hw := heWf.1; rw [hKind, hPolyEq] at hw; exact hw.2
            have hz2Pos : (0 : CReal) < z.2 :=
              hPos hrc1 z.2 (by have h := heWf.2.1; rw [hKind] at h; exact h.2)
            rcases evalZPolyC_one_zero_one_roots hRoot with h1 | hm1
            · rw [hKind]; exact h1
            · rw [hm1] at hz2Pos; exact (creal_neg_one_not_pos_cd hz2Pos).elim
          · fsteps_straight; exact hRet0
        · fsteps_straight; exact hRet0
      · fsteps_straight; exact hRet0
    · fsteps_straight; exact hRet0

/-! ## 2. Shared Entry Denominator-Nonzero Certification Helper -/

private theorem caReads_load_field_idx {st : PoolState} {m : Mem 64} {p : BitVec 64}
    {x : CaElemRef} (hNotSp : ∀ tag, x ≠ .special tag) (hRd : CaReads st m p x) :
    loadVal m i64 p = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
  cases x with
  | rat _ => exact hRd.1
  | nf _ _ => exact hRd.1
  | mpolyQ _ _ _ => exact hRd.1
  | special tag => exact absurd rfl (hNotSp tag)

private theorem caDecide_cert_den_some_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    {L : CaCtxLayout} {ctx xPtr failRet : BitVec 64} {limArg : Arg Val i64}
    {st st1 : PoolState} {ar ar1 : ArenaState} {cs cs1 : CaCtxState}
    {x : CaElemRef} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jden : Cont []}
    {m1 : Mem 64}
    (hcsWf : cs.Wf L) (hStep1 : CaStep st st1 ar ar1 cs cs1)
    (hwfX : CaElemWf cs x) (hNotSp : ∀ tag, x ≠ .special tag)
    (hLimLe : limArg.val.toNat ≤ 16777216)
    (hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaReadPre L st1 cs1 xPtr x R) m1)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (failRet, ()) m')
    (hJden : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' → (∃ z : CComplex, caDen cs.toRef x = some z) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaReadPre L st' cs' xPtr x R) m' → Jden () m') :
    wp Γ Q X
      (.load i64 (Arg.var (L.fieldsPtr + BitVec.ofNat 64 (96 * caElemFieldIdx x))) fun ldK =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldK, Arg.imm 2, ()) } fun bK =>
       .jnz (Arg.var bK.1)
         (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 104, ()) } fun pDen =>
          .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_is_one"
            (Arg.var L.poolPtr, Arg.var pDen.1, ()) fun rOne =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rOne.1, Arg.imm 0, ()) }
            fun bOne =>
          .jnz (Arg.var bOne.1)
            (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
               (Arg.var L.arenaPtr, Arg.imm 144, ()) fun xDen =>
             .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
               (Arg.var L.arenaPtr, Arg.imm 80, ()) fun db =>
             .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var xDen.1, Arg.imm 0, ()) }
               fun b1 =>
             .jnz (Arg.var b1.1) (.ret (Arg.imm failRet, ()))
               (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var db.1, Arg.imm 0, ()) }
                  fun b2 =>
                .jnz (Arg.var b2.1) (.ret (Arg.imm failRet, ()))
                  (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 136, ()) } fun pNv =>
                   .load i64 (Arg.var pNv.1) fun ldNv =>
                   .call (as := [i64]) (bs := []) "ca_init" (Arg.var xDen.1, ()) fun _ =>
                   .load i64 (Arg.var xPtr) fun ldFi =>
                   .store (t := i64) (Arg.var ldFi) (Arg.var xDen.1)
                   (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 104, ()) } fun p1 =>
                    .load i64 (Arg.var p1.1) fun ldC =>
                    .let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 64, ()) } fun p2 =>
                    .store (t := i64) (Arg.var ldC) (Arg.var p2.1)
                    (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 112, ()) } fun p3 =>
                     .load i64 (Arg.var p3.1) fun ldE =>
                     .let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 72, ()) } fun p4 =>
                     .store (t := i64) (Arg.var ldE) (Arg.var p4.1)
                     (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 120, ()) } fun p5 =>
                      .load i64 (Arg.var p5.1) fun ldL =>
                      .let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 80, ()) } fun p6 =>
                      .store (t := i64) (Arg.var ldL) (Arg.var p6.1)
                      (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 128, ()) } fun p7 =>
                       .load i64 (Arg.var p7.1) fun ldA =>
                       .let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 88, ()) }
                          fun p8 =>
                       .store (t := i64) (Arg.var ldA) (Arg.var p8.1)
                       (.let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 96, ()) }
                          fun p9 =>
                        .store (t := i64) (Arg.var ldNv) (Arg.var p9.1)
                        (.let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 136, ()) }
                           fun p10 =>
                         .store (t := i64) (Arg.var ldNv) (Arg.var p10.1)
                         (.let_ { code := .add i64, args := (Arg.var xDen.1, Arg.imm 104, ()) }
                            fun p11 =>
                          .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_one"
                            (Arg.var L.arenaPtr, Arg.var p11.1, ()) fun p12 =>
                          .let_
                            { code := .cmp .eq i64 .bool rfl,
                              args := (Arg.var p12.1, Arg.imm 0, ()) } fun p13 =>
                          .jnz (Arg.var p13.1) (.ret (Arg.imm failRet, ()))
                            (.group (sig := [[i64, i64]]) (fun _Js1 => Blocks.cons (fun p =>
                              .let_
                                { code := .cmp .eq i64 .bool rfl,
                                  args := (Arg.var p.1, Arg.imm 0, ()) } fun b =>
                              .jnz (Arg.var b.1) (.ret (Arg.imm failRet, ())) (.jump Jden ()))
                              Blocks.nil)
                             fun Jdone =>
                             .group (sig := [[i64]]) (fun Jlp => Blocks.cons (fun pd =>
                               .let_
                                 { code := .cmp .ule i64 .bool rfl,
                                   args := (Arg.var pd.1, limArg, ()) } fun bLe =>
                               .jnz (Arg.var bLe.1)
                                 (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
                                    (Arg.var ctx, Arg.var db.1, Arg.var xDen.1, Arg.var pd.1, ())
                                    fun rE =>
                                  .let_
                                    { code := .cmp .eq i64 .bool rfl,
                                      args := (Arg.var rE.1, Arg.imm 0, ()) } fun bE =>
                                  .jnz (Arg.var bE.1) (.ret (Arg.imm failRet, ()))
                                    (.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
                                       (Arg.var L.poolPtr, Arg.var db.1, ()) fun rZ =>
                                     .let_
                                       { code := .cmp .eq i64 .bool rfl,
                                         args := (Arg.var rZ.1, Arg.imm 0, ()) } fun bZ =>
                                     .jnz (Arg.var bZ.1)
                                       (.jump Jdone.1 (Arg.imm 1, Arg.var pd.1, ()))
                                       (.let_
                                          { code := .shl i64,
                                            args := (Arg.var pd.1, Arg.imm 1, ()) }
                                          fun pn => .jump Jlp.1 (Arg.var pn.1, ()))))
                                 (.jump Jdone.1 (Arg.imm 0, Arg.var pd.1, ()))) Blocks.nil)
                             fun Jlp => .jump Jlp.1 (Arg.imm 64, ()))))))))))))
            (.jump Jden ()))
         (.jump Jden ())) m1 := by
  obtain ⟨hcs1Wf, hU1⟩ := caCtxFullAt_unpack (fperm% hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    have hf0 : 0 < cs1.fields.length := (List.getElem?_eq_some_iff.mp hcs1Wf.2.2.2.2.1).1
    obtain ⟨_, hF0⟩ := caFieldArrayAt_split_elem_dc hf0
      (fperm% hU1 : (CaFieldArrayAt st1 L.fieldsPtr cs1.fields ⋆ _) m1)
    have hF0Eq : cs1.fields[0]'hf0 = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem hf0).symm.trans hcs1Wf.2.2.2.2.1)
    rw [hF0Eq] at hF0; simp only [CaFieldFullAt, caElemFieldIdx, Nat.mul_zero, BitVec.add_zero]
      at hF0 ⊢
    refine ⟨0#64, loadVal_cell64 (fperm% hF0), ?_⟩
    fguard; fsteps_straight
    exact hJden st1 ar1 cs1 m1 hStep1 ⟨(CReal.ofRat q, 0), rfl⟩ hm1
  | nf fi poly =>
    rcases hwfX with ⟨hfiLt, ⟨e0, nfMod, hGetF⟩, _⟩
    have hGetF1 : cs1.fields[fi]? = some (.nf e0 nfMod) := by
      rw [hStep1.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
    have hfiLt1 : fi < cs1.fields.length := (List.getElem?_eq_some_iff.mp hGetF1).1
    obtain ⟨_, hFf⟩ := caFieldArrayAt_split_elem_dc hfiLt1
      (fperm% hU1 : (CaFieldArrayAt st1 L.fieldsPtr cs1.fields ⋆ _) m1)
    have hFEq : cs1.fields[fi]'hfiLt1 = .nf e0 nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt1).symm.trans hGetF1)
    rw [hFEq] at hFf
    obtain ⟨mF, mOF, huF, hdF, ⟨_, hFC⟩, hOF⟩ := sep_iff.mp hFf
    have hFlat := sep_iff.mpr ⟨mF, mOF, huF, hdF, hFC, hOF⟩
    dsimp only [caElemFieldIdx]
    refine ⟨1#64, loadVal_cell64 (fperm% hFlat), ?_⟩
    fguard; fsteps_straight
    exact hJden st1 ar1 cs1 m1 hStep1
      ⟨evalQPolyC poly (((CaFieldEntry.nf e0 nfMod).toRef cs.exts).env 0),
       by simp [caDen, CaCtxState.toRef, hGetF]⟩ hm1
  | mpolyQ fi Nx Dx =>
    rcases hwfX with ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, _, hU32D⟩
    have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    have hGetF1 : cs1.fields[fi]? = some (.mpoly es ideal isVieta sc vp) := by
      rw [hStep1.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
    have hfiLt1 : fi < cs1.fields.length := (List.getElem?_eq_some_iff.mp hGetF1).1
    have hFEq : cs.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    have hFEq1 : cs1.fields[fi]'hfiLt1 = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt1).symm.trans hGetF1)
    have hFldWf := hcsWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt)
    rw [hFEq] at hFldWf
    rcases hFldWf.2 with ⟨hesLt, hesLenLt, _, _, _, _⟩
    obtain ⟨_, hFf⟩ := caFieldArrayAt_split_elem_dc hfiLt1
      (fperm% hU1 : (CaFieldArrayAt st1 L.fieldsPtr cs1.fields ⋆ _) m1)
    rw [hFEq1] at hFf
    obtain ⟨mF, mOF, huF, hdF, ⟨_, _, _, _, _, _, _, hFC⟩, hOF⟩ := sep_iff.mp hFf
    have hFlat := sep_iff.mpr ⟨mF, mOF, huF, hdF, hFC, hOF⟩
    dsimp only [caElemFieldIdx]
    refine ⟨2#64, loadVal_cell64 (fperm% hFlat), ?_⟩
    fguard; fsteps_straight
    have hDenSome : ∀ env, env = ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env →
        evalMpolyC Dx env ≠ (0, 0) → ∃ z, caDen cs.toRef (.mpolyQ fi Nx Dx) = some z := by
      intro env hEnv hNz; subst hEnv
      let ev := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
      refine ⟨caComplexDiv (evalMpolyC Nx ev) (evalMpolyC Dx ev), ?_⟩
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some]
      split
      · exact absurd ‹_› hNz
      · rfl
    obtain ⟨FPR, hSpPR⟩ := caCtxFullAt_split_pool_reads (m := m1) (PExtra := emp) (fperm% hm1)
    refine wp_call_spec hMpIsOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, Dx, FPR, hStep1.1, ?_, ?_⟩
    · obtain ⟨m1a, m1b, hu, hd, hP, ⟨hRd, hF⟩⟩ := sep_iff.mp hSpPR
      exact sep_iff.mpr ⟨m1a, m1b, hu, hd, hP,
        ⟨by simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104 by decide]
          using hRd.2.2.2.2.2, hF⟩⟩
    dsimp only; fguard_split _ hIsOne
    · refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStep1.2.2.1 rfl 144#64 rfl (by decide)
        hm1 (fun xDen arA mA harA hExtA hmA => ?_)
      refine wp_ca_arena_alloc_opt (al := 80) hAlloc harA rfl 80#64 rfl (by decide)
        (fperm% hmA) (fun db arB mB harB hExtB hmB => ?_)
      have hStepB := CaStep.trans hStep1
        (CaStep.of_arena hStep1.1 harB (ArenaState.Extends.trans hExtA hExtB))
      have hFailB : Q (failRet, ()) mB := hFail st1 arB cs1 _ mB hStepB (fperm% hmB)
      fguard_ok hFailB => hd1Nz
      fguard_ok hFailB => hd2Nz
      simp only [show xDen ≠ 0#64 from hd1Nz, show db ≠ 0#64 from hd2Nz, ↓reduceIte] at hmB
      have hRdB : CaReads st1 mB xPtr (.mpolyQ fi Nx Dx) := by
        obtain ⟨mL, _, rfl, hdO, hL, _⟩ := sep_iff.mp (fperm% hmB :
          ((CaCtxFullAt L ctx st1 arB cs1 ⋆ CaReadPre L st1 cs1 xPtr (.mpolyQ fi Nx Dx) R) ⋆ _) mB)
        exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
      have hDRB : FmpzMpolyReads st1 mB (xPtr + 104#64) Dx := by
        simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide]
          using hRdB.2.2.2.2.2
      obtain ⟨mSub, hSub, _, _, _, _, _, _, _, _, _, _, _, hCells⟩ := hDRB
      have hldNv : loadVal mB i64 (xPtr + 136#64) = some (BitVec.ofNat 64 Dx.nvars) := by
        have h := loadVal_of_memSub hSub (loadVal_cell64 (fperm% hCells :
          (cell64 (xPtr + 104#64 + 32#64) (BitVec.ofNat 64 Dx.nvars) ⋆ _) mSub))
        rwa [show xPtr + 104#64 + 32#64 = xPtr + 136#64 by rw [BitVec.add_assoc]; rfl] at h
      fsteps_straight; refine ⟨BitVec.ofNat 64 Dx.nvars, hldNv, ?_⟩
      exact caCertDenNz_wp Γ hInit hMpOne hEvalAcb hAcbZ hStepB hGetF1 hnvD (by omega)
        hCanQ.2.2.1 hU32D hesLt hLimLe (PExtra := emp) (fperm% hmB) hFail
        (fun st' ar' cs' m' hSt' hNz hm' =>
          hJden st' ar' cs' m' hSt' (hDenSome _ rfl hNz) (fperm% hm'))
    · fsteps_straight
      have hDx1 : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩] := by
        by_cases h1 : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩]
        · exact h1
        · simp [h1] at hIsOne
      exact hJden st1 ar1 cs1 m1 hStep1
        (hDenSome _ rfl (evalMpolyC_is_one_ne_zero Dx _ hDx1)) hm1

/-! ## 3. `ca_simplify_logs_is_zero_wp` (Fn 55) -/

theorem ca_simplify_logs_is_zero_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCand : Γ.Has "ca_check_log_lincomb_zero_cand" caCheckLogLincombZeroCandFullSpec) :
    ∀ xs m Q X, caSimplifyLogsIsZeroFullSpec xs m Q X →
      Func.wp Γ ca_simplify_logs_is_zero.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
      obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
      exact hQ 0#64 st' arF cs' m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
        (fun h => absurd h (by decide)) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m xPtr x := caReadable_to_caReads_full hm
  obtain ⟨spX, hldSpX, hspX⟩ :=
    caLog_reads_load_special (by cases x <;> first | trivial | exact hwfX) hRdX
  dsimp only [Func.wp, ca_simplify_logs_is_zero, ca_simplify_logs_is_zero_body]
  fsteps_straight; refine ⟨spX, hldSpX, ?_⟩
  fguard_ok (hFail st ar cs emp m (CaStep.refl cs hst har) (fperm% hm)) => hspX0
  have hNotSpX : ∀ tag, x ≠ .special tag := fun tag h => hspX.mpr ⟨tag, h⟩ hspX0
  -- Step 1: `ca_check_log_lincomb_zero_cand(ctx, x)`
  refine wp_call_spec hCand ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, x, CaReadPre L st cs xPtr x R, hst, har, hwfX, ?_,
    fun rc1 st1 ar1 cs1 m1 hrc1 hStep1 hSound1 hm1 => ?_⟩
  · obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hR⟩⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hRd, hR⟩⟩
  dsimp only; fguard_split h1Nz _
  · fsteps_straight
    have hrcEq1 : rc1 = 1#64 := by rcases hrc1 with rfl | rfl; exact absurd rfl h1Nz; rfl
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hm1
    exact hQ 1#64 st1 ar1 cs1 m1 (Or.inr rfl) hStep1 (fun _ => hSound1 hrcEq1)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  · have hRead1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaReadPre L st1 cs1 xPtr x R) m1 := by
      fsep_apply [caReadPre_mono_cd hStep1.2.1 hStep1.2.2.2.2.1] at hm1; exact fperm% hm1
    have hRdX1 : CaReads st1 m1 xPtr x := caReadable_to_caReads_full hRead1
    fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hRead1, ?_⟩
    fsteps_straight; refine ⟨L.arenaPtr, caCtxFullAt_load_arena hRead1, ?_⟩
    fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hRead1, ?_⟩
    fsteps_straight; refine ⟨L.poolPtr, caCtxFullAt_load_pool hRead1, ?_⟩
    fsteps_straight; refine ⟨L.fieldsPtr, caCtxFullAt_load_fields hRead1, ?_⟩
    fsteps_straight
    refine ⟨BitVec.ofNat 64 (caElemFieldIdx x), caReads_load_field_idx hNotSpX hRdX1, ?_⟩
    fsteps_straight
    rw [show BitVec.ofNat 64 (caElemFieldIdx x) * 96 =
      BitVec.ofNat 64 (96 * caElemFieldIdx x) from bv64_mul_96_dc _]
    refine wp_join0 (fun mD => ∃ stD arD csD z0, CaStep st stD ar arD cs csD ∧
        caDen cs.toRef x = some z0 ∧
        (CaCtxFullAt L ctx stD arD csD ⋆ CaReadPre L stD csD xPtr x R) mD)
      (fun _ mD ⟨stD, arD, csD, z0, hStepD, hz0, hmD⟩ => ?_)
      (fun Jden hJden =>
        caDecide_cert_den_some_wp Γ hAlloc hInit hMpIsOne hMpOne hEvalAcb hAcbZ hcsWf hStep1
          hwfX hNotSpX (by decide) hRead1 hFail
          (fun st' ar' cs' m' hSt' ⟨z0, hz0⟩ hm' => hJden m' ⟨st', ar', cs', z0, hSt', hz0, hm'⟩))
    · refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepD.2.2.1 rfl 144#64 rfl (by decide)
        hmD (fun ic ar2 m2 har2 hExt2 hm2 => ?_)
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
        (fperm% hm2) (fun ix ar3 m3 har3 hExt3 hm3 => ?_)
      have hStep03 :=
        CaStep.trans hStepD (CaStep.of_arena hStepD.1 har3 (ArenaState.Extends.trans hExt2 hExt3))
      have hFail3 : Q (0#64, ()) m3 := hFail stD ar3 csD _ m3 hStep03 (fperm% hm3)
      fguard_ok hFail3 => hicNz
      fguard_ok hFail3 => hixNz
      simp only [show ic ≠ 0#64 from hicNz, show ix ≠ 0#64 from hixNz, ↓reduceIte] at hm3
      fsep_apply! [caFullSlot_of_reg144_cd] at hm3
      refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stD, ar3, csD, CaFullSlot ix ⋆ CaReadPre L stD csD xPtr x R,
        hStep03.1, hStep03.2.2.1, fperm% hm3,
        fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
      dsimp only; refine ⟨fun h1I hwfIc _hscIc hDenIc hmI => ?_, fun h0I hmI => ?_⟩
      · subst h1I; fguard
        have hStep0I := CaStep.trans hStep03 hStepI
        fsep_apply [caReadPre_mono_cd hStepI.2.1 hStepI.2.2.2.2.1] at hmI
        have hMulPre : (CaCtxFullAt L ctx stI arI csI ⋆
            CaBinPre L stI csI ix ic xPtr icE x
              (CaFullAt stI ic icE ⋆ CaReadPre L stI csI xPtr x R)) mI :=
          caFullSlot_readable_to_binPre_ctx (fperm% hmI)
            (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaReadPre L stI csI xPtr x R)
              (fperm% hR)))
            (fun mR hR => by
              obtain ⟨_, mX, rfl, _, _, hRx, _⟩ := sep_iff.mp hR
              exact CaReadable.mono_mem memSub_union_right hRx)
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stI, arI, csI, icE, x, _, hStep0I.1, hStep0I.2.2.1, hwfIc,
          caElemWf_mono_ctx hStep0I.2.2.2.2.1 hwfX, hMulPre,
          fun rcM stM arM csM ixE mM hrcM hStepM => ?_⟩
        dsimp only; refine ⟨fun h1M hwfIx _hscIx hDenIx _ _ hmM => ?_, fun h0M hmM => ?_⟩
        · subst h1M; fguard
          have hStep0M := CaStep.trans hStep0I hStepM
          have hcsMWf : csM.Wf L :=
            (caCtxFullAt_unpack (fperm% hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)).1
          fsep_apply [CaFullAt.mono (p := ic) hStepM.2.1,
            caReadPre_mono_cd hStepM.2.1 hStepM.2.2.2.2.1] at hmM
          have hIxDen : caDen csM.toRef ixE = some (CComplex.cMul (0, 1) z0) :=
            hDenIx (0, 1) z0 hDenIc (caDen_mono_ctx hcsWf hStep0I.2.2.2.2.1 hz0)
          obtain ⟨spIx, fiIx, qnIx, hldSpIx, hldFiIx, hldQnIx, hRatIx, _⟩ :=
            caFullAt_load_fields hcsMWf hwfIx (fperm% hmM : (CaFullAt stM ix ixE ⋆ _) mM)
          refine wp_join0 (fun m' => m' = mM) (fun _ m' hm' => by
            subst m'
            have hCandPre : (CaCtxFullAt L ctx stM arM csM ⋆
                CaReadPre L stM csM ix ixE
                  (CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE ⋆ CaReadPre L stM csM xPtr x R)) mM :=
              by
              obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (fperm% hmM :
                (CaCtxFullAt L ctx stM arM csM ⋆
                  (CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE ⋆ CaReadPre L stM csM xPtr x R)) mM)
              exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
                ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), fperm% hO⟩⟩
            refine wp_call_spec hCand ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stM, arM, csM, ixE, _, hStep0M.1, hStep0M.2.2.1, hwfIx, hCandPre,
              fun rcC stC arC csC mC hrcC hStepC hSoundC hmC => ?_⟩
            dsimp only; fsteps_straight
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mC)
              (P := CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE) hStepC.2.2.1 (fperm% hmC)
            obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
            refine hQ rcC stC arF csC mC hrcC
              (CaStep.trans (CaStep.trans hStep0M hStepC) (CaStep.of_arena hStepC.1 harF hExtF))
              (fun h1C hLN => by
                have h0 := hSoundC h1C (hStep0M.2.2.2.2.2.2 hLN)
                rw [hIxDen] at h0; rw [hz0, cComplex_mul_i_eq_zero_cd (Option.some.inj h0)])
              (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩))
            (fun Jfb hJfb => ?_)
          fsteps_straight; refine ⟨spIx, hldSpIx, ?_⟩
          fguard_split hsp0 _
          · fsteps_straight; refine ⟨fiIx, hldFiIx, ?_⟩
            fguard_split hfi0 _
            · fsteps_straight; refine ⟨qnIx, hldQnIx, ?_⟩
              fguard_split hqn1 _
              · fsteps_straight
                obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mM)
                  (P := CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE) hStep0M.2.2.1 (fperm% hmM)
                obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
                refine hQ 1#64 stM arF csM mM (Or.inr rfl)
                  (CaStep.trans hStep0M (CaStep.of_arena hStep0M.1 harF hExtF))
                  (fun _ _ => ?_) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
                obtain ⟨q, hqEq, hq0⟩ := hRatIx hsp0 hfi0
                have hqZero : q = 0 := hq0.mp hqn1
                rw [hqEq, hqZero] at hIxDen; simp only [caDen, CReal.ofRat_zero] at hIxDen
                rw [hz0, cComplex_mul_i_eq_zero_cd (Option.some.inj hIxDen).symm]
              · fsteps_straight; exact hJfb mM rfl
            · fsteps_straight; exact hJfb mM rfl
          · fsteps_straight; exact hJfb mM rfl
        · subst h0M; fguard; fsteps_straight
          fsep_apply [caReadPre_mono_cd hStepM.2.1 hStepM.2.2.2.2.1] at hmM
          exact hFail stM arM csM (CaFullSlot ix ⋆ CaFullAt stI ic icE) mM
            (CaStep.trans hStep0I hStepM) (fperm% hmM)
      · subst h0I; fguard; fsteps_straight
        fsep_apply [caReadPre_mono_cd hStepI.2.1 hStepI.2.2.2.2.1] at hmI
        exact hFail stI arI csI (CaFullSlot ic ⋆ CaFullSlot ix) mI (CaStep.trans hStep03 hStepI)
          (fperm% hmI)


/-! ## 4. `ca_check_is_zero_wp` (Fn 56) & `ca_check_equal_wp` (Fn 57) -/

theorem ca_check_is_zero_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hRed : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hSimp : Γ.Has "ca_simplify_logs_is_zero" caSimplifyLogsIsZeroFullSpec) :
    ∀ xs m Q X, caCheckIsZeroFullSpec xs m Q X → Func.wp Γ ca_check_is_zero.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hLN, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hUnk : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (2#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
    exact hQ 2#64 st' arF cs' m' (Or.inr (Or.inr rfl))
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m xPtr x := caReadable_to_caReads_full hm
  obtain ⟨spX, hldSpX, hspX⟩ :=
    caLog_reads_load_special (by cases x <;> first | trivial | exact hwfX) hRdX
  dsimp only [Func.wp, ca_check_is_zero, ca_check_is_zero_body]
  fsteps_straight; refine ⟨spX, hldSpX, ?_⟩
  fguard_ok (hUnk st ar cs emp m (CaStep.refl cs hst har) (fperm% hm)) => hspX0
  have hNotSpX : ∀ tag, x ≠ .special tag := fun tag h => hspX.mpr ⟨tag, h⟩ hspX0
  fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, ?_⟩
  fsteps_straight; refine ⟨L.arenaPtr, caCtxFullAt_load_arena hm, ?_⟩
  fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, ?_⟩
  fsteps_straight; refine ⟨L.poolPtr, caCtxFullAt_load_pool hm, ?_⟩
  fsteps_straight; refine ⟨cs.precLim, caCtxFullAt_load_precLim hm, ?_⟩
  refine wp_join_state1 (α := BitVec 64) (proj := id)
    (fun lim m0 => m0 = m ∧ lim.toNat ≤ 16777216)
    (fun _ lim m0 ⟨hm0, hLimLe⟩ => ?_)
    (fun Jlim hJlim => by
      fguard_split _ hLe
      · fsteps_straight; exact hJlim 16777216#64 m ⟨rfl, by decide⟩
      · fsteps_straight; exact hJlim cs.precLim m ⟨rfl, by omega⟩)
  subst m0; fsteps_straight
  refine ⟨L.fieldsPtr, caCtxFullAt_load_fields hm, ?_⟩
  fsteps_straight
  refine ⟨BitVec.ofNat 64 (caElemFieldIdx x), caReads_load_field_idx hNotSpX hRdX, ?_⟩
  fsteps_straight
  rw [show BitVec.ofNat 64 (caElemFieldIdx x) * 96 =
    BitVec.ofNat 64 (96 * caElemFieldIdx x) from bv64_mul_96_dc _]
  refine wp_join0 (fun mD => ∃ stD arD csD z0, CaStep st stD ar arD cs csD ∧
      caDen cs.toRef x = some z0 ∧
      (CaCtxFullAt L ctx stD arD csD ⋆ CaReadPre L stD csD xPtr x R) mD)
    (fun _ mD ⟨stD, arD, csD, z0, hStepD, hz0, hmD⟩ => ?_)
    (fun Jden hJden =>
      caDecide_cert_den_some_wp Γ hAlloc hInit hMpIsOne hMpOne hEvalAcb hAcbZ hcsWf
        (CaStep.refl cs hst har) hwfX hNotSpX hLimLe hm hUnk
        (fun st' ar' cs' m' hSt' ⟨z0, hz0⟩ hm' => hJden m' ⟨st', ar', cs', z0, hSt', hz0, hm'⟩))
  dsimp only [Blocks.get]
  have hcsDWf : csD.Wf L :=
    (caCtxFullAt_unpack (fperm% hmD : (CaCtxFullAt L ctx stD arD csD ⋆ _) mD)).1
  have hwfXD : CaElemWf csD x := caElemWf_mono_ctx hStepD.2.2.2.2.1 hwfX
  have hz0D : caDen csD.toRef x = some z0 := caDen_mono_ctx hcsWf hStepD.2.2.2.2.1 hz0
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepD.2.2.1 rfl 144#64 rfl (by decide) hmD
    (fun tmp ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har1 rfl 80#64 rfl (by decide)
    (fperm% hm1) (fun ball ar2 m2 har2 hExt2 hm2 => ?_)
  have hExtD2 := ArenaState.Extends.trans hExt1 hExt2
  have hStep02 := CaStep.trans hStepD (CaStep.of_arena hStepD.1 har2 hExtD2)
  have hUnk2 : Q (2#64, ()) m2 := hUnk stD ar2 csD _ m2 hStep02 (fperm% hm2)
  fguard_ok hUnk2 => htNz
  fguard_ok hUnk2 => hbNz
  simp only [show tmp ≠ 0#64 from htNz, show ball ≠ 0#64 from hbNz, ↓reduceIte] at hm2
  fsep_apply [caFullSlot_of_reg144_cd, caTail_region80_to_acbSlot] at hm2
  have hCpPre : (CaCtxFullAt L ctx stD ar2 csD ⋆
      CaUnaryPre L stD csD tmp xPtr x (AcbSlot ball ⋆ CaReadPre L stD csD xPtr x R)) m2 :=
    caFullSlot_readable_to_unaryPre_ctx (fperm% hm2)
      (fun mR hR => by
        obtain ⟨_, mX, rfl, _, _, hRx, _⟩ := sep_iff.mp hR
        exact CaReadable.mono_mem memSub_union_right hRx)
  refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
  refine Or.inl ⟨L, stD, ar2, csD, x, _, hStep02.1, har2, hwfXD, hCpPre,
    fun rcC arC mC hrcC harC hExtC => ?_⟩
  dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
  · subst h1C; fguard
    fsep_apply [caFullAt_to_caFullReduceAt] at hmC
    refine wp_call_spec hRed ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stD, arC, csD, x, AcbSlot ball ⋆ CaReadPre L stD csD xPtr x R, hStep02.1, harC,
      caElemWf_to_reduceWf hwfXD, fperm% hmC, fun rcR stR arR tmpE mR hrcR hPSR => ?_⟩
    dsimp only; refine ⟨fun h1R hwfTmp _hscTmp hDenTmp _ hmR => ?_, fun h0R hmR => ?_⟩
    · subst h1R; fguard
      have hStep0R := CaStep.trans hStep02 (CaStep.of_poly ⟨hPSR.1, hPSR.2.1, hPSR.2.2.1,
        ArenaState.Extends.trans hExtC hPSR.2.2.2⟩)
      have hTmpZ0 : caDen csD.toRef tmpE = some z0 := hDenTmp z0 hz0D
      fsep_apply [caReadPre_mono_cd hPSR.2.1 (CaCtxState.Extends.refl csD)] at hmR
      obtain ⟨spT, fiT, qnT, hldSpT, hldFiT, hldQnT, hRatT, _⟩ :=
        caFullAt_load_fields hcsDWf hwfTmp (fperm% hmR : (CaFullAt stR tmp tmpE ⋆ _) mR)
      fsteps_straight; refine ⟨spT, hldSpT, ?_⟩
      fguard_ok (hUnk stR arR csD (CaFullAt stR tmp tmpE ⋆ AcbSlot ball) mR hStep0R
        (fperm% hmR)) => hspT0
      fsteps_straight; refine ⟨fiT, hldFiT, ?_⟩
      fguard_split hfiT0 _
      · obtain ⟨q, hqEq, hq0⟩ := hRatT hspT0 hfiT0
        refine wp_join_state1 (α := BitVec 64) (proj := id)
          (fun rc m' => m' = mR ∧ (rc = 0#64 ∧ q = 0 ∨ rc = 1#64 ∧ q ≠ 0))
          (fun _ rc m' ⟨hm', hrc⟩ => by
            subst m'; fsteps_straight
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mR)
              (P := CaFullAt stR tmp tmpE ⋆ AcbSlot ball) hStep0R.2.2.1 (fperm% hmR)
            obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
            rw [hqEq] at hTmpZ0; simp only [caDen] at hTmpZ0
            have hzEq : z0 = (CReal.ofRat q, 0) := (Option.some.inj hTmpZ0).symm
            have hSound : CaIsZeroSound csD.toRef x (CaTruth.fromNat rc.toNat) := by
              rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
              · exact ⟨fun _ => by rw [hz0D, hzEq, CReal.ofRat_zero],
                  fun h => absurd h (by decide)⟩
              · refine ⟨fun h => absurd h (by decide), fun _ => ⟨z0, hz0D, fun h0 => ?_⟩⟩
                rw [hzEq] at h0
                exact hne ((CReal.ofRat_inj (p := q) (q := 0)).mp
                  (by simpa only [CReal.ofRat_zero] using congrArg Prod.fst h0))
            exact hQ rc stR arF csD mR (by rcases hrc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
              (CaStep.trans hStep0R (CaStep.of_arena hStep0R.1 harF hExtF)) hSound
              (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩))
          (fun Jq hJq => by
            fsteps_straight; refine ⟨qnT, hldQnT, ?_⟩; fguard_split hqZ hqNz
            · fsteps_straight; exact hJq 0#64 mR ⟨rfl, Or.inl ⟨rfl, hq0.mp hqZ⟩⟩
            · fsteps_straight; exact hJq 1#64 mR ⟨rfl, Or.inr ⟨rfl, fun h => hqNz (hq0.mpr h)⟩⟩)
      · have hRetTrue : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
            (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → z0 = (0, 0) →
            (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
            Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hZ hm' => by
          obtain ⟨arF, harF, hExtF, hmF⟩ :=
            caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
          obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
          exact hQ 0#64 st' arF cs' m' (Or.inl rfl)
            (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
            ⟨fun _ => by rw [← hZ]; exact caDen_mono_ctx hcsWf hSt'.2.2.2.2.1 hz0,
             fun h => nomatch h⟩
            (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩)
        have hRetFalse : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
            (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → z0 ≠ (0, 0) →
            (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
            Q (1#64, ()) m' := fun st' ar' cs' P m' hSt' hNz hm' => by
          obtain ⟨arF, harF, hExtF, hmF⟩ :=
            caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
          obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
          exact hQ 1#64 st' arF cs' m' (Or.inr (Or.inl rfl))
            (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
            ⟨fun h => absurd h (by decide),
             fun _ => ⟨z0, caDen_mono_ctx hcsWf hSt'.2.2.2.2.1 hz0, hNz⟩⟩
            (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩)
        refine wp_join0 (fun mA => ∃ stA csA, CaStep st stA ar arR cs csA ∧ csD.Extends csA ∧
            (CaCtxFullAt L ctx stA arR csA ⋆ CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆
             CaReadPre L stA csA xPtr x R) mA)
          (fun _ mA ⟨stA, csA, hStepA, hcsDA, hmA⟩ => ?_)
          (fun Jfast hJfast => ?_)
        · have hSimpPre : (CaCtxFullAt L ctx stA arR csA ⋆
              CaReadPre L stA csA tmp tmpE
                (CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆ CaReadPre L stA csA xPtr x R)) mA := by
            obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (fperm% hmA :
              (CaCtxFullAt L ctx stA arR csA ⋆
                (CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆ CaReadPre L stA csA xPtr x R)) mA)
            exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
              ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), hO⟩⟩
          refine wp_call_spec hSimp ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stA, arR, csA, tmpE, _, hStepA.1, hStepA.2.2.1,
            caElemWf_mono_ctx hcsDA hwfTmp, hSimpPre,
            fun rcS stS arS csS mS hrcS hStepS hSoundS hmS => ?_⟩
          dsimp only
          have hStep0S := CaStep.trans hStepA hStepS
          have hcsDS := CaCtxState.Extends.trans hcsDA hStepS.2.2.2.2.1
          fsep_apply [CaFullAt.mono hStepS.2.1,
            caReadPre_mono_cd hStepS.2.1 hStepS.2.2.2.2.1] at hmS
          fguard_split hSimpNz _
          · fsteps_straight
            have hrcEq1 : rcS = 1#64 := by rcases hrcS with rfl | rfl; exact absurd rfl hSimpNz; rfl
            have hS0 := hSoundS hrcEq1 (hStepA.2.2.2.2.2.2 hLN)
            have hTA := caDen_mono_ctx hcsDWf hcsDA hTmpZ0
            rw [hTA] at hS0
            exact hRetTrue stS arS csS (CaFullAt stS tmp tmpE ⋆ AcbSlot ball) mS hStep0S
              (Option.some.inj hS0) (fperm% hmS)
          · fsteps_straight
            refine wp_join_state1 (α := BitVec 64 × PoolState × CaCtxState) (proj := fun s => s.1)
              (fun ⟨_, stU, csU⟩ mU => CaStep st stU ar arS cs csU ∧
                (CaCtxFullAt L ctx stU arS csU ⋆ CaFullAt stU tmp tmpE ⋆ AcbSlot ball ⋆
                 CaReadPre L stU csU xPtr x R) mU)
              (fun _ ⟨_, stU, csU⟩ mU ⟨hStepU, hmU⟩ => by
                fsteps_straight
                exact hUnk stU arS csU (CaFullAt stU tmp tmpE ⋆ AcbSlot ball) mU hStepU
                  (fperm% hmU))
              (fun Jbrk hJbrk => ?_)
            let InvP : BitVec 64 × PoolState × CaCtxState → Prop :=
              fun ⟨prec, stP, csP⟩ =>
                128 ≤ prec.toNat ∧ CaStep st stP ar arS cs csP ∧ csD.Extends csP
            let MemP : BitVec 64 × PoolState × CaCtxState → Mem 64 → Prop :=
              fun ⟨_, stP, csP⟩ =>
                CaCtxFullAt L ctx stP arS csP ⋆ CaFullAt stP tmp tmpE ⋆ AcbSlot ball ⋆
                CaReadPre L stP csP xPtr x R
            refine wp_while_record (α := BitVec 64 × PoolState × CaCtxState)
              (proj := fun s => (s.1, ())) (μ := fun s => 2 ^ 64 - s.1.toNat) InvP MemP emp
              (fun Jp hJp => by
                fsteps_straight
                exact hJp (64#64 <<< (1 : BitVec 64), stS, csS) mS ⟨by decide, hStep0S, hcsDS⟩
                  (by dsimp only [MemP]; fperm hmS))
              (fun Jp ⟨prec, stP, csP⟩ mlP ⟨hprecGe, hStepP, hcsDP⟩ hmlP ihP => ?_)
            dsimp only [Blocks.get]; dsimp only [MemP] at hmlP
            fguard_split hLeLim _
            · refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stP, arS, csP, tmpE, _, hStepP.1, hStepP.2.2.1,
                caElemWf_mono_ctx hcsDP hwfTmp, ca_eval_acb_pre_of_full (fperm% hmlP),
                fun rcE stE csE vrE mE hrcE hStepE => ?_⟩
              dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
              · subst h1E; fguard
                have hStep0E := CaStep.trans hStepP hStepE
                have hcsDE := CaCtxState.Extends.trans hcsDP hStepE.2.2.2.2.1
                fsep_apply [CaFullAt.mono hStepE.2.1,
                  caReadPre_mono_cd hStepE.2.1 hStepE.2.2.2.2.1] at hmE
                obtain ⟨FpE, hSpPE, _, _⟩ :=
                  caCtxFullAt_split_pool (fperm% hmE : (CaCtxFullAt L ctx stE arS csE ⋆ _) mE)
                refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
                refine ⟨stE, vrE, _, hStep0E.1, fperm% hSpPE, fun rcZ hrcZ hNot0 => ?_⟩
                dsimp only; fguard_split hz0b _
                · subst hz0b; fsteps_straight
                  refine hRetFalse stE arS csE (AcbAt stE ball vrE ⋆ CaFullAt stE tmp tmpE) mE
                    hStep0E (fun hEq0 => ?_) (fperm% hmE)
                  have hC := hContE z0 (caDen_mono_ctx hcsDWf hcsDE hTmpZ0)
                  rw [hEq0] at hC; exact hNot0 rfl hC
                · fsteps_straight
                  have hShiftGt := bv64_shl_one_gt_cd (by omega) hLeLim hLimLe
                  fsep_apply [acbAt_to_slotC] at hmE
                  exact ihP (prec <<< (1 : BitVec 64), stE, csE) mE (by dsimp only; omega)
                    ⟨by omega, hStep0E, hcsDE⟩ (by dsimp only [MemP]; fperm hmE)
              · subst h0E; fguard; fsteps_straight
                have hStep0E := CaStep.trans hStepP hStepE
                fsep_apply [CaFullAt.mono hStepE.2.1,
                  caReadPre_mono_cd hStepE.2.1 hStepE.2.2.2.2.1] at hmE
                exact hJbrk (prec, stE, csE) mE ⟨hStep0E, fperm% hmE⟩
            · fsteps_straight; exact hJbrk (prec, stP, csP) mlP ⟨hStepP, fperm% hmlP⟩
        · refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stR, arR, csD, tmpE, _, hStep0R.1, hStep0R.2.2.1, hwfTmp,
            ca_eval_acb_pre_of_full (fperm% hmR), fun rcE stE csE vrE mE hrcE hStepE => ?_⟩
          dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
          · subst h1E; fguard
            have hStep0E := CaStep.trans hStep0R hStepE
            fsep_apply [CaFullAt.mono hStepE.2.1,
              caReadPre_mono_cd hStepE.2.1 hStepE.2.2.2.2.1] at hmE
            obtain ⟨FpE, hSpPE, _, _⟩ :=
              caCtxFullAt_split_pool (fperm% hmE : (CaCtxFullAt L ctx stE arR csE ⋆ _) mE)
            refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
            refine ⟨stE, vrE, _, hStep0E.1, fperm% hSpPE, fun rcZ hrcZ hNot0 => ?_⟩
            dsimp only; fguard_split hz0b _
            · subst hz0b; fsteps_straight
              refine hRetFalse stE arR csE (AcbAt stE ball vrE ⋆ CaFullAt stE tmp tmpE) mE hStep0E
                (fun hEq0 => ?_) (fperm% hmE)
              have hC := hContE z0 (caDen_mono_ctx hcsDWf hStepE.2.2.2.2.1 hTmpZ0)
              rw [hEq0] at hC; exact hNot0 rfl hC
            · fsteps_straight
              fsep_apply [acbAt_to_slotC] at hmE
              exact hJfast mE ⟨stE, csE, hStep0E, hStepE.2.2.2.2.1, fperm% hmE⟩
          · subst h0E; fguard; fsteps_straight
            have hStep0E := CaStep.trans hStep0R hStepE
            fsep_apply [CaFullAt.mono hStepE.2.1,
              caReadPre_mono_cd hStepE.2.1 hStepE.2.2.2.2.1] at hmE
            exact hJfast mE ⟨stE, csE, hStep0E, hStepE.2.2.2.2.1, fperm% hmE⟩
    · subst h0R; fguard; fsteps_straight
      fsep_apply [caReadPre_mono_cd hPSR.2.1 (CaCtxState.Extends.refl csD)] at hmR
      exact hUnk stR arR csD (CaFullSlot tmp ⋆ AcbSlot ball) mR
        (CaStep.trans hStep02 (CaStep.of_poly ⟨hPSR.1, hPSR.2.1, hPSR.2.2.1,
          ArenaState.Extends.trans hExtC hPSR.2.2.2⟩)) (fperm% hmR)
  · subst h0C; fguard; fsteps_straight
    exact hUnk stD arC csD (CaFullSlot tmp ⋆ AcbSlot ball) mC
      (CaStep.trans hStep02 (CaStep.of_arena hStep02.1 harC hExtC)) (fperm% hmC)

theorem ca_check_equal_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hIsZero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec) :
    ∀ xs m Q X, caCheckEqualFullSpec xs m Q X → Func.wp Γ ca_check_equal.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, y, R, hst, har, hwfX, hwfY, hLN, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hUnk : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPairPre L st' cs' xPtr yPtr x y R) m' →
      Q (2#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (fperm% hm')
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, _, hR⟩⟩ := sep_iff.mp hmF
    exact hQ 2#64 st' arF cs' m' (Or.inr (Or.inr rfl))
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
      (fun _ _ _ _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m xPtr x := by
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨hRx, _, hR⟩⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRx, hR⟩⟩)
  have hRdY : CaReads st m yPtr y := by
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hRy, hR⟩⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRy, hR⟩⟩)
  obtain ⟨spX, hldSpX, _⟩ := caLog_reads_load_special (by cases x <;> first | trivial | exact hwfX)
    hRdX
  obtain ⟨spY, hldSpY, _⟩ := caLog_reads_load_special (by cases y <;> first | trivial | exact hwfY)
    hRdY
  have hUnk0 : Q (2#64, ()) m := hUnk st ar cs emp m (CaStep.refl cs hst har) (fperm% hm)
  dsimp only [Func.wp, ca_check_equal, ca_check_equal_body]
  fsteps_straight; refine ⟨spX, hldSpX, ?_⟩
  fguard_ok hUnk0 => _
  fsteps_straight; refine ⟨spY, hldSpY, ?_⟩
  fguard_ok hUnk0 => _
  fsteps_straight; refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, ?_⟩
  fsteps_straight; refine ⟨L.arenaPtr, caCtxFullAt_load_arena hm, ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hm
    (fun diff ar1 m1 har1 hExt1 hm1 => ?_)
  fguard_ok (hUnk st ar1 cs _ m1 (CaStep.of_arena hst har1 hExt1) (fperm% hm1)) => hdNz
  simp only [show diff ≠ 0#64 from hdNz, ↓reduceIte] at hm1
  fsep_apply [caFullSlot_of_reg144_cd] at hm1
  have hSubPre : (CaCtxFullAt L ctx st ar1 cs ⋆
      CaBinPre L st cs diff xPtr yPtr x y (CaReadPairPre L st cs xPtr yPtr x y R)) m1 :=
    caFullSlot_readable_to_binPre_ctx (fperm% hm1)
      (fun _ ⟨hRx, _, _⟩ => hRx) (fun _ ⟨_, hRy, _⟩ => hRy)
  refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar1, cs, x, y, _, hst, har1, hwfX, hwfY, hSubPre,
    fun rcS stS arS csS diffE mS hrcS hStepS => ?_⟩
  dsimp only; refine ⟨fun h1S hwfDiff _hscDiff hDenDiff _ hmS => ?_, fun h0S hmS => ?_⟩
  · subst h1S; fguard
    have hStep0S := CaStep.trans (CaStep.of_arena hst har1 hExt1) hStepS
    have hZPre : (CaCtxFullAt L ctx stS arS csS ⋆
        CaReadPre L stS csS diff diffE
          (CaFullAt stS diff diffE ⋆ CaReadPairPre L st cs xPtr yPtr x y R)) mS := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (fperm% hmS :
        (CaCtxFullAt L ctx stS arS csS ⋆
          (CaFullAt stS diff diffE ⋆ CaReadPairPre L st cs xPtr yPtr x y R)) mS)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        ⟨Or.inl (caFullAt_to_caReads (fperm% hO)), fperm% hO⟩⟩
    refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stS, arS, csS, diffE, _, hStep0S.1, hStep0S.2.2.1, hwfDiff,
      hStep0S.2.2.2.2.2.2 hLN, hZPre,
      fun rcZ stZ arZ csZ mZ hrcZ hStepZ hSoundZ hmZ => ?_⟩
    dsimp only; fsteps_straight
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := mZ) (P := CaFullAt stS diff diffE) hStepZ.2.2.1 (fperm% hmZ)
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, _, hR⟩⟩ := sep_iff.mp hmF
    have hStep0F :=
      CaStep.trans (CaStep.trans hStep0S hStepZ) (CaStep.of_arena hStepZ.1 harF hExtF)
    refine hQ rcZ stZ arF csZ mZ hrcZ hStep0F (fun zx zy hzx hzy => ?_)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
    have hDiffDen : caDen csS.toRef diffE = some (CComplex.cSub zx zy) :=
      hDenDiff zx zy hzx hzy trivial
    have hzx' := caDen_mono_ctx hcsWf hStep0F.2.2.2.2.1 hzx
    have hzy' := caDen_mono_ctx hcsWf hStep0F.2.2.2.2.1 hzy
    have hDiffDen' := caDen_mono_ctx
      (caCtxFullAt_unpack (fperm% hmS : (CaCtxFullAt L ctx stS arS csS ⋆ _) mS)).1
      hStepZ.2.2.2.2.1 hDiffDen
    refine ⟨fun ht => ?_, fun hf => ?_⟩
    · have h0 := hSoundZ.1 ht; rw [hDiffDen'] at h0
      exact ⟨zx, hzx', by rw [cComplex_sub_eq_zero_cd (Option.some.inj h0)]; exact hzy'⟩
    · obtain ⟨wd, hwd, hwdNe⟩ := hSoundZ.2 hf
      rw [hDiffDen'] at hwd; have hEqW := Option.some.inj hwd
      refine ⟨zx, zy, hzx', hzy', fun hEq => ?_⟩
      rw [hEq] at hEqW; apply hwdNe; rw [← hEqW]; exact cComplex_sub_self_cd zy
  · subst h0S; fguard; fsteps_straight
    fsep_apply [caReadPairPre_mono_cd hStepS.2.1 hStepS.2.2.2.2.1] at hmS
    exact hUnk stS arS csS (CaFullSlot diff) mS
      (CaStep.trans (CaStep.of_arena hst har1 hExt1) hStepS) (fperm% hmS)

#assert_std3 ca_ext_is_i_wp
#assert_std3 ca_simplify_logs_is_zero_wp
#assert_std3 ca_check_is_zero_wp
#assert_std3 ca_check_equal_wp

end

end LeanQbe.T.Examples.Flint.Proofs
