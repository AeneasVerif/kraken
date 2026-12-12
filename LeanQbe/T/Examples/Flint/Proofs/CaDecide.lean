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
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium Decision Engine (`Flint/Proofs/CaDecide.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_ext_is_i` (Fn 53), `ca_check_log_lincomb_zero_cand` (Fn 54), `ca_simplify_logs_is_zero`
(Fn 55), `ca_check_is_zero` (Fn 56), and `ca_check_equal` (Fn 57) of `Flint/Src/Ca.lean`.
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
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Shared Decision & Extension Helpers -/

private theorem acbAt_to_slot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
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
  simp only [CaExtArrayAt] at h1
  have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
  exact ⟨_, by framecalc using h0⟩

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
  cases x with
  | rat q =>
    dsimp only [CaReads] at hRd
    obtain ⟨mSub, hSub, hn, hd, hCells, hDenN, _⟩ := hRd.2.2
    have hldN : loadVal m i64 (p + 16#64) = some hn :=
      loadVal_of_memSub hSub (loadVal_cell64 (R := cell64 _ hd) (by framecalc using hCells))
    refine ⟨0#64, 0#64, hn, hRd.2.1, hRd.1, hldN, fun _ _ => ⟨q, rfl, ?_⟩, fun h => absurd rfl h⟩
    rw [bigInt_denotes_zero_iff hDenN]; simp [BigRat.ofRat]
  | nf fi poly =>
    dsimp only [CaReads] at hRd
    obtain ⟨qn, _, hqn, _⟩ := hRd.2.2.1
    have hfl : cs.fields.length < 2 ^ 64 := by
      rcases hwf.1 with ⟨_, _, _, _, _, _, hfc, _⟩; have := hwf.2.2.1; omega
    rcases hx with ⟨hlt, ⟨e0, m0, hget⟩, _⟩
    have hpos : 0 < fi := by
      cases fi with
      | zero => rw [hwf.2.2.2.2.1] at hget; cases hget
      | succ _ => exact Nat.zero_lt_succ _
    refine
      ⟨0#64, BitVec.ofNat 64 fi, qn, hRd.2.1, hRd.1, hqn, fun _ hfi0 => ?_, fun h => absurd rfl h⟩
    exfalso; have := congrArg BitVec.toNat hfi0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl]
      at this
    omega
  | mpolyQ fi num den =>
    dsimp only [CaReads] at hRd
    obtain ⟨qn, _, hqn, _⟩ := hRd.2.2.1
    have hfl : cs.fields.length < 2 ^ 64 := by
      rcases hwf.1 with ⟨_, _, _, _, _, _, hfc, _⟩; have := hwf.2.2.1; omega
    rcases hx with ⟨es0, id0, iv0, sc0, vp0, hget, _⟩
    have hlt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hget).1
    have hpos : 0 < fi := by
      cases fi with
      | zero => rw [hwf.2.2.2.2.1] at hget; cases hget
      | succ _ => exact Nat.zero_lt_succ _
    refine
      ⟨0#64, BitVec.ofNat 64 fi, qn, hRd.2.1, hRd.1, hqn, fun _ hfi0 => ?_, fun h => absurd rfl h⟩
    exfalso; have := congrArg BitVec.toNat hfi0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl]
      at this
    omega
  | special tag =>
    dsimp only [CaReads] at hRd
    obtain ⟨fi, hfi⟩ := hRd.1
    obtain ⟨qn, _, hqn, _⟩ := hRd.2.2
    refine ⟨BitVec.ofNat 64 tag, fi, qn, hRd.2.1, hfi, hqn, fun hsp0 _ => ?_, fun _ => ⟨tag, rfl⟩⟩
    exfalso; have := congrArg BitVec.toNat hsp0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.2, show (0#64 : BitVec 64).toNat = 0 from rfl]
      at this
    have := hx.1; omega

private theorem caReads_load_special {st : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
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

/-! ## 2. `ca_ext_is_i_wp` (Fn 53) -/

theorem ca_ext_is_i_wp (Γ : Env) (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, caExtIsIFullSpec xs m Q X → Func.wp Γ ca_ext_is_i.body xs m Q X := by
  rintro ⟨ctx, extIdx, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, e, R, hst, har, hGet, hm, hQ⟩
  obtain ⟨hcsWf, hUnp⟩ := caCtxFullAt_unpack hm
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
  obtain ⟨Fext, hExt0⟩ := caExtArrayAt_split_elem hlt
    (by framecalc using hUnp : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  rw [heEq] at hExt0
  obtain ⟨mE, mF, huE, hdE, ⟨hash, auxFlag, hECells⟩, hF⟩ := sep_iff.mp hExt0
  have hExtFlat := sep_iff.mpr ⟨mE, mF, huE, hdE, hECells, hF⟩
  have hldKind : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat)) =
      some (caExtTag e.kind) := loadVal_cell64 (by framecalc using hExtFlat)
  dsimp only [Func.wp, ca_ext_is_i, ca_ext_is_i_body]
  wp_unfold
  refine ⟨L.extsPtr, caCtxFullAt_load_exts hm, ?_⟩
  rw [hmul224]
  refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, L.poolPtr, caCtxFullAt_load_pool hm,
    caExtTag e.kind, hldKind, ?_⟩
  cases hKind : e.kind with
  | constPi =>
    simp only [caExtTag]
    fbranch _h hne
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    exact absurd hne (by decide)
  | constLog2 =>
    simp only [caExtTag]
    fbranch _h hne
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    exact absurd hne (by decide)
  | expOf _ =>
    simp only [caExtTag]
    fbranch _h hne
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    exact absurd hne (by decide)
  | sqrtOf _ =>
    simp only [caExtTag]
    fbranch _h hne
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    exact absurd hne (by decide)
  | logOf _ =>
    simp only [caExtTag]
    fbranch _h hne
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    exact absurd hne (by decide)
  | atanOf _ =>
    simp only [caExtTag]
    fbranch _h hne
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    exact absurd hne (by decide)
  | atanhOf _ =>
    simp only [caExtTag]
    fbranch _h hne
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    exact absurd hne (by decide)
  | qqbar poly z =>
    simp only [caExtTag]
    fbranch hbad _hok; · exact absurd rfl hbad
    rw [hKind] at hExtFlat; dsimp only at hExtFlat
    obtain ⟨mPoly, mOP, huP, hdP, ⟨_, cPtr, hs, tail, hhsLen, htotLt, hListDen, hPolyCells⟩, hOP⟩ :=
      sep_iff.mp (by framecalc using hExtFlat :
        (FmpzPolyAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64) poly ⋆ _) m)
    have hPFlat := sep_iff.mpr ⟨mPoly, mOP, huP, hdP, hPolyCells, hOP⟩
    have hldLen : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 40#64) =
        some (BitVec.ofNat 64 poly.length) := by
      have h := loadVal_cell64 (by framecalc using hPFlat :
        (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 + 8#64)
          (BitVec.ofNat 64 poly.length) ⋆ _) m)
      rwa [show L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64 + 8#64 =
        L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 40#64 by rw [BitVec.add_assoc]; rfl] at h
    refine ⟨BitVec.ofNat 64 poly.length, hldLen, ?_⟩
    fbranch hlenNe3 hlenEq3
    · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    · have hlen3 : poly.length = 3 := by
        have := congrArg BitVec.toNat hlenEq3
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (3 : BitVec 64).toNat = 3 from rfl] at this
      have hldCPtr : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) + 32#64) =
          some cPtr := loadVal_cell64 (by framecalc using hPFlat)
      have hldH0 : loadVal m i64 (cPtr + 0#64) = some (hs[0]'(by omega)) := by
        have h := loadVal_array64 (i := 0) (by simp; omega : 0 < (hs ++ tail).length)
          (by framecalc using hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
        rw [List.getElem_append_left (by omega)] at h
        simpa only [Nat.mul_zero] using h
      have hldH1 : loadVal m i64 (cPtr + 8#64) = some (hs[1]'(by omega)) := by
        have h := loadVal_array64 (i := 1) (by simp; omega : 1 < (hs ++ tail).length)
          (by framecalc using hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
        rw [List.getElem_append_left (by omega)] at h
        simpa only [show 8 * 1 = 8 by decide] using h
      have hldH2 : loadVal m i64 (cPtr + 16#64) = some (hs[2]'(by omega)) := by
        have h := loadVal_array64 (i := 2) (by simp; omega : 2 < (hs ++ tail).length)
          (by framecalc using hPFlat : (array64 cPtr (hs ++ tail) ⋆ _) m)
        rw [List.getElem_append_left (by omega)] at h
        simpa only [show 8 * 2 = 16 by decide] using h
      obtain ⟨Fp, hSpP, _, _⟩ := caCtxFullAt_split_pool hm
      have hOneDen : BigInt.Denotes st 3#64 1 :=
        Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
      refine ⟨cPtr, hldCPtr, ?_⟩
      rw [show cPtr + (0 : BitVec 64) * 8 = cPtr + 0#64 by bv_normalize]
      refine ⟨hs[0]'(by omega), hldH0, ?_⟩
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, poly[0]'(by omega), 1, _, hst,
        bigIntListDenotes_getElem hListDen 0 (by omega) (by omega), hOneDen,
        by framecalc using hSpP, ?_⟩
      dsimp only; wp_unfold; fbranch hc0Eq hc0Ne
      · have hp0 : poly[0]'(by omega) = 1 := cmpInt64_eq_zero_iff.mp hc0Eq
        refine ⟨cPtr, hldCPtr, ?_⟩
        rw [show cPtr + (1 : BitVec 64) * 8 = cPtr + 8#64 by bv_normalize]
        refine ⟨hs[1]'(by omega), hldH1, ?_⟩
        fbranch hh1Eq hh1Ne
        · have hp1 : poly[1]'(by omega) = 0 :=
            (bigInt_denotes_zero_iff
              (bigIntListDenotes_getElem hListDen 1 (by omega) (by omega))).mp hh1Eq
          refine ⟨cPtr, hldCPtr, ?_⟩
          rw [show cPtr + (2 : BitVec 64) * 8 = cPtr + 16#64 by bv_normalize]
          refine ⟨hs[2]'(by omega), hldH2, ?_⟩
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨st, poly[2]'(by omega), 1, _, hst,
            bigIntListDenotes_getElem hListDen 2 (by omega) (by omega), hOneDen,
            by framecalc using hSpP, ?_⟩
          dsimp only; wp_unfold; fbranch hc2Eq hc2Ne
          · have hp2 : poly[2]'(by omega) = 1 := cmpInt64_eq_zero_iff.mp hc2Eq
            refine hQ 1#64 (Or.inr rfl) (fun _ => ?_)
            have hPolyEq : poly = [1, 0, 1] := by
              rcases poly with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
              simp at hp0 hp1 hp2; rw [hp0, hp1, hp2]
            have hRoot : evalZPolyC [1, 0, 1] z = (0, 0) := by
              have hw := heWf.1; rw [hKind, hPolyEq] at hw; exact hw.2
            rw [hKind]; exact evalZPolyC_one_zero_one_roots hRoot
          · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
        · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
      · exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))

/-! ## 3. `ca_simplify_logs_is_zero_wp` (Fn 55) -/

theorem ca_simplify_logs_is_zero_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCand : Γ.Has "ca_check_log_lincomb_zero_cand" caCheckLogLincombZeroCandFullSpec) :
    ∀ xs m Q X, caSimplifyLogsIsZeroFullSpec xs m Q X →
      Func.wp Γ ca_simplify_logs_is_zero.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  dsimp only [Func.wp, ca_simplify_logs_is_zero, ca_simplify_logs_is_zero_body]
  -- Step 1: `ca_check_log_lincomb_zero_cand(ctx, x)`
  refine wp_call_spec hCand ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, x, CaReadPre L st cs xPtr x R, hst, har, hwfX, ?_,
    fun rc1 st1 ar1 cs1 m1 hrc1 hStep1 hSound1 hm1 => ?_⟩
  · obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hR⟩⟩ := sep_iff.mp hm
    exact sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hRd, hR⟩⟩
  dsimp only; wp_unfold; fbranch h1Nz h1Z
  · have hrcEq1 : rc1 = 1#64 := by rcases hrc1 with rfl | rfl; exact absurd rfl h1Nz; rfl
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hm1
    exact hQ 1#64 st1 ar1 cs1 m1 (Or.inr rfl) hStep1 (fun _ => hSound1 hrcEq1)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  · have hRead1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaReadPre L st1 cs1 xPtr x R) m1 := by
      obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hR⟩⟩ := sep_iff.mp hm1
      exact sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx,
        ⟨CaReadable.mono hStep1.2.1 hStep1.2.2.2.2.1 hRd, hR⟩⟩
    have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
        (m' : Mem 64), CaStep st st' ar ar' cs cs' →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' → Q (0#64, ()) m' :=
      fun st' ar' cs' P m' hSt' hm' => by
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
          (by framecalc using hm')
        obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
        exact hQ 0#64 st' arF cs' m' (Or.inl rfl)
          (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
          (fun h => absurd h (by decide)) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
    refine ⟨L.polyPtr, caCtxFullAt_load_poly hRead1, L.arenaPtr, caCtxFullAt_load_arena hRead1, ?_⟩
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStep1.2.2.1 rfl 144#64 rfl (by decide)
      hRead1 (fun ic ar2 m2 har2 hExt2 hm2 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
      (by framecalc using hm2) (fun ix ar3 m3 har3 hExt3 hm3 => ?_)
    have hStep03 :=
      CaStep.trans hStep1 (CaStep.of_arena hStep1.1 har3 (ArenaState.Extends.trans hExt2 hExt3))
    fbranch hic0 hicNz
    · exact hFail st1 ar3 cs1 _ m3 hStep03 (by framecalc using hm3)
    fbranch hix0 hixNz
    · exact hFail st1 ar3 cs1 _ m3 hStep03 (by framecalc using hm3)
    simp only [show ic ≠ 0#64 from hicNz, show ix ≠ 0#64 from hixNz, ↓reduceIte] at hm3
    have hm3Sl : (CaCtxFullAt L ctx st1 ar3 cs1 ⋆ CaFullSlot ic ⋆ CaFullSlot ix ⋆
        CaReadPre L st1 cs1 xPtr x R) m3 := by
      have h1 := sep_mono (P' := CaFullSlot ic) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hm3 : (region ic 144 ⋆ _) m3)
      have h2 := sep_mono (P' := CaFullSlot ix) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using h1 : (region ix 144 ⋆ _) m3)
      framecalc using h2
    -- `ca_i(ctx, ic)`
    refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar3, cs1, CaFullSlot ix ⋆ CaReadPre L st1 cs1 xPtr x R,
      hStep03.1, hStep03.2.2.1, by framecalc using hm3Sl, fun rcI stI arI csI icE mI hrcI hStepI =>
                                     ?_⟩
    dsimp only; refine ⟨fun h1I hwfIc hscIc hDenIc hmI => ?_, fun h0I hmI => ?_⟩
    · subst h1I; fbranch hbadI _hokI; · exact absurd hbadI (by decide)
      have hStep0I := CaStep.trans hStep03 hStepI
      have hReadI : (CaCtxFullAt L ctx stI arI csI ⋆ CaFullSlot ix ⋆ CaFullAt stI ic icE ⋆
          CaReadPre L stI csI xPtr x R) mI := by
        have h1 := sep_mono (P' := CaReadPre L stI csI xPtr x R)
          (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepI.2.1 hStepI.2.2.2.2.1 hRd, hR⟩)
          (by framecalc using hmI : (CaReadPre L st1 cs1 xPtr x R ⋆ _) mI)
        framecalc using h1
      -- `ca_mul(ctx, ix, ic, x)`
      have hMulPre : (CaCtxFullAt L ctx stI arI csI ⋆
          CaBinPre L stI csI ix ic xPtr icE x
            (CaFullAt stI ic icE ⋆ CaReadPre L stI csI xPtr x R)) mI :=
        caFullSlot_readable_to_binPre_ctx (by framecalc using hReadI)
          (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaReadPre L stI csI xPtr x R)
            (by framecalc using hR)))
          (fun mR hR => by
            obtain ⟨_, mX, rfl, _, _, hRx, _⟩ := sep_iff.mp hR
            exact CaReadable.mono_mem memSub_union_right hRx)
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stI, arI, csI, icE, x, _, hStep0I.1, hStep0I.2.2.1, hwfIc,
        caElemWf_mono_ctx hStep0I.2.2.2.2.1 hwfX, hMulPre,
        fun rcM stM arM csM ixE mM hrcM hStepM => ?_⟩
      dsimp only; refine ⟨fun h1M hwfIx hscIx hDenIx _ hmM => ?_, fun h0M hmM => ?_⟩
      · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
        have hStep0M := CaStep.trans hStep0I hStepM
        have hcsMWf : csM.Wf L := (caCtxFullAt_unpack
          (by framecalc using hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)).1
        have hReadM : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullAt stM ix ixE ⋆
            CaFullAt stM ic icE ⋆ CaReadPre L stM csM xPtr x R) mM := by
          have h1 := sep_mono (P' := CaFullAt stM ic icE) (fun _ h => CaFullAt.mono hStepM.2.1 h)
            (by framecalc using hmM : (CaFullAt stI ic icE ⋆ _) mM)
          have h2 := sep_mono (P' := CaReadPre L stM csM xPtr x R)
            (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepM.2.1 hStepM.2.2.2.2.1 hRd, hR⟩)
            (by framecalc using h1 : (CaReadPre L stI csI xPtr x R ⋆ _) mM)
          framecalc using h2
        have hIxDen : caFieldScale cs (caElemFieldIdx x) = 1 →
            ∀ z : CComplex, caDen cs.toRef x = some z →
              caDen csM.toRef ixE = some (CComplex.cMul (0, 1) z) := by
          intro hscX z hz
          have hscXI : caFieldScale csI (caElemFieldIdx x) = 1 := by
            rw [caFieldScale_elem_mono hcsWf hStep0I.2.2.2.2.1 hwfX]; exact hscX
          exact (hDenIx (caFieldCompatible_of_scale_one hscIc hscXI)).1 (0, 1) z hDenIc
            (caDen_mono_ctx hcsWf hStep0I.2.2.2.2.1 hz)
        have hIZero : ∀ z : CComplex, CComplex.cMul (0, 1) z = (0, 0) → z = (0, 0) := by
          intro z h
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          simp only [CComplex.cMul] at h1 h2
          apply CComplex.ext <;> dsimp only <;> grind
        obtain ⟨spIx, fiIx, qnIx, hldSpIx, hldFiIx, hldQnIx, hRatIx, _⟩ :=
          caFullAt_load_fields hcsMWf hwfIx
            (by framecalc using hReadM : (CaFullAt stM ix ixE ⋆ _) mM)
        -- Join for `if (ix->field_idx == 0 && ix->q.num == BI_ZERO) return 1;` else `return
        -- ca_check_log_lincomb_zero_cand(ctx, ix)`
        refine wp_join0 (fun m' => m' = mM) (fun _ m' hm' => by
          subst m'; simp only [Blocks.get]
          have hCandPre : (CaCtxFullAt L ctx stM arM csM ⋆
              CaReadPre L stM csM ix ixE
                (CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE ⋆ CaReadPre L stM csM xPtr x R)) mM := by
            obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
              (by framecalc using hReadM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)
            exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
              ⟨Or.inl (caFullAt_to_caReads (by framecalc using hO)), by framecalc using hO⟩⟩
          refine wp_call_spec hCand ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stM, arM, csM, ixE, _, hStep0M.1, hStep0M.2.2.1, hwfIx, hCandPre,
            fun rcC stC arC csC mC hrcC hStepC hSoundC hmC => ?_⟩
          dsimp only; wp_unfold
          obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mC)
            (P := CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE) hStepC.2.2.1 (by framecalc using hmC)
          obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
          refine hQ rcC stC arF csC mC hrcC
            (CaStep.trans (CaStep.trans hStep0M hStepC) (CaStep.of_arena hStepC.1 harF hExtF))
            (fun h1C hLN hscX z hz => ?_) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
          have hscXI : caFieldScale csI (caElemFieldIdx x) = 1 := by
            rw [caFieldScale_elem_mono hcsWf hStep0I.2.2.2.2.1 hwfX]; exact hscX
          exact hIZero z (hSoundC h1C (hStep0M.2.2.2.2.2.2 hLN) (hscIx hscIc hscXI)
            (CComplex.cMul (0, 1) z) (hIxDen hscX z hz)))
          (fun Jfb hJfb => ?_)
        refine ⟨fiIx, hldFiIx, ?_⟩
        fbranch hfi0 hfiNz
        · refine ⟨qnIx, hldQnIx, ?_⟩
          fbranch hqn1 hqnNe
          · wp_unfold
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mM)
              (P := CaFullAt stM ix ixE ⋆ CaFullAt stM ic icE) hStep0M.2.2.1
                (by framecalc using hReadM)
            obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
            refine hQ 1#64 stM arF csM mM (Or.inr rfl)
              (CaStep.trans hStep0M (CaStep.of_arena hStep0M.1 harF hExtF))
              (fun _ _ hscX z hz => ?_) (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
            have hDenM := hIxDen hscX z hz
            have hNotSp : spIx = 0#64 := by
              by_cases hsp : spIx = 0#64
              · exact hsp
              · exfalso
                obtain ⟨spIx', fiIx', qnIx', h1, _, _, _, hIsSp⟩ :=
                  caFullAt_load_fields hcsMWf hwfIx
                    (by framecalc using hReadM : (CaFullAt stM ix ixE ⋆ _) mM)
                have hEqSp : spIx' = spIx := Option.some.inj (h1.symm.trans hldSpIx)
                rw [hEqSp] at hIsSp
                obtain ⟨tag, htag⟩ := hIsSp hsp
                rw [htag] at hDenM; simp [caDen] at hDenM
            obtain ⟨q, hqEq, hq0⟩ := hRatIx hNotSp hfi0
            have hqZero : q = 0 := hq0.mp hqn1
            rw [hqEq, hqZero] at hDenM; simp only [caDen, CReal.ofRat_zero] at hDenM
            exact hIZero z (Option.some.inj hDenM).symm
          · exact hJfb mM rfl
        · exact hJfb mM rfl
      · subst h0M; fbranch _hokM hbadM
        · wp_unfold
          have h1 := sep_mono (P' := CaReadPre L stM csM xPtr x R)
            (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepM.2.1 hStepM.2.2.2.2.1 hRd, hR⟩)
            (by framecalc using hmM : (CaReadPre L stI csI xPtr x R ⋆ _) mM)
          exact hFail stM arM csM (CaFullSlot ix ⋆ CaFullAt stI ic icE) mM
            (CaStep.trans hStep0I hStepM)
            (by framecalc using h1)
        · exact absurd rfl hbadM
    · subst h0I; fbranch _hokI hbadI
      · wp_unfold
        have h1 := sep_mono (P' := CaReadPre L stI csI xPtr x R)
          (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepI.2.1 hStepI.2.2.2.2.1 hRd, hR⟩)
          (by framecalc using hmI : (CaReadPre L st1 cs1 xPtr x R ⋆ _) mI)
        exact hFail stI arI csI (CaFullSlot ic ⋆ CaFullSlot ix) mI (CaStep.trans hStep03 hStepI)
          (by framecalc using h1)
      · exact absurd rfl hbadI

/-! ## 4. `ca_check_is_zero_wp` (Fn 56) & `ca_check_equal_wp` (Fn 57) -/

theorem ca_check_is_zero_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hRed : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbZ : Γ.Has "acb_contains_zero" CaDeps.acbContainsZeroSpec)
    (hSimp : Γ.Has "ca_simplify_logs_is_zero" caSimplifyLogsIsZeroFullSpec) :
    ∀ xs m Q X, caCheckIsZeroFullSpec xs m Q X → Func.wp Γ ca_check_is_zero.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, hLN, hPL, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hUnk : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (2#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
      (by framecalc using hm')
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hR⟩⟩ := sep_iff.mp hmF
    exact hQ 2#64 st' arF cs' m' (Or.inr (Or.inr rfl))
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
      (fun _ _ _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
      (fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m xPtr x := caReadable_to_caReads_full hm
  obtain ⟨spX, hldSpX, hspX⟩ :=
    caReads_load_special (by cases x <;> first | trivial | exact hwfX) hRdX
  dsimp only [Func.wp, ca_check_is_zero, ca_check_is_zero_body]
  wp_unfold; refine ⟨spX, hldSpX, ?_⟩
  fbranch hspXNz hspX0
  · exact hUnk st ar cs emp m (CaStep.refl cs hst har) (by framecalc using hm)
  · have hNotSpX : ∀ tag, x ≠ .special tag := fun tag h => hspX.mpr ⟨tag, h⟩ hspX0
    have hFi0Some : caElemFieldIdx x = 0 → ∃ z, caDen cs.toRef x = some z := by
      intro hfi0
      cases hx : x with
      | rat q => exact ⟨(CReal.ofRat q, 0), rfl⟩
      | nf fi p =>
        rw [hx] at hfi0 hwfX; simp [caElemFieldIdx] at hfi0; subst hfi0
        rcases hwfX with ⟨_, ⟨e0, m0, hget⟩, _⟩; rw [hcsWf.2.2.2.2.1] at hget; cases hget
      | mpolyQ fi num den =>
        rw [hx] at hfi0 hwfX; simp [caElemFieldIdx] at hfi0; subst hfi0
        rcases hwfX with ⟨es0, id0, iv0, sc0, vp0, hget, _⟩
        rw [hcsWf.2.2.2.2.1] at hget
        cases hget
      | special tag => exact absurd hx (hNotSpX tag)
    have hScale1Of : (caFieldScale cs (caElemFieldIdx x) = 1 ∨ caElemFieldIdx x = 0) →
        caFieldScale cs (caElemFieldIdx x) = 1 := fun h => by
      rcases h with h1 | h0
      · exact h1
      · rw [h0]; exact caFieldScale_zero hcsWf
    refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, L.arenaPtr, caCtxFullAt_load_arena hm, ?_⟩
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hm
      (fun tmp ar1 m1 har1 hExt1 hm1 => ?_)
    refine wp_ca_arena_alloc_opt (al := 80) hAlloc har1 rfl 80#64 rfl (by decide)
      (by framecalc using hm1) (fun ball ar2 m2 har2 hExt2 hm2 => ?_)
    have hExt02 := ArenaState.Extends.trans hExt1 hExt2
    fbranch ht0 htNz
    · exact hUnk st ar2 cs _ m2 (CaStep.of_arena hst har2 hExt02) (by framecalc using hm2)
    fbranch hb0 hbNz
    · exact hUnk st ar2 cs _ m2 (CaStep.of_arena hst har2 hExt02) (by framecalc using hm2)
    simp only [show tmp ≠ 0#64 from htNz, show ball ≠ 0#64 from hbNz, ↓reduceIte] at hm2
    have hm2Sl : (CaCtxFullAt L ctx st ar2 cs ⋆ CaFullSlot tmp ⋆ AcbSlot ball ⋆
        CaReadPre L st cs xPtr x R) m2 := by
      have h1 := sep_mono (P' := CaFullSlot tmp) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hm2 : (region tmp 144 ⋆ _) m2)
      have h2 := sep_mono (P' := AcbSlot ball) (fun _ h => caTail_region80_to_acbSlot h)
        (by framecalc using h1 : (region ball 80 ⋆ _) m2)
      framecalc using h2
    -- `ca_copy_struct(ctx, tmp, x)`
    have hCpPre : (CaCtxFullAt L ctx st ar2 cs ⋆
        CaUnaryPre L st cs tmp xPtr x (AcbSlot ball ⋆ CaReadPre L st cs xPtr x R)) m2 :=
      caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm2Sl)
        (fun mR hR => by
          obtain ⟨_, mX, rfl, _, _, hRx, _⟩ := sep_iff.mp hR
          exact CaReadable.mono_mem memSub_union_right hRx)
    refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
    refine Or.inl
      ⟨L, st, ar2, cs, x, _, hst, har2, hwfX, hCpPre, fun rcC arC mC hrcC harC hExtC => ?_⟩
    dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
    · subst h1C; fbranch hbadC _hokC; · exact absurd hbadC (by decide)
      -- `ca_reduce_in_field(ctx, tmp)`
      have hmCRed :=
        sep_mono (P' := CaFullReduceAt st tmp x) (fun _ h => caFullAt_to_caFullReduceAt h)
        (by framecalc using hmC : (CaFullAt st tmp x ⋆ _) mC)
      refine wp_call_spec hRed ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, arC, cs, x, AcbSlot ball ⋆ CaReadPre L st cs xPtr x R, hst, harC,
        caElemWf_to_reduceWf hwfX, by framecalc using hmCRed, fun rcR stR arR tmpE mR hrcR hPSR =>
                                        ?_⟩
      dsimp only; refine ⟨fun h1R hwfTmp hscTmp hDenTmp _ hmR => ?_, fun h0R hmR => ?_⟩
      · subst h1R; fbranch hbadR _hokR; · exact absurd hbadR (by decide)
        have hStep0R : CaStep st stR ar arR cs cs :=
          CaStep.of_poly ⟨hPSR.1, hPSR.2.1, hPSR.2.2.1,
            ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans hExtC hPSR.2.2.2)⟩
        have hReadR : (CaCtxFullAt L ctx stR arR cs ⋆ CaFullAt stR tmp tmpE ⋆ AcbSlot ball ⋆
            CaReadPre L stR cs xPtr x R) mR := by
          have h1 := sep_mono (P' := CaReadPre L stR cs xPtr x R)
            (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hPSR.2.1 (CaCtxState.Extends.refl cs) hRd, hR⟩)
            (by framecalc using hmR : (CaReadPre L st cs xPtr x R ⋆ _) mR)
          framecalc using h1
        obtain ⟨spT, fiT, qnT, hldSpT, hldFiT, hldQnT, hRatT, _⟩ :=
          caFullAt_load_fields hcsWf hwfTmp
            (by framecalc using hReadR : (CaFullAt stR tmp tmpE ⋆ _) mR)
        wp_unfold; refine ⟨spT, hldSpT, ?_⟩
        fbranch hspTNz hspT0
        · exact hUnk stR arR cs (CaFullAt stR tmp tmpE ⋆ AcbSlot ball) mR hStep0R
            (by framecalc using hReadR)
        · refine ⟨fiT, hldFiT, ?_⟩
          fbranch hfiT0 hfiTNz
          · -- `tmp->field_idx == 0`: exact rational zero/nonzero check!
            obtain ⟨q, hqEq, hq0⟩ := hRatT hspT0 hfiT0
            refine wp_join_state1 (α := BitVec 64) (proj := id)
              (fun rc m' => m' = mR ∧ (rc = 0#64 ∧ q = 0 ∨ rc = 1#64 ∧ q ≠ 0))
              (fun _ rc m' ⟨hm', hrc⟩ => by
                subst m'; simp only [Blocks.get]; wp_unfold
                obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mR)
                  (P := CaFullAt stR tmp tmpE ⋆ AcbSlot ball) hStep0R.2.2.1
                    (by framecalc using hReadR)
                obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
                have hSound : ∀ z, caDen cs.toRef x = some z →
                    CaIsZeroSound cs.toRef x (CaTruth.fromNat rc.toNat) := fun z hz => by
                  have hT := hDenTmp z hz; rw [hqEq] at hT; simp only [caDen] at hT
                  have hzEq : z = (CReal.ofRat q, 0) := (Option.some.inj hT).symm
                  rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
                  · exact
                      ⟨fun _ => by rw [hz, hzEq, CReal.ofRat_zero], fun h => absurd h (by decide)⟩
                  · refine ⟨fun h => absurd h (by decide), fun _ => ⟨z, hz, fun h0 => ?_⟩⟩
                    rw [hzEq] at h0
                    have := (CReal.ofRat_inj (p := q) (q := 0)).mp
                      (by simpa only [CReal.ofRat_zero] using congrArg Prod.fst h0)
                    exact hne this
                exact hQ rc stR arF cs mR (by rcases hrc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
                  (CaStep.trans hStep0R (CaStep.of_arena hStep0R.1 harF hExtF))
                  (fun _ z hz => hSound z hz)
                  (fun h0 => let ⟨z, hz⟩ := hFi0Some h0; hSound z hz)
                  (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩))
              (fun Jq hJq => by
                wp_unfold; refine ⟨qnT, hldQnT, ?_⟩; fbranch hqZ hqNz
                · exact hJq 0#64 mR ⟨rfl, Or.inl ⟨rfl, hq0.mp hqZ⟩⟩
                · exact hJq 1#64 mR ⟨rfl, Or.inr ⟨rfl, fun h => hqNz (hq0.mpr h)⟩⟩)
          -- Non-rational: fast 64-bit Arb check -> `ca_simplify_logs_is_zero` -> adaptive doubling
          -- loop
          ·
            have hRetTrue : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
                (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
                (caFieldScale cs (caElemFieldIdx x) = 1 → ∀ z,
                  caDen cs.toRef x = some z → z = (0, 0)) →
                (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
                Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hZ hm' => by
              obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
                (by framecalc using hm')
              obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
              have hS : (caFieldScale cs (caElemFieldIdx x) = 1 ∨ caElemFieldIdx x = 0) →
                  ∀ z, caDen cs.toRef x = some z → CaIsZeroSound cs'.toRef x .tTrue :=
                    fun hsc z hz =>
                ⟨fun _ =>
                  by
                    rw [hZ (hScale1Of hsc) z hz] at hz; exact caDen_mono_ctx hcsWf hSt'.2.2.2.2.1
                                                          hz,
                 fun h => nomatch h⟩
              exact hQ 0#64 st' arF cs' m' (Or.inl rfl)
                (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF)) hS
                (fun h0 => let ⟨z, hz⟩ := hFi0Some h0; hS (Or.inr h0) z hz)
                (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩)
            have hRetFalse : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
                (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
                (∀ z, caDen cs.toRef x = some z → z ≠ (0, 0)) →
                (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' xPtr x R) m' →
                Q (1#64, ()) m' := fun st' ar' cs' P m' hSt' hNz hm' => by
              obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
                (by framecalc using hm')
              obtain ⟨mCtx, mO, hu, hd, hCtx, ⟨_, hO⟩⟩ := sep_iff.mp hmF
              have hS : ∀ z, caDen cs.toRef x = some z → CaIsZeroSound cs'.toRef x .tFalse :=
                fun z hz =>
                ⟨fun h => absurd h (by decide),
                 fun _ => ⟨z, caDen_mono_ctx hcsWf hSt'.2.2.2.2.1 hz, hNz z hz⟩⟩
              exact hQ 1#64 st' arF cs' m' (Or.inr (Or.inl rfl))
                (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
                (fun _ z hz => hS z hz)
                (fun h0 => let ⟨z, hz⟩ := hFi0Some h0; hS z hz)
                (sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx, hO⟩)
            -- Join after fast 64-bit Arb check (`if (ca_eval_acb(...) != 0) { if (acb_contains_zero
            -- == 0) return 1; }`)
            refine wp_join0 (fun mA => ∃ stA csA, CaStep st stA ar arR cs csA ∧
                (CaCtxFullAt L ctx stA arR csA ⋆ CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆
                 CaReadPre L stA csA xPtr x R) mA)
              (fun _ mA ⟨stA, csA, hStepA, hmA⟩ => ?_)
              (fun Jfast hJfast => ?_)
            · -- After fast 64-bit check: `ca_simplify_logs_is_zero(ctx, tmp)` then adaptive loop!
              simp only [Blocks.get]
              have hSimpPre : (CaCtxFullAt L ctx stA arR csA ⋆
                  CaReadPre L stA csA tmp tmpE
                    (CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆ CaReadPre L stA csA xPtr x R)) mA := by
                obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
                  (by framecalc using hmA : (CaCtxFullAt L ctx stA arR csA ⋆
                    (CaFullAt stA tmp tmpE ⋆ AcbSlot ball ⋆ CaReadPre L stA csA xPtr x R)) mA)
                exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
                  ⟨Or.inl (caFullAt_to_caReads (by framecalc using hO)), hO⟩⟩
              refine wp_call_spec hSimp ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stA, arR, csA, tmpE, _, hStepA.1, hStepA.2.2.1,
                caElemWf_mono_ctx hStepA.2.2.2.2.1 hwfTmp, hSimpPre,
                fun rcS stS arS csS mS hrcS hStepS hSoundS hmS => ?_⟩
              dsimp only; wp_unfold
              have hStep0S := CaStep.trans hStepA hStepS
              have hmS' : (CaCtxFullAt L ctx stS arS csS ⋆ CaFullAt stS tmp tmpE ⋆ AcbSlot ball ⋆
                  CaReadPre L stS csS xPtr x R) mS := by
                have h1 :=
                  sep_mono (P' := CaFullAt stS tmp tmpE) (fun _ h => CaFullAt.mono hStepS.2.1 h)
                  (by framecalc using hmS : (CaFullAt stA tmp tmpE ⋆ _) mS)
                have h2 := sep_mono (P' := CaReadPre L stS csS xPtr x R)
                  (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepS.2.1 hStepS.2.2.2.2.1 hRd, hR⟩)
                  (by framecalc using h1 : (CaReadPre L stA csA xPtr x R ⋆ _) mS)
                framecalc using h2
              fbranch hSimpNz hSimpZ
              · have hrcEq1 : rcS = 1#64 := by
                  rcases hrcS with rfl | rfl; exact absurd rfl hSimpNz; rfl
                refine hRetTrue stS arS csS (CaFullAt stS tmp tmpE ⋆ AcbSlot ball) mS hStep0S
                  (fun hscX z hz => ?_) (by framecalc using hmS')
                have hscTmpA : caFieldScale csA (caElemFieldIdx tmpE) = 1 := by
                  rw [caFieldScale_elem_mono hcsWf hStepA.2.2.2.2.1 hwfTmp]; exact hscTmp hscX
                exact hSoundS hrcEq1 (hStepA.2.2.2.2.2.2 hLN) hscTmpA z
                  (caDen_mono_ctx hcsWf hStepA.2.2.2.2.1 (hDenTmp z hz))
              · -- Adaptive precision-doubling loop (`prec = 128; while (prec <= ctx->prec_limit)`)
                refine wp_join_state1 (α := BitVec 64 × PoolState × CaCtxState)
                  (proj := fun s => s.1)
                  (fun ⟨_, stU, csU⟩ mU => CaStep st stU ar arS cs csU ∧
                    (CaCtxFullAt L ctx stU arS csU ⋆ CaFullAt stU tmp tmpE ⋆ AcbSlot ball ⋆
                     CaReadPre L stU csU xPtr x R) mU)
                  (fun _ ⟨_, stU, csU⟩ mU ⟨hStepU, hmU⟩ => by
                    simp only [Blocks.get]; wp_unfold
                    exact hUnk stU arS csU (CaFullAt stU tmp tmpE ⋆ AcbSlot ball) mU hStepU
                      (by framecalc using hmU))
                  (fun Jbrk hJbrk => ?_)
                let InvP : BitVec 64 × PoolState × CaCtxState → Prop :=
                  fun ⟨prec, stP, csP⟩ =>
                    128 ≤ prec.toNat ∧ CaStep st stP ar arS cs csP ∧ csP.precLim = cs.precLim
                let MemP : BitVec 64 × PoolState × CaCtxState → Mem 64 → Prop :=
                  fun ⟨_, stP, csP⟩ =>
                    CaCtxFullAt L ctx stP arS csP ⋆ CaFullAt stP tmp tmpE ⋆ AcbSlot ball ⋆
                    CaReadPre L stP csP xPtr x R
                refine wp_while_record (α := BitVec 64 × PoolState × CaCtxState)
                  (proj := fun s => (s.1, ())) (μ := fun s => 2 ^ 64 - s.1.toNat) InvP MemP emp
                  (fun Jp hJp => by
                    wp_unfold
                    exact hJp (64#64 <<< (1 : BitVec 64), stS, csS) mS
                      ⟨by decide, hStep0S, CaCtxState.Extends.precLim_eq hStep0S.2.2.2.2.1⟩
                      (by dsimp only [MemP]; framecalc using hmS'))
                  (fun Jp ⟨prec, stP, csP⟩ mlP ⟨hprecGe, hStepP, hPLeq⟩ hmlP ihP => ?_)
                simp only [Blocks.get]; wp_unfold; dsimp only [MemP] at hmlP
                refine ⟨csP.precLim, caCtxFullAt_load_precLim (by framecalc using hmlP), ?_⟩
                fbranch hLeLim hGtLim
                · have hEvalPre : (CaCtxFullAt L ctx stP arS csP ⋆ AcbSlot ball ⋆
                      CaReadPre L stP csP tmp tmpE
                        (CaFullAt stP tmp tmpE ⋆ CaReadPre L stP csP xPtr x R)) mlP := by
                    obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                      (by framecalc using hmlP : (CaCtxFullAt L ctx stP arS csP ⋆
                        (AcbSlot ball ⋆ (CaFullAt stP tmp tmpE ⋆ CaReadPre L stP csP xPtr x R)))
                          mlP)
                    obtain ⟨mBall, mO, rfl, hdB, hBall, hO⟩ := sep_iff.mp hB
                    have hRdT : CaReadPre L stP csP tmp tmpE
                        (CaFullAt stP tmp tmpE ⋆ CaReadPre L stP csP xPtr x R) mO :=
                      ⟨Or.inl (caFullAt_to_caReads (by framecalc using hO)), hO⟩
                    have ht := sep_iff.mpr ⟨mCtx, mBall.union mO, hu, hd, hCtx,
                      sep_iff.mpr ⟨mBall, mO, rfl, hdB, hBall, hRdT⟩⟩
                    framecalc using ht
                  refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, stP, arS, csP, tmpE, _, hStepP.1, hStepP.2.2.1,
                    caElemWf_mono_ctx hStepP.2.2.2.2.1 hwfTmp, hEvalPre,
                    fun rcE stE csE vrE mE hrcE hStepE => ?_⟩
                  dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
                  · subst h1E; fbranch hbadE _hokE; · exact absurd hbadE (by decide)
                    have hStep0E := CaStep.trans hStepP hStepE
                    have hmE' : (CaCtxFullAt L ctx stE arS csE ⋆ AcbAt stE ball vrE ⋆
                        CaFullAt stE tmp tmpE ⋆ CaReadPre L stE csE xPtr x R) mE := by
                      have h1 :=
                        sep_mono (P' := CaFullAt stE tmp tmpE)
                          (fun _ h => CaFullAt.mono hStepE.2.1 h)
                        (by framecalc using hmE : (CaFullAt stP tmp tmpE ⋆ _) mE)
                      have h2 := sep_mono (P' := CaReadPre L stE csE xPtr x R)
                        (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepE.2.1 hStepE.2.2.2.2.1 hRd, hR⟩)
                        (by framecalc using h1 : (CaReadPre L stP csP xPtr x R ⋆ _) mE)
                      framecalc using h2
                    wp_unfold
                    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmE'),
                      L.poolPtr, caCtxFullAt_load_pool (by framecalc using hmE'), ?_⟩
                    obtain ⟨FpE, hSpPE, _, _⟩ := caCtxFullAt_split_pool
                      (by framecalc using hmE' : (CaCtxFullAt L ctx stE arS csE ⋆ _) mE)
                    refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
                    refine ⟨stE, vrE, _, hStep0E.1, by framecalc using hSpPE,
                      fun rcZ hrcZ hNot0 => ?_⟩
                    dsimp only; wp_unfold; fbranch hz0 hzNz
                    · subst hz0
                      refine hRetFalse stE arS csE
                        (AcbAt stE ball vrE ⋆ CaFullAt stE tmp tmpE) mE hStep0E
                        (fun z hz hEq0 => ?_) (by framecalc using hmE')
                      have hC := hContE z (caDen_mono_ctx hcsWf hStep0E.2.2.2.2.1 (hDenTmp z hz))
                      rw [hEq0] at hC; exact hNot0 rfl hC
                    · have hShiftGt : prec.toNat < (prec <<< (1 : BitVec 64)).toNat := by
                        have hsh : (prec <<< (1 : BitVec 64)).toNat = (prec.toNat * 2) % 2 ^ 64 :=
                          by
                          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
                        rw [hsh]; rw [hPLeq] at hLeLim
                        rw [Nat.mod_eq_of_lt (by omega)]; omega
                      have hBallSl := sep_mono (P' := AcbSlot ball) (fun _ h => acbAt_to_slot h)
                        (by framecalc using hmE' : (AcbAt stE ball vrE ⋆ _) mE)
                      exact ihP (prec <<< (1 : BitVec 64), stE, csE) mE (by dsimp only; omega)
                        ⟨by omega, hStep0E, CaCtxState.Extends.precLim_eq hStep0E.2.2.2.2.1⟩
                        (by dsimp only [MemP]; framecalc using hBallSl)
                  · subst h0E; fbranch _hokE hbadE
                    · wp_unfold
                      have hStep0E := CaStep.trans hStepP hStepE
                      have hmE' : (CaCtxFullAt L ctx stE arS csE ⋆ CaFullAt stE tmp tmpE ⋆
                          AcbSlot ball ⋆ CaReadPre L stE csE xPtr x R) mE := by
                        have h1 :=
                          sep_mono (P' := CaFullAt stE tmp tmpE)
                            (fun _ h => CaFullAt.mono hStepE.2.1 h)
                          (by framecalc using hmE : (CaFullAt stP tmp tmpE ⋆ _) mE)
                        have h2 := sep_mono (P' := CaReadPre L stE csE xPtr x R)
                          (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepE.2.1 hStepE.2.2.2.2.1 hRd, hR⟩)
                          (by framecalc using h1 : (CaReadPre L stP csP xPtr x R ⋆ _) mE)
                        framecalc using h2
                      exact hJbrk (prec, stE, csE) mE ⟨hStep0E, hmE'⟩
                    · exact absurd rfl hbadE
                · exact hJbrk (prec, stP, csP) mlP ⟨hStepP, by framecalc using hmlP⟩
            · -- Fast 64-bit Arb check (`ca_eval_acb(ctx, ball, tmp, 64)`)
              have hEvalPre : (CaCtxFullAt L ctx stR arR cs ⋆ AcbSlot ball ⋆
                  CaReadPre L stR cs tmp tmpE
                    (CaFullAt stR tmp tmpE ⋆ CaReadPre L stR cs xPtr x R)) mR := by
                obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                  (by framecalc using hReadR : (CaCtxFullAt L ctx stR arR cs ⋆
                    (AcbSlot ball ⋆ (CaFullAt stR tmp tmpE ⋆ CaReadPre L stR cs xPtr x R))) mR)
                obtain ⟨mBall, mO, rfl, hdB, hBall, hO⟩ := sep_iff.mp hB
                have hRdT : CaReadPre L stR cs tmp tmpE
                    (CaFullAt stR tmp tmpE ⋆ CaReadPre L stR cs xPtr x R) mO :=
                  ⟨Or.inl (caFullAt_to_caReads (by framecalc using hO)), hO⟩
                have ht := sep_iff.mpr ⟨mCtx, mBall.union mO, hu, hd, hCtx,
                  sep_iff.mpr ⟨mBall, mO, rfl, hdB, hBall, hRdT⟩⟩
                framecalc using ht
              refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stR, arR, cs, tmpE, _, hStep0R.1, hStep0R.2.2.1, hwfTmp, hEvalPre,
                fun rcE stE csE vrE mE hrcE hStepE => ?_⟩
              dsimp only; refine ⟨fun h1E hContE hmE => ?_, fun h0E hmE => ?_⟩
              · subst h1E; fbranch _hokE hbadE
                · have hStep0E := CaStep.trans hStep0R hStepE
                  have hmE' : (CaCtxFullAt L ctx stE arR csE ⋆ AcbAt stE ball vrE ⋆
                      CaFullAt stE tmp tmpE ⋆ CaReadPre L stE csE xPtr x R) mE := by
                    have h1 :=
                      sep_mono (P' := CaFullAt stE tmp tmpE) (fun _ h => CaFullAt.mono hStepE.2.1 h)
                      (by framecalc using hmE : (CaFullAt stR tmp tmpE ⋆ _) mE)
                    have h2 := sep_mono (P' := CaReadPre L stE csE xPtr x R)
                      (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepE.2.1 hStepE.2.2.2.2.1 hRd, hR⟩)
                      (by framecalc using h1 : (CaReadPre L stR cs xPtr x R ⋆ _) mE)
                    framecalc using h2
                  wp_unfold
                  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmE'),
                    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hmE'), ?_⟩
                  obtain ⟨FpE, hSpPE, _, _⟩ := caCtxFullAt_split_pool
                    (by framecalc using hmE' : (CaCtxFullAt L ctx stE arR csE ⋆ _) mE)
                  refine wp_call_spec hAcbZ ?_; dsimp only [vals, Arg.val]
                  refine ⟨stE, vrE, _, hStep0E.1, by framecalc using hSpPE,
                    fun rcZ hrcZ hNot0 => ?_⟩
                  dsimp only; wp_unfold; fbranch hz0 hzNz
                  · subst hz0
                    refine hRetFalse stE arR csE
                      (AcbAt stE ball vrE ⋆ CaFullAt stE tmp tmpE) mE hStep0E
                      (fun z hz hEq0 => ?_) (by framecalc using hmE')
                    have hC := hContE z (caDen_mono_ctx hcsWf hStep0E.2.2.2.2.1 (hDenTmp z hz))
                    rw [hEq0] at hC; exact hNot0 rfl hC
                  · have hBallSl := sep_mono (P' := AcbSlot ball) (fun _ h => acbAt_to_slot h)
                      (by framecalc using hmE' : (AcbAt stE ball vrE ⋆ _) mE)
                    exact hJfast mE ⟨stE, csE, hStep0E, by framecalc using hBallSl⟩
                · exact absurd hbadE (by decide)
              · subst h0E; fbranch hbadE _hokE; · exact absurd rfl hbadE
                have hStep0E := CaStep.trans hStep0R hStepE
                have hmE' : (CaCtxFullAt L ctx stE arR csE ⋆ CaFullAt stE tmp tmpE ⋆
                    AcbSlot ball ⋆ CaReadPre L stE csE xPtr x R) mE := by
                  have h1 :=
                    sep_mono (P' := CaFullAt stE tmp tmpE) (fun _ h => CaFullAt.mono hStepE.2.1 h)
                    (by framecalc using hmE : (CaFullAt stR tmp tmpE ⋆ _) mE)
                  have h2 := sep_mono (P' := CaReadPre L stE csE xPtr x R)
                    (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hStepE.2.1 hStepE.2.2.2.2.1 hRd, hR⟩)
                    (by framecalc using h1 : (CaReadPre L stR cs xPtr x R ⋆ _) mE)
                  framecalc using h2
                exact hJfast mE ⟨stE, csE, hStep0E, hmE'⟩
      · subst h0R; fbranch _hokR hbadR
        · wp_unfold
          have h1 := sep_mono (P' := CaReadPre L stR cs xPtr x R)
            (fun _ ⟨hRd, hR⟩ => ⟨CaReadable.mono hPSR.2.1 (CaCtxState.Extends.refl cs) hRd, hR⟩)
            (by framecalc using hmR : (CaReadPre L st cs xPtr x R ⋆ _) mR)
          exact hUnk stR arR cs (CaFullSlot tmp ⋆ AcbSlot ball) mR
            (CaStep.of_poly ⟨hPSR.1, hPSR.2.1, hPSR.2.2.1,
              ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans hExtC hPSR.2.2.2)⟩)
            (by framecalc using h1)
        · exact absurd rfl hbadR
    · subst h0C; fbranch _hokC hbadC
      · wp_unfold
        exact hUnk st arC cs (CaFullSlot tmp ⋆ AcbSlot ball) mC
          (CaStep.of_arena hst harC (ArenaState.Extends.trans hExt02 hExtC))
          (by framecalc using hmC)
      · exact absurd rfl hbadC

theorem ca_check_equal_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hIsZero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec) :
    ∀ xs m Q X, caCheckEqualFullSpec xs m Q X → Func.wp Γ ca_check_equal.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, y, R, hst, har, hwfX, hwfY, hLN, hPL, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hUnk : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPairPre L st' cs' xPtr yPtr x y R) m' →
      Q (2#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
      (by framecalc using hm')
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, _, hR⟩⟩ := sep_iff.mp hmF
    exact hQ 2#64 st' arF cs' m' (Or.inr (Or.inr rfl))
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))
      (fun _ _ _ _ _ _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
      (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
  have hRdX : CaReads st m xPtr x := by
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨hRx, _, hR⟩⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRx, hR⟩⟩)
  have hRdY : CaReads st m yPtr y := by
    obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, hRy, hR⟩⟩ := sep_iff.mp hm
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRy, hR⟩⟩)
  obtain ⟨spX, hldSpX, _⟩ := caReads_load_special (by cases x <;> first | trivial | exact hwfX) hRdX
  obtain ⟨spY, hldSpY, _⟩ := caReads_load_special (by cases y <;> first | trivial | exact hwfY) hRdY
  dsimp only [Func.wp, ca_check_equal, ca_check_equal_body]
  wp_unfold; refine ⟨spX, hldSpX, ?_⟩
  fbranch hspXNz hspX0
  · exact hUnk st ar cs emp m (CaStep.refl cs hst har) (by framecalc using hm)
  · refine ⟨spY, hldSpY, ?_⟩
    fbranch hspYNz hspY0
    · exact hUnk st ar cs emp m (CaStep.refl cs hst har) (by framecalc using hm)
    · refine ⟨L.polyPtr, caCtxFullAt_load_poly hm, L.arenaPtr, caCtxFullAt_load_arena hm, ?_⟩
      refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide) hm
        (fun diff ar1 m1 har1 hExt1 hm1 => ?_)
      fbranch hd0 hdNz
      · exact hUnk st ar1 cs _ m1 (CaStep.of_arena hst har1 hExt1) (by framecalc using hm1)
      · simp only [show diff ≠ 0#64 from hdNz, ↓reduceIte] at hm1
        have hm1Sl := sep_mono (P' := CaFullSlot diff) (fun _ h => caHdrSlot_to_caFullSlot h)
          (by framecalc using hm1 : (region diff 144 ⋆ _) m1)
        have hSubPre : (CaCtxFullAt L ctx st ar1 cs ⋆
            CaBinPre L st cs diff xPtr yPtr x y (CaReadPairPre L st cs xPtr yPtr x y R)) m1 :=
          caFullSlot_readable_to_binPre_ctx (by framecalc using hm1Sl)
            (fun _ ⟨hRx, _, _⟩ => hRx) (fun _ ⟨_, hRy, _⟩ => hRy)
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar1, cs, x, y, _, hst, har1, hwfX, hwfY, hSubPre,
          fun rcS stS arS csS diffE mS hrcS hStepS => ?_⟩
        dsimp only; refine ⟨fun h1S hwfDiff hscDiff hDenDiff _ hmS => ?_, fun h0S hmS => ?_⟩
        · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
          have hStep0S := CaStep.trans (CaStep.of_arena hst har1 hExt1) hStepS
          have hZPre : (CaCtxFullAt L ctx stS arS csS ⋆
              CaReadPre L stS csS diff diffE
                (CaFullAt stS diff diffE ⋆ CaReadPairPre L st cs xPtr yPtr x y R)) mS := by
            obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
              (by framecalc using hmS : (CaCtxFullAt L ctx stS arS csS ⋆ _) mS)
            exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
              ⟨Or.inl (caFullAt_to_caReads (by framecalc using hO)), by framecalc using hO⟩⟩
          refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stS, arS, csS, diffE, _, hStep0S.1, hStep0S.2.2.1, hwfDiff,
            hStep0S.2.2.2.2.2.2 hLN,
              by rw [CaCtxState.Extends.precLim_eq hStep0S.2.2.2.2.1]; exact hPL, hZPre,
            fun rcZ stZ arZ csZ mZ hrcZ hStepZ hSoundZ _ hmZ => ?_⟩
          dsimp only; wp_unfold
          obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mZ)
            (P := CaFullAt stS diff diffE) hStepZ.2.2.1 (by framecalc using hmZ)
          obtain ⟨mCtx, mR, hu, hd, hCtx, ⟨_, _, hR⟩⟩ := sep_iff.mp hmF
          have hStep0F :=
            CaStep.trans (CaStep.trans hStep0S hStepZ) (CaStep.of_arena hStepZ.1 harF hExtF)
          refine hQ rcZ stZ arF csZ mZ hrcZ hStep0F (fun hscX hscY zx zy hzx hzy => ?_)
            (sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, hR⟩)
          have hDiffDen : caDen csS.toRef diffE = some (CComplex.cSub zx zy) :=
            hDenDiff (caFieldCompatible_of_scale_one hscX hscY) zx zy hzx hzy trivial
          have hSZ := hSoundZ (Or.inl (hscDiff hscX hscY)) (CComplex.cSub zx zy) hDiffDen
          have hzx' := caDen_mono_ctx hcsWf hStep0F.2.2.2.2.1 hzx
          have hzy' := caDen_mono_ctx hcsWf hStep0F.2.2.2.2.1 hzy
          have hDiffDen' := caDen_mono_ctx (caCtxFullAt_unpack (by framecalc using hmS :
            (CaCtxFullAt L ctx stS arS csS ⋆ _) mS)).1 hStepZ.2.2.2.2.1 hDiffDen
          refine ⟨fun ht => ?_, fun hf => ?_⟩
          · have h0 := hSZ.1 ht; rw [hDiffDen'] at h0
            have hsub0 : CComplex.cSub zx zy = (0, 0) := Option.some.inj h0
            have hEq : zx = zy := by
              have h1 := congrArg Prod.fst hsub0; have h2 := congrArg Prod.snd hsub0
              simp only [CComplex.cSub] at h1 h2
              apply CComplex.ext <;> grind
            exact ⟨zx, hzx', by rw [hEq]; exact hzy'⟩
          · obtain ⟨wd, hwd, hwdNe⟩ := hSZ.2 hf
            rw [hDiffDen'] at hwd; have hEqW := Option.some.inj hwd
            refine ⟨zx, zy, hzx', hzy', fun hEq => ?_⟩
            rw [hEq] at hEqW; apply hwdNe; rw [← hEqW]
            apply CComplex.ext <;> simp only [CComplex.cSub] <;> grind
        · subst h0S; fbranch _hokS hbadS
          · wp_unfold
            have h1 := sep_mono (P' := CaReadPairPre L stS csS xPtr yPtr x y R)
              (fun _ ⟨hRx, hRy, hR⟩ => ⟨CaReadable.mono hStepS.2.1 hStepS.2.2.2.2.1 hRx,
                CaReadable.mono hStepS.2.1 hStepS.2.2.2.2.1 hRy, hR⟩)
              (by framecalc using hmS : (CaReadPairPre L st cs xPtr yPtr x y R ⋆ _) mS)
            exact hUnk stS arS csS (CaFullSlot diff) mS
              (CaStep.trans (CaStep.of_arena hst har1 hExt1) hStepS) (by framecalc using h1)
          · exact absurd rfl hbadS

#assert_std3 ca_ext_is_i_wp
#assert_std3 ca_simplify_logs_is_zero_wp
#assert_std3 ca_check_is_zero_wp
#assert_std3 ca_check_equal_wp

end

end LeanQbe.T.Examples.Flint.Proofs
