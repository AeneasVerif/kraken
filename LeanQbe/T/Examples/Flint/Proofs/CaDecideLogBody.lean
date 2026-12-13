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
# FrameCalc WP Soundness Proofs for Calcium Decision Engine (`Flint/Proofs/CaDecideLog.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_ext_is_i` (Fn 53), `ca_check_log_lincomb_zero_cand` (Fn 54), `ca_simplify_logs_is_zero`
(Fn 55), `ca_check_is_zero` (Fn 56), and `ca_check_equal` (Fn 57) of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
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

theorem acbAt_to_slotC {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (h : AcbAt st p v m) : AcbSlot p m := by
  have hArb : ∀ {q : BitVec 64} {u : ArbVal} {m0 : Mem 64}, ArbAt st q u m0 → ArbSlot q m0 := by
    rintro q u m0 ⟨mv, rv, _, hm0⟩
    obtain ⟨m1, m2, rfl, hd, ⟨a, b, c, _, h1⟩, ⟨d, e, _, _, h2⟩⟩ := sep_iff.mp hm0
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨a, b, c, h1⟩, ⟨d, e, h2⟩⟩
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, hArb h1, hArb h2⟩

theorem caExtArrayAt_split_elem {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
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

theorem creal_mul_eq_zero {a b : CReal} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right; have hinv := CReal.mul_inv_cancel ha
    have h0 : a⁻¹ * (a * b) = 0 := by rw [h]; grind
    have h1 : a⁻¹ * (a * b) = b := by grind
    exact h1 ▸ h0

theorem evalZPolyC_one_zero_one_roots {z : CComplex}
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

theorem cmpInt64_eq_zero_iff {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b := by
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

theorem bigInt_denotes_zero_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

theorem caFullAt_load_fields {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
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

theorem caLog_reads_load_special {st : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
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

/-! ## 2b. `ca_check_log_lincomb_zero_cand_wp` (Fn 54) -/

theorem bv64_mul_4_dc (n : Nat) :
    BitVec.ofNat 64 n * 4#64 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4#64 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_96_dc (n : Nat) :
    BitVec.ofNat 64 n * 96#64 = BitVec.ofNat 64 (96 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96#64 : BitVec 64).toNat = 96 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_add_dc (a b c : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 (a * b + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]

theorem bigInt_denotes_inline_sshiftRight {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) (hOdd : (h &&& 1#64) ≠ 0#64) :
    isInlineInt z ∧ (h.sshiftRight 1).toInt = z := by
  rcases hd with ⟨hInl, rfl⟩ | ⟨_, _, hEven, _⟩
  · refine ⟨hInl, ?_⟩
    unfold encodeInline; unfold isInlineInt at hInl
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt]
    have hMod : (2 * z + 1).bmod (2 ^ 64) = 2 * z + 1 :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [hMod, Int.shiftRight_eq_div_pow]; omega
  · exact absurd hEven hOdd

theorem bv64_parity_add (c m : BitVec 64) :
    (((c + m) &&& 1#64) ≠ 0#64) ↔
      (((c &&& 1#64) ≠ 0#64) ≠ (m.toInt % 2 ≠ 0)) := by
  have hMod : ∀ x : BitVec 64, ((x &&& 1#64) ≠ 0#64) ↔ x.toNat % 2 = 1 := fun x => by
    have h1 : (x &&& 1#64).toNat = x.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    constructor
    · intro hne
      have hne0 : (x &&& 1#64).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
      omega
    · intro h1eq h0; have := congrArg BitVec.toNat h0
      rw [h1, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have hmInt : (m.toInt % 2 ≠ 0) ↔ m.toNat % 2 = 1 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [hMod (c + m), hMod c, hmInt, BitVec.toNat_add]
  have h2 : (c.toNat + m.toNat) % 2 ^ 64 % 2 = (c.toNat + m.toNat) % 2 := by
    have : 2 ∣ 2 ^ 64 := by decide
    exact Nat.mod_mod_of_dvd _ this
  rw [h2, Nat.add_mod]
  have h1 : (c.toNat % 2 = 0 ∨ c.toNat % 2 = 1) ∧ (m.toNat % 2 = 0 ∨ m.toNat % 2 = 1) :=
    ⟨by omega, by omega⟩
  rcases h1 with ⟨hc | hc, hm | hm⟩ <;> simp [hc, hm]

theorem mpolyEncodeExps_length_dc {nv : Nat} : ∀ {ts : List MpolyTerm},
    (∀ t ∈ ts, t.exp.length = nv) → (mpolyEncodeExps ts).length = ts.length * nv
  | [], _ => by simp [mpolyEncodeExps]
  | t :: ts, hall => by
    have ih := mpolyEncodeExps_length_dc (fun u hu => hall u (List.mem_cons_of_mem t hu))
    simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at ih ⊢
    rw [hall t (List.mem_cons_self ..), ih, Nat.add_comm]

theorem mpolyEncodeExps_getElem_dc {nv : Nat} : ∀ {ts : List MpolyTerm}
    (hall : ∀ t ∈ ts, t.exp.length = nv) {i v : Nat} (hi : i < ts.length) (hv : v < nv)
    (hidx : i * nv + v < (mpolyEncodeExps ts).length),
    (mpolyEncodeExps ts)[i * nv + v]'hidx =
      BitVec.ofNat 32 ((ts[i]'hi).exp[v]'(by rw [hall _ (List.getElem_mem hi)]; exact hv))
  | [], _, _, _, hi, _, _ => nomatch hi
  | t :: ts, hall, 0, v, _, hv, hidx => by
    have htl : (t.exp.map (BitVec.ofNat 32)).length = nv := by
      rw [List.length_map, hall t (List.mem_cons_self ..)]
    simp only [mpolyEncodeExps, List.flatMap_cons, Nat.zero_mul, Nat.zero_add] at hidx ⊢
    rw [List.getElem_append_left (by omega), List.getElem_map]; rfl
  | t :: ts, hall, i + 1, v, hi, hv, hidx => by
    have htl : (t.exp.map (BitVec.ofNat 32)).length = nv := by
      rw [List.length_map, hall t (List.mem_cons_self ..)]
    simp only [mpolyEncodeExps, List.flatMap_cons] at hidx ⊢
    rw [List.getElem_append_right (by rw [Nat.succ_mul]; omega)]
    have hsub : (i + 1) * nv + v - (t.exp.map (BitVec.ofNat 32)).length = i * nv + v := by
      rw [htl, Nat.succ_mul]; omega
    simp only [hsub]
    have hltSub : i * nv + v < (mpolyEncodeExps ts).length := by
      rw [mpolyEncodeExps_length_dc (fun u hu => hall u (List.mem_cons_of_mem t hu))]
      have hi' : i < ts.length := Nat.lt_of_succ_lt_succ hi
      have h1 : i * nv + v < (i + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right nv hi')
    exact mpolyEncodeExps_getElem_dc (fun u hu => hall u (List.mem_cons_of_mem t hu))
      (Nat.lt_of_succ_lt_succ hi) hv hltSub

theorem evalMonomialCAux_split_dc (env : Nat → CComplex) :
    ∀ (k : Nat) (es : List Nat) (v : Nat) (hv : v < es.length),
      evalMonomialCAux env k (es.take (v + 1)) =
        CComplex.cMul (evalMonomialCAux env k (es.take v)) (caComplexPow (env (k + v)) (es[v]'hv))
  | _, [], _, hv => nomatch hv
  | k, e :: es, 0, _ => by
    simp only [List.take_succ_cons, List.take_zero, evalMonomialCAux, Nat.add_zero,
      List.getElem_cons_zero]
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  | k, e :: es, v + 1, hv => by
    simp only [List.take_succ_cons, evalMonomialCAux, List.getElem_cons_succ]
    rw [evalMonomialCAux_split_dc env (k + 1) es v (Nat.lt_of_succ_lt_succ hv),
      show k + 1 + v = k + (v + 1) by omega]
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

theorem mpolyIsCanonical_one_dc (nv : Nat) :
    mpolyIsCanonical ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ :=
  ⟨fun t ht => by simp at ht; subst ht; exact ⟨by simp, by simp⟩,
   by simp [mpolyTermsSorted]⟩

theorem mem_of_memSub {m1 m2 : Mem 64} {a : BitVec 64} (h : memSub m1 m2)
  (ha : a ∈ m1) : a ∈ m2 := by
  have his := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha
  cases hv : m1[a]? with
  | none => simp [hv] at his
  | some v => exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h a v hv]; rfl)

theorem memSub_union_both {m1 m2 m : Mem 64} (h1 : memSub m1 m) (h2 : memSub m2 m) :
    memSub (m1.union m2) m := fun k v hkv => by
  rw [union_eq, getElem?_union] at hkv
  cases h2k : m2[k]? with
  | some v2 => simp [h2k] at hkv; exact h2 k v (by rw [h2k, hkv])
  | none => simp [h2k] at hkv; exact h1 k v hkv

theorem mpolyQIsCanonical_over_one {Nx : FmpzMpoly} (hCan : mpolyIsCanonical Nx) :
    mpolyQIsCanonical ⟨Nx, ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩⟩ :=
  ⟨rfl, hCan, mpolyIsCanonical_one_dc Nx.nvars, by simp, fun _ => rfl, by simp⟩

theorem caFieldArrayAt_split_elem_dc {st : PoolState} {p : BitVec 64}
  {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaFieldArrayAt] at h1
  have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
  exact ⟨_, by framecalc using h0⟩

theorem caLogCand_fmpzMpolyAt_rehead {st : PoolState} {pSrc pDst cPtr ePtr : BitVec 64}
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
    ((loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hCells))).symm.trans hEqC)
  have heEq : eP' = ePtr := Option.some.inj
    ((loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hCells))).symm.trans hEqE)
  have haEq : BitVec.ofNat 64 (hs.length + cTail.length) = BitVec.ofNat 64 alloc := Option.some.inj
    ((loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hCells))).symm.trans hEqA)
  subst hcEq; subst heEq
  obtain ⟨mArr, mHdrSrc, huS, hdS, hArr, _⟩ := sep_iff.mp
    (by framecalc using hCells :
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
  · rw [haEq]
    have ht := sep_iff.mpr ⟨mH, mArr, rfl, hDisjHA, hH, hArr⟩
    framecalc using ht

theorem caLogCand_snum_readable {L : CaCtxLayout} {ctxPtr zPtr sNum cPtr ePtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {fi alloc : Nat} {Nx Dx : FmpzMpoly} {R FOut F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆
           cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
           BigRat.AtRat st (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
           cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 72#64) ePtr ⋆
           cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
           cell64 (sNum + 88#64) (BitVec.ofNat 64 alloc) ⋆
           cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
           FmpzMpolyAt st (sNum + 104#64) ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩ ⋆
           CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F) m)
    (hCanN : mpolyIsCanonical Nx)
    (hLdC : loadVal m i64 (zPtr + 64#64) = some cPtr)
    (hLdE : loadVal m i64 (zPtr + 72#64) = some ePtr)
    (hLdA : loadVal m i64 (zPtr + 88#64) = some (BitVec.ofNat 64 alloc)) :
    ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆
      CaReadPre L st cs sNum (.mpolyQ fi Nx ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩)
        (cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
         BigRat.AtRat st (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
         cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 72#64) ePtr ⋆
         cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
         cell64 (sNum + 88#64) (BitVec.ofNat 64 alloc) ⋆
         cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
         FmpzMpolyAt st (sNum + 104#64) ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩ ⋆
         CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F)) m := by
  let P1 : FmpzMpoly := ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩
  let Rest : Mem 64 → Prop :=
    cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
    BigRat.AtRat st (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
    cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 72#64) ePtr ⋆
    cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
    cell64 (sNum + 88#64) (BitVec.ofNat 64 alloc) ⋆
    cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
    FmpzMpolyAt st (sNum + 104#64) P1 ⋆
    CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F
  obtain ⟨mCtx, mRest, huCR, hdCR, hCtx, hRest⟩ := sep_iff.mp
    (by dsimp only [Rest]; framecalc using hm : ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆ Rest) m)
  have hRest' : (cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
      BigRat.AtRat st (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
      cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 72#64) ePtr ⋆
      cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
      cell64 (sNum + 88#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
      FmpzMpolyAt st (sNum + 104#64) P1 ⋆
      CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F) mRest := hRest
  obtain ⟨mSN, mZF, huSZ, hdSZ, hSN, hZF⟩ := sep_iff.mp
    (by framecalc using hRest' :
      ((cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
        BigRat.AtRat st (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
        cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 72#64) ePtr ⋆
        cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
        cell64 (sNum + 88#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
        FmpzMpolyAt st (sNum + 104#64) P1) ⋆
       (CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F)) mRest)
  obtain ⟨mZ, mF, huZF, hdZF, ⟨hRdZ, _⟩, _⟩ := sep_iff.mp hZF
  have hldFi : loadVal mRest i64 sNum = some (BitVec.ofNat 64 fi) :=
    loadVal_cell64 (by framecalc using hRest')
  have hldSp : loadVal mRest i64 (sNum + 8#64) = some 0#64 :=
    loadVal_cell64 (by framecalc using hRest')
  have hldRat : ∃ qn qd, loadVal mRest i64 (sNum + 16#64) = some qn ∧
      loadVal mRest i64 (sNum + 24#64) = some qd := by
    obtain ⟨mRat, mOR, huR, hdR, ⟨qn, qd, hRC, _, _⟩, hOR⟩ := sep_iff.mp
      (by framecalc using hRest' : (BigRat.AtRat st (sNum + 16#64) 0 ⋆ _) mRest)
    have hF1 := sep_iff.mpr ⟨mRat, mOR, huR, hdR, hRC, hOR⟩
    refine ⟨qn, qd, loadVal_cell64 (by framecalc using hF1), ?_⟩
    have h2 := loadVal_cell64 (by framecalc using hF1 : (cell64 (sNum + 16#64 + 8#64) qd ⋆ _) mRest)
    rwa [show sNum + 16#64 + 8#64 = sNum + 24#64 by rw [BitVec.add_assoc]; rfl] at h2
  have hDenR : FmpzMpolyReads st mRest (sNum + 104#64) P1 := by
    obtain ⟨mP1, mO1, hu1, hd1, hP1, _⟩ := sep_iff.mp
      (by framecalc using hRest' : (FmpzMpolyAt st (sNum + 104#64) P1 ⋆ _) mRest)
    exact ⟨mP1, by rw [← hu1]; exact memSub_union_left hd1, hP1⟩
  obtain ⟨mNH, mNO, huNH, hdNH, hNH, _⟩ := sep_iff.mp
    (by framecalc using hSN :
      ((cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 72#64) ePtr ⋆
        cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
        cell64 (sNum + 88#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars)) ⋆ _) mSN)
  have hNH' : (cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 64#64 + 8#64) ePtr ⋆
      cell64 (sNum + 64#64 + 16#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
      cell64 (sNum + 64#64 + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (sNum + 64#64 + 32#64) (BitVec.ofNat 64 Nx.nvars)) mNH := by
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide,
      show (64#64 : BitVec 64) + 16#64 = 80#64 by decide,
                                                    show (64#64 : BitVec 64) + 24#64 =
                                                      88#64 by decide,
      show (64#64 : BitVec 64) + 32#64 = 96#64 by decide] using hNH
  have hSubNH_SN : memSub mNH mSN := by rw [← huNH]; exact memSub_union_left hdNH
  have hSubSN_Rest : memSub mSN mRest := by rw [← huSZ]; exact memSub_union_left hdSZ
  have hSubNH_Rest : memSub mNH mRest := memSub_trans hSubNH_SN hSubSN_Rest
  have hSubZ_ZF : memSub mZ mZF := by rw [← huZF]; exact memSub_union_left hdZF
  have hSubZF_Rest : memSub mZF mRest := by rw [← huSZ]; exact memSub_union_right
  have hSubZ_Rest : memSub mZ mRest := memSub_trans hSubZ_ZF hSubZF_Rest
  have hDisjNH_Z : mNH.inter mZ = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    exact (eq_empty_iff_forall_not_mem.mp hdSZ a)
      (by rw [inter_eq, mem_inter_iff]; exact
        ⟨mem_of_memSub hSubNH_SN ha.1, mem_of_memSub hSubZ_ZF ha.2⟩)
  have hSubZ_m : memSub mZ m := memSub_trans hSubZ_Rest (by rw [← huCR]; exact memSub_union_right)
  have hRdSN : CaReadable L st cs mRest sNum (.mpolyQ fi Nx P1) := by
    rcases hRdZ with hRd | ⟨aidx, haLt, hPtrEq, hArgGet⟩ | hSh
    · -- Case 1: `zPtr` was `CaReads` inside `mZ` -> `sNum` is `CaReads` inside `mRest`!
      have hC0 : loadVal mZ i64 (zPtr + 64#64) = some cPtr := by
        obtain ⟨mS, hS, cP', _, _, _, _, _, _, _, _, _, _, hC⟩ := hRd.2.2.2.2.1
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (zPtr + 64#64) cP' ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubZ_m hv
        rw [Option.some.inj (hvM.symm.trans hLdC)] at hv; exact hv
      have hE0 : loadVal mZ i64 (zPtr + 64#64 + 8#64) = some ePtr := by
        obtain ⟨mS, hS, _, eP', _, _, _, _, _, _, _, _, _, hC⟩ := hRd.2.2.2.2.1
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (zPtr + 64#64 + 8#64) eP' ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubZ_m hv
        rw [show zPtr + 64#64 + 8#64 = zPtr + 72#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdE)] at hv; exact hv
      have hA0 : loadVal mZ i64 (zPtr + 64#64 + 24#64) = some (BitVec.ofNat 64 alloc) := by
        obtain ⟨mS, hS, _, _, hs, cT, _, _, _, _, _, _, _, hC⟩ := hRd.2.2.2.2.1
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64
              (by framecalc using hC :
                (cell64 (zPtr + 64#64 + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubZ_m hv
        rw [show zPtr + 64#64 + 24#64 = zPtr + 88#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdA)] at hv; exact hv
      have hNumM := caLogCand_fmpzMpolyAt_rehead hDisjNH_Z hRd.2.2.2.2.1 hC0 hE0 hA0 hNH'
      have hSubU : memSub (mNH.union mZ) mRest := memSub_union_both hSubNH_Rest hSubZ_Rest
      obtain ⟨mS, hS, hAt⟩ := hNumM
      exact Or.inl ⟨hldFi, hldSp, hldRat, mpolyQIsCanonical_over_one hCanN,
        ⟨mS, memSub_trans hS hSubU, hAt⟩,
        by
          simpa only
            [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using hDenR⟩
    · -- Case 2: `zPtr` was `CaExtArgReads` at `aidx` -> `sNum` is `CaShallowArgReads`!
      refine Or.inr (Or.inr ⟨fi, aidx, Nx, Dx, Nx, haLt, hArgGet, Or.inl rfl, rfl,
        hldFi, hldSp, hldRat, mpolyQIsCanonical_over_one hCanN, hDenR, fun hDisjSnap => ?_⟩)
      obtain ⟨_, hUnpCtx⟩ :=
        caCtxFullAt_unpack (by framecalc using hCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) mCtx)
      obtain ⟨hSubSnapCtx, hArgFull⟩ := caArgArrayAt_extract_snap haLt
        (by framecalc using hUnpCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
      have hArgEq : cs.args[aidx]'haLt = .mpolyQ fi Nx Dx :=
        Option.some.inj ((List.getElem?_eq_getElem haLt).symm.trans hArgGet)
      rw [hArgEq] at hArgFull
      have hArgRd : CaReads st (cs.argSnap aidx) (L.argsPtr + BitVec.ofNat 64 (144 * aidx))
        (.mpolyQ fi Nx Dx) :=
        caFullAt_to_caReads (R := emp) (by framecalc using hArgFull)
      rw [← hPtrEq] at hArgRd
      have hSubSnapM : memSub (cs.argSnap aidx) m :=
        memSub_trans hSubSnapCtx (by rw [← huCR]; exact memSub_union_left hdCR)
      have hC0 : loadVal (cs.argSnap aidx) i64 (zPtr + 64#64) = some cPtr := by
        obtain ⟨mS, hS, cP', _, _, _, _, _, _, _, _, _, _, hC⟩ := hArgRd.2.2.2.2.1
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (zPtr + 64#64) cP' ⋆ _) mS))
        rw [Option.some.inj ((loadVal_of_memSub hSubSnapM hv).symm.trans hLdC)] at hv; exact hv
      have hE0 : loadVal (cs.argSnap aidx) i64 (zPtr + 64#64 + 8#64) = some ePtr := by
        obtain ⟨mS, hS, _, eP', _, _, _, _, _, _, _, _, _, hC⟩ := hArgRd.2.2.2.2.1
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (zPtr + 64#64 + 8#64) eP' ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubSnapM hv
        rw [show zPtr + 64#64 + 8#64 = zPtr + 72#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdE)] at hv; exact hv
      have hA0 : loadVal (cs.argSnap aidx) i64 (zPtr + 64#64 + 24#64) =
        some (BitVec.ofNat 64 alloc) := by
        obtain ⟨mS, hS, _, _, hs, cT, _, _, _, _, _, _, _, hC⟩ := hArgRd.2.2.2.2.1
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64
              (by framecalc using hC :
                (cell64 (zPtr + 64#64 + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubSnapM hv
        rw [show zPtr + 64#64 + 24#64 = zPtr + 88#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdA)] at hv; exact hv
      have hDisjNHSnap : mNH.inter (cs.argSnap aidx) = ∅ := by
        rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
        exact (eq_empty_iff_forall_not_mem.mp hDisjSnap a)
          (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.2, mem_of_memSub hSubNH_Rest ha.1⟩)
      have hNumM := caLogCand_fmpzMpolyAt_rehead hDisjNHSnap hArgRd.2.2.2.2.1 hC0 hE0 hA0 hNH'
      have hSubU : memSub (mNH.union (cs.argSnap aidx)) ((cs.argSnap aidx).union mRest) :=
        memSub_union_both (memSub_trans hSubNH_Rest memSub_union_right)
          (memSub_union_left hDisjSnap)
      obtain ⟨mS, hS, hAt⟩ := hNumM
      exact ⟨mS, memSub_trans hS hSubU, hAt⟩
    · -- Case 3: `zPtr` was ALREADY `CaShallowArgReads` -> `sNum` inherits the same `aidx`!
      obtain ⟨fi0, aidx, Nx0, Dx0, P0, haLt, hArgGet, hWhich, hEqZ, _, _, _, _, _, hNumFn⟩ := hSh
      cases hEqZ
      refine Or.inr (Or.inr ⟨fi, aidx, Nx0, Dx0, Nx, haLt, hArgGet, hWhich, rfl,
        hldFi, hldSp, hldRat, mpolyQIsCanonical_over_one hCanN, hDenR, fun hDisjSnap => ?_⟩)
      have hDisjSnapZ : (cs.argSnap aidx).inter mZ = ∅ := by
        rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
        exact (eq_empty_iff_forall_not_mem.mp hDisjSnap a)
          (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, mem_of_memSub hSubZ_Rest ha.2⟩)
      have hNumZ := hNumFn hDisjSnapZ
      obtain ⟨_, hUnpCtx⟩ :=
        caCtxFullAt_unpack (by framecalc using hCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) mCtx)
      obtain ⟨hSubSnapCtx, _⟩ := caArgArrayAt_extract_snap haLt
        (by framecalc using hUnpCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
      have hSubSnapM : memSub (cs.argSnap aidx) m :=
        memSub_trans hSubSnapCtx (by rw [← huCR]; exact memSub_union_left hdCR)
      have hSubSZ_m : memSub ((cs.argSnap aidx).union mZ) m := memSub_union_both hSubSnapM hSubZ_m
      have hC0 : loadVal ((cs.argSnap aidx).union mZ) i64 (zPtr + 64#64) = some cPtr := by
        obtain ⟨mS, hS, cP', _, _, _, _, _, _, _, _, _, _, hC⟩ := hNumZ
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (zPtr + 64#64) cP' ⋆ _) mS))
        rw [Option.some.inj ((loadVal_of_memSub hSubSZ_m hv).symm.trans hLdC)] at hv; exact hv
      have hE0 : loadVal ((cs.argSnap aidx).union mZ) i64 (zPtr + 64#64 + 8#64) = some ePtr := by
        obtain ⟨mS, hS, _, eP', _, _, _, _, _, _, _, _, _, hC⟩ := hNumZ
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (zPtr + 64#64 + 8#64) eP' ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubSZ_m hv
        rw [show zPtr + 64#64 + 8#64 = zPtr + 72#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdE)] at hv; exact hv
      have hA0 : loadVal ((cs.argSnap aidx).union mZ) i64 (zPtr + 64#64 + 24#64) =
        some (BitVec.ofNat 64 alloc) := by
        obtain ⟨mS, hS, _, _, hs, cT, _, _, _, _, _, _, _, hC⟩ := hNumZ
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64
              (by framecalc using hC :
                (cell64 (zPtr + 64#64 + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubSZ_m hv
        rw [show zPtr + 64#64 + 24#64 = zPtr + 88#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdA)] at hv; exact hv
      have hDisjNH_SZ : mNH.inter ((cs.argSnap aidx).union mZ) = ∅ := by
        rw [eq_empty_iff_forall_not_mem]; intro a ha
        rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at ha
        rcases ha.2 with h1 | h2
        · exact (eq_empty_iff_forall_not_mem.mp hDisjSnap a)
            (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, mem_of_memSub hSubNH_Rest ha.1⟩)
        · exact (eq_empty_iff_forall_not_mem.mp hDisjNH_Z a)
            (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, h2⟩)
      have hNumM := caLogCand_fmpzMpolyAt_rehead hDisjNH_SZ hNumZ hC0 hE0 hA0 hNH'
      have hSubU : memSub (mNH.union ((cs.argSnap aidx).union mZ))
        ((cs.argSnap aidx).union mRest) :=
        memSub_union_both (memSub_trans hSubNH_Rest memSub_union_right)
          (memSub_union_both (memSub_union_left hDisjSnap)
            (memSub_trans hSubZ_Rest memSub_union_right))
      obtain ⟨mS, hS, hAt⟩ := hNumM
      exact ⟨mS, memSub_trans hS hSubU, hAt⟩
  exact sep_iff.mpr ⟨mCtx, mRest, huCR, hdCR, hCtx, ⟨hRdSN, hRest⟩⟩


/-! ### Helper 1: Inner variable scan step (`e != 0u` classification) -/

theorem caLogCand_scan_step (Γ : Env)
    (hExtIsI : Γ.Has "ca_ext_is_i" caExtIsIFullSpec)
    {L : CaCtxLayout} {ctx : BitVec 64} {stI : PoolState} {arI : ArenaState}
    {cs csI : CaCtxState} {nv v logV piC iC oth ev : Nat}
    {es : List Nat} {eV0 eVI : CaExtEntry} {env : Nat → CComplex} {ti : MpolyTerm}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jv1 : Cont [i64, i64, i64, i64]}
    {mlI : Mem 64}
    (hstI : stI.Wf) (harI : arI.Wf)
    (hvLtN : v < nv) (hnvLt : nv < 2 ^ 24) (hlgLe : logV ≤ nv) (hlgLtV : logV < nv → logV < v)
    (hpiLe : piC ≤ v) (hiCLe : iC ≤ v) (hothLe : oth ≤ 1)
    (htiLen : ti.exp.length = nv) (hevEq : ti.exp[v]'(by omega) = ev) (hevLt : ev < 2 ^ 32)
    (hEsLen : es.length = nv) (hGetV0 : cs.exts[es[v]'(by omega)]? = some eV0)
    (heVWf : eV0.WfAt cs (es[v]'(by omega)))
    (hGetVI : csI.exts[es[v]'(by omega)]? = some eVI) (hKindEqV : eVI.kind = eV0.kind)
    (hEvBv : (BitVec.ofNat 64 (es[v]'(by omega))).toNat = es[v]'(by omega))
    (hEnvAt : env v = eV0.kind.denote)
    (hScanLog : oth = 0 → ∀ (hlg : logV < nv), ∃ eL : CaExtEntry,
      cs.exts[es[logV]'(by omega)]? = some eL ∧
      (eL.kind = .constLog2 ∨ ∃ arg, eL.kind = .logOf arg))
    (hScan : oth = 0 →
      let M := evalMonomialCAux env 0 (ti.exp.take v)
      (logV = nv ∧ piC = 0 ∧ iC = 0 → M = (1, 0)) ∧
      (∀ (hlg : logV < nv), piC = 0 → iC = 0 →
        ∃ eL : CaExtEntry, cs.exts[es[logV]'(by omega)]? = some eL ∧
          (eL.kind = .constLog2 ∨ ∃ arg, eL.kind = .logOf arg) ∧ M = eL.kind.denote) ∧
      (logV = nv ∧ piC = 1 ∧ iC = 0 → M = (cPi, 0)) ∧
      (logV = nv ∧ piC = 0 ∧ iC = 1 → ∃ eI, (eI = (0, 1) ∨ eI = (0, -1)) ∧ M = eI) ∧
      (logV = nv ∧ piC = 1 ∧ iC = 1 →
        ∃ eI, (eI = (0, 1) ∨ eI = (0, -1)) ∧ M = CComplex.cMul eI (cPi, 0)))
    (hmlI : (CaCtxFullAt L ctx stI arI csI ⋆ F) mlI)
    (hJv1 : ∀ (lg1 pi1 i1 o1 : Nat),
      lg1 ≤ nv → (lg1 < nv → lg1 < v + 1) → pi1 ≤ v + 1 → i1 ≤ v + 1 → o1 ≤ 1 →
      (o1 = 0 → ∀ (hlg : lg1 < nv), ∃ eL : CaExtEntry, cs.exts[es[lg1]'(by omega)]? = some eL ∧
        (eL.kind = .constLog2 ∨ ∃ arg, eL.kind = .logOf arg)) →
      (o1 = 0 →
        let M := evalMonomialCAux env 0 (ti.exp.take (v + 1))
        (lg1 = nv ∧ pi1 = 0 ∧ i1 = 0 → M = (1, 0)) ∧
        (∀ (hlg : lg1 < nv), pi1 = 0 → i1 = 0 →
          ∃ eL : CaExtEntry, cs.exts[es[lg1]'(by omega)]? = some eL ∧
            (eL.kind = .constLog2 ∨ ∃ arg, eL.kind = .logOf arg) ∧ M = eL.kind.denote) ∧
        (lg1 = nv ∧ pi1 = 1 ∧ i1 = 0 → M = (cPi, 0)) ∧
        (lg1 = nv ∧ pi1 = 0 ∧ i1 = 1 → ∃ eI, (eI = (0, 1) ∨ eI = (0, -1)) ∧ M = eI) ∧
        (lg1 = nv ∧ pi1 = 1 ∧ i1 = 1 →
          ∃ eI, (eI = (0, 1) ∨ eI = (0, -1)) ∧ M = CComplex.cMul eI (cPi, 0))) →
      Jv1 (BitVec.ofNat 64 lg1, BitVec.ofNat 64 pi1, BitVec.ofNat 64 i1, BitVec.ofNat 64 o1, ())
        mlI) :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64, i64]]) (fun _Js => Blocks.cons (fun p =>
          .jump Jv1
            (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ())) Blocks.nil)
        fun Js =>
        .group (sig := [[]]) (fun _Js2 => Blocks.cons (fun _ =>
          .group (sig := [[i64, i64, i64]]) (fun _Js3 => Blocks.cons (fun p =>
            .jump Js.1
              (Arg.var (BitVec.ofNat 64 logV), Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ()))
                Blocks.nil)
          fun JsB =>
          .group (sig := [[]]) (fun _Js3 => Blocks.cons (fun _ =>
            .group (sig := [[i64, i64]]) (fun _Js4 => Blocks.cons (fun p =>
              .jump JsB.1
                (Arg.var (BitVec.ofNat 64 piC), Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil)
            fun JsC =>
            .call (as := [i64, i64]) (bs := [i64]) "ca_ext_is_i"
              (Arg.var ctx, Arg.var (BitVec.ofNat 64 (es[v]'(by omega))), ()) fun p =>
            .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
            .jnz (Arg.var p.1)
              (.let_
                { code := .cmp .eq i32 .bool rfl, args :=
                  (Arg.var (BitVec.ofNat 32 ev), Arg.imm 1, ()) } fun p =>
               .jnz (Arg.var p.1)
                 (.let_
                   { code := .add i64, args := (Arg.var (BitVec.ofNat 64 iC), Arg.imm 1, ()) }
                     fun p =>
                  .jump JsC.1 (Arg.var p.1, Arg.var (BitVec.ofNat 64 oth), ()))
                 (.jump JsC.1 (Arg.var (BitVec.ofNat 64 iC), Arg.imm 1, ())))
              (.jump JsC.1 (Arg.var (BitVec.ofNat 64 iC), Arg.imm 1, ()))) Blocks.nil)
          fun Js3 =>
          .let_
            { code := .cmp .eq i64 .bool rfl, args := (Arg.var (caExtTag eV0.kind), Arg.imm 1, ()) }
              fun p =>
          .jnz (Arg.var p.1)
            (.let_
              { code := .cmp .eq i32 .bool rfl, args :=
                (Arg.var (BitVec.ofNat 32 ev), Arg.imm 1, ()) } fun p =>
             .jnz (Arg.var p.1)
               (.let_
                 { code := .add i64, args := (Arg.var (BitVec.ofNat 64 piC), Arg.imm 1, ()) }
                   fun p =>
                .jump JsB.1
                  (Arg.var p.1, Arg.var (BitVec.ofNat 64 iC), Arg.var (BitVec.ofNat 64 oth), ()))
               (.jump Js3.1 ()))
            (.jump Js3.1 ())) Blocks.nil)
        fun Js2 =>
        .group (sig := [[]]) (fun _Js3 => Blocks.cons (fun _ =>
          .let_
            { code := .cmp .eq i32 .bool rfl, args :=
              (Arg.var (BitVec.ofNat 32 ev), Arg.imm 1, ()) } fun p =>
          .jnz (Arg.var p.1)
            (.group (sig := [[i64]]) (fun _Js4 => Blocks.cons (fun p =>
              .jump Js.1 (Arg.var (BitVec.ofNat 64 v), Arg.var (BitVec.ofNat 64 piC),
                Arg.var (BitVec.ofNat 64 iC), Arg.var p.1, ())) Blocks.nil)
            fun JsO =>
            .let_
              { code := .cmp .ult i64 .bool rfl, args :=
                (Arg.var (BitVec.ofNat 64 logV), Arg.var (BitVec.ofNat 64 nv), ()) } fun p =>
            .jnz (Arg.var p.1) (.jump JsO.1 (Arg.imm 1, ()))
              (.jump JsO.1 (Arg.var (BitVec.ofNat 64 oth), ())))
            (.jump Js2.1 ())) Blocks.nil)
        fun JsL =>
        .let_
          { code := .cmp .eq i64 .bool rfl, args := (Arg.var (caExtTag eV0.kind), Arg.imm 4, ()) }
            fun p =>
        .jnz (Arg.var p.1) (.jump JsL.1 ())
          (.let_
            { code := .cmp .eq i64 .bool rfl, args := (Arg.var (caExtTag eV0.kind), Arg.imm 2, ()) }
              fun p =>
           .jnz (Arg.var p.1) (.jump JsL.1 ()) (.jump Js2.1 ()))) mlI := by
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hStepSplit : evalMonomialCAux env 0 (ti.exp.take (v + 1)) =
      CComplex.cMul (evalMonomialCAux env 0 (ti.exp.take v)) (caComplexPow (env v) ev) := by
    rw [← hevEq]
    simpa only [Nat.zero_add] using evalMonomialCAux_split_dc env 0 ti.exp v (by omega)
  let Post4 : Nat × Nat × Nat × Nat → Prop := fun ⟨lg1, pi1, i1, o1⟩ =>
    lg1 ≤ nv ∧ (lg1 < nv → lg1 < v + 1) ∧ pi1 ≤ v + 1 ∧ i1 ≤ v + 1 ∧ o1 ≤ 1 ∧
    (o1 = 0 → ∀ (hlg : lg1 < nv), ∃ eL : CaExtEntry, cs.exts[es[lg1]'(by omega)]? = some eL ∧
      (eL.kind = .constLog2 ∨ ∃ arg, eL.kind = .logOf arg)) ∧
    (o1 = 0 →
      let M := evalMonomialCAux env 0 (ti.exp.take (v + 1))
      (lg1 = nv ∧ pi1 = 0 ∧ i1 = 0 → M = (1, 0)) ∧
      (∀ (hlg : lg1 < nv), pi1 = 0 → i1 = 0 →
        ∃ eL : CaExtEntry, cs.exts[es[lg1]'(by omega)]? = some eL ∧
          (eL.kind = .constLog2 ∨ ∃ arg, eL.kind = .logOf arg) ∧ M = eL.kind.denote) ∧
      (lg1 = nv ∧ pi1 = 1 ∧ i1 = 0 → M = (cPi, 0)) ∧
      (lg1 = nv ∧ pi1 = 0 ∧ i1 = 1 → ∃ eI, (eI = (0, 1) ∨ eI = (0, -1)) ∧ M = eI) ∧
      (lg1 = nv ∧ pi1 = 1 ∧ i1 = 1 →
        ∃ eI, (eI = (0, 1) ∨ eI = (0, -1)) ∧ M = CComplex.cMul eI (cPi, 0)))
  have hOth1 : Post4 (logV, piC, iC, 1) :=
    ⟨hlgLe, fun h => by have := hlgLtV h; omega, by omega, by omega, Nat.le_refl _,
     fun h _ => by omega, fun h => by omega⟩
  refine wp_join_state (α := Nat × Nat × Nat × Nat)
    (proj := fun s =>
      (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, BitVec.ofNat 64 s.2.2.1, BitVec.ofNat 64 s.2.2.2,
        ()))
    (fun s m0 => m0 = mlI ∧ Post4 s)
    (fun _ ⟨lg1, pi1, i1, o1⟩ m0 ⟨hm0, h1, h2, h3, h4, h5, h6, h7⟩ => by
      subst m0; simp only [Blocks.get]; wp_unfold; exact hJv1 lg1 pi1 i1 o1 h1 h2 h3 h4 h5 h6 h7)
    (fun Js hJs => ?_)
  refine wp_join0 (fun m0 => m0 = mlI) (fun _ m0 hm0 => by
    subst m0; simp only [Blocks.get]
    refine wp_join_state (α := Nat × Nat × Nat)
      (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, BitVec.ofNat 64 s.2.2, ()))
      (fun s m0 => m0 = mlI ∧ Post4 (logV, s.1, s.2.1, s.2.2))
      (fun _ ⟨pi1, i1, o1⟩ m0 ⟨hm0, hP4⟩ => by
        subst m0; simp only [Blocks.get]; wp_unfold; exact hJs (logV, pi1, i1, o1) mlI ⟨rfl, hP4⟩)
      (fun JsB hJsB => ?_)
    refine wp_join0 (fun m0 => m0 = mlI) (fun _ m0 hm0 => by
      subst m0; simp only [Blocks.get]
      refine wp_join_state (α := Nat × Nat)
        (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2, ()))
        (fun s m0 => m0 = mlI ∧ Post4 (logV, piC, s.1, s.2))
        (fun _ ⟨i1, o1⟩ m0 ⟨hm0, hP4⟩ => by
          subst m0; simp only [Blocks.get]; wp_unfold; exact hJsB (piC, i1, o1) mlI ⟨rfl, hP4⟩)
        (fun JsC hJsC => ?_)
      refine wp_call_spec hExtIsI ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stI, arI, csI, eVI, F, hstI, harI, by rw [hEvBv]; exact hGetVI, hmlI,
        fun rcI hrcI hSoundI => ?_⟩
      dsimp only; wp_unfold; fbranch hiNz hiZ
      · have hrcEq1 : rcI = 1#64 := by rcases hrcI with rfl | rfl; exact absurd rfl hiNz; rfl
        have hIsI := hSoundI hrcEq1; rw [hKindEqV] at hIsI
        fbranch he1 hne1
        · have hev1 : ev = 1 := by
            have :=
              congrArg BitVec.toNat he1; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt] at this
          rw [bv64_ofNat_add_one (by omega)]
          refine hJsC (iC + 1, oth) mlI ⟨rfl, hlgLe, fun h => by have := hlgLtV h; omega,
            by omega, by omega, hothLe, hScanLog, fun ho0 => ?_⟩
          obtain ⟨hM0, _, hMPi, _, _⟩ := hScan ho0
          rw [hStepSplit, hev1, hEnvAt]
          have hPow1 : caComplexPow eV0.kind.denote 1 = eV0.kind.denote := by
            simp only [caComplexPow]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
          rw [hPow1]
          refine ⟨fun h => by omega, fun _ _ h => by omega, fun h => by omega, ?_, ?_⟩
          · rintro ⟨hlg, hpi, hi1⟩
            refine ⟨eV0.kind.denote, Or.inl hIsI, ?_⟩
            rw [hM0 ⟨hlg, hpi, by omega⟩]; apply CComplex.ext <;> dsimp only
                                             [CComplex.cMul] <;> grind
          · rintro ⟨hlg, hpi, hi1⟩
            refine ⟨eV0.kind.denote, Or.inl hIsI, ?_⟩
            rw [hMPi ⟨hlg, hpi, by omega⟩]; apply CComplex.ext <;> dsimp only
                                              [CComplex.cMul] <;> grind
        · exact hJsC (iC, 1) mlI ⟨rfl, hOth1⟩
      · exact hJsC (iC, 1) mlI ⟨rfl, hOth1⟩)
      (fun Js3 hJs3 => by
        wp_unfold; fbranch hPi hNotPi
        · fbranch he1 hne1
          · have hev1 : ev = 1 := by
              have :=
                congrArg BitVec.toNat he1; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt] at this
            have hKindPi : eV0.kind = .constPi :=
              by cases hK : eV0.kind <;> simp [caExtTag, hK] at hPi; rfl
            rw [bv64_ofNat_add_one (by omega)]
            refine hJsB (piC + 1, iC, oth) mlI ⟨rfl, hlgLe, fun h => by have := hlgLtV h; omega,
              by dsimp only; omega, by dsimp only; omega, hothLe, hScanLog, fun ho0 => ?_⟩
            obtain ⟨hM0, _, _, hMI, _⟩ := hScan ho0
            rw [hStepSplit, hev1, hEnvAt, hKindPi]
            have hPow1 : caComplexPow (cPi, 0) 1 = (cPi, 0) := by
              simp only [caComplexPow]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
            rw [show CaExtKind.constPi.denote = (cPi, 0) from rfl, hPow1]
            refine ⟨fun h => by omega, fun _ h _ => by omega, ?_, fun h => by omega, ?_⟩
            · rintro ⟨hlg, hpi1, hi0⟩
              rw [hM0 ⟨hlg, by omega, hi0⟩]; apply CComplex.ext <;> dsimp only
                                               [CComplex.cMul] <;> grind
            · rintro ⟨hlg, hpi1, hi1⟩
              obtain ⟨eI, heI, hMEq⟩ := hMI ⟨hlg, by omega, hi1⟩
              exact ⟨eI, heI, by rw [hMEq]⟩
          · exact hJs3 mlI rfl
        · exact hJs3 mlI rfl))
    (fun Js2 hJs2 => ?_)
  refine wp_join0 (fun m0 => m0 = mlI ∧ (caExtTag eV0.kind = 4#64 ∨ caExtTag eV0.kind = 2#64))
    (fun _ m0 ⟨hm0, hKLog⟩ => by
      subst m0; simp only [Blocks.get]; wp_unfold
      fbranch he1 hne1
      · have hev1 : ev = 1 := by
          have :=
            congrArg BitVec.toNat he1; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hevLt] at this
        have hLogKind : eV0.kind = .constLog2 ∨ ∃ arg, eV0.kind = .logOf arg := by
          cases hK : eV0.kind <;> simp [caExtTag, hK] at hKLog
          · exact Or.inl rfl
          · exact Or.inr ⟨_, rfl⟩
          · exfalso; have := heVWf.2.2; rw [hK] at this; exact this
          · exfalso; have := heVWf.2.2; rw [hK] at this; exact this
        refine wp_join_state1 (α := Nat) (proj := BitVec.ofNat 64)
          (fun o1 m0 => m0 = mlI ∧ (o1 = 1 ∨ (logV = nv ∧ o1 = oth)))
          (fun _ o1 m0 ⟨hm0, ho1⟩ => by
            subst m0; simp only [Blocks.get]; wp_unfold
            refine hJs (v, piC, iC, o1) mlI ⟨rfl, by omega, fun _ => by omega,
              by omega, by omega, by rcases ho1 with rfl | ⟨_, rfl⟩ <;> omega,
              fun ho0 _ => ⟨eV0, hGetV0, hLogKind⟩, fun ho0 => ?_⟩
            rcases ho1 with rfl | ⟨hlgEq, rfl⟩
            · omega
            · obtain ⟨hM0, _, _, _, _⟩ := hScan ho0
              rw [hStepSplit, hev1, hEnvAt]
              have hPow1 : caComplexPow eV0.kind.denote 1 = eV0.kind.denote := by
                simp only [caComplexPow]; apply CComplex.ext <;> dsimp only
                                            [CComplex.cMul] <;> grind
              rw [hPow1]
              refine
                ⟨fun h => by omega, fun _ hpi0 hi0 => ?_, fun h => by omega, fun h => by
                    omega, fun h => by omega⟩
              refine ⟨eV0, hGetV0, hLogKind, ?_⟩
              rw [hM0 ⟨hlgEq, hpi0, hi0⟩]; apply CComplex.ext <;> dsimp only
                                             [CComplex.cMul] <;> grind)
          (fun JsO hJsO => by
            wp_unfold; fbranch hltN hgeN
            · exact hJsO 1 mlI ⟨rfl, Or.inl rfl⟩
            · have hlgNat : (BitVec.ofNat 64 logV).toNat = logV :=
                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hlgNat, hnvNat] at hgeN
              exact hJsO oth mlI ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩)
      · exact hJs2 mlI rfl)
    (fun JsL hJsL => by
      wp_unfold; fbranch hK4 _h4
      · exact hJsL mlI ⟨rfl, Or.inl hK4⟩
      · fbranch hK2 _h2
        · exact hJsL mlI ⟨rfl, Or.inr hK2⟩
        · exact hJs2 mlI rfl)

@[expose] def CaLogKeepZ (P : Mem 64 → Prop) (zPtr cPtr ePtr : BitVec 64) (fi len alloc : Nat)
  (m0 : Mem 64) : Prop :=
  P m0 ∧
  loadVal m0 i64 zPtr = some (BitVec.ofNat 64 fi) ∧
  loadVal m0 i64 (zPtr + 64#64) = some cPtr ∧
  loadVal m0 i64 (zPtr + 72#64) = some ePtr ∧
  loadVal m0 i64 (zPtr + 80#64) = some (BitVec.ofNat 64 len) ∧
  loadVal m0 i64 (zPtr + 88#64) = some (BitVec.ofNat 64 alloc)

/-! ### Helper 2a: `prec <= 512` Arb zero-certification loop -/

theorem caLogCand_arb_loop (Γ : Env) (hT : CaTransLaws)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hArbAbs : Γ.Has "arb_abs" arbAbsSpec)
    (hArbLt : Γ.Has "arb_lt" arbLtSpec)
    {L : CaCtxLayout} {ctx sNum sb arP aiP oneB : BitVec 64}
    {st stI : PoolState} {ar ar1 : ArenaState} {cs csI : CaCtxState}
    {fi : Nat} {Nx Dx : FmpzMpoly} {es : List Nat} {ideal : List FmpzMpoly}
    {isVieta : Bool} {sc : Int} {vp : FmpzPoly} {sNumE : CaElemRef}
    {SFrame : PoolState → CaCtxState → Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64}
    (hStep1 : CaStep st stI ar ar1 cs csI) (har1 : ar1.Wf) (hcsIWf : csI.Wf L)
    (hGetF : cs.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hwfSN : CaElemWf csI sNumE)
    (hDenSN : caDen csI.toRef sNumE =
      some (evalMpolyC Nx ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env))
    (hDenNz :
      evalMpolyC Dx ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env ≠ (0, 0))
    (hExpS1 : cs.LogNonzero →
      caComplexExp (evalMpolyC Nx ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env) =
        (1, 0))
    (hRdMono : ∀ {st1 st2 : PoolState} {cs1 cs2 : CaCtxState} {m0 : Mem 64},
      st1.Extends st2 → cs1.Extends cs2 →
      CaReadPre L st1 cs1 sNum sNumE (SFrame st1 cs1) m0 →
      CaReadPre L st2 cs2 sNum sNumE (SFrame st2 cs2) m0)
    (hFailP : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
      CaStep st stP ar ar1 cs csP →
      (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ CaReadPre L stP csP sNum sNumE (SFrame stP csP)) m' →
      Q (0#64, ()) m')
    (hRet1S : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
      CaStep st stP ar ar1 cs csP →
      (cs.LogNonzero → caDen cs.toRef (.mpolyQ fi Nx Dx) = some (0, 0)) →
      (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ SFrame stP csP) m' → Q (1#64, ()) m')
    (hm2 : (CaCtxFullAt L ctx stI ar1 csI ⋆ AcbSlot sb ⋆ ArbSlot arP ⋆ ArbSlot aiP ⋆
            ArbAt stI oneB (.ball (RatBall.point 1)) ⋆
            CaReadPre L stI csI sNum sNumE (SFrame stI csI)) m2) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p62 =>
        .let_
          { code := .cmp .ule i64 .bool rfl, args := (Arg.var p62.1, Arg.imm 512, ()) } fun p63 =>
        .jnz (Arg.var p63.1)
          (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
             (Arg.var ctx, Arg.var sb, Arg.var sNum, Arg.var p62.1, ()) fun p64 =>
           .let_
             { code := .cmp .eq i64 .bool rfl, args := (Arg.var p64.1, Arg.imm 0, ()) } fun p65 =>
           .jnz (Arg.var p65.1) (.ret (Arg.imm 0, ()))
             (.call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs"
                (Arg.var L.poolPtr, Arg.var arP, Arg.var sb, ()) fun p66 =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var p66.1, Arg.imm 0, ()) }
                  fun p67 =>
              .jnz (Arg.var p67.1) (.ret (Arg.imm 0, ()))
                (.let_ { code := .add i64, args := (Arg.var sb, Arg.imm 40, ()) } fun p68 =>
                 .call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs"
                   (Arg.var L.poolPtr, Arg.var aiP, Arg.var p68.1, ()) fun p69 =>
                 .let_
                   { code := .cmp .eq i64 .bool rfl, args := (Arg.var p69.1, Arg.imm 0, ()) }
                     fun p70 =>
                 .jnz (Arg.var p70.1) (.ret (Arg.imm 0, ()))
                   (.group (sig := [[]]) (fun _Js1 => Blocks.cons (fun _ =>
                      .let_ { code := .shl i64, args := (Arg.var p62.1, Arg.imm 1, ()) } fun p =>
                      .jump Js.1 (Arg.var p.1, ())) Blocks.nil)
                    fun Jnxt =>
                    .let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) } fun p71 =>
                    .load i64 (Arg.var p71.1) fun ld =>
                    .call (as := [i64, i64, i64]) (bs := [i64]) "arb_lt"
                      (Arg.var ld, Arg.var arP, Arg.var oneB, ()) fun p72 =>
                    .let_
                      { code := .cmp .ne i64 .bool rfl, args := (Arg.var p72.1, Arg.imm 0, ()) }
                        fun p73 =>
                    .jnz (Arg.var p73.1)
                      (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) } fun p =>
                       .load i64 (Arg.var p.1) fun ld =>
                       .call (as := [i64, i64, i64]) (bs := [i64]) "arb_lt"
                         (Arg.var ld, Arg.var aiP, Arg.var oneB, ()) fun p =>
                       .let_
                         { code := .cmp .ne i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) }
                           fun p =>
                       .jnz (Arg.var p.1) (.ret (Arg.imm 1, ())) (.jump Jnxt.1 ()))
                      (.jump Jnxt.1 ())))))
          (.ret (Arg.imm 0, ()))) Blocks.nil)
       fun Js => .jump Js.1 (Arg.imm 96, ())) m2 := by
  let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
  let InvP : Nat × PoolState × CaCtxState → Prop := fun ⟨pr, stP, csP⟩ =>
    96 ≤ pr ∧ pr < 2 ^ 16 ∧ CaStep st stP ar ar1 cs csP ∧ csI.Extends csP ∧ stI.Extends stP
  let MemP : Nat × PoolState × CaCtxState → Mem 64 → Prop := fun ⟨_, stP, csP⟩ =>
    CaCtxFullAt L ctx stP ar1 csP ⋆ AcbSlot sb ⋆ ArbSlot arP ⋆ ArbSlot aiP ⋆
    ArbAt stP oneB (.ball (RatBall.point 1)) ⋆ CaReadPre L stP csP sNum sNumE (SFrame stP csP)
  have hArbToSlot : ∀ {s0 : PoolState} {p0 : BitVec 64} {v0 : ArbVal} {m0 : Mem 64},
      ArbAt s0 p0 v0 m0 → ArbSlot p0 m0 := by
    rintro s0 p0 v0 m0 ⟨mv, rv, _, hm0⟩
    obtain ⟨m1, m2', rfl, hd, ⟨a, b, c, _, h1⟩, ⟨d, e, _, _, h2⟩⟩ := sep_iff.mp hm0
    exact sep_iff.mpr ⟨m1, m2', rfl, hd, ⟨a, b, c, h1⟩, ⟨d, e, h2⟩⟩
  refine wp_while_record
    (α := Nat × PoolState × CaCtxState) (proj := fun s => (BitVec.ofNat 64 s.1, ()))
    (μ := fun s => 513 - s.1) InvP MemP emp
    (fun Jp hJp => by
      wp_unfold
      exact hJp (96, stI, csI) m2
        ⟨by decide, by decide, hStep1, CaCtxState.Extends.refl csI, PoolState.Extends.refl stI⟩
        (by dsimp only [MemP]; framecalc using hm2))
    (fun Jp ⟨pr, stP, csP⟩ mlP ⟨hprGe, hprLt, hStepP, hcsIP, hstIP⟩ hmlP ihP => ?_)
  have hprNat : (BitVec.ofNat 64 pr).toNat = pr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; dsimp only [MemP] at hmlP
  fbranch hprLe hprGt
  · have hprLe512 : pr ≤ 512 := by
      rw [hprNat, show (512 : BitVec 64).toNat = 512 from rfl] at hprLe; omega
    have hEvalPre : (CaCtxFullAt L ctx stP ar1 csP ⋆ AcbSlot sb ⋆
        CaReadPre L stP csP sNum sNumE (CaReadPre L stP csP sNum sNumE (SFrame stP csP) ⋆
          ArbSlot arP ⋆ ArbSlot aiP ⋆ ArbAt stP oneB (.ball (RatBall.point 1)))) mlP := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp
        (by framecalc using hmlP : ((CaCtxFullAt L ctx stP ar1 csP ⋆ AcbSlot sb) ⋆
          (CaReadPre L stP csP sNum sNumE (SFrame stP csP) ⋆
           (ArbSlot arP ⋆ ArbSlot aiP ⋆ ArbAt stP oneB (.ball (RatBall.point 1))))) mlP)
      obtain ⟨m1, m2', rfl, hd12, ⟨hRd, hSF⟩, hRest⟩ := sep_iff.mp hO
      exact sep_iff.mpr ⟨mL, _, hu, hd, hL,
        ⟨CaReadable.mono_mem (memSub_union_left hd12) hRd, by framecalc using hO⟩⟩
    refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stP, ar1, csP, sNumE, _, hStepP.1, har1, caElemWf_mono_ctx hcsIP hwfSN,
      by framecalc using hEvalPre, fun rcE stE csE vB mE1 hrcE hStepE1 => ?_⟩
    dsimp only; refine ⟨fun h1E hContE hmE1 => ?_, fun h0E hmE1 => ?_⟩
    · subst h1E; fbranch hbadE _hokE; · exact absurd hbadE (by decide)
      have hStep0E := CaStep.trans hStepP hStepE1
      have hcsIE := CaCtxState.Extends.trans hcsIP hStepE1.2.2.2.2.1
      have hstIE := PoolState.Extends.trans hstIP hStepE1.2.1
      have hmE1' : (CaCtxFullAt L ctx stE ar1 csE ⋆ AcbAt stE sb vB ⋆ ArbSlot arP ⋆ ArbSlot aiP ⋆
          ArbAt stE oneB (.ball (RatBall.point 1)) ⋆
            CaReadPre L stE csE sNum sNumE (SFrame stE csE)) mE1 := by
        have s1 :=
          sep_mono (P' := ArbAt stE oneB (.ball (RatBall.point 1)))
            (fun _ h => ArbAt.mono hStepE1.2.1 h)
          (by framecalc using hmE1 : (ArbAt stP oneB (.ball (RatBall.point 1)) ⋆ _) mE1)
        have s2 := sep_mono (P' := CaReadPre L stE csE sNum sNumE (SFrame stE csE))
          (fun _ h => hRdMono hStepE1.2.1 hStepE1.2.2.2.2.1 h)
          (by framecalc using s1 : (CaReadPre L stP csP sNum sNumE (SFrame stP csP) ⋆ _) mE1)
        framecalc using s2
      obtain ⟨Fp1, hSpP1, hMoP1, hReP1⟩ :=
        caCtxFullAt_split_pool (by framecalc using hmE1' : (CaCtxFullAt L ctx stE ar1 csE ⋆ _) mE1)
      have hmE1B :
        (BiPool.At L.poolPtr stE ⋆ Fp1 stE ⋆ ArbAt stE sb vB.1 ⋆ ArbAt stE (sb + 40#64) vB.2 ⋆
          ArbSlot arP ⋆ ArbSlot aiP ⋆ ArbAt stE oneB (.ball (RatBall.point 1)) ⋆
          CaReadPre L stE csE sNum sNumE (SFrame stE csE)) mE1 := by
        obtain ⟨mB, mO, huB, hdB, hB, hO⟩ :=
          sep_iff.mp (by framecalc using hSpP1 : (AcbAt stE sb vB ⋆ _) mE1)
        unfold AcbAt at hB; have ht := sep_iff.mpr ⟨mB, mO, huB, hdB, hB, hO⟩; framecalc using ht
      refine wp_call_spec hArbAbs ?_; dsimp only [vals, Arg.val]
      refine ⟨stE, vB.1, _, hStep0E.1, by framecalc using hmE1B, fun rcR stR vR mR hrcR hPSR => ?_⟩
      dsimp only; refine ⟨fun h1R _ hmR => ?_, fun h0R hmR => ?_⟩
      · subst h1R; fbranch hbadR _hokR; · exact absurd hbadR (by decide)
        have hStep0R := CaStep.trans hStep0E (CaStep.of_pool hPSR har1)
        have hmR1 :
          (BiPool.At L.poolPtr stR ⋆ Fp1 stR ⋆ ArbAt stR sb vB.1 ⋆ ArbAt stR (sb + 40#64) vB.2 ⋆
            ArbAt stR arP vR ⋆ ArbSlot aiP ⋆ ArbAt stR oneB (.ball (RatBall.point 1)) ⋆
            CaReadPre L stR csE sNum sNumE (SFrame stR csE)) mR := by
          have s1 :=
            sep_mono (P' := Fp1 stR) (fun _ h => hMoP1 stE stR _ hPSR.2 h)
              (by framecalc using hmR : (Fp1 stE ⋆ _) mR)
          have s2 :=
            sep_mono (P' := ArbAt stR (sb + 40#64) vB.2) (fun _ h => ArbAt.mono hPSR.2 h)
              (by framecalc using s1 : (ArbAt stE (sb + 40#64) vB.2 ⋆ _) mR)
          have s3 :=
            sep_mono (P' := ArbAt stR oneB (.ball (RatBall.point 1)))
              (fun _ h => ArbAt.mono hPSR.2 h)
                (by framecalc using s2 : (ArbAt stE oneB (.ball (RatBall.point 1)) ⋆ _) mR)
          have s4 := sep_mono (P' := CaReadPre L stR csE sNum sNumE (SFrame stR csE))
            (fun _ h => hRdMono hPSR.2 (CaCtxState.Extends.refl csE) h)
            (by framecalc using s3 : (CaReadPre L stE csE sNum sNumE (SFrame stE csE) ⋆ _) mR)
          framecalc using s4
        wp_unfold; refine wp_call_spec hArbAbs ?_; dsimp only [vals, Arg.val]
        refine ⟨stR, vB.2, _, hPSR.1, by framecalc using hmR1, fun rcI stI2 vI mI2 hrcI hPSI => ?_⟩
        dsimp only; refine ⟨fun h1I hContI hmI2 => ?_, fun h0I hmI2 => ?_⟩
        · subst h1I; fbranch hbadI _hokI; · exact absurd hbadI (by decide)
          have hStep0I2 := CaStep.trans hStep0R (CaStep.of_pool hPSI har1)
          have hmI2Ctx : (CaCtxFullAt L ctx stI2 ar1 csE ⋆ AcbSlot sb ⋆ ArbAt stI2 arP vR ⋆
              ArbAt stI2 aiP vI ⋆ ArbAt stI2 oneB (.ball (RatBall.point 1)) ⋆
              CaReadPre L stI2 csE sNum sNumE (SFrame stI2 csE)) mI2 := by
            have s1 :=
              sep_mono (P' := Fp1 stI2) (fun _ h => hMoP1 stR stI2 _ hPSI.2 h)
                (by framecalc using hmI2 : (Fp1 stR ⋆ _) mI2)
            have s2 := hReP1 stI2 _ mI2 (by framecalc using s1)
            have s3a :=
              sep_mono (P' := ArbSlot sb) (fun _ h => hArbToSlot h)
                (by framecalc using s2 : (ArbAt stR sb vB.1 ⋆ _) mI2)
            have s3b :=
              sep_mono (P' := ArbSlot (sb + 40#64)) (fun _ h => hArbToSlot h)
                (by framecalc using s3a : (ArbAt stI2 (sb + 40#64) vB.2 ⋆ _) mI2)
            have s4 :=
              sep_mono (P' := ArbAt stI2 arP vR) (fun _ h => ArbAt.mono hPSI.2 h)
                (by framecalc using s3b : (ArbAt stR arP vR ⋆ _) mI2)
            have s5 :=
              sep_mono (P' := ArbAt stI2 oneB (.ball (RatBall.point 1)))
                (fun _ h => ArbAt.mono hPSI.2 h)
                  (by framecalc using s4 : (ArbAt stR oneB (.ball (RatBall.point 1)) ⋆ _) mI2)
            have s6 := sep_mono (P' := CaReadPre L stI2 csE sNum sNumE (SFrame stI2 csE))
              (fun _ h => hRdMono hPSI.2 (CaCtxState.Extends.refl csE) h)
              (by framecalc using s5 : (CaReadPre L stR csE sNum sNumE (SFrame stR csE) ⋆ _) mI2)
            obtain ⟨mS0, mO0, hu0, hd0, hS0, hO0⟩ := sep_iff.mp
              (by framecalc using s6 : ((ArbSlot sb ⋆ ArbSlot (sb + 40#64)) ⋆ _) mI2)
            have s7 : (AcbSlot sb ⋆ _) mI2 := sep_iff.mpr ⟨mS0, mO0, hu0, hd0, hS0, hO0⟩
            framecalc using s7
          refine wp_join0 (fun mN => ∃ stN, CaStep st stN ar ar1 cs csE ∧ stI2.Extends stN ∧
              (MemP (2 * pr, stN, csE) ⋆ emp) mN)
            (fun _ mN ⟨stN, hStepN, hstN, hmN⟩ => by
              simp only [Blocks.get]; wp_unfold
              rw [show BitVec.ofNat 64 pr <<< 1 = BitVec.ofNat 64 (2 * pr) by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : pr < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 2 * pr < 2 ^ 64), Nat.shiftLeft_eq]; omega]
              exact ihP (2 * pr, stN, csE) mN (by omega)
                ⟨by omega, by
                    omega, hStepN, hcsIE,
                      PoolState.Extends.trans
                        (PoolState.Extends.trans hstIE (PoolState.Extends.trans hPSR.2 hPSI.2))
                          hstN⟩ hmN)
            (fun Jnxt hJnxt => ?_)
          wp_unfold
          obtain ⟨Fa1, hSpA1, hMoA1, hReA1⟩ :=
            caCtxFullAt_split_arb
              (by framecalc using hmI2Ctx : (CaCtxFullAt L ctx stI2 ar1 csE ⋆ _) mI2)
          refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hmI2Ctx), ?_⟩
          refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
          refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stI2, vR, .ball (RatBall.point 1), _, hStep0I2.1,
            by framecalc using hSpA1, fun rcL1 stL1 mL1 hrcL1 hPSL1 _ hmL1 => ?_⟩
          dsimp only; wp_unfold
          have hStep0L1 := CaStep.trans hStep0I2 (CaStep.of_pool hPSL1 har1)
          have hmL1Ctx : (CaCtxFullAt L ctx stL1 ar1 csE ⋆ AcbSlot sb ⋆ ArbAt stL1 arP vR ⋆
              ArbAt stL1 aiP vI ⋆ ArbAt stL1 oneB (.ball (RatBall.point 1)) ⋆
              CaReadPre L stL1 csE sNum sNumE (SFrame stL1 csE)) mL1 := by
            have s1 :=
              sep_mono (P' := Fa1 stL1) (fun _ h => hMoA1 stI2 stL1 _ hPSL1.2 h)
                (by framecalc using hmL1 : (Fa1 stI2 ⋆ _) mL1)
            have s2 := hReA1 stL1 _ mL1 (by framecalc using s1)
            have s3 :=
              sep_mono (P' := ArbAt stL1 aiP vI) (fun _ h => ArbAt.mono hPSL1.2 h)
                (by framecalc using s2 : (ArbAt stI2 aiP vI ⋆ _) mL1)
            have s4 := sep_mono (P' := CaReadPre L stL1 csE sNum sNumE (SFrame stL1 csE))
              (fun _ h => hRdMono hPSL1.2 (CaCtxState.Extends.refl csE) h)
              (by framecalc using s3 : (CaReadPre L stI2 csE sNum sNumE (SFrame stI2 csE) ⋆ _) mL1)
            framecalc using s4
          fbranch hL1Nz hL1Z
          · obtain ⟨Fa2, hSpA2, hMoA2, hReA2⟩ :=
              caCtxFullAt_split_arb
                (by framecalc using hmL1Ctx : (CaCtxFullAt L ctx stL1 ar1 csE ⋆ _) mL1)
            refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hmL1Ctx), ?_⟩
            refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
            refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stL1, vI, .ball (RatBall.point 1), _, hPSL1.1,
              by framecalc using hSpA2, fun rcL2 stL2 mL2 hrcL2 hPSL2 hLt2 hmL2 => ?_⟩
            dsimp only; wp_unfold
            have hStep0L2 := CaStep.trans hStep0L1 (CaStep.of_pool hPSL2 har1)
            have hmL2Ctx : (CaCtxFullAt L ctx stL2 ar1 csE ⋆ AcbSlot sb ⋆ ArbAt stL1 arP vR ⋆
                ArbAt stL2 aiP vI ⋆ ArbAt stL2 oneB (.ball (RatBall.point 1)) ⋆
                CaReadPre L stL2 csE sNum sNumE (SFrame stL2 csE)) mL2 := by
              have s1 :=
                sep_mono (P' := Fa2 stL2) (fun _ h => hMoA2 stL1 stL2 _ hPSL2.2 h)
                  (by framecalc using hmL2 : (Fa2 stL1 ⋆ _) mL2)
              have s2 := hReA2 stL2 _ mL2 (by framecalc using s1)
              have s3 := sep_mono (P' := CaReadPre L stL2 csE sNum sNumE (SFrame stL2 csE))
                (fun _ h => hRdMono hPSL2.2 (CaCtxState.Extends.refl csE) h)
                (by framecalc using s2 :
                  (CaReadPre L stL1 csE sNum sNumE (SFrame stL1 csE) ⋆ _) mL2)
              framecalc using s3
            fbranch hL2Nz hL2Z
            · have hrc2Eq1 : rcL2 = 1#64 := by
                rcases hrcL2 with rfl | rfl; exact absurd rfl hL2Nz; rfl
              have hStrip := sep_mono (P' := SFrame stL2 csE) (fun _ h => h.2)
                (by framecalc using hmL2Ctx :
                  (CaReadPre L stL2 csE sNum sNumE (SFrame stL2 csE) ⋆ _) mL2)
              refine hRet1S stL2 csE _ mL2 hStep0L2 (fun hLN => ?_)
                (by framecalc using hStrip)
              have hExpEq := hExpS1 hLN
              have hContS := hContE (evalMpolyC Nx env) (caDen_mono_ctx hcsIWf hcsIE hDenSN)
              have hContIm := hContI (evalMpolyC Nx env).2 hContS.2
              have hOneCont : (ArbVal.ball (RatBall.point 1)).contains (1 : CReal) :=
                CReal.ofRat_one ▸ ArbVal.contains_point 1
              have hImAbs : -(1 : CReal) < (evalMpolyC Nx env).2 ∧ (evalMpolyC Nx env).2 < 1 := by
                rcases CReal.le_total 0 (evalMpolyC Nx env).2 with hnn | hnp
                · have hHi := hLt2 hrc2Eq1 _ 1 (hContIm.1 hnn) hOneCont
                  exact ⟨⟨by grind, fun h => CReal.zero_lt_one.2 (by grind)⟩, hHi⟩
                · have hNeg := hLt2 hrc2Eq1 _ 1 (hContIm.2 hnp) hOneCont
                  exact ⟨⟨by grind, fun h => hNeg.2 (by grind)⟩,
                    ⟨by grind, fun h => CReal.zero_lt_one.2 (by grind)⟩⟩
              have hSZero : evalMpolyC Nx env = (0, 0) :=
                hT.caCheckLogLincomb_sound hExpEq hImAbs.1 hImAbs.2
              simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some]
              split
              · exact absurd ‹_› hDenNz
              · rw [hSZero, cComplex_cDiv_zero_left]
            · have s1 :=
                sep_mono (P' := ArbSlot arP) (fun _ h => hArbToSlot h)
                  (by framecalc using hmL2Ctx : (ArbAt stL1 arP vR ⋆ _) mL2)
              have s2 :=
                sep_mono (P' := ArbSlot aiP) (fun _ h => hArbToSlot h)
                  (by framecalc using s1 : (ArbAt stL2 aiP vI ⋆ _) mL2)
              exact hJnxt mL2
                ⟨stL2, hStep0L2, PoolState.Extends.trans hPSL1.2 hPSL2.2, by
                    dsimp only [MemP]; framecalc using s2⟩
          · have s1 :=
              sep_mono (P' := ArbSlot arP) (fun _ h => hArbToSlot h)
                (by framecalc using hmL1Ctx : (ArbAt stL1 arP vR ⋆ _) mL1)
            have s2 :=
              sep_mono (P' := ArbSlot aiP) (fun _ h => hArbToSlot h)
                (by framecalc using s1 : (ArbAt stL1 aiP vI ⋆ _) mL1)
            exact hJnxt mL1 ⟨stL1, hStep0L1, hPSL1.2, by dsimp only [MemP]; framecalc using s2⟩
        · subst h0I; fbranch _hokI hbadI
          · wp_unfold
            have s1 :=
              sep_mono (P' := Fp1 stI2) (fun _ h => hMoP1 stR stI2 _ hPSI.2 h)
                (by framecalc using hmI2 : (Fp1 stR ⋆ _) mI2)
            have s2 := hReP1 stI2 _ mI2 (by framecalc using s1)
            have s3 := sep_mono (P' := CaReadPre L stI2 csE sNum sNumE (SFrame stI2 csE))
              (fun _ h => hRdMono hPSI.2 (CaCtxState.Extends.refl csE) h)
              (by framecalc using s2 : (CaReadPre L stR csE sNum sNumE (SFrame stR csE) ⋆ _) mI2)
            exact hFailP stI2 csE _ mI2 (CaStep.trans hStep0R (CaStep.of_pool hPSI har1))
              (by framecalc using s3)
          · exact absurd rfl hbadI
      · subst h0R; fbranch _hokR hbadR
        · wp_unfold
          have s1 :=
            sep_mono (P' := Fp1 stR) (fun _ h => hMoP1 stE stR _ hPSR.2 h)
              (by framecalc using hmR : (Fp1 stE ⋆ _) mR)
          have s2 := hReP1 stR _ mR (by framecalc using s1)
          have s3 := sep_mono (P' := CaReadPre L stR csE sNum sNumE (SFrame stR csE))
            (fun _ h => hRdMono hPSR.2 (CaCtxState.Extends.refl csE) h)
            (by framecalc using s2 : (CaReadPre L stE csE sNum sNumE (SFrame stE csE) ⋆ _) mR)
          exact hFailP stR csE _ mR (CaStep.trans hStep0E (CaStep.of_pool hPSR har1))
            (by framecalc using s3)
        · exact absurd rfl hbadR
    · subst h0E; fbranch _hokE hbadE
      · wp_unfold
        have s1 := sep_mono (P' := CaReadPre L stE csE sNum sNumE (SFrame stE csE))
          (fun _ h => hRdMono hStepE1.2.1 hStepE1.2.2.2.2.1 h)
          (by framecalc using hmE1 : (CaReadPre L stP csP sNum sNumE (SFrame stP csP) ⋆ _) mE1)
        exact hFailP stE csE _ mE1 (CaStep.trans hStepP hStepE1) (by framecalc using s1)
      · exact absurd rfl hbadE
  · exact hFailP stP csP _ mlP hStepP (by framecalc using hmlP)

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
      caFullAt_to_caReads (R := emp) (by framecalc using hArgFull)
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
  obtain ⟨hq1, hq2, hq3, hUQ⟩ := caQqbarCtxPtrs_unpack (by framecalc using hU :
    (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
      _) m)
  refine ⟨by unfold CaCtxNoAr; framecalc using hUQ, fun ar' R' m' hm' => ?_⟩
  unfold CaCtxNoAr at hm'
  have hq := caQqbarCtxPtrs_pack hq1 hq2 hq3 (by framecalc using hm' :
    (cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
     cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
     cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
     cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
     BiPool.At L.poolPtr st ⋆ FlintArenaAt L.arenaPtr ar' ⋆ region L.scrPtr L.scrCap ⋆ _) m')
  exact caCtxFullAt_pack hwf (by framecalc using hq)

set_option maxHeartbeats 400000 in
abbrev caLogCandArbCertExpr
    (ctx zPtr sNum sb arP aiP oneB arenaPtr poolPtr : BitVec 64) (nv : Nat) :
    Expr Val Cont [i64] :=
  (.call (as := [i64]) (bs := []) "ca_init" (Arg.var sNum, ()) fun _ =>
   .load i64 (Arg.var zPtr) fun ld10 =>
   .store (t := i64) (Arg.var ld10) (Arg.var sNum)
   (.let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 64, ()) } fun p48 =>
    .load i64 (Arg.var p48.1) fun ld11 =>
    .let_ { code := .add i64, args := (Arg.var sNum, Arg.imm 64, ()) } fun p49 =>
    .store (t := i64) (Arg.var ld11) (Arg.var p49.1)
    (.let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 72, ()) } fun p50 =>
     .load i64 (Arg.var p50.1) fun ld12 =>
     .let_ { code := .add i64, args := (Arg.var sNum, Arg.imm 72, ()) } fun p51 =>
     .store (t := i64) (Arg.var ld12) (Arg.var p51.1)
     (.let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 80, ()) } fun p52 =>
      .load i64 (Arg.var p52.1) fun ld13 =>
      .let_ { code := .add i64, args := (Arg.var sNum, Arg.imm 80, ()) } fun p53 =>
      .store (t := i64) (Arg.var ld13) (Arg.var p53.1)
      (.let_ { code := .add i64, args := (Arg.var zPtr, Arg.imm 88, ()) } fun p54 =>
       .load i64 (Arg.var p54.1) fun ld14 =>
       .let_ { code := .add i64, args := (Arg.var sNum, Arg.imm 88, ()) } fun p55 =>
       .store (t := i64) (Arg.var ld14) (Arg.var p55.1)
       (.let_ { code := .add i64, args := (Arg.var sNum, Arg.imm 96, ()) } fun p56 =>
        .store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var p56.1)
        (.let_ { code := .add i64, args := (Arg.var sNum, Arg.imm 136, ()) } fun p57 =>
         .store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var p57.1)
         (.let_ { code := .add i64, args := (Arg.var sNum, Arg.imm 104, ()) } fun p58 =>
          .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_one"
            (Arg.var arenaPtr, Arg.var p58.1, ()) fun p59 =>
          .let_
            { code := .cmp .eq i64 .bool rfl, args := (Arg.var p59.1, Arg.imm 0, ()) }
              fun p60 =>
          .jnz (Arg.var p60.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64]) (bs := []) "arb_one" (Arg.var oneB, ()) fun _ =>
             .group (sig := [[i64]]) (fun Js => Blocks.cons (fun p62 =>
               .let_
                 { code := .cmp .ule i64 .bool rfl, args := (Arg.var p62.1, Arg.imm 512, ()) }
                   fun p63 =>
               .jnz (Arg.var p63.1)
                 (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
                    (Arg.var ctx, Arg.var sb, Arg.var sNum, Arg.var p62.1, ()) fun p64 =>
                  .let_
                    { code := .cmp .eq i64 .bool rfl, args := (Arg.var p64.1, Arg.imm 0, ()) }
                      fun p65 =>
                  .jnz (Arg.var p65.1) (.ret (Arg.imm 0, ()))
                    (.call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs"
                       (Arg.var poolPtr, Arg.var arP, Arg.var sb, ()) fun p66 =>
                     .let_
                       { code := .cmp .eq i64 .bool rfl, args :=
                         (Arg.var p66.1, Arg.imm 0, ()) } fun p67 =>
                     .jnz (Arg.var p67.1) (.ret (Arg.imm 0, ()))
                       (.let_
                         { code := .add i64, args := (Arg.var sb, Arg.imm 40, ()) } fun p68 =>
                        .call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs"
                          (Arg.var poolPtr, Arg.var aiP, Arg.var p68.1, ()) fun p69 =>
                        .let_
                          { code := .cmp .eq i64 .bool rfl, args :=
                            (Arg.var p69.1, Arg.imm 0, ()) } fun p70 =>
                        .jnz (Arg.var p70.1) (.ret (Arg.imm 0, ()))
                          (.group (sig := [[]]) (fun _Js1 => Blocks.cons (fun _ =>
                             .let_
                               { code := .shl i64, args := (Arg.var p62.1, Arg.imm 1, ()) }
                                 fun p =>
                             .jump Js.1 (Arg.var p.1, ())) Blocks.nil)
                           fun Jnxt =>
                           .let_
                             { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) }
                               fun p71 =>
                           .load i64 (Arg.var p71.1) fun ld =>
                           .call (as := [i64, i64, i64]) (bs := [i64]) "arb_lt"
                             (Arg.var ld, Arg.var arP, Arg.var oneB, ()) fun p72 =>
                           .let_
                             { code := .cmp .ne i64 .bool rfl, args :=
                               (Arg.var p72.1, Arg.imm 0, ()) } fun p73 =>
                           .jnz (Arg.var p73.1)
                             (.let_
                               { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) }
                                 fun p =>
                              .load i64 (Arg.var p.1) fun ld =>
                              .call (as := [i64, i64, i64]) (bs := [i64]) "arb_lt"
                                (Arg.var ld, Arg.var aiP, Arg.var oneB, ()) fun p =>
                              .let_
                                { code := .cmp .ne i64 .bool rfl, args :=
                                  (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                              .jnz (Arg.var p.1) (.ret (Arg.imm 1, ())) (.jump Jnxt.1 ()))
                             (.jump Jnxt.1 ())))))
                 (.ret (Arg.imm 0, ()))) Blocks.nil)
             fun Js => .jump Js.1 (Arg.imm 96, ()))))))))))

theorem caLogCand_arb_cert (Γ : Env) (hT : CaTransLaws)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hArbOne : Γ.Has "arb_one" arbOneSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hArbAbs : Γ.Has "arb_abs" arbAbsSpec)
    (hArbLt : Γ.Has "arb_lt" arbLtSpec)
    {L : CaCtxLayout} {ctx zPtr sNum sb arP aiP oneB : BitVec 64}
    {st stI : PoolState} {ar arE : ArenaState} {cs csI : CaCtxState}
    {fi : Nat} {Nx Dx : FmpzMpoly} {es : List Nat} {ideal : List FmpzMpoly}
    {isVieta : Bool} {sc : Int} {vp : FmpzPoly}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mE : Mem 64}
    (hStepE : CaStep st stI ar arE cs csI)
    (hGetF : cs.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hGetFI : csI.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hnvN : Nx.nvars = es.length) (hnvLt : Nx.nvars < 2 ^ 24)
    (hCanN : mpolyIsCanonical Nx) (hU32N : mpolyExpsU32 Nx.terms)
    (hesLt : ∀ i ∈ es, i < cs.exts.length)
    (hDenNz :
      evalMpolyC Dx ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env ≠ (0, 0))
    (hExpS1 : cs.LogNonzero →
      caComplexExp (evalMpolyC Nx ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env) =
        (1, 0))
    (hmE : (CaCtxFullAt L ctx stI arE csI ⋆ region sNum 144 ⋆ region sb 80 ⋆
            region arP 40 ⋆ region aiP 40 ⋆ region oneB 40 ⋆
            CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R ⋆ PExtra) mE)
    (hRet0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (0#64, ()) m')
    (hRet1 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (cs.LogNonzero → caDen cs.toRef (.mpolyQ fi Nx Dx) = some (0, 0)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaReadPre L st' cs' zPtr (.mpolyQ fi Nx Dx) R) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (caLogCandArbCertExpr ctx zPtr sNum sb arP aiP oneB L.arenaPtr L.poolPtr
      Nx.nvars) mE := by
  dsimp only [caLogCandArbCertExpr]
  have hcsIWf : csI.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hmE : (CaCtxFullAt L ctx stI arE csI ⋆ _) mE)).1
  let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨stI, _, hStepE.1, by unfold CaHdrSlot; framecalc using hmE, fun mIn hmIn => ?_⟩
  dsimp only; wp_unfold
  have hRdIn : CaReads stI mIn zPtr (.mpolyQ fi Nx Dx) := by
    obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp
      (by framecalc using hmIn :
        ((CaCtxFullAt L ctx stI arE csI ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) ⋆ _) mIn)
    exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
  obtain ⟨mSubIn, hSubIn, cPtrIn, ePtrIn, hsIn, cTailIn, _, _, _, _, _, _, _, hCellsIn⟩ :=
    hRdIn.2.2.2.2.1
  let allocIn := hsIn.length + cTailIn.length
  have hldCIn : loadVal mIn i64 (zPtr + 64#64) = some cPtrIn :=
    loadVal_of_memSub hSubIn
      (loadVal_cell64 (by framecalc using hCellsIn : (cell64 (zPtr + 64#64) cPtrIn ⋆ _) mSubIn))
  have hldEIn : loadVal mIn i64 (zPtr + 72#64) = some ePtrIn := by
    have h :=
      loadVal_of_memSub hSubIn
        (loadVal_cell64
          (by framecalc using hCellsIn : (cell64 (zPtr + 64#64 + 8#64) ePtrIn ⋆ _) mSubIn))
    rwa [show zPtr + 64#64 + 8#64 = zPtr + 72#64 by rw [BitVec.add_assoc]; rfl] at h
  have hldAIn : loadVal mIn i64 (zPtr + 88#64) = some (BitVec.ofNat 64 allocIn) := by
    have h :=
      loadVal_of_memSub hSubIn
        (loadVal_cell64
          (by framecalc using hCellsIn :
            (cell64 (zPtr + 64#64 + 24#64) (BitVec.ofNat 64 allocIn) ⋆ _) mSubIn))
    rwa [show zPtr + 64#64 + 24#64 = zPtr + 88#64 by rw [BitVec.add_assoc]; rfl] at h
  -- Unpack `FlintArenaAt` once so `KeepZ` stays invariant across all 7 stores AND `fmpz_mpoly_one`!
  let CtxNoAr : Mem 64 → Prop := CaCtxNoAr L ctx stI csI
  obtain ⟨hUInQ, hRepackAr⟩ :=
    caCtxFullAt_split_noAr (by framecalc using hmIn : (CaCtxFullAt L ctx stI arE csI ⋆ _) mIn)
  have hKeep0 : (FlintArenaAt L.arenaPtr arE ⋆
      CaLogKeepZ
        (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
          Nx.terms.length allocIn ⋆
      CaInitAt stI sNum ⋆ region sb 80 ⋆ region arP 40 ⋆ region aiP 40 ⋆ region oneB 40 ⋆
        PExtra) mIn := by
    obtain ⟨mKZ, mRest, hu, hd, hKZ, hRest⟩ := sep_iff.mp
      (by dsimp only [CtxNoAr]; framecalc using hUInQ :
        ((CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) ⋆
        (FlintArenaAt L.arenaPtr arE ⋆ CaInitAt stI sNum ⋆ region sb 80 ⋆ region arP 40 ⋆
         region aiP 40 ⋆ region oneB 40 ⋆ PExtra)) mIn)
    have hSubKZ : memSub mKZ mIn := by rw [← hu]; exact memSub_union_left hd
    have hRdKZ : CaReads stI mKZ zPtr (.mpolyQ fi Nx Dx) :=
      caReads_of_argArray (by dsimp only [CtxNoAr, CaCtxNoAr] at hKZ; framecalc using hKZ)
    obtain ⟨mS, hS, cP', eP', hs', cT', _, _, _, _, _, _, _, hC'⟩ := hRdKZ.2.2.2.2.1
    have hC_KZ : loadVal mKZ i64 (zPtr + 64#64) = some cPtrIn := by
      have hv :=
        loadVal_of_memSub hS
          (loadVal_cell64 (by framecalc using hC' : (cell64 (zPtr + 64#64) cP' ⋆ _) mS))
      rw [Option.some.inj ((loadVal_of_memSub hSubKZ hv).symm.trans hldCIn)] at hv; exact hv
    have hE_KZ : loadVal mKZ i64 (zPtr + 72#64) = some ePtrIn := by
      have hv :=
        loadVal_of_memSub hS
          (loadVal_cell64 (by framecalc using hC' : (cell64 (zPtr + 64#64 + 8#64) eP' ⋆ _) mS))
      rw [show zPtr + 64#64 + 8#64 = zPtr + 72#64 by rw [BitVec.add_assoc]; rfl] at hv
      rw [Option.some.inj ((loadVal_of_memSub hSubKZ hv).symm.trans hldEIn)] at hv; exact hv
    have hL_KZ : loadVal mKZ i64 (zPtr + 80#64) = some (BitVec.ofNat 64 Nx.terms.length) := by
      have hv :=
        loadVal_of_memSub hS
          (loadVal_cell64
            (by framecalc using hC' :
              (cell64 (zPtr + 64#64 + 16#64) (BitVec.ofNat 64 Nx.terms.length) ⋆ _) mS))
      rwa [show zPtr + 64#64 + 16#64 = zPtr + 80#64 by rw [BitVec.add_assoc]; rfl] at hv
    have hA_KZ : loadVal mKZ i64 (zPtr + 88#64) = some (BitVec.ofNat 64 allocIn) := by
      have hv :=
        loadVal_of_memSub hS
          (loadVal_cell64
            (by framecalc using hC' :
              (cell64 (zPtr + 64#64 + 24#64) (BitVec.ofNat 64 (hs'.length + cT'.length)) ⋆ _) mS))
      rw [show zPtr + 64#64 + 24#64 = zPtr + 88#64 by rw [BitVec.add_assoc]; rfl] at hv
      rw [Option.some.inj ((loadVal_of_memSub hSubKZ hv).symm.trans hldAIn)] at hv; exact hv
    have hKZ' : CaLogKeepZ
      (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
        Nx.terms.length allocIn mKZ :=
      ⟨hKZ, hRdKZ.1, hC_KZ, hE_KZ, hL_KZ, hA_KZ⟩
    have ht :
      (CaLogKeepZ
        (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
          Nx.terms.length allocIn ⋆
        (FlintArenaAt L.arenaPtr arE ⋆ CaInitAt stI sNum ⋆ region sb 80 ⋆
        region arP 40 ⋆ region aiP 40 ⋆ region oneB 40 ⋆ PExtra)) mIn :=
      sep_iff.mpr ⟨mKZ, mRest, hu, hd, hKZ', hRest⟩
    framecalc using ht
  have hLdK : ∀ {m0 : Mem 64} {F0 : Mem 64 → Prop},
      (CaLogKeepZ
        (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
          Nx.terms.length allocIn ⋆ F0) m0 →
      loadVal m0 i64 zPtr = some (BitVec.ofNat 64 fi) ∧
      loadVal m0 i64 (zPtr + 64#64) = some cPtrIn ∧
      loadVal m0 i64 (zPtr + 72#64) = some ePtrIn ∧
      loadVal m0 i64 (zPtr + 80#64) = some (BitVec.ofNat 64 Nx.terms.length) ∧
      loadVal m0 i64 (zPtr + 88#64) = some (BitVec.ofNat 64 allocIn) := fun h => by
    obtain ⟨_, _, rfl, hd, ⟨_, h1, h2, h3, h4, h5⟩, _⟩ := sep_iff.mp h
    exact ⟨loadVal_of_memSub (memSub_union_left hd) h1, loadVal_of_memSub (memSub_union_left hd) h2,
      loadVal_of_memSub (memSub_union_left hd) h3, loadVal_of_memSub (memSub_union_left hd) h4,
      loadVal_of_memSub (memSub_union_left hd) h5⟩
  unfold CaInitAt at hKeep0
  -- 7 shallow stores into `sNum`
  refine ⟨BitVec.ofNat 64 fi, (hLdK (by framecalc using hKeep0)).1, ?_⟩
  obtain ⟨hs1, hm1⟩ :=
    store_cell64 (BitVec.ofNat 64 fi) (by framecalc using hKeep0 : (cell64 sNum 0#64 ⋆ _) mIn)
  refine ⟨hs1, ?_⟩; generalize storeMem mIn i64 sNum (BitVec.ofNat 64 fi) = ms1 at hm1 ⊢
  refine ⟨cPtrIn, (hLdK (by framecalc using hm1)).2.1, ?_⟩
  obtain ⟨hs2, hm2⟩ :=
    store_cell64 cPtrIn (by framecalc using hm1 : (cell64 (sNum + 64#64) 0#64 ⋆ _) ms1)
  refine ⟨hs2, ?_⟩; generalize storeMem ms1 i64 (sNum + 64#64) cPtrIn = ms2 at hm2 ⊢
  refine ⟨ePtrIn, (hLdK (by framecalc using hm2)).2.2.1, ?_⟩
  obtain ⟨hs3, hm3⟩ :=
    store_cell64 ePtrIn (by framecalc using hm2 : (cell64 (sNum + 72#64) 0#64 ⋆ _) ms2)
  refine ⟨hs3, ?_⟩; generalize storeMem ms2 i64 (sNum + 72#64) ePtrIn = ms3 at hm3 ⊢
  refine ⟨BitVec.ofNat 64 Nx.terms.length, (hLdK (by framecalc using hm3)).2.2.2.1, ?_⟩
  obtain ⟨hs4, hm4⟩ :=
    store_cell64 (BitVec.ofNat 64 Nx.terms.length)
      (by framecalc using hm3 : (cell64 (sNum + 80#64) 0#64 ⋆ _) ms3)
  refine ⟨hs4, ?_⟩
  generalize storeMem ms3 i64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) = ms4 at hm4 ⊢
  refine ⟨BitVec.ofNat 64 allocIn, (hLdK (by framecalc using hm4)).2.2.2.2, ?_⟩
  obtain ⟨hs5, hm5⟩ :=
    store_cell64 (BitVec.ofNat 64 allocIn)
      (by framecalc using hm4 : (cell64 (sNum + 88#64) 0#64 ⋆ _) ms4)
  refine ⟨hs5, ?_⟩
  generalize storeMem ms4 i64 (sNum + 88#64) (BitVec.ofNat 64 allocIn) = ms5 at hm5 ⊢
  obtain ⟨hs6, hm6⟩ :=
    store_cell64 (BitVec.ofNat 64 Nx.nvars)
      (by framecalc using hm5 : (cell64 (sNum + 96#64) 0#64 ⋆ _) ms5)
  refine ⟨hs6, ?_⟩
  generalize storeMem ms5 i64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) = ms6 at hm6 ⊢
  obtain ⟨hs7, hm7⟩ :=
    store_cell64 (BitVec.ofNat 64 Nx.nvars)
      (by framecalc using hm6 : (cell64 (sNum + 136#64) 0#64 ⋆ _) ms6)
  refine ⟨hs7, ?_⟩
  generalize storeMem ms6 i64 (sNum + 136#64) (BitVec.ofNat 64 Nx.nvars) = ms7 at hm7 ⊢
  -- `fmpz_mpoly_one(arena, sNum + 104)`
  obtain ⟨mL0, mOD0, huD0, hdD0, hL0, hOD0⟩ := sep_iff.mp
    (by framecalc using hm7 : ((FlintArenaAt L.arenaPtr arE ⋆
      (cell64 (sNum + 104#64) 0#64 ⋆ cell64 (sNum + 112#64) 0#64 ⋆
       cell64 (sNum + 120#64) 0#64 ⋆ cell64 (sNum + 128#64) 0#64 ⋆
       cell64 (sNum + 136#64) (BitVec.ofNat 64 Nx.nvars))) ⋆ _) ms7)
  obtain ⟨mAr0, mDen0, huA0, hdA0, hAr0, hDen0⟩ := sep_iff.mp hL0
  have hDen0' : (fun m0 => ∃ c e : BitVec 64,
      (cell64 (sNum + 104#64) c ⋆ cell64 (sNum + 104#64 + 8#64) e ⋆
        cell64 (sNum + 104#64 + 16#64) 0#64 ⋆
       cell64 (sNum + 104#64 + 24#64) 0#64 ⋆
         cell64 (sNum + 104#64 + 32#64) (BitVec.ofNat 64 Nx.nvars)) m0) mDen0 :=
    ⟨0#64, 0#64, by
      simpa only [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide,
        show (104#64 : BitVec 64) + 16#64 = 120#64 by decide,
                                                        show (104#64 : BitVec 64) + 24#64 =
                                                          128#64 by decide,
        show (104#64 : BitVec 64) + 32#64 = 136#64 by decide] using hDen0⟩
  have hMpPre : ((FlintArenaAt L.arenaPtr arE ⋆ fun m0 => ∃ c e : BitVec 64,
      (cell64 (sNum + 104#64) c ⋆ cell64 (sNum + 104#64 + 8#64) e ⋆
        cell64 (sNum + 104#64 + 16#64) 0#64 ⋆
       cell64 (sNum + 104#64 + 24#64) 0#64 ⋆
         cell64 (sNum + 104#64 + 32#64) (BitVec.ofNat 64 Nx.nvars)) m0) ⋆ _) ms7 :=
    sep_iff.mpr ⟨mL0, mOD0, huD0, hdD0, sep_iff.mpr ⟨mAr0, mDen0, huA0, hdA0, hAr0, hDen0'⟩, hOD0⟩
  refine wp_call_spec hMpOne ?_; dsimp only [vals, Arg.val]
  refine ⟨stI, arE, Nx.nvars, _, hStepE.1, hStepE.2.2.1, hnvLt, hMpPre,
    fun rc1 ar1 m1 hrc1 har1 hExt1 => ?_⟩
  dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hLd1 := hLdK (by framecalc using hm1 :
      (CaLogKeepZ
        (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
          Nx.terms.length allocIn ⋆ _) m1)
    have hm1U := sep_mono (P' := CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R)
      (fun _ h => h.1) (by framecalc using hm1 :
        (CaLogKeepZ
          (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
            Nx.terms.length allocIn ⋆ _) m1)
    have hm1Ctx := hRepackAr ar1 _ m1 (by dsimp only [CtxNoAr] at hm1U; framecalc using hm1U)
    have hStep1 := CaStep.trans hStepE (CaStep.of_arena hStepE.1 har1 hExt1)
    have hm1Sl : (CaCtxFullAt L ctx stI ar1 csI ⋆ AcbSlot sb ⋆ ArbSlot arP ⋆ ArbSlot aiP ⋆
        ArbSlot oneB ⋆ cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
        BigRat.AtRat stI (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
        cell64 (sNum + 64#64) cPtrIn ⋆ cell64 (sNum + 72#64) ePtrIn ⋆
        cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
        cell64 (sNum + 88#64) (BitVec.ofNat 64 allocIn) ⋆
        cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
        FmpzMpolyAt stI (sNum + 104#64) ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩ ⋆
        CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R ⋆ PExtra) m1 := by
      have s1 :=
        sep_mono (P' := AcbSlot sb) (fun _ h => caTail_region80_to_acbSlot h)
          (by framecalc using hm1Ctx : (region sb 80 ⋆ _) m1)
      have s2 :=
        sep_mono (P' := ArbSlot arP) (fun _ h => caTail_region40_to_arbSlot h)
          (by framecalc using s1 : (region arP 40 ⋆ _) m1)
      have s3 :=
        sep_mono (P' := ArbSlot aiP) (fun _ h => caTail_region40_to_arbSlot h)
          (by framecalc using s2 : (region aiP 40 ⋆ _) m1)
      have s4 :=
        sep_mono (P' := ArbSlot oneB) (fun _ h => caTail_region40_to_arbSlot h)
          (by framecalc using s3 : (region oneB 40 ⋆ _) m1)
      framecalc using s4
    have hRdSN1 :=
      caLogCand_snum_readable (FOut := AcbSlot sb ⋆ ArbSlot arP ⋆ ArbSlot aiP ⋆ ArbSlot oneB)
      (F := PExtra) (by framecalc using hm1Sl) hCanN hLd1.2.1 hLd1.2.2.1 hLd1.2.2.2.2
    -- `arb_one(oneB)`
    refine wp_call_spec hArbOne ?_; dsimp only [vals, Arg.val]
    refine ⟨stI, _, hStepE.1, by framecalc using hRdSN1, fun m2 hm2 => ?_⟩
    dsimp only
    let sNumE : CaElemRef := .mpolyQ fi Nx ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩
    have hwfSN : CaElemWf csI sNumE := by
      refine
        ⟨es, ideal, isVieta, sc, vp, hGetFI, hnvN, hnvN, mpolyQIsCanonical_over_one hCanN, hU32N,
          ?_⟩
      intro t ht e he; simp at ht; subst ht; simp at he; rcases he with ⟨_, rfl⟩; decide
    have hDenSN : caDen csI.toRef sNumE = some (evalMpolyC Nx env) := by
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
      simp only [caDen, sNumE, hGetRef, hEnvEq]
      have hOneVal : evalMpolyC ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩ env = (1, 0) := by
        simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros]
        have h1 : CReal.ofRat ((1 : Int) : Rat) = 1 := CReal.ofRat_one
        rw [h1]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
      have h1Ne : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := fun h => by
        have hlt : (0 : CReal) < 1 := by
          have := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
          simpa only [CReal.ofRat_zero, CReal.ofRat_one] using this
        exact hlt.2 (congrArg Prod.fst h).symm
      rw [hOneVal]; split
      · rw [hEnvEq, hOneVal] at ‹_›; exact absurd ‹_› h1Ne
      · congr 1; rw [cComplex_cDiv_eq_iff h1Ne]
        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    let SFrame : PoolState → CaCtxState → Mem 64 → Prop := fun stP csP =>
      cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
      BigRat.AtRat stI (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
      cell64 (sNum + 64#64) cPtrIn ⋆ cell64 (sNum + 72#64) ePtrIn ⋆
      cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
      cell64 (sNum + 88#64) (BitVec.ofNat 64 allocIn) ⋆
      cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
      FmpzMpolyAt stI (sNum + 104#64) ⟨Nx.nvars, [⟨1, List.replicate Nx.nvars 0⟩]⟩ ⋆
      CaReadPre L stP csP zPtr (.mpolyQ fi Nx Dx) R ⋆ PExtra
    have hRdMono : ∀ {st1 st2 : PoolState} {cs1 cs2 : CaCtxState} {m0 : Mem 64},
        st1.Extends st2 → cs1.Extends cs2 →
        CaReadPre L st1 cs1 sNum sNumE (SFrame st1 cs1) m0 →
        CaReadPre L st2 cs2 sNum sNumE (SFrame st2 cs2) m0 := by
      rintro st1 st2 cs1 cs2 m0 hst12 hcs12 ⟨hRd, hSF⟩
      refine ⟨CaReadable.mono hst12 hcs12 hRd, ?_⟩
      dsimp only [SFrame] at hSF ⊢
      have h1 := sep_mono (P' := CaReadPre L st2 cs2 zPtr (.mpolyQ fi Nx Dx) R)
        (fun _ ⟨hr, hR0⟩ => ⟨CaReadable.mono hst12 hcs12 hr, hR0⟩)
        (by framecalc using hSF : (CaReadPre L st1 cs1 zPtr (.mpolyQ fi Nx Dx) R ⋆ _) m0)
      framecalc using h1
    have hFailP : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
        CaStep st stP ar ar1 cs csP →
        (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ CaReadPre L stP csP sNum sNumE (SFrame stP csP)) m' →
        Q (0#64, ()) m' := fun stP csP P' m' hStP hm' => by
      have h1 := sep_mono (P' := SFrame stP csP) (fun _ h => h.2)
        (by framecalc using hm' : (CaReadPre L stP csP sNum sNumE (SFrame stP csP) ⋆ _) m')
      dsimp only [SFrame] at h1
      exact hRet0 stP ar1 csP _ m' hStP (by framecalc using h1)
    have hRet1S : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
        CaStep st stP ar ar1 cs csP →
        (cs.LogNonzero → caDen cs.toRef (.mpolyQ fi Nx Dx) = some (0, 0)) →
        (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ SFrame stP csP) m' → Q (1#64, ()) m' :=
      fun stP csP P' m' hStP hZ hm' => by
        dsimp only [SFrame] at hm'
        exact hRet1 stP ar1 csP _ m' hStP hZ (by framecalc using hm')
    exact caLogCand_arb_loop Γ hT hEvalAcb hArbAbs hArbLt hStep1 har1 hcsIWf hGetF hwfSN hDenSN
      hDenNz hExpS1 hRdMono hFailP hRet1S (by dsimp only [SFrame]; framecalc using hm2)
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have hm1U := sep_mono (P' := CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R)
        (fun _ h => h.1) (by framecalc using hm1 :
          (CaLogKeepZ
            (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
              Nx.terms.length allocIn ⋆ _) m1)
      have hm1Ctx := hRepackAr ar1 _ m1 (by dsimp only [CtxNoAr] at hm1U; framecalc using hm1U)
      exact hRet0 stI ar1 csI _ m1 (CaStep.trans hStepE (CaStep.of_arena hStepE.1 har1 hExt1))
        (by framecalc using hm1Ctx)
    · exact absurd rfl hbad1


#assert_std3 caLogCand_scan_step
#assert_std3 caLogCand_arb_cert

end

end LeanQbe.T.Examples.Flint.Proofs
