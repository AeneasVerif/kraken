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
# FrameCalc WP Soundness Proofs for Calcium Decision Engine (`Flint/Proofs/CaDecideLog.lean`)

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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

public section

/-! ## 1. Shared Decision & Extension Helpers -/

private theorem arbAt_to_slotC {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (h : ArbAt st p v m) : ArbSlot p m := by
  rcases h with ⟨mv, rv, _, hm0⟩
  obtain ⟨m1, m2, rfl, hd, ⟨a, b, c, _, h1⟩, ⟨d, e, _, _, h2⟩⟩ := sep_iff.mp hm0
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨a, b, c, h1⟩, ⟨d, e, h2⟩⟩

theorem acbAt_to_slotC {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (h : AcbAt st p v m) : AcbSlot p m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, arbAt_to_slotC h1, arbAt_to_slotC h2⟩

theorem caExtArrayAt_split_elem {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ F) m := by
  have hsp : es = es.take i ++ (es[i]'hi) :: es.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  dsimp only [CaExtArrayAt] at h1
  exact ⟨_, fperm% (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩)⟩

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

private theorem bv64_ofNat_eq_zero_absurd {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64)
    (h0 : BitVec.ofNat 64 n = 0#64) : False := by
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
  omega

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
      fun _ hfi0 => (bv64_ofNat_eq_zero_absurd hpos (Nat.lt_trans hlt hfl) hfi0).elim,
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
      fun _ hfi0 => (bv64_ofNat_eq_zero_absurd hpos (Nat.lt_trans hlt hfl) hfi0).elim,
      fun h => absurd rfl h⟩
  | special tag =>
    dsimp only [CaReads] at hRd
    obtain ⟨fi, hfi⟩ := hRd.1
    obtain ⟨qn, _, hqn, _⟩ := hRd.2.2
    exact ⟨BitVec.ofNat 64 tag, fi, qn, hRd.2.1, hfi, hqn,
      fun hsp0 _ => (bv64_ofNat_eq_zero_absurd hx.1 hx.2 hsp0).elim, fun _ => ⟨tag, rfl⟩⟩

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
    {fs : List CaFieldEntry} {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  dsimp only [CaFieldArrayAt] at h1
  exact ⟨_, fperm% (sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩)⟩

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

private theorem caLogCand_mpoly_hdr_loads {st : PoolState} {zPtr cPtr ePtr : BitVec 64}
    {Nx : FmpzMpoly} {alloc : Nat} {mX m : Mem 64}
    (hRd : FmpzMpolyReads st mX (zPtr + 64#64) Nx) (hSub : memSub mX m)
    (hLdC : loadVal m i64 (zPtr + 64#64) = some cPtr)
    (hLdE : loadVal m i64 (zPtr + 72#64) = some ePtr)
    (hLdA : loadVal m i64 (zPtr + 88#64) = some (BitVec.ofNat 64 alloc)) :
    loadVal mX i64 (zPtr + 64#64) = some cPtr ∧
    loadVal mX i64 (zPtr + 64#64 + 8#64) = some ePtr ∧
    loadVal mX i64 (zPtr + 64#64 + 24#64) = some (BitVec.ofNat 64 alloc) := by
  obtain ⟨mS, hS, cP', eP', hs, cT, _, _, _, _, _, _, _, hC⟩ := hRd
  have hC0 : loadVal mX i64 (zPtr + 64#64) = some cPtr := by
    have hv :=
      loadVal_of_memSub hS (loadVal_cell64 (fperm% hC : (cell64 (zPtr + 64#64) cP' ⋆ _) mS))
    rw [Option.some.inj ((loadVal_of_memSub hSub hv).symm.trans hLdC)] at hv; exact hv
  have hE0 : loadVal mX i64 (zPtr + 64#64 + 8#64) = some ePtr := by
    have hv :=
      loadVal_of_memSub hS (loadVal_cell64 (fperm% hC : (cell64 (zPtr + 64#64 + 8#64) eP' ⋆ _) mS))
    have hvM := loadVal_of_memSub hSub hv
    rw [show zPtr + 64#64 + 8#64 = zPtr + 72#64 by rw [BitVec.add_assoc]; rfl] at hvM
    rw [Option.some.inj (hvM.symm.trans hLdE)] at hv; exact hv
  have hA0 : loadVal mX i64 (zPtr + 64#64 + 24#64) = some (BitVec.ofNat 64 alloc) := by
    have hv := loadVal_of_memSub hS (loadVal_cell64 (fperm% hC :
      (cell64 (zPtr + 64#64 + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) mS))
    have hvM := loadVal_of_memSub hSub hv
    rw [show zPtr + 64#64 + 24#64 = zPtr + 88#64 by rw [BitVec.add_assoc]; rfl] at hvM
    rw [Option.some.inj (hvM.symm.trans hLdA)] at hv; exact hv
  exact ⟨hC0, hE0, hA0⟩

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
    (by dsimp only [Rest]; fperm hm : ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆ Rest) m)
  have hRest' : (cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
      BigRat.AtRat st (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
      cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 72#64) ePtr ⋆
      cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
      cell64 (sNum + 88#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
      FmpzMpolyAt st (sNum + 104#64) P1 ⋆
      CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F) mRest := hRest
  obtain ⟨mSN, mZF, huSZ, hdSZ, hSN, hZF⟩ := sep_iff.mp
    (fperm% hRest' :
      ((cell64 sNum (BitVec.ofNat 64 fi) ⋆ cell64 (sNum + 8#64) 0#64 ⋆
        BigRat.AtRat st (sNum + 16#64) 0 ⋆ FmpqPolyEmptySlot (sNum + 32#64) ⋆
        cell64 (sNum + 64#64) cPtr ⋆ cell64 (sNum + 72#64) ePtr ⋆
        cell64 (sNum + 80#64) (BitVec.ofNat 64 Nx.terms.length) ⋆
        cell64 (sNum + 88#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (sNum + 96#64) (BitVec.ofNat 64 Nx.nvars) ⋆
        FmpzMpolyAt st (sNum + 104#64) P1) ⋆
       (CaReadPre L st cs zPtr (.mpolyQ fi Nx Dx) R ⋆ F)) mRest)
  obtain ⟨mZ, _, huZF, hdZF, ⟨hRdZ, _⟩, _⟩ := sep_iff.mp hZF
  have hldFi : loadVal mRest i64 sNum = some (BitVec.ofNat 64 fi) :=
    loadVal_cell64 (fperm% hRest')
  have hldSp : loadVal mRest i64 (sNum + 8#64) = some 0#64 :=
    loadVal_cell64 (fperm% hRest')
  have hldRat : ∃ qn qd, loadVal mRest i64 (sNum + 16#64) = some qn ∧
      loadVal mRest i64 (sNum + 24#64) = some qd := by
    obtain ⟨mRat, mOR, huR, hdR, ⟨qn, qd, hRC, _, _⟩, hOR⟩ := sep_iff.mp
      (fperm% hRest' : (BigRat.AtRat st (sNum + 16#64) 0 ⋆ _) mRest)
    have hF1 := sep_iff.mpr ⟨mRat, mOR, huR, hdR, hRC, hOR⟩
    refine ⟨qn, qd, loadVal_cell64 (fperm% hF1), ?_⟩
    have h2 := loadVal_cell64 (fperm% hF1 : (cell64 (sNum + 16#64 + 8#64) qd ⋆ _) mRest)
    rwa [show sNum + 16#64 + 8#64 = sNum + 24#64 by rw [BitVec.add_assoc]; rfl] at h2
  have hDenR : FmpzMpolyReads st mRest (sNum + 104#64) P1 := by
    obtain ⟨mP1, _, hu1, hd1, hP1, _⟩ := sep_iff.mp
      (fperm% hRest' : (FmpzMpolyAt st (sNum + 104#64) P1 ⋆ _) mRest)
    exact ⟨mP1, by rw [← hu1]; exact memSub_union_left hd1, hP1⟩
  obtain ⟨mNH, _, huNH, hdNH, hNH, _⟩ := sep_iff.mp
    (fperm% hSN :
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
      show (64#64 : BitVec 64) + 24#64 = 88#64 by decide,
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
      obtain ⟨hC0, hE0, hA0⟩ :=
        caLogCand_mpoly_hdr_loads hRd.2.2.2.2.1 hSubZ_m hLdC hLdE hLdA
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
        caCtxFullAt_unpack (fperm% hCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) mCtx)
      obtain ⟨hSubSnapCtx, hArgFull⟩ := caArgArrayAt_extract_snap haLt
        (fperm% hUnpCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
      have hArgEq : cs.args[aidx]'haLt = .mpolyQ fi Nx Dx :=
        Option.some.inj ((List.getElem?_eq_getElem haLt).symm.trans hArgGet)
      rw [hArgEq] at hArgFull
      have hArgRd : CaReads st (cs.argSnap aidx) (L.argsPtr + BitVec.ofNat 64 (144 * aidx))
        (.mpolyQ fi Nx Dx) :=
        caFullAt_to_caReads (R := emp) (fperm% hArgFull)
      rw [← hPtrEq] at hArgRd
      have hSubSnapM : memSub (cs.argSnap aidx) m :=
        memSub_trans hSubSnapCtx (by rw [← huCR]; exact memSub_union_left hdCR)
      obtain ⟨hC0, hE0, hA0⟩ :=
        caLogCand_mpoly_hdr_loads hArgRd.2.2.2.2.1 hSubSnapM hLdC hLdE hLdA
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
        caCtxFullAt_unpack (fperm% hCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) mCtx)
      obtain ⟨hSubSnapCtx, _⟩ := caArgArrayAt_extract_snap haLt
        (fperm% hUnpCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
      have hSubSnapM : memSub (cs.argSnap aidx) m :=
        memSub_trans hSubSnapCtx (by rw [← huCR]; exact memSub_union_left hdCR)
      have hSubSZ_m : memSub ((cs.argSnap aidx).union mZ) m := memSub_union_both hSubSnapM hSubZ_m
      obtain ⟨hC0, hE0, hA0⟩ := caLogCand_mpoly_hdr_loads hNumZ hSubSZ_m hLdC hLdE hLdA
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

private theorem caComplexPow_one_dc (z : CComplex) : caComplexPow z 1 = z := by
  simp only [caComplexPow]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

private theorem cMul_one_left_dc (z : CComplex) : CComplex.cMul (1, 0) z = z := by
  apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

private theorem cMul_comm_dc (a b : CComplex) : CComplex.cMul a b = CComplex.cMul b a := by
  apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

private theorem caExtTag_eq_one_dc {k : CaExtKind} (h : caExtTag k = 1#64) : k = .constPi := by
  cases k <;> (try rfl) <;> (dsimp only [caExtTag] at h; exact absurd h (by decide))

private theorem caExtTag_eq_four_or_two_dc {cs : CaCtxState} {e : CaExtEntry} {idx : Nat}
    (hwf : e.WfAt cs idx) (h : caExtTag e.kind = 4#64 ∨ caExtTag e.kind = 2#64) :
    e.kind = .constLog2 ∨ ∃ arg, e.kind = .logOf arg := by
  cases hK : e.kind with
  | constLog2 => exact Or.inl rfl
  | logOf arg => exact Or.inr ⟨arg, rfl⟩
  | atanOf _ => exfalso; have := hwf.2.2; rw [hK] at this; exact this
  | atanhOf _ => exfalso; have := hwf.2.2; rw [hK] at this; exact this
  | _ =>
    rw [hK] at h; dsimp only [caExtTag] at h
    rcases h with h | h <;> exact absurd h (by decide)

private theorem bv32_eq_one_to_nat_dc {ev : Nat} (hlt : ev < 2 ^ 32)
    (h : BitVec.ofNat 32 ev = 1#32) : ev = 1 := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this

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
      subst m0; dsimp only [Blocks.get]; fsteps_straight
      exact hJv1 lg1 pi1 i1 o1 h1 h2 h3 h4 h5 h6 h7)
    (fun Js hJs => ?_)
  refine wp_join0 (fun m0 => m0 = mlI) (fun _ m0 hm0 => by
    subst m0; dsimp only [Blocks.get]
    refine wp_join_state (α := Nat × Nat × Nat)
      (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, BitVec.ofNat 64 s.2.2, ()))
      (fun s m0 => m0 = mlI ∧ Post4 (logV, s.1, s.2.1, s.2.2))
      (fun _ ⟨pi1, i1, o1⟩ m0 ⟨hm0, hP4⟩ => by
        subst m0; dsimp only [Blocks.get]; fsteps_straight
        exact hJs (logV, pi1, i1, o1) mlI ⟨rfl, hP4⟩)
      (fun JsB hJsB => ?_)
    refine wp_join0 (fun m0 => m0 = mlI) (fun _ m0 hm0 => by
      subst m0; dsimp only [Blocks.get]
      refine wp_join_state (α := Nat × Nat)
        (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2, ()))
        (fun s m0 => m0 = mlI ∧ Post4 (logV, piC, s.1, s.2))
        (fun _ ⟨i1, o1⟩ m0 ⟨hm0, hP4⟩ => by
          subst m0; dsimp only [Blocks.get]; fsteps_straight
          exact hJsB (piC, i1, o1) mlI ⟨rfl, hP4⟩)
        (fun JsC hJsC => ?_)
      refine wp_call_spec hExtIsI ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stI, arI, csI, eVI, F, hstI, harI, by rw [hEvBv]; exact hGetVI, hmlI,
        fun rcI hrcI hSoundI => ?_⟩
      dsimp only; fguard_split hiNz _
      · have hrcEq1 : rcI = 1#64 := by rcases hrcI with rfl | rfl; exact absurd rfl hiNz; rfl
        have hIsI := hSoundI hrcEq1; rw [hKindEqV] at hIsI
        fguard_split he1 _
        · have hev1 := bv32_eq_one_to_nat_dc hevLt he1
          fsteps_straight; rw [bv64_ofNat_add_one (by omega)]
          refine hJsC (iC + 1, oth) mlI ⟨rfl, hlgLe, fun h => by have := hlgLtV h; omega,
            by omega, by omega, hothLe, hScanLog, fun ho0 => ?_⟩
          obtain ⟨hM0, _, hMPi, _, _⟩ := hScan ho0
          rw [hStepSplit, hev1, hEnvAt, caComplexPow_one_dc]
          refine ⟨fun h => by omega, fun _ _ h => by omega, fun h => by omega, ?_, ?_⟩
          · rintro ⟨hlg, hpi, _⟩
            exact ⟨eV0.kind.denote, Or.inl hIsI, by rw [hM0 ⟨hlg, hpi, by omega⟩, cMul_one_left_dc]⟩
          · rintro ⟨hlg, hpi, _⟩
            exact ⟨eV0.kind.denote, Or.inl hIsI, by rw [hMPi ⟨hlg, hpi, by omega⟩, cMul_comm_dc]⟩
        · fsteps_straight; exact hJsC (iC, 1) mlI ⟨rfl, hOth1⟩
      · fsteps_straight; exact hJsC (iC, 1) mlI ⟨rfl, hOth1⟩)
      (fun Js3 hJs3 => by
        fguard_split hPi _
        · fguard_split he1 _
          · have hev1 := bv32_eq_one_to_nat_dc hevLt he1
            have hKindPi := caExtTag_eq_one_dc hPi
            fsteps_straight; rw [bv64_ofNat_add_one (by omega)]
            refine hJsB (piC + 1, iC, oth) mlI ⟨rfl, hlgLe, fun h => by have := hlgLtV h; omega,
              by dsimp only; omega, by dsimp only; omega, hothLe, hScanLog, fun ho0 => ?_⟩
            obtain ⟨hM0, _, _, hMI, _⟩ := hScan ho0
            rw [hStepSplit, hev1, hEnvAt, hKindPi,
              show CaExtKind.constPi.denote = (cPi, 0) from rfl, caComplexPow_one_dc]
            refine ⟨fun h => by omega, fun _ h _ => by omega, ?_, fun h => by omega, ?_⟩
            · rintro ⟨hlg, _, hi0⟩
              rw [hM0 ⟨hlg, by omega, hi0⟩, cMul_one_left_dc]
            · rintro ⟨hlg, _, hi1⟩
              obtain ⟨eI, heI, hMEq⟩ := hMI ⟨hlg, by omega, hi1⟩
              exact ⟨eI, heI, by rw [hMEq]⟩
          · fsteps_straight; exact hJs3 mlI rfl
        · fsteps_straight; exact hJs3 mlI rfl))
    (fun Js2 hJs2 => ?_)
  refine wp_join0 (fun m0 => m0 = mlI ∧ (caExtTag eV0.kind = 4#64 ∨ caExtTag eV0.kind = 2#64))
    (fun _ m0 ⟨hm0, hKLog⟩ => by
      subst m0; dsimp only [Blocks.get]
      fguard_split he1 _
      · have hev1 := bv32_eq_one_to_nat_dc hevLt he1
        have hLogKind := caExtTag_eq_four_or_two_dc heVWf hKLog
        refine wp_join_state1 (α := Nat) (proj := BitVec.ofNat 64)
          (fun o1 m0 => m0 = mlI ∧ (o1 = 1 ∨ (logV = nv ∧ o1 = oth)))
          (fun _ o1 m0 ⟨hm0, ho1⟩ => by
            subst m0; fsteps_straight
            refine hJs (v, piC, iC, o1) mlI ⟨rfl, by omega, fun _ => by omega,
              by omega, by omega, by rcases ho1 with rfl | ⟨_, rfl⟩ <;> omega,
              fun ho0 _ => ⟨eV0, hGetV0, hLogKind⟩, fun ho0 => ?_⟩
            rcases ho1 with rfl | ⟨hlgEq, rfl⟩
            · omega
            · obtain ⟨hM0, _, _, _, _⟩ := hScan ho0
              rw [hStepSplit, hev1, hEnvAt, caComplexPow_one_dc]
              refine ⟨fun h => by omega, fun _ hpi0 hi0 => ?_, fun h => by omega,
                fun h => by omega, fun h => by omega⟩
              exact ⟨eV0, hGetV0, hLogKind, by rw [hM0 ⟨hlgEq, hpi0, hi0⟩, cMul_one_left_dc]⟩)
          (fun JsO hJsO => by
            fguard_split _ hgeN
            · fsteps_straight; exact hJsO 1 mlI ⟨rfl, Or.inl rfl⟩
            · fsteps_straight
              have hlgNat : (BitVec.ofNat 64 logV).toNat = logV := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hlgNat, hnvNat] at hgeN
              exact hJsO oth mlI ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩)
      · fsteps_straight; exact hJs2 mlI rfl)
    (fun JsL hJsL => by
      fguard_split hK4 _
      · fsteps_straight; exact hJsL mlI ⟨rfl, Or.inl hK4⟩
      · fguard_split hK2 _
        · fsteps_straight; exact hJsL mlI ⟨rfl, Or.inr hK2⟩
        · fsteps_straight; exact hJs2 mlI rfl)

@[expose] def CaLogKeepZ (P : Mem 64 → Prop) (zPtr cPtr ePtr : BitVec 64) (fi len alloc : Nat)
  (m0 : Mem 64) : Prop :=
  P m0 ∧
  loadVal m0 i64 zPtr = some (BitVec.ofNat 64 fi) ∧
  loadVal m0 i64 (zPtr + 64#64) = some cPtr ∧
  loadVal m0 i64 (zPtr + 72#64) = some ePtr ∧
  loadVal m0 i64 (zPtr + 80#64) = some (BitVec.ofNat 64 len) ∧
  loadVal m0 i64 (zPtr + 88#64) = some (BitVec.ofNat 64 alloc)

private theorem caReadPre_snd_dc {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {P : Mem 64 → Prop} {m : Mem 64}
    (h : CaReadPre L st cs p x P m) : P m := h.2

private theorem caReadPre_mono_dc {L : CaCtxLayout} {st1 st2 : PoolState} {cs1 cs2 : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st1.Extends st2) (hcs : cs1.Extends cs2) (h : CaReadPre L st1 cs1 p x R m) :
    CaReadPre L st2 cs2 p x R m := ⟨CaReadable.mono hst hcs h.1, h.2⟩

private theorem caLogKeepZ_fst {P : Mem 64 → Prop} {z c e : BitVec 64} {fi l a : Nat} {m : Mem 64}
    (h : CaLogKeepZ P z c e fi l a m) : P m := h.1

private theorem creal_abs_lt_one_dc {y : CReal} (hpos : 0 ≤ y → y < 1) (hneg : y ≤ 0 → -y < 1) :
    -(1 : CReal) < y ∧ y < 1 := by
  rcases CReal.le_total 0 y with hnn | hnp
  · exact ⟨⟨by grind, fun h => CReal.zero_lt_one.2 (by grind)⟩, hpos hnn⟩
  · have h1 := hneg hnp
    exact ⟨⟨by grind, fun h => h1.2 (by grind)⟩,
      ⟨by grind, fun h => CReal.zero_lt_one.2 (by grind)⟩⟩

private theorem bv64_shl_one_eq_mul_two_dc {pr : Nat} (h : pr < 2 ^ 16) :
    BitVec.ofNat 64 pr <<< 1 = BitVec.ofNat 64 (2 * pr) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : pr < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * pr < 2 ^ 64),
    Nat.shiftLeft_eq]
  omega

private theorem evalMpolyC_one_dc (nv : Nat) (env : Nat → CComplex) :
    evalMpolyC ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ env = (1, 0) := by
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros]
  have h1 : CReal.ofRat ((1 : Int) : Rat) = 1 := CReal.ofRat_one
  rw [h1]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind

private theorem cComplex_one_ne_zero_dc : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := fun h => by
  have hlt : (0 : CReal) < 1 := by
    have := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
    simpa only [CReal.ofRat_zero, CReal.ofRat_one] using this
  exact hlt.2 (congrArg Prod.fst h).symm

private theorem cComplex_cDiv_one_dc (z : CComplex) : caComplexDiv z (1, 0) = z := by
  rw [cComplex_cDiv_eq_iff cComplex_one_ne_zero_dc]
  apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

private theorem acbAt_eq_sep_dc {st : PoolState} {p : BitVec 64} {v : AcbVal} :
    AcbAt st p v = (ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2) := rfl

private theorem acbSlot_intro_dc {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (AcbSlot p ⋆ R) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ :=
    sep_iff.mp (fperm% h : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m)
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩

private theorem wp_store_cell64_dc {Γ : Env} {Q : Post [i64]} {X : XPost} {p v0 v : BitVec 64}
    {R : Mem 64 → Prop} {e : Expr Val Cont [i64]} {m : Mem 64}
    (hm : (cell64 p v0 ⋆ R) m)
    (hk : ∀ m', (cell64 p v ⋆ R) m' → wp Γ Q X e m') :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) e) m := by
  obtain ⟨hs, hm'⟩ := store_cell64 v hm
  exact ⟨hs, hk _ hm'⟩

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
  refine wp_while_record
    (α := Nat × PoolState × CaCtxState) (proj := fun s => (BitVec.ofNat 64 s.1, ()))
    (μ := fun s => 513 - s.1) InvP MemP emp
    (fun Jp hJp => by
      fsteps_straight
      exact hJp (96, stI, csI) m2
        ⟨by decide, by decide, hStep1, CaCtxState.Extends.refl csI, PoolState.Extends.refl stI⟩
        (by dsimp only [MemP]; fperm hm2))
    (fun Jp ⟨pr, stP, csP⟩ mlP ⟨hprGe, hprLt, hStepP, hcsIP, hstIP⟩ hmlP ihP => ?_)
  dsimp only [Blocks.get]; dsimp only [MemP] at hmlP
  fguard_split hprLe _
  · have hprLe512 : pr ≤ 512 := by
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hprLe
    have hEvalPre : (CaCtxFullAt L ctx stP ar1 csP ⋆ AcbSlot sb ⋆
        CaReadPre L stP csP sNum sNumE (CaReadPre L stP csP sNum sNumE (SFrame stP csP) ⋆
          ArbSlot arP ⋆ ArbSlot aiP ⋆ ArbAt stP oneB (.ball (RatBall.point 1)))) mlP := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (fperm% hmlP :
        ((CaCtxFullAt L ctx stP ar1 csP ⋆ AcbSlot sb) ⋆
          (CaReadPre L stP csP sNum sNumE (SFrame stP csP) ⋆
           (ArbSlot arP ⋆ ArbSlot aiP ⋆ ArbAt stP oneB (.ball (RatBall.point 1))))) mlP)
      obtain ⟨_, _, rfl, hd12, ⟨hRd, _⟩, _⟩ := sep_iff.mp hO
      exact sep_iff.mpr ⟨mL, _, hu, hd, hL,
        ⟨CaReadable.mono_mem (memSub_union_left hd12) hRd, fperm% hO⟩⟩
    refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stP, ar1, csP, sNumE, _, hStepP.1, har1, caElemWf_mono_ctx hcsIP hwfSN,
      fperm% hEvalPre, fun rcE stE csE vB mE1 hrcE hStepE1 => ?_⟩
    dsimp only; refine ⟨fun h1E hContE hmE1 => ?_, fun h0E hmE1 => ?_⟩
    · subst h1E; fguard
      have hStep0E := CaStep.trans hStepP hStepE1
      have hcsIE := CaCtxState.Extends.trans hcsIP hStepE1.2.2.2.2.1
      have hstIE := PoolState.Extends.trans hstIP hStepE1.2.1
      fsep_apply [ArbAt.mono hStepE1.2.1, hRdMono hStepE1.2.1 hStepE1.2.2.2.2.1] at hmE1
      obtain ⟨Fp1, hSpP1, hMoP1, hReP1⟩ :=
        caCtxFullAt_split_pool (fperm% hmE1 : (CaCtxFullAt L ctx stE ar1 csE ⋆ _) mE1)
      fsep_apply [acbAt_eq_sep_dc] at hSpP1
      refine wp_call_spec hArbAbs ?_; dsimp only [vals, Arg.val]
      refine ⟨stE, vB.1, _, hStep0E.1, fperm% hSpP1, fun rcR stR vR mR hrcR hPSR => ?_⟩
      dsimp only; refine ⟨fun h1R _ hmR => ?_, fun h0R hmR => ?_⟩
      · subst h1R; fguard
        have hStep0R := CaStep.trans hStep0E (CaStep.of_pool hPSR har1)
        fsep_apply! [hMoP1 stE stR _ hPSR.2, ArbAt.mono hPSR.2,
          hRdMono hPSR.2 (CaCtxState.Extends.refl csE)] at hmR
        fsteps_straight; refine wp_call_spec hArbAbs ?_; dsimp only [vals, Arg.val]
        refine ⟨stR, vB.2, _, hPSR.1, fperm% hmR, fun rcI stI2 vI mI2 hrcI hPSI => ?_⟩
        dsimp only; refine ⟨fun h1I hContI hmI2 => ?_, fun h0I hmI2 => ?_⟩
        · subst h1I; fguard
          have hStep0I2 := CaStep.trans hStep0R (CaStep.of_pool hPSI har1)
          fsep_apply [hMoP1 stR stI2 _ hPSI.2] at hmI2
          have hmI2R := hReP1 stI2 _ mI2 (fperm% hmI2)
          fsep_apply [arbAt_to_slotC (p := sb), arbAt_to_slotC (p := sb + 40#64),
            ArbAt.mono (p := arP) hPSI.2, ArbAt.mono (p := oneB) hPSI.2,
            hRdMono hPSI.2 (CaCtxState.Extends.refl csE)] at hmI2R
          have hmI2Ctx := acbSlot_intro_dc (p := sb) (fperm% hmI2R)
          refine wp_join0 (fun mN => ∃ stN, CaStep st stN ar ar1 cs csE ∧ stI2.Extends stN ∧
              (MemP (2 * pr, stN, csE) ⋆ emp) mN)
            (fun _ mN ⟨stN, hStepN, hstN, hmN⟩ => by
              fsteps_straight
              rw [bv64_shl_one_eq_mul_two_dc hprLt]
              exact ihP (2 * pr, stN, csE) mN (by omega)
                ⟨by omega, by omega, hStepN, hcsIE,
                  PoolState.Extends.trans
                    (PoolState.Extends.trans hstIE (PoolState.Extends.trans hPSR.2 hPSI.2))
                    hstN⟩ hmN)
            (fun Jnxt hJnxt => ?_)
          fsteps_straight
          obtain ⟨Fa1, hSpA1, hMoA1, hReA1⟩ :=
            caCtxFullAt_split_arb (fperm% hmI2Ctx : (CaCtxFullAt L ctx stI2 ar1 csE ⋆ _) mI2)
          refine ⟨L.arbPtr, caCtxFullAt_load_arb (fperm% hmI2Ctx), ?_⟩
          refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
          refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stI2, vR, .ball (RatBall.point 1), _, hStep0I2.1,
            fperm% hSpA1, fun rcL1 stL1 mL1 hrcL1 hPSL1 _ hmL1 => ?_⟩
          dsimp only
          have hStep0L1 := CaStep.trans hStep0I2 (CaStep.of_pool hPSL1 har1)
          fsep_apply [hMoA1 stI2 stL1 _ hPSL1.2] at hmL1
          have hmL1Ctx := hReA1 stL1 _ mL1 (fperm% hmL1)
          fsep_apply [ArbAt.mono (p := aiP) hPSL1.2,
            hRdMono hPSL1.2 (CaCtxState.Extends.refl csE)] at hmL1Ctx
          fguard_split hL1Nz _
          · fsteps_straight
            obtain ⟨Fa2, hSpA2, hMoA2, hReA2⟩ :=
              caCtxFullAt_split_arb (fperm% hmL1Ctx : (CaCtxFullAt L ctx stL1 ar1 csE ⋆ _) mL1)
            refine ⟨L.arbPtr, caCtxFullAt_load_arb (fperm% hmL1Ctx), ?_⟩
            refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
            refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stL1, vI, .ball (RatBall.point 1), _, hPSL1.1,
              fperm% hSpA2, fun rcL2 stL2 mL2 hrcL2 hPSL2 hLt2 hmL2 => ?_⟩
            dsimp only
            have hStep0L2 := CaStep.trans hStep0L1 (CaStep.of_pool hPSL2 har1)
            fsep_apply [hMoA2 stL1 stL2 _ hPSL2.2] at hmL2
            have hmL2Ctx := hReA2 stL2 _ mL2 (fperm% hmL2)
            fsep_apply [hRdMono hPSL2.2 (CaCtxState.Extends.refl csE)] at hmL2Ctx
            fguard_split hL2Nz _
            · fsteps_straight
              have hrc2Eq1 : rcL2 = 1#64 := by
                rcases hrcL2 with rfl | rfl; exact absurd rfl hL2Nz; rfl
              fsep_apply [caReadPre_snd_dc] at hmL2Ctx
              refine hRet1S stL2 csE _ mL2 hStep0L2 (fun hLN => ?_) (fperm% hmL2Ctx)
              have hExpEq := hExpS1 hLN
              have hContS := hContE (evalMpolyC Nx env) (caDen_mono_ctx hcsIWf hcsIE hDenSN)
              have hContIm := hContI (evalMpolyC Nx env).2 hContS.2
              have hOneCont : (ArbVal.ball (RatBall.point 1)).contains (1 : CReal) :=
                CReal.ofRat_one ▸ ArbVal.contains_point 1
              have hImAbs := creal_abs_lt_one_dc
                (fun hnn => hLt2 hrc2Eq1 _ 1 (hContIm.1 hnn) hOneCont)
                (fun hnp => hLt2 hrc2Eq1 _ 1 (hContIm.2 hnp) hOneCont)
              have hSZero : evalMpolyC Nx env = (0, 0) :=
                hT.caCheckLogLincomb_sound hExpEq hImAbs.1 hImAbs.2
              simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some]
              split
              · exact absurd ‹_› hDenNz
              · rw [hSZero, cComplex_cDiv_zero_left]
            · fsteps_straight
              fsep_apply [arbAt_to_slotC (p := arP), arbAt_to_slotC (p := aiP)] at hmL2Ctx
              exact hJnxt mL2 ⟨stL2, hStep0L2, PoolState.Extends.trans hPSL1.2 hPSL2.2,
                by dsimp only [MemP]; fperm hmL2Ctx⟩
          · fsteps_straight
            fsep_apply [arbAt_to_slotC (p := arP), arbAt_to_slotC (p := aiP)] at hmL1Ctx
            exact hJnxt mL1 ⟨stL1, hStep0L1, hPSL1.2, by dsimp only [MemP]; fperm hmL1Ctx⟩
        · subst h0I; fguard; fsteps_straight
          fsep_apply [hMoP1 stR stI2 _ hPSI.2] at hmI2
          have hmI2R := hReP1 stI2 _ mI2 (fperm% hmI2)
          fsep_apply [hRdMono hPSI.2 (CaCtxState.Extends.refl csE)] at hmI2R
          exact hFailP stI2 csE _ mI2 (CaStep.trans hStep0R (CaStep.of_pool hPSI har1))
            (fperm% hmI2R)
      · subst h0R; fguard; fsteps_straight
        fsep_apply [hMoP1 stE stR _ hPSR.2] at hmR
        have hmRR := hReP1 stR _ mR (fperm% hmR)
        fsep_apply [hRdMono hPSR.2 (CaCtxState.Extends.refl csE)] at hmRR
        exact hFailP stR csE _ mR (CaStep.trans hStep0E (CaStep.of_pool hPSR har1)) (fperm% hmRR)
    · subst h0E; fguard; fsteps_straight
      fsep_apply [hRdMono hStepE1.2.1 hStepE1.2.2.2.2.1] at hmE1
      exact hFailP stE csE _ mE1 (CaStep.trans hStepP hStepE1) (fperm% hmE1)
  · fsteps_straight; exact hFailP stP csP _ mlP hStepP (fperm% hmlP)

/-! ### Helper 2b: Shared `CaCtxNoAr` / `caReads_of_argArray` & `caLogCand_arb_cert` -/

theorem caReads_of_argArray {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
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

@[expose] def CaCtxNoAr (L : CaCtxLayout) (ctx : BitVec 64) (st : PoolState) (cs : CaCtxState) :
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

theorem caCtxFullAt_split_noAr {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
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

noncomputable abbrev caLogCandArbCertExpr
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
    (caCtxFullAt_unpack (fperm% hmE : (CaCtxFullAt L ctx stI arE csI ⋆ _) mE)).1
  let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨stI, _, hStepE.1, fperm% [CaHdrSlot] hmE, fun mIn hmIn => ?_⟩
  dsimp only
  have hRdIn : CaReads stI mIn zPtr (.mpolyQ fi Nx Dx) := by
    obtain ⟨mL, _, rfl, hdO, hL, _⟩ := sep_iff.mp (fperm% hmIn :
      ((CaCtxFullAt L ctx stI arE csI ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) ⋆ _) mIn)
    exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
  obtain ⟨mSubIn, hSubIn, cPtrIn, ePtrIn, hsIn, cTailIn, _, _, _, _, _, _, _, hCellsIn⟩ :=
    hRdIn.2.2.2.2.1
  let allocIn := hsIn.length + cTailIn.length
  have hldCIn : loadVal mIn i64 (zPtr + 64#64) = some cPtrIn :=
    loadVal_of_memSub hSubIn
      (loadVal_cell64 (fperm% hCellsIn : (cell64 (zPtr + 64#64) cPtrIn ⋆ _) mSubIn))
  have hldEIn : loadVal mIn i64 (zPtr + 72#64) = some ePtrIn := by
    have h := loadVal_of_memSub hSubIn
      (loadVal_cell64 (fperm% hCellsIn : (cell64 (zPtr + 64#64 + 8#64) ePtrIn ⋆ _) mSubIn))
    rwa [show zPtr + 64#64 + 8#64 = zPtr + 72#64 by rw [BitVec.add_assoc]; rfl] at h
  have hldAIn : loadVal mIn i64 (zPtr + 88#64) = some (BitVec.ofNat 64 allocIn) := by
    have h := loadVal_of_memSub hSubIn (loadVal_cell64 (fperm% hCellsIn :
      (cell64 (zPtr + 64#64 + 24#64) (BitVec.ofNat 64 allocIn) ⋆ _) mSubIn))
    rwa [show zPtr + 64#64 + 24#64 = zPtr + 88#64 by rw [BitVec.add_assoc]; rfl] at h
  -- Unpack `FlintArenaAt` once so `KeepZ` stays invariant across all 7 stores AND `fmpz_mpoly_one`!
  let CtxNoAr : Mem 64 → Prop := CaCtxNoAr L ctx stI csI
  obtain ⟨hUInQ, hRepackAr⟩ :=
    caCtxFullAt_split_noAr (fperm% hmIn : (CaCtxFullAt L ctx stI arE csI ⋆ _) mIn)
  have hKeep0 : (FlintArenaAt L.arenaPtr arE ⋆
      CaLogKeepZ
        (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
          Nx.terms.length allocIn ⋆
      CaInitAt stI sNum ⋆ region sb 80 ⋆ region arP 40 ⋆ region aiP 40 ⋆ region oneB 40 ⋆
        PExtra) mIn := by
    obtain ⟨mKZ, mRest, hu, hd, hKZ, hRest⟩ := sep_iff.mp
      (by dsimp only [CtxNoAr]; fperm hUInQ :
        ((CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) ⋆
        (FlintArenaAt L.arenaPtr arE ⋆ CaInitAt stI sNum ⋆ region sb 80 ⋆ region arP 40 ⋆
         region aiP 40 ⋆ region oneB 40 ⋆ PExtra)) mIn)
    have hSubKZ : memSub mKZ mIn := by rw [← hu]; exact memSub_union_left hd
    have hRdKZ : CaReads stI mKZ zPtr (.mpolyQ fi Nx Dx) :=
      caReads_of_argArray (by dsimp only [CtxNoAr, CaCtxNoAr] at hKZ; fperm hKZ)
    obtain ⟨hC_KZ, hE_KZ', hA_KZ'⟩ :=
      caLogCand_mpoly_hdr_loads hRdKZ.2.2.2.2.1 hSubKZ hldCIn hldEIn hldAIn
    have hE_KZ : loadVal mKZ i64 (zPtr + 72#64) = some ePtrIn := by
      rwa [show zPtr + 64#64 + 8#64 = zPtr + 72#64 by rw [BitVec.add_assoc]; rfl] at hE_KZ'
    have hA_KZ : loadVal mKZ i64 (zPtr + 88#64) = some (BitVec.ofNat 64 allocIn) := by
      rwa [show zPtr + 64#64 + 24#64 = zPtr + 88#64 by rw [BitVec.add_assoc]; rfl] at hA_KZ'
    have hL_KZ : loadVal mKZ i64 (zPtr + 80#64) = some (BitVec.ofNat 64 Nx.terms.length) := by
      obtain ⟨mS, hS, _, _, _, _, _, _, _, _, _, _, _, hC'⟩ := hRdKZ.2.2.2.2.1
      have hv := loadVal_of_memSub hS (loadVal_cell64 (fperm% hC' :
        (cell64 (zPtr + 64#64 + 16#64) (BitVec.ofNat 64 Nx.terms.length) ⋆ _) mS))
      rwa [show zPtr + 64#64 + 16#64 = zPtr + 80#64 by rw [BitVec.add_assoc]; rfl] at hv
    have hKZ' : CaLogKeepZ
      (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
        Nx.terms.length allocIn mKZ :=
      ⟨hKZ, hRdKZ.1, hC_KZ, hE_KZ, hL_KZ, hA_KZ⟩
    exact fperm% (sep_iff.mpr ⟨mKZ, mRest, hu, hd, hKZ', hRest⟩)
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
  refine ⟨BitVec.ofNat 64 fi, (hLdK (fperm% hKeep0)).1, ?_⟩
  refine wp_store_cell64_dc (fperm% hKeep0 : (cell64 sNum 0#64 ⋆ _) mIn) fun ms1 hm1 => ?_
  fsteps_straight; refine ⟨cPtrIn, (hLdK (fperm% hm1)).2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm1 : (cell64 (sNum + 64#64) 0#64 ⋆ _) ms1) fun ms2 hm2 => ?_
  fsteps_straight; refine ⟨ePtrIn, (hLdK (fperm% hm2)).2.2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm2 : (cell64 (sNum + 72#64) 0#64 ⋆ _) ms2) fun ms3 hm3 => ?_
  fsteps_straight; refine ⟨BitVec.ofNat 64 Nx.terms.length, (hLdK (fperm% hm3)).2.2.2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm3 : (cell64 (sNum + 80#64) 0#64 ⋆ _) ms3) fun ms4 hm4 => ?_
  fsteps_straight; refine ⟨BitVec.ofNat 64 allocIn, (hLdK (fperm% hm4)).2.2.2.2, ?_⟩
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm4 : (cell64 (sNum + 88#64) 0#64 ⋆ _) ms4) fun ms5 hm5 => ?_
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm5 : (cell64 (sNum + 96#64) 0#64 ⋆ _) ms5) fun ms6 hm6 => ?_
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm6 : (cell64 (sNum + 136#64) 0#64 ⋆ _) ms6) fun ms7 hm7 => ?_
  fsteps_straight
  -- `fmpz_mpoly_one(arena, sNum + 104)`
  obtain ⟨mL0, mOD0, huD0, hdD0, hL0, hOD0⟩ := sep_iff.mp (fperm% hm7 :
    ((FlintArenaAt L.arenaPtr arE ⋆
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
        show (104#64 : BitVec 64) + 24#64 = 128#64 by decide,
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
  · subst h11; fguard
    have hLd1 := hLdK (fperm% hm1 :
      (CaLogKeepZ
        (CtxNoAr ⋆ CaReadPre L stI csI zPtr (.mpolyQ fi Nx Dx) R) zPtr cPtrIn ePtrIn fi
          Nx.terms.length allocIn ⋆ _) m1)
    fsep_apply [caLogKeepZ_fst] at hm1
    have hm1Ctx := hRepackAr ar1 _ m1 (by dsimp only [CtxNoAr] at hm1; fperm hm1)
    have hStep1 := CaStep.trans hStepE (CaStep.of_arena hStepE.1 har1 hExt1)
    fsep_apply! [caTail_region80_to_acbSlot, caTail_region40_to_arbSlot] at hm1Ctx
    have hRdSN1 :=
      caLogCand_snum_readable (FOut := AcbSlot sb ⋆ ArbSlot arP ⋆ ArbSlot aiP ⋆ ArbSlot oneB)
      (F := PExtra) (fperm% hm1Ctx) hCanN hLd1.2.1 hLd1.2.2.1 hLd1.2.2.2.2
    -- `arb_one(oneB)`
    refine wp_call_spec hArbOne ?_; dsimp only [vals, Arg.val]
    refine ⟨stI, _, hStepE.1, fperm% hRdSN1, fun m2 hm2 => ?_⟩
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
      simp only [caDen, sNumE, hGetRef, hEnvEq, evalMpolyC_one_dc]
      split
      · rw [hEnvEq, evalMpolyC_one_dc] at ‹_›; exact absurd ‹_› cComplex_one_ne_zero_dc
      · rw [cComplex_cDiv_one_dc]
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
      fsep_apply [caReadPre_mono_dc hst12 hcs12] at hSF
      exact fperm% hSF
    have hFailP : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
        CaStep st stP ar ar1 cs csP →
        (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ CaReadPre L stP csP sNum sNumE (SFrame stP csP)) m' →
        Q (0#64, ()) m' := fun stP csP P' m' hStP hm' => by
      fsep_apply [caReadPre_snd_dc] at hm'
      dsimp only [SFrame] at hm'
      exact hRet0 stP ar1 csP _ m' hStP (fperm% hm')
    have hRet1S : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
        CaStep st stP ar ar1 cs csP →
        (cs.LogNonzero → caDen cs.toRef (.mpolyQ fi Nx Dx) = some (0, 0)) →
        (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ SFrame stP csP) m' → Q (1#64, ()) m' :=
      fun stP csP P' m' hStP hZ hm' => by
        dsimp only [SFrame] at hm'
        exact hRet1 stP ar1 csP _ m' hStP hZ (fperm% hm')
    exact caLogCand_arb_loop Γ hT hEvalAcb hArbAbs hArbLt hStep1 har1 hcsIWf hGetF hwfSN hDenSN
      hDenNz hExpS1 hRdMono hFailP hRet1S (by dsimp only [SFrame]; fperm hm2)
  · subst h01; fguard; fsteps_straight
    fsep_apply [caLogKeepZ_fst] at hm1
    have hm1Ctx := hRepackAr ar1 _ m1 (by dsimp only [CtxNoAr] at hm1; fperm hm1)
    exact hRet0 stI ar1 csI _ m1 (CaStep.trans hStepE (CaStep.of_arena hStepE.1 har1 hExt1))
      (fperm% hm1Ctx)


/-! ## Shared Denominator Nonzero Certification Toolkit (`caCertDenNz_wp`) -/

theorem caCtxFullAt_split_pool_reads {L : CaCtxLayout} {ctx zPtr : BitVec 64}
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

theorem evalMpolyC_is_one_ne_zero (Dx : FmpzMpoly) (env : Nat → CComplex)
    (h1 : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩]) :
    evalMpolyC Dx env ≠ (0, 0) := by
  have hVal : evalMpolyC Dx env = (1, 0) := by
    have : Dx = ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ := by cases Dx; simp_all
    rw [this]; exact evalMpolyC_one_dc _ _
  rw [hVal]; exact cComplex_one_ne_zero_dc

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

theorem caLogCand_sden_readable {L : CaCtxLayout} {ctxPtr zPtr sDen cPtr ePtr : BitVec 64}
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
    obtain ⟨mS, hS, hAt⟩ := caLogCand_fmpzMpolyAt_rehead hDisjDH_Z hDR hC0 hE0 hA0 hDH'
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
      obtain ⟨mS, hS, hAt⟩ := caLogCand_fmpzMpolyAt_rehead hDisjDHSnap hArgDR hC0 hE0 hA0 hDH'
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

private theorem bv64_shl_one_gt_den {pr lim : BitVec 64}
    (hge : 64 ≤ pr.toNat) (hle : pr.toNat ≤ lim.toNat) (hlim : lim.toNat ≤ 16777216) :
    pr.toNat < (pr <<< (1 : BitVec 64)).toNat := by
  have hsh : (pr <<< (1 : BitVec 64)).toNat = (pr.toNat * 2) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [hsh, Nat.mod_eq_of_lt (by omega)]; omega

noncomputable abbrev caCertDenNzExpr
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

theorem caCertDenNz_loop (Γ : Env)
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
      · fsteps_straight; fsep_apply [caReadPre_snd_dc] at hmD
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
        have hShiftGt := bv64_shl_one_gt_den hprGe hLeLim hLimLe
        exact ihP (pr <<< (1 : BitVec 64), stE, csE) mE (by dsimp only; omega)
          ⟨by omega, hStep0E, hcsIE, hstIE⟩ (by dsimp only [MemD]; fperm hmE)
    · subst h0E; fguard; fsteps_straight
      fsep_apply [hRdMono hStepE.2.1 hStepE.2.2.2.2.1] at hmE
      exact hFailP stE csE _ mE (CaStep.trans hStepP hStepE) (fperm% hmE)
  · fsteps_straight
    exact hJdone (0#64, pr, stP, csP) mlP ⟨hStepP, fun h => absurd rfl h, fperm% hmlP⟩

theorem caCertDenNz_wp (Γ : Env)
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
  refine wp_store_cell64_dc (fperm% hKeep0 : (cell64 sDen 0#64 ⋆ _) mIn) fun ms1 hm1 => ?_
  fsteps_straight; refine ⟨cPtrIn, (hLdK (fperm% hm1)).2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm1 : (cell64 (sDen + 64#64) 0#64 ⋆ _) ms1) fun ms2 hm2 => ?_
  fsteps_straight; refine ⟨ePtrIn, (hLdK (fperm% hm2)).2.2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm2 : (cell64 (sDen + 72#64) 0#64 ⋆ _) ms2) fun ms3 hm3 => ?_
  fsteps_straight; refine ⟨BitVec.ofNat 64 Dx.terms.length, (hLdK (fperm% hm3)).2.2.2.1, ?_⟩
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm3 : (cell64 (sDen + 80#64) 0#64 ⋆ _) ms3) fun ms4 hm4 => ?_
  fsteps_straight; refine ⟨BitVec.ofNat 64 allocIn, (hLdK (fperm% hm4)).2.2.2.2, ?_⟩
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm4 : (cell64 (sDen + 88#64) 0#64 ⋆ _) ms4) fun ms5 hm5 => ?_
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm5 : (cell64 (sDen + 96#64) 0#64 ⋆ _) ms5) fun ms6 hm6 => ?_
  fsteps_straight
  refine wp_store_cell64_dc (fperm% hm6 : (cell64 (sDen + 136#64) 0#64 ⋆ _) ms6) fun ms7 hm7 => ?_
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
      simp only [caDen, sDenE, hGetRef, hEnvEq, evalMpolyC_one_dc]
      split
      · rw [hEnvEq, evalMpolyC_one_dc] at ‹_›; exact absurd ‹_› cComplex_one_ne_zero_dc
      · congr 1; exact cComplex_cDiv_one_dc _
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
      fsep_apply [caReadPre_mono_dc hst12 hcs12] at hDF
      exact fperm% hDF
    have hFailP : ∀ (stP : PoolState) (csP : CaCtxState) (P' : Mem 64 → Prop) (m' : Mem 64),
        CaStep st stP ar ar1 cs csP →
        (CaCtxFullAt L ctx stP ar1 csP ⋆ P' ⋆ CaReadPre L stP csP sDen sDenE (DFrame stP csP)) m' →
        Q (failRet, ()) m' := fun stP csP P' m' hStP hm' => by
      fsep_apply [caReadPre_snd_dc] at hm'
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


#assert_std3 caLogCand_scan_step
#assert_std3 caLogCand_arb_cert
#assert_std3 caCertDenNz_wp

end

end LeanQbe.T.Examples.Flint.Proofs
