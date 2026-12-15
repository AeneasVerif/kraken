/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Core
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Semantic Invariants, Polynomial, & Workspace Slab Lemmas (`Arisca.Proofs.Lib.Sem`)

Shared soundness lemmas over `Arisca.Spec.Sem` (`AigRep`, `cSig`, `BindRep`, `monoValL`,
`symListAt`, `MonoSorted`, `SigOk`, `polyEval*`, `region_to_array_u*`, `region_pop_alloc_u8`).

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.Bedrock2.Test

/-! ## 1. `cSig` & `aigOfArrays` Lemmas -/

namespace LeanQbe.T.Examples.Arisca.Proofs.Lib

private theorem cSig_even (g : Aig) (ρ : Nat → Bool) (bindArr : List (BitVec 32)) (v : Nat) :
    cSig g ρ bindArr (2 * v) = g.litVal ρ (bindArr.getD v 0#32).toNat := by
  simp [cSig, show (2 * v) / 2 = v by omega, show (2 * v) % 2 = 0 by omega]

public theorem cSig_odd (g : Aig) (ρ : Nat → Bool) (bindArr : List (BitVec 32)) (v : Nat) :
    cSig g ρ bindArr (2 * v + 1) = !(cSig g ρ bindArr (2 * v)) := by
  simp [cSig, show (2 * v + 1) / 2 = v by omega, show (2 * v) / 2 = v by omega,
    show (2 * v + 1) % 2 = 1 by omega, show (2 * v) % 2 = 0 by omega]

end LeanQbe.T.Examples.Arisca.Proofs.Lib

/-! ## 2. `AigRep` & `BindRep` Word-Level Bridges -/

namespace LeanQbe.T.Examples.Arisca.Spec

open LeanQbe.T.Examples.Arisca.Proofs.Lib

public theorem AigRep.nodeVal_and {g : Aig} {aig : List (BitVec 64)} {olit : List (BitVec 32)}
    (ha : AigRep g aig olit) (ρ : Nat → Bool) {nd : Nat}
    (hgt : g.I < nd) (hle : nd ≤ g.M) :
    let entry := aig.getD nd 0#64
    g.nodeVal ρ nd =
      (g.litVal ρ (aigLo32 entry).toNat && g.litVal ρ (aigHi32 entry).toNat) := by
  have hj : nd - g.I - 1 < g.ands.length := by rw [ha.m_eq] at hle; omega
  have hwf := ha.ands_wf (nd - g.I - 1) hj
  have h1 : (g.andAt nd).1 / 2 < nd := by simp only [Aig.andAt]; omega
  have h2 : (g.andAt nd).2 / 2 < nd := by simp only [Aig.andAt]; omega
  rw [LeanQbe.T.Examples.Arisca.Aig.nodeVal_and g ρ nd (by omega) (by omega) h1 h2]
  simp only [Aig.andAt]
  have heq := ha.ands_eq (nd - g.I - 1) hj
  rw [show g.I + 1 + (nd - g.I - 1) = nd by omega] at heq
  rcases heq with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · rw [hl, hh]
  · rw [hl, hh, Bool.and_comm]

private theorem BindRep.in_sig {s : ArCtxState} {g : Aig} {bindArr inNetArr outRefArr
    : List (BitVec 32)}
    (hb : BindRep s g bindArr inNetArr outRefArr) (hns : s.spec ≠ 2#32) (ρ : Nat → Bool)
    {i : Nat} (hi : i < s.n_in.toNat) :
    cSig g ρ bindArr (2 * (inNetArr.getD i 0#32).toNat) = ρ i := by
  have hiI : i < g.I := by rw [← hb.in_eq]; exact hi
  rcases hb.in_ok i hi with ⟨h2, _⟩ | hin
  · exact absurd h2 hns
  · rw [cSig_even, hin.2]
    show (g.nodeVal ρ ((2 * (i + 1)) / 2) ^^ ((2 * (i + 1)) % 2 == 1)) = ρ i
    rw [show (2 * (i + 1)) / 2 = i + 1 by omega, show (2 * (i + 1)) % 2 = 0 by omega,
      LeanQbe.T.Examples.Arisca.Aig.nodeVal_pi g ρ (i + 1) (by omega) (by omega)]
    simp

private theorem nat_xor_one_div_mod (x : Nat) :
    (x ^^^ 1) / 2 = x / 2 ∧ (x ^^^ 1) % 2 = 1 - x % 2 := by
  have hx : (x ^^^ 1) = if x % 2 = 0 then x + 1 else x - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      by_cases h0 : x % 2 = 0
      · have h1 : (x + 1) % 2 = 1 := by omega
        simp [h0, h1]
      · have h1 : x % 2 = 1 := by omega
        have h2 : (x - 1) % 2 = 0 := by omega
        simp [h1, h2]
    | succ i =>
      have hbit1 : (1 : Nat).testBit (i + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by decide))]
        decide
      rw [Nat.testBit_xor, hbit1, Bool.xor_false]
      by_cases h0 : x % 2 = 0
      · simp only [h0, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hd : (x + 1) / 2 ^ (i + 1) = x / 2 ^ (i + 1) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
        rw [hd]
      · simp only [h0, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hd : (x - 1) / 2 ^ (i + 1) = x / 2 ^ (i + 1) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
        rw [hd]
  rw [hx]
  by_cases h0 : x % 2 = 0 <;> simp [h0] <;> omega

private theorem bv32_xor_bit0 (b r : BitVec 32) :
    (b ^^^ (r &&& 1#32)).toNat / 2 = b.toNat / 2 ∧
    (b ^^^ (r &&& 1#32)).toNat % 2 = ((b.toNat % 2) ^^^ (r.toNat % 2)) := by
  have hand : (r &&& 1#32).toNat = r.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  rw [BitVec.toNat_xor, hand]
  rcases Nat.mod_two_eq_zero_or_one r.toNat with hr0 | hr1
  · simp [hr0]
  · simp only [hr1, nat_xor_one_div_mod]
    rcases Nat.mod_two_eq_zero_or_one b.toNat with hb0 | hb1
    · rw [hb0]; decide
    · rw [hb1]; decide

public theorem BindRep.out_sig {s : ArCtxState} {g : Aig} {bindArr inNetArr outRefArr
    : List (BitVec 32)}
    (hb : BindRep s g bindArr inNetArr outRefArr) (ρ : Nat → Bool)
    {j : Nat} (hj : j < s.n_out.toNat) (hne : outRefArr.getD j 0#32 ≠ cNone32) :
    let r := (outRefArr.getD j 0#32).toNat
    (cSig g ρ bindArr (2 * (r / 2)) ^^ (r % 2 == 1)) = g.litVal ρ (g.outs.getD j 0) := by
  dsimp only
  rcases hb.out_ok j hj with ⟨_, hr_eq, _⟩ | hout
  · exact absurd hr_eq hne
  · let r32 := outRefArr.getD j 0#32
    let b := bindArr.getD (r32 >>> 1).toNat 0#32
    have hsh : (r32 >>> (1 : Nat)).toNat = r32.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [cSig_even, ← hsh]
    show (g.litVal ρ b.toNat ^^ (r32.toNat % 2 == 1)) = _
    have hxb := bv32_xor_bit0 b r32
    have hlit_xor : (g.litVal ρ b.toNat ^^ (r32.toNat % 2 == 1)) =
        g.litVal ρ (b ^^^ (r32 &&& 1#32)).toNat := by
      show (g.nodeVal ρ (b.toNat / 2) ^^ (b.toNat % 2 == 1) ^^ (r32.toNat % 2 == 1)) =
        (g.nodeVal ρ ((b ^^^ (r32 &&& 1#32)).toNat / 2) ^^
          ((b ^^^ (r32 &&& 1#32)).toNat % 2 == 1))
      rw [hxb.1, hxb.2]
      rcases Nat.mod_two_eq_zero_or_one b.toNat with hb | hb <;>
        rcases Nat.mod_two_eq_zero_or_one r32.toNat with hr | hr <;>
        cases g.nodeVal ρ (b.toNat / 2) <;>
        simp [hb, hr]
    rw [hlit_xor, hout.2.2]

/-- Word-level output identity connecting C0 `out_ref` polynomial to `outWord g ρ` (`spec ≠ 2`). -/
public theorem BindRep.outSum_eq {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr : List (BitVec 32)}
    (hb : BindRep s g bindArr inNetArr outRefArr) (hns : s.spec ≠ 2#32) (ρ : Nat → Bool) :
    let w := s.modW
    let refs := (outRefArr.take w).map BitVec.toNat
    outSum w (cSig g ρ bindArr) refs 0 = BitVec.ofNat w (outWord g ρ) := by
  have hw_eq : s.modW = s.n_out.toNat := by simp [ArCtxState.modW, hns]
  dsimp only
  rw [hw_eq]
  have hout_len := hb.out_len
  have hout_eq := hb.out_eq
  have hlen : ((outRefArr.take s.n_out.toNat).map BitVec.toNat).length = g.outs.length := by
    simp only [List.length_map, List.length_take]; omega
  have hres := LeanQbe.T.Examples.Arisca.outSum_eq (w := s.n_out.toNat) (σ := cSig g ρ bindArr) g ρ
    ((outRefArr.take s.n_out.toNat).map BitVec.toNat) 0 ?_
  · rw [hlen, ← List.range_eq_range'] at hres
    simpa [outWord, outWordL] using hres
  · intro k hk
    simp only [List.length_map, List.length_take] at hk
    have hk_out : k < s.n_out.toNat := by omega
    have hk_arr : k < outRefArr.length := by omega
    have hne : outRefArr.getD k 0#32 ≠ cNone32 := by
      rcases hb.out_ok k hk_out with ⟨h2, _⟩ | hok
      · exact absurd h2 hns
      · intro hnone
        have hlt : ((outRefArr.getD k 0#32) >>> 1).toNat < s.n_nets.toNat := hok.1
        rw [hnone] at hlt
        have hc : (cNone32 >>> 1).toNat = 0x7FFFFFFF := by decide
        have hle := hb.nets_le
        omega
    have hnth : nthN ((outRefArr.take s.n_out.toNat).map BitVec.toNat) k =
        (outRefArr.getD k 0#32).toNat := by
      rw [nthN_eq_getD]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
        hk_out, ↓reduceIte, List.getElem?_eq_getElem hk_arr, Option.map_some, Option.getD_some]
    rw [hnth, Nat.zero_add]; exact hb.out_sig ρ hk_out hne

/-- Word-level input identity connecting half of C0 `in_net` (`0` or `n`) to `inWord`
(`spec ≠ 2`). -/
public theorem BindRep.inSum_eq {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr : List (BitVec 32)}
    (hb : BindRep s g bindArr inNetArr outRefArr) (hns : s.spec ≠ 2#32) (ρ : Nat → Bool)
    (signed : Bool) (off : Nat) (hoff : off = 0 ∨ off = g.I / 2) :
    let w := s.modW
    let n := g.I / 2
    let xs := ((inNetArr.drop off).take n).map BitVec.toNat
    inSum w (cSig g ρ bindArr) signed n xs 0 = BitVec.ofInt w (inWord signed n ρ off) := by
  have hw_eq : s.modW = s.n_out.toNat := by simp [ArCtxState.modW, hns]
  dsimp only
  rw [hw_eq]
  have heven := (hb.i_even hns).1
  have hin_eq := hb.in_eq
  have hin_len := hb.in_len
  have hn_add : off + g.I / 2 ≤ s.n_in.toNat := by
    rcases hoff with rfl | rfl <;> omega
  have hlen : (((inNetArr.drop off).take (g.I / 2)).map BitVec.toNat).length = g.I / 2 := by
    simp only [List.length_map, List.length_take, List.length_drop]; omega
  have hres := LeanQbe.T.Examples.Arisca.inSum_eq (w := s.n_out.toNat) (σ := cSig g ρ bindArr)
    signed (g.I / 2) ρ off (((inNetArr.drop off).take (g.I / 2)).map BitVec.toNat) 0 ?_
  · rw [hlen, ← List.range_eq_range'] at hres
    simpa [inWord] using hres
  · intro k hk
    simp only [List.length_map, List.length_take, List.length_drop] at hk
    have hk' : k < g.I / 2 := by omega
    have hok : off + k < inNetArr.length := by omega
    have hnth : nthN (((inNetArr.drop off).take (g.I / 2)).map BitVec.toNat) k =
        (inNetArr.getD (off + k) 0#32).toNat := by
      rw [nthN_eq_getD]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
        hk', ↓reduceIte, List.getElem?_drop, List.getElem?_eq_getElem hok,
        Option.map_some, Option.getD_some]
    rw [hnth, Nat.zero_add]; exact hb.in_sig hns ρ (by omega)

/-- Output bit agreement for `SPEC_MITER` (`spec = 2`), covering both `AR_NONE` const outputs
and bound outputs (`outA` / `outB`). -/
public theorem BindRep.miterOut_bit {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr : List (BitVec 32)}
    (hb : BindRep s g bindArr inNetArr outRefArr) (ρ : Nat → Bool)
    {j : Nat} (hj : j < s.n_out.toNat)
    (hconst : outRefArr.getD j 0#32 = cNone32 ∨ g.outs.getD j 0 ≤ 1) :
    g.litVal ρ (g.outs.getD j 0) = decide (g.outs.getD j 0 = 1) := by
  have ha1 : g.outs.getD j 0 ≤ 1 := by
    rcases hconst with hnone | hle
    · rcases hb.out_ok j hj with ⟨_, _, ha⟩ | hok
      · exact ha
      · have hlt : ((outRefArr.getD j 0#32) >>> 1).toNat < s.n_nets.toNat := hok.1
        rw [hnone] at hlt
        have hc : (cNone32 >>> 1).toNat = 0x7FFFFFFF := by decide
        have hle := hb.nets_le
        omega
    · exact hle
  rw [litVal_const g ρ _ ha1]
  have h01 : g.outs.getD j 0 = 0 ∨ g.outs.getD j 0 = 1 := by omega
  rcases h01 with h0 | h0 <;> rw [h0] <;> decide

end LeanQbe.T.Examples.Arisca.Spec

/-! ## 3. `sp0TargetEval` & Polynomial Helpers -/

namespace LeanQbe.T.Examples.Arisca.Proofs.Lib

public theorem sp0TargetEval_zero_iff {s : ArCtxState} {g : Aig}
    {bindArr inNetArr outRefArr : List (BitVec 32)}
    (hb : BindRep s g bindArr inNetArr outRefArr)
    (h : ∀ ρ : Nat → Bool, 0#(s.modW) = sp0TargetEval s.spec s.modW g ρ) :
    ariscaCircuitProp s.spec g := by
  by_cases hs2 : s.spec = 2#32
  · have hmod : s.modW = g.outs.length / 2 := by simp [ArCtxState.modW, hs2, hb.out_eq]
    have hev := hb.out_even hs2
    have hbd := hb.out_bounds
    unfold ariscaCircuitProp; simp only [hs2, ↓reduceIte]
    refine ⟨hev, by omega, by omega, fun ρ => ?_⟩
    have hρ := h ρ
    unfold sp0TargetEval at hρ; simp only [hs2, ↓reduceIte] at hρ
    have h0 : 0#(s.modW) = BitVec.ofNat s.modW (outSlice g ρ 0 s.modW) -
        BitVec.ofNat s.modW (outSlice g ρ s.modW s.modW) := hρ
    have h1 := congrArg (· + BitVec.ofNat s.modW (outSlice g ρ s.modW s.modW)) h0
    simp only [BitVec.zero_add, BitVec.sub_add_cancel] at h1; rw [hmod] at h1; exact h1.symm
  · have hmod : s.modW = g.outs.length := by simp [ArCtxState.modW, hs2, hb.out_eq]
    have hs01 : s.spec = 0#32 ∨ s.spec = 1#32 := by
      rcases hb.spec_bd with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr h1
      · exact absurd h2 hs2
    unfold ariscaCircuitProp; simp only [hs2, ↓reduceIte]
    refine ⟨hs01, fun ρ => ?_⟩
    have hρ := h ρ
    unfold sp0TargetEval at hρ; simp only [hs2, ↓reduceIte] at hρ
    have h0 : 0#(s.modW) = BitVec.ofNat s.modW (outWord g ρ) -
        BitVec.ofInt s.modW (inWord (decide (s.spec = 1#32)) (g.I / 2) ρ 0) *
          BitVec.ofInt s.modW (inWord (decide (s.spec = 1#32)) (g.I / 2) ρ (g.I / 2)) := hρ
    have h1 := congrArg (· + BitVec.ofInt s.modW (inWord (decide (s.spec = 1#32)) (g.I / 2) ρ 0) *
        BitVec.ofInt s.modW (inWord (decide (s.spec = 1#32)) (g.I / 2) ρ (g.I / 2))) h0
    simp only [BitVec.zero_add, BitVec.sub_add_cancel] at h1; rw [hmod] at h1; exact h1.symm

/-! ## 5. Monomial, Polynomial & Permutation Lemmas -/

public theorem monoValL_nil (σ : Nat → Bool) : monoValL σ [] = true := rfl

public theorem monoValL_cons (σ : Nat → Bool) (s : Nat) (xs : List Nat) :
    monoValL σ (s :: xs) = (σ s && monoValL σ xs) := rfl

public theorem monoValL_eq_decide (σ : Nat → Bool) (xs : List Nat) :
    monoValL σ xs = decide (∀ s ∈ xs, σ s = true) := by
  induction xs with
  | nil => simp [monoValL]
  | cons x xs ih =>
    rw [monoValL_cons, ih]
    cases hx : σ x <;> simp [hx]

public theorem monoValL_false_of_mem {σ : Nat → Bool} {xs : List Nat} {s : Nat}
    (hm : s ∈ xs) (hs : σ s = false) : monoValL σ xs = false := by
  rw [monoValL_eq_decide, decide_eq_false_iff_not]
  intro h; exact absurd (h s hm) (by rw [hs]; decide)

public theorem mem_symListAt_iff (pool : List (BitVec 32)) (off x : Nat) :
    x ∈ symListAt pool off ↔
      ∃ i, 1 ≤ i ∧ i ≤ (pool.getD off 0#32).toNat ∧ (pool.getD (off + i) 0#32).toNat = x := by
  simp only [symListAt, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, Nat.succ_le_succ (Nat.zero_le _), hi, by congr 2; omega⟩
  · rintro ⟨i, h1, hle, rfl⟩
    exact ⟨i - 1, by omega, by congr 2; omega⟩

public theorem monoSorted_congr {p1 p2 : List (BitVec 32)} {o1 o2 : Nat}
    (h : symListAt p1 o1 = symListAt p2 o2) (hs : MonoSorted p1 o1) : MonoSorted p2 o2 := by
  simpa [MonoSorted, h] using hs

public theorem monoSorted_iff (pool : List (BitVec 32)) (off : Nat) :
    MonoSorted pool off ↔
      ∀ i j, i < j → j < (pool.getD off 0#32).toNat →
        (pool.getD (off + 1 + i) 0#32).toNat < (pool.getD (off + 1 + j) 0#32).toNat := by
  unfold MonoSorted symListAt; rw [List.pairwise_iff_getElem]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  exact ⟨fun h i j hij hj => h i j (by omega) hj hij,
    fun h i j _ hj hij => h i j hij hj⟩

public theorem monoSorted_of_le1 {pool : List (BitVec 32)} {off : Nat}
    (hlen : (pool.getD off 0#32).toNat ≤ 1) : MonoSorted pool off := by
  rw [monoSorted_iff]; intro i j hij hj; omega

public theorem monoSorted_two {pool : List (BitVec 32)} {off : Nat}
    (hlen : (pool.getD off 0#32).toNat = 2)
    (hlt : (pool.getD (off + 1) 0#32).toNat < (pool.getD (off + 2) 0#32).toNat) :
    MonoSorted pool off := by
  rw [monoSorted_iff]; intro i j hij hj
  have hi0 : i = 0 := by omega
  have hj1 : j = 1 := by omega
  subst hi0; subst hj1; simpa using hlt

public theorem sigOk_empty (pool tm : List (BitVec 32)) (ts : List (BitVec 64)) :
    SigOk pool tm ts 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)

private theorem foldl_add_init {α : Type} {w : Nat} (f : α → BitVec w) :
    ∀ (l : List α) (init : BitVec w),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0#w
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, BitVec.zero_add]
    rw [foldl_add_init f xs (init + f x), foldl_add_init f xs (f x), BitVec.add_assoc]

public theorem foldl_add_perm {α : Type} {w : Nat} (f : α → BitVec w) {l1 l2 : List α}
    (hp : l1.Perm l2) :
    l1.foldl (fun acc x => acc + f x) 0#w = l2.foldl (fun acc x => acc + f x) 0#w := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons, BitVec.zero_add]; rw [foldl_add_init, foldl_add_init f _ (f x), ih]
  | swap x y l =>
    simp only [List.foldl_cons, BitVec.zero_add]
    rw [foldl_add_init, foldl_add_init f l (f x + f y), BitVec.add_comm (f x) (f y)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

public theorem polyEvalRange_zero (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (lo : Nat) :
    polyEvalRange nOut σ pool mOff cl ch lo 0 = 0#nOut := rfl

public theorem polyEvalRange_succ (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (lo n : Nat) :
    polyEvalRange nOut σ pool mOff cl ch lo (n + 1) =
      polyEvalRange nOut σ pool mOff cl ch lo n +
        termEval nOut σ pool mOff cl ch (lo + n) := by
  simp only [polyEvalRange, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

public theorem polyEvalRange_add (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (lo a b : Nat) :
    polyEvalRange nOut σ pool mOff cl ch lo (a + b) =
      polyEvalRange nOut σ pool mOff cl ch lo a +
        polyEvalRange nOut σ pool mOff cl ch (lo + a) b := by
  induction b with
  | zero => simp [polyEvalRange_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, polyEvalRange_succ, polyEvalRange_succ, ih, BitVec.add_assoc,
      show lo + (a + b) = lo + a + b by omega]

public theorem polyEval_zero (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) :
    polyEval nOut σ pool mOff cl ch 0 = 0#nOut := rfl

public theorem polyEval_succ (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (n : Nat) :
    polyEval nOut σ pool mOff cl ch (n + 1) =
      polyEval nOut σ pool mOff cl ch n + termEval nOut σ pool mOff cl ch n := by
  simpa [polyEval] using polyEvalRange_succ nOut σ pool mOff cl ch 0 n

public theorem polyEvalIdxOf_nil (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (ix : List (BitVec 32)) (lo : Nat) :
    polyEvalIdxOf nOut σ pool mOff cl ch ix lo 0 = 0#nOut := rfl

public theorem polyEvalIdxOf_succ (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (ix : List (BitVec 32)) (lo n : Nat) :
    polyEvalIdxOf nOut σ pool mOff cl ch ix lo (n + 1) =
      polyEvalIdxOf nOut σ pool mOff cl ch ix lo n +
        termEval nOut σ pool mOff cl ch (ix.getD (lo + n) 0#32).toNat := by
  simp only [polyEvalIdxOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

public theorem polyEvalIdxOf_add (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (ix : List (BitVec 32)) (lo a b : Nat) :
    polyEvalIdxOf nOut σ pool mOff cl ch ix lo (a + b) =
      polyEvalIdxOf nOut σ pool mOff cl ch ix lo a +
        polyEvalIdxOf nOut σ pool mOff cl ch ix (lo + a) b := by
  induction b with
  | zero => simp [polyEvalIdxOf_nil]
  | succ b ih =>
    rw [← Nat.add_assoc, polyEvalIdxOf_succ, polyEvalIdxOf_succ, ih, BitVec.add_assoc,
      show lo + (a + b) = lo + a + b by omega]

/-! ## 6. Region Array & Heap Collapse Helpers -/

private theorem region_to_array_u8 {a : BitVec 64} (n : Nat) (hn : n ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a n f) : ∃ xs : List (BitVec 8), xs.length = n ∧ array (t := i8) a xs f :=
  region_to_array_bits (b := 1) a n (by omega) (by simpa using hf)

public theorem region_to_array_u32 {a : BitVec 64} (n : Nat) (hn : 4 * n ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a (4 * n) f) :
    ∃ xs : List (BitVec 32), xs.length = n ∧ array (t := i32) a xs f :=
  region_to_array_bits (b := 4) a n hn hf

public theorem region_to_array_u64 {a : BitVec 64} (n : Nat) (hn : 8 * n ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a (8 * n) f) : ∃ xs : List (BitVec 64), xs.length = n ∧ array64 a xs f :=
  region_to_array64 n hn hf

public theorem region_pop_alloc_u8 {w : BitVec 64} {top rem : Nat} {m : Mem 64} {R : Mem 64 → Prop}
    (n : Nat) (hfit : align8 top - top + n ≤ rem) (hle64 : rem ≤ 2 ^ 64)
    (h : (region (w + BitVec.ofNat 64 top) rem ⋆ R) m) :
    ∃ xs : List (BitVec 8), xs.length = n ∧
      (region (w + BitVec.ofNat 64 top) (align8 top - top) ⋆
       array (t := i8) (w + BitVec.ofNat 64 (align8 top)) xs ⋆
       region (w + BitVec.ofNat 64 (align8 top + n)) (rem - (align8 top - top + n)) ⋆ R) m := by
  have hge := align8_ge top
  have hsplit :
      (region (w + BitVec.ofNat 64 (align8 top)) n ⋆
       (region (w + BitVec.ofNat 64 top) (align8 top - top) ⋆
        region (w + BitVec.ofNat 64 (align8 top + n))
          (rem - (align8 top - top + n)) ⋆ R)) m := by
    have h1 := region_merge_eq (a := w + BitVec.ofNat 64 (align8 top)) (n1 := n)
      (n2 := rem - (align8 top - top + n)) (n := rem - (align8 top - top)) (by omega) (by omega)
    have h2 := region_merge_eq (a := w + BitVec.ofNat 64 top) (n1 := align8 top - top)
      (n2 := rem - (align8 top - top)) (n := rem) (by omega) hle64
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hge] at h2
    rw [← h2, ← h1] at h; fperm h
  obtain ⟨xs, hlen, h2⟩ := FC.sep_ex_l
    (Q := fun xs => array (t := i8) (w + BitVec.ofNat 64 (align8 top)) xs)
    (fun _ hr => region_to_array_u8 n (by omega) hr) hsplit
  exact ⟨xs, hlen, by fperm h2⟩

end LeanQbe.T.Examples.Arisca.Proofs.Lib
