/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure Helpers for Definition DM7a (`Proofs.Definition.M7Helpers`)

Bitvector arithmetic, `K6BufOk` preservation, and loop-invariant helpers (`PropKeep`, `AnaPost`,
`SolveKeep`, `CoreInv`) shared across the `9` M7 fallback K6 kitten-clone WP proofs
(`0` `Proof.*` imports, `0` `Src.*` imports, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Pure `BitVec` & `List` Helpers -/

public theorem m7_getD_eq {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    xs[i]?.getD 0#32 = xs[i] := by
  rw [List.getElem?_eq_getElem hi]; rfl

public theorem m7_get_congr {α : Type} {xs : List α} {i j : Nat}
    (hij : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst hij; rfl

public theorem m7_shl1_toNat {x : BitVec 32} {n : Nat}
    (hx : x.toNat < n) (hn : 2 * n ≤ 2 ^ 32) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

public theorem m7_shl1_or1_toNat {x : BitVec 32} {n : Nat}
    (hx : x.toNat < n) (hn : 2 * n ≤ 2 ^ 32) :
    ((x <<< (1 : Nat)) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have h0 := m7_shl1_toNat hx hn
  rw [BitVec.toNat_or, h0, show (1#32 : BitVec 32).toNat = 1 from rfl]
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp [Nat.mul_mod_right, show (2 * x.toNat + 1) % 2 = 1 by omega]
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [Nat.mul_add_div (by omega : 0 < 2)]

public theorem m7_shr1_toNat (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem m7_xor1_lt {n : Nat} (x : BitVec 32) (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  have h1 : (x ^^^ 1#32).toNat = if x.toNat % 2 = 0 then x.toNat + 1 else x.toNat - 1 := by
    rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
      split
      · next he =>
        simp only [Nat.testBit_zero, show x.toNat % 2 = 0 from he,
          show (x.toNat + 1) % 2 = 1 by omega]; decide
      · next ho =>
        simp only [Nat.testBit_zero, show x.toNat % 2 = 1 by omega,
          show (x.toNat - 1) % 2 = 0 by omega]; decide
    | succ j =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]
      split
      · next he =>
        have hdiv : (x.toNat + 1) / 2 = x.toNat / 2 := by omega
        rw [Nat.testBit_succ, hdiv]; simp
      · next ho =>
        have hdiv : (x.toNat - 1) / 2 = x.toNat / 2 := by omega
        rw [Nat.testBit_succ, hdiv]; simp
  rw [h1]; split <;> omega

public theorem m7_and_ffff_toNat (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat = x.toNat % 65536 := by
  rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem m7_and_ffff_lt (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat < 65536 := by
  rw [m7_and_ffff_toNat]; exact Nat.mod_lt _ (by decide)

public theorem m7_and_7fffffff_toNat (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem m7_and1_le (x : BitVec 32) : (x &&& 1#32).toNat ≤ 1 := by
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

public theorem m7_and1_xor1_le (x : BitVec 32) : ((x &&& 1#32) ^^^ 1#32).toNat ≤ 1 := by
  have h := m7_and1_le x
  have hlt : (x &&& 1#32).toNat < 2 * 1 := by omega
  have hx := m7_xor1_lt (n := 1) (x &&& 1#32) hlt
  omega

public theorem m7_sub1_toNat {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega

public theorem m7_sub1_64_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega

public theorem m7_add_toNat {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem m7_mul4_div4 (x : BitVec 32) :
    (BitVec.setWidth 64 x * 4#64).toNat / 4 = x.toNat := by
  rw [bv32_setWidth64_mul4_toNat]; omega

public theorem m7_km_core_clear_pres (m : BitVec 32) :
    ((m &&& ~~~0x80000000#32) &&& 0xFFFF#32 = m &&& 0xFFFF#32) ∧
    ((m &&& ~~~0x80000000#32) &&& 0x40000000#32 = m &&& 0x40000000#32) := by
  constructor <;> rw [BitVec.and_assoc] <;> rfl

public theorem m7_km_core_or_pres (m : BitVec 32) :
    ((m ||| 0x80000000#32) &&& 0xFFFF#32 = m &&& 0xFFFF#32) ∧
    ((m ||| 0x80000000#32) &&& 0x40000000#32 = m &&& 0x40000000#32) := by
  constructor <;> rw [BitVec.and_or_distrib_right] <;>
    simp [show (0x80000000#32 &&& 0xFFFF#32) = 0#32 from rfl,
          show (0x80000000#32 &&& 0x40000000#32) = 0#32 from rfl]

public theorem m7_or_lrn_and_ffff {lsz : BitVec 32} (h : lsz.toNat < 65536) :
    ((lsz ||| 0x40000000#32) &&& 0xFFFF#32) = lsz := by
  rw [BitVec.and_or_distrib_right,
    show (0x40000000#32 &&& 0xFFFF#32) = 0#32 from rfl, BitVec.or_zero]
  exact BitVec.eq_of_toNat_eq (by rw [m7_and_ffff_toNat, Nat.mod_eq_of_lt h])

/-! ## 2. `K6BufOk` Preservation Helpers -/

public theorem k6BufOk_clause_ok {slab : List (BitVec 32)} (h : K6BufOk slab)
    {cid : Nat} (hcid : cid < (slab[khNc]?.getD 0#32).toNat) :
    let off := (slab[1888 + cid]?.getD 0#32).toNat
    let cm := slab[2144 + cid]?.getD 0#32
    let sz := (cm &&& 0xFFFF#32).toNat
    let aux := (slab[2400 + cid]?.getD 0#32).toNat
    let acap := (slab[khAcap]?.getD 0#32).toNat
    off + sz ≤ acap ∧ ((cm &&& 0x40000000#32) ≠ 0#32 → off + sz + aux ≤ acap) :=
  h.2.2.2.2 cid hcid

public theorem k6BufOk_of_frame {slab slab' : List (BitVec 32)} (h : K6BufOk slab)
    (hlen : slab'.length = slab.length)
    (hpres : ∀ idx < slab.length,
      (idx = 1 ∨ idx = 14 ∨ idx = 15 ∨ (1888 ≤ idx ∧ idx < 2656)) →
      slab'[idx]? = slab[idx]?) :
    K6BufOk slab' := by
  have hge := k6BufOk_base_ge h
  have hnc_le := k6BufOk_nc_le h
  refine k6BufOk_of_pres h hlen
    (hpres 1 (by omega) (by omega))
    (hpres 14 (by omega) (by omega))
    (hpres 15 (by omega) (by omega)) ?_
  intro cid hcid
  have h1 := hpres (1888 + cid) (by omega) (by omega)
  have h2 := hpres (2144 + cid) (by omega) (by omega)
  have h3 := hpres (2400 + cid) (by omega) (by omega)
  exact ⟨h1, by rw [h2], by rw [h2], h3⟩

public theorem k6BufOk_set_core_meta {slab : List (BitVec 32)} (h : K6BufOk slab)
    {cid : Nat} (hcid : cid < 256) {v : BitVec 32}
    (hsz : (v &&& 0xFFFF#32) = ((slab[2144 + cid]?.getD 0#32) &&& 0xFFFF#32))
    (hlrn : (v &&& 0x40000000#32) = ((slab[2144 + cid]?.getD 0#32) &&& 0x40000000#32)) :
    K6BufOk (slab.set (2144 + cid) v) := by
  have hge := k6BufOk_base_ge h
  have hnc_le := k6BufOk_nc_le h
  refine k6BufOk_of_pres h List.length_set
    (List.getElem?_set_ne (by unfold khNc; omega))
    (List.getElem?_set_ne (by unfold khAlen; omega))
    (List.getElem?_set_ne (by unfold khAcap; omega)) ?_
  intro j hj_lt
  refine ⟨List.getElem?_set_ne (by omega), ?_, ?_, List.getElem?_set_ne (by omega)⟩
  · by_cases hj : j = cid
    · subst hj; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hsz
    · rw [List.getElem?_set_ne (by omega)]
  · by_cases hj : j = cid
    · subst hj; rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hlrn
    · rw [List.getElem?_set_ne (by omega)]

public theorem k6BufOk_set_safe {slab : List (BitVec 32)} (h : K6BufOk slab)
    {idx : Nat} (hidx : idx ≠ 1 ∧ idx ≠ 14 ∧ idx ≠ 15 ∧ ¬(1888 ≤ idx ∧ idx < 2656))
    (v : BitVec 32) :
    K6BufOk (slab.set idx v) :=
  k6BufOk_of_frame h List.length_set fun j _ hj =>
    List.getElem?_set_ne (by rcases hj with rfl | rfl | rfl | ⟨_, _⟩ <;> omega)

/-! ## 3. `PropKeep` Invariant (Propagate & Analyze) -/

/-- Invariant preserving `K6BufOk`, length, `{0, 1, 2, 14, 15}`, and `[1888, 2656)`. -/
@[expose] public def PropKeep (kbuf kb : List (BitVec 32)) : Prop :=
  K6BufOk kb ∧ kb.length = kbuf.length ∧
  kb[0]? = kbuf[0]? ∧ kb[1]? = kbuf[1]? ∧ kb[2]? = kbuf[2]? ∧
  kb[14]? = kbuf[14]? ∧ kb[15]? = kbuf[15]? ∧
  (∀ cid < 256,
    kb[1888 + cid]? = kbuf[1888 + cid]? ∧
    kb[2144 + cid]? = kbuf[2144 + cid]? ∧
    kb[2400 + cid]? = kbuf[2400 + cid]?)

public theorem propKeep_refl {kbuf : List (BitVec 32)} (hok : K6BufOk kbuf) :
    PropKeep kbuf kbuf :=
  ⟨hok, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

public theorem propKeep_of_frame {kbuf kb kb' : List (BitVec 32)}
    (hpk : PropKeep kbuf kb) (hlen : kb'.length = kb.length)
    (hpres : ∀ idx < kb.length,
      (idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 14 ∨ idx = 15 ∨ (1888 ≤ idx ∧ idx < 2656)) →
      kb'[idx]? = kb[idx]?) :
    PropKeep kbuf kb' := by
  have hge := k6BufOk_base_ge hpk.1
  refine ⟨k6BufOk_of_frame hpk.1 hlen (fun idx hi hor =>
    hpres idx hi (by rcases hor with rfl | rfl | rfl | ⟨_, _⟩ <;> omega)),
    hlen.trans hpk.2.1, ?_, ?_, ?_, ?_, ?_, fun cid hcid => ⟨?_, ?_, ?_⟩⟩
  · rw [hpres 0 (by omega) (by omega)]; exact hpk.2.2.1
  · rw [hpres 1 (by omega) (by omega)]; exact hpk.2.2.2.1
  · rw [hpres 2 (by omega) (by omega)]; exact hpk.2.2.2.2.1
  · rw [hpres 14 (by omega) (by omega)]; exact hpk.2.2.2.2.2.1
  · rw [hpres 15 (by omega) (by omega)]; exact hpk.2.2.2.2.2.2.1
  · rw [hpres (1888 + cid) (by omega) (by omega)]; exact (hpk.2.2.2.2.2.2.2 cid hcid).1
  · rw [hpres (2144 + cid) (by omega) (by omega)]; exact (hpk.2.2.2.2.2.2.2 cid hcid).2.1
  · rw [hpres (2400 + cid) (by omega) (by omega)]; exact (hpk.2.2.2.2.2.2.2 cid hcid).2.2

public theorem propKeep_set {kbuf kb : List (BitVec 32)} (hpk : PropKeep kbuf kb) {idx : Nat}
    (hidx : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 2 ∧ idx ≠ 14 ∧ idx ≠ 15 ∧ ¬(1888 ≤ idx ∧ idx < 2656))
    (val : BitVec 32) :
    PropKeep kbuf (kb.set idx val) :=
  propKeep_of_frame hpk List.length_set fun j _ hj =>
    List.getElem?_set_ne (by rcases hj with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ <;> omega)

public theorem propKeep_of_assign {kbuf kb kb' : List (BitVec 32)}
    (hpk : PropKeep kbuf kb) (hlen : kb'.length = kb.length)
    (hpres : ∀ idx < kb.length, idx ≠ khTrlEnd → idx ≠ khUnass → (idx < 32 ∨ 480 ≤ idx) →
      (idx < 608 ∨ 736 ≤ idx) → kb'[idx]? = kb[idx]?) :
    PropKeep kbuf kb' :=
  propKeep_of_frame hpk hlen fun idx hi hor => by
    unfold khTrlEnd khUnass at hpres
    exact hpres idx hi
      (by rcases hor with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ <;> omega)
      (by rcases hor with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ <;> omega)
      (by rcases hor with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ <;> omega)
      (by rcases hor with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ <;> omega)

public theorem propKeep_of_mtf {kbuf kb kb' : List (BitVec 32)} (hk : PropKeep kbuf kb)
    (hlen : kb'.length = kb.length)
    (hkeep : ∀ idx < kb.length, idx ≠ khQfirst → idx ≠ khQlast → idx ≠ khQsearch → idx ≠ khQstamp →
      (idx < 160 ∨ 352 ≤ idx) → kb'[idx]? = kb[idx]?) :
    PropKeep kbuf kb' := by
  unfold khQfirst khQlast khQsearch khQstamp at hkeep
  exact propKeep_of_frame hk hlen fun idx hi hor => by
    rcases hor with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ <;>
      exact hkeep _ hi (by omega) (by omega) (by omega) (by omega) (by omega)

public theorem propKeep_of_ana_cl {kbuf kb kb' : List (BitVec 32)} (hk : PropKeep kbuf kb)
    (hlen : kb'.length = kb.length)
    (hkeep : ∀ idx < kb.length, idx ≠ khNana → idx ≠ khNkl → idx ≠ khNres → idx ≠ khOpen →
      (idx < 416 ∨ 608 ≤ idx) → (idx < 2784 ∨ 2912 ≤ idx) → kb'[idx]? = kb[idx]?) :
    PropKeep kbuf kb' := by
  unfold khNana khNkl khNres khOpen at hkeep
  exact propKeep_of_frame hk hlen fun idx hi hor => by
    rcases hor with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ <;>
      exact hkeep _ hi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

public theorem propKeep_of_backtrack {kbuf kb kb' : List (BitVec 32)} (hk : PropKeep kbuf kb)
    (hlen : kb'.length = kb.length)
    (hkeep : ∀ idx < kb.length, idx ≠ khLvl → idx ≠ khProp → idx ≠ khTrlEnd → idx ≠ khUnass →
      idx ≠ khQsearch → (idx < 32 ∨ 160 ≤ idx) → (idx < 608 ∨ 736 ≤ idx) →
      kb'[idx]? = kb[idx]?) :
    PropKeep kbuf kb' := by
  unfold khLvl khProp khTrlEnd khUnass khQsearch at hkeep
  exact propKeep_of_frame hk hlen fun idx hi hor => by
    rcases hor with rfl | rfl | rfl | rfl | rfl | ⟨_, _⟩ <;>
      exact hkeep _ hi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## 4. `AnaPost` & Learned-Clause Append (Analyze) -/

/-- Postcondition summary for `kissat_def_kitten_analyze_fallback`. -/
@[expose] public def AnaPost (kbuf kb : List (BitVec 32)) : Prop :=
  K6BufOk kb ∧ kb.length = kbuf.length ∧ kb[0]? = kbuf[0]? ∧
  kb[2]? = kbuf[2]? ∧ kb[15]? = kbuf[15]? ∧
  (kbuf[1]?.getD 0#32).toNat ≤ (kb[1]?.getD 0#32).toNat

public theorem anaPost_of_propKeep {kbuf kb : List (BitVec 32)} (hk : PropKeep kbuf kb) :
    AnaPost kbuf kb :=
  ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.2.1, by rw [hk.2.2.2.1]; exact Nat.le_refl _⟩

public theorem anaPost_of_watch {kbuf kb kb' : List (BitVec 32)} (hs : AnaPost kbuf kb)
    (hlen : kb'.length = kb.length)
    (hkeep : ∀ idx < kb.length, (idx < 736 ∨ 1888 ≤ idx) → kb'[idx]? = kb[idx]?) :
    AnaPost kbuf kb' := by
  have hb := k6BufOk_base_ge hs.1
  have hok := k6BufOk_of_frame hs.1 hlen fun idx _ hor => by
    rcases hor with rfl | rfl | rfl | ⟨_, _⟩
    · exact hkeep 1 (by omega) (Or.inl (by decide))
    · exact hkeep 14 (by omega) (Or.inl (by decide))
    · exact hkeep 15 (by omega) (Or.inl (by decide))
    · exact hkeep idx (by omega) (Or.inr (by omega))
  refine ⟨hok, hlen.trans hs.2.1, (hkeep 0 (by omega) (Or.inl (by decide))).trans hs.2.2.1,
    (hkeep 2 (by omega) (Or.inl (by decide))).trans hs.2.2.2.1,
    (hkeep 15 (by omega) (Or.inl (by decide))).trans hs.2.2.2.2.1, ?_⟩
  rw [hkeep 1 (by omega) (Or.inl (by decide))]; exact hs.2.2.2.2.2

public theorem anaPost_of_assign {kbuf kb kb' : List (BitVec 32)} (hs : AnaPost kbuf kb)
    (hlen : kb'.length = kb.length)
    (hkeep : ∀ idx < kb.length, idx ≠ khTrlEnd → idx ≠ khUnass → (idx < 32 ∨ 480 ≤ idx) →
      (idx < 608 ∨ 736 ≤ idx) → kb'[idx]? = kb[idx]?) :
    AnaPost kbuf kb' := by
  unfold khTrlEnd khUnass at hkeep
  have hb := k6BufOk_base_ge hs.1
  have hok := k6BufOk_of_frame hs.1 hlen fun idx _ hor => by
    rcases hor with rfl | rfl | rfl | ⟨_, _⟩
    · exact hkeep 1 (by omega) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    · exact hkeep 14 (by omega) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    · exact hkeep 15 (by omega) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    · exact hkeep idx (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  have hk0 := hkeep 0 (by omega) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have hk1 := hkeep 1 (by omega) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have hk2 := hkeep 2 (by omega) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have hk15 := hkeep 15 (by omega) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  refine ⟨hok, hlen.trans hs.2.1, hk0.trans hs.2.2.1, hk2.trans hs.2.2.2.1,
    hk15.trans hs.2.2.2.2.1, ?_⟩
  rw [hk1]; exact hs.2.2.2.2.2

public theorem analyze_append_anaPost {kbuf kb : List (BitVec 32)} (hk : PropKeep kbuf kb)
    {nc_old alen lsz n_ant : BitVec 32}
    (hnc_eq : kb[1]?.getD 0#32 = nc_old) (hnc_lt : nc_old.toNat < 256)
    (hl_le : lsz.toNat ≤ 64) (ha_le : n_ant.toNat ≤ 128)
    (hfit : alen.toNat + lsz.toNat + n_ant.toNat ≤ (kb[15]?.getD 0#32).toNat) :
    let kb1 := kb.set 14 (alen + lsz + n_ant)
    let kb2 := kb1.set (1888 + nc_old.toNat) alen
    let kb3 := kb2.set (2144 + nc_old.toNat) (lsz ||| 0x40000000#32)
    let kb4 := kb3.set (2400 + nc_old.toNat) n_ant
    let kb5 := kb4.set 1 (nc_old + 1#32)
    AnaPost kbuf kb5 := by
  intro kb1 kb2 kb3 kb4 kb5
  have hok := hk.1
  have hle := k6BufOk_base_ge hok
  have hfit0 := k6BufOk_acap_fit hok
  have hlt28 := k6BufOk_len_lt hok
  have hnc1 : (nc_old + 1#32).toNat = nc_old.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hal_add : (alen + lsz + n_ant).toNat = alen.toNat + lsz.toNat + n_ant.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hk15 : kb5[15]? = kb[15]? := by
    dsimp only [kb5, kb4, kb3, kb2, kb1]; repeat rw [List.getElem?_set_ne (by omega)]
  have hk1 : kb5[1]? = some (nc_old + 1#32) := by
    dsimp only [kb5, kb4, kb3, kb2, kb1]
    apply List.getElem?_set_self; simp [List.length_set]; omega
  have hk14 : kb5[14]? = some (alen + lsz + n_ant) := by
    dsimp only [kb5, kb4, kb3, kb2, kb1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    apply List.getElem?_set_self; omega
  have hk0 : kb5[0]? = kb[0]? := by
    dsimp only [kb5, kb4, kb3, kb2, kb1]; repeat rw [List.getElem?_set_ne (by omega)]
  have hk2 : kb5[2]? = kb[2]? := by
    dsimp only [kb5, kb4, kb3, kb2, kb1]; repeat rw [List.getElem?_set_ne (by omega)]
  have hlen5 : kb5.length = kb.length := by simp [kb5, kb4, kb3, kb2, kb1, List.length_set]
  have hok5 : K6BufOk kb5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show 2912 + (kb5[khAcap]?.getD 0#32).toNat ≤ kb5.length
      unfold khAcap; rw [hlen5, hk15]; exact hfit0
    · rw [hlen5]; exact hlt28
    · show (kb5[khNc]?.getD 0#32).toNat ≤ 256
      unfold khNc; rw [hk1, Option.getD_some, hnc1]; omega
    · show (kb5[khAlen]?.getD 0#32).toNat ≤ (kb5[khAcap]?.getD 0#32).toNat
      unfold khAlen khAcap; rw [hk14, hk15, Option.getD_some, hal_add]; exact hfit
    · intro cid hcid
      dsimp only [khNc, khAcap] at hcid ⊢
      rw [hk1, Option.getD_some, hnc1] at hcid
      by_cases hcur : cid = nc_old.toNat
      · subst hcur
        have ho_c : kb5[1888 + nc_old.toNat]? = some alen := by
          dsimp only [kb5, kb4, kb3, kb2, kb1]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]
          apply List.getElem?_set_self; simp [List.length_set]; omega
        have hm_c : kb5[2144 + nc_old.toNat]? = some (lsz ||| 0x40000000#32) := by
          dsimp only [kb5, kb4, kb3, kb2, kb1]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          apply List.getElem?_set_self; simp [List.length_set]; omega
        have ha_c : kb5[2400 + nc_old.toNat]? = some n_ant := by
          dsimp only [kb5, kb4, kb3, kb2, kb1]
          rw [List.getElem?_set_ne (by omega)]
          apply List.getElem?_set_self; simp [List.length_set]; omega
        have hsz_msk := m7_or_lrn_and_ffff (lsz := lsz) (by omega)
        rw [ho_c, hm_c, ha_c, hk15]
        simp only [Option.getD_some, hsz_msk]
        exact ⟨by omega, fun _ => by omega⟩
      · have hcid_lt : cid < (kb[khNc]?.getD 0#32).toNat := by unfold khNc; rw [hnc_eq]; omega
        have ho_c : kb5[1888 + cid]? = kb[1888 + cid]? := by
          dsimp only [kb5, kb4, kb3, kb2, kb1]; repeat rw [List.getElem?_set_ne (by omega)]
        have hm_c : kb5[2144 + cid]? = kb[2144 + cid]? := by
          dsimp only [kb5, kb4, kb3, kb2, kb1]; repeat rw [List.getElem?_set_ne (by omega)]
        have ha_c : kb5[2400 + cid]? = kb[2400 + cid]? := by
          dsimp only [kb5, kb4, kb3, kb2, kb1]; repeat rw [List.getElem?_set_ne (by omega)]
        rw [ho_c, hm_c, ha_c, hk15]
        exact k6BufOk_clause_ok hok hcid_lt
  refine ⟨hok5, hlen5.trans hk.2.1, hk0.trans hk.2.2.1, hk2.trans hk.2.2.2.2.1,
    hk15.trans hk.2.2.2.2.2.2.1, ?_⟩
  rw [← hk.2.2.2.1, hnc_eq, hk1, Option.getD_some, hnc1]; omega

/-! ## 5. `SolveKeep` Invariant (Solve) -/

/-- Solve-loop invariant preserving `K6BufOk`, length, `nv`, monotonic `nc`, `orig_nc`, `acap`. -/
@[expose] public def SolveKeep (kbuf kb : List (BitVec 32)) : Prop :=
  K6BufOk kb ∧ kb.length = kbuf.length ∧ kb[0]? = kbuf[0]? ∧
  (kbuf[1]?.getD 0#32).toNat ≤ (kb[1]?.getD 0#32).toNat ∧
  kb[2]? = kbuf[2]? ∧ kb[15]? = kbuf[15]?

public theorem solveKeep_refl {kbuf : List (BitVec 32)} (h : K6BufOk kbuf) :
    SolveKeep kbuf kbuf :=
  ⟨h, rfl, rfl, Nat.le_refl _, rfl, rfl⟩

public theorem solveKeep_of_set {kbuf kb : List (BitVec 32)} (hs : SolveKeep kbuf kb)
    {idx : Nat} (hidx : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 2 ∧ idx ≠ 14 ∧ idx ≠ 15 ∧
      ¬(1888 ≤ idx ∧ idx < 2656)) (v : BitVec 32) :
    SolveKeep kbuf (kb.set idx v) := by
  refine ⟨k6BufOk_set_safe hs.1 ⟨hidx.2.1, hidx.2.2.2.1, hidx.2.2.2.2.1, hidx.2.2.2.2.2⟩ v,
    List.length_set.trans hs.2.1, (List.getElem?_set_ne hidx.1).trans hs.2.2.1, ?_,
    (List.getElem?_set_ne hidx.2.2.1).trans hs.2.2.2.2.1,
    (List.getElem?_set_ne hidx.2.2.2.2.1).trans hs.2.2.2.2.2⟩
  rw [List.getElem?_set_ne hidx.2.1]; exact hs.2.2.2.1

public theorem solveKeep_of_backtrack {kbuf kb kb' : List (BitVec 32)} (hs : SolveKeep kbuf kb)
    (hlen : kb'.length = kb.length)
    (hkeep : ∀ idx < kb.length, idx ≠ khLvl → idx ≠ khProp → idx ≠ khTrlEnd → idx ≠ khUnass →
      idx ≠ khQsearch → (idx < 32 ∨ 160 ≤ idx) → (idx < 608 ∨ 736 ≤ idx) →
      kb'[idx]? = kb[idx]?) :
    SolveKeep kbuf kb' := by
  unfold khLvl khProp khTrlEnd khUnass khQsearch at hkeep
  have hb := k6BufOk_base_ge hs.1
  have hk_at : ∀ idx, idx < 16 → idx ≠ 3 → idx ≠ 4 → idx ≠ 5 → idx ≠ 6 → idx ≠ 10 →
      kb'[idx]? = kb[idx]? :=
    fun idx hi h3 h4 h5 h6 h10 =>
      hkeep idx (by omega) h3 h4 h5 h6 h10 (Or.inl (by omega)) (Or.inl (by omega))
  have hok := k6BufOk_of_frame hs.1 hlen fun idx _ hor => by
    rcases hor with rfl | rfl | rfl | ⟨_, _⟩
    · exact hk_at 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hk_at 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hk_at 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hkeep idx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (Or.inr (by omega))
  refine ⟨hok, hlen.trans hs.2.1,
    (hk_at 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hs.2.2.1, ?_,
    (hk_at 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hs.2.2.2.2.1,
    (hk_at 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hs.2.2.2.2.2⟩
  rw [hk_at 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact hs.2.2.2.1

public theorem solveKeep_of_assign {kbuf kb kb' : List (BitVec 32)} (hs : SolveKeep kbuf kb)
    (hlen : kb'.length = kb.length)
    (hkeep : ∀ idx < kb.length, idx ≠ khTrlEnd → idx ≠ khUnass → (idx < 32 ∨ 480 ≤ idx) →
      (idx < 608 ∨ 736 ≤ idx) → kb'[idx]? = kb[idx]?) :
    SolveKeep kbuf kb' := by
  unfold khTrlEnd khUnass at hkeep
  have hb := k6BufOk_base_ge hs.1
  have hk_at : ∀ idx, idx < 16 → idx ≠ 5 → idx ≠ 6 → kb'[idx]? = kb[idx]? :=
    fun idx hi h5 h6 => hkeep idx (by omega) h5 h6 (Or.inl (by omega)) (Or.inl (by omega))
  have hok := k6BufOk_of_frame hs.1 hlen fun idx _ hor => by
    rcases hor with rfl | rfl | rfl | ⟨_, _⟩
    · exact hk_at 1 (by decide) (by decide) (by decide)
    · exact hk_at 14 (by decide) (by decide) (by decide)
    · exact hk_at 15 (by decide) (by decide) (by decide)
    · exact hkeep idx (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  refine ⟨hok, hlen.trans hs.2.1,
    (hk_at 0 (by decide) (by decide) (by decide)).trans hs.2.2.1, ?_,
    (hk_at 2 (by decide) (by decide) (by decide)).trans hs.2.2.2.2.1,
    (hk_at 15 (by decide) (by decide) (by decide)).trans hs.2.2.2.2.2⟩
  rw [hk_at 1 (by decide) (by decide) (by decide)]; exact hs.2.2.2.1

public theorem solveKeep_of_prop {kbuf kb kb' : List (BitVec 32)} (hs : SolveKeep kbuf kb)
    (hok : K6BufOk kb') (hlen : kb'.length = kb.length)
    (h0 : kb'[khNv]? = kb[khNv]?) (h1 : kb'[khNc]? = kb[khNc]?)
    (h2 : kb'[khOrigNc]? = kb[khOrigNc]?) (h15 : kb'[khAcap]? = kb[khAcap]?) :
    SolveKeep kbuf kb' :=
  ⟨hok, hlen.trans hs.2.1, h0.trans hs.2.2.1,
    by rw [show kb'[1]? = kb[1]? from h1]; exact hs.2.2.2.1,
    h2.trans hs.2.2.2.2.1, h15.trans hs.2.2.2.2.2⟩

public theorem solveKeep_of_analyze {kbuf kb kb' : List (BitVec 32)} (hs : SolveKeep kbuf kb)
    (hok : K6BufOk kb') (hlen : kb'.length = kb.length)
    (h0 : kb'[khNv]? = kb[khNv]?) (h2 : kb'[khOrigNc]? = kb[khOrigNc]?)
    (h15 : kb'[khAcap]? = kb[khAcap]?)
    (h1 : (kb[khNc]?.getD 0#32).toNat ≤ (kb'[khNc]?.getD 0#32).toNat) :
    SolveKeep kbuf kb' :=
  ⟨hok, hlen.trans hs.2.1, h0.trans hs.2.2.1, Nat.le_trans hs.2.2.2.1 h1,
    h2.trans hs.2.2.2.2.1, h15.trans hs.2.2.2.2.2⟩

/-! ## 6. `CoreInv` Invariant (Core) -/

/-- Invariant maintained throughout `kissat_def_kitten_core_fallback`. -/
@[expose] public def CoreInv (kbuf : List (BitVec 32)) (nc : BitVec 32)
    (kb : List (BitVec 32)) : Prop :=
  K6BufOk kb ∧ kb.length = kbuf.length ∧
  (∀ idx < kbuf.length, (idx < 416 ∨ (480 ≤ idx ∧ idx < 2144) ∨ 2400 ≤ idx) →
    kb[idx]? = kbuf[idx]?) ∧
  (∀ cid < nc.toNat,
    let m0 := kbuf[2144 + cid]?.getD 0#32
    let m1 := kb[2144 + cid]?.getD 0#32
    (m1 &&& 0xFFFF#32) = (m0 &&& 0xFFFF#32) ∧
      (m1 &&& 0x40000000#32) = (m0 &&& 0x40000000#32))

public theorem coreInv_refl {kbuf : List (BitVec 32)} {nc : BitVec 32} (h : K6BufOk kbuf) :
    CoreInv kbuf nc kbuf :=
  ⟨h, rfl, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

public theorem coreInv_set_meta {kbuf : List (BitVec 32)} {nc : BitVec 32}
    (hnc_le : nc.toNat ≤ 256) {kb : List (BitVec 32)} (hik : CoreInv kbuf nc kb)
    {cid : Nat} (hcid : cid < nc.toNat) {v : BitVec 32}
    (hsz : (v &&& 0xFFFF#32) = ((kb[2144 + cid]?.getD 0#32) &&& 0xFFFF#32))
    (hlrn : (v &&& 0x40000000#32) = ((kb[2144 + cid]?.getD 0#32) &&& 0x40000000#32)) :
    CoreInv kbuf nc (kb.set (2144 + cid) v) := by
  refine ⟨k6BufOk_set_core_meta hik.1 (by omega) hsz hlrn, by simp [hik.2.1],
    fun idx hi hor => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hik.2.2.1 idx hi hor
  · by_cases heq : j = cid
    · subst heq
      have hk_l : 2144 + j < kb.length := by have := k6BufOk_base_ge hik.1; omega
      dsimp only
      rw [List.getElem?_set_self hk_l, Option.getD_some, hsz, hlrn]
      exact hik.2.2.2 j hj
    · rw [List.getElem?_set_ne (by omega)]; exact hik.2.2.2 j hj

public theorem coreInv_set_flags {kbuf : List (BitVec 32)} {nc : BitVec 32}
    {kb : List (BitVec 32)} (hik : CoreInv kbuf nc kb)
    {v : Nat} (hv : v < 64) (val : BitVec 32) :
    CoreInv kbuf nc (kb.set (416 + v) val) := by
  refine ⟨k6BufOk_set_safe hik.1 ⟨by omega, by omega, by omega, by omega⟩ val,
    by simp [hik.2.1], fun idx hi hor => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hik.2.2.1 idx hi hor
  · rw [List.getElem?_set_ne (by omega)]; exact hik.2.2.2 j hj

end LeanQbe.T.Examples.Kissat.Proofs.Definition
