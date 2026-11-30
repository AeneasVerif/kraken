/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared Pure Helpers for `Proofs.Compact` (`Proofs.Compact.Basic`)

Pure `BitVec` indexing, shift/width arithmetic, and slice-permutation lemmas shared across
`Proofs/Compact/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open LeanQbe.T

/-! ## 1. Pure `BitVec` Arithmetic & Indexing Bridges -/

public theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]

public theorem bv64_shr1_toNat (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem bv64_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat := by
  change (x <<< (1 : Nat)).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem bv64_shl1_add1_toNat {x : BitVec 64} (h : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< 1#64 + 1#64).toNat = 2 * x.toNat + 1 := by
  have h2 := bv64_shl1_toNat (by omega : 2 * x.toNat < 2 ^ 64)
  rw [BitVec.toNat_add, h2, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem bv64_shl1_add2_toNat {x : BitVec 64} (h : 2 * x.toNat + 2 < 2 ^ 64) :
    (x <<< 1#64 + 1#64 + 1#64).toNat = 2 * x.toNat + 2 := by
  have h1 := bv64_shl1_add1_toNat (by omega : 2 * x.toNat + 1 < 2 ^ 64)
  rw [BitVec.toNat_add, h1, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_setWidth32_eq_ofNat {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    x.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, bv32_ofNat_toNat h, Nat.mod_eq_of_lt h]

public theorem bv64_mul4_div4 {k : BitVec 64} (hk : k.toNat < 2 ^ 62) :
    (k * 4#64).toNat / 4 = k.toNat := by
  have hm : (k * 4#64).toNat = 4 * k.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [hm]; omega

public theorem bv64_mul4_mod4 {k : BitVec 64} (hk : k.toNat < 2 ^ 62) :
    (k * 4#64).toNat % 4 = 0 := by
  have hm : (k * 4#64).toNat = 4 * k.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [hm]; omega

public theorem bv64_mul8_div8 {k : BitVec 64} (hk : k.toNat < 2 ^ 61) :
    (k * 8#64).toNat / 8 = k.toNat := by
  have hm : (k * 8#64).toNat = 8 * k.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [hm]; omega

public theorem bv64_mul8_mod8 {k : BitVec 64} (hk : k.toNat < 2 ^ 61) :
    (k * 8#64).toNat % 8 = 0 := by
  have hm : (k * 8#64).toNat = 8 * k.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [hm]; omega

/-! ## 2. Slice Permutation & In-Place Set Helpers -/

public theorem slice_swap_perm {α : Type} {ws ws0 : List α} {n root ch : Nat}
    (hr : root < n) (hc : ch < n) (hlen : ws.length = ws0.length)
    (hws_len : n ≤ ws0.length)
    (hhi : ∀ k, n ≤ k → ws[k]? = ws0[k]?)
    (hlo : ∀ k, k < n → ∃ j, j < n ∧ ws[k]? = ws0[j]?) :
    let vr := ws[root]'(by omega)
    let vc := ws[ch]'(by omega)
    let ws' := (ws.set root vc).set ch vr
    ws'.length = ws0.length ∧
    (∀ k, n ≤ k → ws'[k]? = ws0[k]?) ∧
    (∀ k, k < n → ∃ j, j < n ∧ ws'[k]? = ws0[j]?) := by
  intro vr vc ws'
  refine ⟨by simp [ws', hlen], fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [ws']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hhi k hk
  · dsimp only [ws']
    by_cases hkc : k = ch
    · subst hkc
      rw [List.getElem?_set_self (by simp [hlen]; omega)]
      obtain ⟨j, hj, hj_eq⟩ := hlo root hr
      refine ⟨j, hj, ?_⟩
      rw [← hj_eq, List.getElem?_eq_getElem (by omega)]
    · rw [List.getElem?_set_ne (Ne.symm hkc)]
      by_cases hkr : k = root
      · subst hkr
        rw [List.getElem?_set_self (by omega)]
        obtain ⟨j, hj, hj_eq⟩ := hlo ch hc
        refine ⟨j, hj, ?_⟩
        rw [← hj_eq, List.getElem?_eq_getElem (by omega)]
      · rw [List.getElem?_set_ne (Ne.symm hkr)]
        exact hlo k hk

public theorem slice_set_lo_pres {α : Type} {ws ws0 : List α} {n dst : Nat} {v : α}
    (hd : dst < n) (hn : n ≤ ws.length) (hv : ∃ j, j < n ∧ some v = ws0[j]?)
    (hlen : ws.length = ws0.length)
    (hhi : ∀ k, n ≤ k → ws[k]? = ws0[k]?)
    (hlo : ∀ k, k < n → ∃ j, j < n ∧ ws[k]? = ws0[j]?) :
    (ws.set dst v).length = ws0.length ∧
    (∀ k, n ≤ k → (ws.set dst v)[k]? = ws0[k]?) ∧
    (∀ k, k < n → ∃ j, j < n ∧ (ws.set dst v)[k]? = ws0[j]?) := by
  refine ⟨by simp [hlen], fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hhi k hk
  · by_cases hkd : k = dst
    · subst hkd
      rw [List.getElem?_set_self (by omega)]; exact hv
    · rw [List.getElem?_set_ne (Ne.symm hkd)]; exact hlo k hk

end LeanQbe.T.Examples.Kissat.Proofs.Compact
