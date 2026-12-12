/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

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

public theorem bv64_setWidth32_eq_ofNat {x : BitVec 64} (_h : x.toNat < 2 ^ 32) :
    x.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

public theorem bv64_mul4_mod4 {k : BitVec 64} (hk : k.toNat < 2 ^ 62) :
    (k * 4#64).toNat % 4 = 0 := by
  have hk' : k.toNat * 4 < 2 ^ 64 := by have : 2 ^ 62 * 4 = 2 ^ 64 := rfl; omega
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hk']
  omega

public theorem bv64_mul8_div8 {k : BitVec 64} (hk : k.toNat < 2 ^ 61) :
    (k * 8#64).toNat / 8 = k.toNat := by
  have hk' : k.toNat * 8 < 2 ^ 64 := by have : 2 ^ 61 * 8 = 2 ^ 64 := rfl; omega
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hk']
  omega

public theorem bv64_mul8_mod8 {k : BitVec 64} (hk : k.toNat < 2 ^ 61) :
    (k * 8#64).toNat % 8 = 0 := by
  have hk' : k.toNat * 8 < 2 ^ 64 := by have : 2 ^ 61 * 8 = 2 ^ 64 := rfl; omega
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hk']
  omega

/-! ## 2. Slice Permutation & In-Place Set Helpers -/

public theorem slice_set_lo_pres {α : Type} {ws ws0 : List α} {n dst : Nat} {v : α}
    (hd : dst < n) (hn : n ≤ ws.length) (hv : ∃ j, j < n ∧ some v = ws0[j]?)
    (hlen : ws.length = ws0.length)
    (hhi : ∀ k, n ≤ k → ws[k]? = ws0[k]?)
    (hlo : ∀ k, k < n → ∃ j, j < n ∧ ws[k]? = ws0[j]?) :
    (ws.set dst v).length = ws0.length ∧
    (∀ k, n ≤ k → (ws.set dst v)[k]? = ws0[k]?) ∧
    (∀ k, k < n → ∃ j, j < n ∧ (ws.set dst v)[k]? = ws0[j]?) := by
  refine ⟨List.length_set.trans hlen, fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hhi k hk
  · by_cases hkd : k = dst
    · subst hkd; rcases hv with ⟨j, hj, hvj⟩
      rw [List.getElem?_set_self (by omega)]; exact ⟨j, hj, hvj⟩
    · rw [List.getElem?_set_ne (Ne.symm hkd)]; exact hlo k hk

/-! ## 3. Additional `BitVec` & Literal-Unmapping Helpers for `Compact-B` -/

public theorem bv32_lit_pack {nv : Nat} (hnv : nv < 2 ^ 30) (ot : BitVec 32) :
    ((BitVec.ofNat 32 nv <<< 1#32) ||| (ot &&& 1#32)).toNat = 2 * nv + ot.toNat % 2 := by
  have h1 : (BitVec.ofNat 32 nv <<< 1#32).toNat = 2 * nv := by grind
  have h2 : (ot &&& 1#32).toNat = ot.toNat % 2 := by grind
  rw [BitVec.toNat_or, h1, h2]
  rcases Nat.mod_two_eq_zero_or_one ot.toNat with hm | hm <;> rw [hm]
  · grind
  · apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem bv32_bin_word_props {l : BitVec 32} (hl : l.toNat < 0x7FFFFFFF) :
    ((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32 ≠ 0#32 ∧
    ((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 ∧
    (((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  have hm : l &&& 0x7FFFFFFF#32 = l := by grind
  have hdisj : (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 := rfl
  rw [hm]; refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := congrArg (·.getLsbD 31) h; simp at this
  · have := congrArg (· &&& 0x7FFFFFFF#32) h
    rw [BitVec.and_or_distrib_right, hm, hdisj] at this
    grind
  · rw [BitVec.and_or_distrib_right, hm, hdisj]; grind

public theorem bv32_clear_shrk_rsn (hdr : BitVec 32) (hng : (hdr &&& 0x00080000#32) = 0#32) :
    let h' := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32)
    (h' &&& 0x00800000#32) = 0#32 ∧ (h' &&& 0x00080000#32) = 0#32 :=
  ⟨(Common.bv32_clear_shrk_rsn3 hdr hng).1, (Common.bv32_clear_shrk_rsn3 hdr hng).2.1⟩

public theorem compactUnmapLit_div2 {inv : List (BitVec 32)} (l : Nat) :
    Examples.Kissat.Ref.compactUnmapLit inv l / 2 = (inv[l / 2]?.getD 0#32).toNat := by
  grind [Ref.compactUnmapLit]

public theorem compactUnmapLit_mod2 {inv : List (BitVec 32)} (l : Nat) :
    Examples.Kissat.Ref.compactUnmapLit inv l % 2 = l % 2 := by
  grind [Ref.compactUnmapLit]

public theorem compactUnmapLit_inj {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)} (h : Spec.Compact.CompactBijOk old_cv ncv vals map inv)
    {l1 l2 : Nat} (hl1 : l1 < 2 * ncv) (hl2 : l2 < 2 * ncv)
    (heq : Examples.Kissat.Ref.compactUnmapLit inv l1 =
      Examples.Kissat.Ref.compactUnmapLit inv l2) :
    l1 = l2 := by
  obtain ⟨ov1, _, _, hi1, hm1⟩ := h.inv_ok (l1 / 2) (by omega)
  obtain ⟨ov2, _, _, hi2, hm2⟩ := h.inv_ok (l2 / 2) (by omega)
  have := h.old_cv_lt; have := h.ncv_le
  grind [Ref.compactUnmapLit]

public theorem compact_watchSliceOk_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : Spec.Dense.WatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hw0 : wstk[p]? = some w0) :
    ((w0 &&& 0x80000000#32) ≠ 0#32 →
      w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (Ref.cnfOfClauses F_cur).EntailsClause
        (Ref.cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      Spec.Dense.WatchSliceOk F_cur cv al ar wstk lit (p + 1) (rem - 1)) ∧
    ((w0 &&& 0x80000000#32) = 0#32 →
      2 ≤ rem ∧ Spec.Dense.WatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2)) := by
  cases h with
  | empty => omega
  | @bin _ _ w1 hp hfl hne hlt hent htail =>
    rw [hw0] at hp; cases hp
    exact ⟨fun _ => ⟨hne, hlt, hent, htail⟩, fun hz => absurd hz hfl⟩
  | @large _ _ w1 cref hp hp1 hfl hlt href htail =>
    rw [hw0] at hp; cases hp
    exact ⟨fun hne => absurd hfl hne, fun _ => ⟨by omega, htail⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact
