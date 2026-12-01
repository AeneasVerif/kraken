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

/-! ## 3. Additional `BitVec` & Literal-Unmapping Helpers for `Compact-B` -/

public theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem bv64_add2_toNat {x : BitVec 64} (h : x.toNat + 2 < 2 ^ 64) :
    (x + 2#64).toNat = x.toNat + 2 := by
  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

public theorem bv64_add3_toNat {x : BitVec 64} (h : x.toNat + 3 < 2 ^ 64) :
    (x + 3#64).toNat = x.toNat + 3 := by
  rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt h]

public theorem bv64_add4_toNat {x : BitVec 64} (h : x.toNat + 4 < 2 ^ 64) :
    (x + 4#64).toNat = x.toNat + 4 := by
  rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt h]

public theorem bv64_sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

public theorem bv64_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem bv32_shr1_toNat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem bv32_shr1_zext_lt {lit : BitVec 32} {n m : Nat}
    (hl : lit.toNat < 2 * n) (hnm : n ≤ m) :
    ((lit >>> (1 : BitVec 32)).setWidth 64).toNat < m := by
  rw [bv32_setWidth64_toNat]
  change (lit >>> (1 : Nat)).toNat < m
  rw [bv32_shr1_toNat]
  omega

public theorem bv64_add3_zext_toNat {p : BitVec 64} {j : BitVec 32}
    (h : p.toNat + 3 + j.toNat < 2 ^ 64) :
    (p + 3#64 + j.setWidth 64).toNat = p.toNat + 3 + j.toNat := by
  have h1 := bv64_add3_toNat (x := p) (by omega)
  have h2 := bv32_setWidth64_toNat j
  rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt h]

public theorem bv8_sext32_eq0 {x : BitVec 8} (h : x.signExtend 32 = 0#32) : x = 0#8 := by
  have h0 : (x.signExtend 32).toInt = (0#32 : BitVec 32).toInt := congrArg BitVec.toInt h
  rw [BitVec.toInt_signExtend_of_le (by decide)] at h0
  exact BitVec.eq_of_toInt_eq h0

public theorem bv32_lit_pack {nv : Nat} (hnv : nv < 2 ^ 30) (ot : BitVec 32) :
    ((BitVec.ofNat 32 nv <<< 1#32) ||| (ot &&& 1#32)).toNat = 2 * nv + ot.toNat % 2 := by
  have htwo1 : ((BitVec.ofNat 32 (2 * nv)) ||| 1#32) = BitVec.ofNat 32 (2 * nv + 1) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : 2 * nv + 1 < 2 ^ 32 := by omega
    rw [BitVec.toNat_or, bv32_ofNat_toNat (by omega), bv32_ofNat_toNat hlt,
      show (1#32 : BitVec 32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq
    intro j
    rcases j with _ | j
    · simp [Nat.mul_mod_right]
    · simp only [Nat.testBit_or]
      have h1 : Nat.testBit 1 (j + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; rfl
      rw [h1, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show (2 * nv + 1) / 2 = (2 * nv) / 2 by omega]
  have ha : (ot &&& 1#32) = if ot.toNat % 2 = 0 then 0#32 else 1#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod ot.toNat 1]
    rcases Nat.mod_two_eq_zero_or_one ot.toNat with hm | hm <;> simp [hm]
  have hs : (BitVec.ofNat 32 nv <<< 1#32) = BitVec.ofNat 32 (2 * nv) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 nv <<< (1 : Nat)).toNat = (BitVec.ofNat 32 (2 * nv)).toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv32_ofNat_toNat (by omega),
      bv32_ofNat_toNat (by omega), show 2 ^ 1 = 2 from rfl, Nat.mul_comm nv 2,
      Nat.mod_eq_of_lt (by omega : 2 * nv < 2 ^ 32)]
  rw [ha, hs]
  rcases Nat.mod_two_eq_zero_or_one ot.toNat with hm | hm
  · simp only [hm, ↓reduceIte, BitVec.or_zero]; exact bv32_ofNat_toNat (by omega)
  · simp only [hm, Nat.one_ne_zero, ↓reduceIte, htwo1]; exact bv32_ofNat_toNat (by omega)

public theorem bv32_bin_word_props {l : BitVec 32} (hl : l.toNat < 0x7FFFFFFF) :
    ((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32 ≠ 0#32 ∧
    ((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 ∧
    (((l &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  have hm : (l &&& 0x7FFFFFFF#32) = l := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 31) hz
    have h31 : (0x80000000#32 : BitVec 32).getLsbD 31 = true := rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero, h31, Bool.or_true,
      Bool.and_true] at hbit
    exact absurd hbit (by decide)
  · intro heq
    have hmask := congrArg (· &&& 0x7FFFFFFF#32) heq
    rw [BitVec.and_or_distrib_right, hm,
      show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero,
      show (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0x7FFFFFFF#32 from rfl] at hmask
    subst hmask; revert hl; decide
  · rw [BitVec.and_or_distrib_right, hm,
      show (0x80000000#32 &&& 0x7FFFFFFF#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero]

public theorem bv32_clear_shrk_rsn (hdr : BitVec 32) (hng : (hdr &&& 0x00080000#32) = 0#32) :
    let h' := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32)
    (h' &&& 0x00800000#32) = 0#32 ∧ (h' &&& 0x00080000#32) = 0#32 := by
  intro h'
  dsimp only [h']
  constructor
  · rw [BitVec.and_assoc,
      show (~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00800000#32 : BitVec 32) =
        0#32 from rfl,
      BitVec.and_zero]
  · rw [BitVec.and_assoc,
      show (~~~(0x00800000#32 ||| 0x00200000#32) &&& 0x00080000#32 : BitVec 32) =
        0x00080000#32 from rfl]
    exact hng

public theorem compactUnmapLit_div2 {inv : List (BitVec 32)} (l : Nat) :
    Examples.Kissat.Ref.compactUnmapLit inv l / 2 = (inv[l / 2]?.getD 0#32).toNat := by
  unfold Examples.Kissat.Ref.compactUnmapLit; have := Nat.mod_lt l (by decide : 0 < 2); omega

public theorem compactUnmapLit_mod2 {inv : List (BitVec 32)} (l : Nat) :
    Examples.Kissat.Ref.compactUnmapLit inv l % 2 = l % 2 := by
  unfold Examples.Kissat.Ref.compactUnmapLit; have := Nat.mod_lt l (by decide : 0 < 2); omega

public theorem compactUnmapLit_inj {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)} (h : Spec.Compact.CompactBijOk old_cv ncv vals map inv)
    {l1 l2 : Nat} (hl1 : l1 < 2 * ncv) (hl2 : l2 < 2 * ncv)
    (heq : Examples.Kissat.Ref.compactUnmapLit inv l1 =
      Examples.Kissat.Ref.compactUnmapLit inv l2) :
    l1 = l2 := by
  have hd : l1 / 2 = l2 / 2 := by
    obtain ⟨ov1, _, _, _, hi1, hm1⟩ := h.inv_ok (l1 / 2) (by omega)
    obtain ⟨ov2, _, _, _, hi2, hm2⟩ := h.inv_ok (l2 / 2) (by omega)
    have h1 := compactUnmapLit_div2 (inv := inv) l1
    have h2 := compactUnmapLit_div2 (inv := inv) l2
    have heq_ov : (inv[l1 / 2]?.getD 0#32).toNat = (inv[l2 / 2]?.getD 0#32).toNat := by
      rw [← h1, ← h2, heq]
    have hlt1 : ov1 < 2 ^ 32 := by have := h.old_cv_lt; omega
    have hlt2 : ov2 < 2 ^ 32 := by have := h.old_cv_lt; omega
    rw [hi1, hi2, Option.getD_some, Option.getD_some, bv32_ofNat_toNat hlt1,
      bv32_ofNat_toNat hlt2] at heq_ov
    subst heq_ov
    rw [hm1] at hm2
    have htn := congrArg BitVec.toNat (Option.some.inj hm2)
    have hnl1 : l1 / 2 < 2 ^ 32 := by have := h.ncv_le; have := h.old_cv_lt; omega
    have hnl2 : l2 / 2 < 2 ^ 32 := by have := h.ncv_le; have := h.old_cv_lt; omega
    rwa [bv32_ofNat_toNat hnl1, bv32_ofNat_toNat hnl2] at htn
  have hm : l1 % 2 = l2 % 2 := by
    rw [← compactUnmapLit_mod2 l1, ← compactUnmapLit_mod2 l2, heq]
  omega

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
