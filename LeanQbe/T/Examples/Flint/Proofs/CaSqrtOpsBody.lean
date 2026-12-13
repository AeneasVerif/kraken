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
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Exact Square Root Building Blocks
(`Flint/Proofs/CaSqrtOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `6` functions of `Flint/Src/Ca.lean` (Fns 35–40):
`ca_bi_isqrt_exact`, `ca_br_sqrt_exact`, `ca_sqrt_squarefree_int`, `ca_sqrt_pos_int`,
`ca_sqrt_rat`, and `ca_certify_sqrt_sign`.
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

/-! ## 1. Shared Helpers -/

theorem bigInt_denotes_zero_iff_so {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

theorem bigInt_denotes_one_iff_so {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 3#64 ↔ z = 1 := by
  constructor
  · intro heq; subst heq
    rcases hd with ⟨hInl, hEnc⟩ | ⟨_, _, hEv, _⟩
    · unfold isInlineInt at hInl; unfold encodeInline at hEnc
      have h1 := congrArg BitVec.toInt hEnc
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at h1
      have h3 : (3#64 : BitVec 64).toInt = 3 := by decide
      omega
    · exact absurd hEv (by decide)
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

theorem bigInt_denotes_inline_nonneg_lshr {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) (hnn : 0 ≤ z) (hOdd : (h &&& 1#64) ≠ 0#64) :
    z < 4611686018427387904 ∧ (h >>> 1#64).toNat = z.toNat := by
  rcases hd with ⟨hInl, rfl⟩ | ⟨_, _, hEv, _⟩
  · unfold isInlineInt at hInl; unfold encodeInline
    refine ⟨hInl.2, ?_⟩
    have hNat : (BitVec.ofInt 64 (2 * z + 1)).toNat = 2 * z.toNat + 1 := by
      have h1 : (BitVec.ofInt 64 (2 * z + 1)).toInt = 2 * z + 1 := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      rw [BitVec.toInt_eq_toNat_cond] at h1
      split at h1 <;> omega
    have hShr : (BitVec.ofInt 64 (2 * z + 1) >>> 1#64).toNat =
        (BitVec.ofInt 64 (2 * z + 1)).toNat / 2 := by
      simp [Nat.shiftRight_eq_div_pow]
    rw [hShr, hNat]; omega
  · exact absurd hEv hOdd

theorem bigInt_denotes_pow_le_lt {st : PoolState} {h : BitVec 64} {z : Int} {k : Nat}
    (hd : BigInt.Denotes st h z) (hpow : 2 ^ k ≤ z.natAbs) : k < 2 ^ 35 := by
  rcases hd with ⟨hInl, _⟩ | ⟨_, _, _, _, _, hnLt, _, _, hLimbs, _⟩
  · unfold isInlineInt at hInl
    have h63 : 2 ^ k < 2 ^ 63 := by omega
    have hk63 : k < 63 := Nat.lt_of_not_ge fun hge => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge; omega
    omega
  · rw [← hLimbs] at hpow
    have h1 : limbsVal ((st.limbs.drop ((h >>> 1).toNat - 1 + 1)).take (biLimbs z)) <
        2 ^ (64 * biLimbs z) :=
      LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.limbsVal_take_lt_pow _ _
    have hkLt : k < 64 * biLimbs z := Nat.lt_of_not_ge fun hge => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge; omega
    unfold biMaxLimbs at hnLt; omega

theorem cmpInt64_eq_zero_iff_so {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64; split
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · split
    · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem cmpInt64_gt_zero_iff_so {a b : Int} :
    0 < (cmpInt64 a b).toInt ↔ b < a := by
  unfold cmpInt64; split
  · have : (-1#64 : BitVec 64).toInt = -1 := by decide
    rw [this]; omega
  · split
    · have : (1#64 : BitVec 64).toInt = 1 := by decide
      rw [this]; omega
    · have : (0#64 : BitVec 64).toInt = 0 := by decide
      rw [this]; omega

theorem cSqrt_mul_nonneg {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cSqrt (a * b) = cSqrt a * cSqrt b := by
  have hab : 0 ≤ a * b := CReal.mul_nonneg ha hb
  apply CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.mul_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _))
  rw [cSqrt_mul_self hab]
  calc a * b
      = (cSqrt a * cSqrt a) * (cSqrt b * cSqrt b) := by rw [cSqrt_mul_self ha, cSqrt_mul_self hb]
    _ = (cSqrt a * cSqrt b) * (cSqrt a * cSqrt b) := by grind

theorem cSqrt_sq_nonneg {a : CReal} (ha : 0 ≤ a) : cSqrt (a * a) = a :=
  CReal.eq_of_sq_eq (cSqrt_nonneg _) ha (cSqrt_mul_self (CReal.mul_nonneg ha ha))

theorem cSqrt_div_pos {a b : CReal} (ha : 0 ≤ a) (hb : (0 : CReal) < b) :
    cSqrt (a / b) = cSqrt a / cSqrt b := by
  have hsb_pos : (0 : CReal) < cSqrt b := by
    refine ⟨cSqrt_nonneg b, fun h0 => ?_⟩
    have hsq := cSqrt_mul_self hb.1
    rw [← h0, CReal.zero_mul] at hsq
    exact hb.2 hsq
  have hdiv_nn : 0 ≤ a / b := by
    rw [CReal.div_eq_mul_inv]
    exact CReal.mul_nonneg ha ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb).1
  have hrhs_nn : 0 ≤ cSqrt a / cSqrt b := by
    rw [CReal.div_eq_mul_inv]
    exact CReal.mul_nonneg (cSqrt_nonneg a)
      ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := cSqrt b)).mpr hsb_pos).1
  apply CReal.eq_of_sq_eq (cSqrt_nonneg _) hrhs_nn
  rw [cSqrt_mul_self hdiv_nn]
  have h1 : (cSqrt a / cSqrt b) * (cSqrt a / cSqrt b) =
      (cSqrt a * cSqrt a) / (cSqrt b * cSqrt b) := by
    have hne : cSqrt b ≠ 0 := hsb_pos.2.symm
    have hne2 : cSqrt b * cSqrt b ≠ 0 := by rw [cSqrt_mul_self hb.1]; exact hb.2.symm
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
    have hinv : (cSqrt b)⁻¹ * (cSqrt b)⁻¹ = (cSqrt b * cSqrt b)⁻¹ := by
      have hc := CReal.mul_inv_cancel hne
      have hc2 := CReal.mul_inv_cancel hne2
      grind
    grind
  rw [h1, cSqrt_mul_self ha, cSqrt_mul_self hb.1]

theorem caQqbarQSep_sqrt_pos {d : Int} {vr : ArbVal} (hd : 1 ≤ d)
    (hCont : vr.contains (cSqrt (CReal.ofRat (d : Rat))))
    (hPos : ∀ r : CReal, vr.contains r → (0 : CReal) < r) :
    CaQqbarQSep [-d, 0, 1] (cSqrt (CReal.ofRat (d : Rat)), 0)
      (vr, .ball (RatBall.point 0)) := by
  have h0s : (0 : Rat) - 0 = 0 := by grind
  have h0a : (0 : Rat) + 0 = 0 := by grind
  refine ⟨⟨hCont, by simp only [ArbVal.contains, RatBall.point, CReal.inBall, h0s, h0a,
      CReal.ofRat_zero]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩⟩, fun w hw hEv => ?_⟩
  have hw2 : w.2 = 0 := by
    have := hw.2; simp only [ArbVal.contains, RatBall.point, CReal.inBall, h0s, h0a,
      CReal.ofRat_zero] at this
    exact CReal.le_antisymm this.2 this.1
  have hw1Pos : (0 : CReal) < w.1 := hPos w.1 hw.1
  have hdNN : (0 : CReal) ≤ CReal.ofRat (d : Rat) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
  have hsNN : (0 : CReal) ≤ cSqrt (CReal.ofRat (d : Rat)) := cSqrt_nonneg _
  have hEv1 := congrArg Prod.fst hEv
  simp only [evalZPolyC, CComplex.cAdd, CComplex.cMul, hw2, Rat.intCast_neg, Rat.intCast_zero,
    Rat.intCast_one, CReal.ofRat_neg, CReal.ofRat_zero, CReal.ofRat_one] at hEv1
  have hsq : w.1 * w.1 = cSqrt (CReal.ofRat (d : Rat)) * cSqrt (CReal.ofRat (d : Rat)) := by
    rw [cSqrt_mul_self hdNN]; grind
  exact Prod.ext (CReal.eq_of_sq_eq hw1Pos.1 hsNN hsq) hw2

theorem arbAt_to_slot_so {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (h : ArbAt st p v m) : ArbSlot p m := by
  obtain ⟨mv, rv, _, hm0⟩ := h
  obtain ⟨m1, m2, rfl, hd, ⟨a, b, c, _, h1⟩, ⟨d, e, _, _, h2⟩⟩ := sep_iff.mp hm0
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨a, b, c, h1⟩, ⟨d, e, h2⟩⟩

theorem acbAt_to_slot_so {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (h : AcbAt st p v m) : AcbSlot p m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, arbAt_to_slot_so h1, arbAt_to_slot_so h2⟩

theorem acbAt_to_reads_so {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (AcbAt st p v ⋆ R) m) : AcbReads st m p v := by
  obtain ⟨m1, m2, rfl, hd, h1, _⟩ := sep_iff.mp h
  exact ⟨m1, memSub_union_left hd, h1⟩

theorem mem_of_loadVal_i64_so {m : Mem 64} {a v : BitVec 64}
    (h : loadVal m i64 a = some v) : a ∈ m := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := h
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)

theorem arbSlot_ne_arbAtC {st : PoolState} {p1 p2 : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p1 ⋆ ArbAt st p2 v ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ :=
    sep_iff.mp (by framecalc using hm : (ArbSlot p1 ⋆ (ArbAt st p1 v ⋆ R)) m)
  obtain ⟨m1a, m1b, rfl, hd1, ⟨a1, b1, c1, h1a⟩, _⟩ := sep_iff.mp h1
  have hmem1 : p1 ∈ m1a.union m1b := by
    have hv :=
      loadVal_of_memSub (memSub_union_left hd1)
        (loadVal_cell64 (by framecalc using h1a : (cell64 p1 a1 ⋆ _) m1a))
    exact mem_of_loadVal_i64_so hv
  obtain ⟨m2a, m2c, rfl, hd2, ⟨_, _, _, hm2a⟩, _⟩ := sep_iff.mp h2
  obtain ⟨m2b, m2d, rfl, hd2b, ⟨a2, b2, c2, _, h2b⟩, _⟩ := sep_iff.mp hm2a
  have hmem2 : p1 ∈ (m2b.union m2d).union m2c := by
    have hv := loadVal_of_memSub (memSub_trans (memSub_union_left hd2b) (memSub_union_left hd2))
      (loadVal_cell64 (by framecalc using h2b : (cell64 p1 a2 ⋆ _) m2b))
    exact mem_of_loadVal_i64_so hv
  exact (eq_empty_iff_forall_not_mem.mp hd p1)
    (by rw [inter_eq, mem_inter_iff]; exact ⟨hmem1, hmem2⟩)

@[expose] def CaKeepMem (mSub : Mem 64) (R : Mem 64 → Prop) (mR : Mem 64) : Prop :=
  memSub mSub mR ∧ R mR

theorem flintArena_restore_top {arenaPtr : BitVec 64} {ar : ArenaState} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hk : ar.top + k ≤ ar.cap)
    (hm :
      (FlintArenaAt arenaPtr (ar.bump k) ⋆ region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr ar ⋆ R) (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  unfold FlintArenaAt at hm ⊢; unfold ArenaState.bump at hm; dsimp only at hm
  obtain ⟨hst, hm1⟩ := store_cell64 (m := m) (BitVec.ofNat 64 ar.top)
    (by framecalc using hm : (cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 (ar.top + k)) ⋆ _) m)
  refine ⟨hst, ?_⟩
  have hAdd : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 k =
      ar.bufPtr + BitVec.ofNat 64 (ar.top + k) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_add_mod, Nat.add_mod_mod]
  have hCapBound : k + (ar.cap - (ar.top + k)) ≤ 2 ^ 64 := by
    have := har.2.1; omega
  have hReg : ∀ {m0 : Mem 64},
      (region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆
       region (ar.bufPtr + BitVec.ofNat 64 (ar.top + k)) (ar.cap - (ar.top + k))) m0 →
      region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) m0 := fun h0 => by
    rw [show ar.cap - ar.top = k + (ar.cap - (ar.top + k)) by omega,
      region_split hCapBound, hAdd]
    exact h0
  have hMerged := sep_mono (P' := region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top))
    (fun _ h => hReg h)
    (by framecalc using hm1 : ((region (ar.bufPtr + BitVec.ofNat 64 ar.top) k ⋆
      region (ar.bufPtr + BitVec.ofNat 64 (ar.top + k)) (ar.cap - (ar.top + k))) ⋆ _)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
  framecalc using hMerged

/-! ## 2. `ca_bi_isqrt_exact_wp` (Fn 35) -/

theorem ca_bi_isqrt_exact_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hAdd : Γ.Has "bi_add" biAddOomSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs m Q X, caBiIsqrtExactFullSpec xs m Q X → Func.wp Γ ca_bi_isqrt_exact.body xs m Q X := by
  rintro ⟨ctx, rOut, nH, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, wOld, n, R, hst, har, hDenN, hm, hQ⟩
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  dsimp only [Func.wp, ca_bi_isqrt_exact, ca_bi_isqrt_exact_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm), ?_⟩
  -- `bi_is_neg(pool, n)`
  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, n, _, hst, hDenN, by framecalc using hSpP, ?_⟩
  dsimp only; wp_unfold; fbranch hNeg hNonneg
  · exact (hQ 0#64 st 0#64 0 m (Or.inl rfl) ⟨hst, PoolState.Extends.refl st⟩).2 rfl hm
  have hnGe0 : 0 ≤ n := by
    by_cases hlt : n < 0
    · simp only [hlt, ↓reduceIte] at hNonneg; exact absurd hNonneg (by decide)
    · omega
  -- `if (n == BI_ZERO || n == BI_ONE) { *rOut = n; return 1; }`
  refine wp_join0 (fun m0 => m0 = m ∧ (n = 0 ∨ n = 1)) (fun _ m0 ⟨hm0, hn01⟩ => by
    subst m0; simp only [Blocks.get]; wp_unfold
    obtain ⟨hstO, hmO⟩ :=
      store_cell64 (m := m) nH (by framecalc using hm : (cell64 rOut wOld ⋆ _) m)
    refine
      ⟨hstO,
        (hQ 1#64 st nH n _ (Or.inr rfl) ⟨hst, PoolState.Extends.refl st⟩).1 rfl hDenN hnGe0 ?_
          (by framecalc using hmO)⟩
    rcases hn01 with rfl | rfl <;> decide)
    (fun J01 hJ01 => ?_)
  wp_unfold; fbranch hn0 hnNe0
  · exact hJ01 m ⟨rfl, Or.inl ((bigInt_denotes_zero_iff_so hDenN).mp hn0)⟩
  fbranch hn1 hnNe1
  · exact hJ01 m ⟨rfl, Or.inr ((bigInt_denotes_one_iff_so hDenN).mp hn1)⟩
  have hnGe2 : 2 ≤ n := by
    have h0 : n ≠ 0 := fun h => hnNe0 ((bigInt_denotes_zero_iff_so hDenN).mpr h)
    have h1 : n ≠ 1 := fun h => hnNe1 ((bigInt_denotes_one_iff_so hDenN).mpr h)
    omega
  -- Branch on inline fast path `(n & 1) != 0` vs general BigInt Newton
  fbranch hInl hHeap
  · -- Inline 62-bit fast path
    obtain ⟨hnLt62, hvToNat⟩ := bigInt_denotes_inline_nonneg_lshr hDenN hnGe0 hInl
    let v : BitVec 64 := nH >>> 1#64
    have hvNat : v.toNat = n.toNat := hvToNat
    have hvGe2 : 2 ≤ v.toNat := by omega
    have hvLt62 : v.toNat < 2 ^ 62 := by omega
    -- Outer join after `while (it < 40)` receiving `(x, it)` with `x.toNat ≤ 2^31`
    refine wp_join_state (α := Nat × Nat)
      (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2, ()))
      (fun ⟨x, _⟩ m0 => m0 = m ∧ x ≤ 2 ^ 31)
      (fun _ ⟨x0, _⟩ m0 ⟨hm0, hx0Le⟩ => by
        subst m0; simp only [Blocks.get]
        -- Loop 2: `while (x * x > v) x = x - 1;`
        refine wp_while_record (α := Nat) (proj := fun x => (BitVec.ofNat 64 x, ()))
          (μ := id) (fun x => x ≤ 2 ^ 31) (fun _ m0 => m0 = m) emp
          (fun Jd hJd => by wp_unfold; exact hJd x0 m hx0Le (by rw [sep_emp]))
          (fun Jd x mlD hxLe hmlD ihD => ?_)
        have hmlDEq : mlD = m := by rw [sep_emp] at hmlD; exact hmlD
        subst mlD; simp only [Blocks.get]; wp_unfold
        have hxNat : (BitVec.ofNat 64 x).toNat = x :=
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hxxNat : (BitVec.ofNat 64 x * BitVec.ofNat 64 x).toNat = x * x := by
          rw [BitVec.toNat_mul, hxNat,
            Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hxLe hxLe; omega)]
        fbranch hGt hLe
        · have hxxGt : v.toNat < x * x := by rw [hxxNat] at hGt; exact hGt
          have hxPos : 0 < x := by cases x with | zero => simp at hxxGt | succ _ =>
                                     exact Nat.zero_lt_succ _
          rw [show BitVec.ofNat 64 x - 1 = BitVec.ofNat 64 (x - 1) by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hxNat]; exact hxPos)), hxNat,
              show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]]
          exact ihD (x - 1) m (by dsimp only [id]; omega) (by omega) (by rw [sep_emp])
        · -- Loop 3: `while ((x + 1) * (x + 1) <= v) x = x + 1;`
          refine wp_while_record (α := Nat) (proj := fun y => (BitVec.ofNat 64 y, ()))
            (μ := fun y => 2 ^ 31 - y) (fun y => y ≤ 2 ^ 31) (fun _ m0 => m0 = m) emp
            (fun Ju hJu => by wp_unfold; exact hJu x m hxLe (by rw [sep_emp]))
            (fun Ju y mlU hyLe hmlU ihU => ?_)
          have hmlUEq : mlU = m := by rw [sep_emp] at hmlU; exact hmlU
          subst mlU; simp only [Blocks.get]; wp_unfold
          have hyNat : (BitVec.ofNat 64 y).toNat = y :=
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hy1Bv : BitVec.ofNat 64 y + 1 = BitVec.ofNat 64 (y + 1) :=
            bv64_ofNat_add_one (by omega)
          have hy1Sq : ((BitVec.ofNat 64 y + 1) * (BitVec.ofNat 64 y + 1)).toNat = (y + 1) *
            (y + 1) := by
            rw [hy1Bv, BitVec.toNat_mul, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : y + 1 < 2 ^ 64)]
            have hbound : (y + 1) * (y + 1) < 2 ^ 64 := by
              have h1 :=
                Nat.mul_le_mul (show y + 1 ≤ 2 ^ 31 + 1 by omega) (show y + 1 ≤ 2 ^ 31 + 1 by omega)
              omega
            exact Nat.mod_eq_of_lt hbound
          fbranch hInc hDone
          · have hsqLe : (y + 1) * (y + 1) ≤ v.toNat := by rw [hy1Sq] at hInc; exact hInc
            have hy1Lt : y + 1 < 2 ^ 31 :=
              Nat.lt_of_not_ge fun hge => by
                have h1 := Nat.mul_le_mul hge hge
                have : 2 ^ 31 * 2 ^ 31 = 2 ^ 62 := by decide
                omega
            rw [hy1Bv]
            exact ihU (y + 1) m (by omega) (by omega) (by rw [sep_emp])
          · have hyyNat : (BitVec.ofNat 64 y * BitVec.ofNat 64 y).toNat = y * y := by
              rw [BitVec.toNat_mul, hyNat,
                Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hyLe hyLe; omega)]
            fbranch hEq hNe
            · have hySqEq : y * y = n.toNat := by
                have := congrArg BitVec.toNat hEq
                rw [hyyNat, show (nH >>> 1).toNat = n.toNat from hvToNat] at this; exact this
              refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
              refine ⟨st, _, hst, by framecalc using hSpP, fun rH st1 m1 hst1 hExt1 hRes1 hm1 => ?_⟩
              dsimp only; wp_unfold
              have hm1F := sep_mono (P' := Fp st1) (fun _ h => hMoP st st1 _ hExt1 h)
                (by framecalc using hm1 : (Fp st ⋆ _) m1)
              have hm1Ctx := hReP st1 _ m1 (by framecalc using hm1F)
              fbranch hr0 hrNz
              · exact (hQ 0#64 st1 0#64 0 m1 (Or.inl rfl) ⟨hst1, hExt1⟩).2 rfl
                  (by framecalc using hm1Ctx)
              · rcases hRes1 with h0 | hDenR
                · exact absurd h0 hrNz
                · have hyToInt : (BitVec.ofNat 64 y).toInt = (y : Int) := by
                    rw [BitVec.toInt_eq_toNat_cond, hyNat]; split <;> omega
                  rw [hyToInt] at hDenR
                  obtain ⟨hstO, hmO⟩ :=
                    store_cell64 (m := m1) rH
                      (by framecalc using hm1Ctx : (cell64 rOut wOld ⋆ _) m1)
                  refine
                    ⟨hstO,
                      (hQ 1#64 st1 rH (y : Int) _ (Or.inr rfl) ⟨hst1, hExt1⟩).1 rfl hDenR
                        (by omega) ?_ (by framecalc using hmO)⟩
                  have : ((y * y : Nat) : Int) = ((n.toNat : Nat) : Int) := by exact_mod_cast hySqEq
                  omega
            · exact (hQ 0#64 st 0#64 0 m (Or.inl rfl) ⟨hst, PoolState.Extends.refl st⟩).2 rfl hm)
      (fun Jbrk hJbrk => ?_)
    -- Loop 1: `while (it < 40)`
    refine wp_while_record (α := Nat × Nat)
      (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2, ()))
      (μ := fun s => 40 - s.2)
      (fun s => 1 ≤ s.1 ∧ s.1 ≤ 2 ^ 31 ∧ s.2 ≤ 40) (fun _ m0 => m0 = m) emp
      (fun J1 hJ1 => by
        wp_unfold
        rw [show (1 : BitVec 64) <<< 31 = BitVec.ofNat 64 (2 ^ 31) by decide]
        exact hJ1 (2 ^ 31, 0) m ⟨by decide, Nat.le_refl _, Nat.zero_le _⟩ (by rw [sep_emp]))
      (fun J1 ⟨x, it⟩ ml1 ⟨hxGe1, hxLe, hitLe⟩ hml1 ih1 => ?_)
    have hml1Eq : ml1 = m := by rw [sep_emp] at hml1; exact hml1
    subst ml1; simp only [Blocks.get]; wp_unfold
    have hxNat : (BitVec.ofNat 64 x).toNat = x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hitNat : (BitVec.ofNat 64 it).toNat = it := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    fbranch hitLt hitGe
    · have hitLt40 : it < 40 := by
        rw [hitNat, show (40 : BitVec 64).toNat = 40 from rfl] at hitLt; exact hitLt
      have hxNe0 : BitVec.ofNat 64 x ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h
        rw [hxNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
      refine ⟨hxNe0, ?_⟩
      wp_unfold
      let nxtNat := (x + v.toNat / x) / 2
      have hDivLt : v.toNat / x < 2 ^ 62 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hvLt62
      have hNxtBv : (BitVec.ofNat 64 x + (nH >>> 1) / BitVec.ofNat 64 x) >>> 1 =
        BitVec.ofNat 64 nxtNat := by
        apply BitVec.eq_of_toNat_eq
        have hEqV : (nH >>> 1).toNat = v.toNat := rfl
        have hShr : ((BitVec.ofNat 64 x + (nH >>> 1) / BitVec.ofNat 64 x) >>> 1).toNat =
            (BitVec.ofNat 64 x + (nH >>> 1) / BitVec.ofNat 64 x).toNat / 2 := by
          simp [Nat.shiftRight_eq_div_pow]
        rw [hShr, BitVec.toNat_add, BitVec.toNat_udiv, hEqV, hxNat,
          Nat.mod_eq_of_lt (by omega : x + v.toNat / x < 2 ^ 64), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      have hNxtToNat : (BitVec.ofNat 64 nxtNat).toNat = nxtNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hNxtBv]
      fbranch hGe hLt
      · exact hJbrk (x, it) m ⟨rfl, hxLe⟩
      · have hNxtLtX : nxtNat < x := by rw [hNxtToNat, hxNat] at hLt; omega
        have hNxtGe1 : 1 ≤ nxtNat := by
          dsimp only [nxtNat]
          by_cases hx2 : 2 ≤ x
          · have := Nat.zero_le (v.toNat / x); omega
          · have hx1 : x = 1 := by omega
            rw [hx1, Nat.div_one]; omega
        rw [bv64_ofNat_add_one (by omega)]
        exact ih1 (nxtNat, it + 1) m (by omega) ⟨hNxtGe1, by omega, by omega⟩ (by rw [sep_emp])
    · exact hJbrk (x, it) m ⟨rfl, hxLe⟩
  · -- General BigInt Newton path
    refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hst, by framecalc using hSpP, fun twoH st1 m1 hst1 hExt1 hTwoRes hm1 => ?_⟩
    dsimp only; wp_unfold
    have hm1F0 := sep_mono (P' := Fp st1) (fun _ h => hMoP st st1 _ hExt1 h)
      (by framecalc using hm1 : (Fp st ⋆ _) m1)
    fbranch htwo0 htwoNz
    · have hm1Ctx := hReP st1 _ m1 (by framecalc using hm1F0)
      exact (hQ 0#64 st1 0#64 0 m1 (Or.inl rfl) ⟨hst1, hExt1⟩).2 rfl (by framecalc using hm1Ctx)
    rcases hTwoRes with h0 | hDenTwo
    · exact absurd h0 htwoNz
    have hDenTwo2 : BigInt.Denotes st1 twoH 2 := by
      have : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
      rwa [this] at hDenTwo
    -- Outer join after `while (it < 256)` receiving `(xH, it)` with `BigInt.Denotes stX xH xZ ∧ 1 ≤
    -- xZ`
    refine wp_join_state (α := BitVec 64 × Nat × PoolState × Int)
      (proj := fun s => (s.1, BitVec.ofNat 64 s.2.1, ()))
      (fun ⟨xH, _, stX, xZ⟩ mX =>
        CaPoolStep st stX ∧ st1.Extends stX ∧ 1 ≤ xZ ∧ BigInt.Denotes stX xH xZ ∧
        (BiPool.At L.poolPtr stX ⋆ Fp stX ⋆ cell64 rOut wOld ⋆ R) mX)
      (fun _ ⟨xH, _, stX, xZ⟩ mX ⟨hPSX, _, hxPos, hDenX, hmX⟩ => by
        simp only [Blocks.get]
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨stX, xZ, xZ, _, hPSX.1, hDenX, hDenX, by framecalc using hmX,
          fun sqH stS mS hstS hExtS hSqRes hmS => ?_⟩
        dsimp only; wp_unfold
        have hmSCtx := hReP stS _ mS (by
          have s1 :=
            sep_mono (P' := Fp stS) (fun _ h => hMoP stX stS _ hExtS h)
              (by framecalc using hmS : (Fp stX ⋆ _) mS)
          framecalc using s1)
        have hPSS : CaPoolStep st stS := ⟨hstS, PoolState.Extends.trans hPSX.2 hExtS⟩
        fbranch hsq0 hsqNz
        · exact (hQ 0#64 stS 0#64 0 mS (Or.inl rfl) hPSS).2 rfl (by framecalc using hmSCtx)
        rcases hSqRes with h0 | hDenSq
        · exact absurd h0 hsqNz
        have hSpS :=
          sep_mono (P' := Fp stS) (fun _ h => hMoP stX stS _ hExtS h)
            (by framecalc using hmS : (Fp stX ⋆ _) mS)
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine
          ⟨stS, xZ * xZ, n, _, hstS, hDenSq, BigInt.Denotes.mono hPSS.2 hDenN, by
              framecalc using hSpS, ?_⟩
        dsimp only; wp_unfold; fbranch hEq hNe
        · have hSqEq : xZ * xZ = n := cmpInt64_eq_zero_iff_so.mp hEq
          obtain ⟨hstO, hmO⟩ :=
            store_cell64 (m := mS) xH (by framecalc using hmSCtx : (cell64 rOut wOld ⋆ _) mS)
          exact
            ⟨hstO,
              (hQ 1#64 stS xH xZ _ (Or.inr rfl) hPSS).1 rfl (BigInt.Denotes.mono hExtS hDenX)
                (by omega) hSqEq (by framecalc using hmO)⟩
        · exact (hQ 0#64 stS 0#64 0 mS (Or.inl rfl) hPSS).2 rfl (by framecalc using hmSCtx))
      (fun Jbrk hJbrk => ?_)
    -- BigInt Newton loop `while (it < 256)`
    let InvN : Nat × BitVec 64 × PoolState × Int → Prop := fun ⟨it, xH, stK, xZ⟩ =>
      it ≤ 256 ∧ CaPoolStep st stK ∧ st1.Extends stK ∧ 1 ≤ xZ ∧ BigInt.Denotes stK xH xZ
    let MemN : Nat × BitVec 64 × PoolState × Int → Mem 64 → Prop := fun ⟨_, _, stK, _⟩ =>
      BiPool.At L.poolPtr stK ⋆ Fp stK ⋆ cell64 rOut wOld ⋆ R
    refine wp_while_record (α := Nat × BitVec 64 × PoolState × Int)
      (proj := fun s => (s.2.1, BitVec.ofNat 64 s.1, ())) (μ := fun s => 256 - s.1) InvN MemN emp
      (fun J2 hJ2 => by
        wp_unfold
        exact hJ2 (0, nH, st1, n) m1
          ⟨Nat.zero_le _, ⟨hst1, hExt1⟩, PoolState.Extends.refl st1, by
              omega, BigInt.Denotes.mono hExt1 hDenN⟩
          (by dsimp only [MemN]; framecalc using hm1F0))
      (fun J2 ⟨it, xH, stK, xZ⟩ mlK ⟨hitLe, hPSK, hExt1K, hxPos, hDenX⟩ hmlK ih2 => ?_)
    have hitNat : (BitVec.ofNat 64 it).toNat = it := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold; dsimp only [MemN] at hmlK
    fbranch hitLt hitGe
    · have hitLt256 : it < 256 := by
        rw [hitNat, show (256 : BitVec 64).toNat = 256 from rfl] at hitLt; exact hitLt
      -- `q = bi_divmod(pool, n, x, NULL)`
      have hmlKOpt :
        (BiPool.At L.poolPtr stK ⋆ optCell64 0#64 0#64 ⋆ Fp stK ⋆ cell64 rOut wOld ⋆ R) mlK := by
        simp only [optCell64, ↓reduceIte]; framecalc using hmlK
      refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
      refine
        ⟨stK, n, xZ, 0#64, _, hPSK.1, BigInt.Denotes.mono hPSK.2 hDenN, hDenX, by
            framecalc using hmlKOpt,
        fun qH _ stQ mQ hstQ hExtQ hQRes hmQ => ?_⟩
      dsimp only; wp_unfold
      simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hmQ
      have hFQ :=
        sep_mono (P' := Fp stQ) (fun _ h => hMoP stK stQ _ hExtQ h)
          (by framecalc using hmQ : (Fp stK ⋆ _) mQ)
      have hPSQ : CaPoolStep st stQ := ⟨hstQ, PoolState.Extends.trans hPSK.2 hExtQ⟩
      fbranch hq0 hqNz
      · have hQCtx := hReP stQ _ mQ (by framecalc using hFQ)
        exact (hQ 0#64 stQ 0#64 0 mQ (Or.inl rfl) hPSQ).2 rfl (by framecalc using hQCtx)
      rcases hQRes with h0 | ⟨_, hDenQ, _⟩
      · exact absurd h0 hqNz
      -- `s = bi_add(pool, x, q)`
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine
        ⟨stQ, xZ, n.ediv xZ, _, hstQ, BigInt.Denotes.mono hExtQ hDenX, hDenQ, by
            framecalc using hFQ,
        fun sH stS mS hstS hExtS hSRes hmS => ?_⟩
      dsimp only; wp_unfold
      have hFS :=
        sep_mono (P' := Fp stS) (fun _ h => hMoP stQ stS _ hExtS h)
          (by framecalc using hmS : (Fp stQ ⋆ _) mS)
      have hPSS : CaPoolStep st stS := ⟨hstS, PoolState.Extends.trans hPSQ.2 hExtS⟩
      fbranch hs0 hsNz
      · have hSCtx := hReP stS _ mS (by framecalc using hFS)
        exact (hQ 0#64 stS 0#64 0 mS (Or.inl rfl) hPSS).2 rfl (by framecalc using hSCtx)
      rcases hSRes with h0 | hDenS
      · exact absurd h0 hsNz
      -- `nxt = bi_divmod(pool, s, two, NULL)`
      have hFSOpt :
        (BiPool.At L.poolPtr stS ⋆ optCell64 0#64 0#64 ⋆ Fp stS ⋆ cell64 rOut wOld ⋆ R) mS := by
        simp only [optCell64, ↓reduceIte]; framecalc using hFS
      refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
      refine ⟨stS, xZ + n.ediv xZ, 2, 0#64, _, hstS, hDenS,
        BigInt.Denotes.mono
          (PoolState.Extends.trans hExt1K (PoolState.Extends.trans hExtQ hExtS)) hDenTwo2,
        by framecalc using hFSOpt, fun nxtH _ stN mN hstN hExtN hNRes hmN => ?_⟩
      dsimp only; wp_unfold
      simp only [optCell64, show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hmN
      have hFN :=
        sep_mono (P' := Fp stN) (fun _ h => hMoP stS stN _ hExtN h)
          (by framecalc using hmN : (Fp stS ⋆ _) mN)
      have hPSN : CaPoolStep st stN := ⟨hstN, PoolState.Extends.trans hPSS.2 hExtN⟩
      have hExtKN := PoolState.Extends.trans hExtQ (PoolState.Extends.trans hExtS hExtN)
      fbranch hn0' hnNz'
      · have hNCtx := hReP stN _ mN (by framecalc using hFN)
        exact (hQ 0#64 stN 0#64 0 mN (Or.inl rfl) hPSN).2 rfl (by framecalc using hNCtx)
      rcases hNRes with h0 | ⟨_, hDenNxt, _⟩
      · exact absurd h0 hnNz'
      have hNxtPos : 1 ≤ (xZ + n.ediv xZ).ediv 2 := by
        have ⟨a, ha⟩ : ∃ a : Nat, n = a := ⟨n.toNat, by omega⟩
        have ⟨b, hb⟩ : ∃ b : Nat, xZ = b := ⟨xZ.toNat, by omega⟩
        rw [ha, hb]
        have h1 : ((b : Int) + (a : Int).ediv (b : Int)).ediv 2 = (((b + a / b) / 2 : Nat) : Int) :=
          rfl
        rw [h1]
        have hs : 2 ≤ b + a / b := by
          by_cases hb2 : 2 ≤ b
          · have := Nat.zero_le (a / b); omega
          · have hb1 : b = 1 := by omega
            rw [hb1, Nat.div_one]; omega
        have hdiv : 1 ≤ (b + a / b) / 2 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
        exact_mod_cast hdiv
      -- `if (bi_cmp(pool, nxt, x) >= 0) break;`
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stN, (xZ + n.ediv xZ).ediv 2, xZ, _, hstN, hDenNxt, BigInt.Denotes.mono hExtKN hDenX,
        by framecalc using hFN, ?_⟩
      dsimp only; wp_unfold; fbranch hGe hLt
      · exact hJbrk (xH, it, stN, xZ) mN ⟨hPSN, PoolState.Extends.trans hExt1K hExtKN, hxPos,
          BigInt.Denotes.mono hExtKN hDenX, by framecalc using hFN⟩
      · rw [bv64_ofNat_add_one (by omega)]
        exact ih2 (it + 1, nxtH, stN, (xZ + n.ediv xZ).ediv 2) mN (by omega)
          ⟨by omega, hPSN, PoolState.Extends.trans hExt1K hExtKN, hNxtPos, hDenNxt⟩
          (by dsimp only [MemN]; framecalc using hFN)
    · exact hJbrk (xH, it, stK, xZ) mlK ⟨hPSK, hExt1K, hxPos, hDenX, by framecalc using hmlK⟩

/-! ## 3. `ca_br_sqrt_exact_wp` (Fn 36) -/

theorem ca_br_sqrt_exact_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hIsqrt : Γ.Has "ca_bi_isqrt_exact" caBiIsqrtExactFullSpec) :
    ∀ xs m Q X, caBrSqrtExactFullSpec xs m Q X → Func.wp Γ ca_br_sqrt_exact.body xs m Q X := by
  rintro ⟨ctx, rOut, qPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, q, R, hst, har, hm, hQ⟩
  obtain ⟨mL, mQR, huQR, hdQR, hL, ⟨mQSub, hQSub, qnH, qdH, hQCells, hQNum, hQDen⟩, hR⟩ :=
    sep_iff.mp (by framecalc using hm : ((CaCtxFullAt L ctx st ar cs ⋆ BigRat.Slot rOut) ⋆
      (fun mR => BigRatReads st mR qPtr q ∧ R mR)) m)
  have hSubQ : memSub mQSub m := memSub_trans hQSub (by rw [← huQR]; exact memSub_union_right)
  have hldQN0 : loadVal m i64 qPtr = some qnH :=
    loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells))
  have hldQD0 : loadVal m i64 (qPtr + 8#64) = some qdH :=
    loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells))
  have hQR' : CaKeepMem mQSub R mQR := ⟨hQSub, hR⟩
  have hmKeep : (CaCtxFullAt L ctx st ar cs ⋆ BigRat.Slot rOut ⋆ CaKeepMem mQSub R) m := by
    have ht := sep_iff.mpr ⟨mL, mQR, huQR, hdQR, hL, hQR'⟩; framecalc using ht
  have hStrip : ∀ {st' : PoolState} {P' : Mem 64 → Prop} {m' : Mem 64},
      (CaCtxFullAt L ctx st' ar cs ⋆ P' ⋆ CaKeepMem mQSub R) m' →
      (CaCtxFullAt L ctx st' ar cs ⋆ P' ⋆ R) m' := by
    intro st' P' m' h
    have h1 := sep_mono (P' := R) (fun _ ⟨_, hr⟩ => hr)
      (by framecalc using h : (CaKeepMem mQSub R ⋆ _) m')
    framecalc using h1
  have hLdSub : ∀ {F : Mem 64 → Prop} {m' : Mem 64},
      (CaKeepMem mQSub R ⋆ F) m' → memSub mQSub m' := fun h => by
    obtain ⟨_, _, rfl, hd, ⟨hs, _⟩, _⟩ := sep_iff.mp h; exact memSub_trans hs (memSub_union_left hd)
  obtain ⟨Fp, hSpP, _, _⟩ :=
    caCtxFullAt_split_pool (by framecalc using hmKeep : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  dsimp only [Func.wp, ca_br_sqrt_exact, ca_br_sqrt_exact_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmKeep),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hmKeep), qnH, hldQN0, ?_⟩
  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, q.num, _, hst, hQNum, by framecalc using hSpP, ?_⟩
  dsimp only; wp_unfold; fbranch hNeg hNonneg
  · exact (hQ 0#64 st 0 m (Or.inl rfl) ⟨hst, PoolState.Extends.refl st⟩).2 rfl (hStrip hmKeep)
  have hqNumGe0 : 0 ≤ q.num := by
    by_cases hlt : q.num < 0
    · simp only [hlt, ↓reduceIte] at hNonneg; exact absurd hNonneg (by decide)
    · omega
  -- Load `arena = ctx->poly->arena`, `saved_top = arena->top`
  obtain ⟨Far, hSpAr, hReAr⟩ :=
    caCtxFullAt_split_arena (by framecalc using hmKeep : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hSpAr; exact loadVal_cell64 (by framecalc using hSpAr)
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmKeep),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hmKeep),
    BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  -- `rn = ca_field_arena_alloc(arena, 8)` & `rd = ca_field_arena_alloc(arena, 8)`
  have hAl8 : ((if (8 : BitVec 64).toNat = 0 then 8 else (8 : BitVec 64).toNat) + 7) / 8 * 8 = 8 :=
    by decide
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, _, har, by framecalc using hSpAr, fun rn m1 hAr1 => ?_⟩
  dsimp only; rw [hAl8] at hAr1
  rcases hAr1 with ⟨rfl, hm1⟩ | ⟨hrnEq, hrnNz, hle1, har1, _, hm1⟩
  · -- First alloc returned 0: call second alloc on `ar`
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, _, har, by framecalc using hm1, fun rd m2 hAr2 => ?_⟩
    dsimp only; rw [hAl8] at hAr2
    refine wp_join0 (fun m0 => m0 = m2) (fun _ m0 hm0 => by
      subst m0; simp only [Blocks.get]; wp_unfold
      rcases hAr2 with ⟨rfl, hm2⟩ | ⟨hrdEq, _, hle2, _, _, hm2⟩
      · unfold FlintArenaAt at hm2
        obtain ⟨hstT, hmT⟩ := store_cell64 (m := m2) (BitVec.ofNat 64 ar.top)
          (by framecalc using hm2 : (cell64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆ _) m2)
        have hCtxT := hReAr ar _ (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))
          (by unfold FlintArenaAt; framecalc using hmT)
        exact ⟨hstT, (hQ 0#64 st 0 _ (Or.inl rfl) ⟨hst, PoolState.Extends.refl st⟩).2 rfl
          (hStrip (by framecalc using hCtxT))⟩
      · rw [hrdEq] at hm2
        obtain ⟨hstT, hmT⟩ := flintArena_restore_top (m := m2) (k := 8) har (by omega)
          (by framecalc using hm2)
        have hCtxT := hReAr ar _ (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))
          (by framecalc using hmT)
        exact ⟨hstT, (hQ 0#64 st 0 _ (Or.inl rfl) ⟨hst, PoolState.Extends.refl st⟩).2 rfl
          (hStrip (by framecalc using hCtxT))⟩)
      (fun Joom hJoom => by
        wp_unfold; fbranch _h0 hBad
        · exact hJoom m2 rfl
        · exact absurd rfl hBad)
  · -- First alloc succeeded (`ar.bump 8`): call second alloc on `ar.bump 8`
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.bump 8, _, har1, by framecalc using hm1, fun rd m2 hAr2 => ?_⟩
    dsimp only; rw [hAl8] at hAr2
    rcases hAr2 with ⟨rfl, hm2⟩ | ⟨hrdEq, hrdNz, hle2, _, _, hm2⟩
    · refine wp_join0 (fun m0 => m0 = m2) (fun _ m0 hm0 => by
        subst m0; simp only [Blocks.get]; wp_unfold
        rw [hrnEq] at hm2
        obtain ⟨hstT, hmT⟩ := flintArena_restore_top (m := m2) (k := 8) har (by omega)
          (by framecalc using hm2)
        have hCtxT := hReAr ar _ (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top))
          (by framecalc using hmT)
        exact ⟨hstT, (hQ 0#64 st 0 _ (Or.inl rfl) ⟨hst, PoolState.Extends.refl st⟩).2 rfl
          (hStrip (by framecalc using hCtxT))⟩)
        (fun Joom hJoom => by
          wp_unfold; fbranch hBad _hNz
          · exact absurd hBad hrnNz
          fbranch _h0 hBad2
          · exact hJoom m2 rfl
          · exact absurd rfl hBad2)
    · -- Both allocations succeeded: `(ar.bump 8).bump 8 = ar.bump 16`!
      refine wp_join0 (fun _ => False) (fun _ _ h => h.elim) (fun _ _ => ?_)
      wp_unfold
      fbranch hBad1 _hNz1; · exact absurd hBad1 hrnNz
      fbranch hBad2 _hNz2; · exact absurd hBad2 hrdNz
      have hAr16 : (ar.bump 8).bump 8 = ar.bump 16 := by
        simp only [ArenaState.bump, Nat.add_assoc]
      have hle16 : ar.top + 16 ≤ ar.cap := by
        have ht : (ar.bump 8).top = ar.top + 8 := rfl
        have hc : (ar.bump 8).cap = ar.cap := rfl
        omega
      have hRestore16 : ∀ {st' : PoolState} {P' : Mem 64 → Prop} {m' : Mem 64} {w1 w2 : BitVec 64},
          (CaCtxFullAt L ctx st' (ar.bump 16) cs ⋆ cell64 rn w1 ⋆ cell64 rd w2 ⋆ P') m' →
          storeOk m' i64 (L.arenaPtr + 8#64) ∧
          (CaCtxFullAt L ctx st' ar cs ⋆ P')
            (storeMem m' i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
        intro st' P' m' w1 w2 hm'
        obtain ⟨Far', hSp', hRe'⟩ :=
          caCtxFullAt_split_arena
            (by framecalc using hm' : (CaCtxFullAt L ctx st' (ar.bump 16) cs ⋆ _) m')
        have hr1 :=
          sep_mono (P' := region rn 8) (fun _ h => cell64_to_region h)
            (by framecalc using hSp' : (cell64 rn w1 ⋆ _) m')
        have hr2 :=
          sep_mono (P' := region rd 8) (fun _ h => cell64_to_region h)
            (by framecalc using hr1 : (cell64 rd w2 ⋆ _) m')
        have hr16 :
          (FlintArenaAt L.arenaPtr (ar.bump 16) ⋆ region (ar.bufPtr + BitVec.ofNat 64 ar.top) 16 ⋆
            (Far' ⋆ P')) m' := by
          have hreg : ∀ {m0 : Mem 64},
            (region rn 8 ⋆ region rd 8) m0 → region (ar.bufPtr + BitVec.ofNat 64 ar.top) 16 m0 :=
              fun h0 => by
            rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide), ← hrnEq]
            have hEqRd : rd = rn + 8#64 := by
              rw [hrdEq, hrnEq, ArenaState.bump, BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                show (8#64 : BitVec 64).toNat = 8 from rfl]; rw [Nat.mod_add_mod]
            rwa [← hEqRd]
          have s0 :=
            sep_mono (P' := region (ar.bufPtr + BitVec.ofNat 64 ar.top) 16) (fun _ h => hreg h)
            (by framecalc using hr2 : ((region rn 8 ⋆ region rd 8) ⋆ _) m')
          framecalc using s0
        obtain ⟨hstT, hmT⟩ := flintArena_restore_top (m := m') (k := 16) har hle16 hr16
        exact ⟨hstT, hRe' ar _ _ (by framecalc using hmT)⟩
      rw [hAr16] at hm2
      have hm2Ctx := hReAr (ar.bump 16) _ m2 (by framecalc using hm2)
      have har16Wf : (ar.bump 16).Wf :=
        ⟨by change ar.top + 16 ≤ ar.cap; omega, har.2.1,
         by change (ar.top + 16) % 8 = 0; have := har.2.2.1; omega,
         har.2.2.2.1, har.2.2.2.2⟩
      obtain ⟨mRn, mORn, huRn, hdRn, hRn, hORn⟩ :=
        sep_iff.mp (by framecalc using hm2Ctx : (region rn 8 ⋆ _) m2)
      obtain ⟨wRn, hwRn⟩ := region8_to_cell64 hRn
      have hT1 := sep_iff.mpr ⟨mRn, mORn, huRn, hdRn, hwRn, hORn⟩
      obtain ⟨mRd, mORd, huRd, hdRd, hRd, hORd⟩ :=
        sep_iff.mp (by framecalc using hT1 : (region rd 8 ⋆ _) m2)
      obtain ⟨wRd, hwRd⟩ := region8_to_cell64 hRd
      have hm2C := sep_iff.mpr ⟨mRd, mORd, huRd, hdRd, hwRd, hORd⟩
      -- Join for isqrt failure: restores `arena->top = saved_top` and returns `0#64`
      refine wp_join0 (fun mF => ∃ stF w1 w2, CaPoolStep st stF ∧
          (CaCtxFullAt L ctx stF (ar.bump 16) cs ⋆ cell64 rn w1 ⋆ cell64 rd w2 ⋆
           BigRat.Slot rOut ⋆ CaKeepMem mQSub R) mF)
        (fun _ mF ⟨stF, w1, w2, hPSF, hmF⟩ => by
          simp only [Blocks.get]; wp_unfold
          obtain ⟨hstT, hmT⟩ := hRestore16 (m' := mF) (P' := BigRat.Slot rOut ⋆ CaKeepMem mQSub R)
            (by framecalc using hmF)
          exact ⟨hstT, (hQ 0#64 stF 0 _ (Or.inl rfl) hPSF).2 rfl (hStrip (by framecalc using hmT))⟩)
        (fun Jfail hJfail => ?_)
      wp_unfold
      refine
        ⟨qnH,
          loadVal_of_memSub (hLdSub (by framecalc using hm2C))
            (loadVal_cell64 (by framecalc using hQCells)), ?_⟩
      refine wp_call_spec hIsqrt ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar.bump 16, cs, wRn, q.num, _, hst, har16Wf, hQNum, by framecalc using hm2C,
        fun rc1 st1 rnH rnZ m3 hrc1 hPS1 => ?_⟩
      dsimp only; refine ⟨fun h11 hDenRn hrnGe0 hrnSq hm3 => ?_, fun h01 hm3 => ?_⟩
      · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
        wp_unfold
        refine
          ⟨qdH,
            loadVal_of_memSub (hLdSub (by framecalc using hm3))
              (loadVal_cell64 (by framecalc using hQCells)), ?_⟩
        refine wp_call_spec hIsqrt ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st1, ar.bump 16, cs, wRd, (q.den : Int), _, hPS1.1, har16Wf,
          BigInt.Denotes.mono hPS1.2 hQDen, by framecalc using hm3,
                                                 fun rc2 st2 rdH rdZ m4 hrc2 hPS2 => ?_⟩
        dsimp only; refine ⟨fun h12 hDenRd hrdGe0 hrdSq hm4 => ?_, fun h02 hm4 => ?_⟩
        · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
          wp_unfold
          have hPS02 : CaPoolStep st st2 := ⟨hPS2.1, PoolState.Extends.trans hPS1.2 hPS2.2⟩
          obtain ⟨mSl, mOSl, huSl, hdSl, ⟨u0, u1, hSl⟩, hOSl⟩ := sep_iff.mp
            (by framecalc using hm4 : (BigRat.Slot rOut ⋆ _) m4)
          have hm4Sl := sep_iff.mpr ⟨mSl, mOSl, huSl, hdSl, hSl, hOSl⟩
          refine ⟨rnH, loadVal_cell64 (by framecalc using hm4Sl), ?_⟩
          obtain ⟨hstN, hmN⟩ :=
            store_cell64 (m := m4) rnH (by framecalc using hm4Sl : (cell64 rOut u0 ⋆ _) m4)
          refine ⟨hstN, ?_⟩; generalize storeMem m4 i64 rOut rnH = ms1 at hmN ⊢
          refine ⟨rdH, loadVal_cell64 (by framecalc using hmN), ?_⟩
          obtain ⟨hstD, hmD⟩ :=
            store_cell64 rdH (by framecalc using hmN : (cell64 (rOut + 8#64) u1 ⋆ _) ms1)
          refine ⟨hstD, ?_⟩; generalize storeMem ms1 i64 (rOut + 8#64) rdH = ms2 at hmD ⊢
          obtain ⟨hstT, hmT⟩ := hRestore16 (m' := ms2)
            (P' := cell64 rOut rnH ⋆ cell64 (rOut + 8#64) rdH ⋆ CaKeepMem mQSub R)
            (by framecalc using hmD)
          refine ⟨hstT, ?_⟩
          generalize storeMem ms2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = ms3 at hmT ⊢
          have hrdPos : 0 < rdZ := by
            have hdenPos : (0 : Int) < (q.den : Int) := Int.natCast_pos.mpr q.den_pos
            by_cases h0 : rdZ = 0
            · rw [h0] at hrdSq; omega
            · omega
          have hGcd1 : Nat.gcd rnZ.natAbs rdZ.natAbs = 1 := by
            have hg := q.reduced
            let g := Nat.gcd rnZ.natAbs rdZ.natAbs
            have hgn : g ∣ rnZ.natAbs := Nat.gcd_dvd_left _ _
            have hgd : g ∣ rdZ.natAbs := Nat.gcd_dvd_right _ _
            have hgq1 : g ∣ q.num.natAbs := by
              have : q.num.natAbs = rnZ.natAbs * rnZ.natAbs := by
                rw [← hrnSq, Int.natAbs_mul]
              rw [this]; exact Nat.dvd_trans hgn (Nat.dvd_mul_right _ _)
            have hgq2 : g ∣ q.den := by
              have : q.den = rdZ.natAbs * rdZ.natAbs := by
                have h1 : ((q.den : Int)).natAbs = (rdZ * rdZ).natAbs :=
                  congrArg Int.natAbs hrdSq.symm
                simpa [Int.natAbs_mul] using h1
              rw [this]; exact Nat.dvd_trans hgd (Nat.dvd_mul_right _ _)
            exact Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd hgq1 hgq2)
          let r : Rat := ⟨rnZ, rdZ.natAbs, by omega, hGcd1⟩
          have hmAt :
            (CaCtxFullAt L ctx st2 ar cs ⋆ BigRat.AtRat st2 rOut r ⋆ CaKeepMem mQSub R) ms3 := by
            obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp
              (by framecalc using hmT : ((cell64 rOut rnH ⋆ cell64 (rOut + 8#64) rdH) ⋆ _) ms3)
            have hRatM1 : BigRat.AtRat st2 rOut r m1 := by
              refine ⟨rnH, rdH, h1, ?_, ?_⟩
              · simpa [BigRat.ofRat, r] using BigInt.Denotes.mono hPS2.2 hDenRn
              · have : ((BigRat.ofRat r).den : Int) = rdZ := by simp [BigRat.ofRat, r]; omega
                rw [this]; exact hDenRd
            have ht := sep_iff.mpr ⟨m1, m2, hu, hd, hRatM1, h2⟩; framecalc using ht
          have hrNonneg : 0 ≤ r := by
            have hrr : r = (rnZ : Rat) / (rdZ.natAbs : Rat) := by
              rw [← Rat.mkRat_eq_div]; exact (Rat.mkRat_self r).symm
            rw [hrr, Rat.div_def]
            exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hrnGe0)
              (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))
          have hrSq : r * r = q := by
            have hrr : r = (rnZ : Rat) / (rdZ : Rat) := by
              rw [show (rdZ : Rat) = (rdZ.natAbs : Rat) by
                rw [← Rat.intCast_natCast, show (rdZ.natAbs : Int) = rdZ by omega]]
              rw [← Rat.mkRat_eq_div]; exact (Rat.mkRat_self r).symm
            have hqq : q = (q.num : Rat) / (q.den : Rat) := by
              rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
            have hrdNe : (rdZ : Rat) ≠ 0 := by
              intro h; rw [← Rat.intCast_zero] at h; have := Rat.intCast_inj.mp h; omega
            rw [hrr, hqq, Rat.div_def, Rat.div_def, ← hrnSq, ← Rat.intCast_natCast q.den,
              ← hrdSq, Rat.intCast_mul, Rat.intCast_mul]
            grind
          exact (hQ 1#64 st2 r _ (Or.inr rfl) hPS02).1 rfl hrNonneg hrSq (hStrip hmAt)
        · subst h02; fbranch _hok2 hbad2
          · exact hJfail m4
              ⟨st2, rnH, wRd, ⟨hPS2.1, PoolState.Extends.trans hPS1.2 hPS2.2⟩, by
                  framecalc using hm4⟩
          · exact absurd rfl hbad2
      · subst h01; fbranch _hok1 hbad1
        · exact hJfail m3 ⟨st1, wRn, wRd, hPS1, by framecalc using hm3⟩
        · exact absurd rfl hbad1

/-! ## 4. `ca_sqrt_squarefree_int_wp` (Fn 37) -/

theorem ca_sqrt_squarefree_int_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzSpec)
    (hArbSqrt : Γ.Has "arb_sqrt" CaDeps.arbSqrtSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hSetQqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec) :
    ∀ xs m Q X,
      caSqrtSquarefreeIntFullSpec xs m Q X → Func.wp Γ ca_sqrt_squarefree_int.body xs m Q X := by
  rintro ⟨ctx, resPtr, dH, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, d, R, hst, har, hdGe1, hDenD, hm, hQ⟩
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
    (m' : Mem 64),
      CaStep st st' ar ar' cs cs' → (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
    exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  dsimp only [Func.wp, ca_sqrt_squarefree_int, ca_sqrt_squarefree_int_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm),
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 104) hAlloc har rfl 104#64 rfl (by decide)
    (by framecalc using hm) (fun qd ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 24) hAlloc har1 rfl 24#64 rfl (by decide)
    (by framecalc using hm1) (fun csP ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 40) hAlloc har2 rfl 40#64 rfl (by decide)
    (by framecalc using hm2) (fun db ar3 m3 har3 hExt3 hm3 => ?_)
  have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
  have hFailA : Q (0#64, ()) m3 :=
    hFail st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (by framecalc using hm3)
  fbranch h1 h1Nz; · exact hFailA
  fbranch h2 h2Nz; · exact hFailA
  fbranch h3 h3Nz; · exact hFailA
  simp only
    [show qd ≠ 0#64 from h1Nz, show csP ≠ 0#64 from h2Nz, show db ≠ 0#64 from h3Nz, ↓reduceIte]
      at hm3
  -- `neg_d = bi_neg(pool, d)`
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm3 : (CaCtxFullAt L ctx st ar3 cs ⋆ _) m3)
  refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
  refine
    ⟨st, d, _, hst, hDenD, by framecalc using hSpP, fun negD st4 m4 hst4 hExt4 hNegRes hm4 => ?_⟩
  dsimp only; wp_unfold
  have hm4Ctx := hReP st4 _ m4 (by
    have s1 :=
      sep_mono (P' := Fp st4) (fun _ h => hMoP st st4 _ hExt4 h)
        (by framecalc using hm4 : (Fp st ⋆ _) m4)
    framecalc using s1)
  have hStep04 : CaStep st st4 ar ar3 cs cs := CaStep.of_poly ⟨hst4, hExt4, har3, hExt03⟩
  fbranch hnd0 hndNz
  · exact hFail st4 ar3 cs _ m4 hStep04 (by framecalc using hm4Ctx)
  rcases hNegRes with h0 | hDenNegD
  · exact absurd h0 hndNz
  -- Split `region csP 24` -> 3 cells, `region qd 104` -> 3 header cells + `ArbSlot (qd + 24)` +
  -- `ArbSlot (qd + 64)`, `region db 40` -> `ArbSlot db`
  have hReg24 : ∀ {p : BitVec 64} {m0 : Mem 64}, region p 24 m0 →
      (∃ w0 w1 w2, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m0) := by
    intro p m0 h
    rw [show (24 : Nat) = 8 + (8 + 8) by decide, region_split (by decide), region_split (by decide)]
      at h
    obtain ⟨mA, mBC, rfl, hd1, hA, hBC⟩ := sep_iff.mp h
    obtain ⟨mB, mC, rfl, hd2, hB, hC⟩ := sep_iff.mp hBC
    obtain ⟨w0, hw0⟩ := region8_to_cell64 hA
    obtain ⟨w1, hw1⟩ := region8_to_cell64 hB
    obtain ⟨w2, hw2⟩ := region8_to_cell64 hC
    refine ⟨w0, w1, w2, ?_⟩
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hw2
    have h1 :=
      sep_iff.mpr ⟨mA, mB.union mC, rfl, hd1, hw0, sep_iff.mpr ⟨mB, mC, rfl, hd2, hw1, hw2⟩⟩
    framecalc using h1
  have hReg104 : ∀ {p : BitVec 64} {m0 : Mem 64}, region p 104 m0 →
      (∃ w0 w1 w2, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        ArbSlot (p + 24#64) ⋆ ArbSlot (p + 64#64)) m0) := by
    intro p m0 h
    rw [show (104 : Nat) = 24 + (40 + 40) by
        decide, region_split (by decide), region_split (by decide)] at h
    obtain ⟨mH, mAB, rfl, hd1, hH, hAB⟩ := sep_iff.mp h
    obtain ⟨mA, mB, rfl, hd2, hA, hB⟩ := sep_iff.mp hAB
    obtain ⟨w0, w1, w2, hw⟩ := hReg24 hH
    have hA' := caTail_region40_to_arbSlot hA
    have hB' := caTail_region40_to_arbSlot hB
    rw [BitVec.add_assoc, show (24#64 : BitVec 64) + 40#64 = 64#64 by decide] at hB'
    refine ⟨w0, w1, w2, ?_⟩
    have h1 := sep_iff.mpr ⟨mH, mA.union mB, rfl, hd1, hw, sep_iff.mpr ⟨mA, mB, rfl, hd2, hA', hB'⟩⟩
    framecalc using h1
  obtain ⟨mCs, mOCs, huCs, hdCs, hCs, hOCs⟩ :=
    sep_iff.mp (by framecalc using hm4Ctx : (region csP 24 ⋆ _) m4)
  obtain ⟨c0, c1, c2, hCs3⟩ := hReg24 hCs
  have hT1 := sep_iff.mpr ⟨mCs, mOCs, huCs, hdCs, hCs3, hOCs⟩
  obtain ⟨mQd, mOQd, huQd, hdQd, hQd, hOQd⟩ :=
    sep_iff.mp (by framecalc using hT1 : (region qd 104 ⋆ _) m4)
  obtain ⟨q0, q1, q2, hQd5⟩ := hReg104 hQd
  have hT2 := sep_iff.mpr ⟨mQd, mOQd, huQd, hdQd, hQd5, hOQd⟩
  have hm4Sl := sep_mono (P' := ArbSlot db) (fun _ h => caTail_region40_to_arbSlot h)
    (by framecalc using hT2 : (region db 40 ⋆ _) m4)
  -- 6 stores: `cs[0] = negD`, `cs[1] = 1`, `cs[2] = 3`, `qd.coeffs = cs`, `qd.len = 3`, `qd.alloc =
  -- 3`
  rw [show csP + (0 : BitVec 64) * 8 = csP by bv_normalize]
  obtain ⟨hs1, hmS1⟩ :=
    store_cell64 (m := m4) negD (by framecalc using hm4Sl : (cell64 csP c0 ⋆ _) m4)
  refine ⟨hs1, ?_⟩; generalize storeMem m4 i64 csP negD = ms1 at hmS1 ⊢
  rw [show csP + (1 : BitVec 64) * 8 = csP + 8#64 by bv_normalize]
  obtain ⟨hs2, hmS2⟩ :=
    store_cell64 1#64 (by framecalc using hmS1 : (cell64 (csP + 8#64) c1 ⋆ _) ms1)
  refine ⟨hs2, ?_⟩; generalize storeMem ms1 i64 (csP + 8#64) 1#64 = ms2 at hmS2 ⊢
  rw [show csP + (2 : BitVec 64) * 8 = csP + 16#64 by bv_normalize]
  obtain ⟨hs3, hmS3⟩ :=
    store_cell64 3#64 (by framecalc using hmS2 : (cell64 (csP + 16#64) c2 ⋆ _) ms2)
  refine ⟨hs3, ?_⟩; generalize storeMem ms2 i64 (csP + 16#64) 3#64 = ms3 at hmS3 ⊢
  obtain ⟨hs4, hmS4⟩ := store_cell64 csP (by framecalc using hmS3 : (cell64 qd q0 ⋆ _) ms3)
  refine ⟨hs4, ?_⟩; generalize storeMem ms3 i64 qd csP = ms4 at hmS4 ⊢
  obtain ⟨hs5, hmS5⟩ :=
    store_cell64 3#64 (by framecalc using hmS4 : (cell64 (qd + 8#64) q1 ⋆ _) ms4)
  refine ⟨hs5, ?_⟩; generalize storeMem ms4 i64 (qd + 8#64) 3#64 = ms5 at hmS5 ⊢
  obtain ⟨hs6, hmS6⟩ :=
    store_cell64 3#64 (by framecalc using hmS5 : (cell64 (qd + 16#64) q2 ⋆ _) ms5)
  refine ⟨hs6, ?_⟩; generalize storeMem ms5 i64 (qd + 16#64) 3#64 = ms6 at hmS6 ⊢
  -- `arb_set_fmpz(db, d)`
  refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
  refine
    ⟨st4, d, _, hst4, BigInt.Denotes.mono hExt4 hDenD, by framecalc using hmS6, fun m5 hm5 => ?_⟩
  dsimp only; wp_unfold
  -- `arb_sqrt(ctx->arb, qd + 24, db, 128)`
  obtain ⟨Fa, hSpA, hMoA, hReA⟩ :=
    caCtxFullAt_split_arb (by framecalc using hm5 : (CaCtxFullAt L ctx st4 ar3 cs ⋆ _) m5)
  refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hm5), ?_⟩
  have hNeQdDb : qd + 24#64 ≠ db :=
    arbSlot_ne_arbAtC (by framecalc using hm5 : (ArbSlot (qd + 24#64) ⋆ ArbAt st4 db _ ⋆ _) m5)
  refine wp_call_spec hArbSqrt ?_; dsimp only [vals, Arg.val]
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st4, .ball (RatBall.point (d : Rat)), _, hst4,
    by
      simp only [show qd + 24 ≠ db from hNeQdDb, ↓reduceIte]; framecalc using hSpA,
                                                                fun rcS st5 vr m6 hrcS hPS5 => ?_⟩
  dsimp only; refine ⟨fun h1S hContS hm6 => ?_, fun h0S hm6 => ?_⟩
  · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
    simp only [show qd + 24 ≠ db from hNeQdDb, ↓reduceIte] at hm6
    have hm6Ctx := hReA st5 _ m6 (by
      have s1 :=
        sep_mono (P' := Fa st5) (fun _ h => hMoA st4 st5 _ hPS5.2 h)
          (by framecalc using hm6 : (Fa st4 ⋆ _) m6)
      framecalc using s1)
    have hStep05 : CaStep st st5 ar ar3 cs cs := CaStep.trans hStep04 (CaStep.of_pool hPS5 har3)
    -- `arb_is_positive(pool, qd + 24)`
    wp_unfold
    obtain ⟨Fp5, hSpP5, _, hReP5⟩ :=
      caCtxFullAt_split_pool (by framecalc using hm6Ctx : (CaCtxFullAt L ctx st5 ar3 cs ⋆ _) m6)
    refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
    refine ⟨st5, vr, _, hPS5.1, by framecalc using hSpP5, fun rcP hrcP hPos => ?_⟩
    dsimp only; fbranch hPos0 hPosNz
    · wp_unfold; exact hFail st5 ar3 cs _ m6 hStep05 (by framecalc using hm6Ctx)
    have hrcP1 : rcP = 1#64 := by rcases hrcP with rfl | rfl; exact absurd rfl hPosNz; rfl
    -- `arb_zero(qd + 64)`
    wp_unfold
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st5, _, hPS5.1, by framecalc using hm6Ctx, fun m7 hm7 => ?_⟩
    dsimp only
    -- Build `CaDeps.QqbarQSepAt st5 qd [-d, 0, 1] (cSqrt d, 0)`!
    have hdNN : (0 : CReal) ≤ CReal.ofRat (d : Rat) :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
    have hQSep : CaQqbarQSep [-d, 0, 1] (cSqrt (CReal.ofRat (d : Rat)), 0)
      (vr, .ball (RatBall.point 0)) :=
      caQqbarQSep_sqrt_pos hdGe1
        (hContS (CReal.ofRat (d : Rat)) (ArbVal.contains_point _) hdNN) (hPos hrcP1)
    have hRoot : evalZPolyC [-d, 0, 1] (cSqrt (CReal.ofRat (d : Rat)), 0) = (0, 0) := by
      simp only [evalZPolyC]
      have hsq : cSqrt (CReal.ofRat (d : Rat)) * cSqrt (CReal.ofRat (d : Rat)) =
        CReal.ofRat (d : Rat) :=
        cSqrt_mul_self hdNN
      have hneg : CReal.ofRat ((-d : Int) : Rat) = -CReal.ofRat (d : Rat) := by
        rw [Rat.intCast_neg, CReal.ofRat_neg]
      have h0 : CReal.ofRat ((0 : Int) : Rat) = 0 := by rw [Rat.intCast_zero, CReal.ofRat_zero]
      have h1 : CReal.ofRat ((1 : Int) : Rat) = 1 := by rw [Rat.intCast_one, CReal.ofRat_one]
      rw [hneg, h0, h1]
      apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
    have hQqAt : (CaCtxFullAt L ctx st5 ar3 cs ⋆ CaFullSlot resPtr ⋆
        CaDeps.QqbarQSepAt st5 qd [-d, 0, 1] (cSqrt (CReal.ofRat (d : Rat)), 0) ⋆
        ArbAt st5 db (.ball (RatBall.point (d : Rat))) ⋆ R) m7 := by
      obtain ⟨mP, mOP, huP, hdP, hP, hOP⟩ := sep_iff.mp (by framecalc using hm7 :
        ((cell64 qd csP ⋆ cell64 (qd + 8#64) 3#64 ⋆ cell64 (qd + 16#64) 3#64 ⋆
          cell64 csP negD ⋆ cell64 (csP + 8#64) 1#64 ⋆ cell64 (csP + 16#64) 3#64) ⋆ _) m7)
      have hPolyAt : FmpzPolyAt st5 qd [-d, 0, 1] mP := by
        have hOneD : BigInt.Denotes st5 3#64 1 :=
          Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
        have hZeroD : BigInt.Denotes st5 1#64 0 :=
          Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
        have hNormP : zPolyIsNormal [-d, 0, 1] := rfl
        refine ⟨hNormP, csP, [negD, 1#64, 3#64], [], rfl, by simp,
          ⟨BigInt.Denotes.mono hPS5.2 hDenNegD, hZeroD, hOneD, trivial⟩, ?_⟩
        simp only [List.append_nil, array64]
        framecalc using hP
      have hT1 := sep_iff.mpr ⟨mP, mOP, huP, hdP, hPolyAt, hOP⟩
      obtain ⟨mQ, mOQ, huQ, hdQ, hQ1, hOQ⟩ := sep_iff.mp (by framecalc using hT1 :
        ((FmpzPolyAt st5 qd [-d, 0, 1] ⋆
          (ArbAt st5 (qd + 24#64) vr ⋆ ArbAt st5 (qd + 64#64) (.ball (RatBall.point 0)))) ⋆ _) m7)
      have hQq : CaDeps.QqbarQSepAt st5 qd [-d, 0, 1] (cSqrt (CReal.ofRat (d : Rat)), 0) mQ := by
        refine ⟨(vr, .ball (RatBall.point 0)), by simp, hRoot, hQSep, ?_⟩
        unfold AcbAt
        simp only [BitVec.add_assoc, show (24#64 : BitVec 64) + 40#64 = 64#64 by decide]
        exact hQ1
      have hT2 := sep_iff.mpr ⟨mQ, mOQ, huQ, hdQ, hQq, hOQ⟩
      framecalc using hT2
    -- `return ca_set_qqbar(ctx, res, qd)`
    refine wp_call_spec hSetQqbar ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st5, ar3, cs, [-d, 0, 1], (cSqrt (CReal.ofRat (d : Rat)), 0), _, hPS5.1, har3,
      by framecalc using hQqAt, fun rcQ stQ arQ csQ xrQ mQ hrcQ hPSQ hcsQ hLNQ hCQQ => ?_⟩
    have hCQStep : cs.CanonQuad → csQ.CanonQuad := fun hcq =>
      hCQQ hcq ⟨fun h => by injection h with h0; omega, fun d' _ h => by
        have hEq : d' = d := by injection h with h0; omega
        subst hEq; rfl⟩
    have hStep0Q : CaStep st stQ ar arQ cs csQ :=
      ⟨hPSQ.1, PoolState.Extends.trans hStep05.2.1 hPSQ.2.1, hPSQ.2.2.1,
       ArenaState.Extends.trans hStep05.2.2.2.1 hPSQ.2.2.2, hcsQ, hCQStep, hLNQ⟩
    dsimp only; refine ⟨fun h1Q hwfQ hscQ hDenQ hmQ => ?_, fun h0Q hmQ => ?_⟩
    · subst h1Q; wp_unfold
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mQ)
        (P := CaDeps.QqbarQSepAt stQ qd [-d, 0, 1] (cSqrt (CReal.ofRat (d : Rat)), 0) ⋆
          ArbAt st5 db (.ball (RatBall.point (d : Rat)))) hPSQ.2.2.1 (by framecalc using hmQ)
      exact (hQ 1#64 stQ arF csQ xrQ mQ (Or.inr rfl)
        (CaStep.trans hStep0Q (CaStep.of_arena hPSQ.1 harF hExtF))).1 rfl hwfQ hscQ hDenQ
          (by framecalc using hmF)
    · subst h0Q; wp_unfold
      exact hFail stQ arQ csQ _ mQ hStep0Q (by framecalc using hmQ)
  · subst h0S; fbranch _hokS hbadS
    · wp_unfold; simp only [show qd + 24 ≠ db from hNeQdDb, ↓reduceIte] at hm6
      have hm6Ctx := hReA st5 _ m6 (by
        have s1 :=
          sep_mono (P' := Fa st5) (fun _ h => hMoA st4 st5 _ hPS5.2 h)
            (by framecalc using hm6 : (Fa st4 ⋆ _) m6)
        framecalc using s1)
      exact hFail st5 ar3 cs _ m6 (CaStep.trans hStep04 (CaStep.of_pool hPS5 har3))
        (by framecalc using hm6Ctx)
    · exact absurd rfl hbadS

/-! ## 5. `ca_sqrt_pos_int_wp` (Fn 38) -/

private theorem caSqrtPosInt_ediv_props {stP : PoolState} {curH : BitVec 64}
    {p cnt : Nat} {curZ curKZ qKZ : Int}
    (hp : 2 ≤ p) (hcurK1 : 1 ≤ curKZ) (hqKDef : qKZ = curKZ.ediv p)
    (hremK0 : curKZ.emod p = 0) (hCurPow : curKZ * (p : Int) ^ cnt = curZ)
    (hDenCur : BigInt.Denotes stP curH curZ) :
    1 ≤ qKZ ∧ qKZ < curKZ ∧ qKZ * (p : Int) ^ (cnt + 1) = curZ ∧ cnt + 1 < 2 ^ 40 := by
  have hcurKMul : curKZ = qKZ * (p : Int) := by
    have ⟨c, hc⟩ : ∃ c : Nat, curKZ = c := ⟨curKZ.toNat, by omega⟩
    rw [hc] at hqKDef hremK0 ⊢
    have h1 : (c : Int).ediv (p : Int) = ((c / p : Nat) : Int) := rfl
    have h2 : (c : Int).emod (p : Int) = ((c % p : Nat) : Int) := rfl
    rw [h1] at hqKDef; rw [h2] at hremK0
    have hMod0 : c % p = 0 := by omega
    have hDiv : p * (c / p) + c % p = c := Nat.div_add_mod c p
    rw [hqKDef]; have : (c / p) * p = c := by rw [Nat.mul_comm]; omega
    exact_mod_cast this.symm
  have hqKGe1 : 1 ≤ qKZ := by
    by_cases hle : qKZ ≤ 0
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ (p : Int)); omega
    · omega
  have hqKLt : qKZ < curKZ := by
    have h1 : 2 * qKZ ≤ (p : Int) * qKZ := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    grind
  have hCurPowNext : qKZ * (p : Int) ^ (cnt + 1) = curZ := by rw [Int.pow_succ]; grind
  have hcntNextLt : cnt + 1 < 2 ^ 40 := by
    have hpow2 : 2 ^ (cnt + 1) ≤ p ^ (cnt + 1) := Nat.pow_le_pow_left (by omega) _
    have hmul : p ^ (cnt + 1) ≤ qKZ.natAbs * p ^ (cnt + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hnatEq : qKZ.natAbs * p ^ (cnt + 1) = curZ.natAbs := by
      have h1 : (qKZ * (p : Int) ^ (cnt + 1)).natAbs = curZ.natAbs :=
        congrArg Int.natAbs hCurPowNext
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1; exact h1
    have hlt35 : cnt + 1 < 2 ^ 35 := bigInt_denotes_pow_le_lt hDenCur (by omega)
    omega
  exact ⟨hqKGe1, hqKLt, hCurPowNext, hcntNextLt⟩

private theorem caSqrtPosInt_mul_pre {L : CaCtxLayout} {ctx acc fac : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {accE facE : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st acc accE ⋆ CaFullAt st fac facE ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaBinPre L st cs acc acc fac accE facE (CaFullAt st fac facE ⋆ F)) m := by
  obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st acc accE ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hO)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caSqrtPosInt_odd_mul_den {radZ : Int} {p : Nat} (hrad : 1 ≤ radZ) :
    CComplex.cMul (cSqrt (CReal.ofRat (radZ : Rat)), 0) (cSqrt (CReal.ofRat ((p : Int) : Rat)), 0) =
    (cSqrt (CReal.ofRat ((radZ * (p : Int) : Int) : Rat)), 0) := by
  apply CComplex.ext
  · dsimp only [CComplex.cMul]
    have hrNN : (0 : CReal) ≤ CReal.ofRat (radZ : Rat) :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
    have hpNN : (0 : CReal) ≤ CReal.ofRat ((p : Int) : Rat) :=
      (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
    rw [show CReal.ofRat ((radZ * (p : Int) : Int) : Rat) =
      CReal.ofRat (radZ : Rat) * CReal.ofRat ((p : Int) : Rat) by
      rw [Rat.intCast_mul, CReal.ofRat_mul], cSqrt_mul_nonneg hrNN hpNN]; grind
  · dsimp only [CComplex.cMul]; grind

private theorem caSqrtPosInt_div_step (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSqrtSf : Γ.Has "ca_sqrt_squarefree_int" caSqrtSquarefreeIntFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    {L : CaCtxLayout} {ctx resPtr rslot remSlot acc fac sqH curH wRs wRem : BitVec 64}
    {p : Nat} {n sqZ curZ radZ : Int}
    {st stP : PoolState} {ar arP : ArenaState} {cs csP : CaCtxState} {accE : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mlP : Mem 64}
    {Jp : Cont [i64, i64, i64]} {Jexit : Cont []}
    (hRemNz : remSlot ≠ 0#64) (hpGe2 : 2 ≤ p) (hpLe : p ≤ 1002)
    (hsqGe1 : 1 ≤ sqZ) (hcurGe1 : 1 ≤ curZ) (hradGe1 : 1 ≤ radZ)
    (hProdEq : sqZ * sqZ * curZ * radZ = n)
    (hDenSq : BigInt.Denotes stP sqH sqZ) (hDenCur : BigInt.Denotes stP curH curZ)
    (hStepP : CaStep st stP ar arP cs csP) (hcsPWf : csP.Wf L)
    (hwfAcc : CaElemWf csP accE) (hscAcc : caFieldScale csP (caElemFieldIdx accE) = 1)
    (hDenAcc : caDen csP.toRef accE = some (cSqrt (CReal.ofRat (radZ : Rat)), 0))
    (hmlP : (CaCtxFullAt L ctx stP arP csP ⋆ cell64 rslot wRs ⋆ cell64 remSlot wRem ⋆
             CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) mlP)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hJexit : ∀ m0, m0 = mlP → Jexit () m0)
    (hNext : ∀ (p' : Nat) (sqH' curH' : BitVec 64) (sqZ' curZ' radZ' : Int)
      (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (accE' : CaElemRef)
      (wRem' : BitVec 64) (m' : Mem 64),
      p < p' → p' ≤ 1002 → 1 ≤ sqZ' → 1 ≤ curZ' → 1 ≤ radZ' →
      sqZ' * sqZ' * curZ' * radZ' = n →
      BigInt.Denotes st' sqH' sqZ' → BigInt.Denotes st' curH' curZ' →
      CaStep st st' ar ar' cs cs' → CaElemWf cs' accE' →
      caFieldScale cs' (caElemFieldIdx accE') = 1 →
      caDen cs'.toRef accE' = some (cSqrt (CReal.ofRat (radZ' : Rat)), 0) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ cell64 rslot wRs ⋆ cell64 remSlot wRem' ⋆
       CaFullAt st' acc accE' ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) m' →
      Jp (sqH', curH', BitVec.ofNat 64 p', ()) m') :
    wp Γ Q X
      (.let_
        { code := .cmp .ule i64 .bool rfl, args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 1000, ()) }
          fun p14 =>
       .jnz (Arg.var p14.1)
         (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
            (Arg.var L.poolPtr, Arg.var curH, Arg.imm 3, ()) fun p15 =>
          .let_ { code := .sext 32 64, args := (Arg.imm 0, ()) } fun p16 =>
          .let_
            { code := .cmp .sgt i64 .bool rfl, args := (Arg.var p15.1, Arg.var p16.1, ()) }
              fun p17 =>
          .jnz (Arg.var p17.1)
            (.call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
               (Arg.var L.poolPtr, Arg.var (BitVec.ofNat 64 p), ()) fun p18 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var p18.1, Arg.imm 0, ()) } fun p19 =>
             .jnz (Arg.var p19.1) (.ret (Arg.imm 0, ()))
               (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
                  (Arg.var L.poolPtr, Arg.var curH, Arg.var p18.1, Arg.var remSlot, ()) fun p20 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var p20.1, Arg.imm 0, ()) }
                    fun p21 =>
                .jnz (Arg.var p21.1) (.ret (Arg.imm 0, ()))
                  (.group (sig := [[i64, i64, i64]]) (fun _Js2 =>
                    Blocks.cons (fun pq =>
                      .group (sig := [[i64]]) (fun _Js3 =>
                        Blocks.cons (fun p22 =>
                          .jump Jp (Arg.var pq.1, Arg.var pq.2.1, Arg.var p22.1, ())) Blocks.nil)
                      fun JpN =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args :=
                          (Arg.var (BitVec.ofNat 64 p), Arg.imm 2, ()) } fun pb =>
                      .jnz (Arg.var pb.1) (.jump JpN.1 (Arg.imm 3, ()))
                        (.let_
                          { code := .add i64, args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 2, ()) }
                            fun pn =>
                         .jump JpN.1 (Arg.var pn.1, ()))) Blocks.nil)
                   fun Jnext =>
                   .load i64 (Arg.var remSlot) fun ld3 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var ld3, Arg.imm 1, ()) }
                       fun p22 =>
                   .jnz (Arg.var p22.1)
                     (.group (sig := [[i64, i64, i64]]) (fun Js2 =>
                       Blocks.cons (fun p23 =>
                         .load i64 (Arg.var remSlot) fun ld4 =>
                         .let_
                           { code := .cmp .eq i64 .bool rfl, args := (Arg.var ld4, Arg.imm 1, ()) }
                             fun p24 =>
                         .jnz (Arg.var p24.1)
                           (.let_
                             { code := .add i64, args := (Arg.var p23.2.2.1, Arg.imm 1, ()) }
                               fun pc =>
                            .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
                              (Arg.var L.poolPtr, Arg.var p23.2.1, Arg.var p18.1,
                               Arg.var remSlot, ()) fun p25 =>
                            .let_
                              { code := .cmp .eq i64 .bool rfl, args :=
                                (Arg.var p25.1, Arg.imm 0, ()) } fun p26 =>
                            .jnz (Arg.var p26.1) (.ret (Arg.imm 0, ()))
                              (.jump Js2.1 (Arg.var p23.2.1, Arg.var p25.1, Arg.var pc.1, ())))
                           (.let_
                             { code := .lshr i64, args := (Arg.var p23.2.2.1, Arg.imm 1, ()) }
                               fun p25 =>
                            .group (sig := [[i64, i64]]) (fun Js3 =>
                              Blocks.cons (fun p26 =>
                                .let_
                                  { code := .cmp .ugt i64 .bool rfl, args :=
                                    (Arg.var p26.2.1, Arg.imm 0, ()) } fun p27 =>
                                .jnz (Arg.var p27.1)
                                  (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                                    (Arg.var L.poolPtr, Arg.var p26.1, Arg.var p18.1, ()) fun pm =>
                                   .let_
                                     { code := .cmp .eq i64 .bool rfl, args :=
                                       (Arg.var pm.1, Arg.imm 0, ()) } fun p28 =>
                                   .jnz (Arg.var p28.1) (.ret (Arg.imm 0, ()))
                                     (.let_
                                       { code := .sub i64, args :=
                                         (Arg.var p26.2.1, Arg.imm 1, ()) } fun p29 =>
                                      .jump Js3.1 (Arg.var pm.1, Arg.var p29.1, ())))
                                  (.group (sig := [[]]) (fun _Js4 =>
                                    Blocks.cons (fun _ =>
                                      .jump Jnext.1 (Arg.var p26.1, Arg.var p23.1,
                                        Arg.var p23.2.1, ())) Blocks.nil)
                                   fun Jodd =>
                                   .let_
                                     { code := .and i64, args :=
                                       (Arg.var p23.2.2.1, Arg.imm 1, ()) } fun p28 =>
                                   .let_
                                     { code := .cmp .ne i64 .bool rfl, args :=
                                       (Arg.var p28.1, Arg.imm 0, ()) } fun p29 =>
                                   .jnz (Arg.var p29.1)
                                     (.call (as := [i64, i64, i64]) (bs := [i64])
                                        "ca_sqrt_squarefree_int"
                                        (Arg.var ctx, Arg.var fac, Arg.var p18.1, ()) fun p30 =>
                                      .let_
                                        { code := .cmp .eq i64 .bool rfl, args :=
                                          (Arg.var p30.1, Arg.imm 0, ()) } fun p31 =>
                                      .jnz (Arg.var p31.1) (.ret (Arg.imm 0, ()))
                                        (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                                           (Arg.var ctx, Arg.var acc, Arg.var acc,
                                            Arg.var fac, ()) fun pm2 =>
                                         .let_
                                           { code := .cmp .eq i64 .bool rfl, args :=
                                             (Arg.var pm2.1, Arg.imm 0, ()) } fun pb2 =>
                                         .jnz (Arg.var pb2.1) (.ret (Arg.imm 0, ()))
                                           (.jump Jodd.1 ())))
                                     (.jump Jodd.1 ()))) Blocks.nil)
                             fun Js3 => .jump Js3.1 (Arg.var sqH, Arg.var p25.1, ()))) Blocks.nil)
                      fun Js2 => .jump Js2.1 (Arg.var curH, Arg.var p20.1, Arg.imm 0, ()))
                     (.jump Jnext.1 (Arg.var sqH, Arg.var curH, Arg.var p20.1, ())))))
            (.jump Jexit ()))
         (.jump Jexit ())) mlP := by
  have hpNat : (BitVec.ofNat 64 p).toNat = p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; fbranch hpLe1000 hpGt1000
  rotate_left; · exact hJexit mlP rfl
  have hp1000 : p ≤ 1000 := by
    rw [hpNat, show (1000 : BitVec 64).toNat = 1000 from rfl] at hpLe1000; omega
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hmlP : (CaCtxFullAt L ctx stP arP csP ⋆ _) mlP)
  have hOneDen : BigInt.Denotes stP 3#64 1 :=
    Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨stP, curZ, 1, _, hStepP.1, hDenCur, hOneDen, by framecalc using hSpP, ?_⟩
  dsimp only; wp_unfold; fbranch hcurGt1 hcurLe1
  rotate_left; · exact hJexit mlP rfl
  have hcurLt2 : 1 < curZ := cmpInt64_gt_zero_iff_so.mp hcurGt1
  have hpToInt : (BitVec.ofNat 64 p).toInt = (p : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hpNat]; split <;> omega
  refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
  refine ⟨stP, _, hStepP.1, by framecalc using hSpP, fun ph st1 m1 hst1 hExt1 hPhRes hm1 => ?_⟩
  dsimp only; wp_unfold
  have hPS1 : CaPoolStep stP st1 := ⟨hst1, hExt1⟩
  have hm1F := sep_mono (P' := Fp st1) (fun _ h => hMoP stP st1 _ hExt1 h)
    (by framecalc using hm1 : (Fp stP ⋆ _) m1)
  fbranch hph0 hphNz
  · exact hFail st1 arP csP _ m1 (CaStep.trans hStepP (CaStep.of_pool hPS1 hStepP.2.2.1))
      (by have hc := hReP st1 _ m1 (by framecalc using hm1F); framecalc using hc)
  rcases hPhRes with h0 | hDenPh0
  · exact absurd h0 hphNz
  have hDenPh : BigInt.Denotes st1 ph (p : Int) := by rwa [hpToInt] at hDenPh0
  have hm1Opt : (BiPool.At L.poolPtr st1 ⋆ optCell64 remSlot wRem ⋆ Fp st1 ⋆ cell64 rslot wRs ⋆
      CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) m1 := by
    simp only [optCell64, show remSlot ≠ 0#64 from hRemNz, ↓reduceIte]; framecalc using hm1F
  refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, curZ, (p : Int), wRem, _, hst1, BigInt.Denotes.mono hExt1 hDenCur, hDenPh,
    by framecalc using hm1Opt, fun qH0 remH0 st2 m2 hst2 hExt2 hDiv0 hm2 => ?_⟩
  dsimp only; wp_unfold
  simp only [optCell64, show remSlot ≠ 0#64 from hRemNz, ↓reduceIte] at hm2
  have hExt02 : stP.Extends st2 := PoolState.Extends.trans hExt1 hExt2
  have hPS02 : CaPoolStep stP st2 := ⟨hst2, hExt02⟩
  have hm2F := sep_mono (P' := Fp st2) (fun _ h => hMoP st1 st2 _ hExt2 h)
    (by framecalc using hm2 : (Fp st1 ⋆ _) m2)
  fbranch hq0 hqNz
  · exact hFail st2 arP csP _ m2 (CaStep.trans hStepP (CaStep.of_pool hPS02 hStepP.2.2.1))
      (by have hc := hReP st2 _ m2 (by framecalc using hm2F); framecalc using hc)
  rcases hDiv0 with h0 | ⟨_, hDenQ0, hRem0⟩
  · exact absurd h0 hqNz
  obtain ⟨_, hDenRem0⟩ := hRem0 hRemNz
  -- Join `Jnext` receiving `(sqH', curH', qH')` and stepping `p -> (p == 2) ? 3 : p + 2`
  let StNext := BitVec 64 × BitVec 64 × BitVec 64 × Int × Int × Int ×
    PoolState × ArenaState × CaCtxState × CaElemRef × BitVec 64
  refine wp_join_state (α := StNext) (proj := fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun ⟨sqH', curH', _, sqZ', curZ', radZ', stN, arN, csN, accE', remN⟩ mN =>
      1 ≤ sqZ' ∧ 1 ≤ curZ' ∧ 1 ≤ radZ' ∧ sqZ' * sqZ' * curZ' * radZ' = n ∧
      BigInt.Denotes stN sqH' sqZ' ∧ BigInt.Denotes stN curH' curZ' ∧
      CaStep st stN ar arN cs csN ∧ CaElemWf csN accE' ∧
      caFieldScale csN (caElemFieldIdx accE') = 1 ∧
      caDen csN.toRef accE' = some (cSqrt (CReal.ofRat (radZ' : Rat)), 0) ∧
      (CaCtxFullAt L ctx stN arN csN ⋆ cell64 rslot wRs ⋆ cell64 remSlot remN ⋆
       CaFullAt stN acc accE' ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) mN)
    (fun _ ⟨sqH', curH', _, sqZ', curZ', radZ', stN, arN, csN, accE', remN⟩ mN
      ⟨hsqN, hcurN, hradN, hProdN, hDSqN, hDCurN, hStN, hwfN, hscN, hDenN, hmN⟩ => by
      simp only [Blocks.get]
      refine wp_join_state1 (α := Nat) (proj := BitVec.ofNat 64)
        (fun p' m0 => m0 = mN ∧ p < p' ∧ p' ≤ 1002)
        (fun _ p' m0 ⟨hm0, hpLt, hpLe'⟩ => by
          subst m0; simp only [Blocks.get]; wp_unfold
          exact hNext p' sqH' curH' sqZ' curZ' radZ' stN arN csN accE' remN mN
            hpLt hpLe' hsqN hcurN hradN hProdN hDSqN hDCurN hStN hwfN hscN hDenN hmN)
        (fun JpN hJpN => by
          wp_unfold; fbranch hpEq2 hpNe2
          · have hp2 : p = 2 := by
              have := congrArg BitVec.toNat hpEq2
              rw [hpNat, show (2 : BitVec 64).toNat = 2 from rfl] at this; exact this
            exact hJpN 3 mN ⟨rfl, by omega, by decide⟩
          · rw [show BitVec.ofNat 64 p + 2 = BitVec.ofNat 64 (p + 2) by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : p + 2 < 2 ^ 64)]]
            exact hJpN (p + 2) mN ⟨rfl, by omega, by omega⟩))
    (fun Jnext hJnext => ?_)
  wp_unfold
  refine ⟨remH0, loadVal_cell64 (by framecalc using hm2F), ?_⟩
  fbranch hrem0 hremNz0
  rotate_left
  · have hm2Ctx := hReP st2 _ m2 (by framecalc using hm2F)
    have hm2Acc := sep_mono (P' := CaFullAt st2 acc accE) (fun _ h => CaFullAt.mono hExt02 h)
      (by framecalc using hm2Ctx : (CaFullAt stP acc accE ⋆ _) m2)
    exact hJnext (sqH, curH, qH0, sqZ, curZ, radZ, st2, arP, csP, accE, remH0) m2
      ⟨hsqGe1, hcurGe1, hradGe1, hProdEq, BigInt.Denotes.mono hExt02 hDenSq,
       BigInt.Denotes.mono hExt02 hDenCur,
       CaStep.trans hStepP (CaStep.of_pool hPS02 hStepP.2.2.1),
       hwfAcc, hscAcc, hDenAcc, by framecalc using hm2Acc⟩
  -- Inner loop 1: `while (*rem_slot == BI_ZERO)`
  let St1 := BitVec 64 × BitVec 64 × Nat × Int × Int × BitVec 64 × Int × PoolState
  let Inv1 : St1 → Prop := fun ⟨curK, qK, cnt, curKZ, qKZ, remHK, remKZ, stK⟩ =>
    1 ≤ curKZ ∧ qKZ = curKZ.ediv p ∧ remKZ = curKZ.emod p ∧
    curKZ * (p : Int) ^ cnt = curZ ∧ cnt < 2 ^ 40 ∧ CaPoolStep st2 stK ∧
    BigInt.Denotes stK curK curKZ ∧ BigInt.Denotes stK qK qKZ ∧ BigInt.Denotes stK remHK remKZ
  let Mem1 : St1 → Mem 64 → Prop := fun ⟨_, _, _, _, _, remHK, _, stK⟩ =>
    BiPool.At L.poolPtr stK ⋆ Fp stK ⋆ cell64 rslot wRs ⋆ cell64 remSlot remHK ⋆
    CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R
  refine wp_while_record (α := St1) (proj := fun s => (s.1, s.2.1, BitVec.ofNat 64 s.2.2.1, ()))
    (μ := fun s => s.2.2.2.1.toNat) Inv1 Mem1 emp
    (fun J1 hJ1 => by
      wp_unfold
      exact hJ1 (curH, qH0, 0, curZ, curZ.ediv p, remH0, curZ.emod p, st2) m2
        ⟨hcurGe1, rfl, rfl, by simp, by decide, ⟨hst2, PoolState.Extends.refl st2⟩,
         BigInt.Denotes.mono hExt02 hDenCur, hDenQ0, hDenRem0⟩
        (by dsimp only [Mem1]; framecalc using hm2F))
    (fun J1 ⟨curK, qK, cnt, curKZ, qKZ, remHK, remKZ, stK⟩ mlK
      ⟨hcurK1, hqKDef, hremKDef, hCurPow, hcntLt, hPSK, hDenCurK, hDenQK, hDenRemK⟩ hmlK ih1 => ?_)
  simp only [Blocks.get]; wp_unfold; dsimp only [Mem1] at hmlK
  have hExt0K : stP.Extends stK := PoolState.Extends.trans hExt02 hPSK.2
  have hExt1K : st1.Extends stK := PoolState.Extends.trans hExt2 hPSK.2
  refine ⟨remHK, loadVal_cell64 (by framecalc using hmlK), ?_⟩
  fbranch hrz hrnz
  · have hremK0 : remKZ = 0 := (bigInt_denotes_zero_iff_so hDenRemK).mp hrz
    obtain ⟨hqKGe1, hqKLt, hCurPowNext, hcntNextLt⟩ :=
      caSqrtPosInt_ediv_props (by omega) hcurK1 hqKDef (hremKDef.symm.trans hremK0) hCurPow hDenCur
    have hmlKOpt : (BiPool.At L.poolPtr stK ⋆ optCell64 remSlot remHK ⋆ Fp stK ⋆ cell64 rslot wRs ⋆
        CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) mlK := by
      simp only [optCell64, show remSlot ≠ 0#64 from hRemNz, ↓reduceIte]; framecalc using hmlK
    refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
    refine ⟨stK, qKZ, (p : Int), remHK, _, hPSK.1, hDenQK, BigInt.Denotes.mono hExt1K hDenPh,
      by framecalc using hmlKOpt, fun qN remN stN mN hstN hExtN hDivN hmN => ?_⟩
    dsimp only; wp_unfold
    simp only [optCell64, show remSlot ≠ 0#64 from hRemNz, ↓reduceIte] at hmN
    have hmNF := sep_mono (P' := Fp stN) (fun _ h => hMoP stK stN _ hExtN h)
      (by framecalc using hmN : (Fp stK ⋆ _) mN)
    have hPS0N : CaPoolStep stP stN := ⟨hstN, PoolState.Extends.trans hExt0K hExtN⟩
    fbranch hqn0 hqnNz
    · exact hFail stN arP csP _ mN (CaStep.trans hStepP (CaStep.of_pool hPS0N hStepP.2.2.1))
        (by have hc := hReP stN _ mN (by framecalc using hmNF); framecalc using hc)
    rcases hDivN with h0 | ⟨_, hDenQN, hRemN⟩
    · exact absurd h0 hqnNz
    obtain ⟨_, hDenRemN⟩ := hRemN hRemNz
    rw [bv64_ofNat_add_one (by omega)]
    exact ih1 (qK, qN, cnt + 1, qKZ, qKZ.ediv p, remN, qKZ.emod p, stN) mN (by dsimp only; omega)
      ⟨hqKGe1, rfl, rfl, hCurPowNext, hcntNextLt,
       ⟨hstN, PoolState.Extends.trans hPSK.2 hExtN⟩,
       BigInt.Denotes.mono hExtN hDenQK, hDenQN, hDenRemN⟩
      (by dsimp only [Mem1]; framecalc using hmNF)
  -- Inner loop 2: `pairs = cnt >> 1; while (pairs > 0) { sq_part = bi_mul(sq_part, ph); pairs--; }`
  have hPairsBv : BitVec.ofNat 64 cnt >>> 1 = BitVec.ofNat 64 (cnt / 2) := by
    apply BitVec.eq_of_toNat_eq
    have hShr : (BitVec.ofNat 64 cnt >>> 1).toNat = (BitVec.ofNat 64 cnt).toNat / 2 := by
      simp [Nat.shiftRight_eq_div_pow]
    rw [hShr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cnt / 2 < 2 ^ 64)]
  rw [hPairsBv]
  let St2 := BitVec 64 × Nat × Int × PoolState
  let Inv2 : St2 → Prop := fun ⟨sqM, pairs, sqMZ, stM⟩ =>
    pairs ≤ cnt / 2 ∧ 1 ≤ sqMZ ∧ sqMZ * (p : Int) ^ pairs = sqZ * (p : Int) ^ (cnt / 2) ∧
    CaPoolStep stK stM ∧ BigInt.Denotes stM sqM sqMZ
  let Mem2 : St2 → Mem 64 → Prop := fun ⟨_, _, _, stM⟩ =>
    BiPool.At L.poolPtr stM ⋆ Fp stM ⋆ cell64 rslot wRs ⋆ cell64 remSlot remHK ⋆
    CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R
  refine wp_while_record (α := St2) (proj := fun s => (s.1, BitVec.ofNat 64 s.2.1, ()))
    (μ := fun s => s.2.1) Inv2 Mem2 emp
    (fun J2 hJ2 => by
      wp_unfold
      exact hJ2 (sqH, cnt / 2, sqZ, stK) mlK
        ⟨Nat.le_refl _, hsqGe1, rfl, ⟨hPSK.1, PoolState.Extends.refl stK⟩,
         BigInt.Denotes.mono hExt0K hDenSq⟩
        (by dsimp only [Mem2]; framecalc using hmlK))
    (fun J2 ⟨sqM, pairs, sqMZ, stM⟩ mlM ⟨hpairsLe, hsqM1, hSqPow, hPSM, hDenSqM⟩ hmlM ih2 => ?_)
  simp only [Blocks.get]; wp_unfold; dsimp only [Mem2] at hmlM
  have hExt0M : stP.Extends stM := PoolState.Extends.trans hExt0K hPSM.2
  have hExt1M : st1.Extends stM := PoolState.Extends.trans hExt1K hPSM.2
  have hpairsNat : (BitVec.ofNat 64 pairs).toNat = pairs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fbranch hgt0 hle0
  · have hpPos : 0 < pairs := by
      rw [hpairsNat, show (0 : BitVec 64).toNat = 0 from rfl] at hgt0; exact hgt0
    refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
    refine ⟨stM, sqMZ, (p : Int), _, hPSM.1, hDenSqM, BigInt.Denotes.mono hExt1M hDenPh,
      by framecalc using hmlM, fun sqM' stM' mM' hstM' hExtM' hMulRes hmM' => ?_⟩
    dsimp only; wp_unfold
    have hmM'F := sep_mono (P' := Fp stM') (fun _ h => hMoP stM stM' _ hExtM' h)
      (by framecalc using hmM' : (Fp stM ⋆ _) mM')
    have hPS0M' : CaPoolStep stP stM' := ⟨hstM', PoolState.Extends.trans hExt0M hExtM'⟩
    fbranch hsm0 hsmNz
    · exact hFail stM' arP csP _ mM' (CaStep.trans hStepP (CaStep.of_pool hPS0M' hStepP.2.2.1))
        (by have hc := hReP stM' _ mM' (by framecalc using hmM'F); framecalc using hc)
    rcases hMulRes with h0 | hDenSqM'
    · exact absurd h0 hsmNz
    rw [show BitVec.ofNat 64 pairs - 1 = BitVec.ofNat 64 (pairs - 1) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hpairsNat]; exact hpPos)), hpairsNat,
        show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
    have hPowStep : (sqMZ * (p : Int)) * (p : Int) ^ (pairs - 1) = sqZ * (p : Int) ^ (cnt / 2) := by
      have hp1 : pairs = (pairs - 1) + 1 := by omega
      rw [hp1, Int.pow_succ] at hSqPow; grind
    have hsqMul1 : 1 ≤ sqMZ * (p : Int) := by
      have := Int.mul_pos (by omega : (0 : Int) < sqMZ) (by omega : (0 : Int) < (p : Int)); omega
    exact ih2 (sqM', pairs - 1, sqMZ * (p : Int), stM') mM' (by dsimp only; omega)
      ⟨by omega, hsqMul1, hPowStep, ⟨hstM', PoolState.Extends.trans hPSM.2 hExtM'⟩, hDenSqM'⟩
      (by dsimp only [Mem2]; framecalc using hmM'F)
  -- `pairs = 0`: now `sqMZ = sqZ * p^(cnt / 2)`, handle `(cnt & 1) != 0`
  have hp0 : pairs = 0 := by
    rw [hpairsNat, show (0 : BitVec 64).toNat = 0 from rfl] at hle0; omega
  have hSqEq : sqMZ = sqZ * (p : Int) ^ (cnt / 2) := by
    rw [hp0, Int.pow_zero, Int.mul_one] at hSqPow; exact hSqPow
  have hStep0M : CaStep st stM ar arP cs csP :=
    CaStep.trans hStepP (CaStep.of_pool ⟨hPSM.1, hExt0M⟩ hStepP.2.2.1)
  have hmlMCtx : (CaCtxFullAt L ctx stM arP csP ⋆ cell64 rslot wRs ⋆ cell64 remSlot remHK ⋆
      CaFullAt stM acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) mlM := by
    have s1 := hReP stM _ mlM (by framecalc using hmlM)
    have s2 := sep_mono (P' := CaFullAt stM acc accE) (fun _ h => CaFullAt.mono hExt0M h)
      (by framecalc using s1 : (CaFullAt stP acc accE ⋆ _) mlM)
    framecalc using s2
  refine wp_join0 (fun mO => ∃ radZ' stO arO csO accO,
      1 ≤ radZ' ∧ sqMZ * sqMZ * curKZ * radZ' = n ∧
      CaStep st stO ar arO cs csO ∧ stM.Extends stO ∧ CaElemWf csO accO ∧
      caFieldScale csO (caElemFieldIdx accO) = 1 ∧
      caDen csO.toRef accO = some (cSqrt (CReal.ofRat (radZ' : Rat)), 0) ∧
      (CaCtxFullAt L ctx stO arO csO ⋆ cell64 rslot wRs ⋆ cell64 remSlot remHK ⋆
       CaFullAt stO acc accO ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) mO)
    (fun _ mO
      ⟨radZ', stO, arO, csO, accO, hradO, hProdO, hStO, hExtMO, hwfO, hscO, hDenO, hmO⟩ => by
      simp only [Blocks.get]; wp_unfold
      exact hJnext (sqM, curK, qK, sqMZ, curKZ, radZ', stO, arO, csO, accO, remHK) mO
        ⟨hsqM1, hcurK1, hradO, hProdO, BigInt.Denotes.mono hExtMO hDenSqM,
         BigInt.Denotes.mono (PoolState.Extends.trans hPSM.2 hExtMO) hDenCurK,
         hStO, hwfO, hscO, hDenO, hmO⟩)
    (fun Jodd hJodd => ?_)
  wp_unfold
  have hMod2 : (BitVec.ofNat 64 cnt &&& 1).toNat = cnt % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64), Nat.and_one_is_mod]
  fbranch hOdd hEven
  · have hCntOdd : cnt % 2 = 1 := by
      have hne : (BitVec.ofNat 64 cnt &&& 1).toNat ≠ 0 := fun h => hOdd (by
        apply BitVec.eq_of_toNat_eq; rw [h]; rfl)
      rw [hMod2] at hne; omega
    have hPowSplit : ((p : Int) ^ (cnt / 2)) * ((p : Int) ^ (cnt / 2)) * (p : Int) =
      (p : Int) ^ cnt := by
      rw [← Int.pow_add, ← Int.pow_succ]; congr 1; omega
    have hProdOdd : sqMZ * sqMZ * curKZ * (radZ * (p : Int)) = n := by
      rw [hSqEq]
      have h1 : (sqZ * (p : Int) ^ (cnt / 2)) * (sqZ * (p : Int) ^ (cnt / 2)) * curKZ *
        (radZ * (p : Int)) =
          sqZ * sqZ * (curKZ * ((p : Int) ^ (cnt / 2) * (p : Int) ^ (cnt / 2) * (p : Int))) *
            radZ := by
        grind
      rw [h1, hPowSplit, hCurPow, hProdEq]
    refine wp_call_spec hSqrtSf ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM, arP, csP, (p : Int), _, hPSM.1, hStepP.2.2.1, by omega,
      BigInt.Denotes.mono hExt1M hDenPh, by framecalc using hmlMCtx,
      fun rcS stS arS csS facE mS hrcS hStepS => ?_⟩
    dsimp only; refine ⟨fun h1S hwfF hscF hDenF hmS => ?_, fun h0S hmS => ?_⟩
    · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
      have hStep0S := CaStep.trans hStep0M hStepS
      have hcsPS := hStepS.2.2.2.2.1
      have hmS1 := sep_mono (P' := CaFullAt stS acc accE) (fun _ h => CaFullAt.mono hStepS.2.1 h)
        (by framecalc using hmS : (CaFullAt stM acc accE ⋆ _) mS)
      have hMulPre := caSqrtPosInt_mul_pre (m := mS)
        (F := cell64 rslot wRs ⋆ cell64 remSlot remHK ⋆ CaFullSlot resPtr ⋆ R)
        (by framecalc using hmS1)
      have hscAccS : caFieldScale csS (caElemFieldIdx accE) = 1 := by
        rw [caFieldScale_elem_mono hcsPWf hcsPS hwfAcc]; exact hscAcc
      refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stS, arS, csS, accE, facE, _, hStep0S.1, hStep0S.2.2.1,
        caElemWf_mono_ctx hcsPS hwfAcc, hwfF, hMulPre,
        fun rcM stM2 arM2 csM2 acc1 mM2 hrcM hStepM2 => ?_⟩
      dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM2 => ?_, fun h0M hmM2 => ?_⟩
      · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
        have hmM2' := sep_mono (P' := CaFullSlot fac) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hmM2 : (CaFullAt stS fac facE ⋆ _) mM2)
        have hradMul1 : 1 ≤ radZ * (p : Int) := by
          have := Int.mul_pos (by omega : (0 : Int) < radZ) (by omega : (0 : Int) < (p : Int))
          omega
        refine hJodd mM2 ⟨radZ * (p : Int), stM2, arM2, csM2, acc1, hradMul1, hProdOdd,
          CaStep.trans hStep0S hStepM2, PoolState.Extends.trans hStepS.2.1 hStepM2.2.1,
          hwfM, hscM hscAccS hscF, ?_, by framecalc using hmM2'⟩
        rw [hDenM _ _
          (caDen_mono_ctx hcsPWf hcsPS hDenAcc) hDenF, caSqrtPosInt_odd_mul_den hradGe1]
      · subst h0M; fbranch _hokM hbadM
        · wp_unfold
          exact hFail stM2 arM2 csM2 _ mM2 (CaStep.trans hStep0S hStepM2) (by framecalc using hmM2)
        · exact absurd rfl hbadM
    · subst h0S; fbranch _hokS hbadS
      · wp_unfold
        exact hFail stS arS csS _ mS (CaStep.trans hStep0M hStepS) (by framecalc using hmS)
      · exact absurd rfl hbadS
  · have hCntEven : cnt % 2 = 0 := by
      have h0 : (BitVec.ofNat 64 cnt &&& 1).toNat = 0 := by rw [hEven]; rfl
      rwa [hMod2] at h0
    have hPowSplit : ((p : Int) ^ (cnt / 2)) * ((p : Int) ^ (cnt / 2)) = (p : Int) ^ cnt := by
      rw [← Int.pow_add]; congr 1; omega
    have hProdEven : sqMZ * sqMZ * curKZ * radZ = n := by
      rw [hSqEq]
      have h1 : (sqZ * (p : Int) ^ (cnt / 2)) * (sqZ * (p : Int) ^ (cnt / 2)) * curKZ * radZ =
          sqZ * sqZ * (curKZ * ((p : Int) ^ (cnt / 2) * (p : Int) ^ (cnt / 2))) * radZ := by grind
      rw [h1, hPowSplit, hCurPow, hProdEq]
    exact hJodd mlM ⟨radZ, stM, arP, csP, accE, hradGe1, hProdEven, hStep0M,
      PoolState.Extends.refl stM, hwfAcc, hscAcc, hDenAcc, by framecalc using hmlMCtx⟩

theorem ca_sqrt_pos_int_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hIsqrt : Γ.Has "ca_bi_isqrt_exact" caBiIsqrtExactFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSqrtSf : Γ.Has "ca_sqrt_squarefree_int" caSqrtSquarefreeIntFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec) :
    ∀ xs m Q X, caSqrtPosIntFullSpec xs m Q X → Func.wp Γ ca_sqrt_pos_int.body xs m Q X := by
  rintro ⟨ctx, resPtr, nH, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, n, R, hst, har, hnGe1, hDenN, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
    (m' : Mem 64),
      CaStep st st' ar ar' cs cs' → (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
    exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  dsimp only [Func.wp, ca_sqrt_pos_int, ca_sqrt_pos_int_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm),
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 8) hAlloc har rfl 8#64 rfl (by decide) (by framecalc using hm)
    (fun rslot ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 8) hAlloc har1 rfl 8#64 rfl (by decide)
    (by framecalc using hm1) (fun remSlot ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun acc ar3 m3 har3 hExt3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (by framecalc using hm3) (fun fac ar4 m4 har4 hExt4 hm4 => ?_)
  have hExt04 :=
    ArenaState.Extends.trans hExt1
      (ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4))
  have hFailA : Q (0#64, ()) m4 :=
    hFail st ar4 cs _ m4 (CaStep.of_arena hst har4 hExt04) (by framecalc using hm4)
  fbranch h1 h1Nz; · exact hFailA
  fbranch h2 h2Nz; · exact hFailA
  fbranch h3 h3Nz; · exact hFailA
  fbranch h4 h4Nz; · exact hFailA
  simp only [show rslot ≠ 0#64 from h1Nz, show remSlot ≠ 0#64 from h2Nz,
    show acc ≠ 0#64 from h3Nz, show fac ≠ 0#64 from h4Nz, ↓reduceIte] at hm4
  obtain ⟨mR1, mOR1, huR1, hdR1, hR1, hOR1⟩ :=
    sep_iff.mp (by framecalc using hm4 : (region rslot 8 ⋆ _) m4)
  obtain ⟨wRs, hwRs⟩ := region8_to_cell64 hR1
  have hT1 := sep_iff.mpr ⟨mR1, mOR1, huR1, hdR1, hwRs, hOR1⟩
  obtain ⟨mR2, mOR2, huR2, hdR2, hR2, hOR2⟩ :=
    sep_iff.mp (by framecalc using hT1 : (region remSlot 8 ⋆ _) m4)
  obtain ⟨wRm, hwRm⟩ := region8_to_cell64 hR2
  have hT2 := sep_iff.mpr ⟨mR2, mOR2, huR2, hdR2, hwRm, hOR2⟩
  have hm4Sl : (CaCtxFullAt L ctx st ar4 cs ⋆ cell64 rslot wRs ⋆ cell64 remSlot wRm ⋆
      CaFullSlot acc ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) m4 := by
    have s1 :=
      sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hT2 : (region acc 144 ⋆ _) m4)
    have s2 :=
      sep_mono (P' := CaFullSlot fac) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s1 : (region fac 144 ⋆ _) m4)
    framecalc using s2
  -- Fast path: `ca_bi_isqrt_exact(ctx, rslot, n)`
  refine wp_call_spec hIsqrt ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar4, cs, wRs, n, _, hst, har4, hDenN, by framecalc using hm4Sl,
    fun rc0 st0 r0H r0Z m5 hrc0 hPS0 => ?_⟩
  dsimp only; refine ⟨fun h10 hDenR0 hr0Ge0 hr0Sq hm5 => ?_, fun h00 hm5 => ?_⟩
  · subst h10; fbranch _hok0 hbad0; rotate_left; · exact absurd hbad0 (by decide)
    wp_unfold; refine ⟨r0H, loadVal_cell64 (by framecalc using hm5), ?_⟩
    refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st0, ar4, cs, r0Z, _, hPS0.1, har4, hDenR0, by framecalc using hm5,
      fun arZ mZ harZ hExtZ hmZ => ?_⟩
    dsimp only; wp_unfold
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mZ)
      (P := cell64 rslot r0H ⋆ cell64 remSlot wRm ⋆ CaFullSlot acc ⋆ CaFullSlot fac) harZ
        (by framecalc using hmZ)
    have hStep0F : CaStep st st0 ar arF cs cs :=
      CaStep.of_poly
        ⟨hPS0.1, hPS0.2, harF,
          ArenaState.Extends.trans hExt04 (ArenaState.Extends.trans hExtZ hExtF)⟩
    refine (hQ 1#64 st0 arF cs (.rat (r0Z : Rat)) mZ (Or.inr rfl) hStep0F).1 rfl
      trivial (caFieldScale_zero hcsWf) ?_ (by framecalc using hmF)
    simp only [caDen]; congr 1; apply CComplex.ext
    · have hnn : (0 : CReal) ≤ CReal.ofRat (r0Z : Rat) :=
        (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr hr0Ge0)
      rw [show CReal.ofRat (n : Rat) = CReal.ofRat (r0Z : Rat) * CReal.ofRat (r0Z : Rat) by
        rw [← CReal.ofRat_mul, ← Rat.intCast_mul, hr0Sq], cSqrt_sq_nonneg hnn]
    · rfl
  · subst h00; fbranch hbad0 _hok0; · exact absurd rfl hbad0
    -- `ca_one(ctx, acc)`
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine
      ⟨L, st0, ar4, cs, _, hPS0.1, har4, by framecalc using hm5, fun ar5 m6 har5 hExt5 hm6 => ?_⟩
    dsimp only
    have hStep06 : CaStep st st0 ar ar5 cs cs :=
      CaStep.of_poly ⟨hPS0.1, hPS0.2, har5, ArenaState.Extends.trans hExt04 hExt5⟩
    have hOneDen0 : BigInt.Denotes st0 3#64 1 :=
      Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
    -- Trial division loop `while (p <= 1000 && bi_cmp(pool, cur, BI_ONE) > 0)`
    let InvP : Nat × BitVec 64 × BitVec 64 × Int × Int × Int × PoolState × ArenaState × CaCtxState ×
      CaElemRef × BitVec 64 → Prop :=
      fun ⟨p, sqH, curH, sqZ, curZ, radZ, stP, arP, csP, accE, wRem⟩ =>
        2 ≤ p ∧ p ≤ 1002 ∧ 1 ≤ sqZ ∧ 1 ≤ curZ ∧ 1 ≤ radZ ∧
        sqZ * sqZ * curZ * radZ = n ∧
        BigInt.Denotes stP sqH sqZ ∧ BigInt.Denotes stP curH curZ ∧
        CaStep st stP ar arP cs csP ∧ CaElemWf csP accE ∧ caFieldScale csP (caElemFieldIdx accE) =
          1 ∧
        caDen csP.toRef accE = some (cSqrt (CReal.ofRat (radZ : Rat)), 0)
    let MemP : Nat × BitVec 64 × BitVec 64 × Int × Int × Int × PoolState × ArenaState × CaCtxState ×
      CaElemRef × BitVec 64 → Mem 64 → Prop :=
      fun ⟨_, _, _, _, _, _, stP, arP, csP, accE, wRem⟩ =>
        CaCtxFullAt L ctx stP arP csP ⋆ cell64 rslot wRs ⋆ cell64 remSlot wRem ⋆
        CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R
    refine wp_while_record
      (α :=
        Nat × BitVec 64 × BitVec 64 × Int × Int × Int × PoolState × ArenaState × CaCtxState ×
          CaElemRef × BitVec 64)
      (proj := fun s => (s.2.1, s.2.2.1, BitVec.ofNat 64 s.1, ()))
      (μ := fun s => 1002 - s.1) InvP MemP emp
      (fun Jp hJp => by
        wp_unfold
        refine hJp (2, 3#64, nH, 1, n, 1, st0, ar5, cs, .rat 1, wRm) m6
          ⟨by decide, by decide, by decide, hnGe1, by decide, by omega, hOneDen0,
           BigInt.Denotes.mono hPS0.2 hDenN, hStep06, trivial, caFieldScale_zero hcsWf, ?_⟩
          (by dsimp only [MemP]; framecalc using hm6)
        simp only [caDen]; congr 1; apply CComplex.ext
        · rw [Rat.intCast_one, CReal.ofRat_one]
          exact
            (CReal.eq_of_sq_eq (cSqrt_nonneg _) (by grind)
              (by rw [cSqrt_mul_self (by grind)]; grind)).symm
        · rfl)
      (fun Jp ⟨p, sqH, curH, sqZ, curZ, radZ, stP, arP, csP, accE, wRem⟩ mlP
        ⟨hpGe2, hpLe, hsqGe1, hcurGe1, hradGe1, hProdEq, hDenSq, hDenCur, hStepP, hwfAcc, hscAcc,
          hDenAcc⟩ hmlP ihP => ?_)
    have hpNat : (BitVec.ofNat 64 p).toNat = p := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcsPWf : csP.Wf L :=
      (caCtxFullAt_unpack
        (by dsimp only [MemP] at hmlP; framecalc using hmlP :
          (CaCtxFullAt L ctx stP arP csP ⋆ _) mlP)).1
    simp only [Blocks.get]; dsimp only [MemP] at hmlP
    -- Exit join (`p > 1000` or `cur <= 1`) -> final check on `cur > 1`, then `ca_set_fmpz(fac,
    -- sq_part); return ca_mul(res, acc, fac)`
    refine wp_join0 (fun m0 => m0 = mlP) (fun _ m0 hm0 => by
      subst m0; simp only [Blocks.get]
      -- Join after `if (bi_cmp(pool, cur, BI_ONE) > 0)` -> `ca_set_fmpz(fac, sq_part); return
      -- ca_mul(res, acc, fac)`
      refine wp_join_state
        (α := BitVec 64 × Int × Int × PoolState × ArenaState × CaCtxState × CaElemRef × BitVec 64)
        (proj := fun s => (s.1, ()))
        (fun ⟨sqH', sqZ', radZ', stE, arE, csE, accE', wRs'⟩ mE =>
          1 ≤ sqZ' ∧ 1 ≤ radZ' ∧ sqZ' * sqZ' * radZ' = n ∧ BigInt.Denotes stE sqH' sqZ' ∧
          CaStep st stE ar arE cs csE ∧ CaElemWf csE accE' ∧
            caFieldScale csE (caElemFieldIdx accE') = 1 ∧
          caDen csE.toRef accE' = some (cSqrt (CReal.ofRat (radZ' : Rat)), 0) ∧
          (CaCtxFullAt L ctx stE arE csE ⋆ cell64 rslot wRs' ⋆ cell64 remSlot wRem ⋆
           CaFullAt stE acc accE' ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) mE)
        (fun _ ⟨sqH', sqZ', radZ', stE, arE, csE, accE', wRs'⟩ mE
          ⟨hsqE, hradE, hEqN, hDenSqE, hStepE, hwfAE, hscAE, hDenAE, hmE⟩ => by
          simp only [Blocks.get]
          have hcsEWf : csE.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hmE : (CaCtxFullAt L ctx stE arE csE ⋆ _) mE)).1
          refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
          refine
            ⟨L, stE, arE, csE, sqZ', _, hStepE.1, hStepE.2.2.1, hDenSqE, by framecalc using hmE,
            fun arZ mZ harZ hExtZ hmZ => ?_⟩
          dsimp only
          have hStep0Z := CaStep.trans hStepE (CaStep.of_arena hStepE.1 harZ hExtZ)
          have hMulPre : (CaCtxFullAt L ctx stE arZ csE ⋆
              CaBinPre L stE csE resPtr acc fac accE' (.rat (sqZ' : Rat))
                (CaFullAt stE acc accE' ⋆ CaFullAt stE fac (.rat (sqZ' : Rat)) ⋆
                 cell64 rslot wRs' ⋆ cell64 remSlot wRem ⋆ R)) mZ :=
            caFullSlot_readable_to_binPre_ctx (by framecalc using hmZ)
              (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stE fac (.rat (sqZ' : Rat)) ⋆
                cell64 rslot wRs' ⋆ cell64 remSlot wRem ⋆ R) (by framecalc using hR)))
              (fun mR hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stE acc accE' ⋆
                cell64 rslot wRs' ⋆ cell64 remSlot wRem ⋆ R) (by framecalc using hR)))
          refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stE, arZ, csE, accE', .rat (sqZ' : Rat), _, hStep0Z.1, hStep0Z.2.2.1,
            hwfAE, trivial, hMulPre, fun rcM stM arM csM xrM mM hrcM hStepM => ?_⟩
          dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM => ?_, fun h0M hmM => ?_⟩
          · subst h1M; wp_unfold
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := mM)
              (P := CaFullAt stE acc accE' ⋆ CaFullAt stE fac (.rat (sqZ' : Rat)) ⋆
                cell64 rslot wRs' ⋆ cell64 remSlot wRem) hStepM.2.2.1 (by framecalc using hmM)
            refine (hQ 1#64 stM arF csM xrM mM (Or.inr rfl)
              (CaStep.trans (CaStep.trans hStep0Z hStepM) (CaStep.of_arena hStepM.1 harF hExtF))).1
                rfl
              hwfM (hscM hscAE (caFieldScale_zero hcsEWf)) ?_ (by framecalc using hmF)
            rw [hDenM _ _ hDenAE rfl]
            congr 1; apply CComplex.ext
            · dsimp only [CComplex.cMul]
              have hsqNN : (0 : CReal) ≤ CReal.ofRat (sqZ' : Rat) :=
                (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
              have hradNN : (0 : CReal) ≤ CReal.ofRat (radZ' : Rat) :=
                (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
              rw [show CReal.ofRat (n : Rat) =
                (CReal.ofRat (sqZ' : Rat) * CReal.ofRat (sqZ' : Rat)) * CReal.ofRat (radZ' : Rat) by
                rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← Rat.intCast_mul, ← Rat.intCast_mul,
                  hEqN],
                cSqrt_mul_nonneg (CReal.mul_nonneg hsqNN hsqNN) hradNN,
                  cSqrt_sq_nonneg hsqNN]; grind
            · dsimp only [CComplex.cMul]; grind
          · subst h0M; wp_unfold
            exact hFail stM arM csM _ mM (CaStep.trans hStep0Z hStepM) (by framecalc using hmM))
        (fun Jfin hJfin => ?_)
      obtain ⟨Fp1, hSpP1, hMoP1, hReP1⟩ :=
        caCtxFullAt_split_pool (by framecalc using hmlP : (CaCtxFullAt L ctx stP arP csP ⋆ _) mlP)
      have hOneDenP : BigInt.Denotes stP 3#64 1 :=
        Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stP, curZ, 1, _, hStepP.1, hDenCur, hOneDenP, by framecalc using hSpP1, ?_⟩
      dsimp only; wp_unfold; fbranch hGt1 hLe1
      -- `cur > 1`: check `ca_bi_isqrt_exact(ctx, rslot, cur)` else `ca_sqrt_squarefree_int` +
      -- `ca_mul`
      ·
        have hcurGt1 : 1 < curZ := cmpInt64_gt_zero_iff_so.mp hGt1
        refine wp_join_state
          (α := BitVec 64 × Int × Int × PoolState × ArenaState × CaCtxState × CaElemRef × BitVec 64)
          (proj := fun s => (s.1, ()))
          (fun ⟨sqH', sqZ', radZ', stE, arE, csE, accE', wRs'⟩ mE =>
            1 ≤ sqZ' ∧ 1 ≤ radZ' ∧ sqZ' * sqZ' * radZ' = n ∧ BigInt.Denotes stE sqH' sqZ' ∧
            CaStep st stE ar arE cs csE ∧ CaElemWf csE accE' ∧
              caFieldScale csE (caElemFieldIdx accE') = 1 ∧
            caDen csE.toRef accE' = some (cSqrt (CReal.ofRat (radZ' : Rat)), 0) ∧
            (CaCtxFullAt L ctx stE arE csE ⋆ cell64 rslot wRs' ⋆ cell64 remSlot wRem ⋆
             CaFullAt stE acc accE' ⋆ CaFullSlot fac ⋆ CaFullSlot resPtr ⋆ R) mE)
          (fun _ s mE hs => by simp only [Blocks.get]; wp_unfold; exact hJfin s mE hs)
          (fun Jc hJc => ?_)
        refine wp_call_spec hIsqrt ?_; dsimp only [vals, Arg.val]
        refine
          ⟨L, stP, arP, csP, wRs, curZ, _, hStepP.1, hStepP.2.2.1, hDenCur, by framecalc using hmlP,
          fun rc1 st1 r1H r1Z m1 hrc1 hPS1 => ?_⟩
        dsimp only; refine ⟨fun h11 hDenR1 hr1Ge0 hr1Sq hm1 => ?_, fun h01 hm1 => ?_⟩
        · subst h11; fbranch _hok1 hbad1; rotate_left; · exact absurd hbad1 (by decide)
          wp_unfold; refine ⟨r1H, loadVal_cell64 (by framecalc using hm1), ?_⟩
          obtain ⟨Fp2, hSpP2, hMoP2, hReP2⟩ :=
            caCtxFullAt_split_pool (by framecalc using hm1 : (CaCtxFullAt L ctx st1 arP csP ⋆ _) m1)
          refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
          refine
            ⟨st1, sqZ, r1Z, _, hPS1.1, BigInt.Denotes.mono hPS1.2 hDenSq, hDenR1, by
                framecalc using hSpP2,
            fun sqH' st2 m2 hst2 hExt2 hMulRes hm2 => ?_⟩
          dsimp only; wp_unfold
          have hPS12 : CaPoolStep stP st2 := ⟨hst2, PoolState.Extends.trans hPS1.2 hExt2⟩
          have hm2Ctx := hReP2 st2 _ m2 (by
            have s1 :=
              sep_mono (P' := Fp2 st2) (fun _ h => hMoP2 st1 st2 _ hExt2 h)
                (by framecalc using hm2 : (Fp2 st1 ⋆ _) m2)
            framecalc using s1)
          fbranch hsq0 hsqNz
          · exact hFail st2 arP csP _ m2 (CaStep.trans hStepP (CaStep.of_pool hPS12 hStepP.2.2.1))
              (by framecalc using hm2Ctx)
          rcases hMulRes with h0 | hDenSq'
          · exact absurd h0 hsqNz
          have hm2Acc := sep_mono (P' := CaFullAt st2 acc accE) (fun _ h => CaFullAt.mono hPS12.2 h)
            (by framecalc using hm2Ctx : (CaFullAt stP acc accE ⋆ _) m2)
          have hr1Pos : 1 ≤ r1Z := by
            by_cases h0 : r1Z = 0
            · rw [h0] at hr1Sq; omega
            · omega
          have hsqR1Pos : 1 ≤ sqZ * r1Z := by
            have := Int.mul_pos (by omega : (0 : Int) < sqZ) (by omega : (0 : Int) < r1Z); omega
          exact hJc (sqH', sqZ * r1Z, radZ, st2, arP, csP, accE, r1H) m2
            ⟨hsqR1Pos, hradGe1, by grind, hDenSq',
             CaStep.trans hStepP (CaStep.of_pool hPS12 hStepP.2.2.1), hwfAcc, hscAcc, hDenAcc,
             by framecalc using hm2Acc⟩
        · subst h01; fbranch hbad1 _hok1; · exact absurd rfl hbad1
          have hStep1 := CaStep.trans hStepP (CaStep.of_pool hPS1 hStepP.2.2.1)
          refine wp_call_spec hSqrtSf ?_; dsimp only [vals, Arg.val]
          refine
            ⟨L, st1, arP, csP, curZ, _, hPS1.1, hStepP.2.2.1, by
                omega, BigInt.Denotes.mono hPS1.2 hDenCur,
            by framecalc using hm1, fun rcS stS arS csS facE mS hrcS hStepS => ?_⟩
          dsimp only; refine ⟨fun h1S hwfF hscF hDenF hmS => ?_, fun h0S hmS => ?_⟩
          · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
            have hStep0S := CaStep.trans hStep1 hStepS
            have hcsPS := hStepS.2.2.2.2.1
            have hmS1 :=
              sep_mono (P' := CaFullAt stS acc accE)
                (fun _ h => CaFullAt.mono (PoolState.Extends.trans hPS1.2 hStepS.2.1) h)
              (by framecalc using hmS : (CaFullAt stP acc accE ⋆ _) mS)
            have hMulPre : (CaCtxFullAt L ctx stS arS csS ⋆ CaBinPre L stS csS acc acc fac accE facE
                (CaFullAt stS fac facE ⋆ cell64 rslot wRs ⋆ cell64 remSlot wRem ⋆
                  CaFullSlot resPtr ⋆ R)) mS := by
              obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ :=
                sep_iff.mp
                  (by framecalc using hmS1 :
                    (CaCtxFullAt L ctx stS arS csS ⋆ (CaFullAt stS acc accE ⋆ _)) mS)
              exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
                caFullAt_caReads_to_binPre_self (L := L) (st := stS) (cs := csS)
                  (by framecalc using hO)
                  (fun mR hR =>
                    caFullAt_to_caReads
                      (R := cell64 rslot wRs ⋆ cell64 remSlot wRem ⋆ CaFullSlot resPtr ⋆ R)
                        (by framecalc using hR))⟩
            have hscAccS : caFieldScale csS (caElemFieldIdx accE) = 1 :=
              by rw [caFieldScale_elem_mono hcsPWf hcsPS hwfAcc]; exact hscAcc
            refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
            refine
              ⟨L, stS, arS, csS, accE, facE, _, hStep0S.1, hStep0S.2.2.1,
                caElemWf_mono_ctx hcsPS hwfAcc, hwfF,
              hMulPre, fun rcM stM arM csM acc1 mM hrcM hStepM => ?_⟩
            dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM => ?_, fun h0M hmM => ?_⟩
            · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
              have hmM1 := sep_mono (P' := CaFullSlot fac) (fun _ h => caFullAt_to_caFullSlot h)
                (by framecalc using hmM : (CaFullAt stS fac facE ⋆ _) mM)
              have hradCur1 : 1 ≤ radZ * curZ := by
                have :=
                  Int.mul_pos (by omega : (0 : Int) < radZ) (by omega : (0 : Int) < curZ); omega
              refine hJc (sqH, sqZ, radZ * curZ, stM, arM, csM, acc1, wRs) mM
                ⟨hsqGe1, hradCur1, by grind,
                 BigInt.Denotes.mono
                   (PoolState.Extends.trans hPS1.2 (PoolState.Extends.trans hStepS.2.1 hStepM.2.1))
                     hDenSq,
                 CaStep.trans hStep0S hStepM, hwfM, hscM hscAccS hscF, ?_, by framecalc using hmM1⟩
              rw [hDenM _ _
                (caDen_mono_ctx hcsPWf hcsPS hDenAcc) hDenF]
              congr 1; apply CComplex.ext
              · dsimp only [CComplex.cMul]
                have hrNN : (0 : CReal) ≤ CReal.ofRat (radZ : Rat) :=
                  (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
                have hcNN : (0 : CReal) ≤ CReal.ofRat (curZ : Rat) :=
                  (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (by omega))
                rw [show CReal.ofRat ((radZ * curZ : Int) : Rat) = CReal.ofRat (radZ : Rat) *
                  CReal.ofRat (curZ : Rat) by
                  rw [Rat.intCast_mul, CReal.ofRat_mul], cSqrt_mul_nonneg hrNN hcNN]; grind
              · dsimp only [CComplex.cMul]; grind
            · subst h0M; fbranch _hokM hbadM
              · wp_unfold; exact hFail stM arM csM _ mM (CaStep.trans hStep0S hStepM)
                             (by framecalc using hmM)
              · exact absurd rfl hbadM
          · subst h0S; fbranch _hokS hbadS
            · wp_unfold; exact hFail stS arS csS _ mS (CaStep.trans hStep1 hStepS)
                           (by framecalc using hmS)
            · exact absurd rfl hbadS
      · have hcurEq1 : curZ = 1 := by
          have hle : curZ ≤ 1 := by
            by_cases hgt : 1 < curZ
            · exfalso; have := cmpInt64_gt_zero_iff_so.mpr hgt; omega
            · omega
          omega
        exact hJfin (sqH, sqZ, radZ, stP, arP, csP, accE, wRs) mlP
          ⟨hsqGe1, hradGe1, by
              rw [hcurEq1] at hProdEq; grind, hDenSq, hStepP, hwfAcc, hscAcc, hDenAcc,
                                         by framecalc using hmlP⟩)
      (fun Jexit hJexit => ?_)
    -- Loop condition `p <= 1000 && bi_cmp(pool, cur, BI_ONE) > 0`
    exact caSqrtPosInt_div_step Γ hCmp hFromI64 hDivMod hBiMul hSqrtSf hCaMul
      h2Nz hpGe2 hpLe hsqGe1 hcurGe1 hradGe1 hProdEq hDenSq hDenCur hStepP hcsPWf hwfAcc hscAcc
      hDenAcc (by framecalc using hmlP) hFail hJexit
      (fun p' sqH' curH' sqZ' curZ' radZ' st' ar' cs' accE' wRem' m' hpLt hpLe' hsq' hcur' hrad'
        hProd' hDSq' hDCur' hSt' hwf' hsc' hDen' hm' =>
        ihP (p', sqH', curH', sqZ', curZ', radZ', st', ar', cs', accE', wRem') m' (by omega)
          ⟨by omega, hpLe', hsq', hcur', hrad', hProd', hDSq', hDCur', hSt', hwf', hsc', hDen'⟩
          (by dsimp only [MemP]; framecalc using hm'))


#assert_std3 ca_bi_isqrt_exact_wp
#assert_std3 ca_br_sqrt_exact_wp
#assert_std3 ca_sqrt_squarefree_int_wp
#assert_std3 ca_sqrt_pos_int_wp

end

end LeanQbe.T.Examples.Flint.Proofs
