/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaCert
public import LeanQbe.T.Examples.Flint.Spec.CaCert
public import LeanQbe.T.Examples.Flint.Proofs.CaCertMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for `Flint/Src/CaCert.lean` Ops 1–14 (`Flint/Proofs/CaCertOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for the first `14` C0 functions in `Flint/Src/CaCert.lean`:
* Checked `BigInt` wrappers (`6` fns): `ca_bi_can_op_wp`, `ca_bi_from_i64_safe_wp`,
  `ca_bi_add_safe_wp`, `ca_bi_sub_safe_wp`, `ca_bi_mul_safe_wp`, `ca_bi_neg_safe_wp`
* Multi-limb decoder (`1` fn): `ca_cert_read_bi_wp`
* Binet `ℤ[φ]` verifier (`2` fns): `ca_cert_phi_mul_wp`, `ca_cert_binet_wp`
* Machin `π` `ℤ[i]` verifier (`3` fns): `ca_cert_zi_mul_wp`, `ca_cert_zi_pow_wp`,
  `ca_cert_machin_pi_wp`
* Machin `log(2)` verifier (`2` fns): `ca_cert_bi_pow_wp`, `ca_cert_machin_log2_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Src.CaCert
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private BitVec, Heap, & Algebraic Powering Helpers -/

private theorem bipool_load_len {pool : BitVec 64} {st : PoolState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 (pool + 8#64) = some (BitVec.ofNat 64 st.len) := by
  unfold BiPool.At BiPool.LimbsAt at hm
  exact loadVal_cell64 (by framecalc using hm)

private theorem bipool_load_cap {pool : BitVec 64} {st : PoolState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 (pool + 16#64) = some (BitVec.ofNat 64 st.limbs.length) := by
  unfold BiPool.At BiPool.LimbsAt at hm
  exact loadVal_cell64 (by framecalc using hm)

private theorem bipool_load_scratch_cap {pool : BitVec 64} {st : PoolState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 (pool + 32#64) = some (BitVec.ofNat 64 st.scratch.length) := by
  unfold BiPool.At BiPool.LimbsAt at hm
  exact loadVal_cell64 (by framecalc using hm)

private theorem pool_free_bv_toNat {st : PoolState} (hwf : st.Wf) :
    (BitVec.ofNat 64 st.limbs.length - BitVec.ofNat 64 st.len).toNat = st.freeLimbs := by
  rcases hwf with ⟨hle, hlt, _⟩
  unfold PoolState.freeLimbs
  have h1 : (BitVec.ofNat 64 st.limbs.length).toNat = st.limbs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 st.len).toNat = st.len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h2]; exact hle), h1, h2]

private theorem array64_load_at {a addr : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (haddr : addr = a + BitVec.ofNat 64 (8 * i)) (hm : (array64 a xs ⋆ R) m) :
    loadVal m i64 addr = some (xs[i]'hi) := by
  rw [haddr]; exact loadVal_array64 hi hm

private theorem bv64_ptr_mul8_ca (p i : BitVec 64) :
    p + i * 8#64 = p + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ptr_add1_mul8 (p pos : BitVec 64) (h : pos.toNat + 1 < 2 ^ 58) :
    p + (pos + 1#64) * 8#64 = p + BitVec.ofNat 64 (8 * (pos.toNat + 1)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mul_comm]

private theorem bv64_triple_addr0 (p j : BitVec 64) (_hj : j.toNat < 64) :
    p + (2#64 + 3#64 * j) * 8#64 = p + BitVec.ofNat 64 (8 * (2 + 3 * j.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_triple_addr1 (p j : BitVec 64) (_hj : j.toNat < 64) :
    p + (2#64 + 3#64 * j + 1#64) * 8#64 = p + BitVec.ofNat 64 (8 * (2 + 3 * j.toNat + 1)) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_triple_addr2 (p j : BitVec 64) (_hj : j.toNat < 64) :
    p + (2#64 + 3#64 * j + 2#64) * 8#64 = p + BitVec.ofNat 64 (8 * (2 + 3 * j.toNat + 2)) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h

private theorem bv64_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at h; exact h

private theorem bv64_and1_zero_or_one (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ∨ (x &&& 1#64) = 1#64 := by
  have h : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases h0 : x.toNat % 2 = 0
  · left; apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl
  · right; apply BitVec.eq_of_toNat_eq; rw [h]; change x.toNat % 2 = 1; omega

private theorem cmpInt64_eq_zero_iff (a b : Int) : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp only [h1, ↓reduceIte]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · by_cases h2 : b < a
    · simp only [h1, h2, ↓reduceIte]; constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · simp only [h1, h2, ↓reduceIte]; constructor
      · intro _; omega
      · intro _; trivial

private theorem cmpInt64_sgt_zero_iff (a b : Int) :
    BitVec.slt 0#64 (cmpInt64 a b) = true ↔ b < a := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp only [h1, ↓reduceIte]
    have hf : BitVec.slt 0#64 (-1#64) = false := by decide
    rw [hf]; constructor <;> intro h <;> first | exact absurd h (by decide) | omega
  · by_cases h2 : b < a
    · simp only [h1, h2, ↓reduceIte]
      have ht : BitVec.slt 0#64 (1#64) = true := by decide
      rw [ht]; exact ⟨fun _ => trivial, fun _ => rfl⟩
    · simp only [h1, h2, ↓reduceIte]
      have hf : BitVec.slt 0#64 (0#64) = false := by decide
      rw [hf]; constructor <;> intro h <;> first | exact absurd h (by decide) | omega

private theorem cmpInt64_sle_zero_false_iff (a b : Int) :
    BitVec.sle (cmpInt64 a b) 0#64 = false ↔ b < a := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp only [h1, ↓reduceIte]
    have ht : BitVec.sle (-1#64) 0#64 = true := by decide
    rw [ht]; constructor <;> intro h <;> first | exact absurd h (by decide) | omega
  · by_cases h2 : b < a
    · simp only [h1, h2, ↓reduceIte]
      have hf : BitVec.sle 1#64 0#64 = false := by decide
      rw [hf]; exact ⟨fun _ => trivial, fun _ => rfl⟩
    · simp only [h1, h2, ↓reduceIte]
      have ht : BitVec.sle 0#64 0#64 = true := by decide
      rw [ht]; constructor <;> intro h <;> first | exact absurd h (by decide) | omega

private theorem bv64_ne_intMin {x m : BitVec 64} (hne : x ≠ m)
    (hm : m.toInt = -9223372036854775808 := by decide) :
    -(9223372036854775808 : Int) < x.toInt := by
  have hlo : -(9223372036854775808 : Int) ≤ x.toInt := by
    simpa using BitVec.le_toInt (x := x)
  by_cases hlt : -(9223372036854775808 : Int) < x.toInt
  · exact hlt
  · exfalso; apply hne; apply BitVec.eq_of_toInt_eq; omega

private theorem bv64_neg_toInt_of_gt_min {x : BitVec 64}
    (hgt : -(9223372036854775808 : Int) < x.toInt) :
    (-x).toInt = -x.toInt := by
  have hhi : x.toInt < (9223372036854775808 : Int) := by
    simpa using BitVec.toInt_lt (x := x)
  rw [BitVec.toInt_neg, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_abs_toNat_nonneg {c : BitVec 64} (h : 0 ≤ c.toInt) :
    c.toNat = c.toInt.natAbs := by
  have hhi : c.toInt < (9223372036854775808 : Int) := by
    simpa using BitVec.toInt_lt (x := c)
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> omega

private theorem bv64_abs_toNat_neg {c : BitVec 64} (hlt : c.toInt < 0)
    (hgt : -(9223372036854775808 : Int) < c.toInt) :
    (0#64 - c).toNat = c.toInt.natAbs := by
  have hsub : (0#64 - c : BitVec 64) = -c := BitVec.zero_sub c
  rw [hsub]
  have hneg := bv64_neg_toInt_of_gt_min hgt
  have hnn : 0 ≤ (-c).toInt := by omega
  have h1 := bv64_abs_toNat_nonneg hnn
  rw [hneg] at h1
  simpa [Int.natAbs_neg] using h1

private theorem phiMulRef_one_left (u v : Int) : phiMulRef 1 0 u v = (u, v) := by
  unfold phiMulRef; refine Prod.ext ?_ ?_ <;> omega

private theorem phiMulRef_one_right (u v : Int) : phiMulRef u v 1 0 = (u, v) := by
  unfold phiMulRef; refine Prod.ext ?_ ?_ <;> omega

private theorem phiPowRef_sq (u v : Int) (k : Nat) :
    let sq := phiMulRef u v u v
    phiPowRef sq.1 sq.2 k = phiPowRef u v (2 * k) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only at ih ⊢
    simp only [phiPowRef, ih]
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, phiPowRef_add u v (2 * m) 2]
    have hsq : phiPowRef u v 2 = phiMulRef u v u v := by
      simp only [phiPowRef, phiMulRef_one_left]
    rw [hsq]

private theorem ziMulRef_comm (a b c d : Int) : ziMulRef a b c d = ziMulRef c d a b := by
  unfold ziMulRef; refine Prod.ext ?_ ?_ <;> grind

private theorem ziMulRef_one_left (a b : Int) : ziMulRef 1 0 a b = (a, b) := by
  unfold ziMulRef; refine Prod.ext ?_ ?_ <;> omega

private theorem ziMulRef_one_right (a b : Int) : ziMulRef a b 1 0 = (a, b) := by
  unfold ziMulRef; refine Prod.ext ?_ ?_ <;> omega

private theorem ziPowRef_sq (a b : Int) (k : Nat) :
    let sq := ziMulRef a b a b
    ziPowRef sq.1 sq.2 k = ziPowRef a b (2 * k) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only at ih ⊢
    simp only [ziPowRef, ih]
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, ziPowRef_add a b (2 * m) 2]
    have hsq : ziPowRef a b 2 = ziMulRef a b a b := by
      simp only [ziPowRef, ziMulRef_one_left]
    rw [hsq]

private theorem int_pow_sq (b : Int) (k : Nat) : (b * b) ^ k = b ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Int.pow_succ, Int.pow_succ, Int.mul_assoc]

/-! ## 1. Checked `BigInt` Wrapper WP Proofs (`6` Functions) -/

public section

theorem ca_bi_can_op_wp (Γ : Env) (hLimb : Γ.Has "bi_limb_len" biLimbLenSpec) :
    ∀ xs m Q X, caBiCanOpSpec xs m Q X → Func.wp Γ ca_bi_can_op.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax := BigInt.Denotes.biLimbs_lt_max hdb
  unfold biMaxLimbs at hnaMax hnbMax
  dsimp only [Func.wp, ca_bi_can_op, ca_bi_can_op_body]
  refine wp_call_spec hLimb ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, R, hwf, hda, hm, ?_⟩
  refine wp_call_spec hLimb ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
  wp_unfold
  have hFail : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  refine ⟨fun _ => hFail, fun hnaF => ⟨fun _ => hFail, fun hnbF => ?_⟩⟩
  have hnaLe : biLimbs za ≤ biOpLimbLimit := by
    have h1 := bv64_ult_false hnaF
    have h2 : (BitVec.ofNat 64 (biLimbs za)).toNat = biLimbs za := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold biOpLimbLimit; rw [← h2]; exact h1
  have hnbLe : biLimbs zb ≤ biOpLimbLimit := by
    have h1 := bv64_ult_false hnbF
    have h2 : (BitVec.ofNat 64 (biLimbs zb)).toNat = biLimbs zb := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold biOpLimbLimit; rw [← h2]; exact h1
  refine ⟨BitVec.ofNat 64 st.limbs.length, bipool_load_cap hm, ?_⟩
  refine ⟨BitVec.ofNat 64 st.len, bipool_load_len hm, ?_⟩
  refine ⟨fun _ => hFail, fun hfreeF => ?_⟩
  have hfreeLe : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs := by
    have h1 := bv64_ult_false hfreeF
    rw [pool_free_bv_toNat hwf] at h1
    have h2 : (BitVec.ofNat 64 (biLimbs za) + BitVec.ofNat 64 (biLimbs zb) + 2#64).toNat =
        biLimbs za + biLimbs zb + 2 := by
      unfold biOpLimbLimit at hnaLe hnbLe; c0_grind
    rw [← h2]; exact h1
  refine ⟨BitVec.ofNat 64 st.scratch.length, bipool_load_scratch_cap hm, ?_⟩
  refine ⟨fun _ => hFail, fun hscrF => ?_⟩
  have hscrLe : 2 * (biLimbs za + biLimbs zb) + 1 ≤ st.scratch.length := by
    have h1 := bv64_ult_false hscrF
    have hwfS := hwf.2.2
    have h2 : (BitVec.ofNat 64 st.scratch.length).toNat = st.scratch.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h3 : ((BitVec.ofNat 64 (biLimbs za) + BitVec.ofNat 64 (biLimbs zb)) +
        (BitVec.ofNat 64 (biLimbs za) + BitVec.ofNat 64 (biLimbs zb)) + 1#64).toNat =
        2 * (biLimbs za + biLimbs zb) + 1 := by
      unfold biOpLimbLimit at hnaLe hnbLe; c0_grind
    rw [← h3, ← h2]; exact h1
  exact hQ 1#64 (Or.inr rfl) (fun _ => ⟨hnaLe, hnbLe, hfreeLe, hscrLe⟩)

theorem ca_bi_from_i64_safe_wp (Γ : Env) (hFrom : Γ.Has "bi_from_i64" biFromI64Spec) :
    ∀ xs m Q X, caBiFromI64SafeSpec xs m Q X → Func.wp Γ ca_bi_from_i64_safe.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, ca_bi_from_i64_safe, ca_bi_from_i64_safe_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 st.limbs.length, bipool_load_cap hm, ?_⟩
  refine ⟨BitVec.ofNat 64 st.len, bipool_load_len hm, ?_⟩
  refine ⟨fun _ => hQ 0#64 st m hwf (PoolState.Extends.refl st) (fun h => absurd rfl h) hm,
    fun hge => ?_⟩
  have hfree2 : 2 ≤ st.freeLimbs := by
    have h1 : (2#64 : BitVec 64).toNat ≤
        (BitVec.ofNat 64 st.limbs.length - BitVec.ofNat 64 st.len).toNat := by
      simpa [BitVec.ult] using hge
    rw [pool_free_bv_toNat hwf] at h1; simpa using h1
  refine wp_call_spec hFrom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, R, hwf, hfree2, hm, ?_⟩
  dsimp only; intro res st' m' hwf' hExt _ _ hden hm'; wp_unfold
  exact hQ res st' m' hwf' hExt (fun _ => hden) hm'

theorem ca_bi_add_safe_wp (Γ : Env)
    (hCan : Γ.Has "ca_bi_can_op" caBiCanOpSpec)
    (hAdd : Γ.Has "bi_add" biAddSpec) :
    ∀ xs m Q X, caBiAddSafeSpec xs m Q X → Func.wp Γ ca_bi_add_safe.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  dsimp only [Func.wp, ca_bi_add_safe, ca_bi_add_safe_body]
  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, zb, R, hwf, hda, hdb, hm, ?_⟩
  dsimp only; intro rc hrc01 hrc1; wp_unfold
  refine ⟨fun _ => hQ 0#64 st m hwf (PoolState.Extends.refl st) (fun h => absurd rfl h) hm,
    fun hne0 => ?_⟩
  have hrcEq1 : rc = 1#64 := by rcases hrc01 with rfl | rfl; exact absurd rfl hne0; rfl
  obtain ⟨hna, hnb, hfree, hscr⟩ := hrc1 hrcEq1
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, zb, R, hwf, hda, hdb, hna, hnb, by omega, by omega, hm, ?_⟩
  dsimp only; intro res st' m' hwf' hExt _ _ hden hm'; wp_unfold
  exact hQ res st' m' hwf' hExt (fun _ => hden) hm'

theorem ca_bi_sub_safe_wp (Γ : Env)
    (hCan : Γ.Has "ca_bi_can_op" caBiCanOpSpec)
    (hSub : Γ.Has "bi_sub" biSubSpec) :
    ∀ xs m Q X, caBiSubSafeSpec xs m Q X → Func.wp Γ ca_bi_sub_safe.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  dsimp only [Func.wp, ca_bi_sub_safe, ca_bi_sub_safe_body]
  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, zb, R, hwf, hda, hdb, hm, ?_⟩
  dsimp only; intro rc hrc01 hrc1; wp_unfold
  refine ⟨fun _ => hQ 0#64 st m hwf (PoolState.Extends.refl st) (fun h => absurd rfl h) hm,
    fun hne0 => ?_⟩
  have hrcEq1 : rc = 1#64 := by rcases hrc01 with rfl | rfl; exact absurd rfl hne0; rfl
  obtain ⟨hna, hnb, hfree, hscr⟩ := hrc1 hrcEq1
  refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, zb, R, hwf, hda, hdb, hna, hnb, by omega, by omega, hm, ?_⟩
  dsimp only; intro res st' m' hwf' hExt _ _ hden hm'; wp_unfold
  exact hQ res st' m' hwf' hExt (fun _ => hden) hm'

theorem ca_bi_mul_safe_wp (Γ : Env)
    (hCan : Γ.Has "ca_bi_can_op" caBiCanOpSpec)
    (hMul : Γ.Has "bi_mul" biMulSpec) :
    ∀ xs m Q X, caBiMulSafeSpec xs m Q X → Func.wp Γ ca_bi_mul_safe.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  dsimp only [Func.wp, ca_bi_mul_safe, ca_bi_mul_safe_body]
  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, zb, R, hwf, hda, hdb, hm, ?_⟩
  dsimp only; intro rc hrc01 hrc1; wp_unfold
  refine ⟨fun _ => hQ 0#64 st m hwf (PoolState.Extends.refl st) (fun h => absurd rfl h) hm,
    fun hne0 => ?_⟩
  have hrcEq1 : rc = 1#64 := by rcases hrc01 with rfl | rfl; exact absurd rfl hne0; rfl
  obtain ⟨hna, hnb, hfree, hscr⟩ := hrc1 hrcEq1
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, zb, R, hwf, hda, hdb, hna, hnb, by omega, by omega, hm, ?_⟩
  dsimp only; intro res st' m' hwf' hExt _ _ hden hm'; wp_unfold
  exact hQ res st' m' hwf' hExt (fun _ => hden) hm'

theorem ca_bi_neg_safe_wp (Γ : Env)
    (hLimb : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hNeg : Γ.Has "bi_neg" biNegSpec) :
    ∀ xs m Q X, caBiNegSafeSpec xs m Q X → Func.wp Γ ca_bi_neg_safe.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, za, R, hwf, hda, hm, hQ⟩
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hda
  unfold biMaxLimbs at hnaMax
  dsimp only [Func.wp, ca_bi_neg_safe, ca_bi_neg_safe_body]
  refine wp_call_spec hLimb ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, R, hwf, hda, hm, ?_⟩
  wp_unfold
  have hFail : Q (0#64, ()) m :=
    hQ 0#64 st m hwf (PoolState.Extends.refl st) (fun h => absurd rfl h) hm
  refine ⟨fun _ => hFail, fun hnaF => ?_⟩
  have hnaLe : biLimbs za ≤ biOpLimbLimit := by
    have h1 := bv64_ult_false hnaF
    have h2 : (BitVec.ofNat 64 (biLimbs za)).toNat = biLimbs za := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold biOpLimbLimit; rw [← h2]; exact h1
  refine ⟨BitVec.ofNat 64 st.limbs.length, bipool_load_cap hm, ?_⟩
  refine ⟨BitVec.ofNat 64 st.len, bipool_load_len hm, ?_⟩
  refine ⟨fun _ => hFail, fun hfreeF => ?_⟩
  have hfreeLe : biLimbs za + 1 ≤ st.freeLimbs := by
    have h1 := bv64_ult_false hfreeF
    rw [pool_free_bv_toNat hwf] at h1
    have h2 : (BitVec.ofNat 64 (biLimbs za) + 1#64).toNat = biLimbs za + 1 := by
      unfold biOpLimbLimit at hnaLe; c0_grind
    rw [← h2]; exact h1
  refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, R, hwf, hda, hfreeLe, hm, ?_⟩
  dsimp only; intro res st' m' hwf' hExt _ _ hden hm'; wp_unfold
  exact hQ res st' m' hwf' hExt (fun _ => hden) hm'

/-! ## 2. Multi-Limb `BigInt` Decoder WP Proof (`ca_cert_read_bi_wp`) -/

theorem ca_cert_read_bi_wp (Γ : Env) (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, caCertReadBiSpec xs m Q X → Func.wp Γ ca_cert_read_bi.body xs m Q X := by
  rintro ⟨pool, inPtr, inWords, pos, ⟨⟩⟩ m Q X ⟨st, inWs, R, hwf, hinLen, hinFit, hm, hQ⟩
  have hFail : Q (0#64, pos, ()) m :=
    hQ 0#64 pos st m hwf (PoolState.Extends.refl st) (fun h => absurd rfl h) hm
  dsimp only [Func.wp, ca_cert_read_bi, ca_cert_read_bi_body]
  wp_unfold
  refine ⟨fun _ => hFail, fun hposF => ?_⟩
  have hposLt : pos.toNat < inWs.length := by
    have h1 : pos.toNat < inWords.toNat := by simpa [BitVec.ule] using hposF
    omega
  let hdr := inWs[pos.toNat]'hposLt
  have hLdHdr : loadVal m i64 (inPtr + pos * 8#64) = some hdr :=
    array64_load_at hposLt (bv64_ptr_mul8_ca inPtr pos) (by framecalc using hm)
  refine ⟨hdr, hLdHdr, ?_⟩
  refine ⟨fun _ => hFail, fun hkMaxF => ⟨fun _ => hFail, fun hkRemF => ?_⟩⟩
  let kBv := hdr >>> 1
  have hkMax : kBv.toNat < biMaxLimbs := by
    have h1 := bv64_ule_false hkMaxF
    unfold biMaxLimbs; exact h1
  have hRemToNat : (inWords - pos - 1#64).toNat = inWs.length - pos.toNat - 1 := by
    have h1 : (inWords - pos).toNat = inWords.toNat - pos.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; change 1 ≤ _; omega), h1]
    change inWords.toNat - pos.toNat - 1 = _; omega
  have hkFit : kBv.toNat ≤ inWs.length - pos.toNat - 1 := by
    have h1 := bv64_ult_false hkRemF
    rw [← hRemToNat]; exact h1
  have hNoFail : ¬ (kBv.toNat ≥ biMaxLimbs ∨ kBv.toNat > inWs.length - pos.toNat - 1) := by omega
  refine ⟨fun hk0 => ?_, fun hkNz => ?_⟩
  · have hk0N : kBv.toNat = 0 := by dsimp only [kBv]; rw [hk0]; rfl
    have hpos1 : (pos + 1#64).toNat = pos.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine hQ 1#64 (pos + 1#64) st m hwf (PoolState.Extends.refl st) (fun _ => ?_) hm
    refine ⟨0, ?_, BigInt.Denotes.zero st, by omega⟩
    unfold decodeBiAt
    rw [List.getElem?_eq_getElem hposLt]
    dsimp only
    rw [ite_eq_right hNoFail, ite_eq_left hk0N, hpos1]
  · have hkPos : 0 < kBv.toNat :=
      Nat.pos_of_ne_zero fun h0 => hkNz (BitVec.eq_of_toNat_eq h0)
    refine ⟨BitVec.ofNat 64 st.limbs.length, bipool_load_cap (by framecalc using hm), ?_⟩
    refine ⟨BitVec.ofNat 64 st.len, bipool_load_len (by framecalc using hm), ?_⟩
    refine ⟨fun _ => hFail, fun hfreeF => ?_⟩
    have hfreeK : kBv.toNat + 1 ≤ st.freeLimbs := by
      have h1 := bv64_ult_false hfreeF
      rw [pool_free_bv_toNat hwf] at h1
      have h2 : (kBv + 1#64).toNat = kBv.toNat + 1 := by
        unfold biMaxLimbs at hkMax; c0_grind
      rw [← h2]; exact h1
    let negBv := hdr &&& 1#64
    let srcXs := inWs.drop (pos.toNat + 1)
    let v := limbsVal (srcXs.take kBv.toNat)
    let z : Int := if negBv = 0#64 then (v : Int) else -(v : Int)
    have hsrcLen : srcXs.length = inWs.length - (pos.toNat + 1) := List.length_drop
    have hvLt : v < 2 ^ (64 * kBv.toNat) := by
      have htk : (srcXs.take kBv.toNat).length = kBv.toNat := List.length_take_of_le (by omega)
      simpa [v, htk] using limbsVal_lt_pow (srcXs.take kBv.toNat)
    have hzLimbs : biLimbs z ≤ kBv.toNat := by
      unfold biLimbs
      apply limbLenNat_le_of_lt_pow
      have habs : z.natAbs = v := by dsimp only [z]; split <;> simp
      rwa [habs]
    have hmSplit : (BiPool.LimbsAt pool st ⋆
        array64 (inPtr + (pos + 1#64) * 8#64) srcXs ⋆
        (array64 st.scratchPtr st.scratch ⋆
          array64 inPtr (inWs.take (pos.toNat + 1)) ⋆ R)) m := by
      rw [bv64_ptr_add1_mul8 inPtr pos (by omega)]
      unfold BiPool.At at hm
      rw [array64_split2 inPtr inWs (pos.toNat + 1) (by omega)] at hm
      framecalc using hm
    have hkEq : (hdr >>> 1).toNat = kBv.toNat := rfl
    have hnegEq : (hdr &&& 1) = negBv := rfl
    have hzDef : (if (hdr &&& 1) = 0#64 then (limbsVal (srcXs.take (hdr >>> 1).toNat) : Int)
        else -(limbsVal (srcXs.take (hdr >>> 1).toNat) : Int)) = z := by
      rw [hnegEq, hkEq]
    refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
    refine ⟨st, srcXs, array64 st.scratchPtr st.scratch ⋆
        array64 inPtr (inWs.take (pos.toNat + 1)) ⋆ R,
      hwf, bv64_and1_zero_or_one hdr, by rw [hkEq]; omega, by rw [hzDef]; omega,
      by rw [hzDef]; omega, hmSplit, ?_⟩
    dsimp only; intro h st' m' hwf' hExt _ hscrEq _ hden hm'
    wp_unfold
    have hmRejoin : (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R) m' := by
      have hptr : inPtr + (pos + 1) * 8 = inPtr + BitVec.ofNat 64 (8 * (pos.toNat + 1)) :=
        bv64_ptr_add1_mul8 inPtr pos (by omega)
      rw [hptr] at hm'
      unfold BiPool.At
      rw [hExt.2.1, hscrEq, array64_split2 inPtr inWs (pos.toNat + 1) (by omega)]
      framecalc using hm'
    have hnextToNat : (pos + 1#64 + kBv).toNat = pos.toNat + 1 + kBv.toNat := by
      unfold biMaxLimbs at hkMax; c0_grind
    refine hQ h (pos + 1#64 + kBv) st' m' hwf' hExt (fun _ => ?_) hmRejoin
    refine ⟨z, ?_, by rw [hzDef] at hden; exact hden, by omega⟩
    unfold decodeBiAt
    rw [List.getElem?_eq_getElem hposLt]
    dsimp only
    rw [ite_eq_right hNoFail, ite_eq_right (show ¬ (hdr >>> 1).toNat = 0 by rw [hkEq]; omega),
      hnextToNat]
    have hzEq : (if ((hdr &&& 1#64) != 0#64) = true then
        -(limbsVal ((inWs.drop (pos.toNat + 1)).take (hdr >>> 1).toNat) : Int)
      else (limbsVal ((inWs.drop (pos.toNat + 1)).take (hdr >>> 1).toNat) : Int)) = z := by
      rw [hkEq]; dsimp only [z, v, srcXs, negBv]
      by_cases h0 : (hdr &&& 1#64) = 0#64
      · simp [h0]
      · simp [h0]
    exact congrArg some (Prod.ext hzEq rfl)

/-! ## 3. Binet `ℤ[φ]` Verifier WP Proofs (`ca_cert_phi_mul_wp`, `ca_cert_binet_wp`) -/

theorem ca_cert_phi_mul_wp (Γ : Env)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec)
    (hAdd : Γ.Has "ca_bi_add_safe" caBiAddSafeSpec) :
    ∀ xs m Q X, caCertPhiMulSpec xs m Q X → Func.wp Γ ca_cert_phi_mul.body xs m Q X := by
  rintro ⟨pool, u1, v1, u2, v2, ⟨⟩⟩ m Q X
    ⟨st, zu1, zv1, zu2, zv2, R, hwf, hdu1, hdv1, hdu2, hdv2, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_phi_mul, ca_cert_phi_mul_body]
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zu1, zu2, R, hwf, hdu1, hdu2, hm, ?_⟩
  dsimp only; intro uu st1 m1 hwf1 hExt1 huu hm1; wp_unfold
  refine ⟨fun _ => hQ 0#64 0#64 st1 m1 hwf1 hExt1 (fun h => absurd rfl h) hm1, fun huuNe => ?_⟩
  have hduu1 := huu huuNe
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, zv1, zv2, R, hwf1, BigInt.Denotes.mono hExt1 hdv1,
    BigInt.Denotes.mono hExt1 hdv2, hm1, ?_⟩
  dsimp only; intro vv st2 m2 hwf2 hExt12 hvv hm2; wp_unfold
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  refine ⟨fun _ => hQ 0#64 0#64 st2 m2 hwf2 hExt02 (fun h => absurd rfl h) hm2, fun hvvNe => ?_⟩
  have hdvv2 := hvv hvvNe
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, zu1, zv2, R, hwf2, BigInt.Denotes.mono hExt02 hdu1,
    BigInt.Denotes.mono hExt02 hdv2, hm2, ?_⟩
  dsimp only; intro uv st3 m3 hwf3 hExt23 huv hm3; wp_unfold
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  refine ⟨fun _ => hQ 0#64 0#64 st3 m3 hwf3 hExt03 (fun h => absurd rfl h) hm3, fun huvNe => ?_⟩
  have hduv3 := huv huvNe
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, zv1, zu2, R, hwf3, BigInt.Denotes.mono hExt03 hdv1,
    BigInt.Denotes.mono hExt03 hdu2, hm3, ?_⟩
  dsimp only; intro vu st4 m4 hwf4 hExt34 hvu hm4; wp_unfold
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  refine ⟨fun _ => hQ 0#64 0#64 st4 m4 hwf4 hExt04 (fun h => absurd rfl h) hm4, fun hvuNe => ?_⟩
  have hdvu4 := hvu hvuNe
  have hExt14 := PoolState.Extends.trans hExt12 (PoolState.Extends.trans hExt23 hExt34)
  have hExt24 := PoolState.Extends.trans hExt23 hExt34
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, zu1 * zu2, zv1 * zv2, R, hwf4, BigInt.Denotes.mono hExt14 hduu1,
    BigInt.Denotes.mono hExt24 hdvv2, hm4, ?_⟩
  dsimp only; intro ru st5 m5 hwf5 hExt45 hru hm5; wp_unfold
  have hExt05 := PoolState.Extends.trans hExt04 hExt45
  refine ⟨fun _ => hQ 0#64 0#64 st5 m5 hwf5 hExt05 (fun h => absurd rfl h) hm5, fun hruNe => ?_⟩
  have hdru5 := hru hruNe
  have hExt35 := PoolState.Extends.trans hExt34 hExt45
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st5, zu1 * zv2, zv1 * zu2, R, hwf5, BigInt.Denotes.mono hExt35 hduv3,
    BigInt.Denotes.mono hExt45 hdvu4, hm5, ?_⟩
  dsimp only; intro t1 st6 m6 hwf6 hExt56 ht1 hm6; wp_unfold
  have hExt06 := PoolState.Extends.trans hExt05 hExt56
  refine ⟨fun _ => hQ 0#64 0#64 st6 m6 hwf6 hExt06 (fun h => absurd rfl h) hm6, fun ht1Ne => ?_⟩
  have hdt16 := ht1 ht1Ne
  have hExt26 := PoolState.Extends.trans hExt24 (PoolState.Extends.trans hExt45 hExt56)
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st6, zu1 * zv2 + zv1 * zu2, zv1 * zv2, R, hwf6, hdt16,
    BigInt.Denotes.mono hExt26 hdvv2, hm6, ?_⟩
  dsimp only; intro rv st7 m7 hwf7 hExt67 hrv hm7; wp_unfold
  have hExt07 := PoolState.Extends.trans hExt06 hExt67
  refine ⟨fun _ => hQ 0#64 0#64 st7 m7 hwf7 hExt07 (fun h => absurd rfl h) hm7, fun hrvNe => ?_⟩
  have hdrv7 := hrv hrvNe
  have hdru7 := BigInt.Denotes.mono (PoolState.Extends.trans hExt56 hExt67) hdru5
  exact hQ ru rv st7 m7 hwf7 hExt07 (fun _ => ⟨hdru7, hdrv7⟩) hm7

theorem ca_cert_binet_wp (Γ : Env)
    (hRead : Γ.Has "ca_cert_read_bi" caCertReadBiSpec)
    (hPhiMul : Γ.Has "ca_cert_phi_mul" caCertPhiMulSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, caCertBinetSpec xs m Q X → Func.wp Γ ca_cert_binet.body xs m Q X := by
  rintro ⟨pool, inPtr, inWords, ⟨⟩⟩ m Q X ⟨st, inWs, R, hwf, hinLen, hinFit, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_binet, ca_cert_binet_body]
  wp_unfold
  refine ⟨fun _ => hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)
      (fun h => absurd h (by decide)) hm, fun hlen3F => ?_⟩
  have hlen3 : 3 ≤ inWs.length := by
    have h1 : 3 ≤ inWords.toNat := by simpa [BitVec.ult] using hlen3F
    omega
  have hi1 : 1 < inWs.length := by omega
  let nBv := inWs[1]'hi1
  have hLdN : loadVal m i64 (inPtr + 8#64) = some nBv :=
    array64_load_at hi1 rfl (by framecalc using hm)
  refine ⟨nBv, hLdN, ?_⟩
  have hnGetD : inWs.getD 1 0#64 = nBv := by
    simp [nBv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
  refine ⟨st, inWs, R, hwf, hinLen, hinFit, hm, ?_⟩
  dsimp only; intro expH endPos st1 m1 hwf1 hExt1 hdec1 hm1; wp_unfold
  refine ⟨fun _ => hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1 (fun h => absurd h (by decide)) hm1,
    fun hexpNe => ?_⟩
  obtain ⟨expZ, hdec, hexpDen, _⟩ := hdec1 hexpNe
  refine wp_loop_group (fun k tup ml =>
    let au := tup.1; let av := tup.2.1; let bu := tup.2.2.1
    let bv := tup.2.2.2.1; let e := tup.2.2.2.2.1
    ∃ (stl : PoolState) (zau zav zbu zbv : Int),
      stl.Wf ∧ st.Extends stl ∧ k = e.toNat ∧
      BigInt.Denotes stl expH expZ ∧
      BigInt.Denotes stl au zau ∧ BigInt.Denotes stl av zav ∧
      BigInt.Denotes stl bu zbu ∧ BigInt.Denotes stl bv zbv ∧
      let pe := phiPowRef zbu zbv e.toNat
      phiMulRef zau zav pe.1 pe.2 = phiPowRef 0 1 nBv.toNat ∧
      (BiPool.At pool stl ⋆ array64 inPtr inWs ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨au, av, bu, bv, e, ⟨⟩⟩ ml hBack
      ⟨stl, zau, zav, zbu, zbv, hwfL, hExtL, rfl, hdeL, hdau, hdav, hdbu, hdbv, hInv, hml⟩
    dsimp only [Blocks.get_here] at hInv ⊢
    wp_unfold
    refine ⟨fun heNz => ?_, fun he0 => ?_⟩
    · have hePos : 0 < e.toNat :=
        Nat.pos_of_ne_zero fun h0 => heNz (BitVec.eq_of_toNat_eq h0)
      have heShr : (e >>> 1).toNat = e.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hsqEq : phiPowRef (phiMulRef zbu zbv zbu zbv).1 (phiMulRef zbu zbv zbu zbv).2
          (e.toNat / 2) = phiPowRef zbu zbv (2 * (e.toNat / 2)) :=
        phiPowRef_sq zbu zbv (e.toNat / 2)
      refine wp_join_group (fun tup2 m2 =>
        ∃ (st2 : PoolState) (zau2 zav2 : Int),
          st2.Wf ∧ st.Extends st2 ∧
          BigInt.Denotes st2 expH expZ ∧
          BigInt.Denotes st2 tup2.1 zau2 ∧ BigInt.Denotes st2 tup2.2.1 zav2 ∧
          BigInt.Denotes st2 bu zbu ∧ BigInt.Denotes st2 bv zbv ∧
          let sq := phiMulRef zbu zbv zbu zbv
          let pe2 := phiPowRef sq.1 sq.2 (e.toNat / 2)
          phiMulRef zau2 zav2 pe2.1 pe2.2 = phiPowRef 0 1 nBv.toNat ∧
          (BiPool.At pool st2 ⋆ array64 inPtr inWs ⋆ R) m2) ?_ ?_
      · rintro _ ⟨au2, av2, ⟨⟩⟩ m2
          ⟨st2, zau2, zav2, hwf2, hExt02, hde2, hdau2, hdav2, hdbu2, hdbv2, hInv2, hm2⟩
        dsimp only [Blocks.get_here] at hInv2 ⊢
        wp_unfold
        refine wp_join_group (fun tup3 m3 =>
          ∃ (st3 : PoolState) (zbu3 zbv3 : Int),
            st3.Wf ∧ st.Extends st3 ∧
            BigInt.Denotes st3 expH expZ ∧
            BigInt.Denotes st3 au2 zau2 ∧ BigInt.Denotes st3 av2 zav2 ∧
            BigInt.Denotes st3 tup3.1 zbu3 ∧ BigInt.Denotes st3 tup3.2.1 zbv3 ∧
            let pe3 := phiPowRef zbu3 zbv3 (e >>> 1).toNat
            phiMulRef zau2 zav2 pe3.1 pe3.2 = phiPowRef 0 1 nBv.toNat ∧
            (BiPool.At pool st3 ⋆ array64 inPtr inWs ⋆ R) m3) ?_ ?_
        · rintro _ ⟨bu3, bv3, ⟨⟩⟩ m3
            ⟨st3, zbu3, zbv3, hwf3, hExt03, hde3, hdau3, hdav3, hdbu3, hdbv3, hInv3, hm3⟩
          dsimp only [Blocks.get_here] at hInv3 ⊢; wp_unfold
          exact hBack (e >>> 1).toNat (au2, av2, bu3, bv3, e >>> 1, ()) m3 (by dsimp only; omega)
            ⟨st3, zau2, zav2, zbu3, zbv3, hwf3, hExt03, rfl, hde3, hdau3, hdav3, hdbu3, hdbv3,
              hInv3, hm3⟩
        · intro Jb hJb; wp_unfold
          refine ⟨fun hne0 => ?_, fun heq0 => ?_⟩
          · refine wp_call_spec hPhiMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, zbu, zbv, zbu, zbv, array64 inPtr inWs ⋆ R, hwf2,
              hdbu2, hdbv2, hdbu2, hdbv2, by framecalc using hm2, ?_⟩
            dsimp only; intro bu3 bv3 st3 m3 hwf3 hExt23 hmul3 hm3; wp_unfold
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            refine ⟨fun _ => hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03
                (fun h => absurd h (by decide)) (by framecalc using hm3), fun hbu3Ne => ?_⟩
            obtain ⟨hdbu3, hdbv3⟩ := hmul3 hbu3Ne
            refine hJb (bu3, bv3, ()) m3 ⟨st3, (phiMulRef zbu zbv zbu zbv).1,
              (phiMulRef zbu zbv zbu zbv).2, hwf3, hExt03, BigInt.Denotes.mono hExt23 hde2,
              BigInt.Denotes.mono hExt23 hdau2, BigInt.Denotes.mono hExt23 hdav2,
              hdbu3, hdbv3, ?_, by framecalc using hm3⟩
            rw [heShr]; exact hInv2
          · have hdiv0 : e.toNat / 2 = 0 := by
              have := congrArg BitVec.toNat heq0; rw [heShr] at this; exact this
            refine hJb (bu, bv, ()) m2 ⟨st2, zbu, zbv, hwf2, hExt02, hde2, hdau2, hdav2,
              hdbu2, hdbv2, ?_, hm2⟩
            rw [heShr, hdiv0]; rw [hdiv0] at hInv2; simpa [phiPowRef] using hInv2
      · intro Ja hJa; wp_unfold
        have hbit : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        refine ⟨fun hodd => ?_, fun heven => ?_⟩
        · have hmod1 : e.toNat % 2 = 1 := by
            have hne : e.toNat % 2 ≠ 0 := fun h0 =>
              hodd (BitVec.eq_of_toNat_eq (by change (e &&& 1#64).toNat = 0; rw [hbit]; exact h0))
            omega
          refine wp_call_spec hPhiMul ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, zau, zav, zbu, zbv, array64 inPtr inWs ⋆ R, hwfL,
            hdau, hdav, hdbu, hdbv, by framecalc using hml, ?_⟩
          dsimp only; intro au2 av2 st2 m2 hwf2 hExtL2 hmul2 hm2; wp_unfold
          have hExt02 := PoolState.Extends.trans hExtL hExtL2
          refine ⟨fun _ => hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02
              (fun h => absurd h (by decide)) (by framecalc using hm2), fun hau2Ne => ?_⟩
          obtain ⟨hdau2, hdav2⟩ := hmul2 hau2Ne
          refine hJa (au2, av2, ()) m2 ⟨st2, (phiMulRef zau zav zbu zbv).1,
            (phiMulRef zau zav zbu zbv).2, hwf2, hExt02, BigInt.Denotes.mono hExtL2 hdeL,
            hdau2, hdav2, BigInt.Denotes.mono hExtL2 hdbu, BigInt.Denotes.mono hExtL2 hdbv,
            ?_, by framecalc using hm2⟩
          rw [hsqEq, phiMulRef_assoc]
          have hcomm : phiMulRef zbu zbv (phiPowRef zbu zbv (2 * (e.toNat / 2))).1
              (phiPowRef zbu zbv (2 * (e.toNat / 2))).2 = phiPowRef zbu zbv e.toNat := by
            let q := e.toNat / 2
            have heq : e.toNat = 2 * q + 1 := by omega
            rw [phiMulRef_comm]; change phiPowRef zbu zbv (2 * q + 1) = phiPowRef zbu zbv e.toNat
            rw [heq]
          rw [hcomm]; exact hInv
        · have hmod0 : e.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat heven; simpa [hbit] using this
          refine hJa (au, av, ()) ml ⟨stl, zau, zav, hwfL, hExtL, hdeL, hdau, hdav,
            hdbu, hdbv, ?_, hml⟩
          rw [hsqEq, show 2 * (e.toNat / 2) = e.toNat by omega]; exact hInv
    · have he0N : e.toNat = 0 := by have := congrArg BitVec.toNat he0; simpa using this
      rw [he0N, phiPowRef, phiMulRef_one_right] at hInv
      have hzvEq : zav = (phiPowRef 0 1 nBv.toNat).2 := congrArg Prod.snd hInv
      refine wp_join_group (fun tup m' =>
        ml = m' ∧ (tup.1 = 0#64 ∨ tup.1 = 1#64) ∧ (tup.1 = 1#64 → zav = expZ)) ?_ ?_
      · rintro _ ⟨rc, ⟨⟩⟩ m' ⟨rfl, hrc01, hrc1⟩
        dsimp only [Blocks.get_here] at hrc01 hrc1 ⊢; wp_unfold
        refine hQ rc stl ml hrc01 hwfL hExtL (fun h1 => ⟨hlen3, expZ, endPos.toNat, hdec, ?_⟩) hml
        rw [hnGetD, ← hzvEq, hrc1 h1]
      · intro Jt hJt
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, zav, expZ, array64 inPtr inWs ⋆ R, hwfL, hdav, hdeL,
          by framecalc using hml, ?_⟩
        wp_unfold
        refine ⟨fun heq => hJt (1#64, ()) ml ⟨rfl, Or.inr rfl, fun _ =>
            (cmpInt64_eq_zero_iff zav expZ).mp heq⟩,
          fun _ => hJt (0#64, ()) ml ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩⟩
  · intro J hJ; wp_unfold
    refine hJ nBv.toNat (3#64, 1#64, 1#64, 3#64, nBv, ()) m1
      ⟨st1, 1, 0, 0, 1, hwf1, hExt1, rfl, hexpDen, BigInt.Denotes.one st1,
        BigInt.Denotes.zero st1, BigInt.Denotes.zero st1, BigInt.Denotes.one st1,
        phiMulRef_one_left _ _, hm1⟩

/-! ## 4. Machin `π` `ℤ[i]` Verifier WP Proofs (`3` Functions) -/

theorem ca_cert_zi_mul_wp (Γ : Env)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec)
    (hSub : Γ.Has "ca_bi_sub_safe" caBiSubSafeSpec)
    (hAdd : Γ.Has "ca_bi_add_safe" caBiAddSafeSpec) :
    ∀ xs m Q X, caCertZiMulSpec xs m Q X → Func.wp Γ ca_cert_zi_mul.body xs m Q X := by
  rintro ⟨pool, a, b, c, d, ⟨⟩⟩ m Q X
    ⟨st, za, zb, zc, zd, R, hwf, hda, hdb, hdc, hdd, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_zi_mul, ca_cert_zi_mul_body]
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, zc, R, hwf, hda, hdc, hm, ?_⟩
  dsimp only; intro ac st1 m1 hwf1 hExt1 hac hm1; wp_unfold
  refine ⟨fun _ => hQ 0#64 0#64 st1 m1 hwf1 hExt1 (fun h => absurd rfl h) hm1, fun hacNe => ?_⟩
  have hdac1 := hac hacNe
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, zb, zd, R, hwf1, BigInt.Denotes.mono hExt1 hdb,
    BigInt.Denotes.mono hExt1 hdd, hm1, ?_⟩
  dsimp only; intro bd st2 m2 hwf2 hExt12 hbd hm2; wp_unfold
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  refine ⟨fun _ => hQ 0#64 0#64 st2 m2 hwf2 hExt02 (fun h => absurd rfl h) hm2, fun hbdNe => ?_⟩
  have hdbd2 := hbd hbdNe
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, za, zd, R, hwf2, BigInt.Denotes.mono hExt02 hda,
    BigInt.Denotes.mono hExt02 hdd, hm2, ?_⟩
  dsimp only; intro ad st3 m3 hwf3 hExt23 had hm3; wp_unfold
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  refine ⟨fun _ => hQ 0#64 0#64 st3 m3 hwf3 hExt03 (fun h => absurd rfl h) hm3, fun hadNe => ?_⟩
  have hdad3 := had hadNe
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, zb, zc, R, hwf3, BigInt.Denotes.mono hExt03 hdb,
    BigInt.Denotes.mono hExt03 hdc, hm3, ?_⟩
  dsimp only; intro bc st4 m4 hwf4 hExt34 hbc hm4; wp_unfold
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  refine ⟨fun _ => hQ 0#64 0#64 st4 m4 hwf4 hExt04 (fun h => absurd rfl h) hm4, fun hbcNe => ?_⟩
  have hdbc4 := hbc hbcNe
  have hExt14 := PoolState.Extends.trans hExt12 (PoolState.Extends.trans hExt23 hExt34)
  have hExt24 := PoolState.Extends.trans hExt23 hExt34
  refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, za * zc, zb * zd, R, hwf4, BigInt.Denotes.mono hExt14 hdac1,
    BigInt.Denotes.mono hExt24 hdbd2, hm4, ?_⟩
  dsimp only; intro re st5 m5 hwf5 hExt45 hre hm5; wp_unfold
  have hExt05 := PoolState.Extends.trans hExt04 hExt45
  refine ⟨fun _ => hQ 0#64 0#64 st5 m5 hwf5 hExt05 (fun h => absurd rfl h) hm5, fun hreNe => ?_⟩
  have hdre5 := hre hreNe
  have hExt35 := PoolState.Extends.trans hExt34 hExt45
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st5, za * zd, zb * zc, R, hwf5, BigInt.Denotes.mono hExt35 hdad3,
    BigInt.Denotes.mono hExt45 hdbc4, hm5, ?_⟩
  dsimp only; intro im st6 m6 hwf6 hExt56 him hm6; wp_unfold
  have hExt06 := PoolState.Extends.trans hExt05 hExt56
  refine ⟨fun _ => hQ 0#64 0#64 st6 m6 hwf6 hExt06 (fun h => absurd rfl h) hm6, fun himNe => ?_⟩
  have hdim6 := him himNe
  have hdre6 := BigInt.Denotes.mono hExt56 hdre5
  exact hQ re im st6 m6 hwf6 hExt06 (fun _ => ⟨hdre6, hdim6⟩) hm6

theorem ca_cert_zi_pow_wp (Γ : Env) (hZiMul : Γ.Has "ca_cert_zi_mul" caCertZiMulSpec) :
    ∀ xs m Q X, caCertZiPowSpec xs m Q X → Func.wp Γ ca_cert_zi_pow.body xs m Q X := by
  rintro ⟨pool, a, b, e0, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hda, hdb, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_zi_pow, ca_cert_zi_pow_body]
  refine wp_loop_group (fun k tup ml =>
    let e := tup.1; let rr := tup.2.1; let ri := tup.2.2.1
    let br := tup.2.2.2.1; let bi := tup.2.2.2.2.1
    ∃ (stl : PoolState) (zrr zri zbr zbi : Int),
      stl.Wf ∧ st.Extends stl ∧ k = e.toNat ∧
      BigInt.Denotes stl rr zrr ∧ BigInt.Denotes stl ri zri ∧
      BigInt.Denotes stl br zbr ∧ BigInt.Denotes stl bi zbi ∧
      let pe := ziPowRef zbr zbi e.toNat
      ziMulRef zrr zri pe.1 pe.2 = ziPowRef za zb e0.toNat ∧
      (BiPool.At pool stl ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨e, rr, ri, br, bi, ⟨⟩⟩ ml hBack
      ⟨stl, zrr, zri, zbr, zbi, hwfL, hExtL, rfl, hdrr, hdri, hdbr, hdbi, hInv, hml⟩
    dsimp only [Blocks.get_here] at hInv ⊢
    wp_unfold
    refine ⟨fun heNz => ?_, fun he0 => ?_⟩
    · have hePos : 0 < e.toNat :=
        Nat.pos_of_ne_zero fun h0 => heNz (BitVec.eq_of_toNat_eq h0)
      have heShr : (e >>> 1).toNat = e.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hsqEq : ziPowRef (ziMulRef zbr zbi zbr zbi).1 (ziMulRef zbr zbi zbr zbi).2
          (e.toNat / 2) = ziPowRef zbr zbi (2 * (e.toNat / 2)) :=
        ziPowRef_sq zbr zbi (e.toNat / 2)
      refine wp_join_group (fun tup2 m2 =>
        ∃ (st2 : PoolState) (zrr2 zri2 : Int),
          st2.Wf ∧ st.Extends st2 ∧
          BigInt.Denotes st2 tup2.1 zrr2 ∧ BigInt.Denotes st2 tup2.2.1 zri2 ∧
          BigInt.Denotes st2 br zbr ∧ BigInt.Denotes st2 bi zbi ∧
          let sq := ziMulRef zbr zbi zbr zbi
          let pe2 := ziPowRef sq.1 sq.2 (e.toNat / 2)
          ziMulRef zrr2 zri2 pe2.1 pe2.2 = ziPowRef za zb e0.toNat ∧
          (BiPool.At pool st2 ⋆ R) m2) ?_ ?_
      · rintro _ ⟨rr2, ri2, ⟨⟩⟩ m2 ⟨st2, zrr2, zri2, hwf2, hExt02, hdrr2, hdri2, hdbr2, hdbi2,
          hInv2, hm2⟩
        dsimp only [Blocks.get_here] at hInv2 ⊢
        wp_unfold
        refine wp_join_group (fun tup3 m3 =>
          ∃ (st3 : PoolState) (zbr3 zbi3 : Int),
            st3.Wf ∧ st.Extends st3 ∧
            BigInt.Denotes st3 rr2 zrr2 ∧ BigInt.Denotes st3 ri2 zri2 ∧
            BigInt.Denotes st3 tup3.1 zbr3 ∧ BigInt.Denotes st3 tup3.2.1 zbi3 ∧
            let pe3 := ziPowRef zbr3 zbi3 (e >>> 1).toNat
            ziMulRef zrr2 zri2 pe3.1 pe3.2 = ziPowRef za zb e0.toNat ∧
            (BiPool.At pool st3 ⋆ R) m3) ?_ ?_
        · rintro _ ⟨br3, bi3, ⟨⟩⟩ m3
            ⟨st3, zbr3, zbi3, hwf3, hExt03, hdrr3, hdri3, hdbr3, hdbi3, hInv3, hm3⟩
          dsimp only [Blocks.get_here] at hInv3 ⊢; wp_unfold
          exact hBack (e >>> 1).toNat (e >>> 1, rr2, ri2, br3, bi3, ()) m3 (by dsimp only; omega)
            ⟨st3, zrr2, zri2, zbr3, zbi3, hwf3, hExt03, rfl, hdrr3, hdri3, hdbr3, hdbi3,
              hInv3, hm3⟩
        · intro Jb hJb; wp_unfold
          refine ⟨fun _ => ?_, fun heq0 => ?_⟩
          · refine wp_call_spec hZiMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, zbr, zbi, zbr, zbi, R, hwf2, hdbr2, hdbi2, hdbr2, hdbi2, hm2, ?_⟩
            dsimp only; intro br3 bi3 st3 m3 hwf3 hExt23 hmul3 hm3; wp_unfold
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            refine ⟨fun _ => hQ 0#64 0#64 st3 m3 hwf3 hExt03 (fun h => absurd rfl h) hm3,
              fun hbr3Ne => ?_⟩
            obtain ⟨hdbr3, hdbi3⟩ := hmul3 hbr3Ne
            refine hJb (br3, bi3, ()) m3 ⟨st3, (ziMulRef zbr zbi zbr zbi).1,
              (ziMulRef zbr zbi zbr zbi).2, hwf3, hExt03, BigInt.Denotes.mono hExt23 hdrr2,
              BigInt.Denotes.mono hExt23 hdri2, hdbr3, hdbi3, ?_, hm3⟩
            rw [heShr]; exact hInv2
          · have hdiv0 : e.toNat / 2 = 0 := by
              have := congrArg BitVec.toNat heq0; rw [heShr] at this; exact this
            refine hJb (br, bi, ()) m2 ⟨st2, zbr, zbi, hwf2, hExt02, hdrr2, hdri2,
              hdbr2, hdbi2, ?_, hm2⟩
            rw [heShr, hdiv0]; rw [hdiv0] at hInv2; simpa [ziPowRef] using hInv2
      · intro Ja hJa; wp_unfold
        have hbit : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        refine ⟨fun hodd => ?_, fun heven => ?_⟩
        · have hmod1 : e.toNat % 2 = 1 := by
            have hne : e.toNat % 2 ≠ 0 := fun h0 =>
              hodd (BitVec.eq_of_toNat_eq (by change (e &&& 1#64).toNat = 0; rw [hbit]; exact h0))
            omega
          refine wp_call_spec hZiMul ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, zrr, zri, zbr, zbi, R, hwfL, hdrr, hdri, hdbr, hdbi, hml, ?_⟩
          dsimp only; intro rr2 ri2 st2 m2 hwf2 hExtL2 hmul2 hm2; wp_unfold
          have hExt02 := PoolState.Extends.trans hExtL hExtL2
          refine ⟨fun _ => hQ 0#64 0#64 st2 m2 hwf2 hExt02 (fun h => absurd rfl h) hm2,
            fun hrr2Ne => ?_⟩
          obtain ⟨hdrr2, hdri2⟩ := hmul2 hrr2Ne
          refine hJa (rr2, ri2, ()) m2 ⟨st2, (ziMulRef zrr zri zbr zbi).1,
            (ziMulRef zrr zri zbr zbi).2, hwf2, hExt02, hdrr2, hdri2,
            BigInt.Denotes.mono hExtL2 hdbr, BigInt.Denotes.mono hExtL2 hdbi, ?_, hm2⟩
          rw [hsqEq, ziMulRef_assoc]
          have hcomm : ziMulRef zbr zbi (ziPowRef zbr zbi (2 * (e.toNat / 2))).1
              (ziPowRef zbr zbi (2 * (e.toNat / 2))).2 = ziPowRef zbr zbi e.toNat := by
            let q := e.toNat / 2
            have heq : e.toNat = 2 * q + 1 := by omega
            rw [ziMulRef_comm]; change ziPowRef zbr zbi (2 * q + 1) = ziPowRef zbr zbi e.toNat
            rw [heq]
          rw [hcomm]; exact hInv
        · have hmod0 : e.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat heven; simpa [hbit] using this
          refine hJa (rr, ri, ()) ml ⟨stl, zrr, zri, hwfL, hExtL, hdrr, hdri, hdbr, hdbi, ?_, hml⟩
          rw [hsqEq, show 2 * (e.toNat / 2) = e.toNat by omega]; exact hInv
    · have he0N : e.toNat = 0 := by have := congrArg BitVec.toNat he0; simpa using this
      rw [he0N, ziPowRef, ziMulRef_one_right] at hInv
      have hrrEq : zrr = (ziPowRef za zb e0.toNat).1 := congrArg Prod.fst hInv
      have hriEq : zri = (ziPowRef za zb e0.toNat).2 := congrArg Prod.snd hInv
      rw [hrrEq] at hdrr; rw [hriEq] at hdri
      exact hQ rr ri stl ml hwfL hExtL (fun _ => ⟨hdrr, hdri⟩) hml
  · intro J hJ; wp_unfold
    refine hJ e0.toNat (e0, 3#64, 1#64, a, b, ()) m
      ⟨st, 1, 0, za, zb, hwf, PoolState.Extends.refl st, rfl, BigInt.Denotes.one st,
        BigInt.Denotes.zero st, hda, hdb, ziMulRef_one_left _ _, hm⟩

theorem ca_cert_machin_pi_wp (Γ : Env)
    (hFrom : Γ.Has "ca_bi_from_i64_safe" caBiFromI64SafeSpec)
    (hZiPow : Γ.Has "ca_cert_zi_pow" caCertZiPowSpec)
    (hZiMul : Γ.Has "ca_cert_zi_mul" caCertZiMulSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, caCertMachinPiSpec xs m Q X → Func.wp Γ ca_cert_machin_pi.body xs m Q X := by
  rintro ⟨pool, inPtr, inWords, ⟨⟩⟩ m Q X ⟨st, inWs, R, hwf, hinLen, hinFit, hm, hQ⟩
  have hFail0 : Q (0#64, ()) m :=
    hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st) (fun h => absurd h (by decide)) hm
  dsimp only [Func.wp, ca_cert_machin_pi, ca_cert_machin_pi_body]
  wp_unfold
  refine ⟨fun _ => hFail0, fun hlen2F => ?_⟩
  have hlen2 : 2 ≤ inWs.length := by
    have h1 : 2 ≤ inWords.toNat := by simpa [BitVec.ult] using hlen2F
    omega
  have hi1 : 1 < inWs.length := by omega
  let kBv := inWs[1]'hi1
  have hLdK : loadVal m i64 (inPtr + 8#64) = some kBv :=
    array64_load_at hi1 rfl (by framecalc using hm)
  refine ⟨kBv, hLdK, ?_⟩
  have hkGetD : inWs.getD 1 0#64 = kBv := by
    simp [kBv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  refine ⟨fun _ => hFail0, fun hkNz => ⟨fun _ => hFail0, fun hk64F =>
    ⟨fun _ => hFail0, fun hkFitF => ?_⟩⟩⟩
  have hkGe1 : 1 ≤ kBv.toNat :=
    Nat.pos_of_ne_zero fun h0 => hkNz (BitVec.eq_of_toNat_eq h0)
  have hkLe64 : kBv.toNat ≤ 64 := by
    have h1 : kBv.toNat ≤ (64#64 : BitVec 64).toNat := by simpa [BitVec.ult] using hk64F
    simpa using h1
  have hkFit : 2 + 3 * kBv.toNat ≤ inWs.length := by
    have h1 : (2#64 + 3#64 * kBv).toNat ≤ inWords.toNat := by simpa [BitVec.ult] using hkFitF
    have h2 : (2#64 + 3#64 * kBv).toNat = 2 + 3 * kBv.toNat := by c0_grind
    omega
  refine wp_loop_group (fun cnt tup ml =>
    let rr := tup.1; let ri := tup.2.1; let j := tup.2.2.1
    ∃ (stl : PoolState) (zrr zri : Int),
      stl.Wf ∧ st.Extends stl ∧ j.toNat ≤ kBv.toNat ∧ cnt = kBv.toNat - j.toNat ∧
      BigInt.Denotes stl rr zrr ∧ BigInt.Denotes stl ri zri ∧
      machinPiProdRef inWs j.toNat = some (zrr, zri) ∧
      (BiPool.At pool stl ⋆ array64 inPtr inWs ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨rr, ri, j, ⟨⟩⟩ ml hBack
      ⟨stl, zrr, zri, hwfL, hExtL, hjLe, rfl, hdrr, hdri, hProd, hml⟩
    dsimp only [Blocks.get_here] at hjLe hProd ⊢
    wp_unfold
    refine ⟨fun hjLtB => ?_, fun hjGeB => ?_⟩
    · have hjLt : j.toNat < kBv.toNat := by simpa [BitVec.ult] using hjLtB
      have hi0 : 2 + 3 * j.toNat < inWs.length := by omega
      have hi1' : 2 + 3 * j.toNat + 1 < inWs.length := by omega
      have hi2' : 2 + 3 * j.toNat + 2 < inWs.length := by omega
      let c := inWs[2 + 3 * j.toNat]'hi0
      let p := inWs[2 + 3 * j.toNat + 1]'hi1'
      let q := inWs[2 + 3 * j.toNat + 2]'hi2'
      refine ⟨c, array64_load_at hi0 (bv64_triple_addr0 inPtr j (by omega))
        (by framecalc using hml), ?_⟩
      refine ⟨p, array64_load_at hi1' (bv64_triple_addr1 inPtr j (by omega))
        (by framecalc using hml), ?_⟩
      refine ⟨q, array64_load_at hi2' (bv64_triple_addr2 inPtr j (by omega))
        (by framecalc using hml), ?_⟩
      have hFailL : Q (0#64, ()) ml :=
        hQ 0#64 stl ml (Or.inl rfl) hwfL hExtL (fun h => absurd h (by decide)) hml
      refine ⟨fun _ => hFailL, fun hqGt0F => ⟨fun _ => hFailL, fun hcMin =>
        ⟨fun _ => hFailL, fun hpMin => ?_⟩⟩⟩
      have hqPos : 0 < q.toInt := by simpa [BitVec.sle] using hqGt0F
      have hcGtMin := bv64_ne_intMin hcMin
      have hpGtMin := bv64_ne_intMin hpMin
      refine wp_join_group (fun te m' => m' = ml ∧ te.1.toNat = c.toInt.natAbs) ?_ ?_
      · rintro _ ⟨eBv, ⟨⟩⟩ m' ⟨rfl, heNat⟩
        dsimp only [Blocks.get_here] at heNat ⊢
        wp_unfold
        refine ⟨fun _ => hFailL, fun he4096F => ?_⟩
        have heLe : c.toInt.natAbs ≤ 4096 := by
          have h1 : eBv.toNat ≤ (4096#64 : BitVec 64).toNat := by simpa [BitVec.ult] using he4096F
          rw [heNat] at h1; simpa using h1
        refine wp_call_spec hFrom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, array64 inPtr inWs ⋆ R, hwfL, by framecalc using hml, ?_⟩
        dsimp only; intro qh st2 m2 hwf2 hExtL2 hqh hm2
        have hExt02 := PoolState.Extends.trans hExtL hExtL2
        refine wp_join_group (fun tp m'' =>
          m'' = m2 ∧ tp.1.toInt = if 0 ≤ c.toInt then p.toInt else -p.toInt) ?_ ?_
        · rintro _ ⟨pArg, ⟨⟩⟩ m'' ⟨rfl, hpArg⟩
          dsimp only [Blocks.get_here] at hpArg ⊢
          refine wp_call_spec hFrom ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, array64 inPtr inWs ⋆ R, hwf2, hm2, ?_⟩
          dsimp only; intro ph st3 m3 hwf3 hExt23 hph hm3; wp_unfold
          have hExt03 := PoolState.Extends.trans hExt02 hExt23
          have hFail3 : Q (0#64, ()) m3 :=
            hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03 (fun h => absurd h (by decide))
              (by framecalc using hm3)
          refine ⟨fun _ => hFail3, fun hqhNe => ⟨fun _ => hFail3, fun hphNe => ?_⟩⟩
          have hdqh3 := BigInt.Denotes.mono hExt23 (hqh hqhNe)
          have hdph3 := hph hphNe
          rw [hpArg] at hdph3
          refine wp_call_spec hZiPow ?_; dsimp only [vals, Arg.val]
          refine ⟨st3, q.toInt, if 0 ≤ c.toInt then p.toInt else -p.toInt,
            array64 inPtr inWs ⋆ R, hwf3, hdqh3, hdph3, hm3, ?_⟩
          dsimp only; intro tr ti st4 m4 hwf4 hExt34 hpow4 hm4; wp_unfold
          have hExt04 := PoolState.Extends.trans hExt03 hExt34
          refine ⟨fun _ => hQ 0#64 st4 m4 (Or.inl rfl) hwf4 hExt04
              (fun h => absurd h (by decide)) (by framecalc using hm4), fun htrNe => ?_⟩
          obtain ⟨hdtr4, hdti4⟩ := hpow4 htrNe
          have hExtL4 := PoolState.Extends.trans hExtL2 (PoolState.Extends.trans hExt23 hExt34)
          refine wp_call_spec hZiMul ?_; dsimp only [vals, Arg.val]
          refine ⟨st4, zrr, zri,
            (ziPowRef q.toInt (if 0 ≤ c.toInt then p.toInt else -p.toInt) eBv.toNat).1,
            (ziPowRef q.toInt (if 0 ≤ c.toInt then p.toInt else -p.toInt) eBv.toNat).2,
            array64 inPtr inWs ⋆ R, hwf4, BigInt.Denotes.mono hExtL4 hdrr,
            BigInt.Denotes.mono hExtL4 hdri, hdtr4, hdti4, hm4, ?_⟩
          dsimp only; intro rr' ri' st5 m5 hwf5 hExt45 hmul5 hm5; wp_unfold
          have hExt05 := PoolState.Extends.trans hExt04 hExt45
          refine ⟨fun _ => hQ 0#64 st5 m5 (Or.inl rfl) hwf5 hExt05
              (fun h => absurd h (by decide)) (by framecalc using hm5), fun hrr'Ne => ?_⟩
          obtain ⟨hdrr', hdri'⟩ := hmul5 hrr'Ne
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
          refine hBack (kBv.toNat - (j + 1#64).toNat) (rr', ri', j + 1#64, ()) m5
            (by dsimp only; omega)
            ⟨st5, _, _, hwf5, hExt05, by dsimp only; omega, rfl, hdrr', hdri',
              ?_, by framecalc using hm5⟩
          rw [hj1]; unfold machinPiProdRef; rw [hProd]; dsimp only
          have hcEq : inWs.getD (2 + 3 * j.toNat) 0#64 = c := by
            simp [c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0]
          have hpEq : inWs.getD (2 + 3 * j.toNat + 1) 0#64 = p := by
            simp [p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1']
          have hqEq : inWs.getD (2 + 3 * j.toNat + 2) 0#64 = q := by
            simp [q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2']
          rw [hcEq, hpEq, hqEq, ite_eq_right (by omega), heNat]
        · intro Jp hJp; wp_unfold
          refine ⟨fun hcGe => ?_, fun hcLt => ?_⟩
          · have hcNn : 0 ≤ c.toInt := by simpa [BitVec.sle] using hcGe
            exact hJp (p, ()) m2 ⟨rfl, by simp [hcNn]⟩
          · have hcNeg : c.toInt < 0 := by simpa [BitVec.sle] using hcLt
            have hnot : ¬ 0 ≤ c.toInt := by omega
            exact hJp (0#64 - p, ()) m2 ⟨rfl, by simp [hnot, bv64_neg_toInt_of_gt_min hpGtMin]⟩
      · intro Je hJe; wp_unfold
        refine ⟨fun hcGe => ?_, fun hcLt => ?_⟩
        · have hcNn : 0 ≤ c.toInt := by simpa [BitVec.sle] using hcGe
          exact hJe (c, ()) ml ⟨rfl, bv64_abs_toNat_nonneg hcNn⟩
        · have hcNeg : c.toInt < 0 := by simpa [BitVec.sle] using hcLt
          exact hJe (0#64 - c, ()) ml ⟨rfl, bv64_abs_toNat_neg hcNeg hcGtMin⟩
    · have hjEq : j.toNat = kBv.toNat := by
        have h1 : kBv.toNat ≤ j.toNat := by simpa [BitVec.ult] using hjGeB
        omega
      rw [hjEq] at hProd
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stl, zrr, zri, array64 inPtr inWs ⋆ R, hwfL, hdrr, hdri,
        by framecalc using hml, ?_⟩
      wp_unfold
      refine ⟨fun _ => hQ 0#64 stl ml (Or.inl rfl) hwfL hExtL
          (fun h => absurd h (by decide)) hml, fun heq => ?_⟩
      have hrrEqRi : zrr = zri := (cmpInt64_eq_zero_iff zrr zri).mp heq
      refine wp_join_group (fun tup m' =>
        ml = m' ∧ (tup.1 = 0#64 ∨ tup.1 = 1#64) ∧ (tup.1 = 1#64 → 0 < zrr)) ?_ ?_
      · rintro _ ⟨rc, ⟨⟩⟩ m' ⟨rfl, hrc01, hrc1⟩
        dsimp only [Blocks.get_here] at hrc01 hrc1 ⊢; wp_unfold
        refine hQ rc stl ml hrc01 hwfL hExtL (fun h1 => ?_) hml
        dsimp only; rw [hkGetD]
        exact ⟨hkGe1, hkLe64, hkFit, zrr, zri, hProd, hrrEqRi, hrc1 h1⟩
      · intro Jt hJt
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, zrr, 0, array64 inPtr inWs ⋆ R, hwfL, hdrr, BigInt.Denotes.zero stl,
          by framecalc using hml, ?_⟩
        wp_unfold
        refine ⟨fun hgt => hJt (1#64, ()) ml ⟨rfl, Or.inr rfl, fun _ =>
            (cmpInt64_sgt_zero_iff zrr 0).mp hgt⟩,
          fun _ => hJt (0#64, ()) ml ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩⟩
  · intro J hJ; wp_unfold
    refine hJ kBv.toNat (3#64, 1#64, 0#64, ()) m
      ⟨st, 1, 0, hwf, PoolState.Extends.refl st, by simp, by simp,
        BigInt.Denotes.one st, BigInt.Denotes.zero st, rfl, hm⟩

/-! ## 5. Machin `log(2)` Verifier WP Proofs (`ca_cert_bi_pow_wp`, `ca_cert_machin_log2_wp`) -/

theorem ca_cert_bi_pow_wp (Γ : Env) (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec) :
    ∀ xs m Q X, caCertBiPowSpec xs m Q X → Func.wp Γ ca_cert_bi_pow.body xs m Q X := by
  rintro ⟨pool, base, e0, ⟨⟩⟩ m Q X ⟨st, zb, R, hwf, hdb, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_bi_pow, ca_cert_bi_pow_body]
  refine wp_loop_group (fun k tup ml =>
    let e := tup.1; let acc := tup.2.1; let b := tup.2.2.1
    ∃ (stl : PoolState) (zacc zbCur : Int),
      stl.Wf ∧ st.Extends stl ∧ k = e.toNat ∧
      BigInt.Denotes stl acc zacc ∧ BigInt.Denotes stl b zbCur ∧
      zacc * zbCur ^ e.toNat = zb ^ e0.toNat ∧
      (BiPool.At pool stl ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨e, acc, b, ⟨⟩⟩ ml hBack ⟨stl, zacc, zbCur, hwfL, hExtL, rfl, hdacc, hdbL, hInv, hml⟩
    dsimp only [Blocks.get_here] at hInv ⊢
    wp_unfold
    refine ⟨fun heNz => ?_, fun he0 => ?_⟩
    · have hePos : 0 < e.toNat :=
        Nat.pos_of_ne_zero fun h0 => heNz (BitVec.eq_of_toNat_eq h0)
      have heShr : (e >>> 1).toNat = e.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hsqEq : (zbCur * zbCur) ^ (e.toNat / 2) = zbCur ^ (2 * (e.toNat / 2)) :=
        int_pow_sq zbCur (e.toNat / 2)
      refine wp_join_group (fun tup2 m2 =>
        ∃ (st2 : PoolState) (zacc2 : Int),
          st2.Wf ∧ st.Extends st2 ∧
          BigInt.Denotes st2 tup2.1 zacc2 ∧ BigInt.Denotes st2 b zbCur ∧
          zacc2 * (zbCur * zbCur) ^ (e.toNat / 2) = zb ^ e0.toNat ∧
          (BiPool.At pool st2 ⋆ R) m2) ?_ ?_
      · rintro _ ⟨acc2, ⟨⟩⟩ m2 ⟨st2, zacc2, hwf2, hExt02, hdacc2, hdb2, hInv2, hm2⟩
        dsimp only [Blocks.get_here] at hInv2 ⊢
        wp_unfold
        refine wp_join_group (fun tup3 m3 =>
          ∃ (st3 : PoolState) (zb3 : Int),
            st3.Wf ∧ st.Extends st3 ∧
            BigInt.Denotes st3 acc2 zacc2 ∧ BigInt.Denotes st3 tup3.1 zb3 ∧
            zacc2 * zb3 ^ (e >>> 1).toNat = zb ^ e0.toNat ∧
            (BiPool.At pool st3 ⋆ R) m3) ?_ ?_
        · rintro _ ⟨b3, ⟨⟩⟩ m3 ⟨st3, zb3, hwf3, hExt03, hdacc3, hdb3, hInv3, hm3⟩
          dsimp only [Blocks.get_here] at hInv3 ⊢; wp_unfold
          exact hBack (e >>> 1).toNat (e >>> 1, acc2, b3, ()) m3 (by dsimp only; omega)
            ⟨st3, zacc2, zb3, hwf3, hExt03, rfl, hdacc3, hdb3, hInv3, hm3⟩
        · intro Jb hJb; wp_unfold
          refine ⟨fun _ => ?_, fun heq0 => ?_⟩
          · refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, zbCur, zbCur, R, hwf2, hdb2, hdb2, hm2, ?_⟩
            dsimp only; intro b3 st3 m3 hwf3 hExt23 hmul3 hm3; wp_unfold
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            refine ⟨fun _ => hQ 0#64 st3 m3 hwf3 hExt03 (fun h => absurd rfl h) hm3,
              fun hb3Ne => ?_⟩
            refine hJb (b3, ()) m3 ⟨st3, zbCur * zbCur, hwf3, hExt03,
              BigInt.Denotes.mono hExt23 hdacc2, hmul3 hb3Ne, by rw [heShr]; exact hInv2, hm3⟩
          · have hdiv0 : e.toNat / 2 = 0 := by
              have := congrArg BitVec.toNat heq0; rw [heShr] at this; exact this
            refine hJb (b, ()) m2 ⟨st2, zbCur, hwf2, hExt02, hdacc2, hdb2, ?_, hm2⟩
            rw [heShr, hdiv0, Int.pow_zero]; rw [hdiv0, Int.pow_zero] at hInv2; exact hInv2
      · intro Ja hJa; wp_unfold
        have hbit : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        refine ⟨fun hodd => ?_, fun heven => ?_⟩
        · have hmod1 : e.toNat % 2 = 1 := by
            have hne : e.toNat % 2 ≠ 0 := fun h0 =>
              hodd (BitVec.eq_of_toNat_eq (by change (e &&& 1#64).toNat = 0; rw [hbit]; exact h0))
            omega
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, zacc, zbCur, R, hwfL, hdacc, hdbL, hml, ?_⟩
          dsimp only; intro acc2 st2 m2 hwf2 hExtL2 hmul2 hm2; wp_unfold
          have hExt02 := PoolState.Extends.trans hExtL hExtL2
          refine ⟨fun _ => hQ 0#64 st2 m2 hwf2 hExt02 (fun h => absurd rfl h) hm2,
            fun hacc2Ne => ?_⟩
          refine hJa (acc2, ()) m2 ⟨st2, zacc * zbCur, hwf2, hExt02, hmul2 hacc2Ne,
            BigInt.Denotes.mono hExtL2 hdbL, ?_, hm2⟩
          rw [hsqEq, Int.mul_assoc, Int.mul_comm zbCur, ← Int.pow_succ,
            show (2 * (e.toNat / 2)).succ = e.toNat by omega]
          exact hInv
        · have hmod0 : e.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat heven; simpa [hbit] using this
          refine hJa (acc, ()) ml ⟨stl, zacc, hwfL, hExtL, hdacc, hdbL, ?_, hml⟩
          rw [hsqEq, show 2 * (e.toNat / 2) = e.toNat by omega]; exact hInv
    · have he0N : e.toNat = 0 := by have := congrArg BitVec.toNat he0; simpa using this
      rw [he0N, Int.pow_zero, Int.mul_one] at hInv
      rw [hInv] at hdacc
      exact hQ acc stl ml hwfL hExtL (fun _ => hdacc) hml
  · intro J hJ; wp_unfold
    refine hJ e0.toNat (e0, 3#64, base, ()) m
      ⟨st, 1, zb, hwf, PoolState.Extends.refl st, rfl, BigInt.Denotes.one st, hdb,
        Int.one_mul _, hm⟩

theorem ca_cert_machin_log2_wp (Γ : Env)
    (hFrom : Γ.Has "ca_bi_from_i64_safe" caBiFromI64SafeSpec)
    (hAdd : Γ.Has "ca_bi_add_safe" caBiAddSafeSpec)
    (hSub : Γ.Has "ca_bi_sub_safe" caBiSubSafeSpec)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec)
    (hPow : Γ.Has "ca_cert_bi_pow" caCertBiPowSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, caCertMachinLog2Spec xs m Q X → Func.wp Γ ca_cert_machin_log2.body xs m Q X := by
  rintro ⟨pool, inPtr, inWords, ⟨⟩⟩ m Q X ⟨st, inWs, R, hwf, hinLen, hinFit, hm, hQ⟩
  have hFail0 : Q (0#64, ()) m :=
    hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st) (fun h => absurd h (by decide)) hm
  dsimp only [Func.wp, ca_cert_machin_log2, ca_cert_machin_log2_body]
  wp_unfold
  refine ⟨fun _ => hFail0, fun hlen2F => ?_⟩
  have hlen2 : 2 ≤ inWs.length := by
    have h1 : 2 ≤ inWords.toNat := by simpa [BitVec.ult] using hlen2F
    omega
  have hi1 : 1 < inWs.length := by omega
  let kBv := inWs[1]'hi1
  have hLdK : loadVal m i64 (inPtr + 8#64) = some kBv :=
    array64_load_at hi1 rfl (by framecalc using hm)
  refine ⟨kBv, hLdK, ?_⟩
  have hkGetD : inWs.getD 1 0#64 = kBv := by
    simp [kBv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  refine ⟨fun _ => hFail0, fun hkNz => ⟨fun _ => hFail0, fun hk64F =>
    ⟨fun _ => hFail0, fun hkFitF => ?_⟩⟩⟩
  have hkGe1 : 1 ≤ kBv.toNat :=
    Nat.pos_of_ne_zero fun h0 => hkNz (BitVec.eq_of_toNat_eq h0)
  have hkLe64 : kBv.toNat ≤ 64 := by
    have h1 : kBv.toNat ≤ (64#64 : BitVec 64).toNat := by simpa [BitVec.ult] using hk64F
    simpa using h1
  have hkFit : 2 + 3 * kBv.toNat ≤ inWs.length := by
    have h1 : (2#64 + 3#64 * kBv).toNat ≤ inWords.toNat := by simpa [BitVec.ult] using hkFitF
    have h2 : (2#64 + 3#64 * kBv).toNat = 2 + 3 * kBv.toNat := by c0_grind
    omega
  refine wp_loop_group (fun cnt tup ml =>
    let num := tup.1; let den := tup.2.1; let j := tup.2.2.1
    ∃ (stl : PoolState) (znum zden : Int),
      stl.Wf ∧ st.Extends stl ∧ j.toNat ≤ kBv.toNat ∧ cnt = kBv.toNat - j.toNat ∧
      BigInt.Denotes stl num znum ∧ BigInt.Denotes stl den zden ∧
      machinLog2ProdRef inWs j.toNat = some (znum, zden) ∧
      (BiPool.At pool stl ⋆ array64 inPtr inWs ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨num, den, j, ⟨⟩⟩ ml hBack
      ⟨stl, znum, zden, hwfL, hExtL, hjLe, rfl, hdnum, hdden, hProd, hml⟩
    dsimp only [Blocks.get_here] at hjLe hProd ⊢
    wp_unfold
    refine ⟨fun hjLtB => ?_, fun hjGeB => ?_⟩
    · have hjLt : j.toNat < kBv.toNat := by simpa [BitVec.ult] using hjLtB
      have hi0 : 2 + 3 * j.toNat < inWs.length := by omega
      have hi1' : 2 + 3 * j.toNat + 1 < inWs.length := by omega
      have hi2' : 2 + 3 * j.toNat + 2 < inWs.length := by omega
      let c := inWs[2 + 3 * j.toNat]'hi0
      let p := inWs[2 + 3 * j.toNat + 1]'hi1'
      let q := inWs[2 + 3 * j.toNat + 2]'hi2'
      refine ⟨c, array64_load_at hi0 (bv64_triple_addr0 inPtr j (by omega))
        (by framecalc using hml), ?_⟩
      refine ⟨p, array64_load_at hi1' (bv64_triple_addr1 inPtr j (by omega))
        (by framecalc using hml), ?_⟩
      refine ⟨q, array64_load_at hi2' (bv64_triple_addr2 inPtr j (by omega))
        (by framecalc using hml), ?_⟩
      have hFailL : Q (0#64, ()) ml :=
        hQ 0#64 stl ml (Or.inl rfl) hwfL hExtL (fun h => absurd h (by decide)) hml
      refine ⟨fun _ => hFailL, fun hqGt0F => ⟨fun _ => hFailL, fun hcMin =>
        ⟨fun _ => hFailL, fun _ => ?_⟩⟩⟩
      have hqPos : 0 < q.toInt := by simpa [BitVec.sle] using hqGt0F
      have hcGtMin := bv64_ne_intMin hcMin
      refine wp_call_spec hFrom ?_; dsimp only [vals, Arg.val]
      refine ⟨stl, array64 inPtr inWs ⋆ R, hwfL, by framecalc using hml, ?_⟩
      dsimp only; intro qh st1 m1 hwf1 hExtL1 hqh hm1
      have hExt01 := PoolState.Extends.trans hExtL hExtL1
      refine wp_call_spec hFrom ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, array64 inPtr inWs ⋆ R, hwf1, hm1, ?_⟩
      dsimp only; intro ph st2 m2 hwf2 hExt12 hph hm2; wp_unfold
      have hExt02 := PoolState.Extends.trans hExt01 hExt12
      have hFail2 : Q (0#64, ()) m2 :=
        hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02 (fun h => absurd h (by decide))
          (by framecalc using hm2)
      refine ⟨fun _ => hFail2, fun hqhNe => ⟨fun _ => hFail2, fun hphNe => ?_⟩⟩
      have hdqh2 := BigInt.Denotes.mono hExt12 (hqh hqhNe)
      have hdph2 := hph hphNe
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, q.toInt, p.toInt, array64 inPtr inWs ⋆ R, hwf2, hdqh2, hdph2, hm2, ?_⟩
      dsimp only; intro qp st3 m3 hwf3 hExt23 hqp hm3
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
      refine ⟨st3, q.toInt, p.toInt, array64 inPtr inWs ⋆ R, hwf3,
        BigInt.Denotes.mono hExt23 hdqh2, BigInt.Denotes.mono hExt23 hdph2, hm3, ?_⟩
      dsimp only; intro qm st4 m4 hwf4 hExt34 hqm hm4; wp_unfold
      have hExt04 := PoolState.Extends.trans hExt03 hExt34
      have hFail4 : Q (0#64, ()) m4 :=
        hQ 0#64 st4 m4 (Or.inl rfl) hwf4 hExt04 (fun h => absurd h (by decide))
          (by framecalc using hm4)
      refine ⟨fun _ => hFail4, fun hqpNe => ⟨fun _ => hFail4, fun hqmNe => ?_⟩⟩
      have hdqp4 := BigInt.Denotes.mono hExt34 (hqp hqpNe)
      have hdqm4 := hqm hqmNe
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st4, q.toInt + p.toInt, 0, array64 inPtr inWs ⋆ R, hwf4, hdqp4,
        BigInt.Denotes.zero st4, hm4, ?_⟩
      wp_unfold
      refine ⟨fun _ => hFail4, fun hqpPosF => ?_⟩
      have hqpPos : 0 < q.toInt + p.toInt := (cmpInt64_sle_zero_false_iff _ 0).mp hqpPosF
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st4, q.toInt - p.toInt, 0, array64 inPtr inWs ⋆ R, hwf4, hdqm4,
        BigInt.Denotes.zero st4, hm4, ?_⟩
      wp_unfold
      refine ⟨fun _ => hFail4, fun hqmPosF => ?_⟩
      have hqmPos : 0 < q.toInt - p.toInt := (cmpInt64_sle_zero_false_iff _ 0).mp hqmPosF
      refine wp_join_group (fun te m' => m' = m4 ∧ te.1.toNat = c.toInt.natAbs) ?_ ?_
      · rintro _ ⟨eBv, ⟨⟩⟩ m' ⟨rfl, heNat⟩
        dsimp only [Blocks.get_here] at heNat ⊢
        wp_unfold
        refine ⟨fun _ => hFail4, fun he4096F => ?_⟩
        have heLe : c.toInt.natAbs ≤ 4096 := by
          have h1 : eBv.toNat ≤ (4096#64 : BitVec 64).toNat := by simpa [BitVec.ult] using he4096F
          rw [heNat] at h1; simpa using h1
        refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
        refine ⟨st4, q.toInt + p.toInt, array64 inPtr inWs ⋆ R, hwf4, hdqp4, hm4, ?_⟩
        dsimp only; intro tp st5 m5 hwf5 hExt45 htp hm5
        have hExt05 := PoolState.Extends.trans hExt04 hExt45
        refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
        refine ⟨st5, q.toInt - p.toInt, array64 inPtr inWs ⋆ R, hwf5,
          BigInt.Denotes.mono hExt45 hdqm4, hm5, ?_⟩
        dsimp only; intro tm st6 m6 hwf6 hExt56 htm hm6; wp_unfold
        have hExt06 := PoolState.Extends.trans hExt05 hExt56
        have hFail6 : Q (0#64, ()) m6 :=
          hQ 0#64 st6 m6 (Or.inl rfl) hwf6 hExt06 (fun h => absurd h (by decide))
            (by framecalc using hm6)
        refine ⟨fun _ => hFail6, fun htpNe => ⟨fun _ => hFail6, fun htmNe => ?_⟩⟩
        have hdtp6 := BigInt.Denotes.mono hExt56 (htp htpNe)
        have hdtm6 := htm htmNe
        rw [heNat] at hdtp6 hdtm6
        have hExtL6 := PoolState.Extends.trans hExtL1 (PoolState.Extends.trans hExt12
          (PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34
            (PoolState.Extends.trans hExt45 hExt56))))
        have hdnum6 := BigInt.Denotes.mono hExtL6 hdnum
        have hdden6 := BigInt.Denotes.mono hExtL6 hdden
        let ztp : Int := (q.toInt + p.toInt) ^ c.toInt.natAbs
        let ztm : Int := (q.toInt - p.toInt) ^ c.toInt.natAbs
        refine wp_join_group (fun tup7 m7 =>
          ∃ st7 : PoolState, st7.Wf ∧ st.Extends st7 ∧
            (tup7.1 ≠ 0#64 →
              BigInt.Denotes st7 tup7.1 (if 0 ≤ c.toInt then znum * ztp else znum * ztm)) ∧
            (tup7.2.1 ≠ 0#64 →
              BigInt.Denotes st7 tup7.2.1 (if 0 ≤ c.toInt then zden * ztm else zden * ztp)) ∧
            (BiPool.At pool st7 ⋆ array64 inPtr inWs ⋆ R) m7) ?_ ?_
        · rintro _ ⟨num', den', ⟨⟩⟩ m7 ⟨st7, hwf7, hExt07, hnum', hden', hm7⟩
          dsimp only [Blocks.get_here] at hnum' hden' ⊢
          wp_unfold
          have hFail7 : Q (0#64, ()) m7 :=
            hQ 0#64 st7 m7 (Or.inl rfl) hwf7 hExt07 (fun h => absurd h (by decide)) hm7
          refine ⟨fun _ => hFail7, fun hnum'Ne => ⟨fun _ => hFail7, fun hden'Ne => ?_⟩⟩
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
          refine hBack (kBv.toNat - (j + 1#64).toNat) (num', den', j + 1#64, ()) m7
            (by dsimp only; omega) ⟨st7, _, _, hwf7, hExt07, by dsimp only; omega, rfl,
              hnum' hnum'Ne, hden' hden'Ne, ?_, hm7⟩
          rw [hj1]; unfold machinLog2ProdRef; rw [hProd]; dsimp only
          have hcEq : inWs.getD (2 + 3 * j.toNat) 0#64 = c := by
            simp [c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0]
          have hpEq : inWs.getD (2 + 3 * j.toNat + 1) 0#64 = p := by
            simp [p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1']
          have hqEq : inWs.getD (2 + 3 * j.toNat + 2) 0#64 = q := by
            simp [q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2']
          rw [hcEq, hpEq, hqEq, ite_eq_right (by omega)]
          dsimp only [ztp, ztm]; split <;> rfl
        · intro Jm hJm; wp_unfold
          refine ⟨fun hcGe => ?_, fun hcLt => ?_⟩
          · have hcNn : 0 ≤ c.toInt := by simpa [BitVec.sle] using hcGe
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st6, znum, ztp, array64 inPtr inWs ⋆ R, hwf6, hdnum6, hdtp6, hm6, ?_⟩
            dsimp only; intro num' st7a m7a hwf7a hExt67a hnum' hm7a
            have hExt07a := PoolState.Extends.trans hExt06 hExt67a
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st7a, zden, ztm, array64 inPtr inWs ⋆ R, hwf7a,
              BigInt.Denotes.mono hExt67a hdden6, BigInt.Denotes.mono hExt67a hdtm6, hm7a, ?_⟩
            dsimp only; intro den' st7b m7b hwf7b hExt7ab hden' hm7b; wp_unfold
            refine hJm (num', den', ()) m7b ⟨st7b, hwf7b, PoolState.Extends.trans hExt07a hExt7ab,
              fun hne => by
                simp only [hcNn, ↓reduceIte]; exact BigInt.Denotes.mono hExt7ab (hnum' hne),
              fun hne => by simp only [hcNn, ↓reduceIte]; exact hden' hne,
              by framecalc using hm7b⟩
          · have hcNeg : c.toInt < 0 := by simpa [BitVec.sle] using hcLt
            have hnot : ¬ 0 ≤ c.toInt := by omega
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st6, znum, ztm, array64 inPtr inWs ⋆ R, hwf6, hdnum6, hdtm6, hm6, ?_⟩
            dsimp only; intro num' st7a m7a hwf7a hExt67a hnum' hm7a
            have hExt07a := PoolState.Extends.trans hExt06 hExt67a
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨st7a, zden, ztp, array64 inPtr inWs ⋆ R, hwf7a,
              BigInt.Denotes.mono hExt67a hdden6, BigInt.Denotes.mono hExt67a hdtp6, hm7a, ?_⟩
            dsimp only; intro den' st7b m7b hwf7b hExt7ab hden' hm7b; wp_unfold
            refine hJm (num', den', ()) m7b ⟨st7b, hwf7b, PoolState.Extends.trans hExt07a hExt7ab,
              fun hne => by
                simp only [hnot, ↓reduceIte]; exact BigInt.Denotes.mono hExt7ab (hnum' hne),
              fun hne => by simp only [hnot, ↓reduceIte]; exact hden' hne,
              by framecalc using hm7b⟩
      · intro Je hJe; wp_unfold
        refine ⟨fun hcGe => ?_, fun hcLt => ?_⟩
        · have hcNn : 0 ≤ c.toInt := by simpa [BitVec.sle] using hcGe
          exact hJe (c, ()) m4 ⟨rfl, bv64_abs_toNat_nonneg hcNn⟩
        · have hcNeg : c.toInt < 0 := by simpa [BitVec.sle] using hcLt
          exact hJe (0#64 - c, ()) m4 ⟨rfl, bv64_abs_toNat_neg hcNeg hcGtMin⟩
    · have hjEq : j.toNat = kBv.toNat := by
        have h1 : kBv.toNat ≤ j.toNat := by simpa [BitVec.ult] using hjGeB
        omega
      rw [hjEq] at hProd
      refine wp_call_spec hFrom ?_; dsimp only [vals, Arg.val]
      refine ⟨stl, array64 inPtr inWs ⋆ R, hwfL, by framecalc using hml, ?_⟩
      dsimp only; intro four st1 m1 hwf1 hExtL1 hfour hm1; wp_unfold
      have hExt01 := PoolState.Extends.trans hExtL hExtL1
      refine ⟨fun _ => hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt01
          (fun h => absurd h (by decide)) (by framecalc using hm1), fun hfourNe => ?_⟩
      have hdfour1 : BigInt.Denotes st1 four 4 := by
        have h := hfour hfourNe; simpa using h
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zden, 4, array64 inPtr inWs ⋆ R, hwf1,
        BigInt.Denotes.mono hExtL1 hdden, hdfour1, hm1, ?_⟩
      dsimp only; intro den4 st2 m2 hwf2 hExt12 hden4 hm2; wp_unfold
      have hExt02 := PoolState.Extends.trans hExt01 hExt12
      have hFail2 : Q (0#64, ()) m2 :=
        hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02 (fun h => absurd h (by decide))
          (by framecalc using hm2)
      refine ⟨fun _ => hFail2, fun hden4Ne => ?_⟩
      have hdden4 := hden4 hden4Ne
      have hExtL2 := PoolState.Extends.trans hExtL1 hExt12
      have hdnum2 := BigInt.Denotes.mono hExtL2 hdnum
      have hdden2 := BigInt.Denotes.mono hExtL2 hdden
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, zden, 0, array64 inPtr inWs ⋆ R, hwf2, hdden2,
        BigInt.Denotes.zero st2, hm2, ?_⟩
      wp_unfold
      refine ⟨fun _ => hFail2, fun hdenPosF => ?_⟩
      have hdenPos : 0 < zden := (cmpInt64_sle_zero_false_iff zden 0).mp hdenPosF
      refine wp_join_group (fun tup m' =>
        m2 = m' ∧ (tup.1 = 0#64 ∨ tup.1 = 1#64) ∧ (tup.1 = 1#64 → znum = 4 * zden)) ?_ ?_
      · rintro _ ⟨rc, ⟨⟩⟩ m' ⟨rfl, hrc01, hrc1⟩
        dsimp only [Blocks.get_here] at hrc01 hrc1 ⊢; wp_unfold
        refine hQ rc st2 m2 hrc01 hwf2 hExt02 (fun h1 => ?_) (by framecalc using hm2)
        dsimp only; rw [hkGetD]
        exact ⟨hkGe1, hkLe64, hkFit, znum, zden, hProd, hdenPos, hrc1 h1⟩
      · intro Jt hJt
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, znum, zden * 4, array64 inPtr inWs ⋆ R, hwf2, hdnum2, hdden4, hm2, ?_⟩
        wp_unfold
        refine ⟨fun heq => hJt (1#64, ()) m2 ⟨rfl, Or.inr rfl, fun _ => by
            have := (cmpInt64_eq_zero_iff znum (zden * 4)).mp heq; omega⟩,
          fun _ => hJt (0#64, ()) m2 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩⟩
  · intro J hJ; wp_unfold
    refine hJ kBv.toNat (3#64, 3#64, 0#64, ()) m
      ⟨st, 1, 1, hwf, PoolState.Extends.refl st, by simp, by simp,
        BigInt.Denotes.one st, BigInt.Denotes.one st, rfl, hm⟩

end

end LeanQbe.T.Examples.Flint.Proofs
