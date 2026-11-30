module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNumSpec
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.rt_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.rt_scratch_cap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_nat_alloc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_dec_nat
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_require_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_from_limbs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_int_from_limbs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_nat_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_int_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_load_nat
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_load_int
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Logic.C0HeadStep
import Kraken.Mem
import Kraken.Separation

/-!
# Soundness Proofs for `LcnfC0BigNum` Core Helpers (`Milestone R1`, Part 1 — Legacy Shell)

Thin `rtR1Env` compatibility shell re-exporting shared `BigNum` limb helpers and
specializing the 16 `Γ`-parametric FrameCalc leaf proofs in `Runtime.Proofs.BigNum.*`
to `rtR1Env` for legacy downstream importers (`LcnfC0BigNumProof{2a,2,3,}`,
`LcnfC0LoopDemoProof0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil

/-! ## 1. Re-exported `BigNum` Limb Helpers -/

export LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum (
  ptr_add_nat_bn
  bv64_and1_eq_zero_of_mod8
  bv64_shl3_eq_ofNat
  bv64_add_mul8_eq
  bv64_add_shl3_eq
  align8_of_mul8_add16
  array64_split2
  array64_split3
  array64_join3
  replacePrefix_set
  zeroPrefix_set
  lcnfObjMem_load_header
  lcnfObjMem_store_header
  lcnfObjMem_mpz_eq
  lcnfObjMem_mpz_elim
  lcnfObjMem_mpz_intro
  region_to_cell64_bn
  region_to_mpz_parts
  intSmallEnc_sshiftRight1
  bv64_ne_of_and1
  wp_call_of
  sep_mpz_swap2
  sep_mpz_swap3
  sep_pick2_3
  sep_unpick2_3
  lcnfHeap_cons_eq
  lcnfHeap_mpz_focus
  lcnfHeap_mpz_restore
  nat_lor_two_mul_one
  bv64_shl1_or1
  bv64_ofNat_small_enc
  bv64_ofInt_pos_enc
  bv64_ofInt_neg_enc
  natSmallEnc_ushiftRight1
  natSmallEnc_and1
  limbLenNat_eq_one
  bv64_sub1_idx
  natRep_small_of_odd
  natRep_big_of_even
  intRep_small_of_odd
  intRep_big_of_even
)

/-! ## 2. Footprint-Indexed `@[c0_load]` / `@[c0_store]` Lemmas -/

@[c0_load] theorem c0_load_cell64_var {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m i64 a = some v :=
  loadVal_cell64 h

theorem c0_store_cell64_var {a v0 : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 a v0 ⋆ R) m) :
    storeOk m i64 a ∧ (cell64 a v ⋆ R) (storeMem m i64 a v) :=
  store_cell64 v h

@[c0_load] theorem c0_load_cell64_add33672 {rt v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (rt + 33672#64) v ⋆ R) m) : loadVal m i64 (rt + 33672) = some v :=
  loadVal_cell64 h

@[c0_load] theorem c0_load_cell64_add33680 {rt v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (rt + 33680#64) v ⋆ R) m) : loadVal m i64 (rt + 33680) = some v :=
  loadVal_cell64 h

@[c0_load] theorem bn_c0_load_cell64_add8_imm {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (a + 8#64) v ⋆ R) m) : loadVal m i64 (a + 8) = some v :=
  loadVal_cell64 h

@[c0_store] theorem bn_c0_store_cell64_add8_imm {a v0 : BitVec 64} (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 (a + 8#64) v0 ⋆ R) m) :
    storeOk m i64 (a + 8) ∧ (cell64 (a + 8#64) v ⋆ R) (storeMem m i64 (a + 8) v) :=
  store_cell64 v h

@[c0_load] theorem c0_load_array64_zero {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (h0 : 0 < xs.length) :
    loadVal m i64 a = some xs[0] := by
  simpa using loadVal_array64 (i := 0) h0 h

@[c0_store] theorem c0_store_array64_zero {a : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (h0 : 0 < xs.length) :
    storeOk m i64 a ∧ (array64 a (xs.set 0 v) ⋆ R) (storeMem m i64 a v) := by
  simpa using store_array64 (i := 0) v h0 h

@[c0_load] theorem bn_c0_load_array64_shl3 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + (i <<< 3)) = some xs[i.toNat] := by
  rw [show (i <<< 3) = i <<< 3#64 from rfl, bv64_shl3_eq_ofNat]; exact loadVal_array64 hi h

@[c0_store] theorem bn_c0_store_array64_shl3 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    storeOk m i64 (a + (i <<< 3)) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + (i <<< 3)) v) := by
  rw [show (i <<< 3) = i <<< 3#64 from rfl, bv64_shl3_eq_ofNat]; exact store_array64 v hi h

@[c0_load] theorem c0_load_array64_mul8_r {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + 8 * i) = some xs[i.toNat] := by
  rw [show (8 * i : BitVec 64) = 8#64 * i from rfl, BitVec.mul_comm 8#64 i, bv64_mul8_eq_ofNat]
  exact loadVal_array64 hi h

@[c0_store] theorem c0_store_array64_mul8_r {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    storeOk m i64 (a + 8 * i) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + 8 * i) v) := by
  rw [show (8 * i : BitVec 64) = 8#64 * i from rfl, BitVec.mul_comm 8#64 i, bv64_mul8_eq_ofNat]
  exact store_array64 v hi h

@[c0_load] theorem c0_load_array64_mul8_l {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + i * 8) = some xs[i.toNat] := by
  rw [show (i * 8 : BitVec 64) = i * 8#64 from rfl, bv64_mul8_eq_ofNat]
  exact loadVal_array64 hi h

@[c0_store] theorem c0_store_array64_mul8_l {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    storeOk m i64 (a + i * 8) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + i * 8) v) := by
  rw [show (i * 8 : BitVec 64) = i * 8#64 from rfl, bv64_mul8_eq_ofNat]
  exact store_array64 v hi h

@[c0_load] theorem c0_load_array64_sub1_mul8 {a n : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hpos : 0 < n.toNat) (hle : n.toNat ≤ xs.length) :
    loadVal m i64 (a + (n - 1) * 8) = some (xs[n.toNat - 1]'(by omega)) := by
  have hsub : (n - 1#64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hpos)]; rfl
  rw [show ((n - 1) * 8 : BitVec 64) = (n - 1#64) * 8#64 from rfl, bv64_mul8_eq_ofNat, hsub]
  exact loadVal_array64 (by omega) h

@[c0_store] theorem c0_store_array64_sub1_mul8 {a n : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hpos : 0 < n.toNat) (hle : n.toNat ≤ xs.length) :
    storeOk m i64 (a + (n - 1) * 8) ∧
      (array64 a (xs.set (n.toNat - 1) v) ⋆ R)
        (storeMem m i64 (a + (n - 1) * 8) v) := by
  have hsub : (n - 1#64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hpos)]; rfl
  rw [show ((n - 1) * 8 : BitVec 64) = (n - 1#64) * 8#64 from rfl, bv64_mul8_eq_ofNat, hsub]
  exact store_array64 v (by omega) h

@[c0_load] theorem c0_load_array64_off_shl3 {a off k : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hi : off.toNat + k.toNat < xs.length) :
    loadVal m i64 (a + ((off + k) <<< 3)) = some (xs[off.toNat + k.toNat]'hi) := by
  rw [show ((off + k) <<< 3) = (off + k) <<< 3#64 from rfl, bv64_add_shl3_eq]
  exact loadVal_array64 hi h

@[c0_store] theorem c0_store_array64_off_shl3 {a off k : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hi : off.toNat + k.toNat < xs.length) :
    storeOk m i64 (a + ((off + k) <<< 3)) ∧
      (array64 a (xs.set (off.toNat + k.toNat) v) ⋆ R)
        (storeMem m i64 (a + ((off + k) <<< 3)) v) := by
  rw [show ((off + k) <<< 3) = (off + k) <<< 3#64 from rfl, bv64_add_shl3_eq]
  exact store_array64 v hi h

@[c0_load] theorem c0_load_array64_off_mul8 {a off k : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hi : off.toNat + k.toNat < xs.length) :
    loadVal m i64 (a + 8 * (off + k)) = some (xs[off.toNat + k.toNat]'hi) := by
  rw [show (8 * (off + k) : BitVec 64) = 8#64 * (off + k) from rfl,
    BitVec.mul_comm 8#64 (off + k), bv64_add_mul8_eq]
  exact loadVal_array64 hi h

@[c0_store] theorem c0_store_array64_off_mul8 {a off k : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hi : off.toNat + k.toNat < xs.length) :
    storeOk m i64 (a + 8 * (off + k)) ∧
      (array64 a (xs.set (off.toNat + k.toNat) v) ⋆ R)
        (storeMem m i64 (a + 8 * (off + k)) v) := by
  rw [show (8 * (off + k) : BitVec 64) = 8#64 * (off + k) from rfl,
    BitVec.mul_comm 8#64 (off + k), bv64_add_mul8_eq]
  exact store_array64 v hi h

@[c0_load] theorem c0_load_array64_sub1_shl3 {a n : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hpos : 0 < n.toNat) (hle : n.toNat ≤ xs.length) :
    loadVal m i64 (a + ((n - 1) <<< 3)) = some (xs[n.toNat - 1]'(by omega)) := by
  have hsub : (n - 1#64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hpos)]
    rfl
  rw [show ((n - 1) <<< 3) = (n - 1#64) <<< 3#64 from rfl, bv64_shl3_eq_ofNat, hsub]
  exact loadVal_array64 (by omega) h

@[c0_store] theorem c0_store_array64_sub1_shl3 {a n : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 a xs ⋆ R) m)
    (hpos : 0 < n.toNat) (hle : n.toNat ≤ xs.length) :
    storeOk m i64 (a + ((n - 1) <<< 3)) ∧
      (array64 a (xs.set (n.toNat - 1) v) ⋆ R)
        (storeMem m i64 (a + ((n - 1) <<< 3)) v) := by
  have hsub : (n - 1#64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hpos)]
    rfl
  rw [show ((n - 1) <<< 3) = (n - 1#64) <<< 3#64 from rfl, bv64_shl3_eq_ofNat, hsub]
  exact store_array64 v (by omega) h

@[c0_load] theorem c0_load_array64_obj2_imm {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 16#64) xs ⋆ R) m) (h0 : 0 < xs.length) :
    loadVal m i64 (a + 16) = some xs[0] := by
  simpa using loadVal_array64 (i := 0) h0 h

@[c0_store] theorem c0_store_array64_obj2_imm {a : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 16#64) xs ⋆ R) m)
    (h0 : 0 < xs.length) :
    storeOk m i64 (a + 16) ∧
      (array64 (a + 16#64) (xs.set 0 v) ⋆ R) (storeMem m i64 (a + 16) v) := by
  simpa using store_array64 (i := 0) v h0 h

@[c0_load] theorem c0_load_array64_obj2_shl3 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 16#64) xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    loadVal m i64 (a + ((2 + i) <<< 3)) = some xs[i.toNat] := by
  have heq : a + ((2 + i) <<< 3) = (a + 16#64) + BitVec.ofNat 64 (8 * i.toNat) := by
    rw [show ((2 + i) <<< 3) = (2#64 + i) <<< 3#64 from rfl, bv64_add_shl3_eq, ptr_add_nat_bn]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mul_add]
  rw [heq]
  exact loadVal_array64 hi h

@[c0_store] theorem c0_store_array64_obj2_shl3 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 16#64) xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    storeOk m i64 (a + ((2 + i) <<< 3)) ∧
      (array64 (a + 16#64) (xs.set i.toNat v) ⋆ R)
        (storeMem m i64 (a + ((2 + i) <<< 3)) v) := by
  have heq : a + ((2 + i) <<< 3) = (a + 16#64) + BitVec.ofNat 64 (8 * i.toNat) := by
    rw [show ((2 + i) <<< 3) = (2#64 + i) <<< 3#64 from rfl, bv64_add_shl3_eq, ptr_add_nat_bn]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mul_add]
  rw [heq]
  exact store_array64 v hi h

@[c0_store] theorem c0_store_array64_obj2_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 16#64) xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    storeOk m i64 (a + (2 + i) * 8) ∧
      (array64 (a + 16#64) (xs.set i.toNat v) ⋆ R)
        (storeMem m i64 (a + (2 + i) * 8) v) := by
  rw [show ((2 + i) * 8 : BitVec 64) = (2 + i) <<< 3 from (bv64_shl3_eq_mul8 (2 + i)).symm]
  exact c0_store_array64_obj2_shl3 v h hi

@[c0_store] theorem c0_store_array64_obj2_shl3_comm {a i : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 (a + 16#64) xs ⋆ R) m)
    (hi : i.toNat < xs.length) :
    storeOk m i64 (a + ((i + 2) <<< 3)) ∧
      (array64 (a + 16#64) (xs.set i.toNat v) ⋆ R)
        (storeMem m i64 (a + ((i + 2) <<< 3)) v) := by
  rw [BitVec.add_comm i 2]
  exact c0_store_array64_obj2_shl3 v h hi

/-! ## 3. `rtR1Env` Specializations of Wave-2 `BigNum` Limb Leaf Proofs -/

theorem rt_scratch_wp :
    ∀ xs m Q X, rtScratchSpec xs m Q X → Func.wp rtR1Env rt_scratch.body xs m Q X :=
  Runtime.Proofs.BigNum.rt_scratch_wp rtR1Env

theorem rt_scratch_cap_wp :
    ∀ xs m Q X, rtScratchCapSpec xs m Q X → Func.wp rtR1Env rt_scratch_cap.body xs m Q X :=
  Runtime.Proofs.BigNum.rt_scratch_cap_wp rtR1Env

theorem lcnf_nat_alloc_wp :
    ∀ xs m Q X, lcnfNatAllocSpec xs m Q X → Func.wp rtR1Env lcnf_nat_alloc.body xs m Q X :=
  Runtime.Proofs.BigNum.lcnf_nat_alloc_wp rtR1Env
    (Runtime.Spec.BigNum.has_lcnf_alloc rtR1Env_sat_extern)

theorem bn_require_scratch_wp :
    ∀ xs m Q X, bnRequireScratchSpec xs m Q X →
      Func.wp rtR1Env bn_require_scratch.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_require_scratch_wp rtR1Env

theorem bn_dec_nat_wp :
    ∀ xs m Q X, bnDecNatSpec xs m Q X → Func.wp rtR1Env bn_dec_nat.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_dec_nat_wp rtR1Env
    (Runtime.Spec.BigNum.has_lcnf_dec_ref_cold rtR1Env_sat_extern)

theorem bn_copy_wp :
    ∀ xs m Q X, bnCopySpec xs m Q X → Func.wp rtR1Env bn_copy.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_copy_wp rtR1Env

theorem bn_zero_wp :
    ∀ xs m Q X, bnZeroSpec xs m Q X → Func.wp rtR1Env bn_zero.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_zero_wp rtR1Env

theorem bn_trim_wp :
    ∀ xs m Q X, bnTrimSpec xs m Q X → Func.wp rtR1Env bn_trim.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_trim_wp rtR1Env

theorem bn_nat_len_wp :
    ∀ xs m Q X, bnNatLenSpec xs m Q X → Func.wp rtR1Env bn_nat_len.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_nat_len_wp rtR1Env

theorem bn_int_len_wp :
    ∀ xs m Q X, bnIntLenSpec xs m Q X → Func.wp rtR1Env bn_int_len.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_int_len_wp rtR1Env

theorem bn_load_nat_wp :
    ∀ xs m Q X, bnLoadNatSpec xs m Q X → Func.wp rtR1Env bn_load_nat.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_load_nat_wp rtR1Env (Runtime.Spec.BigNum.has_bn_copy rtR1Env_sat)

theorem bn_load_int_wp :
    ∀ xs m Q X, bnLoadIntSpec xs m Q X → Func.wp rtR1Env bn_load_int.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_load_int_wp rtR1Env (Runtime.Spec.BigNum.has_bn_copy rtR1Env_sat)

section Specialize
open Runtime.Spec.BigNum (has_bn_trim has_lcnf_nat_alloc has_bn_copy)

theorem bn_nat_from_limbs_wp :
    ∀ xs m Q X, bnNatFromLimbsSpec xs m Q X → Func.wp rtR1Env bn_nat_from_limbs.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_nat_from_limbs_wp rtR1Env (has_bn_trim rtR1Env_sat)
    (has_lcnf_nat_alloc rtR1Env_sat) (has_bn_copy rtR1Env_sat)

theorem bn_int_from_limbs_wp :
    ∀ xs m Q X, bnIntFromLimbsSpec xs m Q X → Func.wp rtR1Env bn_int_from_limbs.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_int_from_limbs_wp rtR1Env (has_bn_trim rtR1Env_sat)
    (has_lcnf_nat_alloc rtR1Env_sat) (has_bn_copy rtR1Env_sat)

end Specialize

theorem bn_cmp_fixed_wp :
    ∀ xs m Q X, bnCmpFixedSpec xs m Q X → Func.wp rtR1Env bn_cmp_fixed.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_cmp_fixed_wp rtR1Env

theorem bn_cmp_wp :
    ∀ xs m Q X, bnCmpSpec xs m Q X → Func.wp rtR1Env bn_cmp.body xs m Q X :=
  Runtime.Proofs.BigNum.bn_cmp_wp rtR1Env
    (Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat)
    (Runtime.Spec.BigNum.has_bn_cmp_fixed rtR1Env_sat)

end LeanQbe.T.LeanLCNF
