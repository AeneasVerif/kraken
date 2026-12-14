/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers

/-!
# Mode 0 WP Proofs: `lia_branch_fast` & `lia_unsat_fast` (`GrindCheckers.Cutsat.ProofsFastBranch`)

Complete FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`) branch-and-bound split and refutation/pop rules, unified onto
`RuleSemantics` (`GrindScalarCoeff.i64`), `FastLayout`, and `fast_zero_and_accum_terms_wp`:
- `lia_branch_fast_wp` (`OP_BRANCH`)
- `lia_unsat_fast_wp` (`OP_UNSAT`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Signed `BitVec 64` Bridge & Zero-Grind `array64` Load/Store Helpers -/

private theorem bv64_mul8_eq (idx : BitVec 64) :
    idx * (8 : BitVec 64) = BitVec.ofNat 64 (8 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm]
private theorem bv64_add_k_mul8_eq (b idx : BitVec 64) (n k : Nat)
    (hn : idx.toNat = n) (hlt : n + k < 2 ^ 64) :
    b + (idx + BitVec.ofNat 64 k) * (8 : BitVec 64) = b + BitVec.ofNat 64 (8 * (n + k)) := by
  rw [bv64_mul8_eq]; congr 2; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hn,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k n) hlt), Nat.mod_eq_of_lt hlt]
private theorem wp_load_u64_addr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m)
    (haddr : a = b + BitVec.ofNat 64 (8 * n)) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs[n]'hn)) m) : wp Γ Q X (.load i64 (.var a) k) m := by
  rw [array64_isArray.split_mul_at b a xs n haddr hn] at hm
  have hcell : (bytes a (Int.toBytes 8 (xs[n]'hn).toInt) ⋆ (array64 b (xs.take n) ⋆
      array64 (b + BitVec.ofNat 64 (8 * n + 8)) (xs.drop (n + 1)) ⋆ R)) m := by
    change (cell64 a (xs[n]'hn) ⋆ _ ⋆ _) m at hm; unfold cell64 at hm; unfold bytes; fperm hm
  exact FC.C0Stepper.wp_load_of Γ Q X i64 (.var a) k m (xs[n]'hn)
    (FC.C0Stepper.loadVal_toBytes_bv_of_bytes hcell FC.C0Stepper.ty_bytes_le_u64_8) hcont
private theorem wp_load_u64_getD {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m)
    (haddr : a = b + BitVec.ofNat 64 (8 * n)) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs.getD n 0#64)) m) : wp Γ Q X (.load i64 (.var a) k) m :=
  wp_load_u64_addr hm haddr hn (by rwa [← getD0_eq_getElem xs n hn])
private theorem wp_load_u64_k {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (o : Nat)
    (hn : idx.toNat = n) (h64 : n + o < 2 ^ 64) (hlt : n + o < xs.length)
    (hcont : wp Γ Q X (k (xs.getD (n + o) 0#64)) m) :
    wp Γ Q X (.load i64 (.var (b + (idx + BitVec.ofNat 64 o) * (8 : BitVec 64))) k) m :=
  wp_load_u64_getD hm (bv64_add_k_mul8_eq b idx n o hn h64) hlt hcont
private theorem wp_store_u64_addr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m)
    (haddr : a = b + BitVec.ofNat 64 (8 * n)) (hn : n < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 b (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var a) k) m := by
  have hsp := array64_isArray.split_mul_at b a xs n haddr hn
  have hsr := array64_isArray.split_replace_mul_at b a xs v.val n haddr hn
  rw [hsp] at hm
  have hcell : (bytes a (Int.toBytes 8 (xs[n]'hn).toInt) ⋆ (array64 b (xs.take n) ⋆
      array64 (b + BitVec.ofNat 64 (8 * n + 8)) (xs.drop (n + 1)) ⋆ R)) m := by
    change (cell64 a (xs[n]'hn) ⋆ _ ⋆ _) m at hm; unfold cell64 at hm; unfold bytes; fperm hm
  refine FC.C0Stepper.wp_store_i64_sep Γ Q X v (.var a) k m
    (Int.toBytes 8 (xs[n]'hn).toInt) _ hcell (Int.toBytes_length 8 _) fun hst => ?_
  apply hcont; rw [hsr]; change (cell64 a v.val ⋆ _ ⋆ _) _
  unfold cell64; unfold bytes at hst; fperm hst
private theorem wp_store_u64_k {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b idx : BitVec 64} {n : Nat} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (o : Nat)
    (hn : idx.toNat = n) (h64 : n + o < 2 ^ 64) (hlt : n + o < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 b (xs.set (n + o) v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var (b + (idx + BitVec.ofNat 64 o) * (8 : BitVec 64))) k) m :=
  wp_store_u64_addr hm (bv64_add_k_mul8_eq b idx n o hn h64) hlt hcont
private theorem getD0_set3_all (xs : List (BitVec 64)) (a : Nat) (v0 v1 v2 : BitVec 64)
    (ha : a + 2 < xs.length) :
    let xs3 := ((xs.set a v0).set (a + 1) v1).set (a + 2) v2
    xs3.length = xs.length ∧ xs3.getD a 0#64 = v0 ∧ xs3.getD (a + 2) 0#64 = v2 := by
  have h0 : a < xs.length := by omega
  have h2 : a + 2 < ((xs.set a v0).set (a + 1) v1).length := by
    rw [List.length_set, List.length_set]; omega
  refine ⟨by rw [List.length_set, List.length_set, List.length_set], ?_, getD0_set_self _ _ _ h2⟩
  rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ h0]
private theorem getD0_set4_all (xs : List (BitVec 64)) (a : Nat) (v0 v1 v2 v3 : BitVec 64)
    (ha : a + 3 < xs.length) :
    let xs4 := (((xs.set a v0).set (a + 1) v1).set (a + 2) v2).set (a + 3) v3
    xs4.length = xs.length ∧ xs4.getD a 0#64 = v0 ∧
      xs4.getD (a + 1) 0#64 = v1 ∧ xs4.getD (a + 3) 0#64 = v3 := by
  have h0 : a < xs.length := by omega
  have h1 : a + 1 < (xs.set a v0).length := by rw [List.length_set]; omega
  have h3 : a + 3 < (((xs.set a v0).set (a + 1) v1).set (a + 2) v2).length := by
    rw [List.length_set, List.length_set, List.length_set]; omega
  refine ⟨by rw [List.length_set, List.length_set, List.length_set, List.length_set],
    ?_, ?_, getD0_set_self _ _ _ h3⟩
  · rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ h0]
  · rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ h1]
private theorem bv64_unsat_pos (c : BitVec 64) (hne0 : c ≠ 0#64) (hmsb : c >>> 63#64 = 0#64) :
    0 < c.toInt := by
  have hneMin : c ≠ 0x8000000000000000#64 := fun h => by subst h; revert hmsb; decide
  rw [(bv64_toSignedInt c hneMin).2]; simp only [hmsb, ne_eq, not_true_eq_false, decide_false,
    ↓reduceIte]; exact signedInt_pos (bv64_pos_of_ne0 hne0)
private theorem bv64_unsat_ne0 (c : BitVec 64) (hneMin : c ≠ 0x8000000000000000#64)
    (hne0 : c ≠ 0#64) : c.toInt ≠ 0 := by
  rw [(bv64_toSignedInt c hneMin).2]; refine signedInt_ne_zero _ ?_
  by_cases h : (c >>> 63#64) ≠ 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hlt := c.isLt; have hp := bv64_pos_of_ne0 hne0
    rw [BitVec.toNat_sub]; change 0 < (2 ^ 64 - c.toNat + 0) % 2 ^ 64; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact bv64_pos_of_ne0 hne0
private theorem bv64_unsat_not_dvd (c d : BitVec 64) (hneMin : c ≠ 0x8000000000000000#64)
    (hmod : (if (c >>> 63#64) ≠ 0#64 then 0#64 - c else c) % d ≠ 0#64) :
    ¬ (Int.ofNat d.toNat ∣ c.toInt) := by
  rw [(bv64_toSignedInt c hneMin).2]
  exact signedInt_not_dvd_of_mod_ne _ fun h0 =>
    hmod (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_umod]; exact h0))

/-! ## 2. `lia_branch_fast` BStack-Push Sub-WP & Main Proof -/

private c0_subexpr! fastBranchPushSub from lia_branch_fast_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]
private theorem lia_branch_fast_push_bstack {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts bstack : BitVec 64} {ms fs0 fsJ bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {mJ : Mem 64} (L : FastLayout)
    {nVarsBv nfBv spBv strBv cVal dstBv offEnd : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = L.nVars)
    (hnfLt : L.nFacts < L.maxFacts) (hspLt : L.sp < L.maxDepth)
    (hnfBv : nfBv = ms.getD 1 0#64) (hspBv : spBv = ms.getD 3 0#64)
    (hstrBv : strBv = ms.getD 5 0#64)
    (hspVal : L.sp = (ms.getD 3 0#64).toNat) (hstrVal : L.stride = (ms.getD 5 0#64).toNat)
    (hdstEq : dstBv.toNat = L.nFacts * L.stride)
    (hfsLen : fsJ.length = fs0.length) (hfs0Len : fs0.length = L.maxFacts * L.stride)
    (hbsLen : bs.length = L.maxDepth * (L.stride + 1))
    (hmJ : (array64 mPtr ms ⋆ array64 facts fsJ ⋆ array64 bstack bs ⋆ R) mJ)
    (hDone : ∀ (ms' bs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → bs'.length = bs.length →
      (array64 mPtr ms' ⋆ array64 facts fsJ ⋆ array64 bstack bs' ⋆ R) m' →
      ms' = ((ms.set 1 (ms.getD 1 0#64 + 1#64)).set 3 (ms.getD 3 0#64 + 1#64)).set 6 offEnd →
      (∀ idx, idx < L.sp →
        decodeFastFrame bs' L.nVars L.stride idx = decodeFastFrame bs L.nVars L.stride idx) →
      bs'.getD (L.sp * (L.stride + 1)) 0#64 = ms.getD 1 0#64 →
      bs'.getD (L.sp * (L.stride + 1) + 1) 0#64 = 0#64 →
      bs'.getD (L.sp * (L.stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 →
      (∀ u, u < L.nVars → bs'.getD (L.sp * (L.stride + 1) + 4 + u) 0#64 =
        0#64 - fsJ.getD (L.nFacts * L.stride + 3 + u) 0#64) →
      Q (1#64, ()) m') :
    wp Γ Q X (fastBranchPushSub mPtr facts bstack nVarsBv nfBv spBv strBv cVal dstBv offEnd)
      mJ := by
  have hnvLe := L.hnvLe; have hstrEq := L.hstrEq
  have hdstBnd : L.nFacts * L.stride + L.stride ≤ fsJ.length :=
    hfsLen ▸ hfs0Len ▸ mul_step_le (k := L.stride) hnfLt
  have hspN : spBv.toNat = L.sp := by rw [hspBv, ← hspVal]
  have hstrN : strBv.toNat = L.stride := by rw [hstrBv, ← hstrVal]
  have ⟨_, hbbaseEq0, hbbaseBnd0, hbbaseLt0⟩ := L.bstack_base_bounds spBv strBv bs.length
    (hspN ▸ hspLt) hstrN hbsLen
  have hbbaseEq : (spBv * (strBv + (1 : BitVec 64))).toNat = L.sp * (L.stride + 1) :=
    hspN ▸ hbbaseEq0
  have hbbaseBnd : L.sp * (L.stride + 1) + (L.stride + 1) ≤ bs.length := hspN ▸ hbbaseBnd0
  have hbbaseLt : L.sp * (L.stride + 1) < 2 ^ 40 := hspN ▸ hbbaseLt0
  have hbbLt3 : L.sp * (L.stride + 1) + 3 < bs.length := by omega
  have hbbLt64 : L.sp * (L.stride + 1) + 3 < 2 ^ 64 := by omega
  have hmB : (array64 bstack bs ⋆ (array64 mPtr ms ⋆ array64 facts fsJ ⋆ R)) mJ := by fperm hmJ
  delta fastBranchPushSub; fsteps_straight
  refine wp_store_u64_addr hmB (by dsimp only; rw [bv64_mul8_eq, hbbaseEq])
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hbbLt3) fun mb1 hmb1 => ?_
  fsteps_straight; refine wp_store_u64_k hmb1 1 hbbaseEq
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hbbLt64)
    (by rw [List.length_set]; omega) fun mb2 hmb2 => ?_
  fsteps_straight; refine wp_store_u64_k hmb2 2 hbbaseEq
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hbbLt64)
    (by rw [List.length_set, List.length_set]; omega) fun mb3 hmb3 => ?_
  fsteps_straight; refine wp_store_u64_k hmb3 3 hbbaseEq hbbLt64
    (by rw [List.length_set, List.length_set, List.length_set]; exact hbbLt3) fun mb4 hmb4 => ?_
  let bs4 := (((bs.set (L.sp * (L.stride + 1)) nfBv).set (L.sp * (L.stride + 1) + 1) 0#64).set
    (L.sp * (L.stride + 1) + 2) 0#64).set (L.sp * (L.stride + 1) + 3) (0#64 - cVal + 1#64)
  have ⟨hbs4Len, hbs4N0, hbs4K, hbs4C⟩ :=
    getD0_set4_all bs (L.sp * (L.stride + 1)) nfBv 0#64 0#64 (0#64 - cVal + 1#64) hbbLt3
  have hbs4N : bs4.getD (L.sp * (L.stride + 1)) 0#64 = ms.getD 1 0#64 := hnfBv ▸ hbs4N0
  have hbs4Pre : ∀ idx, idx < L.sp →
      decodeFastFrame bs4 L.nVars L.stride idx = decodeFastFrame bs L.nVars L.stride idx :=
    fun idx hidx => by
      dsimp only [bs4]
      rw [decodeFastFrame_set_ge _ _ _ L.sp _ _ hstrEq (Nat.le_add_right _ 3) idx hidx,
        decodeFastFrame_set_ge _ _ _ L.sp _ _ hstrEq (Nat.le_add_right _ 2) idx hidx,
        decodeFastFrame_set_ge _ _ _ L.sp _ _ hstrEq (Nat.le_add_right _ 1) idx hidx,
        decodeFastFrame_set_ge _ _ _ L.sp _ _ hstrEq (Nat.le_refl _) idx hidx]
  let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v2, ()⟩ m2 =>
    ∃ bs2 : List (BitVec 64), bs2.length = bs.length ∧
      (array64 bstack bs2 ⋆ (array64 mPtr ms ⋆ array64 facts fsJ ⋆ R)) m2 ∧
      v2.toNat ≤ L.nVars ∧
      (∀ idx, idx < L.sp →
        decodeFastFrame bs2 L.nVars L.stride idx = decodeFastFrame bs L.nVars L.stride idx) ∧
      bs2.getD (L.sp * (L.stride + 1)) 0#64 = ms.getD 1 0#64 ∧
      bs2.getD (L.sp * (L.stride + 1) + 1) 0#64 = 0#64 ∧
      bs2.getD (L.sp * (L.stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 ∧
      ∀ u, u < v2.toNat → bs2.getD (L.sp * (L.stride + 1) + 4 + u) 0#64 =
        0#64 - fsJ.getD (L.nFacts * L.stride + 3 + u) 0#64
  clear hmJ hmB hmb1 hmb2 hmb3
  refine wp_while_record_mem id (fun p => L.nVars - p.1.toNat) I_v2
    (fun J2 hJ2 => hJ2 (0#64, ()) mb4
      ⟨bs4, hbs4Len, hmb4, Nat.zero_le _, hbs4Pre, hbs4N, hbs4K, hbs4C,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro J2 ⟨v2, ⟨⟩⟩ m2 ⟨bs2, hbs2Len, hm2, hv2Le, hB2Pre, hB2n, hB2k, hB2c, hB2neg⟩ h2Rec
  dsimp only [Blocks.get, id_eq]; fguard => hv2Lt0 hv2Ge0
  · have hv2Lt : v2.toNat < L.nVars := hnvEq ▸ hv2Lt0
    have hfsIdxLt : L.nFacts * L.stride + 3 + v2.toNat < fsJ.length := by omega
    have hbsIdxLt : L.sp * (L.stride + 1) + 4 + v2.toNat < bs2.length := by omega
    have hfsA : (dstBv + (3 : BitVec 64) + v2).toNat = L.nFacts * L.stride + 3 + v2.toNat := by
      have hlt : L.nFacts * L.stride < 2 ^ 35 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right L.stride (Nat.le_of_lt hnfLt)) L.maxFacts_stride_lt
      wnf_omega
    have hbsA : (spBv * (strBv + (1 : BitVec 64)) + (4 : BitVec 64) + v2).toNat =
        L.sp * (L.stride + 1) + 4 + v2.toNat := by wnf_omega
    have hv21 : (v2 + 1#64).toNat = v2.toNat + 1 :=
      bv64_add1_toNat v2 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hv2Lt) hnvLe)
        (by decide))
    have hm2F : (array64 facts fsJ ⋆ (array64 bstack bs2 ⋆ array64 mPtr ms ⋆ R)) m2 := by fperm hm2
    fsteps_straight
    refine wp_load_u64_getD hm2F (by dsimp only; rw [bv64_mul8_eq, hfsA]) hfsIdxLt ?_
    fsteps_straight
    refine wp_store_u64_addr hm2 (by dsimp only; rw [bv64_mul8_eq, hbsA]) hbsIdxLt fun m' hm' => ?_
    fsteps_straight
    refine h2Rec (v2 + 1#64, ()) m' (Nat.sub_lt_sub_left hv2Lt (hv21 ▸ Nat.lt_succ_self _))
      ⟨_, (List.length_set ..).trans hbs2Len, hm', hv21 ▸ hv2Lt, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx hidx; rw [Nat.add_assoc (L.sp * (L.stride + 1)) 4 v2.toNat,
        decodeFastFrame_set_ge _ _ _ L.sp _ _ hstrEq (Nat.le_add_right _ _) idx hidx]
      exact hB2Pre idx hidx
    · rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (Nat.le_add_right _ _)))]; exact hB2n
    · rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 1 < 4) _) (Nat.le_add_right _ _)))]; exact hB2k
    · rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 3 < 4) _) (Nat.le_add_right _ _)))]; exact hB2c
    · intro u hu; have hu' : u < v2.toNat + 1 := hv21 ▸ hu
      by_cases heq : u = v2.toNat
      · subst heq; exact getD0_set_self _ _ _ hbsIdxLt
      · rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]
        exact hB2neg u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu') heq)
  · have hv2Eq : v2.toNat = L.nVars := Nat.le_antisymm hv2Le (hnvEq ▸ hv2Ge0)
    have hm2M : (array64 mPtr ms ⋆ (array64 facts fsJ ⋆ array64 bstack bs2 ⋆ R)) m2 := by fperm hm2
    fsteps_straight
    refine wp_store_u64_addr hm2M rfl (hmsLen ▸ (by decide : 1 < 8)) fun mm1 hmm1 => ?_
    fsteps_straight; refine wp_store_u64_addr hmm1 rfl
      (by rw [List.length_set, hmsLen]; exact (by decide : 3 < 8)) fun mm2 hmm2 => ?_
    fsteps_straight; refine wp_store_u64_addr hmm2 rfl
      (by rw [List.length_set, List.length_set, hmsLen]; exact (by decide : 6 < 8))
      fun mm3 hmm3 => ?_
    fsteps_straight; exact hDone _ bs2 mm3
      ((List.length_set ..).trans ((List.length_set ..).trans ((List.length_set ..).trans hmsLen)))
      hbs2Len (by fperm hmm3) (by rw [hnfBv, hspBv]; rfl) hB2Pre hB2n hB2k hB2c (hv2Eq ▸ hB2neg)

/-- WP soundness of `lia_branch_fast`. -/
public theorem lia_branch_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaBranchFastSpec xs m Q X → Func.wp Γ lia_branch_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, _hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hm, hQ⟩
  let L : FastLayout :=
    { nVars := (ms.getD 0 0#64).toNat, nFacts := (ms.getD 1 0#64).toNat
      maxFacts := (ms.getD 2 0#64).toNat, sp := (ms.getD 3 0#64).toNat
      maxDepth := (ms.getD 4 0#64).toNat, stride := (ms.getD 5 0#64).toNat
      hnvLe, hmfLe, hmdLe, hmf1 := hmfPos, hnfLe, hspLe, hstrEq }
  let off0 := (ms.getD 6 0#64).toNat
  have hFail0 : ∀ (fs' bs' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → bs'.length = bs.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 bstack bs' ⋆ R) m' →
      Q (0#64, ()) m' := fun fs' bs' m' hfl hbl hm' =>
    hQ 0#64 ms fs' bs' m' (Or.inl rfl) hmsLen hfl hbl hm' (fun h => absurd h (by decide))
  have hFailInit : Q (0#64, ()) m := hFail0 fs bs m rfl rfl hm
  have hmM : (array64 mPtr ms ⋆ (array64 cert cs ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R)) m :=
    by fperm hm
  have hmC : (array64 cert cs ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R)) m :=
    by fperm hm
  unfold Func.wp lia_branch_fast_body; fsteps_straight
  refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 0 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 1 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 2 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 3 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 4 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 5 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 6 < 8)) ?_
  fguard_ok hFailInit => hnfLt; fguard_ok hFailInit => hspLt; fguard_ok hFailInit => hoff2_0
  have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
  have hoff2 : off0 + 2 ≤ cs.length := by wnf_omega
  have hoff0Lt : off0 < cs.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff2
  have hoff1Lt : off0 + 1 < cs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) off0) hoff2
  fsteps_straight; refine wp_load_u64_addr hmC (by dsimp only; rw [bv64_mul8_eq]) hoff0Lt ?_
  fsteps_straight; refine wp_load_u64_addr hmC
    (bv64_add_k_mul8_eq _ _ _ 1 rfl (by omega)) hoff1Lt ?_
  let cVal := cs[off0]'hoff0Lt; let kVal := cs[off0 + 1]'hoff1Lt
  fguard_ok hFailInit => hcNeMin; fguard_ok hFailInit => hcNeMin1
  fguard_ok hFailInit => hkLe; fguard_ok hFailInit => hoffEnd0
  have hoffEnd : off0 + 2 + 2 * kVal.toNat ≤ cs.length := by
    have hkLe' : kVal.toNat ≤ 0x0fffffff := hkLe
    dsimp only [off0] at hoffLt58 ⊢
    change (ms.getD 6 0#64).toNat + 2 + 2 * kVal.toNat ≤ cs.length
    have hbd : (ms.getD 6 0#64).toNat + 2 + 2 * kVal.toNat < 2 ^ 64 := by omega
    rw [hcwords] at hoffEnd0; dsimp only [kVal] at hbd ⊢; wnf_omega
  have ⟨hdstEq, hdstBnd, hdstLt, _, _, _⟩ :=
    L.fact_base_bounds (ms.getD 1 0#64) (ms.getD 5 0#64) fs.length hnfLt rfl hfsLen
  have hstrL : L.stride = L.nVars + 3 := L.hstrEq
  have hdstLt35 : L.nFacts * L.stride < 2 ^ 35 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right L.stride (Nat.le_of_lt hnfLt)) L.maxFacts_stride_lt
  have hdstLt2 : L.nFacts * L.stride + 2 < fs.length := by dsimp only [L] at hdstBnd hstrL ⊢; omega
  have hdstLt64 : L.nFacts * L.stride + 2 < 2 ^ 64 := by omega
  have hmF : (array64 facts fs ⋆ (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 bstack bs ⋆ R)) m :=
    by fperm hm
  clear hmM hmC; fsteps_straight
  generalize hdstV : ms.getD 1 0#64 * ms.getD 5 0#64 = dstBv at hdstEq ⊢
  refine wp_store_u64_addr hmF (by dsimp only; rw [bv64_mul8_eq, hdstEq])
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hdstLt2) fun m1 hm1 => ?_
  fsteps_straight; refine wp_store_u64_k hm1 1 hdstEq
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hdstLt64)
    (by rw [List.length_set]; omega) fun m2 hm2 => ?_
  fsteps_straight; refine wp_store_u64_k hm2 2 hdstEq hdstLt64
    (by rw [List.length_set, List.length_set]; exact hdstLt2) fun m3 hm3 => ?_
  let fs3 := ((fs.set (L.nFacts * L.stride) 0#64).set (L.nFacts * L.stride + 1) 0#64).set
    (L.nFacts * L.stride + 2) cVal
  have ⟨hfs3Len, hfs3K, hfs3C⟩ := getD0_set3_all fs (L.nFacts * L.stride) 0#64 0#64 cVal hdstLt2
  have hfs3Pre : ∀ idx, idx < L.nFacts →
      decodeFastFact fs3 L.nVars L.stride idx = decodeFastFact fs L.nVars L.stride idx :=
    fun idx hidx => by
      dsimp only [fs3]
      rw [decodeFastFact_set_ge _ _ _ L.nFacts _ _ hstrEq (Nat.le_add_right _ 2) idx hidx,
        decodeFastFact_set_ge _ _ _ L.nFacts _ _ hstrEq (Nat.le_add_right _ 1) idx hidx,
        decodeFastFact_set_ge _ _ _ L.nFacts _ _ hstrEq (Nat.le_refl _) idx hidx]
  fsteps_straight
  refine fast_zero_and_accum_terms_wp (bufPtr := cert) (facts := facts)
    (R := array64 mPtr ms ⋆ array64 bstack bs ⋆ R) (bufWs := cs) (fs0 := fs) (fs3 := fs3)
    (m3 := m3) (idx := L.nFacts) (offStart := off0 + 2) (nvBv := ms.getD 0 0#64) (nTerms := kVal)
    (offInit := ms.getD 6 0#64 + 2#64) (baseBv := dstBv) rfl hnvLe hstrEq hcsLt
    (bv64_add_k_toNat _ 2 (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.le_of_lt hoffLt58) 2) (by decide)) (by decide : 2 ^ 59 < 2 ^ 64)))
    hoffEnd hdstEq hdstBnd hfs3Len hfs3Pre (by fperm hm3)
    (fun fs' m' hfl hm' => hFail0 fs' bs m' hfl rfl (by fperm hm')) ?_
  intro offEnd _tEnd fsJ mJ hfsJLen hmJ hoffEndEq hJPre hJk _hJd hJc hJNe _ _
  rw [hfs3K] at hJk; rw [hfs3C] at hJc
  refine lia_branch_fast_push_bstack L (R := array64 cert cs ⋆ R) (ms := ms) (fs0 := fs)
    (fsJ := fsJ) (bs := bs) (nVarsBv := ms.getD 0 0#64) (nfBv := ms.getD 1 0#64)
    (spBv := ms.getD 3 0#64) (strBv := ms.getD 5 0#64) (cVal := cVal) (dstBv := dstBv)
    (offEnd := offEnd) hmsLen rfl hnfLt hspLt rfl rfl rfl rfl rfl hdstEq
    hfsJLen hfsLen hbsLen (by fperm hmJ) ?_
  intro mp3 bs2 mm3 hmp3Len hbs2Len hmm3 hmp3Eq hB2Pre hB2n hB2k hB2c hB2neg
  refine hQ 1#64 mp3 fsJ bs2 mm3 (Or.inr rfl) hmp3Len hfsJLen hbs2Len (by fperm hmm3) fun _ => ?_
  have hCfg : FastMetaSameCfg ms mp3 := by
    rw [hmp3Eq]; refine ⟨hmp3Eq ▸ hmp3Len, ?_, ?_, ?_, ?_⟩ <;>
      rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
        getD0_set_ne _ _ _ _ (by decide)]
  have hmp1 : (mp3.getD 1 0#64).toNat = L.nFacts + 1 := by
    rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
      getD0_set_self _ _ _ (hmsLen ▸ (by decide : 1 < 8))]
    exact bv64_add1_toNat (ms.getD 1 0#64)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hnfLt) hmfLe) (by decide))
  have hmp3s : (mp3.getD 3 0#64).toNat = L.sp + 1 := by
    rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide),
      getD0_set_self _ _ _ (by rw [List.length_set, hmsLen]; decide)]
    exact bv64_add1_toNat (ms.getD 3 0#64)
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hspLt) hmdLe) (by decide))
  have hmp6 : (mp3.getD 6 0#64).toNat = offEnd.toNat := by
    rw [hmp3Eq, getD0_set_self _ _ _ (by rw [List.length_set, List.length_set, hmsLen]; decide)]
  refine ⟨hCfg, hmp1, hnfLt, hmp3s, hspLt,
    by rw [hmp6, hoffEndEq]; exact Nat.le_trans (Nat.le_add_right off0 2) (Nat.le_add_right _ _),
    by rw [hmp6, hoffEndEq]; exact hoffEnd,
    L.coeff.bstackLtMax_push bs bs2 L.nFacts L.sp hnfLt hB2Pre
      (by dsimp only [FastLayout.coeff, GrindScalarCoeff.i64]; rw [hB2n]), ?_⟩
  intro ctx hInv
  rw [GrindScalarCoeff.fastSemInv_iff] at hInv ⊢
  rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1, hmp3s]
  refine L.coeff.branch_rule_sem ctx fs fsJ bs bs2 L.nFacts L.sp hnfLt hspLt hJPre hB2Pre
    (fun _ _ => trivial) (fun _ _ => trivial)
    (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact; dsimp only; rw [hJk]; rfl)
    (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame; dsimp only; rw [hB2n])
    (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame; dsimp only; rw [hB2k]; rfl)
    (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame decodeFastFact
        dsimp only; rw [hB2c, hJc]; exact bv64_neg_add_one_toInt cVal hcNeMin hcNeMin1)
    (by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame
        simp only [List.length_map, List.length_range])
    (fun u hu => by
      have hu' : u < L.nVars := hu
      unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFrame decodeFastFact; dsimp only
      fsimp [coeffRangeSimp, hu']
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hB2neg u hu']
      exact bv64_neg_toInt _ (hJNe u hu'))
    hInv

/-! ## 3. `lia_unsat_fast` Pop Sub-WP & Main Proof -/

private c0_subexpr! fastUnsatPopSub from lia_unsat_fast_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]
private theorem lia_unsat_fast_pop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts bstack : BitVec 64} {ms mp1 fs bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} (L : FastLayout) {idN : Nat} {spBv strBv : BitVec 64}
    (hmp1Len : mp1.length = 8) (hspPos : 0 < L.sp) (hidLt : idN < L.nFacts)
    (hspBv : spBv = ms.getD 3 0#64) (hspVal : L.sp = (ms.getD 3 0#64).toNat)
    (hstrBv : strBv = ms.getD 5 0#64) (hstrVal : L.stride = (ms.getD 5 0#64).toNat)
    (hfsLen : fs.length = L.maxFacts * L.stride)
    (hbsLen : bs.length = L.maxDepth * (L.stride + 1))
    (hBsBnd : L.coeff.BStackLtMax bs L.sp)
    (hContra : ∀ ctx, ¬ (L.coeff.decodeFact fs idN).holds ctx)
    (hm1 : (array64 mPtr mp1 ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R) m1)
    (hDone : ∀ (savedNBv : BitVec 64) (mp3 fsC : List (BitVec 64)) (m3 : Mem 64),
      savedNBv.toNat < L.maxFacts → mp3.length = 8 → fsC.length = fs.length →
      (array64 mPtr mp3 ⋆ array64 facts fsC ⋆ array64 bstack bs ⋆ R) m3 →
      mp3 = (mp1.set 1 (savedNBv + 1#64)).set 3 (spBv - 1#64) →
      (∀ ctx, L.coeff.SemInv ctx fs L.nFacts bs L.sp →
        L.coeff.SemInv ctx fsC (savedNBv.toNat + 1) bs (L.sp - 1)) →
      Q (1#64, ()) m3) :
    wp Γ Q X (fastUnsatPopSub mPtr facts bstack spBv strBv) m1 := by
  have hspLe := L.hspLe; have hnvLe := L.hnvLe; have hstrEq := L.hstrEq
  have hspN : spBv.toNat = L.sp := by rw [hspBv, ← hspVal]
  have hstrN : strBv.toNat = L.stride := by rw [hstrBv, ← hstrVal]
  have hnspEq : (spBv - (1 : BitVec 64)).toNat = L.sp - 1 := by
    rw [show spBv - (1 : BitVec 64) = spBv - 1#64 from rfl,
      bv64_sub1_toNat (hspN.symm ▸ hspPos), hspN]
  have ⟨_, hbbEq0, hbbBnd0, hbbLt0⟩ := L.bstack_base_bounds (spBv - (1 : BitVec 64)) strBv bs.length
    (hnspEq.symm ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hspPos (by decide)) hspLe) hstrN hbsLen
  have hbbEq : ((spBv - (1 : BitVec 64)) * (strBv + (1 : BitVec 64))).toNat =
      (L.sp - 1) * (L.stride + 1) := hnspEq ▸ hbbEq0
  have hbbBnd : (L.sp - 1) * (L.stride + 1) + (L.stride + 1) ≤ bs.length := hnspEq ▸ hbbBnd0
  have hbbLt : (L.sp - 1) * (L.stride + 1) < 2 ^ 40 := hnspEq ▸ hbbLt0
  have hbb0Lt : (L.sp - 1) * (L.stride + 1) < bs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos L.stride)) hbbBnd
  have hm1B : (array64 bstack bs ⋆ (array64 mPtr mp1 ⋆ array64 facts fs ⋆ R)) m1 := by fperm hm1
  delta fastUnsatPopSub; fsteps_straight
  refine wp_load_u64_getD hm1B (by dsimp only; rw [bv64_mul8_eq, hbbEq]) hbb0Lt ?_
  let savedNBv := bs.getD ((L.sp - 1) * (L.stride + 1)) 0#64
  have hsnLt : savedNBv.toNat < L.maxFacts := hBsBnd (L.sp - 1) (Nat.sub_lt hspPos (by decide))
  have ⟨hdstEq, hdstBnd, hdstLt, _, _, _⟩ :=
    L.fact_base_bounds savedNBv strBv fs.length hsnLt hstrN hfsLen
  fsteps_straight
  generalize hdstV : savedNBv * strBv = dstBv at hdstEq ⊢
  let I_c : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨j, ()⟩ mC =>
    ∃ fsC : List (BitVec 64), fsC.length = fs.length ∧
      (array64 facts fsC ⋆ (array64 mPtr mp1 ⋆ array64 bstack bs ⋆ R)) mC ∧
      j.toNat ≤ L.stride ∧
      (∀ idx, idx < savedNBv.toNat →
        decodeFastFact fsC L.nVars L.stride idx = decodeFastFact fs L.nVars L.stride idx) ∧
      ∀ k, k < j.toNat →
        fsC.getD (savedNBv.toNat * L.stride + k) 0#64 =
          bs.getD ((L.sp - 1) * (L.stride + 1) + 1 + k) 0#64
  have hm1F : (array64 facts fs ⋆ (array64 mPtr mp1 ⋆ array64 bstack bs ⋆ R)) m1 := by fperm hm1
  clear hm1 hm1B
  refine wp_while_record_mem id (fun p => L.stride - p.1.toNat) I_c
    (fun Jc hJc => hJc (0#64, ()) m1
      ⟨fs, rfl, hm1F, Nat.zero_le _, fun _ _ => rfl,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩) ?_
  rintro Jc ⟨j, ⟨⟩⟩ mC ⟨fsC, hfsCLen, hmC, hjLe, hCPre, hCCopy⟩ hCRec
  dsimp only [Blocks.get, id_eq]; fguard => hjLt0 hjGe0
  · have hjLt : j.toNat < L.stride := hstrN ▸ hjLt0
    have hsrcLt : (L.sp - 1) * (L.stride + 1) + 1 + j.toNat < bs.length := by omega
    have hdstIdxLt : savedNBv.toNat * L.stride + j.toNat < fsC.length := by omega
    have hbsA : ((spBv - (1 : BitVec 64)) * (strBv + (1 : BitVec 64)) + (1 : BitVec 64) + j).toNat =
        (L.sp - 1) * (L.stride + 1) + 1 + j.toNat := by wnf_omega
    have hfsA : (dstBv + j).toNat = savedNBv.toNat * L.stride + j.toNat := by wnf_omega
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
    have hmCB : (array64 bstack bs ⋆ (array64 facts fsC ⋆ array64 mPtr mp1 ⋆ R)) mC := by fperm hmC
    fsteps_straight
    refine wp_load_u64_getD hmCB (by dsimp only; rw [bv64_mul8_eq, hbsA]) hsrcLt ?_
    fsteps_straight
    refine wp_store_u64_addr hmC (by dsimp only; rw [bv64_mul8_eq, hfsA]) hdstIdxLt fun m' hm' => ?_
    fsteps_straight
    refine hCRec (j + 1#64, ()) m' (Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _))
      ⟨_, (List.length_set ..).trans hfsCLen, hm', hj1 ▸ hjLt, ?_, ?_⟩
    · intro idx hidx
      rw [decodeFastFact_set_ge _ _ _ savedNBv.toNat _ _ hstrEq (Nat.le_add_right _ _) idx hidx]
      exact hCPre idx hidx
    · intro k hk; have hk' : k < j.toNat + 1 := hj1 ▸ hk
      by_cases heq : k = j.toNat
      · subst heq; exact getD0_set_self _ _ _ hdstIdxLt
      · rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]
        exact hCCopy k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk') heq)
  · have hjEq : j.toNat = L.stride := Nat.le_antisymm hjLe (hstrN ▸ hjGe0)
    have hmCM : (array64 mPtr mp1 ⋆ (array64 facts fsC ⋆ array64 bstack bs ⋆ R)) mC := by fperm hmC
    fsteps_straight
    refine wp_store_u64_addr hmCM rfl (hmp1Len ▸ (by decide : 1 < 8)) fun mm2 hmm2 => ?_
    fsteps_straight; refine wp_store_u64_addr hmm2 rfl
      (by rw [List.length_set, hmp1Len]; exact (by decide : 3 < 8)) fun mm3 hmm3 => ?_
    fsteps_straight; refine hDone savedNBv _ fsC mm3 hsnLt
      ((List.length_set ..).trans ((List.length_set ..).trans hmp1Len)) hfsCLen (by fperm hmm3) rfl
      fun ctx hInv => ?_
    refine L.coeff.unsat_pop_sem ctx fs fsC bs L.nFacts L.sp idN savedNBv.toNat hspPos hspLe hidLt
      L.hnfLe hsnLt rfl (hContra ctx) hCPre ?_ (fun _ _ => trivial) hInv
    unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact decodeFastFrame; dsimp only
    have h0 := hCCopy 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hCCopy 1 (by omega), hCCopy 2 (by omega)]; congr 1
    refine List.map_congr_left fun u hu => ?_
    have huN : u < L.nVars := List.mem_range.mp hu
    exact congrArg BitVec.toInt (by
      rw [Nat.add_assoc (savedNBv.toNat * L.stride) 3 u,
        show (L.sp - 1) * (L.stride + 1) + 4 + u = (L.sp - 1) * (L.stride + 1) + 1 + (3 + u) by
          omega]
      exact hCCopy (3 + u) (hjEq ▸ by omega))

/-- WP soundness of `lia_unsat_fast`. -/
public theorem lia_unsat_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaUnsatFastSpec xs m Q X → Func.wp Γ lia_unsat_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, _hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hBsBnd, hm, hQ⟩
  let L : FastLayout :=
    { nVars := (ms.getD 0 0#64).toNat, nFacts := (ms.getD 1 0#64).toNat
      maxFacts := (ms.getD 2 0#64).toNat, sp := (ms.getD 3 0#64).toNat
      maxDepth := (ms.getD 4 0#64).toNat, stride := (ms.getD 5 0#64).toNat
      hnvLe, hmfLe, hmdLe, hmf1 := hmfPos, hnfLe, hspLe, hstrEq }
  let off0 := (ms.getD 6 0#64).toNat
  have hFail0 : ∀ (ms' fs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ R) m' →
      Q (0#64, ()) m' := fun ms' fs' m' hml hfl hm' =>
    hQ 0#64 ms' fs' m' (Or.inl rfl) hml hfl hm'
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hFailInit : Q (0#64, ()) m := hFail0 ms fs m hmsLen rfl hm
  have hmM : (array64 mPtr ms ⋆ (array64 cert cs ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R)) m :=
    by fperm hm
  have hmC : (array64 cert cs ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R)) m :=
    by fperm hm
  have hmF : (array64 facts fs ⋆ (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 bstack bs ⋆ R)) m :=
    by fperm hm
  unfold Func.wp lia_unsat_fast_body; fsteps_straight
  refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 0 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 1 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 3 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 5 < 8)) ?_
  fsteps_straight; refine wp_load_u64_getD hmM rfl (hmsLen ▸ (by decide : 6 < 8)) ?_
  fguard_ok hFailInit => hoff1_0
  have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
  have hoff1 : off0 + 1 ≤ cs.length := by wnf_omega
  have hoff0Lt : off0 < cs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff1
  fsteps_straight
  refine wp_load_u64_addr hmC (by dsimp only; rw [bv64_mul8_eq]) hoff0Lt ?_
  let idBv := cs[off0]'hoff0Lt
  fguard_ok hFailInit => hidLt
  have ⟨hbaseEq, hbaseBnd, hbaseLt, _, _, _⟩ :=
    L.fact_base_bounds idBv (ms.getD 5 0#64) fs.length (Nat.lt_of_lt_of_le hidLt hnfLe) rfl hfsLen
  have hstrL : L.stride = L.nVars + 3 := L.hstrEq
  have hbaseLt2 : idBv.toNat * L.stride + 2 < fs.length := by omega
  have hbaseLt64 : idBv.toNat * L.stride + 2 < 2 ^ 64 := by omega
  fsteps_straight
  generalize hbaseV : idBv * ms.getD 5 0#64 = baseBv at hbaseEq ⊢
  refine wp_load_u64_getD hmF (by dsimp only; rw [bv64_mul8_eq, hbaseEq])
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hbaseLt2) ?_
  fsteps_straight; refine wp_load_u64_k hmF 1 hbaseEq
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hbaseLt64)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hbaseLt2) ?_
  fsteps_straight; refine wp_load_u64_k hmF 2 hbaseEq hbaseLt64 hbaseLt2 ?_
  let kind := fs.getD (idBv.toNat * L.stride) 0#64
  let div := fs.getD (idBv.toNat * L.stride + 1) 0#64
  let cVal := fs.getD (idBv.toNat * L.stride + 2) 0#64
  fguard_ok hFailInit => hcNeMin
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
    mV = m ∧ v.toNat ≤ L.nVars ∧
    ∀ u, u < v.toNat → fs.getD (idBv.toNat * L.stride + 3 + u) 0#64 = 0#64
  refine wp_while_record_mem id (fun p => L.nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m
      ⟨rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨hmV, hvLe, hVZero⟩ hVRec; subst mV; dsimp only [Blocks.get, id_eq]
  fguard => hvLt hvGe
  · have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
      bv64_add1_toNat v (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hvLt) hnvLe)
        (by decide))
    have hfvLt : idBv.toNat * L.stride + 3 + v.toNat < fs.length := by
      dsimp only [L] at hbaseBnd hstrL hvLt ⊢; omega
    have hfvA : (baseBv + (3 : BitVec 64) + v).toNat = idBv.toNat * L.stride + 3 + v.toNat := by
      have hnvL : L.nVars ≤ 65536 := L.hnvLe
      have hbaseLt35 : idBv.toNat * L.stride < 2 ^ 35 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right L.stride
          (Nat.le_of_lt (Nat.lt_of_lt_of_le hidLt hnfLe))) L.maxFacts_stride_lt
      wnf_omega
    fsteps_straight
    refine wp_load_u64_getD hmF (by dsimp only; rw [bv64_mul8_eq, hfvA]) hfvLt ?_
    fguard_ok hFailInit => h0
    fsteps_straight
    refine hVRec (v + 1#64, ()) m (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
      ⟨rfl, hv1 ▸ hvLt, fun u hu => ?_⟩
    have hu' : u < v.toNat + 1 := hv1 ▸ hu
    by_cases heq : u = v.toNat
    · subst heq; exact h0
    · exact hVZero u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu') heq)
  · have hvEq : v.toNat = L.nVars := Nat.le_antisymm hvLe hvGe
    have hZeroD : ∀ u, u < L.coeff.nVars →
        (L.coeff.decodeFact fs idBv.toNat).coeffs.getD u 0 = 0 := fun u hu => by
      have hu' : u < L.nVars := hu
      unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact; dsimp only
      fsimp [coeffRangeSimp, hu']
      rw [← List.getD_eq_getElem?_getD, hVZero u (hvEq ▸ hu')]; rfl
    refine gc_wp_join_tup _ _ (fun _ mJ => mJ = m ∧
      ∀ ctx, ¬ (L.coeff.decodeFact fs idBv.toNat).holds ctx) ?_ ?_
    · rintro ⟨⟩ mJ ⟨hmJ, hContra⟩; subst hmJ
      fsteps_straight
      refine wp_store_u64_addr hmM rfl (hmsLen ▸ (by decide : 6 < 8)) fun m1 hm1 => ?_
      let mp1 := ms.set 6 (ms.getD 6 0#64 + 1#64)
      have hmp1Len : mp1.length = 8 := (List.length_set ..).trans hmsLen
      fguard => hspEq0 hspNe0
      · fsteps_straight
        have hsp0 : L.sp = 0 := by dsimp only [L]; rw [hspEq0]; rfl
        refine hQ 2#64 mp1 fs m1 (Or.inr (Or.inr rfl)) hmp1Len rfl (by fperm hm1)
          (fun h => absurd h (by decide)) fun _ ctx hInv => ?_
        rw [GrindScalarCoeff.fastSemInv_iff] at hInv
        exact L.coeff.unsat_root_sem ctx fs bs L.nFacts idBv.toNat hidLt hnfLe
          (hContra ctx) (hsp0 ▸ hInv)
      · have hspPos : 0 < L.sp := bv64_pos_of_ne0 hspNe0
        fsteps_straight
        refine lia_unsat_fast_pop L (mPtr := mPtr) (facts := facts) (bstack := bstack)
          (R := array64 cert cs ⋆ R) (ms := ms) (mp1 := mp1) (m1 := m1)
          (spBv := ms.getD 3 0#64) (strBv := ms.getD 5 0#64) hmp1Len hspPos hidLt rfl rfl rfl rfl
          hfsLen hbsLen hBsBnd hContra (by fperm hm1) ?_
        intro savedNBv mp3 fsC m3 hsnLt hmp3Len hfsCLen hm3 hmp3Eq hPopSem
        refine hQ 1#64 mp3 fsC m3 (Or.inr (Or.inl rfl)) hmp3Len hfsCLen (by fperm hm3)
          (fun _ => ?_) (fun h => absurd h (by decide))
        have hCfg : FastMetaSameCfg ms mp3 := by
          rw [hmp3Eq]; refine ⟨hmp3Eq ▸ hmp3Len, ?_, ?_, ?_, ?_⟩ <;>
            rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
              getD0_set_ne _ _ _ _ (by decide)]
        have hmp1' : (mp3.getD 1 0#64).toNat = savedNBv.toNat + 1 := by
          rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide),
            getD0_set_self _ _ _ (hmp1Len ▸ (by decide : 1 < 8))]
          exact bv64_add1_toNat savedNBv
            (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hsnLt) hmfLe) (by decide))
        have hmp3' : (mp3.getD 3 0#64).toNat = L.sp - 1 := by
          rw [hmp3Eq, getD0_set_self _ _ _ (by rw [List.length_set, hmp1Len]; decide)]
          exact bv64_sub1_toNat hspPos
        have hmp6' : (mp3.getD 6 0#64).toNat = off0 + 1 := by
          rw [hmp3Eq, getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
            getD0_set_self _ _ _ (hmsLen ▸ (by decide : 6 < 8))]
          exact bv64_add1_toNat (ms.getD 6 0#64) (Nat.lt_trans (Nat.lt_of_le_of_lt
            (Nat.add_le_add_right (Nat.le_of_lt hoffLt58) 1) (by decide))
            (by decide : 2 ^ 59 < 2 ^ 64))
        refine ⟨hCfg, hmp1'.symm ▸ Nat.succ_le_of_lt hsnLt, hmp3'.symm ▸ Nat.sub_add_cancel hspPos,
          hmp6'.symm ▸ Nat.le_succ _, hmp6'.symm ▸ hoff1, fun ctx hInv => ?_⟩
        rw [GrindScalarCoeff.fastSemInv_iff] at hInv ⊢
        rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1', hmp3']
        exact hPopSem ctx hInv
    · intro Jend hJend
      fguard => hk0 _
      · fguard_ok hFailInit => hcNe0; fguard_ok hFailInit => hcMsb; fsteps_straight
        exact hJend () m ⟨rfl, L.coeff.unsat_fact_contra fs idBv.toNat hZeroD
          (Or.inl ⟨by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact
                      dsimp only; rw [hk0]; rfl, bv64_unsat_pos cVal hcNe0 hcMsb⟩)⟩
      · refine gc_wp_join_tup _ _ (fun _ mJ => mJ = m ∧
          ∀ ctx, ¬ (L.coeff.decodeFact fs idBv.toNat).holds ctx)
          (fun _ mJ ⟨hmJ, hC⟩ => hmJ ▸ hJend () m ⟨rfl, hC⟩) ?_
        intro Jend1 hJend1; fguard => hk1 _
        · fguard_ok hFailInit => hcNe0; fsteps_straight
          exact hJend1 () m ⟨rfl, L.coeff.unsat_fact_contra fs idBv.toNat hZeroD
            (Or.inr (Or.inl ⟨by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact
                                dsimp only; rw [hk1]; rfl,
              bv64_unsat_ne0 cVal hcNeMin hcNe0⟩))⟩
        · fguard => hk2 _
          · fguard_ok hFailInit => hdNe0; have hdPos := bv64_pos_of_ne0 hdNe0
            refine gc_wp_join_tup _ _ (fun ⟨cm, ()⟩ m1 => m1 = m ∧
              cm = if (cVal >>> 63#64) ≠ 0#64 then 0#64 - cVal else cVal) ?_ ?_
            · rintro ⟨cm, ⟨⟩⟩ m1 ⟨hm1, hcm⟩; subst m1
              fguard_ok hFailInit => hremNe; rw [hcm] at hremNe; fsteps_straight
              exact hJend1 () m ⟨rfl, L.coeff.unsat_fact_contra fs idBv.toNat hZeroD
                (Or.inr (Or.inr ⟨by unfold FastLayout.coeff GrindScalarCoeff.i64 decodeFastFact
                                    dsimp only; rw [hk2]; rfl,
                  Int.ofNat_lt.mpr hdPos, bv64_unsat_not_dvd cVal div hcNeMin hremNe⟩))⟩
            · intro Jcm hJcm; fguard => hne heq
              · fsteps_straight
                exact hJcm (0#64 - cVal, ()) m ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩
              · fsteps_straight
                exact hJcm (cVal, ()) m ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩
          · fsteps_straight; exact hFailInit

end LeanQbe.T.Examples.GrindCheckers.Cutsat
