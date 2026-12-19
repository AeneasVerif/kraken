/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_bitwise
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Aliased + Disjoint Bitwise MPZ WPs (`bn_bitwise`, `land`, `lor`, `lxor`)
(`SingleFile/UnivAlgNatRecWpMpzBit`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shard closing the aliased-operand gap
(`a = b` on big `LkMpz` inputs!) and lifting `lk_nat_land`, `lk_nat_lor`, and `lk_nat_lxor` onto
`lkNatPairViewMem` and `LkTwoZoneExtInv`:
1. **`bnBitwiseFullSpec` & `bn_bitwise_full_wp`**: extends `bnBitwiseSpec` with `bnBitwiseAliasSpec`
   (`a = b ∧ na = nb`), verified directly against real `bn_bitwise.body`!
2. **`lkNatBitwiseSlowViewSpec` & `lk_nat_bitwise_slow_view_wp`**: full `lkNatPairViewMem` WP for
   `lk_nat_bitwise_slow.body` covering all 5 cases (scalar/scalar, scalar/mpz, mpz/scalar,
   aliased mpz/mpz, disjoint mpz/mpz).
3. **`lk_nat_{land,lor,lxor}_view_wp` & `lkAlg_nat{Land,Lor,Lxor}_twoZoneExt`**: direct
   `LkTwoZoneExtInv` + `LkFreshMpzStep` lifts preserving strict `limbLenNat res < lkMaxMpzLimbs`
   unconditionally!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzBit

open Std.ExtHashMap LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.FC LeanQbe.T.FC.Index64
open LeanQbe.T.C0Grind LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge3
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpMpzBit leaked arch imports: {arch.toList}"

/-! ## 1. Private Bitwise Math & View Helpers -/

private theorem wp_call_spec_mb {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hhas : Γ.Has fn S)
    (hpre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := as) (bs := bs) fn args k) m :=
  wp_call_of_spec args k (hhas _ m _ X hpre)

private theorem sep_or_l_mb {P1 P2 Q : Mem 64 → Prop} {m : Mem 64} :
    ((fun m0 => P1 m0 ∨ P2 m0) ⋆ Q) m → (P1 ⋆ Q) m ∨ (P2 ⋆ Q) m := by
  intro h; rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1 | h2, hq⟩
  · exact Or.inl (sep_iff.mpr ⟨m1, m2, hu, hd, h1, hq⟩)
  · exact Or.inr (sep_iff.mpr ⟨m1, m2, hu, hd, h2, hq⟩)

private def bwOpMb (op a b : BitVec 64) : BitVec 64 :=
  if op = 0#64 then a &&& b else if op = 1#64 then a ||| b else a ^^^ b

private theorem limbsVal_bw_alias_eq (op : BitVec 64) (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (aXs outXs : List (BitVec 64)) (na : Nat) (hna : na ≤ aXs.length) (hnout : na ≤ outXs.length)
    (hlim : ∀ j (hj : j < na),
      outXs[j]'(Nat.lt_of_lt_of_le hj hnout) =
        bwOpMb op (aXs[j]'(Nat.lt_of_lt_of_le hj hna)) (aXs[j]'(Nat.lt_of_lt_of_le hj hna))) :
    limbsVal (outXs.take na) =
      if op = 0#64 then (limbsVal (aXs.take na)).land (limbsVal (aXs.take na))
      else if op = 1#64 then (limbsVal (aXs.take na)).lor (limbsVal (aXs.take na))
      else (limbsVal (aXs.take na)).xor (limbsVal (aXs.take na)) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [limbsVal_take_testBit _ hnout]
  rcases hop with rfl | rfl | rfl
  · simp only [↓reduceIte]
    change _ = (limbsVal (aXs.take na) &&& limbsVal (aXs.take na)).testBit k
    rw [Nat.testBit_and, limbsVal_take_testBit _ hna]
    by_cases hj : k / 64 < na
    · simp only [hj, ↓reduceDIte, Bool.and_self]
      rw [hlim (k / 64) hj, bwOpMb]
      simp only [↓reduceIte, BitVec.toNat_and, Nat.testBit_and, Bool.and_self]
    · simp [hj]
  · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    change _ = (limbsVal (aXs.take na) ||| limbsVal (aXs.take na)).testBit k
    rw [Nat.testBit_or, limbsVal_take_testBit _ hna]
    by_cases hj : k / 64 < na
    · simp only [hj, ↓reduceDIte, Bool.or_self]
      rw [hlim (k / 64) hj, bwOpMb]
      simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte,
        BitVec.toNat_or, Nat.testBit_or, Bool.or_self]
    · simp [hj]
  · simp only [show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide,
      ↓reduceIte]
    change _ = (limbsVal (aXs.take na) ^^^ limbsVal (aXs.take na)).testBit k
    rw [Nat.testBit_xor, limbsVal_take_testBit _ hna]
    by_cases hj : k / 64 < na
    · simp only [hj, ↓reduceDIte, bne_self_eq_false]
      rw [hlim (k / 64) hj, bwOpMb]
      simp only [show (2#64 : BitVec 64) ≠ 0#64 by decide,
        show (2#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte,
        BitVec.toNat_xor, Nat.testBit_xor, bne_self_eq_false]
    · simp [hj]

private theorem lkNatView_scalar_props_mb {o : BitVec 64} {n : Nat} (hwf : lkNatViewWf o n none) :
    n ≤ lkMaxSmallNat ∧ o = lkBox (BitVec.ofNat 64 n) ∧ isTaggedScalar o = true ∧
    (lkUnbox o).toNat = n := by
  obtain ⟨hle, rfl⟩ := hwf
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  exact ⟨hle, rfl, isTaggedScalar_lkBox _,
    by rw [lkBox_unbox_small _ (by rw [hbv]; exact hle), hbv]⟩

private theorem and_one_eq_one_of_scalar_mb {o : BitVec 64} (h : isTaggedScalar o = true) :
    (o &&& 1#64) = 1#64 := by
  unfold isTaggedScalar at h; apply BitVec.eq_of_toNat_eq
  have h1 : (o &&& 1#64).toNat ≠ 0 := fun hz => by
    have : (o &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq hz; simp [this] at h
  have h2 : (o &&& 1#64).toNat = o.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have h3 : (1#64 : BitVec 64).toNat = 1 := rfl; omega

private theorem bv64_and_mask_both_scalar_mb {a b : BitVec 64}
    (ha : isTaggedScalar a = true) (hb : isTaggedScalar b = true) :
    ((a &&& b) &&& 1#64) = 1#64 := by
  have ha1 := and_one_eq_one_of_scalar_mb ha
  have hb1 := and_one_eq_one_of_scalar_mb hb
  have hEq : ((a &&& b) &&& 1#64) = (a &&& 1#64) &&& (b &&& 1#64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp [Bool.and_assoc, Bool.and_left_comm]
  rw [hEq, ha1, hb1]; decide

private theorem bv64_and_mask_left_mpz_mb {a b : BitVec 64} (ha : isTaggedScalar a = false) :
    ((a &&& b) &&& 1#64) = 0#64 := by
  have ha0 := (isTaggedScalar_false_iff_and1_eq a).mp ha
  have hEq : ((a &&& b) &&& 1#64) = (a &&& 1#64) &&& b := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases (1#64 : BitVec 64).getLsbD i <;> rfl
  rw [hEq, ha0]; simp

private theorem bv64_and_mask_right_mpz_mb {a b : BitVec 64} (hb : isTaggedScalar b = false) :
    ((a &&& b) &&& 1#64) = 0#64 := by
  rw [BitVec.and_comm a b]; exact bv64_and_mask_left_mpz_mb hb

private theorem nat_bw_lt_pow2_mb {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a &&& b) < 2 ^ k ∧ (a ||| b) < 2 ^ k ∧ (a ^^^ b) < 2 ^ k := by
  have htb : ∀ x, x < 2 ^ k → ∀ i, k ≤ i → x.testBit i = false := fun x hx i hi => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : x / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.two_pos hi))
    simp [hdiv]
  have hlt : ∀ y, (∀ i, k ≤ i → y.testBit i = false) → y < 2 ^ k := fun y hy => by
    by_cases hy0 : y = 0
    · subst hy0; exact Nat.two_pow_pos k
    · have hlog : y.log2 < k := Nat.lt_of_not_ge fun hge => by
        have h1 : 1 ≤ y / 2 ^ y.log2 := Nat.div_pos (Nat.log2_self_le hy0) (Nat.two_pow_pos _)
        have h2 : y / 2 ^ y.log2 < 2 := Nat.div_lt_of_lt_mul (by
          rw [← Nat.pow_succ]; exact Nat.lt_log2_self)
        have hmod : (y / 2 ^ y.log2) % 2 = 1 := by omega
        have htrue : y.testBit y.log2 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, hmod]; rfl
        rw [hy y.log2 hge] at htrue; cases htrue
      exact (Nat.log2_lt hy0).mp hlog
  exact ⟨hlt _ (fun i hi => by rw [Nat.testBit_and, htb a ha i hi]; rfl),
    hlt _ (fun i hi => by rw [Nat.testBit_or, htb a ha i hi, htb b hb i hi]; rfl),
    hlt _ (fun i hi => by rw [Nat.testBit_xor, htb a ha i hi, htb b hb i hi]; rfl)⟩

private theorem nat_bw_le_small_mb {a b : Nat} (ha : a ≤ lkMaxSmallNat) (hb : b ≤ lkMaxSmallNat) :
    (a &&& b) ≤ lkMaxSmallNat ∧ (a ||| b) ≤ lkMaxSmallNat ∧ (a ^^^ b) ≤ lkMaxSmallNat := by
  have h := nat_bw_lt_pow2_mb (a := a) (b := b) (k := 63) (by unfold lkMaxSmallNat at ha; omega)
    (by unfold lkMaxSmallNat at hb; omega)
  unfold lkMaxSmallNat; omega

private theorem nat_bw_limbLen_lt_mb {a b : Nat} (ha : limbLenNat a < lkMaxMpzLimbs)
    (hb : limbLenNat b < lkMaxMpzLimbs) :
    limbLenNat (Nat.land a b) < lkMaxMpzLimbs ∧
    limbLenNat (Nat.lor a b) < lkMaxMpzLimbs ∧
    limbLenNat (Nat.xor a b) < lkMaxMpzLimbs := by
  let m := max (limbLenNat a) (limbLenNat b)
  have hm : m < lkMaxMpzLimbs := Nat.max_lt.mpr ⟨ha, hb⟩
  have haLt : a < 2 ^ (64 * m) := by
    by_cases ha0 : a = 0
    · subst ha0; exact Nat.two_pow_pos _
    · have hle : limbLenNat a ≤ m := Nat.le_max_left _ _
      have hlog : a.log2 < 64 * m := by unfold limbLenNat at hle; simp [ha0] at hle; omega
      exact (Nat.log2_lt ha0).mp hlog
  have hbLt : b < 2 ^ (64 * m) := by
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.two_pow_pos _
    · have hle : limbLenNat b ≤ m := Nat.le_max_right _ _
      have hlog : b.log2 < 64 * m := by unfold limbLenNat at hle; simp [hb0] at hle; omega
      exact (Nat.log2_lt hb0).mp hlog
  obtain ⟨h1, h2, h3⟩ := nat_bw_lt_pow2_mb haLt hbLt
  have hleM : ∀ x, x < 2 ^ (64 * m) → limbLenNat x < lkMaxMpzLimbs := fun x hx => by
    unfold limbLenNat; by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte]; unfold lkMaxMpzLimbs; decide
    · simp only [hx0, ↓reduceIte]; have hlog := (Nat.log2_lt hx0).mpr hx; omega
  exact ⟨hleM _ h1, hleM _ h2, hleM _ h3⟩

private theorem nat_bw_limbLen_le_mb {a b : Nat} (ha : limbLenNat a ≤ lkMaxMpzLimbs)
    (hb : limbLenNat b ≤ lkMaxMpzLimbs) :
    limbLenNat (Nat.land a b) ≤ lkMaxMpzLimbs ∧
    limbLenNat (Nat.lor a b) ≤ lkMaxMpzLimbs ∧
    limbLenNat (Nat.xor a b) ≤ lkMaxMpzLimbs := by
  let m := max (limbLenNat a) (limbLenNat b)
  have hm : m ≤ lkMaxMpzLimbs := Nat.max_le.mpr ⟨ha, hb⟩
  have haLt : a < 2 ^ (64 * m) := by
    by_cases ha0 : a = 0
    · subst ha0; exact Nat.two_pow_pos _
    · have hle : limbLenNat a ≤ m := Nat.le_max_left _ _
      have hlog : a.log2 < 64 * m := by unfold limbLenNat at hle; simp [ha0] at hle; omega
      exact (Nat.log2_lt ha0).mp hlog
  have hbLt : b < 2 ^ (64 * m) := by
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.two_pow_pos _
    · have hle : limbLenNat b ≤ m := Nat.le_max_right _ _
      have hlog : b.log2 < 64 * m := by unfold limbLenNat at hle; simp [hb0] at hle; omega
      exact (Nat.log2_lt hb0).mp hlog
  obtain ⟨h1, h2, h3⟩ := nat_bw_lt_pow2_mb haLt hbLt
  have hleM : ∀ x, x < 2 ^ (64 * m) → limbLenNat x ≤ lkMaxMpzLimbs := fun x hx => by
    unfold limbLenNat; by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte]; unfold lkMaxMpzLimbs; decide
    · simp only [hx0, ↓reduceIte]; have hlog := (Nat.log2_lt hx0).mpr hx; omega
  exact ⟨hleM _ h1, hleM _ h2, hleM _ h3⟩

private theorem limbLenNat_of_liveNat_le_mb {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hmpz : LkHeapMpzBoundLe H) (hn : LiveNatIn H p n) : limbLenNat n ≤ lkMaxMpzLimbs := by
  rcases hn with (⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, ho, _, hpay, _, _, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · have h1 : limbLenNat n ≤ 1 := by
      unfold limbLenNat; by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hlt : n.log2 < 64 := (Nat.log2_lt hn0).mpr (by unfold lkMaxSmallNat at hle; omega)
        omega
    unfold lkMaxMpzLimbs; omega
  · have hlen := limbLenNat_eq_of_nonzero_last hpos htop
    rw [hval] at hlen; rw [← hlen]; exact hmpz p e ma ms md ls lc ho hpay
  · cases hp

private theorem limbLenNat_of_liveNat_mb {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hmpz : LkHeapMpzBoundWf H) (hn : LiveNatIn H p n) : limbLenNat n < lkMaxMpzLimbs := by
  rcases hn with (⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, ho, _, hpay, _, _, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · have h1 : limbLenNat n ≤ 1 := by
      unfold limbLenNat; by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hlt : n.log2 < 64 := (Nat.log2_lt hn0).mpr (by unfold lkMaxSmallNat at hle; omega)
        omega
    unfold lkMaxMpzLimbs; omega
  · have hlen := limbLenNat_eq_of_nonzero_last hpos htop
    rw [hval] at hlen; rw [← hlen]; exact hmpz p e ma ms md ls lc ho hpay
  · cases hp

private theorem list_drop_eq_singleton_last_mb {xs : List (BitVec 64)} {n : Nat} {v : BitVec 64}
    (hlen : xs.length = n + 1) :
    (xs.set n v).take n ++ [v] = xs.set n v ∧ ((xs.set n v).take n).length = n := by
  have hset : ∀ (l : List (BitVec 64)) (k : Nat),
      k < l.length → l.set k v = l.take k ++ v :: l.drop (k + 1) := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons y ys ih =>
      intro k hk; cases k with
      | zero => rfl
      | succ j =>
        simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        exact congrArg (y :: ·) (ih j (by simp at hk; omega))
  have h1 : xs.set n v = xs.take n ++ [v] := by
    rw [hset xs n (by omega), List.drop_eq_nil_of_le (by omega)]
  have htk : (xs.set n v).take n = xs.take n := List.take_set_of_le (Nat.le_refl n)
  exact ⟨by rw [htk, h1], by rw [htk, List.length_take_of_le (by omega)]⟩

private theorem bw_n_min_l_mb {op : BitVec 64} {na nb : Nat} (hop : op = 0#64)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hlt : (BitVec.ofNat 64 na).toNat < (BitVec.ofNat 64 nb).toNat) :
    BitVec.ofNat 64 na = BitVec.ofNat 64 (if op = 0#64 then min na nb else max na nb) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb] at hlt
  simp [hop, Nat.min_eq_left (Nat.le_of_lt hlt)]

private theorem bw_n_min_r_mb {op : BitVec 64} {na nb : Nat} (hop : op = 0#64)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hge : (BitVec.ofNat 64 nb).toNat ≤ (BitVec.ofNat 64 na).toNat) :
    BitVec.ofNat 64 nb = BitVec.ofNat 64 (if op = 0#64 then min na nb else max na nb) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb] at hge
  simp [hop, Nat.min_eq_right hge]

private theorem bw_n_max_l_mb {op : BitVec 64} {na nb : Nat} (hop : op ≠ 0#64)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hgt : (BitVec.ofNat 64 nb).toNat < (BitVec.ofNat 64 na).toNat) :
    BitVec.ofNat 64 na = BitVec.ofNat 64 (if op = 0#64 then min na nb else max na nb) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb] at hgt
  simp [hop, Nat.max_eq_left (Nat.le_of_lt hgt)]

private theorem bw_n_max_r_mb {op : BitVec 64} {na nb : Nat} (hop : op ≠ 0#64)
    (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hle : (BitVec.ofNat 64 na).toNat ≤ (BitVec.ofNat 64 nb).toNat) :
    BitVec.ofNat 64 nb = BitVec.ofNat 64 (if op = 0#64 then min na nb else max na nb) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt hnb] at hle
  simp [hop, Nat.max_eq_right hle]

public section

/-! ## 2. Aliased + Disjoint `bn_bitwise` (`bnBitwiseFullSpec`, `bn_bitwise_full_wp`) -/

/-- Aliased `bn_bitwise` specification (`a = b ∧ na = nb`), closing the aliased MPZ gap for
`lk_nat_land`, `lk_nat_lor`, and `lk_nat_lxor`! -/
@[expose] def bnBitwiseAliasSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (op, a, na, b, nb, out, ()) m Q _ =>
    a = b ∧ na = nb ∧
    ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
      let aVal := limbsVal (aXs.take na.toNat)
      let res :=
        if op = 0#64 then Nat.land aVal aVal
        else if op = 1#64 then Nat.lor aVal aVal
        else Nat.xor aVal aVal
      let tn := limbLenNat res
      (op = 0#64 ∨ op = 1#64 ∨ op = 2#64) ∧
      na.toNat ≤ aXs.length ∧ na.toNat ≤ outXs.length ∧
      (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
      ∀ outXs' m',
        outXs'.length = outXs.length → tn ≤ outXs.length →
        limbsVal (outXs'.take tn) = res →
        (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
        Q (BitVec.ofNat 64 tn, ()) m'

/-- Combined `bn_bitwise` spec accepting BOTH disjoint (`bnBitwiseSpec`) and aliased
(`bnBitwiseAliasSpec`) operands! -/
@[expose] def bnBitwiseFullSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun xs m Q X => bnBitwiseSpec xs m Q X ∨ bnBitwiseAliasSpec xs m Q X

theorem bnBitwiseAliasSpec_xfree : bnBitwiseAliasSpec.XFree := by xfree

theorem bnBitwiseFullSpec_xfree : bnBitwiseFullSpec.XFree := by
  rintro ⟨op, a, na, b, nb, out, ⟨⟩⟩ m Q X1 X2 h
  rcases h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr h2

theorem bn_bitwise_alias_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnBitwiseAliasSpec xs m Q X → Func.wp Γ bn_bitwise_body xs m Q X := by
  rintro ⟨op, a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨rfl, rfl, aXs, outXs, R, hop, hna, hnout, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (a := a) (by fperm hm)
  have hoLenMax : outXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (a := out) (by fperm hm)
  unfold Func.wp bn_bitwise_body
  let nres := na.toNat
  have hnresLeOut : nres ≤ outXs.length := hnout
  have hnresLt64 : nres < 2 ^ 64 := na.isLt
  have hnresToNat : (BitVec.ofNat 64 nres).toNat = nres := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnresLt64]
  have hnaBv : BitVec.ofNat 64 nres = na := BitVec.eq_of_toNat_eq hnresToNat
  refine wp_join_tup _ _ (fun p1 m1 => p1.1 = BitVec.ofNat 64 nres ∧ m1 = m) ?_ ?_
  · rintro ⟨nresBv, ⟨⟩⟩ m1 ⟨hnresEq, hm1⟩
    dsimp only at hnresEq; subst hnresEq; subst m1
    refine wp_cursor_up_loop 0 nres hnresLt64 (α := List (BitVec 64))
      (fun i outXs' mL => outXs'.length = outXs.length ∧
        (∀ j (hj : j < i) (hjA : j < aXs.length) (hjOut : j < outXs'.length),
          outXs'[j]'hjOut = bwOpMb op (aXs[j]'hjA) (aXs[j]'hjA)) ∧
        (array64 out outXs' ⋆ (array64 a aXs ⋆ R)) mL)
      (fun J hJ => by
        sym => fsteps; ftactic =>
          exact hJ outXs m (Nat.zero_le _)
            ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), by fperm hm⟩) ?_
    intro J i outXs' mL hiLe _ hiToNat ⟨hlenOut', hLimInv, hmL⟩ hRec
    dsimp only [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · tactic =>
          have hlt : i < nres := by rw [← hiToNat, ← hnresToNat]; exact (by assumption)
          have hoLen : (BitVec.ofNat 64 i).toNat < outXs'.length :=
            hiToNat.symm ▸ Nat.lt_of_lt_of_le hlt (hlenOut'.symm ▸ hnresLeOut)
          let vaRef := aXs[i]'(Nat.lt_of_lt_of_le hlt hna)
          refine wp_join_tup _ _ (fun p m1 => p.1 = vaRef ∧ m1 = mL) ?_ ?_
          · rintro ⟨va, ⟨⟩⟩ m1 ⟨hva, hm1⟩
            dsimp only at hva; subst hva; subst m1
            refine wp_join_tup _ _ (fun p m2 => p.1 = vaRef ∧ m2 = mL) ?_ ?_
            · rintro ⟨vb, ⟨⟩⟩ m2 ⟨hvb, hm2⟩
              dsimp only at hvb; subst hvb; subst m2
              sym =>
                fsteps
                all_goals
                  tactic =>
                    rename_i mPost pk hpk_eq _ hmPost
                    subst hpk_eq
                    have hm' : (array64 out (outXs'.set i (bwOpMb op vaRef vaRef)) ⋆
                        (array64 a aXs ⋆ R)) mPost := by
                      dsimp only [bwOpMb]
                      first
                      | (rw [(by assumption : op = 0#64)]; simp only [↓reduceIte]; fperm hmPost)
                      | (have h1 : op = 1#64 := by assumption
                         simp only [h1, show (1#64 = 0#64) ↔ False by decide, ↓reduceIte]
                         fperm hmPost)
                      | (have hne0 : op ≠ 0#64 := by assumption
                         have hne1 : op ≠ 1#64 := by assumption
                         simp only [hne0, hne1, ↓reduceIte]; fperm hmPost)
                    refine hRec (outXs'.set i (bwOpMb op vaRef vaRef)) mPost hlt
                      ⟨by simp [hlenOut'], fun j hj hjA hjOut => ?_, hm'⟩
                    by_cases hjEq : j = i
                    · subst hjEq; rw [List.getElem_set_self]
                    · rw [List.getElem_set_ne (Ne.symm hjEq)]
                      exact hLimInv j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjEq) hjA
                        (by rw [List.length_set] at hjOut; exact hjOut)
            · intro Jb hJb
              sym => fsteps; ftactic => exact hJb (vaRef, ()) mL ⟨rfl, rfl⟩
          · intro Ja hJa
            sym => fsteps; ftactic => exact hJa (vaRef, ()) mL ⟨rfl, rfl⟩
      · tactic =>
          have hiEq : i = nres := Nat.le_antisymm hiLe
            (Nat.le_of_not_lt (by rw [← hiToNat, ← hnresToNat]; exact (by assumption)))
          subst hiEq
          have hOutEq := limbsVal_bw_alias_eq op hop aXs outXs' na.toNat hna
            (hlenOut'.symm ▸ hnresLeOut)
            (fun j hj => hLimInv j hj (Nat.lt_of_lt_of_le hj hna)
              (Nat.lt_of_lt_of_le hj (hlenOut'.symm ▸ hnresLeOut)))
          exact bn_trim_tail_wp hTrim hnresLt64 (hlenOut'.symm ▸ hnresLeOut) hmL hOutEq
            fun hLenLe hTakeEq =>
              hQ outXs' mL hlenOut' (hlenOut' ▸ hLenLe) hTakeEq (by fperm hmL)
  · intro J hJ
    sym =>
      fsteps_nogrp
      all_goals
        tactic =>
          refine wp_join_tup _ _ (fun p2 m2 => p2.1 = BitVec.ofNat 64 nres ∧ m2 = m)
            (fun ⟨pv, ⟨⟩⟩ m2 ⟨hpv, hm2⟩ => by rw [wp_jump]; exact hJ (pv, ()) m2 ⟨hpv, hm2⟩)
            fun Js1 hJs1 => ?_
          sym =>
            fsteps
            all_goals
              tactic => exact hJs1 (na, ()) m ⟨hnaBv.symm, rfl⟩

theorem bn_bitwise_full_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnBitwiseFullSpec xs m Q X → Func.wp Γ bn_bitwise_body xs m Q X :=
  fun xs m Q X h => h.elim (bn_bitwise_wp Γ hTrim xs m Q X) (bn_bitwise_alias_wp Γ hTrim xs m Q X)

/-! ## 3. View-Preserving `lk_nat_bitwise_slow` & `land`/`lor`/`lxor` WPs -/

@[expose] def lkNatBitwiseSlowViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, op, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      (op = 0#64 ∨ op = 1#64 ∨ op = 2#64) ∧
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m',
        LkNatOutOom rt regs live rm (lkBwNatRes op aVal bVal) p
          (lkNatPairViewMem a b va vb ⋆ R) m' → Q (p, ()) m'

@[expose] def lkNatLandViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m', LkNatOutOom rt regs live rm (Nat.land aVal bVal) p
        (lkNatPairViewMem a b va vb ⋆ R) m' → Q (p, ()) m'

@[expose] def lkNatLorViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m', LkNatOutOom rt regs live rm (Nat.lor aVal bVal) p
        (lkNatPairViewMem a b va vb ⋆ R) m' → Q (p, ()) m'

@[expose] def lkNatLxorViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m', LkNatOutOom rt regs live rm (Nat.xor aVal bVal) p
        (lkNatPairViewMem a b va vb ⋆ R) m' → Q (p, ()) m'

theorem lkNatBitwiseSlowViewSpec_xfree : lkNatBitwiseSlowViewSpec.XFree := by xfree
theorem lkNatLandViewSpec_xfree : lkNatLandViewSpec.XFree := by xfree
theorem lkNatLorViewSpec_xfree : lkNatLorViewSpec.XFree := by xfree
theorem lkNatLxorViewSpec_xfree : lkNatLxorViewSpec.XFree := by xfree

end

private theorem lk_bw_slow_sc_mpz_view_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseFullSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt op a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
    (msB : BitVec 32) (mdB : BitVec 64) (lsB : List (BitVec 64)) (R : Mem 64 → Prop)
    (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (hwfA : lkNatViewBoundLe a aVal none) (hwfB : lkNatViewBoundLe b bVal (some (msB, mdB, lsB)))
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkNatPairViewMem a b none (some (msB, mdB, lsB)) ⋆ R) m)
    (hQ : ∀ p m', LkNatOutOom rt regs live rm (lkBwNatRes op aVal bVal) p
      (lkNatPairViewMem a b none (some (msB, mdB, lsB)) ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_bitwise_slow.body (rt, op, a, b, ()) m Q X := by
  obtain ⟨haLe, _, haSc, haU⟩ := lkNatView_scalar_props_mb hwfA.1
  obtain ⟨⟨hgtB, hbSc, _, hszB, hposB, _, hvalB⟩, hlenMaxB⟩ := hwfB
  have hsa : (a &&& 1#64) = 1#64 := and_one_eq_one_of_scalar_mb haSc
  have hsb : (b &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq b).mp hbSc
  have hsand : (1#64 &&& 0#64 : BitVec 64) = 0#64 := rfl
  have huaToNat : (a >>> (1 : BitVec 64)).toNat = aVal := haU
  have hnb64 : msB.setWidth 64 = BitVec.ofNat 64 lsB.length :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := msB.isLt; omega),
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxB; omega), hszB])
  let naNat : Nat := if aVal = 0 then 0 else 1
  let nbNat : Nat := lsB.length
  let nNat : Nat := if op = 0#64 then min naNat nbNat else max naNat nbNat
  have hnaLt64 : naNat < 2 ^ 64 := by dsimp [naNat]; split <;> decide
  have hnbLt64 : nbNat < 2 ^ 64 := by dsimp [nbNat]; unfold lkMaxMpzLimbs at hlenMaxB; omega
  have hnLeMax : nNat ≤ lkMaxMpzLimbs := by
    dsimp [nNat, naNat, nbNat]; unfold lkMaxMpzLimbs at hlenMaxB ⊢; split <;> split <;> omega
  have hnLt64 : nNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hnLeMax; omega
  have hmB : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ R) m := by
    rcases sep_or_l_mb (by fperm hm :
      (lkNatPairViewMem a b none (some (msB, mdB, lsB)) ⋆ _) m) with hAl | hDj
    · rw [sep_pure_l, sep_pure_l] at hAl; cases hAl.2.1
    · dsimp only [lkNatViewMem] at hDj; rw [emp_sep] at hDj; fperm hDj
  have closeB : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ G) m' →
      (lkNatPairViewMem a b none (some (msB, mdB, lsB)) ⋆ G) m' := fun {G m'} hm' =>
    sep_mono (P := lkNatViewMem b (some (msB, mdB, lsB)))
      (P' := lkNatPairViewMem a b none (some (msB, mdB, lsB)))
      (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [emp_sep]; exact h))
      (by dsimp only [lkNatViewMem]; fperm hm')
  dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 naNat ∧ mJ = m)
      (fun _ ⟨naBv, ⟨⟩⟩ mJ ⟨hnaEq, hmJ⟩ => ?_) (fun J hJ => ?_)
    · dsimp only at hnaEq; subst hnaEq; subst mJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nbNat ∧ mJ = m)
          (fun _ ⟨nbBv, ⟨⟩⟩ mJ ⟨hnbEq, hmJ⟩ => ?_) (fun J2 hJ2 => ?_)
        · dsimp only at hnbEq; subst hnbEq; subst mJ
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
              (fun _ ⟨nBv, ⟨⟩⟩ mJ ⟨hnEq, hmJ⟩ => ?_) (fun J3 hJ3 => ?_)
            · dsimp only at hnEq; subst hnEq; subst mJ
              by_cases hn0 : nNat = 0
              · have hbv0 : BitVec.ofNat 64 nNat = 0#64 := by simp [hn0]
                have hres0 : lkBwNatRes op aVal bVal = 0 := by
                  dsimp only [nNat, naNat, nbNat] at hn0; unfold lkBwNatRes
                  by_cases hop0 : op = 0#64
                  · simp only [hop0, ↓reduceIte] at hn0 ⊢
                    by_cases ha0 : aVal = 0
                    · subst ha0; simp
                    · simp only [ha0, ↓reduceIte] at hn0; omega
                  · simp only [hop0, ↓reduceIte] at hn0; omega
                sym => fsteps; ftactic =>
                  refine Or.inr ?_; unfold LkNatOut; rw [hres0]
                  simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
                  exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
              · have hnNe0 : BitVec.ofNat 64 nNat ≠ 0#64 := fun hz => hn0 (by
                  have h1 := congrArg BitVec.toNat hz
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h1; exact h1)
                suffices hgo : nNat < lkMaxMpzLimbs → _ by
                  by_cases hlt : nNat < lkMaxMpzLimbs
                  · exact hgo hlt
                  · have hge : (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                      unfold lkMaxMpzLimbs at hlt; omega
                    sym => fsteps; ftactic =>
                      exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩
                intro hnMax
                have hnNotGe : ¬ (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                  unfold lkMaxMpzLimbs at hnMax; omega
                have hn1ToNat : (BitVec.ofNat 64 nNat + 1#64).toNat = nNat + 1 := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                    show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
                have hshl3 : ((BitVec.ofNat 64 nNat + 1#64) <<< (3 : BitVec 64)).toNat =
                    (nNat + 1) * 8 := by
                  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hn1ToNat,
                    show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
                    show (2 : Nat) ^ 3 = 8 from rfl,
                    Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
                sym => fsteps; ftactic =>
                  refine wp_call_spec_mb hMalloc ?_; dsimp only [vals, Arg.val]
                  refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (b + 12#64) msB ⋆
                    cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ R, by fperm hmB, ?_⟩
                  rintro lp m1 (⟨rfl, _, hm1⟩ |
                    ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
                  · sym => fsteps; ftactic =>
                      have h1 := closeB (m' := m1)
                        (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by fperm hm1)
                      exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm h1⟩
                  · change ((BitVec.ofNat 64 nNat + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap
                      at hlcapGe
                    rw [hshl3] at hlcapGe; have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                    obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                        (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                         cell (t := i32) (b + 12#64) msB ⋆ R) := ⟨_, rfl⟩
                    have hm1r : (region lp lcap ⋆
                        (cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ Rest)) m1 := by
                      rw [hRestEq]; fperm hm1
                    clear hm1 hmB
                    obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                      region_split_array64 (p := lp) (n := nNat + 1) (cap := lcap)
                        (R := cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ Rest) hlcapGe hlcapLe hm1r
                    clear hm1r
                    have hfitN : (nNat + 1) * 8 < 2 ^ 64 := by unfold lkMaxMpzLimbs at hnMax; omega
                    have hnIdx : (BitVec.ofNat 64 nNat * 8#64).toNat / 8 = nNat := by
                      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                        show (8#64 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                    have hnLtDst : (BitVec.ofNat 64 nNat * 8#64).toNat / 8 < dstXs.length := by
                      omega
                    sym => fsteps; ftactic =>
                      rename_i m2 pk2 hpk2 _ hm2
                      let uaBv : BitVec 64 := a >>> (1 : BitVec 64)
                      have hpk2Eq : pk2 = dstXs.set nNat uaBv := by rw [hpk2]; rfl
                      rw [hpk2Eq] at hm2
                      obtain ⟨hsnoc, houtLen0⟩ := list_drop_eq_singleton_last_mb (v := uaBv) hdstLen
                      let outXs0 := (dstXs.set nNat uaBv).take nNat
                      have hsplitOut : array64 lp (dstXs.set nNat uaBv) =
                          (array64 lp outXs0 ⋆ array64 (lp + BitVec.ofNat 64 (8 * nNat)) [uaBv]) :=
                        by rw [← hsnoc, array64_append, houtLen0]
                      rw [hsplitOut] at hm2
                      have haptr : lp + (BitVec.ofNat 64 nNat <<< 3) =
                          lp + BitVec.ofNat 64 (8 * nNat) := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt hnLt64, Nat.shiftLeft_eq,
                          show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
                      refine wp_call_spec_mb hBitwise ?_; left; dsimp only [vals, Arg.val]
                      have hnaBvNat : (BitVec.ofNat 64 naNat).toNat = naNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnaLt64]
                      have hnbBvNat : (BitVec.ofNat 64 nbNat).toNat = nbNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnbLt64]
                      refine ⟨[uaBv], lsB, outXs0,
                        region (lp + BitVec.ofNat 64 ((nNat + 1) * 8)) (lcap - (nNat + 1) * 8) ⋆
                        cell64 (b + 16#64) mdB ⋆ Rest, hop,
                        by rw [hnaBvNat]; dsimp [naNat]; split <;> simp,
                        by rw [hnbBvNat]; exact Nat.le_refl _,
                        by rw [hnaBvNat, hnbBvNat, houtLen0]; exact Nat.le_refl _,
                        by rw [haptr]; fperm hm2, ?_⟩
                      intro outXs' m3 houtLen' htnLe hvalOut hm3
                      have haTake :
                          limbsVal ([uaBv].take (BitVec.ofNat 64 naNat).toNat) = aVal := by
                        rw [hnaBvNat]; dsimp only [naNat]; by_cases ha0 : aVal = 0
                        · simp [ha0]
                        · simp only [ha0, ↓reduceIte, List.take_succ_cons, List.take_zero, limbsVal,
                            Nat.mul_zero, Nat.add_zero]; exact huaToNat
                      have hbTake : limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat) = bVal := by
                        rw [hnbBvNat, List.take_length]; exact hvalB
                      have hresEq : (if op = 0#64 then
                            (limbsVal ([uaBv].take (BitVec.ofNat 64 naNat).toNat)).land
                              (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))
                          else if op = 1#64 then
                            (limbsVal ([uaBv].take (BitVec.ofNat 64 naNat).toNat)).lor
                              (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))
                          else
                            (limbsVal ([uaBv].take (BitVec.ofNat 64 naNat).toNat)).xor
                              (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))) =
                          lkBwNatRes op aVal bVal := by rw [haTake, hbTake]; rfl
                      rw [hresEq] at htnLe hvalOut ⊢
                      let tn := limbLenNat (lkBwNatRes op aVal bVal)
                      have houtN : outXs'.length = nNat := houtLen'.trans houtLen0
                      have htnLeN : tn ≤ nNat := by rw [houtLen0] at htnLe; exact htnLe
                      have htnLt64 : tn < 2 ^ 64 := by omega
                      have hm3Join : (array64 lp (outXs' ++ [uaBv]) ⋆
                          region (lp + BitVec.ofNat 64 ((outXs' ++ [uaBv]).length * 8))
                            (lcap - (outXs' ++ [uaBv]).length * 8) ⋆
                          (array64 mdB lsB ⋆ cell64 (b + 16#64) mdB ⋆ Rest)) m3 := by
                        rw [array64_append, houtN, List.length_append, List.length_singleton, houtN]
                        rw [haptr] at hm3; fperm hm3
                      have hm3Shr := array64_shrink_prefix (p := lp) (xs := outXs' ++ [uaBv])
                        (k := tn) (cap := lcap)
                        (R := array64 mdB lsB ⋆ cell64 (b + 16#64) mdB ⋆ Rest) (m := m3)
                        (by simp [houtN]; omega) (by simp [houtN]; exact hlcapGe) hlcapLe hm3Join
                      rw [hRestEq] at hm3Shr
                      have htkLen : ((outXs' ++ [uaBv]).take tn).length = tn :=
                        List.length_take_of_le (by simp [houtN]; omega)
                      have hm3Closed : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                          lkRtMetaMem rt rm ⋆ array64 lp ((outXs' ++ [uaBv]).take tn) ⋆
                          region (lp + BitVec.ofNat 64 (((outXs' ++ [uaBv]).take tn).length * 8))
                            (lcap - ((outXs' ++ [uaBv]).take tn).length * 8) ⋆
                          (lkNatPairViewMem a b none (some (msB, mdB, lsB)) ⋆ R)) m3 := by
                        have h1 := closeB (m' := m3)
                          (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                            lkRtMetaMem rt rm ⋆ array64 lp ((outXs' ++ [uaBv]).take tn) ⋆
                            region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                          (by fperm hm3Shr)
                        rw [htkLen]; fperm h1
                      refine wp_call_spec_mb hFinish ?_; dsimp only [vals, Arg.val]
                      refine ⟨regs, regs1, live, rm, (outXs' ++ [uaBv]).take tn, lcap,
                        lkBwNatRes op aVal bVal,
                        lkNatPairViewMem a b none (some (msB, mdB, lsB)) ⋆ R,
                        hgeom1, hlpNe, hlpMod, hlpNone,
                        by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                        by rw [htkLen]; omega, by rw [htkLen]; omega, hlcapLe,
                        by rw [List.take_append_of_le_length (by omega)]; exact hvalOut,
                        hm3Closed, fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout)⟩
            · sym =>
                fsteps
                all_goals
                  ftactic =>
                    dsimp only [nNat]
                    first
                    | exact ⟨bw_n_min_l_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_min_r_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_max_l_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_max_r_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
        · sym => fsteps; ftactic => exact ⟨hnb64, rfl⟩
    · sym =>
        fsteps
        · ftactic =>
            have ha0 : aVal = 0 := by
              have h0 : (a >>> (1 : BitVec 64)) = 0#64 := by assumption
              rw [← huaToNat, h0]; rfl
            exact ⟨by simp [naNat, ha0], rfl⟩
        · ftactic =>
            have haNe0 : aVal ≠ 0 := fun hz => by
              have hne : (a >>> (1 : BitVec 64)) ≠ 0#64 := by assumption
              exact hne (BitVec.eq_of_toNat_eq (by rw [huaToNat]; exact hz))
            exact ⟨by simp [naNat, haNe0], rfl⟩

private theorem lk_bw_slow_mpz_sc_view_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseFullSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt op a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
    (msA : BitVec 32) (mdA : BitVec 64) (lsA : List (BitVec 64)) (R : Mem 64 → Prop)
    (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (hwfA : lkNatViewBoundLe a aVal (some (msA, mdA, lsA))) (hwfB : lkNatViewBoundLe b bVal none)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R) m)
    (hQ : ∀ p m', LkNatOutOom rt regs live rm (lkBwNatRes op aVal bVal) p
      (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_bitwise_slow.body (rt, op, a, b, ()) m Q X := by
  obtain ⟨⟨hgtA, haSc, _, hszA, hposA, _, hvalA⟩, hlenMaxA⟩ := hwfA
  obtain ⟨hbLe, _, hbSc, hbU⟩ := lkNatView_scalar_props_mb hwfB.1
  have hsa : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp haSc
  have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar_mb hbSc
  have hubToNat : (b >>> (1 : BitVec 64)).toNat = bVal := hbU
  have hna64 : msA.setWidth 64 = BitVec.ofNat 64 lsA.length :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := msA.isLt; omega),
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega), hszA])
  let naNat : Nat := lsA.length
  let nbNat : Nat := if bVal = 0 then 0 else 1
  let nNat : Nat := if op = 0#64 then min naNat nbNat else max naNat nbNat
  have hnaLt64 : naNat < 2 ^ 64 := by dsimp [naNat]; unfold lkMaxMpzLimbs at hlenMaxA; omega
  have hnbLt64 : nbNat < 2 ^ 64 := by dsimp [nbNat]; split <;> decide
  have hnLeMax : nNat ≤ lkMaxMpzLimbs := by
    dsimp [nNat, naNat, nbNat]; unfold lkMaxMpzLimbs at hlenMaxA ⊢; split <;> split <;> omega
  have hnLt64 : nNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hnLeMax; omega
  have hmA : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ R) m := by
    rcases sep_or_l_mb (by fperm hm :
      (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ _) m) with hAl | hDj
    · rw [sep_pure_l, sep_pure_l] at hAl; cases hAl.2.1
    · dsimp only [lkNatViewMem] at hDj; rw [sep_emp] at hDj; fperm hDj
  have closeA : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ G) m' →
      (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ G) m' := fun {G m'} hm' =>
    sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
      (P' := lkNatPairViewMem a b (some (msA, mdA, lsA)) none)
      (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [sep_emp]; exact h))
      (by dsimp only [lkNatViewMem]; fperm hm')
  dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 naNat ∧ mJ = m)
      (fun _ ⟨naBv, ⟨⟩⟩ mJ ⟨hnaEq, hmJ⟩ => ?_) (fun J hJ => ?_)
    · dsimp only at hnaEq; subst hnaEq; subst mJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nbNat ∧ mJ = m)
          (fun _ ⟨nbBv, ⟨⟩⟩ mJ ⟨hnbEq, hmJ⟩ => ?_) (fun J2 hJ2 => ?_)
        · dsimp only at hnbEq; subst hnbEq; subst mJ
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
              (fun _ ⟨nBv, ⟨⟩⟩ mJ ⟨hnEq, hmJ⟩ => ?_) (fun J3 hJ3 => ?_)
            · dsimp only at hnEq; subst hnEq; subst mJ
              by_cases hn0 : nNat = 0
              · have hbv0 : BitVec.ofNat 64 nNat = 0#64 := by simp [hn0]
                have hres0 : lkBwNatRes op aVal bVal = 0 := by
                  dsimp only [nNat, naNat, nbNat] at hn0; unfold lkBwNatRes
                  by_cases hop0 : op = 0#64
                  · simp only [hop0, ↓reduceIte] at hn0 ⊢
                    by_cases hb0 : bVal = 0
                    · subst hb0; simp
                    · simp only [hb0, ↓reduceIte] at hn0; omega
                  · simp only [hop0, ↓reduceIte] at hn0; omega
                sym => fsteps; ftactic =>
                  refine Or.inr ?_; unfold LkNatOut; rw [hres0]
                  simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
                  exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
              · have hnNe0 : BitVec.ofNat 64 nNat ≠ 0#64 := fun hz => hn0 (by
                  have h1 := congrArg BitVec.toNat hz
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h1; exact h1)
                suffices hgo : nNat < lkMaxMpzLimbs → _ by
                  by_cases hlt : nNat < lkMaxMpzLimbs
                  · exact hgo hlt
                  · have hge : (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                      unfold lkMaxMpzLimbs at hlt; omega
                    sym => fsteps; ftactic =>
                      exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩
                intro hnMax
                have hnNotGe : ¬ (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                  unfold lkMaxMpzLimbs at hnMax; omega
                have hn1ToNat : (BitVec.ofNat 64 nNat + 1#64).toNat = nNat + 1 := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                    show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
                have hshl3 : ((BitVec.ofNat 64 nNat + 1#64) <<< (3 : BitVec 64)).toNat =
                    (nNat + 1) * 8 := by
                  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hn1ToNat,
                    show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
                    show (2 : Nat) ^ 3 = 8 from rfl,
                    Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnMax; omega)]
                sym => fsteps; ftactic =>
                  refine wp_call_spec_mb hMalloc ?_; dsimp only [vals, Arg.val]
                  refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
                    cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ R, by fperm hmA, ?_⟩
                  rintro lp m1 (⟨rfl, _, hm1⟩ |
                    ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
                  · sym => fsteps; ftactic =>
                      have h1 := closeA (m' := m1)
                        (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by fperm hm1)
                      exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm h1⟩
                  · change ((BitVec.ofNat 64 nNat + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap
                      at hlcapGe
                    rw [hshl3] at hlcapGe; have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                    obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                        (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                         cell (t := i32) (a + 12#64) msA ⋆ R) := ⟨_, rfl⟩
                    have hm1r : (region lp lcap ⋆
                        (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 := by
                      rw [hRestEq]; fperm hm1
                    clear hm1 hmA
                    obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                      region_split_array64 (p := lp) (n := nNat + 1) (cap := lcap)
                        (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
                    clear hm1r
                    have hfitN : (nNat + 1) * 8 < 2 ^ 64 := by unfold lkMaxMpzLimbs at hnMax; omega
                    have hnIdx : (BitVec.ofNat 64 nNat * 8#64).toNat / 8 = nNat := by
                      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
                        show (8#64 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                    have hnLtDst : (BitVec.ofNat 64 nNat * 8#64).toNat / 8 < dstXs.length := by
                      omega
                    sym => fsteps; ftactic =>
                      rename_i m2 pk2 hpk2 _ hm2
                      let ubBv : BitVec 64 := b >>> (1 : BitVec 64)
                      have hpk2Eq : pk2 = dstXs.set nNat ubBv := by rw [hpk2]; rfl
                      rw [hpk2Eq] at hm2
                      obtain ⟨hsnoc, houtLen0⟩ := list_drop_eq_singleton_last_mb (v := ubBv) hdstLen
                      let outXs0 := (dstXs.set nNat ubBv).take nNat
                      have hsplitOut : array64 lp (dstXs.set nNat ubBv) =
                          (array64 lp outXs0 ⋆ array64 (lp + BitVec.ofNat 64 (8 * nNat)) [ubBv]) :=
                        by rw [← hsnoc, array64_append, houtLen0]
                      rw [hsplitOut] at hm2
                      have hbptr : lp + (BitVec.ofNat 64 nNat <<< 3) =
                          lp + BitVec.ofNat 64 (8 * nNat) := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt hnLt64, Nat.shiftLeft_eq,
                          show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
                      refine wp_call_spec_mb hBitwise ?_; left; dsimp only [vals, Arg.val]
                      have hnaBvNat : (BitVec.ofNat 64 naNat).toNat = naNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnaLt64]
                      have hnbBvNat : (BitVec.ofNat 64 nbNat).toNat = nbNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnbLt64]
                      refine ⟨lsA, [ubBv], outXs0,
                        region (lp + BitVec.ofNat 64 ((nNat + 1) * 8)) (lcap - (nNat + 1) * 8) ⋆
                        cell64 (a + 16#64) mdA ⋆ Rest, hop,
                        by rw [hnaBvNat]; exact Nat.le_refl _,
                        by rw [hnbBvNat]; dsimp [nbNat]; split <;> simp,
                        by rw [hnaBvNat, hnbBvNat, houtLen0]; exact Nat.le_refl _,
                        by rw [hbptr]; fperm hm2, ?_⟩
                      intro outXs' m3 houtLen' htnLe hvalOut hm3
                      have haTake : limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat) = aVal := by
                        rw [hnaBvNat, List.take_length]; exact hvalA
                      have hbTake :
                          limbsVal ([ubBv].take (BitVec.ofNat 64 nbNat).toNat) = bVal := by
                        rw [hnbBvNat]; dsimp only [nbNat]; by_cases hb0 : bVal = 0
                        · simp [hb0]
                        · simp only [hb0, ↓reduceIte, List.take_succ_cons, List.take_zero, limbsVal,
                            Nat.mul_zero, Nat.add_zero]; exact hubToNat
                      have hresEq : (if op = 0#64 then
                            (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).land
                              (limbsVal ([ubBv].take (BitVec.ofNat 64 nbNat).toNat))
                          else if op = 1#64 then
                            (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).lor
                              (limbsVal ([ubBv].take (BitVec.ofNat 64 nbNat).toNat))
                          else
                            (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).xor
                              (limbsVal ([ubBv].take (BitVec.ofNat 64 nbNat).toNat))) =
                          lkBwNatRes op aVal bVal := by rw [haTake, hbTake]; rfl
                      rw [hresEq] at htnLe hvalOut ⊢
                      let tn := limbLenNat (lkBwNatRes op aVal bVal)
                      have houtN : outXs'.length = nNat := houtLen'.trans houtLen0
                      have htnLeN : tn ≤ nNat := by rw [houtLen0] at htnLe; exact htnLe
                      have htnLt64 : tn < 2 ^ 64 := by omega
                      have hm3Join : (array64 lp (outXs' ++ [ubBv]) ⋆
                          region (lp + BitVec.ofNat 64 ((outXs' ++ [ubBv]).length * 8))
                            (lcap - (outXs' ++ [ubBv]).length * 8) ⋆
                          (array64 mdA lsA ⋆ cell64 (a + 16#64) mdA ⋆ Rest)) m3 := by
                        rw [array64_append, houtN, List.length_append, List.length_singleton, houtN]
                        rw [hbptr] at hm3; fperm hm3
                      have hm3Shr := array64_shrink_prefix (p := lp) (xs := outXs' ++ [ubBv])
                        (k := tn) (cap := lcap)
                        (R := array64 mdA lsA ⋆ cell64 (a + 16#64) mdA ⋆ Rest) (m := m3)
                        (by simp [houtN]; omega) (by simp [houtN]; exact hlcapGe) hlcapLe hm3Join
                      rw [hRestEq] at hm3Shr
                      have htkLen : ((outXs' ++ [ubBv]).take tn).length = tn :=
                        List.length_take_of_le (by simp [houtN]; omega)
                      have hm3Closed : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                          lkRtMetaMem rt rm ⋆ array64 lp ((outXs' ++ [ubBv]).take tn) ⋆
                          region (lp + BitVec.ofNat 64 (((outXs' ++ [ubBv]).take tn).length * 8))
                            (lcap - ((outXs' ++ [ubBv]).take tn).length * 8) ⋆
                          (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R)) m3 := by
                        have h1 := closeA (m' := m3)
                          (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                            lkRtMetaMem rt rm ⋆ array64 lp ((outXs' ++ [ubBv]).take tn) ⋆
                            region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                          (by fperm hm3Shr)
                        rw [htkLen]; fperm h1
                      refine wp_call_spec_mb hFinish ?_; dsimp only [vals, Arg.val]
                      refine ⟨regs, regs1, live, rm, (outXs' ++ [ubBv]).take tn, lcap,
                        lkBwNatRes op aVal bVal,
                        lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R,
                        hgeom1, hlpNe, hlpMod, hlpNone,
                        by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                        by rw [htkLen]; omega, by rw [htkLen]; omega, hlcapLe,
                        by rw [List.take_append_of_le_length (by omega)]; exact hvalOut,
                        hm3Closed, fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout)⟩
            · sym =>
                fsteps
                all_goals
                  ftactic =>
                    dsimp only [nNat]
                    first
                    | exact ⟨bw_n_min_l_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_min_r_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_max_l_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_max_r_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
        · sym =>
            fsteps
            · ftactic =>
                have hb0 : bVal = 0 := by
                  have h0 : (b >>> (1 : BitVec 64)) = 0#64 := by assumption
                  rw [← hubToNat, h0]; rfl
                exact ⟨by simp [nbNat, hb0], rfl⟩
            · ftactic =>
                have hbNe0 : bVal ≠ 0 := fun hz => by
                  have hne : (b >>> (1 : BitVec 64)) ≠ 0#64 := by assumption
                  exact hne (BitVec.eq_of_toNat_eq (by rw [hubToNat]; exact hz))
                exact ⟨by simp [nbNat, hbNe0], rfl⟩
    · sym => fsteps; ftactic => exact ⟨hna64, rfl⟩

private theorem lk_bw_slow_mpz_mpz_view_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseFullSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt op a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
    (msA msB : BitVec 32) (mdA mdB : BitVec 64) (lsA lsB : List (BitVec 64)) (R : Mem 64 → Prop)
    (hop : op = 0#64 ∨ op = 1#64 ∨ op = 2#64)
    (hwfA : lkNatViewBoundLe a aVal (some (msA, mdA, lsA)))
    (hwfB : lkNatViewBoundLe b bVal (some (msB, mdB, lsB)))
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R) m)
    (hQ : ∀ p m', LkNatOutOom rt regs live rm (lkBwNatRes op aVal bVal) p
      (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R) m' → Q (p, ()) m') :
    Func.wp Γ lk_nat_bitwise_slow.body (rt, op, a, b, ()) m Q X := by
  obtain ⟨⟨hgtA, haSc, _, hszA, hposA, _, hvalA⟩, hlenMaxA⟩ := hwfA
  obtain ⟨⟨hgtB, hbSc, _, hszB, hposB, _, hvalB⟩, hlenMaxB⟩ := hwfB
  have hsa : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp haSc
  have hsb : (b &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq b).mp hbSc
  rcases sep_or_l_mb (by fperm hm :
    (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ _) m) with hAl | hDj
  · -- Aliased MPZ/MPZ case (`a = b`)!
    rw [sep_pure_l, sep_pure_l] at hAl
    obtain ⟨rfl, hveq, hmA⟩ := hAl
    injection hveq with hpEq; injection hpEq with hmsEq hrestEq
    injection hrestEq with hmdEq hlsEq
    subst hmsEq; subst hmdEq; subst hlsEq
    have hEqVal : aVal = bVal := hvalA.symm.trans hvalB; subst hEqVal
    have hna64 : msA.setWidth 64 = BitVec.ofNat 64 lsA.length :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := msA.isLt; omega),
          Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega), hszA])
    let nNat : Nat := lsA.length
    have hnLt64 : nNat < 2 ^ 64 := by dsimp [nNat]; unfold lkMaxMpzLimbs at hlenMaxA; omega
    have hnNe0 : BitVec.ofNat 64 nNat ≠ 0#64 := fun hz => by
      have h1 := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h1; dsimp [nNat] at h1; omega
    have hshl3 : (BitVec.ofNat 64 nNat <<< (3 : BitVec 64)).toNat = nNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
        show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 3 = 8 from rfl,
        Nat.mod_eq_of_lt (by dsimp [nNat]; unfold lkMaxMpzLimbs at hlenMaxA; omega)]
    have closeAl : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
        (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ G) m' →
        (lkNatPairViewMem a a (some (msA, mdA, lsA)) (some (msA, mdA, lsA)) ⋆ G) m' :=
      fun {G m'} hm' => sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
        (fun _ h => Or.inl ⟨rfl, rfl, h⟩) (by dsimp only [lkNatViewMem]; fperm hm')
    dsimp only [lkNatViewMem] at hmA
    dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
        (fun _ ⟨naBv, ⟨⟩⟩ mJ ⟨hnaEq, hmJ⟩ => ?_)
        (fun J hJ => by sym => fsteps; ftactic => exact ⟨hna64, rfl⟩)
      dsimp only at hnaEq; subst hnaEq; subst mJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
          (fun _ ⟨nbBv, ⟨⟩⟩ mJ ⟨hnbEq, hmJ⟩ => ?_)
          (fun J2 hJ2 => by sym => fsteps; ftactic => exact ⟨hna64, rfl⟩)
        dsimp only at hnbEq; subst hnbEq; subst mJ
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
            (fun _ ⟨nBv, ⟨⟩⟩ mJ ⟨hnEq, hmJ⟩ => ?_) (fun J3 hJ3 => by
              sym =>
                fsteps
                all_goals ftactic => exact ⟨rfl, rfl⟩)
          dsimp only at hnEq; subst hnEq; subst mJ
          suffices hgo : nNat < lkMaxMpzLimbs → _ by
            by_cases hlt : nNat < lkMaxMpzLimbs
            · exact hgo hlt
            · have hge : (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                unfold lkMaxMpzLimbs at hlt; omega
              sym => fsteps; ftactic =>
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩
          intro hnMax
          have hnNotGe : ¬ (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; unfold lkMaxMpzLimbs at hnMax; omega
          sym => fsteps; ftactic =>
            refine wp_call_spec_mb hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
              cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ R, by fperm hmA, ?_⟩
            rintro lp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym => fsteps; ftactic =>
                have h1 := closeAl (m' := m1)
                  (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by fperm hm1)
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm h1⟩
            · change (BitVec.ofNat 64 nNat <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
              rw [hshl3] at hlcapGe; have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                  (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                   cell (t := i32) (a + 12#64) msA ⋆ R) := ⟨_, rfl⟩
              have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 :=
                by rw [hRestEq]; fperm hm1
              clear hm1 hmA
              obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                region_split_array64 (p := lp) (n := nNat) (cap := lcap)
                  (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
              clear hm1r
              sym => fsteps; ftactic =>
                refine wp_call_spec_mb hBitwise ?_; right; dsimp only [vals, Arg.val]
                have hnBvNat : (BitVec.ofNat 64 nNat).toNat = nNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                refine ⟨rfl, rfl, lsA, dstXs,
                  region (lp + BitVec.ofNat 64 (nNat * 8)) (lcap - nNat * 8) ⋆
                  cell64 (a + 16#64) mdA ⋆ Rest, hop,
                  by rw [hnBvNat]; exact Nat.le_refl _,
                  by rw [hnBvNat, hdstLen]; exact Nat.le_refl _, by fperm hm1a, ?_⟩
                intro outXs' m3 houtLen' htnLe hvalOut hm3
                have haTake : limbsVal (lsA.take (BitVec.ofNat 64 nNat).toNat) = aVal := by
                  rw [hnBvNat, List.take_length]; exact hvalA
                have hresEq : (if op = 0#64 then
                      (limbsVal (lsA.take (BitVec.ofNat 64 nNat).toNat)).land
                        (limbsVal (lsA.take (BitVec.ofNat 64 nNat).toNat))
                    else if op = 1#64 then
                      (limbsVal (lsA.take (BitVec.ofNat 64 nNat).toNat)).lor
                        (limbsVal (lsA.take (BitVec.ofNat 64 nNat).toNat))
                    else
                      (limbsVal (lsA.take (BitVec.ofNat 64 nNat).toNat)).xor
                        (limbsVal (lsA.take (BitVec.ofNat 64 nNat).toNat))) =
                    lkBwNatRes op aVal aVal := by rw [haTake]; rfl
                rw [hresEq] at htnLe hvalOut ⊢
                let tn := limbLenNat (lkBwNatRes op aVal aVal)
                have houtN : outXs'.length = nNat := houtLen'.trans hdstLen
                have htnLeN : tn ≤ nNat := by rw [hdstLen] at htnLe; exact htnLe
                have htnLt64 : tn < 2 ^ 64 := by omega
                have hm3Shr := array64_shrink_prefix (p := lp) (xs := outXs') (k := tn)
                  (cap := lcap) (R := array64 mdA lsA ⋆ cell64 (a + 16#64) mdA ⋆ Rest) (m := m3)
                  (by omega) (by rw [houtN]; exact hlcapGe) hlcapLe (by rw [houtN]; fperm hm3)
                rw [hRestEq] at hm3Shr
                have htkLen : (outXs'.take tn).length = tn := List.length_take_of_le (by omega)
                have hm3Closed : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                    lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                    region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                      (lcap - (outXs'.take tn).length * 8) ⋆
                    (lkNatPairViewMem a a (some (msA, mdA, lsA)) (some (msA, mdA, lsA)) ⋆ R)) m3 :=
                  by
                  have h1 := closeAl (m' := m3)
                    (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                      lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                      region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R) (by fperm hm3Shr)
                  rw [htkLen]; fperm h1
                refine wp_call_spec_mb hFinish ?_; dsimp only [vals, Arg.val]
                refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap, lkBwNatRes op aVal aVal,
                  lkNatPairViewMem a a (some (msA, mdA, lsA)) (some (msA, mdA, lsA)) ⋆ R,
                  hgeom1, hlpNe, hlpMod, hlpNone,
                  by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                  by rw [htkLen]; unfold lkMaxMpzLimbs at hlenMaxA ⊢; dsimp [nNat] at htnLeN; omega,
                  by rw [htkLen]; omega, hlcapLe, hvalOut, hm3Closed,
                  fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout)⟩
  · -- Disjoint MPZ/MPZ case!
    have hna64 : msA.setWidth 64 = BitVec.ofNat 64 lsA.length :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := msA.isLt; omega),
          Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega), hszA])
    have hnb64 : msB.setWidth 64 = BitVec.ofNat 64 lsB.length :=
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := msB.isLt; omega),
          Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxB; omega), hszB])
    let naNat : Nat := lsA.length
    let nbNat : Nat := lsB.length
    let nNat : Nat := if op = 0#64 then min naNat nbNat else max naNat nbNat
    have hnaLt64 : naNat < 2 ^ 64 := by dsimp [naNat]; unfold lkMaxMpzLimbs at hlenMaxA; omega
    have hnbLt64 : nbNat < 2 ^ 64 := by dsimp [nbNat]; unfold lkMaxMpzLimbs at hlenMaxB; omega
    have hnPos : 0 < nNat := by dsimp [nNat, naNat, nbNat]; split <;> omega
    have hnLeMax : nNat ≤ lkMaxMpzLimbs := by
      dsimp [nNat, naNat, nbNat]; unfold lkMaxMpzLimbs at hlenMaxA hlenMaxB ⊢; split <;> omega
    have hnLt64 : nNat < 2 ^ 64 := by unfold lkMaxMpzLimbs at hnLeMax; omega
    have hnNe0 : BitVec.ofNat 64 nNat ≠ 0#64 := fun hz => by
      have h1 := congrArg BitVec.toNat hz; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64] at h1
      change nNat = 0 at h1; omega
    have hshl3 : (BitVec.ofNat 64 nNat <<< (3 : BitVec 64)).toNat = nNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64,
        show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 3 = 8 from rfl,
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnLeMax; omega)]
    have closeAB : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
        (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
         cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ G) m' →
        (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ G) m' :=
      fun {G m'} hm' => sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆
          lkNatViewMem b (some (msB, mdB, lsB)))
        (fun _ h => Or.inr h) (by dsimp only [lkNatViewMem]; fperm hm')
    dsimp only [lkNatViewMem] at hDj
    dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 naNat ∧ mJ = m)
        (fun _ ⟨naBv, ⟨⟩⟩ mJ ⟨hnaEq, hmJ⟩ => ?_)
        (fun J hJ => by sym => fsteps; ftactic => exact ⟨hna64, rfl⟩)
      dsimp only at hnaEq; subst hnaEq; subst mJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nbNat ∧ mJ = m)
          (fun _ ⟨nbBv, ⟨⟩⟩ mJ ⟨hnbEq, hmJ⟩ => ?_)
          (fun J2 hJ2 => by sym => fsteps; ftactic => exact ⟨hnb64, rfl⟩)
        dsimp only at hnbEq; subst hnbEq; subst mJ
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 nNat ∧ mJ = m)
            (fun _ ⟨nBv, ⟨⟩⟩ mJ ⟨hnEq, hmJ⟩ => ?_) (fun J3 hJ3 => by
              sym =>
                fsteps
                all_goals
                  ftactic =>
                    dsimp only [nNat]
                    first
                    | exact ⟨bw_n_min_l_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_min_r_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_max_l_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩
                    | exact ⟨bw_n_max_r_mb (by assumption) hnaLt64 hnbLt64 (by c0_grind), rfl⟩)
          dsimp only at hnEq; subst hnEq; subst mJ
          suffices hgo : nNat < lkMaxMpzLimbs → _ by
            by_cases hlt : nNat < lkMaxMpzLimbs
            · exact hgo hlt
            · have hge : (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
                unfold lkMaxMpzLimbs at hlt; omega
              sym => fsteps; ftactic =>
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩
          intro hnMax
          have hnNotGe : ¬ (0x0FFFFFFF : Nat) ≤ (BitVec.ofNat 64 nNat).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]; unfold lkMaxMpzLimbs at hnMax; omega
          sym => fsteps; ftactic =>
            refine wp_call_spec_mb hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
              cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ cell (t := i32) (b + 12#64) msB ⋆
              cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ R, by fperm hDj, ?_⟩
            rintro lp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym => fsteps; ftactic =>
                have h1 := closeAB (m' := m1)
                  (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by fperm hm1)
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm h1⟩
            · change (BitVec.ofNat 64 nNat <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
              rw [hshl3] at hlcapGe; have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                  (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                   cell (t := i32) (a + 12#64) msA ⋆ cell (t := i32) (b + 12#64) msB ⋆ R) :=
                ⟨_, rfl⟩
              have hm1r : (region lp lcap ⋆
                  (cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆
                   array64 mdA lsA ⋆ array64 mdB lsB ⋆ Rest)) m1 := by rw [hRestEq]; fperm hm1
              clear hm1 hDj
              obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                region_split_array64 (p := lp) (n := nNat) (cap := lcap)
                  (R := cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆
                    array64 mdA lsA ⋆ array64 mdB lsB ⋆ Rest) hlcapGe hlcapLe hm1r
              clear hm1r
              sym => fsteps; ftactic =>
                refine wp_call_spec_mb hBitwise ?_; left; dsimp only [vals, Arg.val]
                have hnaBvNat : (BitVec.ofNat 64 naNat).toNat = naNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnaLt64]
                have hnbBvNat : (BitVec.ofNat 64 nbNat).toNat = nbNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnbLt64]
                refine ⟨lsA, lsB, dstXs,
                  region (lp + BitVec.ofNat 64 (nNat * 8)) (lcap - nNat * 8) ⋆
                  cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆ Rest, hop,
                  by rw [hnaBvNat]; exact Nat.le_refl _,
                  by rw [hnbBvNat]; exact Nat.le_refl _,
                  by rw [hnaBvNat, hnbBvNat, hdstLen]; exact Nat.le_refl _, by fperm hm1a, ?_⟩
                intro outXs' m3 houtLen' htnLe hvalOut hm3
                have haTake : limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat) = aVal := by
                  rw [hnaBvNat, List.take_length]; exact hvalA
                have hbTake : limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat) = bVal := by
                  rw [hnbBvNat, List.take_length]; exact hvalB
                have hresEq : (if op = 0#64 then
                      (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).land
                        (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))
                    else if op = 1#64 then
                      (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).lor
                        (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))
                    else
                      (limbsVal (lsA.take (BitVec.ofNat 64 naNat).toNat)).xor
                        (limbsVal (lsB.take (BitVec.ofNat 64 nbNat).toNat))) =
                    lkBwNatRes op aVal bVal := by rw [haTake, hbTake]; rfl
                rw [hresEq] at htnLe hvalOut ⊢
                let tn := limbLenNat (lkBwNatRes op aVal bVal)
                have houtN : outXs'.length = nNat := houtLen'.trans hdstLen
                have htnLeN : tn ≤ nNat := by rw [hdstLen] at htnLe; exact htnLe
                have htnLt64 : tn < 2 ^ 64 := by omega
                have hm3Shr := array64_shrink_prefix (p := lp) (xs := outXs') (k := tn)
                  (cap := lcap) (R := array64 mdA lsA ⋆ array64 mdB lsB ⋆
                    cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆ Rest) (m := m3)
                  (by omega) (by rw [houtN]; exact hlcapGe) hlcapLe (by rw [houtN]; fperm hm3)
                rw [hRestEq] at hm3Shr
                have htkLen : (outXs'.take tn).length = tn := List.length_take_of_le (by omega)
                have hm3Closed : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                    lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                    region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                      (lcap - (outXs'.take tn).length * 8) ⋆
                    (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R)) m3 :=
                  by
                    have h1 := closeAB (m' := m3)
                      (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                        lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                        region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                      (by fperm hm3Shr)
                    rw [htkLen]; fperm h1
                refine wp_call_spec_mb hFinish ?_; dsimp only [vals, Arg.val]
                refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap, lkBwNatRes op aVal bVal,
                  lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R,
                  hgeom1, hlpNe, hlpMod, hlpNone,
                  by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                  by rw [htkLen]; omega, by rw [htkLen]; omega, hlcapLe, hvalOut, hm3Closed,
                  fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout)⟩

public section

theorem lk_nat_bitwise_slow_view_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hBitwise : Γ.Has "bn_bitwise" bnBitwiseFullSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatBitwiseSlowViewSpec xs m Q X →
      Func.wp Γ lk_nat_bitwise_slow.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hop, hwfA, hwfB, hm, hQ⟩
  cases va with
  | none =>
    cases vb with
    | none =>
      obtain ⟨haLe, _, haSc, haU⟩ := lkNatView_scalar_props_mb hwfA.1
      obtain ⟨hbLe, _, hbSc, hbU⟩ := lkNatView_scalar_props_mb hwfB.1
      have hsa := and_one_eq_one_of_scalar_mb haSc
      have hsb := and_one_eq_one_of_scalar_mb hbSc
      have hleAll := nat_bw_le_small_mb haLe hbLe
      dsimp only [Func.wp, lk_nat_bitwise_slow, lk_nat_bitwise_slow_body]
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group
          (fun p mJ => p.1 = BitVec.ofNat 64 (lkBwNatRes op aVal bVal) ∧ mJ = m)
          (fun _ ⟨r, ⟨⟩⟩ mJ ⟨hrEq, hmJ⟩ => by
            dsimp only at hrEq; subst hrEq; subst hmJ
            have hle : lkBwNatRes op aVal bVal ≤ lkMaxSmallNat := by
              unfold lkBwNatRes; rcases hop with rfl | rfl | rfl <;> simp [hleAll]
            sym => fsteps; ftactic =>
              refine Or.inr ?_; unfold LkNatOut; simp only [hle, ↓reduceIte]
              exact ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩)
          (fun Jr hJr => by
            rcases hop with rfl | rfl | rfl
            · sym => fsteps; ftactic =>
                refine ⟨BitVec.eq_of_toNat_eq ?_, rfl⟩
                rw [BitVec.toNat_and, show (a >>> 1).toNat = aVal from haU,
                  show (b >>> 1).toNat = bVal from hbU, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hleAll; simp [lkBwNatRes]; omega)]
                rfl
            · sym => fsteps; ftactic =>
                refine ⟨BitVec.eq_of_toNat_eq ?_, rfl⟩
                rw [BitVec.toNat_or, show (a >>> 1).toNat = aVal from haU,
                  show (b >>> 1).toNat = bVal from hbU, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hleAll; simp [lkBwNatRes]; omega)]
                rfl
            · sym => fsteps; ftactic =>
                refine ⟨BitVec.eq_of_toNat_eq ?_, rfl⟩
                rw [BitVec.toNat_xor, show (a >>> 1).toNat = aVal from haU,
                  show (b >>> 1).toNat = bVal from hbU, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hleAll; simp [lkBwNatRes]; omega)]
                rfl)
    | some tB =>
      rcases tB with ⟨msB, mdB, lsB⟩
      exact lk_bw_slow_sc_mpz_view_wp Γ hMalloc hBitwise hFinish rt op a b m Q X regs live rm
        aVal bVal msB mdB lsB R hop hwfA hwfB hm hQ
  | some tA =>
    rcases tA with ⟨msA, mdA, lsA⟩
    cases vb with
    | none =>
      exact lk_bw_slow_mpz_sc_view_wp Γ hMalloc hBitwise hFinish rt op a b m Q X regs live rm
        aVal bVal msA mdA lsA R hop hwfA hwfB hm hQ
    | some tB =>
      rcases tB with ⟨msB, mdB, lsB⟩
      exact lk_bw_slow_mpz_mpz_view_wp Γ hMalloc hBitwise hFinish rt op a b m Q X regs live rm
        aVal bVal msA msB mdA mdB lsA lsB R hop hwfA hwfB hm hQ

theorem lk_nat_land_view_wp (Γ : Env)
    (hSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowViewSpec) :
    ∀ xs m Q X, lkNatLandViewSpec xs m Q X → Func.wp Γ lk_nat_land.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_land, lk_nat_land_body]
  by_cases hsc : va = none ∧ vb = none
  · obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨haLe, _, haSc, haU⟩ := lkNatView_scalar_props_mb hwfA.1
    obtain ⟨hbLe, _, hbSc, hbU⟩ := lkNatView_scalar_props_mb hwfB.1
    have hmask := bv64_and_mask_both_scalar_mb haSc hbSc
    have hle : Nat.land aVal bVal ≤ lkMaxSmallNat := (nat_bw_le_small_mb haLe hbLe).1
    sym => fsteps; ftactic =>
      refine Or.inr ?_; unfold LkNatOut; simp only [hle, ↓reduceIte]
      have hbv : (a >>> (1 : BitVec 64)) &&& (b >>> (1 : BitVec 64)) =
          BitVec.ofNat 64 (Nat.land aVal bVal) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, show (a >>> (1 : BitVec 64)).toNat = aVal from haU,
          show (b >>> (1 : BitVec 64)).toNat = bVal from hbU, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]; rfl
      exact ⟨by change (((a >>> (1 : BitVec 64)) &&& (b >>> (1 : BitVec 64))) <<<
          (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; rfl,
        regs, sameRegionsGeom_refl regs, by fperm hm⟩
  · have hmask : ((a &&& b) &&& 1#64) = 0#64 := by
      cases va with
      | some _ => exact bv64_and_mask_left_mpz_mb hwfA.1.2.1
      | none =>
        cases vb with
        | none => exact absurd ⟨rfl, rfl⟩ hsc
        | some _ => exact bv64_and_mask_right_mpz_mb hwfB.1.2.1
    sym => fsteps; ftactic =>
      refine wp_call_spec_mb hSlow ?_; dsimp only [vals, Arg.val]
      exact ⟨regs, live, rm, aVal, bVal, va, vb, R, Or.inl rfl, hwfA, hwfB, hm,
        fun p m1 hout => by dsimp only [wp]; exact hQ p m1 (by simpa [lkBwNatRes] using hout)⟩

theorem lk_nat_lor_view_wp (Γ : Env)
    (hSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowViewSpec) :
    ∀ xs m Q X, lkNatLorViewSpec xs m Q X → Func.wp Γ lk_nat_lor.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_lor, lk_nat_lor_body]
  by_cases hsc : va = none ∧ vb = none
  · obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨haLe, _, haSc, haU⟩ := lkNatView_scalar_props_mb hwfA.1
    obtain ⟨hbLe, _, hbSc, hbU⟩ := lkNatView_scalar_props_mb hwfB.1
    have hmask := bv64_and_mask_both_scalar_mb haSc hbSc
    have hle : Nat.lor aVal bVal ≤ lkMaxSmallNat := (nat_bw_le_small_mb haLe hbLe).2.1
    sym => fsteps; ftactic =>
      refine Or.inr ?_; unfold LkNatOut; simp only [hle, ↓reduceIte]
      have hbv : (a >>> (1 : BitVec 64)) ||| (b >>> (1 : BitVec 64)) =
          BitVec.ofNat 64 (Nat.lor aVal bVal) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, show (a >>> (1 : BitVec 64)).toNat = aVal from haU,
          show (b >>> (1 : BitVec 64)).toNat = bVal from hbU, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]; rfl
      exact ⟨by change (((a >>> (1 : BitVec 64)) ||| (b >>> (1 : BitVec 64))) <<<
          (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; rfl,
        regs, sameRegionsGeom_refl regs, by fperm hm⟩
  · have hmask : ((a &&& b) &&& 1#64) = 0#64 := by
      cases va with
      | some _ => exact bv64_and_mask_left_mpz_mb hwfA.1.2.1
      | none =>
        cases vb with
        | none => exact absurd ⟨rfl, rfl⟩ hsc
        | some _ => exact bv64_and_mask_right_mpz_mb hwfB.1.2.1
    sym => fsteps; ftactic =>
      refine wp_call_spec_mb hSlow ?_; dsimp only [vals, Arg.val]
      exact ⟨regs, live, rm, aVal, bVal, va, vb, R, Or.inr (Or.inl rfl), hwfA, hwfB, hm,
        fun p m1 hout => by dsimp only [wp]; exact hQ p m1 (by simpa [lkBwNatRes] using hout)⟩

theorem lk_nat_lxor_view_wp (Γ : Env)
    (hSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowViewSpec) :
    ∀ xs m Q X, lkNatLxorViewSpec xs m Q X → Func.wp Γ lk_nat_lxor.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_lxor, lk_nat_lxor_body]
  by_cases hsc : va = none ∧ vb = none
  · obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨haLe, _, haSc, haU⟩ := lkNatView_scalar_props_mb hwfA.1
    obtain ⟨hbLe, _, hbSc, hbU⟩ := lkNatView_scalar_props_mb hwfB.1
    have hmask := bv64_and_mask_both_scalar_mb haSc hbSc
    have hle : Nat.xor aVal bVal ≤ lkMaxSmallNat := (nat_bw_le_small_mb haLe hbLe).2.2
    sym => fsteps; ftactic =>
      refine Or.inr ?_; unfold LkNatOut; simp only [hle, ↓reduceIte]
      have hbv : (a >>> (1 : BitVec 64)) ^^^ (b >>> (1 : BitVec 64)) =
          BitVec.ofNat 64 (Nat.xor aVal bVal) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_xor, show (a >>> (1 : BitVec 64)).toNat = aVal from haU,
          show (b >>> (1 : BitVec 64)).toNat = bVal from hbU, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]; rfl
      exact ⟨by change (((a >>> (1 : BitVec 64)) ^^^ (b >>> (1 : BitVec 64))) <<<
          (1 : BitVec 64)) ||| 1#64 = _; rw [hbv]; rfl,
        regs, sameRegionsGeom_refl regs, by fperm hm⟩
  · have hmask : ((a &&& b) &&& 1#64) = 0#64 := by
      cases va with
      | some _ => exact bv64_and_mask_left_mpz_mb hwfA.1.2.1
      | none =>
        cases vb with
        | none => exact absurd ⟨rfl, rfl⟩ hsc
        | some _ => exact bv64_and_mask_right_mpz_mb hwfB.1.2.1
    sym => fsteps; ftactic =>
      refine wp_call_spec_mb hSlow ?_; dsimp only [vals, Arg.val]
      exact ⟨regs, live, rm, aVal, bVal, va, vb, R, Or.inr (Or.inr rfl), hwfA, hwfB, hm,
        fun p m1 hout => by dsimp only [wp]; exact hQ p m1 (by simpa [lkBwNatRes] using hout)⟩

/-! ## 4. Direct `LkTwoZoneExtInv` Lifts (`land`, `lor`, `lxor`) over `LkHeapMpzBoundLe` -/

theorem lkAlg_natLand_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (Nat.land aVal bVal) →
      (LkHeapMpzBoundWf H → limbLenNat (Nat.land aVal bVal) < lkMaxMpzLimbs) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatLandViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le hmpz ha hb hm
  have hResLe := (nat_bw_limbLen_le_mb (limbLenNat_of_liveNat_le_mb hmpz ha)
    (limbLenNat_of_liveNat_le_mb hmpz hb)).1
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (Nat.land aVal bVal) p m' (fun _ => hResLe) hout
  exact hQ p H' m' hStep
    (fun hSt => (nat_bw_limbLen_lt_mb (limbLenNat_of_liveNat_mb hSt ha)
      (limbLenNat_of_liveNat_mb hSt hb)).1) hm'

theorem lkAlg_natLor_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (Nat.lor aVal bVal) →
      (LkHeapMpzBoundWf H → limbLenNat (Nat.lor aVal bVal) < lkMaxMpzLimbs) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatLorViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le hmpz ha hb hm
  have hResLe := (nat_bw_limbLen_le_mb (limbLenNat_of_liveNat_le_mb hmpz ha)
    (limbLenNat_of_liveNat_le_mb hmpz hb)).2.1
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (Nat.lor aVal bVal) p m' (fun _ => hResLe) hout
  exact hQ p H' m' hStep
    (fun hSt => (nat_bw_limbLen_lt_mb (limbLenNat_of_liveNat_mb hSt ha)
      (limbLenNat_of_liveNat_mb hSt hb)).2.1) hm'

theorem lkAlg_natLxor_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (Nat.xor aVal bVal) →
      (LkHeapMpzBoundWf H → limbLenNat (Nat.xor aVal bVal) < lkMaxMpzLimbs) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatLxorViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le hmpz ha hb hm
  have hResLe := (nat_bw_limbLen_le_mb (limbLenNat_of_liveNat_le_mb hmpz ha)
    (limbLenNat_of_liveNat_le_mb hmpz hb)).2.2
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (Nat.xor aVal bVal) p m' (fun _ => hResLe) hout
  exact hQ p H' m' hStep
    (fun hSt => (nat_bw_limbLen_lt_mb (limbLenNat_of_liveNat_mb hSt ha)
      (limbLenNat_of_liveNat_mb hSt hb)).2.2) hm'

end

/-! ## 5. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 bnBitwiseAliasSpec
#assert_std3 bnBitwiseFullSpec
#assert_std3 bnBitwiseAliasSpec_xfree
#assert_std3 bnBitwiseFullSpec_xfree
#assert_std3 bn_bitwise_alias_wp
#assert_std3 bn_bitwise_full_wp
#assert_std3 lkNatBitwiseSlowViewSpec
#assert_std3 lkNatLandViewSpec
#assert_std3 lkNatLorViewSpec
#assert_std3 lkNatLxorViewSpec
#assert_std3 lkNatBitwiseSlowViewSpec_xfree
#assert_std3 lkNatLandViewSpec_xfree
#assert_std3 lkNatLorViewSpec_xfree
#assert_std3 lkNatLxorViewSpec_xfree
#assert_std3 lk_nat_bitwise_slow_view_wp
#assert_std3 lk_nat_land_view_wp
#assert_std3 lk_nat_lor_view_wp
#assert_std3 lk_nat_lxor_view_wp
#assert_std3 lkAlg_natLand_twoZoneExt
#assert_std3 lkAlg_natLor_twoZoneExt
#assert_std3 lkAlg_natLxor_twoZoneExt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzBit
