/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.LimbKernel
public import LeanQbe.T.FastInterp.IrPrepass
public import LeanQbe.T.FastInterp.IrPrepassLemmas
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.LeanLCNF.LcnfC0Full
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Notation

/-!
# Verified IR-Prepass & FastInterp `InlPlan` for `LcnfC0BigNum` (`FastInterp.BigNumFiPrepass`)

Provides the base-0 FastInterp wrapper `bignumFiMod` (`rtC0CoreMod` + `bignum_fi`) together with
its FI-tuned acyclic inlining plan `bignumFiPlan` and `fiPrepass` / `Verified6.ofPrepassEq`
constructors (`<= std3`, zero solver re-proof):

* `bignumFiPlan`: inlines hot small big-number runtime helpers (`bn_cmp_fixed` inside `bn_divmod`'s
  `64 * na`-iteration loop, `bn_trim`, `bn_zero`, `bn_copy`, `bn_nat_len`, `bn_int_len`,
  `bn_require_scratch`, `bn_cmp`, `bn_load_nat`, `bn_load_int`, `bn_nat_from_limbs`,
  `bn_int_from_limbs`) in topological order with a single entry per caller.
* `bignumFiOptMod` / `bignumFiOptModOf`: `fiPrepass plan bignumFiMod` (followed by `fiPrepassFn`:
  `mul 8 -> shl 3` strength reduction, copy-prop, GVN, tail-dup, DCE).
* `bignumFiOpt_verified6_of` / `bignumFiOpt_verified6` / `bignumFiNoInl_verified6`: runtime
  `Verified6` constructors preserving `BignumFiPost`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-! ## 1. Verified `FiHdr` Base-0 BigNum Wrapper (`bignumFiMod`, `81`-fn) -/

/-- Decode a byte list (length multiple of `8`) into little-endian `BitVec 64` limbs. -/
@[expose] public def decodeU64LEList : List UInt8 → List (BitVec 64)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    BitVec.ofInt 64 (Int.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7]) :: decodeU64LEList rest
  | _ => []

private theorem decodeU64LEList_length (bs : List UInt8) :
    (decodeU64LEList bs).length = bs.length / 8 := by
  rcases bs with
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · rfl
  all_goals first
    | (change (decodeU64LEList rest).length + 1 = (rest.length + 8) / 8
       rw [decodeU64LEList_length rest, Nat.add_div_right _ (by decide)])
    | (simp only [List.length_nil, List.length_cons]; rfl)

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) by decide,
      Int.sub_emod_right, Int.emod_emod]

private theorem absurd_lt8 {n k : Nat} (hlt : n < 8) (heq : n = 8 * (k + 1)) : False :=
  Nat.not_lt.mpr (Nat.le_trans (Nat.le_mul_of_pos_right 8 (Nat.succ_pos k))
    (Nat.le_of_eq heq.symm)) hlt

private theorem bytes_eq_array64_decode_aux (k : Nat) (a : BitVec 64) (bs : List UInt8)
    (hlen : bs.length = 8 * k) (h64 : 8 * k ≤ 2 ^ 64) :
    bytes a bs = array64 a (decodeU64LEList bs) := by
  induction k generalizing a bs with
  | zero =>
    have hbs : bs = [] := List.length_eq_zero_iff.mp (Nat.mul_zero 8 ▸ hlen)
    subst hbs
    rw [show decodeU64LEList [] = [] from rfl, array64_nil]
    exact (eq_nil_At a).symm
  | succ k ih =>
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
        ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals first
      | (simp only [List.length_cons, List.length_nil] at hlen
         exact False.elim (absurd_lt8 (by decide) hlen))
      | (let bs1 : List UInt8 := [b0, b1, b2, b3, b4, b5, b6, b7]
         have h1 : bs1.length = 8 := rfl
         have hr : rest.length = 8 * k := by
           simp only [List.length_cons, Nat.add_assoc] at hlen
           exact Nat.add_right_cancel (hlen.trans (Nat.mul_succ 8 k))
         have hcat : bs1 ++ rest = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := rfl
         have hih := ih (a + 8#64) rest hr
           (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_succ k)) h64)
         let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
         have hv : Int.toBytes 8 v.toInt = bs1 := by
           dsimp only [v]; rw [toBytes_ofInt64_eq, ← h1, Int.toBytes_ofBytes_all]
         have hcell : bytes a bs1 = cell64 a v := by unfold bytes cell64; rw [hv]
         have hsep : bytes a (bs1 ++ rest) = (bytes a bs1 ⋆ bytes (a + 8#64) rest) := by
           unfold bytes
           rw [eq_append_At a bs1 rest (by rw [h1, hr, Nat.add_comm, ← Nat.mul_succ]; exact h64),
             h1]
         conv => lhs; rw [← hcat, hsep, hcell, hih]
         rfl)

private theorem bytes_eq_array64_decode {a : BitVec 64} {bs : List UInt8}
    (h8 : bs.length % 8 = 0) (h64 : bs.length ≤ 2 ^ 64) :
    bytes a bs = array64 a (decodeU64LEList bs) :=
  bytes_eq_array64_decode_aux (bs.length / 8) a bs
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8)).symm
    (Nat.le_trans (Nat.mul_div_le _ 8) h64)

private theorem bv64_and7_eq_zero_iff (x : BitVec 64) : (x &&& 7 = 0) ↔ x.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  change (x.toNat &&& (2 ^ 3 - 1)) = 0 ↔ x.toNat % 8 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_toNat_ofNat_lt {x : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem bv64_ult_ofNat_add_iff {a b c : Nat} (ha : a < 2 ^ 64) (hbc : b + c < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b + BitVec.ofNat 64 c) = true ↔ a < b + c := by
  have hb := Nat.lt_of_le_of_lt (Nat.le_add_right b c) hbc
  have hc := Nat.lt_of_le_of_lt (Nat.le_add_left c b) hbc
  rw [BitVec.ult, decide_eq_true_eq, bv64_toNat_ofNat_lt ha, BitVec.toNat_add,
    bv64_toNat_ofNat_lt hb, bv64_toNat_ofNat_lt hc, Nat.mod_eq_of_lt hbc]

private theorem bv64_eq_ofNat_iff (x : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) :
    decide (x = BitVec.ofNat 64 k) = true ↔ x.toNat = k := by
  rw [decide_eq_true_eq, ← BitVec.toNat_inj, bv64_toNat_ofNat_lt hk]

private theorem bv64_eq_zero_iff (x : BitVec 64) : decide (x = 0) = true ↔ x.toNat = 0 :=
  bv64_eq_ofNat_iff x (by decide)

private theorem bv64_and7_ne_zero_iff {x : Nat} (hx : x < 2 ^ 64) :
    decide (BitVec.ofNat 64 x &&& 7 ≠ 0) = true ↔ x % 8 ≠ 0 := by
  rw [decide_eq_true_eq, ne_eq, bv64_and7_eq_zero_iff, bv64_toNat_ofNat_lt hx]

private theorem bv64_ofNat_lshr3 {x : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (x / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv64_toNat_ofNat_lt hx,
    bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]; rfl

private theorem bv64_shl3 {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (3 : BitVec 64).toNat % 64 = 3 from rfl,
    bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left k (by decide : 0 < 8)) hk),
    Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt hk, bv64_toNat_ofNat_lt hk]

/-- Base-0 FastInterp entry wrapper `$bignum_fi` dispatching `bn_mul`, `bn_add`, and `bn_divmod`.
-/
@[expose] public def bignumFiFn : Fn :=
  tqbe $bignum_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %b1 =l sub %len1, 16
      %m1 =l and %b1, 7
      %bad1 =b cnel %m1, 0
      jnz %bad1, { ret 0 }, {
        %m2 =l and %len2, 7
        %bad2 =b cnel %m2, 0
        jnz %bad2, { ret 0 }, {
          %po63 =l add %po, 63
          %w =l and %po63, 18446744073709551552
          %pad =l sub %w, %po
          %badn =b cultl %n, %pad
          jnz %badn, { ret 0 }, {
            %avail =l sub %n, %pad
            %cap =l shr %avail, 3
            %na =l shr %b1, 3
            %nb =l shr %len2, 3
            %a =l add %p1, 16
            %op =l load %p1
            %isMul =b ceql %op, 0
            jnz %isMul, {
              %need =l add %na, %nb
              %badOut =b cultl %cap, %need
              jnz %badOut, { ret 0 }, {
                %tn =l call $bn_mul(%a, %na, %p2, %nb, %w)
                ret %tn
              }
            }, {
              %isAdd =b ceql %op, 1
              jnz %isAdd, {
                %na1 =l add %na, 1
                %badA =b cultl %cap, %na1
                jnz %badA, { ret 0 }, {
                  %nb1 =l add %nb, 1
                  %badB =b cultl %cap, %nb1
                  jnz %badB, { ret 0 }, {
                    %tn =l call $bn_add(%a, %na, %p2, %nb, %w)
                    ret %tn
                  }
                }
              }, {
                %isDiv =b ceql %op, 2
                jnz %isDiv, {
                  %za =b ceql %na, 0
                  jnz %za, { ret 0 }, {
                    %zb =b ceql %nb, 0
                    jnz %zb, { ret 0 }, {
                      %need =l add %na, %nb
                      %badOut =b cultl %cap, %need
                      jnz %badOut, { ret 0 }, {
                        %nb1 =l sub %nb, 1
                        %offB =l shl %nb1, 3
                        %topPtr =l add %p2, %offB
                        %topB =l load %topPtr
                        %zeroTop =b ceql %topB, 0
                        jnz %zeroTop, { ret 0 }, {
                          %qOff =l shl %na, 3
                          %rPtr =l add %w, %qOff
                          call $bn_divmod(%a, %na, %p2, %nb, %w, %rPtr)
                          ret 1
                        }
                      }
                    }
                  }
                }, {
                  ret 0
                }
              }
            }
          }
        }
      }
    }
  }

/-- `81`-function base-0 BigNum FastInterp module (`rtC0CoreMod` + `bignum_fi`). -/
@[expose] public def bignumFiMod : Module :=
  { fns := rtC0CoreMod.fns ++ [bignumFiFn], externs := [], exits := rtC0CoreMod.exits }

/-- Exact base-0 postcondition for `$bignum_fi` on `bn_mul`, `bn_add`, and `bn_divmod`. -/
@[expose] public def BignumFiPost (bs1 bs2 : List UInt8) (n : Nat) (rc : BitVec 64)
    (m' : Mem 64) : Prop :=
  let pad := fiAlign64PadNat (bs1.length + bs2.length)
  let cap := (n - pad) / 8
  let w := fiAlign64Bv (fiPtrOut bs1.length bs2.length)
  let aLimbs := decodeU64LEList (FiHdr.payload bs1)
  let bLimbs := decodeU64LEList bs2
  let na := aLimbs.length
  let nb := bLimbs.length
  let aVal := limbsVal aLimbs
  let bVal := limbsVal bLimbs
  if 16 ≤ bs1.length ∧ (bs1.length - 16) % 8 = 0 ∧ bs2.length % 8 = 0 ∧ pad ≤ n then
    let op := (readU64LE bs1 0).toNat
    if op = 0 ∧ na + nb ≤ cap then
      let prod := aVal * bVal
      let tn := limbLenNat prod
      rc = BitVec.ofNat 64 tn ∧
      ∃ outXs' R', outXs'.length = cap ∧ (array64 w outXs' ⋆ R') m' ∧
        limbsVal (outXs'.take tn) = prod
    else if op = 1 ∧ max na nb + 1 ≤ cap then
      let sum := aVal + bVal
      let tn := limbLenNat sum
      rc = BitVec.ofNat 64 tn ∧
      ∃ outXs' R', outXs'.length = cap ∧ (array64 w outXs' ⋆ R') m' ∧
        limbsVal (outXs'.take tn) = sum
    else if op = 2 ∧ 0 < na ∧ 0 < nb ∧ na + nb ≤ cap ∧ bLimbs[nb - 1]! ≠ 0#64 then
      rc = 1#64 ∧
      ∃ qXs' rXs' R', qXs'.length = na ∧ rXs'.length = cap - na ∧
        (array64 w qXs' ⋆ array64 (w + BitVec.ofNat 64 (8 * na)) rXs' ⋆ R') m' ∧
        limbsVal qXs' = aVal / bVal ∧
        limbsVal (rXs'.take nb) = aVal % bVal
    else rc = 0#64
  else rc = 0#64

/-- Separation-logic specification of `$bignum_fi` at base-0 addresses. -/
@[expose] public def bignumFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      p2 = fiPtr2 bs1.length ∧
      len2 = BitVec.ofNat 64 bs2.length ∧
      po = fiPtrOut bs1.length bs2.length ∧
      bs1.length + bs2.length + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        region (fiPtrOut bs1.length bs2.length) n.toNat ⋆ R) m ∧
      ∀ rc : BitVec 64, ∀ m' : Mem 64, BignumFiPost bs1 bs2 n.toNat rc m' → Q (rc, ()) m'

/-- Verified environment extending `rtC0CoreEnv` with `$bignum_fi`. -/
@[expose] public def bignumFiEnv : Env :=
  fun f as bs xs m Q X =>
    if f = "bignum_fi" then
      ∃ h : as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64],
        bignumFiSpec (h.1 ▸ xs) m (fun r m' => Q (h.2 ▸ r) m') X
    else
      rtC0CoreEnv f as bs xs m Q X

private theorem bignumFi_wf : bignumFiFn.Wf := by
  t_wf_reify

private theorem bignumFi_callsOk :
    bignumFiFn.callsOk (rtC0CoreMod.fns.map Fn.sig) rtC0CoreMod.exits := by
  rw [← rtC0CoreSpecEntries_sigs]
  exact Fn.callsOk_of_checkCallsOk (by rfl)

private theorem bignum_fi_fresh : "bignum_fi" ∉ rtC0CoreMod.fns.map Fn.name := by
  have hsigs : rtC0CoreMod.fns.map Fn.name = rtC0CoreSpecEntries.map SpecEntry.name := by
    have := congrArg (List.map Prod.fst) rtC0CoreSpecEntries_sigs.symm
    simpa [List.map_map, Function.comp_def, Fn.sig, SpecEntry.sig] using this
  intro hm
  rw [hsigs] at hm
  have hno : rtC0CoreSpecEntries.any (fun e => e.name == "bignum_fi") = false := rfl
  obtain ⟨e, he, hnm⟩ := List.mem_map.mp hm
  have : rtC0CoreSpecEntries.any (fun e => e.name == "bignum_fi") = true :=
    List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr hnm⟩
  simp_all

private theorem split_snoc_elem {α : Type _} {xs pre post : List α} {a fn : α}
    (h : xs ++ [a] = pre ++ fn :: post) :
    (∃ post₁, xs = pre ++ fn :: post₁ ∧ post = post₁ ++ [a]) ∨
    (pre = xs ∧ fn = a ∧ post = []) := by
  induction pre generalizing xs with
  | nil =>
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inr ⟨rfl, h.1.symm, h.2.symm⟩
    | cons x xs' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact Or.inl ⟨xs', h.1 ▸ rfl, h.2.symm⟩
  | cons p pre' ih =>
    cases xs with
    | nil => have := congrArg List.length h; simp at this
    | cons x xs' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨post₁, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨post₁, h.1 ▸ rfl, rfl⟩
      · exact Or.inr ⟨h.1 ▸ rfl, rfl, rfl⟩

private def fiBnArrs (bs1 bs2 : List UInt8) (outXs : List (BitVec 64))
    (R_tail : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 16#64 (decodeU64LEList (FiHdr.payload bs1)) ⋆
    array64 (fiPtr2 bs1.length) (decodeU64LEList bs2) ⋆
    array64 (fiAlign64Bv (fiPtrOut bs1.length bs2.length)) outXs ⋆ R_tail

private def fiBnPostQ (bs1 bs2 : List UInt8) (n : BitVec 64) (Q : Post [i64]) : Prop :=
  ∀ rc : BitVec 64, ∀ m' : Mem 64, BignumFiPost bs1 bs2 n.toNat rc m' → Q (rc, ()) m'

private def fiCallPost (Γ : Env) (nm : Sym) (as rs : List Ty) (args : Tup Val as)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (ret : Tup Val rs → Val i64) : Prop :=
  ∃ P E, Γ nm as rs args m P E ∧
    (∀ r m', P r m' → Q (ret r, ()) m') ∧ (∀ g cs xs m', E g cs xs m' → X g cs xs m')

private theorem op_ne {P : Prop} {op k j : Nat}
    (hop : op = k) (hne : k ≠ j) : ¬ (op = j ∧ P) := fun h => hne (hop ▸ h.1)

private theorem list_take_ofNat_len {α : Type _} (xs : List α) {k : Nat}
    (hlen : xs.length = k) (hk : k < 2 ^ 64) : xs.take (BitVec.ofNat 64 k).toNat = xs := by
  rw [bv64_toNat_ofNat_lt hk, ← hlen, List.take_length]

private theorem bignumFiPost_zero_badBase {bs1 bs2 : List UInt8} {n : Nat} {m : Mem 64}
    (h : ¬ (16 ≤ bs1.length ∧ (bs1.length - 16) % 8 = 0 ∧ bs2.length % 8 = 0 ∧
      fiAlign64PadNat (bs1.length + bs2.length) ≤ n)) : BignumFiPost bs1 bs2 n 0#64 m := by
  dsimp only [BignumFiPost]; rw [ite_eq_right h]

private theorem bignumFiPost_zero {bs1 bs2 : List UInt8} {n : Nat} {m : Mem 64}
    (hb : 16 ≤ bs1.length ∧ (bs1.length - 16) % 8 = 0 ∧ bs2.length % 8 = 0 ∧
      fiAlign64PadNat (bs1.length + bs2.length) ≤ n) :
    let a := (decodeU64LEList (FiHdr.payload bs1)).length
    let b := (decodeU64LEList bs2).length
    let cap := (n - fiAlign64PadNat (bs1.length + bs2.length)) / 8
    ¬ ((readU64LE bs1 0).toNat = 0 ∧ a + b ≤ cap) →
    ¬ ((readU64LE bs1 0).toNat = 1 ∧ max a b + 1 ≤ cap) →
    ¬ ((readU64LE bs1 0).toNat = 2 ∧ 0 < a ∧ 0 < b ∧ a + b ≤ cap ∧
        (decodeU64LEList bs2)[b - 1]! ≠ 0#64) →
    BignumFiPost bs1 bs2 n 0#64 m := by
  intro _ _ _ h0 h1 h2; dsimp only [BignumFiPost]
  rw [ite_eq_left hb, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

private theorem div8_add1_lt {x : Nat} (hx : x < 2 ^ 64) : x / 8 + 1 < 2 ^ 64 :=
  Nat.add_lt_of_lt_sub (Nat.div_lt_of_lt_mul
    (Nat.lt_trans hx (by decide : 2 ^ 64 < 8 * (2 ^ 64 - 1))))

private def FiBnMeta (bs1 bs2 : List UInt8) (n : BitVec 64) : Prop :=
  (16 ≤ bs1.length ∧ (bs1.length - 16) % 8 = 0 ∧ bs2.length % 8 = 0 ∧
    fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat) ∧
  bs1.length + bs2.length + n.toNat < 2 ^ 64

section
variable {bs1 bs2 : List UInt8} {n : BitVec 64}
private theorem FiBnMeta.hb (pm : FiBnMeta bs1 bs2 n) :
    16 ≤ bs1.length ∧ (bs1.length - 16) % 8 = 0 ∧ bs2.length % 8 = 0 ∧
      fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat := by
  dsimp only [FiBnMeta] at pm; exact pm.1
private theorem FiBnMeta.hfit (pm : FiBnMeta bs1 bs2 n) :
    bs1.length + bs2.length + n.toNat < 2 ^ 64 := by
  dsimp only [FiBnMeta] at pm; exact pm.2
private theorem FiBnMeta.h12 (pm : FiBnMeta bs1 bs2 n) : bs1.length + bs2.length < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ n.toNat) pm.hfit
private theorem FiBnMeta.hbs1_lt (pm : FiBnMeta bs1 bs2 n) : bs1.length < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) pm.h12
private theorem FiBnMeta.hbs2_lt (pm : FiBnMeta bs1 bs2 n) : bs2.length < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pm.h12
private theorem FiBnMeta.hneed_lt (pm : FiBnMeta bs1 bs2 n) :
    (bs1.length - 16) / 8 + bs2.length / 8 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans (Nat.div_le_self _ 8) (Nat.sub_le _ 16))
    (Nat.div_le_self _ 8)) pm.h12
private theorem FiBnMeta.hna_lt (pm : FiBnMeta bs1 bs2 n) : (bs1.length - 16) / 8 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) pm.hneed_lt
private theorem FiBnMeta.hnb_lt (pm : FiBnMeta bs1 bs2 n) : bs2.length / 8 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pm.hneed_lt
private theorem FiBnMeta.hcap_lt (_ : FiBnMeta bs1 bs2 n) :
    (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ 8) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt)
private theorem FiBnMeta.ha_len (_ : FiBnMeta bs1 bs2 n) :
    (decodeU64LEList (FiHdr.payload bs1)).length = (bs1.length - 16) / 8 := by
  rw [decodeU64LEList_length]; simp [FiHdr.payload, fiHdrSize]
private theorem FiBnMeta.hb_len (_ : FiBnMeta bs1 bs2 n) :
    (decodeU64LEList bs2).length = bs2.length / 8 := decodeU64LEList_length bs2
private theorem FiBnMeta.ha_take (pm : FiBnMeta bs1 bs2 n) :
    (decodeU64LEList (FiHdr.payload bs1)).take (BitVec.ofNat 64 ((bs1.length - 16) / 8)).toNat =
      decodeU64LEList (FiHdr.payload bs1) := list_take_ofNat_len _ pm.ha_len pm.hna_lt
private theorem FiBnMeta.hb_take (pm : FiBnMeta bs1 bs2 n) :
    (decodeU64LEList bs2).take (BitVec.ofNat 64 (bs2.length / 8)).toNat = decodeU64LEList bs2 :=
  list_take_ofNat_len _ pm.hb_len pm.hnb_lt

section
variable {m : Mem 64}

private theorem bignumFi_mem_split {R : Mem 64 → Prop} (pm : FiBnMeta bs1 bs2 n)
    (hm : (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
      region (fiPtrOut bs1.length bs2.length) n.toNat ⋆ R) m) :
    ∃ outXs R_tail,
      outXs.length = (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8 ∧
      fiBnArrs bs1 bs2 outXs R_tail m := by
  let w := fiAlign64Bv (fiPtrOut bs1.length bs2.length)
  let avail := n.toNat - fiAlign64PadNat (bs1.length + bs2.length); let cap := avail / 8
  have hpo_nat : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold fiPtrOut; exact bv64_toNat_ofNat_lt pm.h12
  have hpay_len : (FiHdr.payload bs1).length = bs1.length - 16 := by simp [FiHdr.payload, fiHdrSize]
  have hav_eq : 8 * cap + avail % 8 = avail := Nat.div_add_mod avail 8
  have hav_le : avail ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt n.isLt)
  have hreg_split : region (fiPtrOut bs1.length bs2.length) n.toNat =
      (region (fiPtrOut bs1.length bs2.length) (fiAlign64PadNat (bs1.length + bs2.length)) ⋆
        (region w (8 * cap) ⋆ region (w + BitVec.ofNat 64 (8 * cap)) (avail % 8))) := by
    have h1 := region_align64_split (hpo_nat ▸ pm.hfit) (hpo_nat ▸ pm.hb.2.2.2)
    rw [hpo_nat] at h1
    rw [h1, show n.toNat - fiAlign64PadNat (bs1.length + bs2.length) = 8 * cap + avail % 8
      from hav_eq.symm, region_split (hav_eq.symm ▸ hav_le)]
  let R_tail : Mem 64 → Prop := bytes 0#64 (bs1.take 16) ⋆
    region (fiPtrOut bs1.length bs2.length) (fiAlign64PadNat (bs1.length + bs2.length)) ⋆
    region (w + BitVec.ofNat 64 (8 * cap)) (avail % 8) ⋆ R
  have hm_reg : (region w (8 * cap) ⋆ (array64 16#64 (decodeU64LEList (FiHdr.payload bs1)) ⋆
      array64 (fiPtr2 bs1.length) (decodeU64LEList bs2) ⋆ R_tail)) m := by
    rw [bytes_zero_split16 pm.hb.1 (Nat.le_of_lt pm.hbs1_lt),
      bytes_eq_array64_decode (a := 16#64) (hpay_len ▸ pm.hb.2.1)
        (hpay_len ▸ Nat.le_trans (Nat.sub_le _ 16) (Nat.le_of_lt pm.hbs1_lt)),
      bytes_eq_array64_decode (a := fiPtr2 bs1.length) pm.hb.2.2.1 (Nat.le_of_lt pm.hbs2_lt),
      hreg_split] at hm
    exact sep_cast hm (by dsimp only [R_tail]; ac_rfl)
  obtain ⟨bsOut, hOutLen, hm_sepOut⟩ := region_sep_elim hm_reg
  obtain ⟨outXs, hout_len, hout_arr⟩ :=
    region_to_array64 cap (Nat.le_trans (Nat.mul_div_le avail 8) hav_le) ⟨bsOut, hOutLen, rfl⟩
  refine ⟨outXs, R_tail, hout_len, ?_⟩; dsimp only [fiBnArrs]
  exact sep_cast (sep_mono (fun _ hf => by subst hf; exact hout_arr) hm_sepOut) (by ac_rfl)

section
variable {outXs : List (BitVec 64)} {R_tail : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

private theorem bignumFi_mul_branch (Γ : Env)
    (hMul : ∀ xs m Q X, bnMulSpec xs m Q X →
      Γ "bn_mul" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (pm : FiBnMeta bs1 bs2 n) (hop : (readU64LE bs1 0).toNat = 0)
    (hout_len : outXs.length = (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8)
    (hm_arrs : fiBnArrs bs1 bs2 outXs R_tail m) (hQ : fiBnPostQ bs1 bs2 n Q) :
    let na := (bs1.length - 16) / 8; let nb := bs2.length / 8
    let cap := (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8
    (BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = true →
      Q (0#64, ()) m) ∧
    (BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = false →
      fiCallPost Γ "bn_mul" [i64, i64, i64, i64, i64] [i64]
        (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length, BitVec.ofNat 64 nb,
          fiAlign64Bv (fiPtrOut bs1.length bs2.length), ()) m Q X (·.1)) := by
  intro na nb cap
  dsimp only [fiCallPost]; dsimp only [fiBnPostQ] at hQ; dsimp only [fiBnArrs] at hm_arrs
  have hna_nat := bv64_toNat_ofNat_lt pm.hna_lt; have hnb_nat := bv64_toNat_ofNat_lt pm.hnb_lt
  refine jnz_iff (cap < na + nb) (bv64_ult_ofNat_add_iff pm.hcap_lt pm.hneed_lt)
    (fun hShort => hQ 0#64 m (bignumFiPost_zero pm.hb
      (by rw [pm.ha_len, pm.hb_len]; exact fun h => Nat.not_le.mpr hShort h.2)
      (op_ne hop (by decide)) (op_ne hop (by decide))))
    (fun hOk => ?_)
  have hleOut : na + nb ≤ cap := Nat.le_of_not_lt hOk
  refine ⟨fun rs m' => BignumFiPost bs1 bs2 n.toNat rs.1 m', X, ?_,
    (fun ⟨rc, ⟨⟩⟩ m' hpost => hQ rc m' hpost), fun _ _ _ _ h => h⟩
  refine hMul _ m _ X ⟨_, _, outXs, R_tail,
    by rw [hna_nat, pm.ha_len]; exact Nat.le_refl _,
    by rw [hnb_nat, pm.hb_len]; exact Nat.le_refl _,
    by rw [hna_nat, hnb_nat, hout_len]; exact hleOut,
    by rw [hna_nat, hnb_nat]; exact pm.hneed_lt, hm_arrs,
    fun outXs' m' hlen' _ hval hm' => ?_⟩
  rw [pm.ha_take, pm.hb_take] at hval; dsimp only [BignumFiPost]
  rw [ite_eq_left pm.hb, ite_eq_left ⟨hop, by rw [pm.ha_len, pm.hb_len]; exact hleOut⟩]
  exact ⟨by rw [pm.ha_take, pm.hb_take], outXs',
    array64 16#64 (decodeU64LEList (FiHdr.payload bs1)) ⋆
      array64 (fiPtr2 bs1.length) (decodeU64LEList bs2) ⋆ R_tail,
    hlen'.trans hout_len, sep_cast hm' (by ac_rfl), hval⟩

private theorem bignumFi_add_branch (Γ : Env)
    (hAdd : ∀ xs m Q X, bnAddSpec xs m Q X →
      Γ "bn_add" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (pm : FiBnMeta bs1 bs2 n) (hop : (readU64LE bs1 0).toNat = 1)
    (hout_len : outXs.length = (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8)
    (hm_arrs : fiBnArrs bs1 bs2 outXs R_tail m) (hQ : fiBnPostQ bs1 bs2 n Q) :
    let na := (bs1.length - 16) / 8; let nb := bs2.length / 8
    let cap := (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8
    (BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + 1) = true → Q (0#64, ()) m) ∧
    (BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + 1) = false →
      (BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 nb + 1) = true → Q (0#64, ()) m) ∧
      (BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 nb + 1) = false →
        fiCallPost Γ "bn_add" [i64, i64, i64, i64, i64] [i64]
          (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length, BitVec.ofNat 64 nb,
            fiAlign64Bv (fiPtrOut bs1.length bs2.length), ()) m Q X (·.1))) := by
  intro na nb cap
  dsimp only [fiCallPost]; dsimp only [fiBnPostQ] at hQ; dsimp only [fiBnArrs] at hm_arrs
  have hna_nat := bv64_toNat_ofNat_lt pm.hna_lt; have hnb_nat := bv64_toNat_ofNat_lt pm.hnb_lt
  have ret0 : ¬ max (decodeU64LEList (FiHdr.payload bs1)).length
        (decodeU64LEList bs2).length + 1 ≤ cap → Q (0#64, ()) m :=
    fun h => hQ 0#64 m (bignumFiPost_zero pm.hb (op_ne hop (by decide))
      (fun x => h x.2) (op_ne hop (by decide)))
  refine jnz_iff (cap < na + 1) (bv64_ult_ofNat_add_iff pm.hcap_lt
      (div8_add1_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 16) pm.hbs1_lt)))
    (fun hBadA => ret0 (by
      rw [pm.ha_len, pm.hb_len]
      exact fun h => Nat.not_le.mpr hBadA (Nat.le_trans (Nat.add_le_add_right
        (Nat.le_max_left na nb) 1) h))) (fun hOkA => ?_)
  refine jnz_iff (cap < nb + 1) (bv64_ult_ofNat_add_iff pm.hcap_lt (div8_add1_lt pm.hbs2_lt))
    (fun hBadB => ret0 (by
      rw [pm.ha_len, pm.hb_len]
      exact fun h => Nat.not_le.mpr hBadB (Nat.le_trans (Nat.add_le_add_right
        (Nat.le_max_right na nb) 1) h))) (fun hOkB => ?_)
  have hleOut : max na nb + 1 ≤ cap := by
    by_cases h : na ≤ nb
    · exact (Nat.max_eq_right h).symm ▸ Nat.le_of_not_lt hOkB
    · exact (Nat.max_eq_left (Nat.le_of_not_le h)).symm ▸ Nat.le_of_not_lt hOkA
  refine ⟨fun rs m' => BignumFiPost bs1 bs2 n.toNat rs.1 m', X, ?_,
    (fun ⟨rc, ⟨⟩⟩ m' hpost => hQ rc m' hpost), fun _ _ _ _ h => h⟩
  refine hAdd _ m _ X ⟨_, _, outXs, R_tail,
    by rw [hna_nat, pm.ha_len]; exact Nat.le_refl _,
    by rw [hnb_nat, pm.hb_len]; exact Nat.le_refl _,
    by rw [hna_nat, hnb_nat, hout_len]; exact hleOut,
    by rw [hna_nat, hnb_nat]; exact Nat.lt_of_le_of_lt hleOut pm.hcap_lt, hm_arrs,
    fun outXs' m' hlen' _ hval hm' => ?_⟩
  rw [pm.ha_take, pm.hb_take] at hval; dsimp only [BignumFiPost]
  rw [ite_eq_left pm.hb, ite_eq_right (op_ne hop (by decide)),
    ite_eq_left ⟨hop, by rw [pm.ha_len, pm.hb_len]; exact hleOut⟩]
  exact ⟨by rw [pm.ha_take, pm.hb_take], outXs',
    array64 16#64 (decodeU64LEList (FiHdr.payload bs1)) ⋆
      array64 (fiPtr2 bs1.length) (decodeU64LEList bs2) ⋆ R_tail,
    hlen'.trans hout_len, sep_cast hm' (by ac_rfl), hval⟩

private theorem bignumFi_div_branch (Γ : Env)
    (hDiv : ∀ xs m Q X, bnDivModSpec xs m Q X →
      Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] [] xs m Q X)
    (pm : FiBnMeta bs1 bs2 n) (hop : (readU64LE bs1 0).toNat = 2)
    (hout_len : outXs.length = (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8)
    (hm_arrs : fiBnArrs bs1 bs2 outXs R_tail m) (hQ : fiBnPostQ bs1 bs2 n Q) :
    let w := fiAlign64Bv (fiPtrOut bs1.length bs2.length)
    let na := (bs1.length - 16) / 8; let nb := bs2.length / 8
    let cap := (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8
    (decide (BitVec.ofNat 64 na = 0) = true → Q (0#64, ()) m) ∧
    (decide (BitVec.ofNat 64 na = 0) = false →
      (decide (BitVec.ofNat 64 nb = 0) = true → Q (0#64, ()) m) ∧
      (decide (BitVec.ofNat 64 nb = 0) = false →
        (BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = true →
          Q (0#64, ()) m) ∧
        (BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = false →
          ∃ v,
            loadVal m i64 (fiPtr2 bs1.length +
              (BitVec.ofNat 64 nb - 1) <<< ((3 : BitVec 64).toNat % 64)) = some v ∧
            (decide (v = 0) = true → Q (0#64, ()) m) ∧
            (decide (v = 0) = false →
              fiCallPost Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] []
                (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length, BitVec.ofNat 64 nb, w,
                  w + BitVec.ofNat 64 na <<< ((3 : BitVec 64).toNat % 64), ())
                m Q X (fun _ => 1))))) := by
  intro w na nb cap
  dsimp only [fiCallPost]; dsimp only [fiBnPostQ] at hQ
  let aLimbs := decodeU64LEList (FiHdr.payload bs1); let bLimbs := decodeU64LEList bs2
  have hna_nat := bv64_toNat_ofNat_lt pm.hna_lt; have hnb_nat := bv64_toNat_ofNat_lt pm.hnb_lt
  have ret0 : ¬ (0 < aLimbs.length ∧ 0 < bLimbs.length ∧
      aLimbs.length + bLimbs.length ≤ cap ∧ bLimbs[bLimbs.length - 1]! ≠ 0#64) →
      Q (0#64, ()) m :=
    fun h => hQ 0#64 m (bignumFiPost_zero pm.hb (op_ne hop (by decide))
      (op_ne hop (by decide)) (fun x => h x.2))
  refine jnz_iff (na = 0) (by rw [bv64_eq_zero_iff, hna_nat])
    (fun hna0 => ret0 (by rw [pm.ha_len]; exact fun h => Nat.ne_of_gt h.1 hna0)) fun hna_nz => ?_
  refine jnz_iff (nb = 0) (by rw [bv64_eq_zero_iff, hnb_nat])
    (fun hnb0 => ret0 (by rw [pm.hb_len]; exact fun h => Nat.ne_of_gt h.2.1 hnb0)) fun hnb_nz => ?_
  refine jnz_iff (cap < na + nb) (bv64_ult_ofNat_add_iff pm.hcap_lt pm.hneed_lt)
    (fun hShort => ret0 (by
      rw [pm.ha_len, pm.hb_len]; exact fun h => Nat.not_le.mpr hShort h.2.2.1)) fun hOk => ?_
  have hna_pos : 0 < na := Nat.pos_of_ne_zero hna_nz
  have hnb_pos : 0 < nb := Nat.pos_of_ne_zero hnb_nz
  have hleOut : na + nb ≤ cap := Nat.le_of_not_lt hOk
  have hnb1 : BitVec.ofNat 64 nb - 1 = BitVec.ofNat 64 (nb - 1) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hnb_nat]; exact hnb_pos)), hnb_nat,
      show (1 : BitVec 64).toNat = 1 from rfl,
      bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le nb 1) pm.hnb_lt)])
  have hnb1_mem : nb - 1 < bLimbs.length := pm.hb_len.symm ▸ Nat.sub_lt hnb_pos Nat.one_pos
  have hld_top := loadVal_array64 (i := nb - 1) hnb1_mem
    (by dsimp only [fiBnArrs] at hm_arrs; exact sep_cast hm_arrs (by ac_rfl) :
      (array64 (fiPtr2 bs1.length) bLimbs ⋆ (array64 16#64 aLimbs ⋆ array64 w outXs ⋆ R_tail)) m)
  rw [← (by rw [hnb1]; exact bv64_shl3 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.sub_le _ 1))
    (Nat.lt_of_le_of_lt (Nat.mul_div_le _ 8) pm.hbs2_lt)) :
      (BitVec.ofNat 64 nb - 1) <<< ((3 : BitVec 64).toNat % 64) =
        BitVec.ofNat 64 (8 * (nb - 1)))] at hld_top
  refine ⟨bLimbs[nb - 1]'hnb1_mem, hld_top, ?_⟩
  refine jnz_iff (bLimbs[nb - 1]! = 0#64)
    (by rw [decide_eq_true_eq, getElem!_pos bLimbs (nb - 1) hnb1_mem]; exact Iff.rfl)
    (fun htop0 => ret0 (fun h => by rw [pm.hb_len] at h; exact h.2.2.2 htop0)) fun htop_nz => ?_
  let qXs := outXs.take na; let rXs := outXs.drop na
  have hq_len : qXs.length = na :=
    List.length_take_of_le (hout_len ▸ Nat.le_trans (Nat.le_add_right na nb) hleOut)
  have hm_div : (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆
      array64 w qXs ⋆ array64 (w + BitVec.ofNat 64 (8 * na)) rXs ⋆ R_tail) m := by
    dsimp only [fiBnArrs] at hm_arrs
    rw [(List.take_append_drop na outXs).symm, array64_append w qXs rXs, hq_len] at hm_arrs
    exact sep_cast hm_arrs (by ac_rfl)
  rw [bv64_shl3 (Nat.lt_of_le_of_lt (Nat.mul_div_le (bs1.length - 16) 8)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ 16) pm.hbs1_lt))]
  refine ⟨fun _ m' => BignumFiPost bs1 bs2 n.toNat 1#64 m', X, ?_,
    (fun ⟨⟩ m' hpost => hQ 1#64 m' hpost), fun _ _ _ _ h => h⟩
  refine hDiv _ m _ X ⟨aLimbs, bLimbs, qXs, rXs, R_tail, hna_nat ▸ hna_pos, hnb_nat ▸ hnb_pos,
    by rw [hna_nat, pm.ha_len]; exact Nat.le_refl _,
    by rw [hnb_nat, pm.hb_len]; exact Nat.le_refl _,
    by rw [hna_nat, hq_len]; exact Nat.le_refl _,
    by rw [hnb_nat, List.length_drop, hout_len]; exact Nat.le_sub_of_add_le' hleOut,
    hnb_nat ▸ htop_nz, hm_div, fun qXs' rXs' m' hql' hrl' hqv hrv hm' => ?_⟩
  rw [pm.ha_take, pm.hb_take, list_take_ofNat_len qXs' (hql'.trans hq_len) pm.hna_lt] at hqv
  rw [pm.ha_take, pm.hb_take, hnb_nat] at hrv; dsimp only [BignumFiPost]
  rw [ite_eq_left pm.hb, ite_eq_right (op_ne hop (by decide)), ite_eq_right (op_ne hop (by decide)),
    ite_eq_left ⟨hop, pm.ha_len ▸ hna_pos, pm.hb_len ▸ hnb_pos,
      by rw [pm.ha_len, pm.hb_len]; exact hleOut, pm.hb_len ▸ htop_nz⟩]
  have hsep : (array64 w qXs' ⋆ array64 (w + BitVec.ofNat 64 (8 * ((bs1.length - 16) / 8))) rXs' ⋆
      (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail)) m' :=
    sep_cast hm' (by ac_rfl)
  rw [← pm.ha_len] at hsep
  exact ⟨rfl, qXs', rXs', _, pm.ha_len ▸ hql'.trans hq_len,
    pm.ha_len ▸ hrl'.trans (by rw [List.length_drop, hout_len]), hsep, hqv, pm.hb_len ▸ hrv⟩

end
end
end

private theorem bignumFi_wp (Γ : Env)
    (hMul : ∀ xs m Q X, bnMulSpec xs m Q X →
      Γ "bn_mul" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hAdd : ∀ xs m Q X, bnAddSpec xs m Q X →
      Γ "bn_add" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hDiv : ∀ xs m Q X, bnDivModSpec xs m Q X →
      Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, bignumFiSpec xs m Q X → Func.wp Γ bignumFiFn.body xs m Q X := by
  rintro ⟨_, _, _, _, _, n, ⟨⟩⟩ m Q X ⟨bs1, bs2, R, rfl, rfl, rfl, rfl, rfl, hfit, hm, hQ⟩
  have h12 := Nat.lt_of_le_of_lt (Nat.le_add_right _ n.toNat) hfit
  have hbs1_lt := Nat.lt_of_le_of_lt (Nat.le_add_right _ bs2.length) h12
  have hbs2_lt := Nat.lt_of_le_of_lt (Nat.le_add_left _ bs1.length) h12
  have hpo_nat : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold fiPtrOut; exact bv64_toNat_ofNat_lt h12
  have hpo_fit : (fiPtrOut bs1.length bs2.length).toNat + n.toNat < 2 ^ 64 := hpo_nat ▸ hfit
  unfold Func.wp bignumFiFn
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, liftCmp, CmpOp.evalBits, lift2, i64, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine jnz_iff (bs1.length < 16)
    (by rw [BitVec.ult, decide_eq_true_eq, bv64_toNat_ofNat_lt hbs1_lt]; rfl)
    (fun hlt => hQ 0#64 m (bignumFiPost_zero_badBase (fun hb => Nat.not_le.mpr hlt hb.1)))
    fun hge => ?_
  have h16 : 16 ≤ bs1.length := Nat.le_of_not_lt hge
  have hb1_lt : bs1.length - 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ 16) hbs1_lt
  rw [show (16 : BitVec 64) = 16#64 from rfl, bv64_sub16_ofNat h16 hbs1_lt]
  refine jnz_iff ((bs1.length - 16) % 8 ≠ 0) (bv64_and7_ne_zero_iff hb1_lt)
    (fun hbad1 => hQ 0#64 m (bignumFiPost_zero_badBase (fun hb => hbad1 hb.2.1))) fun hnot1 => ?_
  refine jnz_iff (bs2.length % 8 ≠ 0) (bv64_and7_ne_zero_iff hbs2_lt)
    (fun hbad2 => hQ 0#64 m (bignumFiPost_zero_badBase (fun hb => hbad2 hb.2.2.1))) fun hnot2 => ?_
  rw [show ((fiPtrOut bs1.length bs2.length + 63) &&& 18446744073709551552) =
      fiAlign64Bv (fiPtrOut bs1.length bs2.length) from rfl]
  refine jnz_iff (n.toNat < fiAlign64PadNat (bs1.length + bs2.length)) (by
      have hiff := fiAlign64Bv_sub_le_iff hpo_fit; rw [hpo_nat] at hiff
      rw [BitVec.ult, decide_eq_true_eq]
      exact ⟨fun h => Nat.lt_of_not_le fun hle => Nat.not_le.mpr h (hiff.mpr hle),
        fun h => Nat.lt_of_not_le fun hle => Nat.not_le.mpr h (hiff.mp hle)⟩)
    (fun hbadn => hQ 0#64 m (bignumFiPost_zero_badBase (fun hb => Nat.not_le.mpr hbadn hb.2.2.2)))
    fun hokn => ?_
  have hpad : fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat := Nat.le_of_not_lt hokn
  have pm : FiBnMeta bs1 bs2 n := show FiBnMeta bs1 bs2 n from
    ⟨⟨h16, Classical.not_not.mp hnot1, Classical.not_not.mp hnot2, hpad⟩, hfit⟩
  have hsub_pad : n - (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
      fiPtrOut bs1.length bs2.length) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) := by
    rw [← hpo_nat]
    exact bv64_sub_pad_of_le hpo_fit ((fiAlign64Bv_sub_le_iff hpo_fit).mpr (hpo_nat ▸ hpad))
  have hm_top : (bytes 0#64 bs1 ⋆ (bytes (fiPtr2 bs1.length) bs2 ⋆
      region (fiPtrOut bs1.length bs2.length) n.toNat ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hld_op := loadVal_bytes_u64_zero_readU64LE (base := 0#64) (bs := bs1)
    (Nat.le_trans (by decide) h16) (Nat.le_of_lt hbs1_lt) hm_top
  obtain ⟨outXs, R_tail, hout_len, hm_arrs⟩ := bignumFi_mem_split pm hm
  refine ⟨readU64LE bs1 0, hld_op, ?_⟩
  rw [hsub_pad, bv64_ofNat_lshr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt),
    bv64_ofNat_lshr3 hb1_lt, bv64_ofNat_lshr3 hbs2_lt,
    show (0#64 : BitVec 64) + 16#64 = 16#64 from rfl]
  have hQ' : fiBnPostQ bs1 bs2 n Q := hQ
  refine jnz_iff ((readU64LE bs1 0).toNat = 0) (bv64_eq_ofNat_iff _ (by decide))
    (fun hop0 => by exact bignumFi_mul_branch Γ hMul pm hop0 hout_len hm_arrs hQ') fun hne0 => ?_
  refine jnz_iff ((readU64LE bs1 0).toNat = 1) (bv64_eq_ofNat_iff _ (by decide))
    (fun hop1 => by exact bignumFi_add_branch Γ hAdd pm hop1 hout_len hm_arrs hQ') fun hne1 => ?_
  refine jnz_iff ((readU64LE bs1 0).toNat = 2) (bv64_eq_ofNat_iff _ (by decide))
    (fun hop2 => by exact bignumFi_div_branch Γ hDiv pm hop2 hout_len hm_arrs hQ')
    fun hne2 => hQ 0#64 m (bignumFiPost_zero pm.hb (fun h => hne0 h.1) (fun h => hne1 h.1)
      (fun h => hne2 h.1))

private theorem bignumFiEnv_core {f : Sym} {as rs : List Ty} (hne : f ≠ "bignum_fi")
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : rtC0CoreEnv f as rs xs m Q X) : bignumFiEnv f as rs xs m Q X := by
  unfold bignumFiEnv; rw [ite_eq_right hne]; exact h

/-- `ModuleOk` witness for `81`-fn `bignumFiMod`. -/
public theorem bignumFiMod_ok : ModuleOk bignumFiEnv bignumFiMod := by
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · change (rtC0CoreMod.fns.map Fn.name ++ [bignumFiFn.name] ++ []).Nodup
    rw [List.append_nil, List.nodup_append]
    exact ⟨by
        have h := rtC0CoreMod_moduleOk.nodup
        simpa [Module.namesNodup, Module.names, show rtC0CoreMod.externs = [] from rfl] using h,
      by simp, fun a ha b hb hab => by
        simp only [List.mem_singleton] at hb; subst hb; subst hab; exact bignum_fi_fresh ha⟩
  · change rtC0CoreMod.fns ++ [bignumFiFn] = pre ++ fn :: post at hsplit
    rcases split_snoc_elem hsplit with ⟨post₁, hcore, _⟩ | ⟨rfl, rfl, rfl⟩
    · have hfnOk := rtC0CoreMod_moduleOk.fnsOk pre fn post₁ hcore
      have hne : fn.name ≠ "bignum_fi" :=
        fun heq => bignum_fi_fresh (heq ▸ List.mem_map_of_mem (hcore ▸ by simp))
      refine ⟨hfnOk.1, hfnOk.2.1, fun xs m Q X hs => ?_⟩
      change bignumFiEnv fn.name fn.as fn.rs xs m Q X at hs
      unfold bignumFiEnv at hs; rw [ite_eq_right hne] at hs
      refine wp_env_agree_of_callsOk
        (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hfnOk.2.1 (fun g as bs hg ys m' P' E hG => ?_) m (hfnOk.2.2 xs m Q X hs)
      rw [show rtC0CoreMod.externs = [] from rfl, List.map_nil, List.append_nil] at hg
      obtain ⟨fn', hfn', hsig'⟩ := List.mem_map.mp
        (show (g, as, bs) ∈ rtC0CoreMod.fns.map Fn.sig from hcore ▸ List.map_append ▸
          List.mem_append_left _ hg)
      exact bignumFiEnv_core (fun heq => bignum_fi_fresh
        (heq ▸ List.mem_map.mpr ⟨fn', hfn', congrArg Prod.fst hsig'⟩)) hG
    · refine ⟨bignumFi_wf, bignumFi_callsOk, fun xs m Q X hs => ?_⟩
      change bignumFiEnv "bignum_fi" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X at hs
      unfold bignumFiEnv at hs; rw [ite_eq_left rfl] at hs
      exact bignumFi_wp _
        (fun _ _ _ _ hy => bignumFiEnv_core (by decide)
          (has_bn_mul rtC0CoreEnv_sat_bignum _ _ _ _ hy))
        (fun _ _ _ _ hy => bignumFiEnv_core (by decide)
          (has_bn_add rtC0CoreEnv_sat_bignum _ _ _ _ hy))
        (fun _ _ _ _ hy => bignumFiEnv_core (by decide)
          (has_bn_divmod rtC0CoreEnv_sat_bignum _ _ _ _ hy)) xs m Q X hs.2

/-- `Spec6At` contract for `bignumFiMod` at base-0 `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem bignumFi_spec6At :
    Spec6At bignumFiEnv bignumFiMod bignumFiFn (fun _ _ _ => True)
      (fun bs1 bs2 n rc m' => BignumFiPost bs1 bs2 n rc m') := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : bignumFiFn ∈ bignumFiMod.fns := List.mem_append_right _ List.mem_cons_self
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (Nat.le_of_lt hfit)
  have hn : (BitVec.ofNat 64 n).toNat = n :=
    bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  refine bignumFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem), ?_⟩
  change bignumFiEnv "bignum_fi" [i64, i64, i64, i64, i64, i64] [i64]
    (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    (fun r m' => BignumFiPost bs1 bs2 n r.1 m') (fun _ _ _ _ => False)
  unfold bignumFiEnv; rw [ite_eq_left rfl]
  exact ⟨⟨rfl, rfl⟩, bs1, bs2, emp, rfl, rfl, rfl, rfl, rfl,
    by rw [hn]; exact hfit, by rw [hn, sep_emp]; exact hm, fun rc m' h => by rw [hn] at h; exact h⟩

/-- Raw (un-prepassed) runtime `Verified6` bundle for `bignumFiMod`. -/
@[expose] public def bignumFi_verified6 {P : Prog}
    (hc : FastInterp.compile bignumFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec bignumFiMod_ok rfl
    (List.mem_append_right _ List.mem_cons_self) bignumFi_spec6At hc

/-! ## 2. FI-Tuned `InlPlan` & Verified `fiPrepass` Constructors (`bignumFiPlan`) -/

/-- FastInterp-tuned acyclic `InlPlan` for `bignumFiMod`, eliminating hot helper calls inside
inner loops (notably `bn_cmp_fixed` called `64 * na` times per `bn_divmod` and `bn_trim` /
`bn_zero` / `bn_copy` across `bn_mul`, `bn_add`, and `rtC0CoreMod` helpers). -/
@[expose] public def bignumFiPlan : InlPlan :=
  [ ("bn_nat_from_limbs", ["bn_trim", "bn_copy"])
  , ("bn_int_from_limbs", ["bn_trim", "bn_copy"])
  , ("bn_load_nat", ["bn_copy"])
  , ("bn_load_int", ["bn_copy"])
  , ("bn_cmp", ["bn_trim", "bn_cmp_fixed"])
  , ("bn_add", ["bn_trim"])
  , ("bn_add_one", ["bn_trim"])
  , ("bn_sub", ["bn_trim"])
  , ("bn_sub_one", ["bn_trim"])
  , ("bn_mul", ["bn_zero", "bn_trim"])
  , ("bn_bitwise", ["bn_trim"])
  , ("bn_shl", ["bn_zero", "bn_copy", "bn_trim"])
  , ("bn_shr", ["bn_copy", "bn_trim"])
  , ("bn_divmod", ["bn_zero", "bn_cmp_fixed"])
  , ("bn_nat_pow", ["bn_nat_len", "bn_copy"])
  , ("bn_nat_gcd", ["bn_nat_len", "bn_require_scratch", "bn_copy", "bn_trim"])
  , ("lcnf_nat_arith", ["bn_nat_len", "bn_require_scratch"])
  , ("lcnf_nat_bits", ["bn_trim", "bn_nat_len", "bn_require_scratch"])
  , ("lcnf_int_conv", ["bn_nat_len", "bn_require_scratch", "bn_int_len"])
  , ("lcnf_int_addsub_cmp", ["bn_int_len", "bn_require_scratch"])
  , ("lcnf_int_muldiv", ["bn_int_len", "bn_require_scratch", "bn_copy", "bn_trim"])
  ]

/-- Parametric `fiPrepass plan bignumFiMod` module builder. -/
@[expose] public def bignumFiOptModOf (plan : InlPlan) : Module :=
  fiPrepass plan bignumFiMod

/-- Concrete `81`-function BigNum module optimized by `fiPrepass bignumFiPlan`. -/
@[expose] public def bignumFiOptMod : Module :=
  fiPrepass bignumFiPlan bignumFiMod

/-- Parametric runtime-compiled `Verified6` bundle from any pre-bound
`M' = fiPrepass plan bignumFiMod`. -/
@[expose] public def bignumFiOpt_verified6_of_plan (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan bignumFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq (M' := M') plan hEq bignumFiMod_ok rfl
    (List.mem_append_right _ List.mem_cons_self) bignumFi_spec6At hc

/-- Concrete runtime-compiled `Verified6` bundle from any pre-bound
`M' = fiPrepass bignumFiPlan bignumFiMod` (zero recomputation of `fiPrepass`). -/
@[expose] public def bignumFiOpt_verified6_of {M' : Module}
    (hEq : M' = fiPrepass bignumFiPlan bignumFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  bignumFiOpt_verified6_of_plan bignumFiPlan hEq hc

/-- Concrete runtime-compiled `Verified6` bundle directly for `bignumFiOptMod`. -/
@[expose] public def bignumFiOpt_verified6 {P : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok P) : Verified6 :=
  bignumFiOpt_verified6_of rfl hc

/-- End-to-end exact postcondition of `runFastInterpRc` on `bignumFiOptMod`. -/
public theorem bignumFiOpt_runFastInterpRc_sound {P : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    ∃ m' : Mem 64,
      BignumFiPost bs1.data.toList bs2.data.toList n
        (runFastInterpRc (bignumFiOpt_verified6 hc) bs1 bs2 n trivial hFit).toBitVec m' := by
  obtain ⟨_, m', _, _, hpost⟩ :=
    runFastInterpRc_post (bignumFiOpt_verified6 hc) bs1 bs2 n trivial hFit
  exact ⟨m', hpost⟩

/-- End-to-end zero-copy `runFastInterpWith` soundness on `bignumFiOptMod`. -/
public theorem bignumFiOpt_runFastInterpWith_sound {P : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith (bignumFiOpt_verified6 hc) bs1 bs2 n trivial hFit
      (fun rc mem' => ∃ m' : Mem 64,
        BignumFiPost bs1.data.toList bs2.data.toList n rc.toBitVec m' ∧
        mem'.size = bs1.size + bs2.size + n) := by
  obtain ⟨rc, mem', m', heq, hmSz, _, hpost⟩ :=
    runFastInterpWith_sound (bignumFiOpt_verified6 hc) bs1 bs2 n trivial hFit
      (fun rc mem' => ∃ m' : Mem 64,
        BignumFiPost bs1.data.toList bs2.data.toList n rc.toBitVec m' ∧
        mem'.size = bs1.size + bs2.size + n)
  rw [heq]
  exact ⟨m', hpost, hmSz⟩

/-- Concrete runtime-compiled `Verified6` bundle from any pre-bound
`M' = fiPrepassNoInl bignumFiMod`. -/
@[expose] public def bignumFiOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl bignumFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq bignumFiMod_ok rfl
    (List.mem_append_right _ List.mem_cons_self) bignumFi_spec6At hc

/-- `Pack64` exact postcondition soundness on `bignumFiOptMod`. -/
public theorem bignumFiOpt_runFastInterpPackedRc_sound {P : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok P)
    (pp : PackedProg := (bignumFiOpt_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    ∃ m' : Mem 64,
      BignumFiPost bs1.data.toList bs2.data.toList n
        (runFastInterpPackedRc (bignumFiOpt_verified6 hc) pp bs1 bs2 n trivial hFit).toBitVec
        m' := by
  have heq := runFastInterpPackedRc_eq (bignumFiOpt_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact bignumFiOpt_runFastInterpRc_sound hc bs1 bs2 n hFit

/-- `Pack64` zero-copy `runFastInterpPackedWith` soundness on `bignumFiOptMod`. -/
public theorem bignumFiOpt_runFastInterpPackedWith_sound {P : Prog}
    (hc : FastInterp.compile bignumFiOptMod = .ok P)
    (pp : PackedProg := (bignumFiOpt_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpPackedWith (bignumFiOpt_verified6 hc) pp bs1 bs2 n trivial hFit
      (fun rc mem' => ∃ m' : Mem 64,
        BignumFiPost bs1.data.toList bs2.data.toList n rc.toBitVec m' ∧
        mem'.size = bs1.size + bs2.size + n) := by
  have heq := runFastInterpPackedWith_eq (bignumFiOpt_verified6 hc) pp bs1 bs2 n trivial hFit
    (fun rc mem' => ∃ m' : Mem 64,
      BignumFiPost bs1.data.toList bs2.data.toList n rc.toBitVec m' ∧
      mem'.size = bs1.size + bs2.size + n)
  rw [heq]
  exact bignumFiOpt_runFastInterpWith_sound hc bs1 bs2 n hFit

/-- Parallel `Task.spawn` `Verified6` constructor for `bignumFiMod` via `fiPrepassPar` +
`compilePar`. -/
@[expose] public def bignumFiOpt_verified6_par
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold)
    {P : Prog}
    (hc : compilePar (fiPrepassPar bignumFiPlan bignumFiMod workers threshold) workers threshold =
      .ok P) : Verified6 :=
  Verified6.ofPrepassPar bignumFiPlan bignumFiMod_ok rfl
    (List.mem_append_right _ List.mem_cons_self) bignumFi_spec6At workers threshold hc

/-- Recognize verified counted carry-chain BigNum limb-loop kernels (`LimbKernel`) in any
compiled `bignumFiOptMod` bytecode program `P`. -/
@[expose] public def bignumFiOpt_limbKernels (P : Prog) : Array (Nat × LimbKernelDesc) :=
  recognizeProgLimbKernels P

end LeanQbe.T.Examples.FastInterp
