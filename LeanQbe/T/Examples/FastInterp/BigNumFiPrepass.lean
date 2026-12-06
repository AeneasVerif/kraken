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

private theorem decodeU64LEList_length : ∀ (bs : List UInt8),
    (decodeU64LEList bs).length = bs.length / 8
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => by simp [decodeU64LEList]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => by
    simp [decodeU64LEList, decodeU64LEList_length rest]; omega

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

private theorem bytes_eq_array64_decode_aux (k : Nat) (a : BitVec 64) (bs : List UInt8)
    (hlen : bs.length = 8 * k) (h64 : 8 * k ≤ 2 ^ 64) :
    bytes a bs = array64 a (decodeU64LEList bs) := by
  induction k generalizing a bs with
  | zero =>
    have hbs : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hbs
    simp only [bytes, decodeU64LEList, array64_nil]
    rw [eq_nil_At a]
  | succ k ih =>
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
        ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals
      try (simp only [List.length_cons, List.length_nil] at hlen; omega)
    let bs1 : List UInt8 := [b0, b1, b2, b3, b4, b5, b6, b7]
    have h1 : bs1.length = 8 := rfl
    have hr : rest.length = 8 * k := by simp only [List.length_cons] at hlen; omega
    have hcat : bs1 ++ rest = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := rfl
    have hih := ih (a + 8#64) rest hr (by omega)
    let v : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    have hv : Int.toBytes 8 v.toInt = bs1 := by
      dsimp only [v]; rw [toBytes_ofInt64_eq, ← h1, Int.toBytes_ofBytes_all]
    have hcell : bytes a bs1 = cell64 a v := by unfold bytes cell64; rw [hv]
    have hsep : bytes a (bs1 ++ rest) = (bytes a bs1 ⋆ bytes (a + 8#64) rest) := by
      unfold bytes
      rw [eq_append_At a bs1 rest (by rw [h1, hr]; omega), h1]
    conv => lhs; rw [← hcat, hsep, hcell, hih]
    rfl

private theorem bytes_eq_array64_decode {a : BitVec 64} {bs : List UInt8}
    (h8 : bs.length % 8 = 0) (h64 : bs.length ≤ 2 ^ 64) :
    bytes a bs = array64 a (decodeU64LEList bs) :=
  bytes_eq_array64_decode_aux (bs.length / 8) a bs (by omega) (by omega)

private theorem bv64_and7_eq_zero_iff (x : BitVec 64) :
    (x &&& 7 = 0) ↔ x.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  change (x.toNat &&& (2 ^ 3 - 1)) = 0 ↔ x.toNat % 8 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_lshr3 (x : BitVec 64) :
    x >>> ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (x.toNat / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp [Nat.mod_eq_of_lt (show x.toNat / 8 < 2 ^ 64 by have := x.isLt; omega)]

private theorem bv64_shl3 {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (3 : BitVec 64).toNat % 64 = 3 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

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

private theorem split_snoc_elem {α : Type _} :
    ∀ {xs pre post : List α} {a fn : α},
      xs ++ [a] = pre ++ fn :: post →
      (∃ post₁, xs = pre ++ fn :: post₁ ∧ post = post₁ ++ [a]) ∨
      (pre = xs ∧ fn = a ∧ post = [])
  | [], [], [], a, fn, h => by simp at h; exact Or.inr ⟨rfl, h.symm, rfl⟩
  | [], _ :: _, _, _, _, h => by have := congrArg List.length h; simp at this
  | [], [], _ :: _, _, _, h => by have := congrArg List.length h; simp at this
  | _ :: xs, [], _, _, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨xs, by rw [h.1]; rfl, h.2.symm⟩
  | _ :: xs, _ :: pre, post, a, fn, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases split_snoc_elem h.2 with ⟨post₁, hxs, hpost⟩ | ⟨hpre, hfn, hpost⟩
    · exact Or.inl ⟨post₁, by rw [h.1, hxs]; rfl, hpost⟩
    · exact Or.inr ⟨by rw [h.1, hpre], hfn, hpost⟩

private theorem bignumFi_wp (Γ : Env)
    (hMul : ∀ xs m Q X, bnMulSpec xs m Q X →
      Γ "bn_mul" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hAdd : ∀ xs m Q X, bnAddSpec xs m Q X →
      Γ "bn_add" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hDiv : ∀ xs m Q X, bnDivModSpec xs m Q X →
      Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, bignumFiSpec xs m Q X → Func.wp Γ bignumFiFn.body xs m Q X := by
  rintro ⟨_, _, _, _, _, n, ⟨⟩⟩ m Q X ⟨bs1, bs2, R, rfl, rfl, rfl, rfl, rfl, hfit, hm, hQ⟩
  have hbs1_lt : bs1.length < 2 ^ 64 := by omega
  have hbs2_lt : bs2.length < 2 ^ 64 := by omega
  have hpo_nat : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpo_fit : (fiPtrOut bs1.length bs2.length).toNat + n.toNat < 2 ^ 64 := by
    rw [hpo_nat]; exact hfit
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs1_lt]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs2_lt]
  unfold Func.wp bignumFiFn
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, liftCmp, CmpOp.evalBits, lift2,
    i64, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = true at hlt
    rw [BitVec.ult, decide_eq_true_eq, hlen1,
      show (16#64 : BitVec 64).toNat = 16 from rfl] at hlt
    exact hQ 0#64 m (by
      dsimp only [BignumFiPost]; rw [ite_eq_right (fun h => by omega)])
  · change BitVec.ult (BitVec.ofNat 64 bs1.length) 16#64 = false at hge
    rw [BitVec.ult, decide_eq_false_iff_not, hlen1,
      show (16#64 : BitVec 64).toNat = 16 from rfl] at hge
    have h16 : 16 ≤ bs1.length := by omega
    have hb1_eq : BitVec.ofNat 64 bs1.length - 16 = BitVec.ofNat 64 (bs1.length - 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlen1]; exact h16)), hlen1,
        show (16 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hb1_nat : (BitVec.ofNat 64 bs1.length - 16).toNat = bs1.length - 16 := by
      rw [hb1_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun hbad1 => ?_, fun hok1 => ?_⟩
    · rw [decide_eq_true_eq, ne_eq, bv64_and7_eq_zero_iff, hb1_nat] at hbad1
      exact hQ 0#64 m (by
        dsimp only [BignumFiPost]; rw [ite_eq_right (fun h => hbad1 h.2.1)])
    · rw [decide_eq_false_iff_not, ne_eq, Classical.not_not,
        bv64_and7_eq_zero_iff, hb1_nat] at hok1
      refine ⟨fun hbad2 => ?_, fun hok2 => ?_⟩
      · rw [decide_eq_true_eq, ne_eq, bv64_and7_eq_zero_iff, hlen2] at hbad2
        exact hQ 0#64 m (by
          dsimp only [BignumFiPost]; rw [ite_eq_right (fun h => hbad2 h.2.2.1)])
      · rw [decide_eq_false_iff_not, ne_eq, Classical.not_not,
          bv64_and7_eq_zero_iff, hlen2] at hok2
        have hw_def : ((fiPtrOut bs1.length bs2.length + 63) &&& 18446744073709551552) =
            fiAlign64Bv (fiPtrOut bs1.length bs2.length) := rfl
        rw [hw_def]
        refine ⟨fun hbadn => ?_, fun hokn => ?_⟩
        · change BitVec.ult n (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length) = true at hbadn
          rw [BitVec.ult, decide_eq_true_eq] at hbadn
          have hiff := fiAlign64Bv_sub_le_iff hpo_fit
          have hnot : ¬ fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat := by
            rw [← hpo_nat]; omega
          exact hQ 0#64 m (by
            dsimp only [BignumFiPost]; rw [ite_eq_right (fun h => hnot h.2.2.2)])
        · change BitVec.ult n (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length) = false at hokn
          rw [BitVec.ult, decide_eq_false_iff_not] at hokn
          have hle : (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length).toNat ≤ n.toNat := by omega
          have hpad_po : fiAlign64PadNat (fiPtrOut bs1.length bs2.length).toNat ≤ n.toNat :=
            (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
          have hpad : fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat := by
            simpa [hpo_nat] using hpad_po
          have hsub_pad : n - (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length) =
              BitVec.ofNat 64 (n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) := by
            have hsn := fiAlign64Bv_sub_toNat_of_le hpo_fit hle
            have hleb : fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
                fiPtrOut bs1.length bs2.length ≤ n := BitVec.le_def.mpr hle
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le hleb, hsn, hpo_nat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := n.isLt; omega)]
          have hpay_len : (FiHdr.payload bs1).length = bs1.length - 16 := by
            simp [FiHdr.payload, fiHdrSize]
          have hpay_len8 : (FiHdr.payload bs1).length % 8 = 0 := by rw [hpay_len]; exact hok1
          let na := (bs1.length - 16) / 8
          let nb := bs2.length / 8
          let aLimbs := decodeU64LEList (FiHdr.payload bs1)
          let bLimbs := decodeU64LEList bs2
          have ha_len : aLimbs.length = na := by
            dsimp only [aLimbs, na]; rw [decodeU64LEList_length, hpay_len]
          have hb_len : bLimbs.length = nb := decodeU64LEList_length bs2
          have hcap_val : ((n - (fiAlign64Bv (fiPtrOut bs1.length bs2.length) -
              fiPtrOut bs1.length bs2.length)) >>> ((3 : BitVec 64).toNat % 64)) =
              BitVec.ofNat 64 ((n.toNat - fiAlign64PadNat (bs1.length + bs2.length)) / 8) := by
            rw [hsub_pad, bv64_lshr3, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := n.isLt; omega)]
          have hna_val : ((BitVec.ofNat 64 bs1.length - 16) >>> ((3 : BitVec 64).toNat % 64)) =
              BitVec.ofNat 64 ((bs1.length - 16) / 8) := by
            rw [hb1_eq, bv64_lshr3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnb_val : (BitVec.ofNat 64 bs2.length >>> ((3 : BitVec 64).toNat % 64)) =
              BitVec.ofNat 64 (bs2.length / 8) := by rw [bv64_lshr3, hlen2]
          let w := fiAlign64Bv (fiPtrOut bs1.length bs2.length)
          let avail := n.toNat - fiAlign64PadNat (bs1.length + bs2.length)
          let cap := avail / 8
          have hcap_lt : cap < 2 ^ 64 := by
            dsimp only [cap, avail]; have := n.isLt; omega
          have hcap_nat : (BitVec.ofNat 64 cap).toNat = cap := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
          have hna_nat : (BitVec.ofNat 64 na).toNat = na := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hnb_nat : (BitVec.ofNat 64 nb).toNat = nb := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hm_top : (bytes 0#64 bs1 ⋆ (bytes (fiPtr2 bs1.length) bs2 ⋆
              region (fiPtrOut bs1.length bs2.length) n.toNat ⋆ R)) m :=
            sep_cast hm (by ac_rfl)
          have hld_op := loadVal_bytes_u64_zero_readU64LE (base := 0#64) (bs := bs1)
            (by omega) (by omega) hm_top
          refine ⟨readU64LE bs1 0, hld_op, ?_⟩
          have hreg_split : region (fiPtrOut bs1.length bs2.length) n.toNat =
              (region (fiPtrOut bs1.length bs2.length)
                (fiAlign64PadNat (bs1.length + bs2.length)) ⋆
                (region w (8 * cap) ⋆ region (w + BitVec.ofNat 64 (8 * cap)) (avail % 8))) := by
            have h1 := region_align64_split hpo_fit hpad_po
            rw [hpo_nat] at h1
            have h2 : n.toNat - fiAlign64PadNat (bs1.length + bs2.length) =
                8 * cap + avail % 8 := by
              dsimp [avail, cap]; omega
            conv =>
              lhs
              rw [h1, h2, region_split (n1 := 8 * cap) (n2 := avail % 8) (by dsimp [cap]; omega)]
          let R_tail : Mem 64 → Prop :=
            bytes 0#64 (bs1.take 16) ⋆
              region (fiPtrOut bs1.length bs2.length) (fiAlign64PadNat (bs1.length + bs2.length)) ⋆
              region (w + BitVec.ofNat 64 (8 * cap)) (avail % 8) ⋆ R
          have hm_reg : (region w (8 * cap) ⋆
              (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail)) m := by
            rw [bytes_zero_split16 h16 (by omega),
              bytes_eq_array64_decode hpay_len8 (by omega),
              bytes_eq_array64_decode hok2 (by omega), hreg_split] at hm
            exact sep_cast hm (by dsimp only [R_tail]; ac_rfl)
          obtain ⟨bsOut, hOutLen, hm_sepOut⟩ := region_sep_elim hm_reg
          obtain ⟨outXs, hout_len, hout_arr⟩ :=
            region_to_array64 cap (by omega) ⟨bsOut, hOutLen, rfl⟩
          have hm_arrs : (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆
              array64 w outXs ⋆ R_tail) m := by
            have hm1 := sep_mono (fun _ hf => by subst hf; exact hout_arr) hm_sepOut
            exact sep_cast hm1 (by ac_rfl)
          have hbase : 16 ≤ bs1.length ∧ (bs1.length - 16) % 8 = 0 ∧ bs2.length % 8 = 0 ∧
              fiAlign64PadNat (bs1.length + bs2.length) ≤ n.toNat := ⟨h16, hok1, hok2, hpad⟩
          refine ⟨fun hMulCond => ?_, fun hNotMul => ?_⟩
          · have hop0 : readU64LE bs1 0 = 0#64 := by simpa using hMulCond
            have hop0_nat : (readU64LE bs1 0).toNat = 0 := by rw [hop0]; rfl
            rw [hcap_val, hna_val, hnb_val]
            have hneed_nat : (BitVec.ofNat 64 na + BitVec.ofNat 64 nb).toNat = na + nb := by
              rw [BitVec.toNat_add, hna_nat, hnb_nat, Nat.mod_eq_of_lt (by omega)]
            refine ⟨fun hShort => ?_, fun hOk => ?_⟩
            · change BitVec.ult (BitVec.ofNat 64 cap)
                (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = true at hShort
              rw [BitVec.ult, decide_eq_true_eq, hcap_nat, hneed_nat] at hShort
              exact hQ 0#64 m (by
                dsimp only [BignumFiPost]
                rw [ite_eq_left hbase, ite_eq_right (by rw [ha_len, hb_len]; omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)])
            · change BitVec.ult (BitVec.ofNat 64 cap)
                (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = false at hOk
              rw [BitVec.ult, decide_eq_false_iff_not, hcap_nat, hneed_nat] at hOk
              have hleOut : na + nb ≤ cap := by omega
              have h16_eq : (0#64 : BitVec 64) + 16 = 16#64 := rfl
              rw [h16_eq]
              refine ⟨fun rs m' => BignumFiPost bs1 bs2 n.toNat rs.1 m', X, ?_, ?_,
                fun _ _ _ _ h => h⟩
              · change Γ "bn_mul" [i64, i64, i64, i64, i64] [i64]
                  (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length, BitVec.ofNat 64 nb, w, ()) m _ X
                refine hMul _ m _ X ⟨aLimbs, bLimbs, outXs, R_tail, ?_, ?_, ?_, ?_, hm_arrs,
                  fun outXs' m' hlen' htn_le hval hm' => ?_⟩
                · rw [hna_nat, ha_len]; exact Nat.le_refl _
                · rw [hnb_nat, hb_len]; exact Nat.le_refl _
                · rw [hna_nat, hnb_nat, hout_len]; exact hleOut
                · rw [hna_nat, hnb_nat]; omega
                · have ha_eq : aLimbs.take (BitVec.ofNat 64 na).toNat = aLimbs := by
                    rw [hna_nat, ← ha_len, List.take_length]
                  have hb_eq : bLimbs.take (BitVec.ofNat 64 nb).toNat = bLimbs := by
                    rw [hnb_nat, ← hb_len, List.take_length]
                  rw [ha_eq, hb_eq] at hval
                  dsimp only [BignumFiPost]
                  rw [ite_eq_left hbase,
                    ite_eq_left ⟨hop0_nat, by rw [ha_len, hb_len]; exact hleOut⟩]
                  exact ⟨by rw [ha_eq, hb_eq], outXs',
                    (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail),
                    hlen'.trans hout_len, sep_cast hm' (by ac_rfl), hval⟩
              · rintro ⟨rc, ⟨⟩⟩ m' hpost; exact hQ rc m' hpost
          · have hop_ne0 : readU64LE bs1 0 ≠ 0#64 := by simpa using hNotMul
            have hop_ne0_nat : (readU64LE bs1 0).toNat ≠ 0 :=
              fun h => hop_ne0 (BitVec.eq_of_toNat_eq (by simpa using h))
            refine ⟨fun hAddCond => ?_, fun hNotAdd => ?_⟩
            · have hop1 : readU64LE bs1 0 = 1#64 := by simpa using hAddCond
              have hop1_nat : (readU64LE bs1 0).toNat = 1 := by rw [hop1]; rfl
              rw [hcap_val, hna_val, hnb_val]
              have hna1_nat : (BitVec.ofNat 64 na + 1).toNat = na + 1 := by
                rw [BitVec.toNat_add, hna_nat, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hnb1_nat : (BitVec.ofNat 64 nb + 1).toNat = nb + 1 := by
                rw [BitVec.toNat_add, hnb_nat, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨fun hBadA => ?_, fun hOkA => ?_⟩
              · change BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + 1) = true at hBadA
                rw [BitVec.ult, decide_eq_true_eq, hcap_nat, hna1_nat] at hBadA
                exact hQ 0#64 m (by
                  dsimp only [BignumFiPost]
                  rw [ite_eq_left hbase, ite_eq_right (by omega),
                    ite_eq_right (by rw [ha_len, hb_len]; omega), ite_eq_right (by omega)])
              · change BitVec.ult (BitVec.ofNat 64 cap) (BitVec.ofNat 64 na + 1) = false at hOkA
                rw [BitVec.ult, decide_eq_false_iff_not, hcap_nat, hna1_nat] at hOkA
                refine ⟨fun hBadB => ?_, fun hOkB => ?_⟩
                · change BitVec.ult (BitVec.ofNat 64 cap)
                    (BitVec.ofNat 64 nb + 1) = true at hBadB
                  rw [BitVec.ult, decide_eq_true_eq, hcap_nat, hnb1_nat] at hBadB
                  exact hQ 0#64 m (by
                    dsimp only [BignumFiPost]
                    rw [ite_eq_left hbase, ite_eq_right (by omega),
                      ite_eq_right (by rw [ha_len, hb_len]; omega), ite_eq_right (by omega)])
                · change BitVec.ult (BitVec.ofNat 64 cap)
                    (BitVec.ofNat 64 nb + 1) = false at hOkB
                  rw [BitVec.ult, decide_eq_false_iff_not, hcap_nat, hnb1_nat] at hOkB
                  have hleOut : max na nb + 1 ≤ cap := by omega
                  have h16_eq : (0#64 : BitVec 64) + 16 = 16#64 := rfl
                  rw [h16_eq]
                  refine ⟨fun rs m' => BignumFiPost bs1 bs2 n.toNat rs.1 m', X, ?_, ?_,
                    fun _ _ _ _ h => h⟩
                  · change Γ "bn_add" [i64, i64, i64, i64, i64] [i64]
                      (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length,
                        BitVec.ofNat 64 nb, w, ()) m _ X
                    refine hAdd _ m _ X ⟨aLimbs, bLimbs, outXs, R_tail, ?_, ?_, ?_, ?_, hm_arrs,
                      fun outXs' m' hlen' _ hval hm' => ?_⟩
                    · rw [hna_nat, ha_len]; exact Nat.le_refl _
                    · rw [hnb_nat, hb_len]; exact Nat.le_refl _
                    · rw [hna_nat, hnb_nat, hout_len]; exact hleOut
                    · rw [hna_nat, hnb_nat]; omega
                    · have ha_eq : aLimbs.take (BitVec.ofNat 64 na).toNat = aLimbs := by
                        rw [hna_nat, ← ha_len, List.take_length]
                      have hb_eq : bLimbs.take (BitVec.ofNat 64 nb).toNat = bLimbs := by
                        rw [hnb_nat, ← hb_len, List.take_length]
                      rw [ha_eq, hb_eq] at hval
                      dsimp only [BignumFiPost]
                      rw [ite_eq_left hbase, ite_eq_right (by omega),
                        ite_eq_left ⟨hop1_nat, by rw [ha_len, hb_len]; exact hleOut⟩]
                      exact ⟨by rw [ha_eq, hb_eq], outXs',
                        (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail),
                        hlen'.trans hout_len, sep_cast hm' (by ac_rfl), hval⟩
                  · rintro ⟨rc, ⟨⟩⟩ m' hpost; exact hQ rc m' hpost
            · have hop_ne1 : readU64LE bs1 0 ≠ 1#64 := by simpa using hNotAdd
              have hop_ne1_nat : (readU64LE bs1 0).toNat ≠ 1 :=
                fun h => hop_ne1 (BitVec.eq_of_toNat_eq (by simpa using h))
              refine ⟨fun hDivCond => ?_, fun hNotDiv => ?_⟩
              · have hop2 : readU64LE bs1 0 = 2#64 := by simpa using hDivCond
                have hop2_nat : (readU64LE bs1 0).toNat = 2 := by rw [hop2]; rfl
                rw [hcap_val, hna_val, hnb_val]
                refine ⟨fun hZa => ?_, fun hNza => ?_⟩
                · have hna0 : na = 0 := by
                    have := congrArg BitVec.toNat
                      (by simpa using hZa : BitVec.ofNat 64 na = 0#64)
                    simpa [hna_nat] using this
                  exact hQ 0#64 m (by
                    dsimp only [BignumFiPost]
                    rw [ite_eq_left hbase, ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right (by rw [ha_len]; omega)])
                · have hna_ne : BitVec.ofNat 64 na ≠ 0#64 := by simpa using hNza
                  have hna_pos : 0 < na := by
                    have hne : na ≠ 0 := fun h0 =>
                      hna_ne (BitVec.eq_of_toNat_eq (by rw [hna_nat, h0]; rfl))
                    omega
                  refine ⟨fun hZb => ?_, fun hNzb => ?_⟩
                  · have hnb0 : nb = 0 := by
                      have := congrArg BitVec.toNat
                        (by simpa using hZb : BitVec.ofNat 64 nb = 0#64)
                      simpa [hnb_nat] using this
                    exact hQ 0#64 m (by
                      dsimp only [BignumFiPost]
                      rw [ite_eq_left hbase, ite_eq_right (by omega), ite_eq_right (by omega),
                        ite_eq_right (by rw [hb_len]; omega)])
                  · have hnb_ne : BitVec.ofNat 64 nb ≠ 0#64 := by simpa using hNzb
                    have hnb_pos : 0 < nb := by
                      have hne : nb ≠ 0 := fun h0 =>
                        hnb_ne (BitVec.eq_of_toNat_eq (by rw [hnb_nat, h0]; rfl))
                      omega
                    have hneed_nat : (BitVec.ofNat 64 na + BitVec.ofNat 64 nb).toNat = na + nb := by
                      rw [BitVec.toNat_add, hna_nat, hnb_nat, Nat.mod_eq_of_lt (by omega)]
                    refine ⟨fun hShort => ?_, fun hOk => ?_⟩
                    · change BitVec.ult (BitVec.ofNat 64 cap)
                        (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = true at hShort
                      rw [BitVec.ult, decide_eq_true_eq, hcap_nat, hneed_nat] at hShort
                      exact hQ 0#64 m (by
                        dsimp only [BignumFiPost]
                        rw [ite_eq_left hbase, ite_eq_right (by omega), ite_eq_right (by omega),
                          ite_eq_right (by rw [ha_len, hb_len]; omega)])
                    · change BitVec.ult (BitVec.ofNat 64 cap)
                        (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) = false at hOk
                      rw [BitVec.ult, decide_eq_false_iff_not, hcap_nat, hneed_nat] at hOk
                      have hleOut : na + nb ≤ cap := by omega
                      have hnb1_sub : BitVec.ofNat 64 nb - 1 = BitVec.ofNat 64 (nb - 1) := by
                        have h1_nat : (1 : BitVec 64).toNat = 1 := rfl
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_sub_of_le
                            (BitVec.le_def.mpr (by rw [hnb_nat, h1_nat]; omega)),
                          hnb_nat, h1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hoffB : (BitVec.ofNat 64 nb - 1) <<< ((3 : BitVec 64).toNat % 64) =
                          BitVec.ofNat 64 (8 * (nb - 1)) := by
                        rw [hnb1_sub]; exact bv64_shl3 (by omega)
                      have hm_b : (array64 (fiPtr2 bs1.length) bLimbs ⋆
                          (array64 16#64 aLimbs ⋆ array64 w outXs ⋆ R_tail)) m :=
                        sep_cast hm_arrs (by ac_rfl)
                      have hld_top := loadVal_array64 (i := nb - 1) (by rw [hb_len]; omega) hm_b
                      rw [← hoffB] at hld_top
                      refine ⟨bLimbs[nb - 1]'(by rw [hb_len]; omega), hld_top, ?_⟩
                      have hbang : bLimbs[nb - 1]! = bLimbs[nb - 1]'(by rw [hb_len]; omega) :=
                        getElem!_pos bLimbs (nb - 1) (by rw [hb_len]; omega)
                      refine ⟨fun hTopZ => ?_, fun hTopNz => ?_⟩
                      · have htop0 : bLimbs[nb - 1]! = 0#64 := by rw [hbang]; simpa using hTopZ
                        exact hQ 0#64 m (by
                          dsimp only [BignumFiPost]
                          rw [ite_eq_left hbase, ite_eq_right (by omega), ite_eq_right (by omega),
                            ite_eq_right (by
                              rw [← hb_len] at htop0
                              exact fun h => h.2.2.2.2 htop0)])
                      · have htop_nz : bLimbs[nb - 1]! ≠ 0#64 := by rw [hbang]; simpa using hTopNz
                        let qXs := outXs.take na
                        let rXs := outXs.drop na
                        have hqr : outXs = qXs ++ rXs := (List.take_append_drop na outXs).symm
                        have hq_len : qXs.length = na :=
                          List.length_take_of_le (by rw [hout_len]; omega)
                        have hr_len : rXs.length = cap - na := by simp [rXs, hout_len]
                        have hm_div : (array64 16#64 aLimbs ⋆ array64 (fiPtr2 bs1.length) bLimbs ⋆
                            array64 w qXs ⋆ array64 (w + BitVec.ofNat 64 (8 * na)) rXs ⋆
                            R_tail) m := by
                          have h1 := hm_arrs
                          rw [hqr, array64_append w qXs rXs, hq_len] at h1
                          exact sep_cast h1 (by ac_rfl)
                        have hrPtr : w + BitVec.ofNat 64 na <<< ((3 : BitVec 64).toNat % 64) =
                            w + BitVec.ofNat 64 (8 * na) := by
                          rw [bv64_shl3 (by omega)]
                        have h16_eq : (0#64 : BitVec 64) + 16 = 16#64 := rfl
                        rw [h16_eq, hrPtr]
                        refine ⟨fun _ m' => BignumFiPost bs1 bs2 n.toNat 1#64 m', X, ?_, ?_,
                          fun _ _ _ _ h => h⟩
                        · change Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] []
                            (16#64, BitVec.ofNat 64 na, fiPtr2 bs1.length, BitVec.ofNat 64 nb,
                              w, w + BitVec.ofNat 64 (8 * na), ()) m _ X
                          refine hDiv _ m _ X ⟨aLimbs, bLimbs, qXs, rXs, R_tail, ?_, ?_, ?_, ?_,
                            ?_, ?_, ?_, hm_div, fun qXs' rXs' m' hql' hrl' hqv hrv hm' => ?_⟩
                          · rw [hna_nat]; exact hna_pos
                          · rw [hnb_nat]; exact hnb_pos
                          · rw [hna_nat, ha_len]; exact Nat.le_refl _
                          · rw [hnb_nat, hb_len]; exact Nat.le_refl _
                          · rw [hna_nat, hq_len]; exact Nat.le_refl _
                          · rw [hnb_nat, hr_len]; omega
                          · rw [hnb_nat]; exact htop_nz
                          · have ha_eq : aLimbs.take (BitVec.ofNat 64 na).toNat = aLimbs := by
                              rw [hna_nat, ← ha_len, List.take_length]
                            have hb_eq : bLimbs.take (BitVec.ofNat 64 nb).toNat = bLimbs := by
                              rw [hnb_nat, ← hb_len, List.take_length]
                            have hq_take : qXs'.take (BitVec.ofNat 64 na).toNat = qXs' := by
                              rw [hna_nat, ← hq_len, ← hql', List.take_length]
                            rw [ha_eq, hb_eq, hq_take] at hqv
                            rw [ha_eq, hb_eq, hnb_nat] at hrv
                            dsimp only [BignumFiPost]
                            rw [ite_eq_left hbase, ite_eq_right (by omega),
                              ite_eq_right (by omega),
                              ite_eq_left ⟨hop2_nat, by rw [ha_len]; exact hna_pos,
                                by rw [hb_len]; exact hnb_pos,
                                by rw [ha_len, hb_len]; exact hleOut,
                                by have h := htop_nz; rw [← hb_len] at h; exact h⟩]
                            have hm'' : (array64 w qXs' ⋆
                                array64 (w + BitVec.ofNat 64 (8 * aLimbs.length)) rXs' ⋆
                                (array64 16#64 aLimbs ⋆
                                  array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail)) m' := by
                              rw [ha_len]
                              exact sep_cast hm' (by ac_rfl)
                            exact ⟨rfl, qXs', rXs',
                              (array64 16#64 aLimbs ⋆
                                array64 (fiPtr2 bs1.length) bLimbs ⋆ R_tail),
                              by rw [ha_len]; exact hql'.trans hq_len,
                              by rw [ha_len]; exact hrl'.trans hr_len,
                              hm'', hqv, by rw [hb_len]; exact hrv⟩
                        · rintro ⟨⟩ m' hpost; exact hQ 1#64 m' hpost
              · have hop_ne2 : readU64LE bs1 0 ≠ 2#64 := by simpa using hNotDiv
                have hop_ne2_nat : (readU64LE bs1 0).toNat ≠ 2 :=
                  fun h => hop_ne2 (BitVec.eq_of_toNat_eq (by simpa using h))
                exact hQ 0#64 m (by
                  dsimp only [BignumFiPost]
                  rw [ite_eq_left hbase, ite_eq_right (fun h => hop_ne0_nat h.1),
                    ite_eq_right (fun h => hop_ne1_nat h.1),
                    ite_eq_right (fun h => hop_ne2_nat h.1)])

/-- `ModuleOk` witness for `81`-fn `bignumFiMod`. -/
public theorem bignumFiMod_ok : ModuleOk bignumFiEnv bignumFiMod := by
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · change (rtC0CoreMod.fns.map Fn.name ++ [bignumFiFn.name] ++ []).Nodup
    rw [List.append_nil, List.nodup_append]
    have hcoreNd : (rtC0CoreMod.fns.map Fn.name).Nodup := by
      have h := rtC0CoreMod_moduleOk.nodup
      simpa [Module.namesNodup, Module.names, show rtC0CoreMod.externs = [] from rfl] using h
    refine ⟨hcoreNd, by simp, fun a ha b hb hab => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; subst hab
    exact bignum_fi_fresh ha
  · change rtC0CoreMod.fns ++ [bignumFiFn] = pre ++ fn :: post at hsplit
    rcases split_snoc_elem hsplit with ⟨post₁, hcore, _⟩ | ⟨rfl, rfl, rfl⟩
    · have hfnOk := rtC0CoreMod_moduleOk.fnsOk pre fn post₁ hcore
      have hfnMem : fn ∈ rtC0CoreMod.fns := by rw [hcore]; simp
      have hne : fn.name ≠ "bignum_fi" := fun heq =>
        bignum_fi_fresh (heq ▸ List.mem_map_of_mem hfnMem)
      refine ⟨hfnOk.1, hfnOk.2.1, fun xs m Q X hs => ?_⟩
      change bignumFiEnv fn.name fn.as fn.rs xs m Q X at hs
      unfold bignumFiEnv at hs
      rw [ite_eq_right hne] at hs
      have hwp := hfnOk.2.2 xs m Q X hs
      refine wp_env_agree_of_callsOk
        (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hfnOk.2.1 (fun g as bs hg ys m' P' E hG => ?_) m hwp
      rw [show rtC0CoreMod.externs = [] from rfl, List.map_nil, List.append_nil] at hg
      have hg_name : g ∈ rtC0CoreMod.fns.map Fn.name := by
        have hg_sig : (g, as, bs) ∈ rtC0CoreMod.fns.map Fn.sig := by
          rw [hcore, List.map_append]
          exact List.mem_append_left _ hg
        obtain ⟨fn', hfn', hsig'⟩ := List.mem_map.mp hg_sig
        exact List.mem_map.mpr ⟨fn', hfn', congrArg Prod.fst hsig'⟩
      have hg_ne : g ≠ "bignum_fi" := fun heq => bignum_fi_fresh (heq ▸ hg_name)
      change bignumFiEnv g as bs ys m' P' E
      unfold bignumFiEnv
      rw [ite_eq_right hg_ne]
      exact hG
    · refine ⟨bignumFi_wf, bignumFi_callsOk, fun xs m Q X hs => ?_⟩
      change bignumFiEnv "bignum_fi" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X at hs
      unfold bignumFiEnv at hs
      rw [ite_eq_left rfl] at hs
      obtain ⟨_, hsp⟩ := hs
      refine bignumFi_wp _ ?_ ?_ ?_ xs m Q X hsp
      · intro ys m' Q' X' hy
        change bignumFiEnv "bn_mul" [i64, i64, i64, i64, i64] [i64] ys m' Q' X'
        unfold bignumFiEnv; rw [ite_eq_right (by decide)]
        exact has_bn_mul rtC0CoreEnv_sat_bignum ys m' Q' X' hy
      · intro ys m' Q' X' hy
        change bignumFiEnv "bn_add" [i64, i64, i64, i64, i64] [i64] ys m' Q' X'
        unfold bignumFiEnv; rw [ite_eq_right (by decide)]
        exact has_bn_add rtC0CoreEnv_sat_bignum ys m' Q' X' hy
      · intro ys m' Q' X' hy
        change bignumFiEnv "bn_divmod" [i64, i64, i64, i64, i64, i64] [] ys m' Q' X'
        unfold bignumFiEnv; rw [ite_eq_right (by decide)]
        exact has_bn_divmod rtC0CoreEnv_sat_bignum ys m' Q' X' hy

/-- `Spec6At` contract for `bignumFiMod` at base-0 `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem bignumFi_spec6At :
    Spec6At bignumFiEnv bignumFiMod bignumFiFn (fun _ _ _ => True)
      (fun bs1 bs2 n rc m' => BignumFiPost bs1 bs2 n rc m') := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hmem : bignumFiFn ∈ bignumFiMod.fns := List.mem_append_right _ List.mem_cons_self
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  change Func.wp (Env.ofModule bignumFiMod bignumFiEnv) bignumFiFn.body
    (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    (fun r m' => BignumFiPost bs1 bs2 n r.1 m') (fun _ _ _ _ => False)
  refine bignumFiMod_ok.ofModule.wp_mem hmem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmem), ?_⟩
  change bignumFiEnv "bignum_fi" [i64, i64, i64, i64, i64, i64] [i64]
    (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    (fun r m' => BignumFiPost bs1 bs2 n r.1 m') (fun _ _ _ _ => False)
  unfold bignumFiEnv
  rw [ite_eq_left rfl]
  refine ⟨⟨rfl, rfl⟩, bs1, bs2, emp, rfl, rfl, rfl, rfl, rfl,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), sep_emp]; exact hm,
    fun rc m' h => ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  exact h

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
