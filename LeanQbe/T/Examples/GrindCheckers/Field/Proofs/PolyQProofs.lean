/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64DriverProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# WP Soundness Proofs for Mode 1 `PolyQ` and Top-Level Entry `field_rat_eq_bytes`
(`GrindCheckers.Field.Proofs.PolyQProofs`)

Verifies `frat_pq_swap4_wp`, `frat_pq_add_slot_wp`, `frat_polyq_check_wp`, and the dual-mode
entry point `field_rat_eq_bytes_wp` (`framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 0. Private Arithmetic, Address, List, and WP Helpers -/

private theorem pq_mul4_div (a c : Nat) (hc : c < 4) : (4 * a + c) / 4 = a := by
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem pq_mul4_add_lt {r N c : Nat} (hr : r < N) (hc : c < 4) : 4 * r + c < 4 * N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hr)

private theorem pq_lt_of_le_mul4 {r N c n : Nat} (hN : 4 * N ≤ n) (hr : r < N) (hc : c < 4) :
    4 * r + c < n :=
  Nat.lt_of_lt_of_le (pq_mul4_add_lt hr hc) hN

private theorem pq_mul4_add_ne_of_ne {a b c d : Nat} (hab : a ≠ b) (hc : c < 4) (hd : d < 4) :
    4 * a + c ≠ 4 * b + d := fun h =>
  hab (by have h' := congrArg (· / 4) h; rwa [pq_mul4_div a c hc, pq_mul4_div b d hd] at h')

private theorem pq_mul4_add_ne_same {a c d : Nat} (hcd : c ≠ d) : 4 * a + c ≠ 4 * a + d :=
  fun h => hcd (Nat.add_left_cancel h)

private theorem pq_sub_lt_of_lt {n k : Nat} (h : k < n) : n - (k + 1) < n - k := by
  rw [Nat.sub_succ]; exact Nat.pred_lt (Nat.ne_of_gt (Nat.sub_pos_of_lt h))

private theorem pq_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnlt : ¬ a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnlt)

private theorem pq_add1_toNat_of_lt {a b : BitVec 64} (h : a.toNat < b.toNat) :
    (a + 1#64).toNat = a.toNat + 1 :=
  bv64_add1_toNat_of_lt h b.isLt

private theorem pq_shift1_toNat (x : BitVec 64) :
    (x >>> ((BitVec.signExtend 64 1#32).toNat % 64)).toNat = x.toNat / 2 := by
  rw [show (BitVec.signExtend 64 1#32).toNat % 64 = 1 by decide,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem pq_shift3_toNat (x : BitVec 64) :
    (x >>> ((BitVec.signExtend 64 3#32).toNat % 64)).toNat = x.toNat / 8 := by
  rw [show (BitVec.signExtend 64 3#32).toNat % 64 = 3 by decide,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem pq_mul8_div8 {n : Nat} (h : n % 8 = 0) : n = 8 * (n / 8) := by
  have hd := Nat.div_add_mod n 8; rw [h, Nat.add_zero] at hd; exact hd.symm

private theorem pq_mul2_div2 {n : Nat} (h : n % 2 = 0) : 2 * (n / 2) = n := by
  have hd := Nat.div_add_mod n 2; rw [h, Nat.add_zero] at hd; exact hd

private theorem pq_slot32_var_addr (base idx k : BitVec 64) :
    (base + (32 : BitVec 64) * idx) + k * (8 : BitVec 64) =
      base + BitVec.ofNat 64 (8 * (4 * idx.toNat + k.toNat)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (32 : BitVec 64).toNat = 32 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k.toNat 8]

private theorem pq_slot32_addr (base idx : BitVec 64) (c : Nat) :
    (base + (32 : BitVec 64) * idx) + BitVec.ofNat 64 c * (8 : BitVec 64) =
      base + BitVec.ofNat 64 (8 * (4 * idx.toNat + c)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
    show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c 8]

private theorem pq_slot32_base_addr (base idx : BitVec 64) :
    base + 32#64 * idx = base + BitVec.ofNat 64 (8 * (4 * idx.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod, ← Nat.mul_assoc]

private theorem pq_idx4_addr (base idx : BitVec 64) :
    base + ((4#64 * idx) * 8#64) = base + BitVec.ofNat 64 (8 * (4 * idx.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, show 4 % 2 ^ 64 = 4 by decide,
    show 8 % 2 ^ 64 = 8 by decide, Nat.mul_comm _ 8]

private theorem pq_rec16_addr (probPtr idx : BitVec 64) (c : Nat) :
    ((probPtr + (32 : BitVec 64)) + (16 : BitVec 64) * idx) +
      BitVec.ofNat 64 c * (8 : BitVec 64) =
      probPtr + BitVec.ofNat 64 (8 * (4 + 2 * idx.toNat + c)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
    show (16 : BitVec 64).toNat = 16 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.add_mod, Nat.add_mod (16 * idx.toNat % 2 ^ 64), Nat.mod_mod, Nat.mod_mod,
    Nat.mod_mul_mod, Nat.mod_mod, ← Nat.add_mod (16 * idx.toNat), ← Nat.add_mod,
    Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c 8, Nat.add_assoc]

private theorem pq_cur_ptr_eq (workPtr idx : BitVec 64) (h1 : 1 ≤ idx.toNat) :
    (workPtr + 32#64) + BitVec.ofNat 64 (8 * (4 * idx.toNat - 4)) =
      workPtr + 32#64 * idx := by
  rw [pq_slot32_base_addr, BitVec.add_assoc]; congr 1
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
  congr 1
  have h4 : 4 ≤ 4 * idx.toNat := Nat.le_trans (by decide) (Nat.mul_le_mul_left 4 h1)
  rw [show (32 : Nat) = 8 * 4 from rfl, ← Nat.mul_add, Nat.add_sub_of_le h4]

private theorem pq_set4_len (xs : List (BitVec 64)) (p : Nat) (v0 v1 v2 v3 : BitVec 64) :
    ((((xs.set p v0).set (p + 1) v1).set (p + 2) v2).set (p + 3) v3).length = xs.length := by
  rw [List.length_set, List.length_set, List.length_set, List.length_set]

private theorem pq_set4_get0 {xs : List (BitVec 64)} {p : Nat} {v0 v1 v2 v3 : BitVec 64}
    (hp : p + 3 < xs.length) :
    ((((xs.set p v0).set (p + 1) v1).set (p + 2) v2).set (p + 3) v3)[p]! = v0 := by
  have hp0 : p < xs.length := Nat.lt_of_le_of_lt (Nat.le_add_right p 3) hp
  rw [getElem!_pos _ p (by rw [pq_set4_len]; exact hp0),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self p)), List.getElem_set_self]

private theorem pq_set4_get1 {xs : List (BitVec 64)} {p : Nat} {v0 v1 v2 v3 : BitVec 64}
    (hp : p + 3 < xs.length) :
    ((((xs.set p v0).set (p + 1) v1).set (p + 2) v2).set (p + 3) v3)[p + 1]! = v1 := by
  have hp1 : p + 1 < xs.length := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) p) hp
  rw [getElem!_pos _ (p + 1) (by rw [pq_set4_len]; exact hp1),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) p)),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) p)), List.getElem_set_self]

private theorem pq_set4_get2 {xs : List (BitVec 64)} {p : Nat} {v0 v1 v2 v3 : BitVec 64}
    (hp : p + 3 < xs.length) :
    ((((xs.set p v0).set (p + 1) v1).set (p + 2) v2).set (p + 3) v3)[p + 2]! = v2 := by
  have hp2 : p + 2 < xs.length := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) p) hp
  rw [getElem!_pos _ (p + 2) (by rw [pq_set4_len]; exact hp2),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) p)), List.getElem_set_self]

private theorem pq_set4_get3 {xs : List (BitVec 64)} {p : Nat} {v0 v1 v2 v3 : BitVec 64}
    (hp : p + 3 < xs.length) :
    ((((xs.set p v0).set (p + 1) v1).set (p + 2) v2).set (p + 3) v3)[p + 3]! = v3 := by
  rw [getElem!_pos _ (p + 3) (by rw [pq_set4_len]; exact hp), List.getElem_set_self]

private theorem pq_set4_get_lt {xs : List (BitVec 64)} {p k : Nat} {v0 v1 v2 v3 : BitVec 64}
    (hk : k < p) (hkl : k < xs.length) :
    ((((xs.set p v0).set (p + 1) v1).set (p + 2) v2).set (p + 3) v3)[k]! = xs[k]! := by
  rw [getElem!_pos _ k (by rw [pq_set4_len]; exact hkl),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right p 3))),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right p 2))),
    List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right p 1))),
    List.getElem_set_ne (Nat.ne_of_gt hk), ← getElem!_pos xs k hkl]

private theorem pq_set4_get_ge4 {xs : List (BitVec 64)} {k : Nat} {v0 v1 v2 v3 : BitVec 64}
    (hk4 : 4 ≤ k) (hkl : k < xs.length) :
    ((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3)[k]! = xs[k]! := by
  rw [getElem!_pos _ k (by rw [pq_set4_len]; exact hkl),
    List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hk4)),
    List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hk4)),
    List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hk4)),
    List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hk4)),
    ← getElem!_pos xs k hkl]

private theorem pq_wp_load_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : BitVec 64 → Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length)
    (hm : (array64 arrBase xs ⋆ R) m)
    (hc : wp Γ Q X (cont xs[idx]!) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) k (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) cont) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := idx) (by dsimp only [Arg.val]; exact ha) hi hm ?_
  rwa [getElem!_pos xs idx hi] at hc

private theorem pq_wp_store_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base arrBase : BitVec 64} (idx : Nat) {k v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (ha : base + k.val * 8#64 = arrBase + BitVec.ofNat 64 (8 * idx))
    (hi : idx < xs.length)
    (hm : (array64 arrBase xs ⋆ R) m)
    (hc : ∀ m', (array64 arrBase (xs.set idx v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) k (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.store v (Arg.var p2.fst) cont) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  exact wp_store_array64 (i := idx) (by dsimp only [Arg.val]; exact ha) hi hm hc

/-! ## 1. `pqRawSlots`, `pqTermsOfWords`, and `signed128Val` Algebraic Lemmas -/

public theorem pqTermsOfWords_eq_map_raw :
    ∀ (N : Nat) (xs : List (BitVec 64)),
      pqTermsOfWords N xs =
        (pqRawSlots N xs).map fun (m, s, lo, hi) => (m.toNat, signed128Val s lo hi)
  | 0, _ => rfl
  | n + 1, m :: s :: lo :: hi :: rest =>
    congrArg ((m.toNat, signed128Val s lo hi) :: ·) (pqTermsOfWords_eq_map_raw n rest)
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | _ + 1, [_, _] => rfl
  | _ + 1, [_, _, _] => rfl

public theorem pqTermsOfWords_perm_of_raw {N : Nat} {xs ys : List (BitVec 64)}
    (hp : (pqRawSlots N xs).Perm (pqRawSlots N ys)) :
    (pqTermsOfWords N xs).Perm (pqTermsOfWords N ys) := by
  rw [pqTermsOfWords_eq_map_raw, pqTermsOfWords_eq_map_raw]
  exact hp.map _

private theorem pq_not_mul4_succ_le_lt4 {n k : Nat} (hk : k < 4) (h : 4 * (n + 1) ≤ k) : False :=
  Nat.not_le_of_lt hk (Nat.le_trans (Nat.le_add_left 4 (4 * n)) h)

public theorem pqRawSlots_length :
    ∀ {N : Nat} {xs : List (BitVec 64)}, 4 * N ≤ xs.length → (pqRawSlots N xs).length = N
  | 0, _, _ => rfl
  | n + 1, _ :: _ :: _ :: _ :: rest, hN =>
    congrArg (· + 1) (pqRawSlots_length ((Nat.add_le_add_iff_right (n := 4)).mp hN))
  | _ + 1, [], hN => False.elim (pq_not_mul4_succ_le_lt4 (by change 0 < 4; decide) hN)
  | _ + 1, [_], hN => False.elim (pq_not_mul4_succ_le_lt4 (by change 1 < 4; decide) hN)
  | _ + 1, [_, _], hN => False.elim (pq_not_mul4_succ_le_lt4 (by change 2 < 4; decide) hN)
  | _ + 1, [_, _, _], hN => False.elim (pq_not_mul4_succ_le_lt4 (by change 3 < 4; decide) hN)

public theorem pqRawSlots_getElem! :
    ∀ {N : Nat} {xs : List (BitVec 64)} {r : Nat},
      4 * N ≤ xs.length → r < N →
      (pqRawSlots N xs)[r]! = (xs[4 * r]!, xs[4 * r + 1]!, xs[4 * r + 2]!, xs[4 * r + 3]!)
  | 0, _, _, _, hr => nomatch hr
  | _ + 1, _ :: _ :: _ :: _ :: _, 0, _, _ => rfl
  | n + 1, m :: s :: lo :: hi :: rest, r + 1, hN, hr => by
    have hrest : 4 * n ≤ rest.length := (Nat.add_le_add_iff_right (n := 4)).mp hN
    have ih := pqRawSlots_getElem! (N := n) (xs := rest) (r := r) hrest (Nat.lt_of_succ_lt_succ hr)
    have hidx (c : Nat) :
        (m :: s :: lo :: hi :: rest)[4 * (r + 1) + c]! = rest[4 * r + c]! := by
      rw [Nat.mul_succ, Nat.add_right_comm]; rfl
    have h0 : (m :: s :: lo :: hi :: rest)[4 * (r + 1)]! = rest[4 * r]! := by
      rw [← Nat.add_zero (4 * (r + 1)), hidx 0, Nat.add_zero]
    change (pqRawSlots n rest)[r]! = _
    rw [ih, h0, hidx 1, hidx 2, hidx 3]
  | _ + 1, [], _, hN, _ => False.elim (pq_not_mul4_succ_le_lt4 (by change 0 < 4; decide) hN)
  | _ + 1, [_], _, hN, _ => False.elim (pq_not_mul4_succ_le_lt4 (by change 1 < 4; decide) hN)
  | _ + 1, [_, _], _, hN, _ => False.elim (pq_not_mul4_succ_le_lt4 (by change 2 < 4; decide) hN)
  | _ + 1, [_, _, _], _, hN, _ => False.elim (pq_not_mul4_succ_le_lt4 (by change 3 < 4; decide) hN)

public theorem pqRawSlots_ext {N : Nat} {xs ys : List (BitVec 64)}
    (hx : 4 * N ≤ xs.length) (hy : 4 * N ≤ ys.length)
    (h : ∀ k < 4 * N, xs[k]! = ys[k]!) :
    pqRawSlots N xs = pqRawSlots N ys := by
  apply List.ext_getElem
  · rw [pqRawSlots_length hx, pqRawSlots_length hy]
  · intro r hr1 hr2
    have hrN : r < N := by rw [pqRawSlots_length hx] at hr1; exact hr1
    rw [← getElem!_pos _ r hr1, ← getElem!_pos _ r hr2,
      pqRawSlots_getElem! hx hrN, pqRawSlots_getElem! hy hrN,
      h (4 * r) (by simpa only [Nat.add_zero] using pq_mul4_add_lt hrN (c := 0) (by decide)),
      h (4 * r + 1) (pq_mul4_add_lt hrN (by decide)),
      h (4 * r + 2) (pq_mul4_add_lt hrN (by decide)),
      h (4 * r + 3) (pq_mul4_add_lt hrN (by decide))]

public theorem pqRawSlots_snoc {N : Nat} {xs : List (BitVec 64)}
    (hN : 4 * (N + 1) ≤ xs.length) :
    pqRawSlots (N + 1) xs =
      pqRawSlots N xs ++ [(xs[4 * N]!, xs[4 * N + 1]!, xs[4 * N + 2]!, xs[4 * N + 3]!)] := by
  have hN0 : 4 * N ≤ xs.length := Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_succ N)) hN
  have hlenN : (pqRawSlots N xs).length = N := pqRawSlots_length hN0
  have hl1 : (pqRawSlots (N + 1) xs).length = N + 1 := pqRawSlots_length hN
  have hl2 : (pqRawSlots N xs ++
      [(xs[4 * N]!, xs[4 * N + 1]!, xs[4 * N + 2]!, xs[4 * N + 3]!)]).length = N + 1 := by
    rw [List.length_append, hlenN]; rfl
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro r hr1 hr2
  have hrN1 : r < N + 1 := hl1 ▸ hr1
  rw [← getElem!_pos _ r hr1, ← getElem!_pos _ r hr2, pqRawSlots_getElem! hN hrN1]
  by_cases hlt : r < N
  · rw [getElem!_pos _ r hr2, List.getElem_append_left (by rw [hlenN]; exact hlt),
      ← getElem!_pos (pqRawSlots N xs) r (by rw [hlenN]; exact hlt), pqRawSlots_getElem! hN0 hlt]
  · have hrEq : r = N := pq_eq_of_le_not_lt (Nat.le_of_lt_succ hrN1) hlt
    subst hrEq
    rw [getElem!_pos _ r hr2, List.getElem_append_right (Nat.le_of_eq hlenN)]
    simp only [hlenN, Nat.sub_self]; rfl

public theorem pqTermsOfWords_snoc {N : Nat} {xs : List (BitVec 64)}
    (hN : 4 * (N + 1) ≤ xs.length) :
    pqTermsOfWords (N + 1) xs =
      pqTermsOfWords N xs ++
        [(xs[4 * N]!.toNat, signed128Val xs[4 * N + 1]! xs[4 * N + 2]! xs[4 * N + 3]!)] := by
  rw [pqTermsOfWords_eq_map_raw, pqRawSlots_snoc hN, List.map_append,
    ← pqTermsOfWords_eq_map_raw, List.map_singleton]

public theorem pqTermsOfWords_length {N : Nat} {xs : List (BitVec 64)}
    (hN : 4 * N ≤ xs.length) : (pqTermsOfWords N xs).length = N := by
  rw [pqTermsOfWords_eq_map_raw, List.length_map, pqRawSlots_length hN]

public theorem pqTermsOfWords_getElem! {N r : Nat} {xs : List (BitVec 64)}
    (hN : 4 * N ≤ xs.length) (hr : r < N) :
    (pqTermsOfWords N xs)[r]! =
      (xs[4 * r]!.toNat, signed128Val xs[4 * r + 1]! xs[4 * r + 2]! xs[4 * r + 3]!) := by
  have hlenR : (pqRawSlots N xs).length = N := pqRawSlots_length hN
  rw [pqTermsOfWords_eq_map_raw,
    getElem!_pos _ r (by rw [List.length_map, hlenR]; exact hr),
    List.getElem_map, ← getElem!_pos (pqRawSlots N xs) r (by rw [hlenR]; exact hr),
    pqRawSlots_getElem! hN hr]

private theorem list_set_head_perm {α : Type} [Inhabited α] (x : α) :
    ∀ (xs : List α) (k : Nat) (_hk : k < xs.length),
      (xs[k]! :: (xs.set k x)).Perm (x :: xs)
  | [], _, hk => nomatch hk
  | y :: ys, 0, _ => List.Perm.swap x y ys
  | y :: ys, k + 1, hk =>
    (List.Perm.swap y ys[k]! _).trans
      ((List.Perm.cons y (list_set_head_perm x ys k (Nat.lt_of_succ_lt_succ hk))).trans
        (List.Perm.swap x y ys))

private theorem list_set_swap_perm {α : Type} [Inhabited α] :
    ∀ (L : List α) (i j : Nat) (_hi : i < L.length) (_hj : j < L.length),
      ((L.set i L[j]!).set j L[i]!).Perm L
  | [], _, _, hi, _ => nomatch hi
  | _ :: _, 0, 0, _, _ => List.Perm.refl _
  | x :: xs, 0, j + 1, _, hj => list_set_head_perm x xs j (Nat.lt_of_succ_lt_succ hj)
  | x :: xs, i + 1, 0, hi, _ => by
    rw [List.set_comm _ _ (Nat.succ_ne_zero i)]
    exact list_set_head_perm x xs i (Nat.lt_of_succ_lt_succ hi)
  | x :: xs, i + 1, j + 1, hi, hj =>
    List.Perm.cons x (list_set_swap_perm xs i j (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj))

private def pqSwapWord (xs : List (BitVec 64)) (i j k : Nat) : List (BitVec 64) :=
  (xs.set (4 * i + k) xs[4 * j + k]!).set (4 * j + k) xs[4 * i + k]!

private def pqSwapPrefix (k : Nat) (xs : List (BitVec 64)) (i j : Nat) : List (BitVec 64) :=
  Nat.rec xs (fun m acc => pqSwapWord acc i j m) k

private theorem pqSwapPrefix_succ (k : Nat) (xs : List (BitVec 64)) (i j : Nat) :
    pqSwapPrefix (k + 1) xs i j = pqSwapWord (pqSwapPrefix k xs i j) i j k := rfl

private theorem pqSwapPrefix_length (k : Nat) (xs : List (BitVec 64)) (i j : Nat) :
    (pqSwapPrefix k xs i j).length = xs.length := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change ((pqSwapPrefix m xs i j).set _ _ |>.set _ _).length = xs.length
    rw [List.length_set, List.length_set, ih]

private theorem pqSwapPrefix_untouched (k : Nat) (xs : List (BitVec 64)) (i j idx : Nat)
    (hlt : idx < xs.length) (hne : ∀ c < k, idx ≠ 4 * i + c ∧ idx ≠ 4 * j + c) :
    (pqSwapPrefix k xs i j)[idx]! = xs[idx]! := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hlen := pqSwapPrefix_length m xs i j
    have hneM := hne m (Nat.lt_succ_self m)
    change ((pqSwapPrefix m xs i j).set (4 * i + m) _ |>.set (4 * j + m) _)[idx]! = xs[idx]!
    rw [getElem!_pos _ idx (by rw [List.length_set, List.length_set, hlen]; exact hlt),
      List.getElem_set_ne hneM.2.symm, List.getElem_set_ne hneM.1.symm,
      ← getElem!_pos _ idx (hlen ▸ hlt)]
    exact ih (fun c hc => hne c (Nat.lt_succ_of_lt hc))

private theorem pqSwapPrefix_slot_eq {xs : List (BitVec 64)} {N i j : Nat}
    (hN : 4 * N ≤ xs.length) (hi : i < N) (hj : j < N) :
    pqRawSlots N (pqSwapPrefix 4 xs i j) =
      ((pqRawSlots N xs).set i (pqRawSlots N xs)[j]!).set j (pqRawSlots N xs)[i]! := by
  have hlenS : (pqSwapPrefix 4 xs i j).length = xs.length := pqSwapPrefix_length 4 xs i j
  have hword : ∀ c < 4,
      (pqSwapPrefix 4 xs i j)[4 * i + c]! = xs[4 * j + c]! ∧
      (pqSwapPrefix 4 xs i j)[4 * j + c]! = xs[4 * i + c]! := by
    intro c hc
    have hneIJ (a b c' : Nat) (hc' : c' < c) : 4 * a + c ≠ 4 * b + c' := by
      by_cases hab : a = b
      · subst hab; exact pq_mul4_add_ne_same (Nat.ne_of_gt hc')
      · exact pq_mul4_add_ne_of_ne hab hc (Nat.lt_trans hc' hc)
    have hstep_c :
        (pqSwapPrefix (c + 1) xs i j)[4 * i + c]! = xs[4 * j + c]! ∧
        (pqSwapPrefix (c + 1) xs i j)[4 * j + c]! = xs[4 * i + c]! := by
      have hi_pre := pqSwapPrefix_untouched c xs i j (4 * i + c)
        (pq_lt_of_le_mul4 hN hi hc) (fun c' hc' => ⟨hneIJ i i c' hc', hneIJ i j c' hc'⟩)
      have hj_pre := pqSwapPrefix_untouched c xs i j (4 * j + c)
        (pq_lt_of_le_mul4 hN hj hc) (fun c' hc' => ⟨hneIJ j i c' hc', hneIJ j j c' hc'⟩)
      have hl_c := pqSwapPrefix_length c xs i j
      rw [pqSwapPrefix_succ]; unfold pqSwapWord
      rw [hi_pre, hj_pre]
      by_cases hij : i = j
      · subst hij
        rw [getElem!_pos _ (4 * i + c)
          (by rw [List.length_set, List.length_set, hl_c]; exact pq_lt_of_le_mul4 hN hi hc),
          List.getElem_set_self]
        exact ⟨rfl, rfl⟩
      · constructor
        · rw [getElem!_pos _ (4 * i + c)
            (by rw [List.length_set, List.length_set, hl_c]; exact pq_lt_of_le_mul4 hN hi hc),
            List.getElem_set_ne (pq_mul4_add_ne_of_ne (Ne.symm hij) hc hc), List.getElem_set_self]
        · rw [getElem!_pos _ (4 * j + c)
            (by rw [List.length_set, List.length_set, hl_c]; exact pq_lt_of_le_mul4 hN hj hc),
            List.getElem_set_self]
    have hpres_after : ∀ m, c + 1 ≤ m → m ≤ 4 →
        (pqSwapPrefix m xs i j)[4 * i + c]! = (pqSwapPrefix (c + 1) xs i j)[4 * i + c]! ∧
        (pqSwapPrefix m xs i j)[4 * j + c]! = (pqSwapPrefix (c + 1) xs i j)[4 * j + c]! := by
      intro m hm1 hm2
      induction m with
      | zero => exact nomatch hm1
      | succ m ih =>
        by_cases heq : c = m
        · subst heq; exact ⟨rfl, rfl⟩
        · have hcm : c < m := Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ hm1) heq
          have hm4 : m < 4 := hm2
          have ihm := ih hcm (Nat.le_of_lt hm4)
          have hlm := pqSwapPrefix_length m xs i j
          have hneA (a b : Nat) : 4 * a + m ≠ 4 * b + c := by
            by_cases hab : a = b
            · subst hab; exact pq_mul4_add_ne_same (Nat.ne_of_gt hcm)
            · exact pq_mul4_add_ne_of_ne hab hm4 hc
          rw [pqSwapPrefix_succ]; unfold pqSwapWord
          constructor
          · rw [getElem!_pos _ (4 * i + c)
              (by rw [List.length_set, List.length_set, hlm]; exact pq_lt_of_le_mul4 hN hi hc),
              List.getElem_set_ne (hneA j i), List.getElem_set_ne (hneA i i),
              ← getElem!_pos (pqSwapPrefix m xs i j) (4 * i + c)
                (hlm ▸ pq_lt_of_le_mul4 hN hi hc)]
            exact ihm.1
          · rw [getElem!_pos _ (4 * j + c)
              (by rw [List.length_set, List.length_set, hlm]; exact pq_lt_of_le_mul4 hN hj hc),
              List.getElem_set_ne (hneA j j), List.getElem_set_ne (hneA i j),
              ← getElem!_pos (pqSwapPrefix m xs i j) (4 * j + c)
                (hlm ▸ pq_lt_of_le_mul4 hN hj hc)]
            exact ihm.2
    have h4 := hpres_after 4 hc (Nat.le_refl 4)
    exact ⟨h4.1.trans hstep_c.1, h4.2.trans hstep_c.2⟩
  have hNS : 4 * N ≤ (pqSwapPrefix 4 xs i j).length := hlenS ▸ hN
  apply List.ext_getElem
  · rw [pqRawSlots_length hNS, List.length_set, List.length_set, pqRawSlots_length hN]
  · intro r hr1 _
    have hrN : r < N := by rw [pqRawSlots_length hNS] at hr1; exact hr1
    rw [← getElem!_pos _ r hr1, pqRawSlots_getElem! hNS hrN]
    by_cases hrj : r = j
    · subst hrj
      have h0 : (pqSwapPrefix 4 xs i r)[4 * r]! = xs[4 * i]! := by
        simpa only [Nat.add_zero] using (hword 0 (by decide)).2
      rw [List.getElem_set_self, pqRawSlots_getElem! hN hi,
        h0, (hword 1 (by decide)).2, (hword 2 (by decide)).2, (hword 3 (by decide)).2]
    · rw [List.getElem_set_ne (Ne.symm hrj)]
      by_cases hri : r = i
      · subst hri
        have h0 : (pqSwapPrefix 4 xs r j)[4 * r]! = xs[4 * j]! := by
          simpa only [Nat.add_zero] using (hword 0 (by decide)).1
        rw [List.getElem_set_self, pqRawSlots_getElem! hN hj,
          h0, (hword 1 (by decide)).1, (hword 2 (by decide)).1, (hword 3 (by decide)).1]
      · rw [List.getElem_set_ne (Ne.symm hri),
          ← getElem!_pos _ r (by rw [pqRawSlots_length hN]; exact hrN),
          pqRawSlots_getElem! hN hrN]
        have hu (c : Nat) (hc : c < 4) :
            (pqSwapPrefix 4 xs i j)[4 * r + c]! = xs[4 * r + c]! :=
          pqSwapPrefix_untouched 4 xs i j (4 * r + c) (pq_lt_of_le_mul4 hN hrN hc)
            (fun c' hc' => ⟨pq_mul4_add_ne_of_ne hri hc hc', pq_mul4_add_ne_of_ne hrj hc hc'⟩)
        have hu0 : (pqSwapPrefix 4 xs i j)[4 * r]! = xs[4 * r]! := by
          simpa only [Nat.add_zero] using hu 0 (by decide)
        rw [hu0, hu 1 (by decide), hu 2 (by decide), hu 3 (by decide)]

/-- Exact signed-magnitude characterization of `signed128Val` for `s ∈ {0, 1}`. -/
public theorem signed128Val_eq_mag {s lo hi : BitVec 64} (hs : s = 0#64 ∨ s = 1#64) :
    signed128Val s lo hi =
      if s = 0#64 then ((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int)
      else -((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int) := by
  unfold signed128Val
  by_cases hz : (lo = 0#64 && hi = 0#64) = true
  · obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp hz
    rw [decide_eq_true_iff.mp hlo, decide_eq_true_iff.mp hhi]
    rcases hs with rfl | rfl <;> rfl
  · rw [ite_eq_right hz]

public theorem signed128Val_norm_sign {s lo hi : BitVec 64} (hs : s = 0#64 ∨ s = 1#64) :
    let s' := if lo = 0#64 && hi = 0#64 then 0#64 else s
    (s' = 0#64 ∨ s' = 1#64) ∧
    signed128Val s' lo hi =
      if s = 0#64 then ((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int)
      else -((lo.toNat + 2 ^ 64 * hi.toNat : Nat) : Int) := by
  dsimp only
  by_cases hz : (lo = 0#64 && hi = 0#64) = true
  · refine ⟨by rw [ite_eq_left hz]; exact Or.inl rfl, ?_⟩
    rw [ite_eq_left hz, ← signed128Val_eq_mag hs]
    unfold signed128Val; rw [ite_eq_left hz, ite_eq_left hz]
  · rw [ite_eq_right hz]
    exact ⟨hs, signed128Val_eq_mag hs⟩

/-! ## 2. `frat_pq_swap4_wp` -/

public theorem frat_pq_swap4_wp (Γ : Env) :
    ∀ xs m Q X, fratPqSwap4Spec xs m Q X →
      Func.wp Γ frat_pq_swap4.body xs m Q X := by
  rintro ⟨(basePtr : BitVec 64), (i : BitVec 64), (j : BitVec 64), ⟨⟩⟩
    m Q X ⟨xs, N, R, hN, hi, hj, hm, hQ⟩
  dsimp only [Func.wp, frat_pq_swap4, frat_pq_swap4_body]
  t_wp_unfold
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop :=
    fun rem ⟨k, ⟨⟩⟩ mL =>
      rem = 4 - k.toNat ∧ k.toNat ≤ 4 ∧
      (array64 basePtr (pqSwapPrefix k.toNat xs i.toNat j.toNat) ⋆ R) mL
  refine wp_loop_group Inv ?_ ?_
  · rintro Jloop rem ⟨(k : BitVec 64), ⟨⟩⟩ mL hIH ⟨hrem, hkLe, hmL⟩
    dsimp only [Blocks.get_here]
    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
    · intro hkLtB
      dsimp only [Arg.val, CmpOp.evalBits] at hkLtB
      have hkLt : k.toNat < 4 := of_decide_eq_true hkLtB
      have hxsCL : (pqSwapPrefix k.toNat xs i.toNat j.toNat).length = xs.length :=
        pqSwapPrefix_length k.toNat xs i.toNat j.toNat
      have hiB : 4 * i.toNat + k.toNat < (pqSwapPrefix k.toNat xs i.toNat j.toNat).length :=
        hxsCL ▸ pq_lt_of_le_mul4 hN hi hkLt
      have hjB : 4 * j.toNat + k.toNat < (pqSwapPrefix k.toNat xs i.toNat j.toNat).length :=
        hxsCL ▸ pq_lt_of_le_mul4 hN hj hkLt
      refine pq_wp_load_off (4 * i.toNat + k.toNat) (pq_slot32_var_addr basePtr i k) hiB hmL ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine pq_wp_load_off (4 * j.toNat + k.toNat) (pq_slot32_var_addr basePtr j k) hjB hmL ?_
      refine wp_store_array64 (i := 4 * i.toNat + k.toNat)
        (by dsimp only [Arg.val]; exact pq_slot32_var_addr basePtr i k) hiB hmL ?_
      intro m1 hm1
      refine pq_wp_store_off (4 * j.toNat + k.toNat) (pq_slot32_var_addr basePtr j k)
        (by rw [List.length_set]; exact hjB) hm1 ?_
      intro m2 hm2; refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm2 ⊢
      have hk1N : (k + 1#64).toNat = k.toNat + 1 := pq_add1_toNat_of_lt (b := 4#64) hkLt
      rw [show (((pqSwapPrefix k.toNat xs i.toNat j.toNat).set (4 * i.toNat + k.toNat)
          (pqSwapPrefix k.toNat xs i.toNat j.toNat)[4 * j.toNat + k.toNat]!).set
          (4 * j.toNat + k.toNat)
          (pqSwapPrefix k.toNat xs i.toNat j.toNat)[4 * i.toNat + k.toNat]!) =
          pqSwapPrefix (k + 1#64).toNat xs i.toNat j.toNat by rw [hk1N]; rfl] at hm2
      exact hIH (4 - (k + 1#64).toNat) (k + 1#64, ()) m2
        (hrem ▸ hk1N ▸ pq_sub_lt_of_lt hkLt) ⟨rfl, hk1N ▸ hkLt, hm2⟩
    · intro hkGeB
      dsimp only [Arg.val, CmpOp.evalBits] at hkGeB
      have hk4 : k.toNat = 4 := pq_eq_of_le_not_lt hkLe (of_decide_eq_false hkGeB)
      rw [wp_ret]; rw [hk4] at hmL
      refine hQ (pqSwapPrefix 4 xs i.toNat j.toNat) mL
        (pqSwapPrefix_length 4 xs i.toNat j.toNat) ?_ hmL
      rw [pqSwapPrefix_slot_eq hN hi hj]
      exact list_set_swap_perm _ i.toNat j.toNat
        (by rw [pqRawSlots_length hN]; exact hi)
        (by rw [pqRawSlots_length hN]; exact hj)
  · intro Jloop hJloop
    rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJloop 4 (0#64, ()) m ⟨rfl, by decide, hm⟩

/-! ## 3. `frat_pq_add_slot_wp` -/

private theorem addc2_symbolic {B a0 a1 b0 b1 s0 s1 : Nat} {c1 : Bool}
    (h1 : c1.toNat * B + s0 = a0 + b0 + 0) (h2 : 0 * B + s1 = a1 + b1 + c1.toNat) :
    s0 + B * s1 = (a0 + B * a1) + (b0 + B * b1) := by
  rw [Nat.zero_mul, Nat.zero_add] at h2; rw [h2, Nat.mul_add, Nat.mul_add]
  cases c1
  · rw [Bool.toNat_false, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h1
    rw [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, h1]; ac_rfl
  · rw [Bool.toNat_true, Nat.one_mul, Nat.add_zero] at h1
    rw [Bool.toNat_true, Nat.mul_one,
      show s0 + (B * a1 + B * b1 + B) = (B + s0) + (B * a1 + B * b1) by ac_rfl, h1]; ac_rfl

private theorem subb2_symbolic {B a0 a1 b0 b1 d0 d1 : Nat} {w0 w1 : Bool}
    (hd0 : d0 < B) (hd1 : d1 < B) (hle : b0 + B * b1 ≤ a0 + B * a1)
    (h1 : d0 + b0 + 0 = a0 + w0.toNat * B) (h2 : d1 + b1 + w0.toNat = a1 + w1.toNat * B) :
    d0 + B * d1 = (a0 + B * a1) - (b0 + B * b1) := by
  rw [Nat.add_zero] at h1
  have hD : d0 + B * d1 < B * B :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hd0 _)
      (by rw [show B + B * d1 = B * (d1 + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
          exact Nat.mul_le_mul_left B hd1)
  have hcomb : (d0 + B * d1) + (b0 + B * b1) + w0.toNat * B =
      (a0 + B * a1) + w1.toNat * (B * B) + w0.toNat * B := by
    have h2B := congrArg (B * ·) h2
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2B
    have hsum := congr (congrArg (· + ·) h1) h2B
    have hL : (d0 + b0) + (B * d1 + B * b1 + B * w0.toNat) =
        (d0 + B * d1) + (b0 + B * b1) + w0.toNat * B := by rw [Nat.mul_comm B w0.toNat]; ac_rfl
    have hR : (a0 + w0.toNat * B) + (B * a1 + B * (w1.toNat * B)) =
        (a0 + B * a1) + w1.toNat * (B * B) + w0.toNat * B := by
      rw [← Nat.mul_assoc, Nat.mul_comm B w1.toNat, Nat.mul_assoc]; ac_rfl
    rwa [hL, hR] at hsum
  have hmain := Nat.add_right_cancel hcomb
  cases w1
  · rw [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hmain
    exact Nat.eq_sub_of_add_eq hmain
  · rw [Bool.toNat_true, Nat.one_mul] at hmain
    have hlt := Nat.add_lt_add_of_lt_of_le hD hle
    rw [Nat.add_comm (B * B)] at hlt
    exact False.elim (Nat.ne_of_lt hlt hmain)

private theorem pq_u128_lt_of_hi_lt {lo1 hi1 lo2 hi2 : BitVec 64} (hlt : hi1.toNat < hi2.toNat) :
    lo1.toNat + 2 ^ 64 * hi1.toNat < lo2.toNat + 2 ^ 64 * hi2.toNat := by
  have h1 : lo1.toNat + 2 ^ 64 * hi1.toNat < 2 ^ 64 * (hi1.toNat + 1) := by
    rw [Nat.mul_succ, Nat.add_comm (2 ^ 64 * hi1.toNat)]
    exact Nat.add_lt_add_right lo1.isLt _
  exact Nat.lt_of_lt_of_le h1
    (Nat.le_trans (Nat.mul_le_mul_left _ hlt) (Nat.le_add_left _ _))

private theorem pq_int_diff_pos {a b : Nat} (hle : b ≤ a) :
    ((a - b : Nat) : Int) = (a : Int) + -(b : Int) := by
  rw [Int.ofNat_sub hle, Int.sub_eq_add_neg]

private theorem pq_int_diff_neg {a b : Nat} (hle : b ≤ a) :
    -((a - b : Nat) : Int) = -(a : Int) + (b : Int) := by
  rw [Int.ofNat_sub hle, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm]

private theorem frat_pq_norm_jmp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {sBase lo hi : BitVec 64} {Jsign : Cont [i64]} {m : Mem 64}
    (hJ : ∀ sv : BitVec 64,
      sv = (if lo = 0#64 && hi = 0#64 then 0#64 else sBase) → Jsign (sv, ()) m) :
    wp Γ Q X (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var lo) (Arg.imm 0#64)) fun p1 =>
      Expr.jnz (Arg.var p1.fst) (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var hi)
        (Arg.imm 0#64)) fun p2 => Expr.jnz (Arg.var p2.fst) (Expr.jump Jsign (Arg.imm 0#64, ()))
        (Expr.jump Jsign (Arg.var sBase, ()))) (Expr.jump Jsign (Arg.var sBase, ()))) m := by
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hloB; dsimp only [Arg.val, CmpOp.evalBits] at hloB
    have hlo : lo = 0#64 := of_decide_eq_true hloB
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hhiB; dsimp only [Arg.val, CmpOp.evalBits] at hhiB
      rw [wp_jump]; exact hJ 0#64 (by rw [hlo, of_decide_eq_true hhiB]; rfl)
    · intro hhiB; dsimp only [Arg.val, CmpOp.evalBits] at hhiB
      rw [wp_jump]; exact hJ sBase (by
        rw [decide_eq_false (of_decide_eq_false hhiB), Bool.and_false, ite_eq_right (by decide)])
  · intro hloB; dsimp only [Arg.val, CmpOp.evalBits] at hloB
    rw [wp_jump]; exact hJ sBase (by
      rw [decide_eq_false (of_decide_eq_false hloB), Bool.false_and, ite_eq_right (by decide)])

public theorem frat_pq_add_slot_wp (Γ : Env) :
    ∀ xs m Q X, fratPqAddSlotSpec xs m Q X → Func.wp Γ frat_pq_add_slot.body xs m Q X := by
  rintro ⟨(accPtr : BitVec 64), (termPtr : BitVec 64), ⟨⟩⟩ m Q X
    ⟨accXs, termXs, R, haccL, htermL, hs1_01, hs2_01, hm, hQ⟩
  have hmTerm : (array64 termPtr termXs ⋆ (array64 accPtr accXs ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hmAcc : (array64 accPtr accXs ⋆ (array64 termPtr termXs ⋆ R)) m := sep_cast hm (by ac_rfl)
  have ha0 : 0 < accXs.length := Nat.lt_of_lt_of_le (by decide) haccL
  have ha1L : 1 < accXs.length := Nat.lt_of_lt_of_le (by decide) haccL
  have ha2L : 2 < accXs.length := Nat.lt_of_lt_of_le (by decide) haccL
  have ha3L : 3 < accXs.length := Nat.lt_of_lt_of_le (by decide) haccL
  have ht1L : 1 < termXs.length := Nat.lt_of_lt_of_le (by decide) htermL
  have ht2L : 2 < termXs.length := Nat.lt_of_lt_of_le (by decide) htermL
  have ht3L : 3 < termXs.length := Nat.lt_of_lt_of_le (by decide) htermL
  dsimp only [Func.wp, frat_pq_add_slot, frat_pq_add_slot_body]
  refine pq_wp_load_off 1 rfl ha1L hmAcc ?_
  refine pq_wp_load_off 2 rfl ha2L hmAcc ?_
  refine pq_wp_load_off 3 rfl ha3L hmAcc ?_
  refine pq_wp_load_off 1 rfl ht1L hmTerm ?_
  refine pq_wp_load_off 2 rfl ht2L hmTerm ?_
  refine pq_wp_load_off 3 rfl ht3L hmTerm ?_
  let s1 := accXs[1]!; let lo1 := accXs[2]!; let hi1 := accXs[3]!
  let s2 := termXs[1]!; let lo2 := termXs[2]!; let hi2 := termXs[3]!
  have hNormEq : ∀ {sKeep vlo vhi : BitVec 64}, (sKeep = 0#64 ∨ sKeep = 1#64) →
      (if sKeep = 0#64 then ((vlo.toNat + 2 ^ 64 * vhi.toNat : Nat) : Int)
        else -((vlo.toNat + 2 ^ 64 * vhi.toNat : Nat) : Int)) =
        signed128Val s1 lo1 hi1 + signed128Val s2 lo2 hi2 →
      ∀ sv, sv = (if vlo = 0#64 && vhi = 0#64 then 0#64 else sKeep) → (sv = 0#64 ∨ sv = 1#64) ∧
        signed128Val sv vlo vhi = signed128Val s1 lo1 hi1 + signed128Val s2 lo2 hi2 := by
    intro sKeep vlo vhi hsK hEq sv hsv
    have hnorm := signed128Val_norm_sign (lo := vlo) (hi := vhi) hsK
    dsimp only at hnorm; rw [← hsv] at hnorm; exact ⟨hnorm.1, hnorm.2.trans hEq⟩
  have hStoreAcc : ∀ (sv vlo vhi : BitVec 64) (mS : Mem 64), (sv = 0#64 ∨ sv = 1#64) →
      signed128Val sv vlo vhi = signed128Val s1 lo1 hi1 + signed128Val s2 lo2 hi2 →
      (array64 accPtr (accXs.set 1 sv) ⋆ (array64 termPtr termXs ⋆ R)) mS →
      ∀ (eTail : Expr Val Cont [i64]),
      eTail = (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p5 =>
               Expr.let_ (op2 (.add i64) (Arg.var accPtr) (Arg.var p5.fst)) fun p6 =>
               Expr.store (Arg.var (t := i64) vlo) (Arg.var p6.fst)
                 (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64)) fun p7 =>
                  Expr.let_ (op2 (.add i64) (Arg.var accPtr) (Arg.var p7.fst)) fun p8 =>
                  Expr.store (Arg.var (t := i64) vhi) (Arg.var p8.fst)
                    (Expr.ret (Arg.imm 1#64, ())))) → wp Γ Q X eTail mS := by
    intro sv vlo vhi mS hsv01 hvalEq hmS eTail heTail; subst heTail
    refine pq_wp_store_off 2 rfl (by rw [List.length_set]; exact ha2L) hmS ?_
    intro mS2 hmS2
    refine pq_wp_store_off 3 rfl (by rw [List.length_set, List.length_set]; exact ha3L) hmS2 ?_
    intro mS3 hmS3; rw [wp_ret]; dsimp only [Arg.val] at hmS3
    let acc' := ((accXs.set 1 sv).set 2 vlo).set 3 vhi
    have hlen' : acc'.length = accXs.length := by
      dsimp only [acc']; rw [List.length_set, List.length_set, List.length_set]
    have hg0 : acc'[0]! = accXs[0]! := by
      dsimp only [acc']
      rw [getElem!_pos _ 0 (hlen' ▸ ha0), getElem!_pos accXs 0 ha0,
        List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
        List.getElem_set_ne (by decide)]
    have hg1 : acc'[1]! = sv := by
      dsimp only [acc']; rw [getElem!_pos _ 1 (hlen' ▸ ha1L), List.getElem_set_ne (by decide),
        List.getElem_set_ne (by decide), List.getElem_set_self]
    have hg2 : acc'[2]! = vlo := by
      dsimp only [acc']; rw [getElem!_pos _ 2 (hlen' ▸ ha2L), List.getElem_set_ne (by decide),
        List.getElem_set_self]
    have hg3 : acc'[3]! = vhi := by
      dsimp only [acc']; rw [getElem!_pos _ 3 (hlen' ▸ ha3L), List.getElem_set_self]
    refine hQ 1#64 acc' mS3 hlen' (Or.inr rfl)
      (fun _ => ⟨hg0, hg1.symm ▸ hsv01, by rw [hg1, hg2, hg3]; exact hvalEq⟩)
      (sep_cast hmS3 (by ac_rfl))
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hsEqB; dsimp only [Arg.val, CmpOp.evalBits] at hsEqB
    have hsEq : s1 = s2 := of_decide_eq_true hsEqB
    refine wp_addc _ _ _ _ fun lo c1 hadd1 => ?_; refine wp_addc _ _ _ _ fun hi c2 hadd2 => ?_
    dsimp only [Arg.val] at hadd1 hadd2; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hQ 0#64 accXs m rfl (Or.inl rfl) (fun h => nomatch h) hm
    · intro hc2F; dsimp only [Arg.val] at hc2F; subst hc2F
      have hsum : lo.toNat + 2 ^ 64 * hi.toNat =
          (lo1.toNat + 2 ^ 64 * hi1.toNat) + (lo2.toNat + 2 ^ 64 * hi2.toNat) :=
        addc2_symbolic hadd1 hadd2
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩; dsimp only
      refine frat_pq_norm_jmp_wp fun sv hsv => ?_; apply hJsign (sv, ()) m
      refine wp_store_array64 (i := 1) (by dsimp only [Arg.val]; rfl) ha1L hmAcc ?_
      intro m1 hm1; dsimp only [Arg.val] at hm1
      have hok := hNormEq hs1_01 (by
        rw [signed128Val_eq_mag hs1_01, ← hsEq, signed128Val_eq_mag hs1_01, hsum]
        rcases hs1_01 with h0 | h1
        · rw [h0, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, Int.natCast_add]
        · rw [h1, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            Int.natCast_add, Int.neg_add])
        sv hsv
      exact hStoreAcc sv lo hi m1 hok.1 hok.2 hm1 _ (by simp only [op2_eq_mk]; rfl)
  · intro hsNeB; dsimp only [Arg.val, CmpOp.evalBits] at hsNeB
    have hsNe : s1 ≠ s2 := of_decide_eq_false hsNeB
    intro ⟨Jge, ⟨⟩⟩ ⟨hJge, _⟩; dsimp only
    let mag1 := lo1.toNat + 2 ^ 64 * hi1.toNat; let mag2 := lo2.toNat + 2 ^ 64 * hi2.toNat
    have hAfterGe : ∀ ge12 : Bool,
        (ge12 = true → mag2 ≤ mag1) → (ge12 = false → mag1 < mag2) → Jge (ge12, ()) m := by
      intro ge12 hgeT hgeF; apply hJge (ge12, ()) m
      intro ⟨Jsub, ⟨⟩⟩ ⟨hJsub, _⟩; dsimp only
      rw [wp_jnz]; constructor
      · intro hge; dsimp only [Arg.val] at hge; have hle12 : mag2 ≤ mag1 := hgeT hge
        refine wp_subb _ _ _ _ fun vlo b1 hsub1 => ?_; refine wp_subb _ _ _ _ fun vhi b2 hsub2 => ?_
        dsimp only [Arg.val] at hsub1 hsub2
        have hdiff := subb2_symbolic vlo.isLt vhi.isLt hle12 hsub1 hsub2
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩; dsimp only
        refine frat_pq_norm_jmp_wp fun sv hsv => ?_; apply hJsign (sv, ()) m
        refine wp_store_array64 (i := 1) (by dsimp only [Arg.val]; rfl) ha1L hmAcc ?_
        intro m1 hm1; rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢; apply hJsub _ m1
        have hok := hNormEq hs1_01 (by
          rw [signed128Val_eq_mag hs1_01, signed128Val_eq_mag hs2_01, hdiff]
          rcases hs1_01 with h1 | h1 <;> rcases hs2_01 with h2 | h2
          · exact absurd (h1.trans h2.symm) hsNe
          · rw [h1, h2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide)]
            exact pq_int_diff_pos hle12
          · rw [h1, h2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
            exact pq_int_diff_neg hle12
          · exact absurd (h1.trans h2.symm) hsNe) sv hsv
        exact hStoreAcc sv vlo vhi m1 hok.1 hok.2 hm1 _ (by simp only [op2_eq_mk]; rfl)
      · intro hnge; dsimp only [Arg.val] at hnge
        have hle21 : mag1 ≤ mag2 := Nat.le_of_lt (hgeF hnge)
        refine wp_subb _ _ _ _ fun vlo b1 hsub1 => ?_; refine wp_subb _ _ _ _ fun vhi b2 hsub2 => ?_
        dsimp only [Arg.val] at hsub1 hsub2
        have hdiff := subb2_symbolic vlo.isLt vhi.isLt hle21 hsub1 hsub2
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩; dsimp only
        refine frat_pq_norm_jmp_wp fun sv hsv => ?_; apply hJsign (sv, ()) m
        refine wp_store_array64 (i := 1) (by dsimp only [Arg.val]; rfl) ha1L hmAcc ?_
        intro m1 hm1; rw [wp_jump]; dsimp only [vals, Arg.val] at hm1 ⊢; apply hJsub _ m1
        have hok := hNormEq hs2_01 (by
          rw [signed128Val_eq_mag hs1_01, signed128Val_eq_mag hs2_01, hdiff]
          rcases hs1_01 with h1 | h1 <;> rcases hs2_01 with h2 | h2
          · exact absurd (h1.trans h2.symm) hsNe
          · rw [h1, h2, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide),
              Int.add_comm]
            exact pq_int_diff_neg hle21
          · rw [h1, h2, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, Int.add_comm]
            exact pq_int_diff_pos hle21
          · exact absurd (h1.trans h2.symm) hsNe) sv hsv
        exact hStoreAcc sv vlo vhi m1 hok.1 hok.2 hm1 _ (by simp only [op2_eq_mk]; rfl)
    refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
    · intro hgtB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hgtB
      rw [wp_jump]
      exact hAfterGe true (fun _ => Nat.le_of_lt (pq_u128_lt_of_hi_lt (of_decide_eq_true hgtB)))
        (fun h => nomatch h)
    · intro hngtB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hngtB
      have hleHi : hi1.toNat ≤ hi2.toNat := Nat.le_of_not_lt (of_decide_eq_false hngtB)
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro heqHiB; dsimp only [Arg.val, CmpOp.evalBits] at heqHiB
        have heqHi : hi1.toNat = hi2.toNat := congrArg BitVec.toNat (of_decide_eq_true heqHiB)
        refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
        · intro hgeLoB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hgeLoB
          rw [wp_jump]
          exact hAfterGe true (fun _ => by
            dsimp only [mag1, mag2]; rw [heqHi]
            exact Nat.add_le_add_right (of_decide_eq_true hgeLoB) _)
            (fun h => nomatch h)
        · intro hltLoB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hltLoB
          rw [wp_jump]
          exact hAfterGe false (fun h => nomatch h) (fun _ => by
            dsimp only [mag1, mag2]; rw [heqHi]
            exact Nat.add_lt_add_right (Nat.lt_of_not_le (of_decide_eq_false hltLoB)) _)
      · intro hneHiB; dsimp only [Arg.val, CmpOp.evalBits] at hneHiB
        have hltHi : hi1.toNat < hi2.toNat :=
          Nat.lt_of_le_of_ne hleHi (fun h => of_decide_eq_false hneHiB (BitVec.eq_of_toNat_eq h))
        rw [wp_jump]
        exact hAfterGe false (fun h => nomatch h) (fun _ => pq_u128_lt_of_hi_lt hltHi)

/-! ## 4. `frat_polyq_check_wp` -/

private theorem parseW16Pairs_snoc :
    ∀ (k s : Nat),
      parseW16Pairs (k + 1) s =
        parseW16Pairs k s ++
          [((s >>> (128 * k)) &&& mask64,
            (BitVec.ofNat 64 ((s >>> (128 * k + 64)) &&& mask64)).toInt)]
  | 0, _ => rfl
  | k + 1, s => by
    change (s &&& mask64, (BitVec.ofNat 64 ((s >>> 64) &&& mask64)).toInt) ::
        parseW16Pairs (k + 1) (s >>> 128) = _
    rw [parseW16Pairs_snoc k (s >>> 128)]
    change _ :: (_ ++ _) = (_ :: _) ++ _
    rw [List.cons_append, ← Nat.shiftRight_add, ← Nat.shiftRight_add]
    have h1 : 128 + 128 * k = 128 * (k + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have h2 : 128 + (128 * k + 64) = 128 * (k + 1) + 64 := by rw [← Nat.add_assoc, h1]
    rw [h1, h2]

private theorem bv64_slt_zero_abs (cw : BitVec 64) :
    let neg := CmpOp.slt.evalBits cw 0#64
    let mag : BitVec 64 := if neg then 0#64 - cw else cw
    (neg = true ↔ cw.toInt < 0) ∧
    (mag = 0#64 ↔ cw.toInt = 0) ∧
    mag.toNat = cw.toInt.natAbs := by
  dsimp only [CmpOp.evalBits, BitVec.slt]
  have h0I : (0#64 : BitVec 64).toInt = 0 := rfl
  have hneg : decide (cw.toInt < (0#64 : BitVec 64).toInt) = true ↔ cw.toInt < 0 := by
    rw [h0I, decide_eq_true_iff]
  have hti := BitVec.toInt_eq_toNat_cond cw
  by_cases h2 : 2 * cw.toNat < 2 ^ 64
  · rw [ite_eq_left h2] at hti
    have hge0 : ¬ cw.toInt < 0 := by rw [hti]; exact Int.not_lt.mpr (Int.natCast_nonneg _)
    have hf : decide (cw.toInt < (0#64 : BitVec 64).toInt) = false :=
      decide_eq_false (h0I.symm ▸ hge0)
    refine ⟨hneg, ?_, ?_⟩
    · rw [hf, ite_eq_right (by decide)]
      refine ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq ?_⟩
      rw [hti] at h; exact Int.ofNat.inj h
    · rw [hf, ite_eq_right (by decide), hti, Int.natAbs_natCast]
  · rw [ite_eq_right h2] at hti
    have hcwPos : 0 < cw.toNat := by
      cases h : cw.toNat
      · exact False.elim (h2 (by rw [h]; decide))
      · exact Nat.succ_pos _
    have hsubLt : 2 ^ 64 - cw.toNat < 2 ^ 64 := Nat.sub_lt (by decide) hcwPos
    have hsubPos : 0 < 2 ^ 64 - cw.toNat := Nat.sub_pos_of_lt cw.isLt
    have hc : cw.toInt < 0 := by
      have h := Int.add_lt_add_right (Int.ofNat_lt.mpr cw.isLt) (-(↑(2 ^ 64 : Nat) : Int))
      rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg, Int.sub_self, ← hti] at h
      exact h
    have hpos : decide (cw.toInt < (0#64 : BitVec 64).toInt) = true := hneg.mpr hc
    have hsub : (0#64 - cw).toNat = 2 ^ 64 - cw.toNat := by
      rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
        Nat.mod_eq_of_lt hsubLt]
    refine ⟨hneg, ?_, ?_⟩
    · rw [hpos, ite_eq_left rfl]
      exact ⟨fun h => False.elim (Nat.ne_of_gt hsubPos (hsub ▸ congrArg BitVec.toNat h)),
        fun h => False.elim (Int.ne_of_lt hc h)⟩
    · rw [hpos, ite_eq_left rfl, hsub]
      have hnegEq : -cw.toInt = ((2 ^ 64 - cw.toNat : Nat) : Int) := by
        rw [hti, Int.neg_sub, Int.ofNat_sub (Nat.le_of_lt cw.isLt)]
      have hnat := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hc)
      rw [hnegEq] at hnat
      exact (Int.ofNat.inj hnat).symm

private theorem signed128_scale (cw d lo hi : BitVec 64) (flip : Bool)
    (hmul : hi.toNat * 2 ^ 64 + lo.toNat =
      (if CmpOp.slt.evalBits cw 0#64 then 0#64 - cw else cw).toNat * d.toNat) :
    let neg := CmpOp.slt.evalBits cw 0#64
    let mag := if neg then 0#64 - cw else cw
    let s := if mag = 0#64 then 0#64 else
      if neg then (if flip then 0#64 else 1#64) else (if flip then 1#64 else 0#64)
    let s' := if lo = 0#64 && hi = 0#64 then 0#64 else s
    (s' = 0#64 ∨ s' = 1#64) ∧
    signed128Val s' lo hi = (if flip then -(d.toNat : Int) else (d.toNat : Int)) * cw.toInt := by
  intro neg mag s s'
  have hs01 : s = 0#64 ∨ s = 1#64 := by
    dsimp only [s]; by_cases hm0 : mag = 0#64
    · rw [ite_eq_left hm0]; exact Or.inl rfl
    · rw [ite_eq_right hm0]
      cases hneg : neg <;> cases flip <;> simp
  have hnorm := signed128Val_norm_sign (s := s) (lo := lo) (hi := hi) hs01
  dsimp only at hnorm; refine ⟨hnorm.1, ?_⟩
  have hmagProd : lo.toNat + 2 ^ 64 * hi.toNat = mag.toNat * d.toNat := by
    rw [Nat.add_comm, Nat.mul_comm (2 ^ 64), hmul]
  rw [hnorm.2, hmagProd]
  have habs := bv64_slt_zero_abs cw; dsimp only at habs
  change (neg = true ↔ cw.toInt < 0) ∧ (mag = 0#64 ↔ cw.toInt = 0) ∧
    mag.toNat = cw.toInt.natAbs at habs
  rw [habs.2.2]; dsimp only [s]
  by_cases hm0 : mag = 0#64
  · have hcw0 : cw.toInt = 0 := habs.2.1.mp hm0
    cases flip <;> simp [hm0, hcw0]
  · simp only [hm0, ↓reduceIte]
    by_cases hneg : neg = true
    · have hlt0 : cw.toInt < 0 := habs.1.mp hneg
      have habsNeg : (cw.toInt.natAbs : Int) = -cw.toInt :=
        Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hlt0)
      cases flip
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide]
        rw [Int.natCast_mul, habsNeg, Int.neg_mul, Int.neg_neg, Int.mul_comm]
      · simp only [hneg, ↓reduceIte]
        rw [Int.natCast_mul, habsNeg, Int.neg_mul, Int.neg_mul, Int.mul_comm]
    · have hge0 : 0 ≤ cw.toInt := Int.not_lt.mp (fun h => hneg (habs.1.mpr h))
      cases flip
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
        rw [Int.natCast_mul, Int.natAbs_of_nonneg hge0, Int.mul_comm]
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide]
        rw [Int.natCast_mul, Int.natAbs_of_nonneg hge0, Int.neg_mul, Int.mul_comm]

private theorem frat_pq_swap4_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_pq_swap4" fratPqSwap4Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {basePtr i j : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (xs : List (BitVec 64)) (N : Nat) {R : Mem 64 → Prop}
    (hN : 4 * N ≤ xs.length) (hi : i.val.toNat < N) (hj : j.val.toNat < N)
    (hm : (array64 basePtr.val xs ⋆ R) m)
    (hk : ∀ xs' m',
      xs'.length = xs.length →
      (pqRawSlots N xs').Perm (pqRawSlots N xs) →
      (array64 basePtr.val xs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "frat_pq_swap4"
      (basePtr, i, j, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨xs, N, R, hN, hi, hj, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem frat_pq_add_slot_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_pq_add_slot" fratPqAddSlotSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {accPtr termPtr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (accXs termXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (haL : 4 ≤ accXs.length) (htL : 4 ≤ termXs.length)
    (hsA : accXs[1]! = 0#64 ∨ accXs[1]! = 1#64)
    (hsT : termXs[1]! = 0#64 ∨ termXs[1]! = 1#64)
    (hm : (array64 accPtr.val accXs ⋆ array64 termPtr.val termXs ⋆ R) m)
    (hk : ∀ rc accXs' m',
      accXs'.length = accXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        accXs'[0]! = accXs[0]! ∧
        (accXs'[1]! = 0#64 ∨ accXs'[1]! = 1#64) ∧
        signed128Val accXs'[1]! accXs'[2]! accXs'[3]! =
          signed128Val accXs[1]! accXs[2]! accXs[3]! +
          signed128Val termXs[1]! termXs[2]! termXs[3]!) →
      (array64 accPtr.val accXs' ⋆ array64 termPtr.val termXs ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_pq_add_slot"
      (accPtr, termPtr, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨accXs, termXs, R, haL, htL, hsA, hsT, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem polyq_phase2_shellsort_wp {Γ : Env}
    (hSwap : Γ.Has "frat_pq_swap4" fratPqSwap4Spec)
    {Q : Post [i64]} {X : XPost}
    {workPtr totRecs : Val i64} {wXsB : List (BitVec 64)}
    {R_rest : Mem 64 → Prop} {mB : Mem 64}
    {eNext : Expr Val Cont [i64]}
    (h4N : 4 * totRecs.toNat ≤ wXsB.length)
    (hmB : (array64 workPtr wXsB ⋆ R_rest) mB)
    (hk : ∀ wXsSorted mS,
      wXsSorted.length = wXsB.length →
      (pqRawSlots totRecs.toNat wXsSorted).Perm (pqRawSlots totRecs.toNat wXsB) →
      (array64 workPtr wXsSorted ⋆ R_rest) mS →
      wp Γ Q X eNext mS) :
    wp Γ Q X
      (Expr.let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun psh0 =>
       Expr.let_ (op2 (.lshr i64) (Arg.var totRecs) (Arg.var psh0.fst)) fun pgap0 =>
       Expr.group
         (fun (Jgap : Tup Cont [[i64]]) =>
           Blocks.cons (fun (sg : Tup Val [i64]) =>
             let gap := sg.fst
             Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var gap) (Arg.imm 0#64)) fun pcg =>
             Expr.jnz (Arg.var pcg.fst)
               (Expr.group
                 (fun (Jk : Tup Cont [[i64]]) =>
                   Blocks.cons (fun (sk : Tup Val [i64]) =>
                     let k := sk.fst
                     Expr.let_ (op2 (.cmp .ult i64 Ty.bool) (Arg.var k) (Arg.var totRecs))
                       fun pck =>
                     Expr.jnz (Arg.var pck.fst)
                       (Expr.group
                         (fun _ => Blocks.cons (fun (_ : Tup Val [i64]) =>
                           Expr.let_ (op2 (.add i64) (Arg.var k) (Arg.imm 1#64)) fun pk1 =>
                           Expr.jump Jk.fst (Arg.var pk1.fst, ())) Blocks.nil)
                         fun Jbrk =>
                         Expr.group
                           (fun (Jj : Tup Cont [[i64]]) =>
                             Blocks.cons (fun (sj : Tup Val [i64]) =>
                               let j := sj.fst
                               Expr.let_ (op2 (.cmp .uge i64 Ty.bool) (Arg.var j) (Arg.var gap))
                                 fun pcj =>
                               Expr.jnz (Arg.var pcj.fst)
                                 (Expr.let_ (op2 (.sub i64) (Arg.var j) (Arg.var gap)) fun pp1 =>
                                  Expr.let_ (op2 (.mul i64) (Arg.imm 4#64) (Arg.var pp1.fst))
                                    fun p6 =>
                                  Expr.let_ (op2 (.mul i64) (Arg.var p6.fst) (Arg.imm 8#64))
                                    fun p7 =>
                                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p7.fst))
                                    fun p8 =>
                                  Expr.load i64 (Arg.var p8.fst) fun m1 =>
                                  Expr.let_ (op2 (.mul i64) (Arg.imm 4#64) (Arg.var j)) fun p9 =>
                                  Expr.let_ (op2 (.mul i64) (Arg.var p9.fst) (Arg.imm 8#64))
                                    fun p10 =>
                                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p10.fst))
                                    fun p11 =>
                                  Expr.load i64 (Arg.var p11.fst) fun m2 =>
                                  Expr.let_ (op2 (.cmp .ule i64 Ty.bool) (Arg.var m1) (Arg.var m2))
                                    fun p12 =>
                                  Expr.jnz (Arg.var p12.fst)
                                    (Expr.jump Jbrk.fst (Arg.var j, ()))
                                    (Expr.call (as := [i64, i64, i64]) (bs := []) "frat_pq_swap4"
                                      (Arg.var workPtr, Arg.var pp1.fst, Arg.var j, ()) fun _ =>
                                     Expr.jump Jj.fst (Arg.var pp1.fst, ())))
                                 (Expr.jump Jbrk.fst (Arg.var j, ())))
                             Blocks.nil)
                           fun Jj => Expr.jump Jj.fst (Arg.var k, ()))
                       (Expr.let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun psh1 =>
                        Expr.let_ (op2 (.lshr i64) (Arg.var gap) (Arg.var psh1.fst)) fun pgap1 =>
                        Expr.jump Jgap.fst (Arg.var pgap1.fst, ())))
                   Blocks.nil)
                 fun Jk => Expr.jump Jk.fst (Arg.var gap, ()))
               eNext)
           Blocks.nil)
         fun Jgap => Expr.jump Jgap.fst (Arg.var pgap0.fst, ())) mB := by
  refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
  let InvGap : Nat → Tup Val [i64] → Mem 64 → Prop :=
    fun gNat ⟨gap, ⟨⟩⟩ mG =>
      ∃ wXsG, gNat = gap.toNat ∧ gap.toNat ≤ totRecs.toNat ∧
        wXsG.length = wXsB.length ∧
        (pqRawSlots totRecs.toNat wXsG).Perm (pqRawSlots totRecs.toNat wXsB) ∧
        (array64 workPtr wXsG ⋆ R_rest) mG
  refine wp_loop_group InvGap ?_ ?_
  · rintro Jgap gNat ⟨(gap : BitVec 64), ⟨⟩⟩ mG hIHg ⟨wXsG, hgEq, hgapLe, hwGL, hpermG, hmG⟩
    dsimp only [Blocks.get_here]
    refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
    · intro hgapPosB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hgapPosB
      have hgapPos : 0 < gap.toNat := of_decide_eq_true hgapPosB
      let InvK : Nat → Tup Val [i64] → Mem 64 → Prop :=
        fun kRem ⟨k, ⟨⟩⟩ mK =>
          ∃ wXsK, kRem = totRecs.toNat - k.toNat ∧ k.toNat ≤ totRecs.toNat ∧
            wXsK.length = wXsB.length ∧
            (pqRawSlots totRecs.toNat wXsK).Perm (pqRawSlots totRecs.toNat wXsB) ∧
            (array64 workPtr wXsK ⋆ R_rest) mK
      refine wp_loop_group InvK ?_ ?_
      · rintro Jk kRem ⟨(k : BitVec 64), ⟨⟩⟩ mK hIHk ⟨wXsK, hkEq, hkLe, hwKL, hpermK, hmK⟩
        dsimp only [Blocks.get_here]
        refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
        · intro hkLtB
          dsimp only [Arg.val, CmpOp.evalBits] at hkLtB
          have hkLt : k.toNat < totRecs.toNat := of_decide_eq_true hkLtB
          intro ⟨Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
          dsimp only
          have hBreak : ∀ (jEnd : BitVec 64) (wXsE : List (BitVec 64)) (mE : Mem 64),
              wXsE.length = wXsB.length →
              (pqRawSlots totRecs.toNat wXsE).Perm (pqRawSlots totRecs.toNat wXsB) →
              (array64 workPtr wXsE ⋆ R_rest) mE →
              Jbrk (jEnd, ()) mE := by
            intro jEnd wXsE mE hwEL hpermE hmE
            apply hJbrk (jEnd, ()) mE
            refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
            have hk1N : (k + 1#64).toNat = k.toNat + 1 := pq_add1_toNat_of_lt hkLt
            exact hIHk (totRecs.toNat - (k + 1#64).toNat) (k + 1#64, ()) mE
              (hkEq ▸ hk1N ▸ pq_sub_lt_of_lt hkLt) ⟨wXsE, rfl, hk1N ▸ hkLt, hwEL, hpermE, hmE⟩
          let InvJ : Nat → Tup Val [i64] → Mem 64 → Prop := fun jNat ⟨j, ⟨⟩⟩ mJ =>
            ∃ wXsJ, jNat = j.toNat ∧ j.toNat < totRecs.toNat ∧ wXsJ.length = wXsB.length ∧
              (pqRawSlots totRecs.toNat wXsJ).Perm (pqRawSlots totRecs.toNat wXsB) ∧
              (array64 workPtr wXsJ ⋆ R_rest) mJ
          refine wp_loop_group InvJ ?_ ?_
          · rintro Jj jNat ⟨(j : BitVec 64), ⟨⟩⟩ mJ hIHj ⟨wXsJ, hjEq, hjLt, hwJL, hpermJ, hmJ⟩
            dsimp only [Blocks.get_here]
            refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
            · intro hjGeB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hjGeB
              have hjGe : gap.toNat ≤ j.toNat := of_decide_eq_true hjGeB
              have hp1N : (j - gap).toNat = j.toNat - gap.toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr hjGe)
              have hp1LtJ : (j - gap).toNat < j.toNat :=
                hp1N ▸ Nat.sub_lt (Nat.lt_of_lt_of_le hgapPos hjGe) hgapPos
              have hp1Lt : (j - gap).toNat < totRecs.toNat := Nat.lt_trans hp1LtJ hjLt
              have h4NJ : 4 * totRecs.toNat ≤ wXsJ.length := hwJL.symm ▸ h4N
              refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
              refine wp_step_add_i64 ?_; refine wp_load_array64 (i := 4 * (j - gap).toNat)
                (by dsimp only [Arg.val]; exact pq_idx4_addr workPtr (j - gap))
                (by
                  simpa only [Nat.add_zero] using pq_lt_of_le_mul4 h4NJ hp1Lt (c := 0) (by decide))
                hmJ ?_
              refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_load_array64 (i := 4 * j.toNat)
                (by dsimp only [Arg.val]; exact pq_idx4_addr workPtr j)
                (by simpa only [Nat.add_zero] using pq_lt_of_le_mul4 h4NJ hjLt (c := 0) (by decide))
                hmJ ?_
              refine wp_step_cmp_i64 .ule ?_; rw [wp_jnz]; constructor
              · intro _; rw [wp_jump]; exact hBreak j wXsJ mJ hwJL hpermJ hmJ
              · intro _
                apply frat_pq_swap4_call_wp hSwap wXsJ totRecs.toNat h4NJ
                  (by dsimp only [Arg.val]; exact hp1Lt) (by dsimp only [Arg.val]; exact hjLt)
                  (by dsimp only [Arg.val]; exact hmJ)
                intro wXsJ' mJ' hwJ'L hpermStep hmJ'; rw [wp_jump]
                dsimp only [vals, Arg.val] at hmJ' ⊢
                exact hIHj (j - gap).toNat (j - gap, ()) mJ' (hjEq ▸ hp1LtJ)
                  ⟨wXsJ', rfl, hp1Lt, hwJ'L.trans hwJL, hpermStep.trans hpermJ, hmJ'⟩
            · intro _; rw [wp_jump]; exact hBreak j wXsJ mJ hwJL hpermJ hmJ
          · intro Jj hJj; rw [wp_jump]; dsimp only [vals, Arg.val]
            exact hJj k.toNat (k, ()) mK ⟨wXsK, rfl, hkLt, hwKL, hpermK, hmK⟩
        · intro _; refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_; rw [wp_jump]
          dsimp only [vals, Arg.val]
          have hsh := pq_shift1_toNat gap
          exact hIHg (gap.toNat / 2) _ mK (by rw [hgEq]; exact Nat.div_lt_self hgapPos (by decide))
            ⟨wXsK, hsh.symm, by rw [hsh]; exact Nat.le_trans (Nat.div_le_self _ 2) hgapLe,
              hwKL, hpermK, hmK⟩
      · intro Jk hJk; rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hJk (totRecs.toNat - gap.toNat) (gap, ()) mG ⟨wXsG, rfl, hgapLe, hwGL, hpermG, hmG⟩
    · intro _; exact hk wXsG mG hwGL hpermG hmG
  · intro Jgap hJgap; rw [wp_jump]; dsimp only [vals, Arg.val]
    have hsh0 := pq_shift1_toNat totRecs
    exact hJgap (totRecs.toNat / 2) _ mB
      ⟨wXsB, hsh0.symm, by rw [hsh0]; exact Nat.div_le_self _ 2, rfl, List.Perm.refl _, hmB⟩

private theorem polyq_check_acc_zero_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr : BitVec 64} {wXsC : List (BitVec 64)} {R_rest : Mem 64 → Prop} {mC : Mem 64}
    {kZero : Expr Val Cont [i64]}
    (h4 : 4 ≤ wXsC.length) (hmC : (array64 workPtr wXsC ⋆ R_rest) mC)
    (hRej : Q (0#64, ()) mC)
    (hk : wXsC[2]! = 0#64 → wXsC[3]! = 0#64 → wp Γ Q X kZero mC) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
       Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld_lo =>
       Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_lo) (Arg.imm 0#64)) fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
         (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64)) fun p =>
          Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld_hi =>
          Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_hi) (Arg.imm 0#64)) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ())) kZero)) mC := by
  refine pq_wp_load_off 2 rfl (Nat.lt_of_lt_of_le (by decide) h4) hmC ?_
  refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hRej
  · intro hlo0B; dsimp only [Arg.val, CmpOp.evalBits] at hlo0B
    have hlo0 : wXsC[2]! = 0#64 := Classical.not_not.mp (of_decide_eq_false hlo0B)
    refine pq_wp_load_off 3 rfl (Nat.lt_of_lt_of_le (by decide) h4) hmC ?_
    refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hRej
    · intro hhi0B; dsimp only [Arg.val, CmpOp.evalBits] at hhi0B
      exact hk hlo0 (Classical.not_not.mp (of_decide_eq_false hhi0B))

private theorem polyq_phase3_sweep_wp {Γ : Env}
    (hAddSlot : Γ.Has "frat_pq_add_slot" fratPqAddSlotSpec)
    {Q : Post [i64]} {X : XPost}
    {workPtr totRecs : Val i64} {wXsSorted : List (BitVec 64)}
    {R_rest : Mem 64 → Prop} {mS : Mem 64}
    (h1N : 1 ≤ totRecs.toNat) (h4N : 4 * totRecs.toNat ≤ wXsSorted.length)
    (hsigns : ∀ r < totRecs.toNat,
      wXsSorted[4 * r + 1]! = 0#64 ∨ wXsSorted[4 * r + 1]! = 1#64)
    (hmS : (array64 workPtr wXsSorted ⋆ R_rest) mS)
    (hDone : ∀ (rc : BitVec 64) (wXsF : List (BitVec 64)) (mF : Mem 64),
      wXsF.length = wXsSorted.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ {α : Type} [Lean.Grind.Field α] (ctx : Lean.Grind.CommRing.Context α),
        evalTerms ctx (pqTermsOfWords totRecs.toNat wXsSorted) = 0) →
      (array64 workPtr wXsF ⋆ R_rest) mF →
      Q (rc, ()) mF) :
    wp Γ Q X
      (Expr.group
        (fun (Jsw : Tup Cont [[i64]]) =>
          Blocks.cons (fun (si : Tup Val [i64]) =>
            let idx := si.fst
            Expr.let_ (op2 (.cmp .ult i64 Ty.bool) (Arg.var idx) (Arg.var totRecs)) fun pci =>
            Expr.jnz (Arg.var pci.fst)
              (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p3 =>
               Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p3.fst)) fun p4 =>
               Expr.load i64 (Arg.var p4.fst) fun cur_mon =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 32#64) (Arg.var idx)) fun p5 =>
               Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p5.fst)) fun pcur =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p7 =>
               Expr.let_ (op2 (.add i64) (Arg.var pcur.fst) (Arg.var p7.fst)) fun p8 =>
               Expr.load i64 (Arg.var p8.fst) fun m_cur =>
               Expr.group
                 (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                   Expr.let_ (op2 (.add i64) (Arg.var idx) (Arg.imm 1#64)) fun pidx1 =>
                   Expr.jump Jsw.fst (Arg.var pidx1.fst, ())) Blocks.nil)
                 fun Jstep =>
                 Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var m_cur) (Arg.var cur_mon)) fun peq =>
                 Expr.jnz (Arg.var peq.fst)
                   (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_pq_add_slot"
                     (Arg.var workPtr, Arg.var pcur.fst, ()) fun prc =>
                    Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var prc.fst) (Arg.imm 0#64))
                      fun pz =>
                    Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0#64, ()))
                      (Expr.jump Jstep.fst ()))
                   (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
                    Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
                    Expr.load i64 (Arg.var p.fst) fun ld_lo =>
                    Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_lo) (Arg.imm 0#64)) fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                      (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64)) fun p =>
                       Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
                       Expr.load i64 (Arg.var p.fst) fun ld_hi =>
                       Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_hi) (Arg.imm 0#64))
                         fun p =>
                       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                         (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun pa0 =>
                          Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var pa0.fst))
                            fun pa0' =>
                          Expr.store (Arg.var m_cur) (Arg.var pa0'.fst)
                            (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun pa1 =>
                             Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var pa1.fst))
                               fun pa1' =>
                             Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun pc1 =>
                             Expr.let_ (op2 (.add i64) (Arg.var pcur.fst) (Arg.var pc1.fst))
                               fun pc1' =>
                             Expr.load i64 (Arg.var pc1'.fst) fun lds =>
                             Expr.store (Arg.var lds) (Arg.var pa1'.fst)
                               (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun pa2 =>
                                Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var pa2.fst))
                                  fun pa2' =>
                                Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun pc2 =>
                                Expr.let_ (op2 (.add i64) (Arg.var pcur.fst) (Arg.var pc2.fst))
                                  fun pc2' =>
                                Expr.load i64 (Arg.var pc2'.fst) fun ldlo =>
                                Expr.store (Arg.var ldlo) (Arg.var pa2'.fst)
                                  (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64))
                                    fun pa3 =>
                                   Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var pa3.fst))
                                     fun pa3' =>
                                   Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64))
                                     fun pc3 =>
                                   Expr.let_ (op2 (.add i64) (Arg.var pcur.fst) (Arg.var pc3.fst))
                                     fun pc3' =>
                                   Expr.load i64 (Arg.var pc3'.fst) fun ldhi =>
                                   Expr.store (Arg.var ldhi) (Arg.var pa3'.fst)
                                     (Expr.jump Jstep.fst ()))))))))
              (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
               Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
               Expr.load i64 (Arg.var p.fst) fun ld_lo =>
               Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_lo) (Arg.imm 0#64)) fun p =>
               Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                 (Expr.let_ (op2 (.mul i64) (Arg.imm 3#64) (Arg.imm 8#64)) fun p =>
                  Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p.fst)) fun p =>
                  Expr.load i64 (Arg.var p.fst) fun ld_hi =>
                  Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var ld_hi) (Arg.imm 0#64)) fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0#64, ()))
                    (Expr.ret (Arg.imm 1#64, ())))))
          Blocks.nil)
        fun Jsw => Expr.jump Jsw.fst (Arg.imm 1#64, ())) mS := by
  let terms0 := pqTermsOfWords totRecs.toNat wXsSorted
  have hterms0L : terms0.length = totRecs.toNat := pqTermsOfWords_length h4N
  have h4LenS : 4 ≤ wXsSorted.length := Nat.le_trans (Nat.mul_le_mul_left 4 h1N) h4N
  let Inv : Nat → Tup Val [i64] → Mem 64 → Prop :=
    fun rem ⟨idx, ⟨⟩⟩ mC =>
      ∃ wXsC, rem = totRecs.toNat - idx.toNat ∧
        1 ≤ idx.toNat ∧ idx.toNat ≤ totRecs.toNat ∧
        wXsC.length = wXsSorted.length ∧
        (wXsC[1]! = 0#64 ∨ wXsC[1]! = 1#64) ∧
        (∀ k, 4 ≤ k → k < wXsSorted.length → wXsC[k]! = wXsSorted[k]!) ∧
        (∀ {α : Type} [Lean.Grind.Field α] (ctx : Lean.Grind.CommRing.Context α),
          evalTerms ctx (terms0.take idx.toNat) =
            (signed128Val wXsC[1]! wXsC[2]! wXsC[3]!) • pqMonK ctx 4 wXsC[0]!.toNat) ∧
        (array64 workPtr wXsC ⋆ R_rest) mC
  refine wp_loop_group Inv ?_ ?_
  · rintro Jsw rem ⟨(idx : BitVec 64), ⟨⟩⟩ mC hIH
      ⟨wXsC, hremEq, hidx1, hidxLe, hwCL, hsC01, hpres4, hevalPre, hmC⟩
    dsimp only [Blocks.get_here]
    have h4LenC : 4 ≤ wXsC.length := hwCL.symm ▸ h4LenS
    have h4NC : 4 * totRecs.toNat ≤ wXsC.length := hwCL.symm ▸ h4N
    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
    · intro hidxLtB
      dsimp only [Arg.val, CmpOp.evalBits] at hidxLtB
      have hidxLt : idx.toNat < totRecs.toNat := of_decide_eq_true hidxLtB
      have h4iGe : 4 ≤ 4 * idx.toNat := Nat.mul_le_mul_left 4 hidx1
      have hcurB (c : Nat) (hc : c < 4) : 4 * idx.toNat + c < wXsC.length :=
        pq_lt_of_le_mul4 h4NC hidxLt hc
      have hcurBS (c : Nat) (hc : c < 4) : 4 * idx.toNat + c < wXsSorted.length :=
        hwCL ▸ hcurB c hc
      refine pq_wp_load_off 0 rfl (Nat.lt_of_lt_of_le (by decide) h4LenC) hmC ?_
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine pq_wp_load_off (4 * idx.toNat + 0) (pq_slot32_addr workPtr idx 0)
        (hcurB 0 (by decide)) hmC ?_
      have hcur0 : wXsC[4 * idx.toNat + 0]! = wXsSorted[4 * idx.toNat]! := by
        rw [Nat.add_zero]
        exact hpres4 _ h4iGe (by simpa only [Nat.add_zero] using hcurBS 0 (by decide))
      have htakeSucc : terms0.take (idx.toNat + 1) =
          terms0.take idx.toNat ++
            [(wXsSorted[4 * idx.toNat]!.toNat,
              signed128Val wXsSorted[4 * idx.toNat + 1]!
                wXsSorted[4 * idx.toNat + 2]! wXsSorted[4 * idx.toNat + 3]!)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (hterms0L ▸ hidxLt), Option.toList_some,
          ← getElem!_pos terms0 idx.toNat (hterms0L ▸ hidxLt)]
        dsimp only [terms0]; rw [pqTermsOfWords_getElem! h4N hidxLt]
      intro ⟨Jstep, ⟨⟩⟩ ⟨hJstep, _⟩
      dsimp only
      have hNext : ∀ (wXsN : List (BitVec 64)) (mN : Mem 64),
          wXsN.length = wXsSorted.length →
          (wXsN[1]! = 0#64 ∨ wXsN[1]! = 1#64) →
          (∀ k, 4 ≤ k → k < wXsSorted.length → wXsN[k]! = wXsSorted[k]!) →
          (∀ {α : Type} [Lean.Grind.Field α] (ctx : Lean.Grind.CommRing.Context α),
            evalTerms ctx (terms0.take (idx.toNat + 1)) =
              (signed128Val wXsN[1]! wXsN[2]! wXsN[3]!) • pqMonK ctx 4 wXsN[0]!.toNat) →
          (array64 workPtr wXsN ⋆ R_rest) mN →
          Jstep () mN := by
        intro wXsN mN hwNL hsN hpresN hevalN hmN
        apply hJstep () mN
        refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        have hidx1N : (idx + 1#64).toNat = idx.toNat + 1 := pq_add1_toNat_of_lt hidxLt
        exact hIH (totRecs.toNat - (idx + 1#64).toNat) (idx + 1#64, ()) mN
          (hremEq ▸ hidx1N ▸ pq_sub_lt_of_lt hidxLt)
          ⟨wXsN, rfl, hidx1N ▸ Nat.le_succ_of_le hidx1, hidx1N ▸ hidxLt, hwNL, hsN, hpresN,
            fun {α} [Lean.Grind.Field α] ctx => by rw [hidx1N]; exact hevalN ctx, hmN⟩
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro hmonEqB; dsimp only [Arg.val, CmpOp.evalBits] at hmonEqB
        have hmonEq : wXsSorted[4 * idx.toNat]! = wXsC[0]! := hcur0 ▸ of_decide_eq_true hmonEqB
        let acc0 := wXsC.take 4; let rest0 := wXsC.drop 4
        let mid0 := rest0.take (4 * idx.toNat - 4)
        let cur0 := (rest0.drop (4 * idx.toNat - 4)).take 4
        let post0 := rest0.drop (4 * idx.toNat - 4 + 4)
        have hacc0L : acc0.length = 4 := List.length_take_of_le h4LenC
        have hrestSub : 4 * idx.toNat - 4 + 4 ≤ rest0.length := by
          dsimp only [rest0]; rw [List.length_drop, Nat.sub_add_cancel h4iGe]
          exact Nat.le_sub_of_add_le' (by
            rw [Nat.add_comm 4, ← Nat.mul_succ]
            exact Nat.le_trans (Nat.mul_le_mul_left 4 hidxLt) h4NC)
        have hcur0L : cur0.length = 4 := by
          dsimp only [cur0]; rw [List.length_take_of_le]
          rw [List.length_drop]; exact Nat.le_sub_of_add_le' hrestSub
        have haccGet (c : Nat) (hc : c < 4) : acc0[c]! = wXsC[c]! := by
          rw [getElem!_pos acc0 c (hacc0L ▸ hc),
            getElem!_pos wXsC c (Nat.lt_of_lt_of_le hc h4LenC)]
          exact List.getElem_take
        have hcurGet (c : Nat) (hc : c < 4) : cur0[c]! = wXsSorted[4 * idx.toNat + c]! := by
          rw [getElem!_pos cur0 c (hcur0L ▸ hc)]
          dsimp only [cur0, rest0]
          have hidxEq : 4 + (4 * idx.toNat - 4 + c) = 4 * idx.toNat + c := by
            rw [← Nat.add_assoc, Nat.add_sub_of_le h4iGe]
          rw [List.getElem_take, List.getElem_drop, List.getElem_drop,
            ← getElem!_pos wXsC (4 + (4 * idx.toNat - 4 + c)) (hidxEq ▸ hcurB c hc), hidxEq]
          exact hpres4 _ (Nat.le_trans h4iGe (Nat.le_add_right _ c)) (hcurBS c hc)
        obtain ⟨wp32, hwp32⟩ : ∃ x : BitVec 64, x = (workPtr : BitVec 64) + 32#64 := ⟨_, rfl⟩
        have hsplitAcc : array64 workPtr wXsC =
            (array64 workPtr acc0 ⋆ array64 wp32 rest0) := by
          rw [hwp32]
          simpa only [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl] using
            array64_split2 workPtr wXsC 4 h4LenC
        have hsplitRest := array64_split3 wp32 rest0 (4 * idx.toNat - 4) 4 hrestSub
        have hcurPtrEq : wp32 + BitVec.ofNat 64 (8 * (4 * idx.toNat - 4)) =
            (workPtr : BitVec 64) + 32#64 * idx := hwp32 ▸ pq_cur_ptr_eq workPtr idx hidx1
        obtain ⟨Rmid, hRmid⟩ : ∃ P : Mem 64 → Prop, P =
            (array64 wp32 mid0 ⋆
              array64 (wp32 + BitVec.ofNat 64 (8 * (4 * idx.toNat - 4 + 4))) post0 ⋆
              R_rest) := ⟨_, rfl⟩
        apply frat_pq_add_slot_call_wp hAddSlot acc0 cur0 (R := Rmid)
          (Nat.le_of_eq hacc0L.symm) (Nat.le_of_eq hcur0L.symm)
          (by rw [haccGet 1 (by decide)]; exact hsC01)
          (by rw [hcurGet 1 (by decide)]; exact hsigns idx.toNat hidxLt)
          (by
            dsimp only [Arg.val]
            change (array64 workPtr acc0 ⋆
              array64 ((workPtr : BitVec 64) + 32#64 * idx) cur0 ⋆ Rmid) mC
            rw [hsplitAcc, hsplitRest, hcurPtrEq] at hmC
            rw [hRmid]; dsimp only [mid0, cur0, post0]; exact sep_cast hmC (by ac_rfl))
        intro rc acc1 m1 hacc1L hrc hok1 hm1
        dsimp only [Arg.val] at hm1
        change (array64 workPtr acc1 ⋆
          array64 ((workPtr : BitVec 64) + 32#64 * idx) cur0 ⋆ Rmid) m1 at hm1
        have hacc1L4 : acc1.length = 4 := hacc1L.trans hacc0L
        let wXsN := acc1 ++ rest0
        have hwNL : wXsN.length = wXsSorted.length := by
          dsimp only [wXsN, rest0]
          rw [List.length_append, hacc1L4, List.length_drop, Nat.add_sub_of_le h4LenC, hwCL]
        have hm1Full : (array64 workPtr wXsN ⋆ R_rest) m1 := by
          have hj1 : array64 workPtr wXsN =
              (array64 workPtr acc1 ⋆ array64 wp32 rest0) := by
            dsimp only [wXsN]; rw [hwp32]
            rw [array64_append, hacc1L4, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
          rw [hj1, hsplitRest, hcurPtrEq]; rw [hRmid] at hm1
          dsimp only [mid0, cur0, post0] at hm1; exact sep_cast hm1 (by ac_rfl)
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]
          exact hDone 0#64 wXsN m1 hwNL (Or.inl rfl) (fun h => nomatch h) hm1Full
        · intro hrcNzB; dsimp only [Arg.val, CmpOp.evalBits] at hrcNzB
          have hrc1 : rc = 1#64 :=
            hrc.elim (fun h0 => absurd h0 (of_decide_eq_false hrcNzB)) id
          obtain ⟨h0Eq, hs1', hsumVal⟩ := hok1 hrc1
          rw [wp_jump]
          have hwNGet (c : Nat) (hc : c < 4) : wXsN[c]! = acc1[c]! := by
            rw [getElem!_pos wXsN c (hwNL ▸ Nat.lt_of_lt_of_le hc h4LenS),
              getElem!_pos acc1 c (hacc1L4 ▸ hc)]
            exact List.getElem_append_left (hacc1L4 ▸ hc)
          refine hNext wXsN m1 hwNL (by rw [hwNGet 1 (by decide)]; exact hs1')
            (fun k hk4 hkLt => by
              rw [getElem!_pos wXsN k (hwNL ▸ hkLt)]
              dsimp only [wXsN, rest0]
              have hkEq : 4 + (k - acc1.length) = k := by rw [hacc1L4, Nat.add_sub_of_le hk4]
              have hkb : 4 + (k - acc1.length) < wXsC.length := by rw [hkEq, hwCL]; exact hkLt
              rw [List.getElem_append_right (hacc1L4 ▸ hk4), List.getElem_drop,
                ← getElem!_pos wXsC (4 + (k - acc1.length)) hkb, hkEq]
              exact hpres4 k hk4 hkLt)
            (fun {α} [Lean.Grind.Field α] ctx => ?_) hm1Full
          rw [htakeSucc, evalTerms_append, hevalPre ctx]
          dsimp only [evalTerms]
          rw [Lean.Grind.Semiring.add_zero, hmonEq,
            hwNGet 0 (by decide), h0Eq, haccGet 0 (by decide),
            hwNGet 1 (by decide), hwNGet 2 (by decide), hwNGet 3 (by decide), hsumVal,
            haccGet 1 (by decide), haccGet 2 (by decide), haccGet 3 (by decide),
            hcurGet 1 (by decide), hcurGet 2 (by decide), hcurGet 3 (by decide),
            Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Ring.zsmul_eq_intCast_mul,
            Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Ring.intCast_add,
            Lean.Grind.Semiring.right_distrib]
      · intro _
        refine polyq_check_acc_zero_wp h4LenC hmC
          (hDone 0#64 wXsC mC hwCL (Or.inl rfl) (fun h => nomatch h) hmC) fun hlo0 hhi0 => ?_
        have hlen1 (v0 : BitVec 64) : (wXsC.set 0 v0).length = wXsC.length := List.length_set
        have hlen2 (v0 v1 : BitVec 64) : ((wXsC.set 0 v0).set 1 v1).length = wXsC.length := by
          rw [List.length_set, List.length_set]
        have hlen3 (v0 v1 v2 : BitVec 64) :
            (((wXsC.set 0 v0).set 1 v1).set 2 v2).length = wXsC.length := by
          rw [List.length_set, List.length_set, List.length_set]
        have hne (c : Nat) (k : Nat) (hk : k < 4) : k ≠ 4 * idx.toNat + c :=
          Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_trans h4iGe (Nat.le_add_right _ c)))
        refine pq_wp_store_off 0 rfl (Nat.lt_of_lt_of_le (by decide) h4LenC) hmC ?_
        intro m1 hm1; dsimp only [Arg.val] at hm1; rw [hcur0] at hm1
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine pq_wp_load_off (4 * idx.toNat + 1) (pq_slot32_addr workPtr idx 1)
          (by rw [hlen1]; exact hcurB 1 (by decide)) hm1 ?_
        refine wp_store_array64 (i := 1) (by dsimp only [Arg.val]; rfl)
          (by rw [hlen1]; exact Nat.lt_of_lt_of_le (by decide) h4LenC) hm1 ?_
        intro m2 hm2; dsimp only [Arg.val] at hm2
        rw [getElem!_pos _ (4 * idx.toNat + 1) (by rw [hlen1]; exact hcurB 1 (by decide)),
          List.getElem_set_ne (hne 1 0 (by decide)),
          ← getElem!_pos wXsC _ (hcurB 1 (by decide)),
          hpres4 _ (Nat.le_trans h4iGe (Nat.le_add_right _ 1)) (hcurBS 1 (by decide))] at hm2
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine pq_wp_load_off (4 * idx.toNat + 2) (pq_slot32_addr workPtr idx 2)
          (by rw [hlen2]; exact hcurB 2 (by decide)) hm2 ?_
        refine wp_store_array64 (i := 2) (by dsimp only [Arg.val]; rfl)
          (by rw [hlen2]; exact Nat.lt_of_lt_of_le (by decide) h4LenC) hm2 ?_
        intro m3 hm3; dsimp only [Arg.val] at hm3
        rw [getElem!_pos _ (4 * idx.toNat + 2) (by rw [hlen2]; exact hcurB 2 (by decide)),
          List.getElem_set_ne (hne 2 1 (by decide)), List.getElem_set_ne (hne 2 0 (by decide)),
          ← getElem!_pos wXsC _ (hcurB 2 (by decide)),
          hpres4 _ (Nat.le_trans h4iGe (Nat.le_add_right _ 2)) (hcurBS 2 (by decide))] at hm3
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine pq_wp_load_off (4 * idx.toNat + 3) (pq_slot32_addr workPtr idx 3)
          (by rw [hlen3]; exact hcurB 3 (by decide)) hm3 ?_
        refine wp_store_array64 (i := 3) (by dsimp only [Arg.val]; rfl)
          (by rw [hlen3]; exact Nat.lt_of_lt_of_le (by decide) h4LenC) hm3 ?_
        intro m4 hm4; rw [wp_jump]; dsimp only [Arg.val] at hm4
        rw [getElem!_pos _ (4 * idx.toNat + 3) (by rw [hlen3]; exact hcurB 3 (by decide)),
          List.getElem_set_ne (hne 3 2 (by decide)), List.getElem_set_ne (hne 3 1 (by decide)),
          List.getElem_set_ne (hne 3 0 (by decide)),
          ← getElem!_pos wXsC _ (hcurB 3 (by decide)),
          hpres4 _ (Nat.le_trans h4iGe (Nat.le_add_right _ 3)) (hcurBS 3 (by decide))] at hm4
        let wXsN := (((wXsC.set 0 wXsSorted[4 * idx.toNat]!).set 1
            wXsSorted[4 * idx.toNat + 1]!).set 2 wXsSorted[4 * idx.toNat + 2]!).set 3
          wXsSorted[4 * idx.toNat + 3]!
        have hwNL : wXsN.length = wXsSorted.length := (pq_set4_len ..).trans hwCL
        have hp3 : 0 + 3 < wXsC.length := Nat.lt_of_lt_of_le (by decide) h4LenC
        refine hNext wXsN m4 hwNL (by rw [pq_set4_get1 hp3]; exact hsigns idx.toNat hidxLt)
          (fun k hk4 hkLt => by
            rw [pq_set4_get_ge4 hk4 (hwCL.symm ▸ hkLt)]; exact hpres4 k hk4 hkLt)
          (fun {α} [Lean.Grind.Field α] ctx => ?_) hm4
        have haccZ : signed128Val wXsC[1]! wXsC[2]! wXsC[3]! = 0 := by
          unfold signed128Val; rw [hlo0, hhi0]; rfl
        rw [htakeSucc, evalTerms_append, hevalPre ctx, haccZ]
        dsimp only [evalTerms]
        rw [pq_set4_get0 hp3, pq_set4_get1 hp3, pq_set4_get2 hp3, pq_set4_get3 hp3,
          Lean.Grind.Ring.zsmul_eq_intCast_mul, Lean.Grind.Ring.intCast_zero,
          Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.add_zero,
          Lean.Grind.Semiring.add_comm 0, Lean.Grind.Semiring.add_zero]
    · intro hidxGeB; dsimp only [Arg.val, CmpOp.evalBits] at hidxGeB
      have hidxEq : idx.toNat = totRecs.toNat :=
        pq_eq_of_le_not_lt hidxLe (of_decide_eq_false hidxGeB)
      refine polyq_check_acc_zero_wp h4LenC hmC
        (hDone 0#64 wXsC mC hwCL (Or.inl rfl) (fun h => nomatch h) hmC) fun hlo0 hhi0 => ?_
      rw [wp_ret]
      refine hDone 1#64 wXsC mC hwCL (Or.inr rfl)
        (fun _ {α} [Lean.Grind.Field α] ctx => ?_) hmC
      have haccZ : signed128Val wXsC[1]! wXsC[2]! wXsC[3]! = 0 := by
        unfold signed128Val; rw [hlo0, hhi0]; rfl
      have htkAll : terms0.take totRecs.toNat = terms0 :=
        List.take_of_length_le (Nat.le_of_eq hterms0L)
      have hev := hevalPre ctx
      rw [hidxEq, htkAll, haccZ, Lean.Grind.Ring.zsmul_eq_intCast_mul,
        Lean.Grind.Ring.intCast_zero, Lean.Grind.Semiring.zero_mul] at hev
      exact hev
  · intro Jsw hJsw; rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJsw (totRecs.toNat - 1) (1#64, ()) mS
      ⟨wXsSorted, rfl, Nat.le_refl 1, h1N, rfl, hsigns 0 h1N,
        fun _ _ _ => rfl, fun {α} [Lean.Grind.Field α] ctx => ?_, hmS⟩
    have htk1 : terms0.take 1 =
        [(wXsSorted[0]!.toNat, signed128Val wXsSorted[1]! wXsSorted[2]! wXsSorted[3]!)] := by
      have h1 := List.take_add_one (l := terms0) (i := 0)
      rw [List.take_zero, List.nil_append, List.getElem?_eq_getElem (hterms0L ▸ h1N),
        Option.toList_some, ← getElem!_pos terms0 0 (hterms0L ▸ h1N)] at h1
      dsimp only [terms0] at h1 ⊢
      rw [h1, pqTermsOfWords_getElem! h4N h1N]
    change evalTerms ctx (terms0.take 1) = _
    rw [htk1]; dsimp only [evalTerms]; rw [Lean.Grind.Semiring.add_zero]

/-- Shared Phase-1 scaling loop WP (`isRhs = false` scales `[0..nL)` by `+dR`,
`isRhs = true` scales `[nL..totRecs)` by `-dL`). -/
private theorem polyq_scale_one_iter_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr recsPtr workPtr dVal idx sTrue sFalse : Val i64} {pWords wXsI : List (BitVec 64)}
    {R : Mem 64 → Prop} {mI : Mem 64} {isRhs : Bool}
    {Jloop : Cont [i64]}
    (hrecs : recsPtr = probPtr + (32 : BitVec 64))
    (hsTrue : sTrue = if isRhs then 0#64 else 1#64)
    (hsFalse : sFalse = if isRhs then 1#64 else 0#64)
    (hpIdx : 4 + 2 * idx.toNat + 1 < pWords.length)
    (hwIdx : 4 * (idx.toNat + 1) ≤ wXsI.length)
    (hmI : (array64 probPtr pWords ⋆ array64 workPtr wXsI ⋆ R) mI)
    (hk : ∀ wXsI' mI',
      wXsI'.length = wXsI.length →
      (∀ k < 4 * idx.toNat, wXsI'[k]! = wXsI[k]!) →
      wXsI'[4 * idx.toNat]! = pWords[4 + 2 * idx.toNat]! →
      (wXsI'[4 * idx.toNat + 1]! = 0#64 ∨ wXsI'[4 * idx.toNat + 1]! = 1#64) →
      signed128Val wXsI'[4 * idx.toNat + 1]! wXsI'[4 * idx.toNat + 2]!
        wXsI'[4 * idx.toNat + 3]! =
        (if isRhs then -(dVal.toNat : Int) else (dVal.toNat : Int)) *
          pWords[4 + 2 * idx.toNat + 1]!.toInt →
      (array64 probPtr pWords ⋆ array64 workPtr wXsI' ⋆ R) mI' →
      Jloop (idx + 1#64, ()) mI') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 16) (Arg.var idx)) fun p =>
       Expr.let_ (op2 (.add i64) (Arg.var recsPtr) (Arg.var p.fst)) fun pr =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 0) (Arg.imm 8)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var pr.fst) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) fun mon =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 1) (Arg.imm 8)) fun p3 =>
       Expr.let_ (op2 (.add i64) (Arg.var pr.fst) (Arg.var p3.fst)) fun p4 =>
       Expr.load i64 (Arg.var p4.fst) fun cw =>
       Expr.group
         (fun _ => Blocks.cons (fun (pmag : Tup Val [i64]) =>
           Expr.group
             (fun _ => Blocks.cons (fun (ps : Tup Val [i64]) =>
               Expr.let_ (op2 (.umulw 64) (Arg.var pmag.fst) (Arg.var dVal)) fun pmul =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 32) (Arg.var idx)) fun p5 =>
               Expr.let_ (op2 (.add i64) (Arg.var workPtr) (Arg.var p5.fst)) fun pw =>
               Expr.let_ (op2 (.mul i64) (Arg.imm 0) (Arg.imm 8)) fun p7 =>
               Expr.let_ (op2 (.add i64) (Arg.var pw.fst) (Arg.var p7.fst)) fun p8 =>
               Expr.store (Arg.var mon) (Arg.var p8.fst)
                 (Expr.let_ (op2 (.mul i64) (Arg.imm 1) (Arg.imm 8)) fun p9 =>
                  Expr.let_ (op2 (.add i64) (Arg.var pw.fst) (Arg.var p9.fst)) fun p10 =>
                  Expr.group
                    (fun _ => Blocks.cons (fun (ps' : Tup Val [i64]) =>
                      Expr.store (Arg.var ps'.fst) (Arg.var p10.fst)
                        (Expr.let_ (op2 (.mul i64) (Arg.imm 2) (Arg.imm 8)) fun p12 =>
                         Expr.let_ (op2 (.add i64) (Arg.var pw.fst) (Arg.var p12.fst)) fun p13 =>
                         Expr.store (Arg.var pmul.fst) (Arg.var p13.fst)
                           (Expr.let_ (op2 (.mul i64) (Arg.imm 3) (Arg.imm 8)) fun p14 =>
                            Expr.let_ (op2 (.add i64) (Arg.var pw.fst) (Arg.var p14.fst))
                              fun p15 =>
                            Expr.store (Arg.var pmul.snd.fst) (Arg.var p15.fst)
                              (Expr.let_ (op2 (.add i64) (Arg.var idx) (Arg.imm 1)) fun pidx1 =>
                               Expr.jump Jloop (Arg.var pidx1.fst, ())))))
                      Blocks.nil)
                    fun Jz =>
                    Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pmul.fst) (Arg.imm 0))
                      fun pz1 =>
                    Expr.jnz (Arg.var pz1.fst)
                      (Expr.let_ (op2 (.cmp .eq i64 Ty.bool)
                        (Arg.var pmul.snd.fst) (Arg.imm 0)) fun pz2 =>
                       Expr.jnz (Arg.var pz2.fst)
                         (Expr.jump Jz.fst (Arg.imm 0, ()))
                         (Expr.jump Jz.fst (Arg.var ps.fst, ())))
                      (Expr.jump Jz.fst (Arg.var ps.fst, ()))))
               Blocks.nil)
             fun Js =>
             Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pmag.fst) (Arg.imm 0)) fun pm0 =>
             Expr.jnz (Arg.var pm0.fst)
               (Expr.jump Js.fst (Arg.imm 0, ()))
               (Expr.group
                 (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
                   Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                 fun Js1 =>
                 Expr.let_ (op1 (.sext 32 64) (Arg.imm 0)) fun pz =>
                 Expr.let_ (op2 (.cmp .slt i64 Ty.bool) (Arg.var cw) (Arg.var pz.fst)) fun pslt =>
                 Expr.jnz (Arg.var pslt.fst)
                   (Expr.jump Js1.fst (Arg.imm sTrue, ()))
                   (Expr.jump Js1.fst (Arg.imm sFalse, ()))))
           Blocks.nil)
         fun Jmag =>
         Expr.let_ (op1 (.sext 32 64) (Arg.imm 0)) fun pz =>
         Expr.let_ (op2 (.cmp .slt i64 Ty.bool) (Arg.var cw) (Arg.var pz.fst)) fun pslt =>
         Expr.jnz (Arg.var pslt.fst)
           (Expr.let_ (op2 (.sub i64) (Arg.imm 0) (Arg.var cw)) fun pneg =>
            Expr.jump Jmag.fst (Arg.var pneg.fst, ()))
           (Expr.jump Jmag.fst (Arg.var cw, ()))) mI := by
  have hmWork : (array64 workPtr wXsI ⋆ (array64 probPtr pWords ⋆ R)) mI := sep_cast hmI (by ac_rfl)
  have hmProb : (array64 probPtr pWords ⋆ (array64 workPtr wXsI ⋆ R)) mI := sep_cast hmI (by ac_rfl)
  have hp0 : 4 + 2 * idx.toNat + 0 < pWords.length := Nat.lt_trans (Nat.lt_succ_self _) hpIdx
  have hwB (c : Nat) (hc : c < 4) : 4 * idx.toNat + c < wXsI.length :=
    pq_lt_of_le_mul4 hwIdx (Nat.lt_succ_self _) hc
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine pq_wp_load_off (4 + 2 * idx.toNat + 0) (hrecs ▸ pq_rec16_addr probPtr idx 0) hp0 hmProb ?_
  refine pq_wp_load_off (4 + 2 * idx.toNat + 1)
    (hrecs ▸ pq_rec16_addr probPtr idx 1) hpIdx hmProb ?_
  let cw := pWords[4 + 2 * idx.toNat + 1]!
  let neg := CmpOp.slt.evalBits cw 0#64
  let magRef : BitVec 64 := if neg then 0#64 - cw else cw
  let sRef : BitVec 64 := if magRef = 0#64 then 0#64 else if neg then sTrue else sFalse
  intro ⟨Jmag, ⟨⟩⟩ ⟨hJmag, _⟩; dsimp only
  have hAfterMag : Jmag (magRef, ()) mI := by
    apply hJmag (magRef, ()) mI
    intro ⟨Js, ⟨⟩⟩ ⟨hJs, _⟩; dsimp only
    have hAfterS : Js (sRef, ()) mI := by
      apply hJs (sRef, ()) mI
      refine wp_umulw _ _ _ fun lo hi hmul => ?_
      dsimp only [Arg.val] at hmul
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine pq_wp_store_off (4 * idx.toNat + 0) (pq_slot32_addr workPtr idx 0)
        (hwB 0 (by decide)) hmWork ?_
      intro m1 hm1
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      intro ⟨Jz, ⟨⟩⟩ ⟨hJz, _⟩; dsimp only
      let s'Ref : BitVec 64 := if lo = 0#64 && hi = 0#64 then 0#64 else sRef
      have hAfterZ : Jz (s'Ref, ()) m1 := by
        apply hJz (s'Ref, ()) m1
        refine wp_store_array64 (i := 4 * idx.toNat + 1)
          (by dsimp only [Arg.val]; exact pq_slot32_addr workPtr idx 1)
          (by rw [List.length_set]; exact hwB 1 (by decide)) hm1 ?_
        intro m2 hm2
        refine pq_wp_store_off (4 * idx.toNat + 2) (pq_slot32_addr workPtr idx 2)
          (by rw [List.length_set, List.length_set]; exact hwB 2 (by decide)) hm2 ?_
        intro m3 hm3
        refine pq_wp_store_off (4 * idx.toNat + 3) (pq_slot32_addr workPtr idx 3)
          (by rw [List.length_set, List.length_set, List.length_set]; exact hwB 3 (by decide))
          hm3 ?_
        intro m4 hm4
        refine wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val] at hm4 ⊢
        let wXs' := (((wXsI.set (4 * idx.toNat) pWords[4 + 2 * idx.toNat]!).set
            (4 * idx.toNat + 1) s'Ref).set (4 * idx.toNat + 2) lo).set (4 * idx.toNat + 3) hi
        have hp3 := hwB 3 (by decide)
        have hsc := signed128_scale cw dVal lo hi isRhs hmul
        rw [← hsTrue, ← hsFalse] at hsc
        rw [show (1 : BitVec 64) = 1#64 from rfl]
        refine hk wXs' m4 (pq_set4_len ..)
          (fun k hkLt => pq_set4_get_lt hkLt (Nat.lt_trans hkLt (hwB 0 (by decide))))
          (pq_set4_get0 hp3)
          (by rw [pq_set4_get1 hp3]; exact hsc.1)
          (by rw [pq_set4_get1 hp3, pq_set4_get2 hp3, pq_set4_get3 hp3]; exact hsc.2)
          (by
            change (array64 workPtr wXs' ⋆ (array64 probPtr pWords ⋆ R)) m4 at hm4
            exact sep_cast hm4 (by ac_rfl))
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro hlo0B; dsimp only [Arg.val, CmpOp.evalBits] at hlo0B
        have hlo0 : lo = 0#64 := of_decide_eq_true hlo0B
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro hhi0B; dsimp only [Arg.val, CmpOp.evalBits] at hhi0B
          have hhi0 : hi = 0#64 := of_decide_eq_true hhi0B
          rw [wp_jump]; dsimp only [vals, Arg.val]
          rw [show (0 : BitVec 64) = s'Ref by dsimp only [s'Ref]; rw [hlo0, hhi0]; rfl]
          exact hAfterZ
        · intro hhiNzB; dsimp only [Arg.val, CmpOp.evalBits] at hhiNzB
          have hhiNz : hi ≠ 0#64 := of_decide_eq_false hhiNzB
          rw [wp_jump]; dsimp only [vals, Arg.val]
          rw [show sRef = s'Ref by
            dsimp only [s'Ref]
            rw [decide_eq_false hhiNz, Bool.and_false, ite_eq_right (by decide)]]
          exact hAfterZ
      · intro hloNzB; dsimp only [Arg.val, CmpOp.evalBits] at hloNzB
        have hloNz : lo ≠ 0#64 := of_decide_eq_false hloNzB
        rw [wp_jump]; dsimp only [vals, Arg.val]
        rw [show sRef = s'Ref by
          dsimp only [s'Ref]
          rw [decide_eq_false hloNz, Bool.false_and, ite_eq_right (by decide)]]
        exact hAfterZ
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hm0B; dsimp only [Arg.val, CmpOp.evalBits] at hm0B
      have hm0 : magRef = 0#64 := of_decide_eq_true hm0B
      rw [wp_jump]; dsimp only [vals, Arg.val]
      rw [show (0 : BitVec 64) = sRef by dsimp only [sRef]; rw [ite_eq_left hm0]; rfl]
      exact hAfterS
    · intro hmnzB; dsimp only [Arg.val, CmpOp.evalBits] at hmnzB
      have hmnz : magRef ≠ 0#64 := of_decide_eq_false hmnzB
      intro ⟨Js1, ⟨⟩⟩ ⟨hJs1, _⟩; dsimp only
      refine wp_step_sext32_64 ?_; refine wp_step_cmp_i64 .slt ?_; rw [wp_jnz]; constructor
      · intro hsltB; dsimp only [Arg.val] at hsltB
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide] at hsltB
        have hnegT : neg = true := hsltB
        rw [wp_jump]; dsimp only [vals, Arg.val]; apply hJs1 _ mI
        rw [wp_jump]; dsimp only [vals, Arg.val]
        rw [show sTrue = sRef by dsimp only [sRef]; rw [ite_eq_right hmnz, ite_eq_left hnegT]]
        exact hAfterS
      · intro hnsltB; dsimp only [Arg.val] at hnsltB
        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide] at hnsltB
        have hnegF : neg = false := hnsltB
        rw [wp_jump]; dsimp only [vals, Arg.val]; apply hJs1 _ mI
        rw [wp_jump]; dsimp only [vals, Arg.val]
        rw [show sFalse = sRef by
          dsimp only [sRef]; rw [ite_eq_right hmnz, hnegF, ite_eq_right (by decide)]]
        exact hAfterS
  refine wp_step_sext32_64 ?_; refine wp_step_cmp_i64 .slt ?_; rw [wp_jnz]; constructor
  · intro hsltB; dsimp only [Arg.val] at hsltB
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide] at hsltB
    have hnegT : neg = true := hsltB
    refine wp_step_sub_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
    change Jmag (0#64 - cw, ()) mI
    rw [show 0#64 - cw = magRef by dsimp only [magRef]; rw [ite_eq_left hnegT]]
    exact hAfterMag
  · intro hnsltB; dsimp only [Arg.val] at hnsltB
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide] at hnsltB
    have hnegF : neg = false := hnsltB
    rw [wp_jump]; dsimp only [vals, Arg.val]
    change Jmag (cw, ()) mI
    rw [show cw = magRef by dsimp only [magRef]; rw [hnegF, ite_eq_right (by decide)]]
    exact hAfterMag

public theorem frat_polyq_check_wp (Γ : Env)
    (hSwap : Γ.Has "frat_pq_swap4" fratPqSwap4Spec)
    (hAddSlot : Γ.Has "frat_pq_add_slot" fratPqAddSlotSpec) :
    ∀ xs m Q X, fratPolyQCheckSpec xs m Q X →
      Func.wp Γ frat_polyq_check.body xs m Q X := by
  rintro ⟨(probPtr : BitVec 64), (totalWords : BitVec 64),
      (workPtr : BitVec 64), (workWords : BitVec 64), ⟨⟩⟩ m Q X
    ⟨probBs, wXs, R, hdiv, h32, hprobLt, htotW, hworkW, hmag, hm, hQ⟩
  have hprobMul : probBs.length = 8 * totalWords.toNat := by rw [htotW]; exact pq_mul8_div8 hdiv
  have h4TotW : 4 ≤ totalWords.toNat := by
    rw [htotW]; exact Nat.le_div_iff_mul_le (by decide) |>.mpr h32
  obtain ⟨pWords, hpLen, hpVal, hbytesEq⟩ :=
    bytes_to_array64_field (a := probPtr) hprobMul (Nat.le_of_lt (hprobMul ▸ hprobLt))
  have hmProb : (array64 probPtr pWords ⋆ (array64 workPtr wXs ⋆ R)) m := by
    rw [← hbytesEq]; exact sep_cast hm (by ac_rfl)
  have hp4 : 4 ≤ pWords.length := hpLen.symm ▸ h4TotW
  dsimp only [Func.wp, frat_polyq_check, frat_polyq_check_body]
  refine pq_wp_load_off 1 rfl (Nat.lt_of_lt_of_le (by decide) hp4) hmProb ?_
  refine pq_wp_load_off 2 rfl (Nat.lt_of_lt_of_le (by decide) hp4) hmProb ?_
  refine pq_wp_load_off 3 rfl (Nat.lt_of_lt_of_le (by decide) hp4) hmProb ?_
  have hw1Val : pWords[1]!.toNat = (littleEndian probBs >>> 64) &&& mask64 := by
    rw [limbsVal_elem_toNat (Nat.lt_of_lt_of_le (by decide) hp4), hpVal]
  have hw2Val : pWords[2]!.toNat = (littleEndian probBs >>> 128) &&& mask64 := by
    rw [limbsVal_elem_toNat (Nat.lt_of_lt_of_le (by decide) hp4), hpVal]
  have hw3Val : pWords[3]!.toNat = (littleEndian probBs >>> 192) &&& mask64 := by
    rw [limbsVal_elem_toNat (Nat.lt_of_lt_of_le (by decide) hp4), hpVal]
  let nL := pWords[1]!; let dL := pWords[2]!; let dR := pWords[3]!
  have hRej0 : Q (0#64, ()) m := hQ 0#64 wXs m rfl (Or.inl rfl) (fun h => nomatch h) hm
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hRej0
  · intro hdLNzB; dsimp only [Arg.val, CmpOp.evalBits] at hdLNzB
    have hdLPos : 0 < dL.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false hdLNzB)
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hRej0
    · intro hdRNzB; dsimp only [Arg.val, CmpOp.evalBits] at hdRNzB
      have hdRPos : 0 < dR.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false hdRNzB)
      refine wp_step_sub_i64 ?_; refine wp_step_and_i64 ?_
      refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hRej0
      · intro hevenB; dsimp only [Arg.val, CmpOp.evalBits] at hevenB
        have hremN : (totalWords - (4 : BitVec 64)).toNat = totalWords.toNat - 4 :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr h4TotW)
        have heven : (totalWords.toNat - 4) % 2 = 0 := by
          have h := congrArg BitVec.toNat (Classical.not_not.mp (of_decide_eq_false hevenB))
          rw [BitVec.toNat_and, hremN, show (1 : BitVec 64).toNat = 1 from rfl,
            show (0 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at h
          exact h
        refine wp_step_udiv64 (by decide) ?_
        let totRecs := (totalWords - (4 : BitVec 64)) / (2 : BitVec 64)
        have htotRecsN : totRecs.toNat = (totalWords.toNat - 4) / 2 := by
          change ((totalWords - (4 : BitVec 64)) / (2 : BitVec 64)).toNat = _
          rw [BitVec.toNat_udiv, hremN]; rfl
        have h2Tot : 2 * totRecs.toNat = totalWords.toNat - 4 := by
          rw [htotRecsN]; exact pq_mul2_div2 heven
        refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hRej0
        · intro hnLLeB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hnLLeB
          have hnLLe : nL.toNat ≤ totRecs.toNat := Nat.le_of_not_lt (of_decide_eq_false hnLLeB)
          have h2nL : 2 * nL.toNat ≤ totalWords.toNat - 4 :=
            h2Tot ▸ Nat.mul_le_mul_left 2 hnLLe
          refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
          · intro htot0B; dsimp only [Arg.val, CmpOp.evalBits] at htot0B
            have htot0 : totRecs.toNat = 0 := by
              have h : totRecs = (0 : BitVec 64) := of_decide_eq_true htot0B; rw [h]; rfl
            have hnL0 : nL.toNat = 0 := Nat.eq_zero_of_le_zero (htot0 ▸ hnLLe)
            have hrem0 : totalWords.toNat - 4 = 0 := by rw [← h2Tot, htot0]
            rw [wp_ret]
            refine hQ 1#64 wXs m rfl (Or.inr rfl) (fun _ => ?_) hm
            refine ⟨hdiv, h32, hmag, hw2Val ▸ hdLPos, hw3Val ▸ hdRPos,
              by rw [← hw1Val, ← htotW]; exact h2nL, htotW ▸ heven,
              fun {α} [Lean.Grind.Field α] ctx => ?_⟩
            dsimp only
            rw [show ((littleEndian probBs >>> 64) &&& mask64) = 0 from hw1Val ▸ hnL0,
              show (probBs.length / 8 - 4 - 2 * 0) / 2 = 0 by rw [← htotW, hrem0]]
            exact Lean.Grind.Semiring.add_zero 0
          · intro htotNzB; dsimp only [Arg.val, CmpOp.evalBits] at htotNzB
            have htotPos : 1 ≤ totRecs.toNat := bv64_toNat_pos_of_ne (of_decide_eq_false htotNzB)
            refine wp_step_udiv64 (by decide) ?_
            refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hRej0
            · intro hcapB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcapB
              have h4TotLe : 4 * totRecs.toNat ≤ wXs.length := by
                have h : totRecs.toNat ≤ workWords.toNat / 4 :=
                  Nat.le_of_not_lt (of_decide_eq_false hcapB)
                exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left 4 h)
                  (Nat.mul_div_le workWords.toNat 4)) hworkW
              refine wp_step_add_i64 ?_
              have hpBnd (k : Nat) (hk : k < totRecs.toNat) : 4 + 2 * k + 1 < pWords.length := by
                rw [hpLen]
                have h1 : 2 * k + 2 ≤ totalWords.toNat - 4 :=
                  h2Tot ▸ (show 2 * k + 2 = 2 * (k + 1) from (Nat.mul_succ 2 k).symm) ▸
                    Nat.mul_le_mul_left 2 hk
                have h2 := Nat.add_le_add_left h1 4
                rw [Nat.add_sub_of_le h4TotW, ← Nat.add_assoc] at h2
                exact h2
              have hpWordPair (k : Nat) (hk : k < totRecs.toNat) :
                  ((littleEndian probBs >>> (256 + 128 * k)) &&& mask64 =
                    pWords[4 + 2 * k]!.toNat) ∧
                  (BitVec.ofNat 64 ((littleEndian probBs >>> (256 + 128 * k + 64)) &&& mask64) =
                    pWords[4 + 2 * k + 1]!) := by
                have h1 := limbsVal_elem_toNat (xs := pWords) (i := 4 + 2 * k)
                  (Nat.lt_trans (Nat.lt_succ_self _) (hpBnd k hk))
                have h2 := limbsVal_elem_toNat (xs := pWords) (i := 4 + 2 * k + 1) (hpBnd k hk)
                have h64a : 64 * (4 + 2 * k) = 256 + 128 * k := by
                  rw [Nat.mul_add, ← Nat.mul_assoc]
                have h64b : 64 * (4 + 2 * k + 1) = 256 + 128 * k + 64 := by
                  rw [Nat.mul_succ, h64a]
                rw [hpVal, h64a] at h1; rw [hpVal, h64b] at h2
                refine ⟨h1.symm, ?_⟩
                apply BitVec.eq_of_toNat_eq
                rw [← h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pWords[4 + 2 * k + 1]!.isLt]
              -- Phase 1 Loop 1: `0 <= i < nL`
              let Inv1 : Nat → Tup Val [i64] → Mem 64 → Prop :=
                fun rem ⟨i, ⟨⟩⟩ m1 =>
                  ∃ wXs1, rem = nL.toNat - i.toNat ∧ i.toNat ≤ nL.toNat ∧
                    wXs1.length = wXs.length ∧
                    (∀ r < i.toNat, wXs1[4 * r + 1]! = 0#64 ∨ wXs1[4 * r + 1]! = 1#64) ∧
                    pqTermsOfWords i.toNat wXs1 =
                      (parseW16Pairs i.toNat (littleEndian probBs >>> 256)).map
                        (fun (mon, c) => (mon, (dR.toNat : Int) * c)) ∧
                    (array64 probPtr pWords ⋆ array64 workPtr wXs1 ⋆ R) m1
              refine wp_loop_group Inv1 ?_ ?_
              · rintro J1 rem ⟨(i1 : BitVec 64), ⟨⟩⟩ m1 hIH1
                  ⟨wXs1, hrem1, hi1Le, hw1L, hsg1, hterms1, hm1⟩
                dsimp only [Blocks.get_here]
                refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
                · intro hi1LtB; dsimp only [Arg.val, CmpOp.evalBits] at hi1LtB
                  have hi1Lt : i1.toNat < nL.toNat := of_decide_eq_true hi1LtB
                  have hi1Tot : i1.toNat < totRecs.toNat := Nat.lt_of_lt_of_le hi1Lt hnLLe
                  have h4i1 : 4 * (i1.toNat + 1) ≤ wXs1.length :=
                    hw1L.symm ▸ Nat.le_trans (Nat.mul_le_mul_left 4 hi1Tot) h4TotLe
                  refine polyq_scale_one_iter_wp (isRhs := false) (Jloop := J1)
                    rfl rfl rfl (hpBnd i1.toNat hi1Tot) h4i1 hm1 ?_
                  intro wXs1' m1' hw1'L hpres1 hmEq1 hsg1' hval1 hm1'
                  have hi1_1 : (i1 + 1#64).toNat = i1.toNat + 1 := pq_add1_toNat_of_lt hi1Lt
                  refine hIH1 (nL.toNat - (i1 + 1#64).toNat) (i1 + 1#64, ()) m1'
                    (hrem1 ▸ hi1_1 ▸ pq_sub_lt_of_lt hi1Lt)
                    ⟨wXs1', rfl, hi1_1 ▸ hi1Lt, hw1'L.trans hw1L, ?_, ?_, hm1'⟩
                  · intro r hr; rw [hi1_1] at hr
                    by_cases hre : r = i1.toNat
                    · subst hre; exact hsg1'
                    · have hrLt : r < i1.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) hre
                      rw [hpres1 (4 * r + 1) (pq_mul4_add_lt hrLt (by decide))]
                      exact hsg1 r hrLt
                  · have h4i1' : 4 * (i1.toNat + 1) ≤ wXs1'.length := hw1'L.symm ▸ h4i1
                    have h4i1P : 4 * i1.toNat ≤ wXs1.length :=
                      Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_succ _)) h4i1
                    rw [hi1_1, pqTermsOfWords_snoc h4i1',
                      pqTermsOfWords_take_eq h4i1P hw1'L hpres1, hterms1,
                      parseW16Pairs_snoc i1.toNat (littleEndian probBs >>> 256),
                      List.map_append, List.map_singleton, ← Nat.shiftRight_add,
                      ← Nat.shiftRight_add, ← Nat.add_assoc,
                      (hpWordPair i1.toNat hi1Tot).1, (hpWordPair i1.toNat hi1Tot).2, hmEq1]
                    simpa only [Bool.false_eq_true, ↓reduceIte] using
                      congrArg (fun x => _ ++ [(pWords[4 + 2 * i1.toNat]!.toNat, x)]) hval1
                · intro hi1GeB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hi1GeB
                  have hi1Eq : i1.toNat = nL.toNat :=
                    pq_eq_of_le_not_lt hi1Le (of_decide_eq_false hi1GeB)
                  rw [hi1Eq] at hsg1 hterms1
                  let lhsScaled := (parseW16Pairs nL.toNat (littleEndian probBs >>> 256)).map
                    fun (mon, c) => (mon, (dR.toNat : Int) * c)
                  let Inv2 : Nat → Tup Val [i64] → Mem 64 → Prop :=
                    fun rem2 ⟨i2, ⟨⟩⟩ m2 =>
                      ∃ wXs2, rem2 = totRecs.toNat - i2.toNat ∧
                        nL.toNat ≤ i2.toNat ∧ i2.toNat ≤ totRecs.toNat ∧
                        wXs2.length = wXs.length ∧
                        (∀ r < i2.toNat, wXs2[4 * r + 1]! = 0#64 ∨ wXs2[4 * r + 1]! = 1#64) ∧
                        pqTermsOfWords i2.toNat wXs2 =
                          lhsScaled ++
                            (parseW16Pairs (i2.toNat - nL.toNat)
                              (littleEndian probBs >>> (256 + 128 * nL.toNat))).map
                              (fun (mon, c) => (mon, -(dL.toNat : Int) * c)) ∧
                        (array64 probPtr pWords ⋆ array64 workPtr wXs2 ⋆ R) m2
                  refine wp_loop_group Inv2 ?_ ?_
                  · rintro J2 rem2 ⟨(i2 : BitVec 64), ⟨⟩⟩ m2 hIH2
                      ⟨wXs2, hrem2, hi2Ge, hi2Le, hw2L, hsg2, hterms2, hm2⟩
                    dsimp only [Blocks.get_here]
                    refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
                    · intro hi2LtB; dsimp only [Arg.val, CmpOp.evalBits] at hi2LtB
                      have hi2Lt : i2.toNat < totRecs.toNat := of_decide_eq_true hi2LtB
                      have h4i2 : 4 * (i2.toNat + 1) ≤ wXs2.length :=
                        hw2L.symm ▸ Nat.le_trans (Nat.mul_le_mul_left 4 hi2Lt) h4TotLe
                      refine polyq_scale_one_iter_wp (isRhs := true) (Jloop := J2)
                        rfl rfl rfl (hpBnd i2.toNat hi2Lt) h4i2 hm2 ?_
                      intro wXs2' m2' hw2'L hpres2 hmEq2 hsg2' hval2 hm2'
                      have hi2_1 : (i2 + 1#64).toNat = i2.toNat + 1 := pq_add1_toNat_of_lt hi2Lt
                      refine hIH2 (totRecs.toNat - (i2 + 1#64).toNat) (i2 + 1#64, ()) m2'
                        (hrem2 ▸ hi2_1 ▸ pq_sub_lt_of_lt hi2Lt)
                        ⟨wXs2', rfl, hi2_1 ▸ Nat.le_succ_of_le hi2Ge, hi2_1 ▸ hi2Lt,
                          hw2'L.trans hw2L, ?_, ?_, hm2'⟩
                      · intro r hr; rw [hi2_1] at hr
                        by_cases hre : r = i2.toNat
                        · subst hre; exact hsg2'
                        · have hrLt : r < i2.toNat :=
                            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) hre
                          rw [hpres2 (4 * r + 1) (pq_mul4_add_lt hrLt (by decide))]
                          exact hsg2 r hrLt
                      · have h4i2' : 4 * (i2.toNat + 1) ≤ wXs2'.length := hw2'L.symm ▸ h4i2
                        have h4i2P : 4 * i2.toNat ≤ wXs2.length :=
                          Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_succ _)) h4i2
                        have hsub1 : i2.toNat + 1 - nL.toNat = (i2.toNat - nL.toNat) + 1 :=
                          Nat.sub_add_comm hi2Ge
                        have h128 : 256 + 128 * nL.toNat + 128 * (i2.toNat - nL.toNat) =
                            256 + 128 * i2.toNat := by
                          rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hi2Ge]
                        rw [hi2_1, hsub1, pqTermsOfWords_snoc h4i2',
                          pqTermsOfWords_take_eq h4i2P hw2'L hpres2, hterms2,
                          parseW16Pairs_snoc (i2.toNat - nL.toNat)
                            (littleEndian probBs >>> (256 + 128 * nL.toNat)),
                          List.map_append, List.map_singleton, List.append_assoc,
                          ← Nat.shiftRight_add, ← Nat.shiftRight_add, h128,
                          show 256 + 128 * nL.toNat + (128 * (i2.toNat - nL.toNat) + 64) =
                            256 + 128 * i2.toNat + 64 by rw [← Nat.add_assoc, h128],
                          (hpWordPair i2.toNat hi2Lt).1, (hpWordPair i2.toNat hi2Lt).2, hmEq2,
                          hval2]; rfl
                    · intro hi2GeB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hi2GeB
                      have hi2Eq : i2.toNat = totRecs.toNat :=
                        pq_eq_of_le_not_lt hi2Le (of_decide_eq_false hi2GeB)
                      rw [hi2Eq] at hsg2 hterms2
                      have hm2Work : (array64 workPtr wXs2 ⋆ (array64 probPtr pWords ⋆ R)) m2 :=
                        sep_cast hm2 (by ac_rfl)
                      have h4Tot2 : 4 * totRecs.toNat ≤ wXs2.length := hw2L.symm ▸ h4TotLe
                      refine polyq_phase2_shellsort_wp (totRecs := totRecs) hSwap h4Tot2 hm2Work ?_
                      intro wXsSorted mS hwSL hpermRaw hmS
                      have h4TotS : 4 * totRecs.toNat ≤ wXsSorted.length := hwSL.symm ▸ h4Tot2
                      have hsgSorted : ∀ r < totRecs.toNat,
                          wXsSorted[4 * r + 1]! = 0#64 ∨ wXsSorted[4 * r + 1]! = 1#64 := by
                        intro r hr
                        have hmem : (pqRawSlots totRecs.toNat wXsSorted)[r]! ∈
                            pqRawSlots totRecs.toNat wXsSorted := by
                          rw [getElem!_pos _ r (by rw [pqRawSlots_length h4TotS]; exact hr)]
                          exact List.getElem_mem _
                        obtain ⟨r2, hr2Lt, hr2Eq⟩ :=
                          List.mem_iff_getElem.mp (hpermRaw.mem_iff.mp hmem)
                        have hr2N : r2 < totRecs.toNat := by
                          rw [pqRawSlots_length h4Tot2] at hr2Lt; exact hr2Lt
                        rw [← getElem!_pos _ r2 hr2Lt, pqRawSlots_getElem! h4Tot2 hr2N,
                          pqRawSlots_getElem! h4TotS hr] at hr2Eq
                        have hsEq : wXsSorted[4 * r + 1]! = wXs2[4 * r2 + 1]! :=
                          congrArg (fun x => x.2.1) hr2Eq.symm
                        rw [hsEq]; exact hsg2 r2 hr2N
                      refine polyq_phase3_sweep_wp (totRecs := totRecs)
                        hAddSlot htotPos h4TotS hsgSorted hmS ?_
                      intro rc wXsF mF hwFL hrc hsumZero hmF
                      have hmFOut : (bytes probPtr probBs ⋆ array64 workPtr wXsF ⋆ R) mF := by
                        rw [hbytesEq]; exact sep_cast hmF (by ac_rfl)
                      refine hQ rc wXsF mF (hwFL.trans (hwSL.trans hw2L)) hrc (fun h1 => ?_) hmFOut
                      refine ⟨hdiv, h32, hmag, hw2Val ▸ hdLPos, hw3Val ▸ hdRPos,
                        by rw [← hw1Val, ← htotW]; exact h2nL, htotW ▸ heven,
                        fun {α} [Lean.Grind.Field α] ctx => ?_⟩
                      dsimp only
                      have hz := hsumZero h1 ctx
                      rw [evalTerms_perm ctx (pqTermsOfWords_perm_of_raw hpermRaw),
                        hterms2, evalTerms_append] at hz
                      dsimp only [lhsScaled, nL, dL, dR] at hz
                      rw [hw1Val, hw2Val, hw3Val] at hz
                      have hnREq' : (probBs.length / 8 - 4 -
                          2 * ((littleEndian probBs >>> 64) &&& mask64)) / 2 =
                          totRecs.toNat - ((littleEndian probBs >>> 64) &&& mask64) := by
                        rw [← hw1Val, ← htotW, ← h2Tot, ← Nat.mul_sub_left_distrib,
                          Nat.mul_div_right _ (by decide)]
                      rw [hnREq']; exact hz
                  · intro J2 hJ2; rw [wp_jump]; dsimp only [vals, Arg.val]
                    exact hJ2 (totRecs.toNat - i1.toNat) (i1, ()) m1
                      ⟨wXs1, rfl, Nat.le_of_eq hi1Eq.symm, hi1Eq ▸ hnLLe, hw1L,
                        hi1Eq ▸ hsg1,
                        by rw [hi1Eq, Nat.sub_self, hterms1]; exact (List.append_nil _).symm, hm1⟩
              · intro J1 hJ1; rw [wp_jump]; dsimp only [vals, Arg.val]
                have hm0 : (array64 probPtr pWords ⋆ array64 workPtr wXs ⋆ R) m := by
                  rw [← hbytesEq]; exact sep_cast hm (by ac_rfl)
                exact hJ1 nL.toNat (0#64, ()) m
                  ⟨wXs, (Nat.sub_zero _).symm, Nat.zero_le _, rfl,
                    (fun _ h => by change _ < 0 at h; exact nomatch h), rfl, hm0⟩

/-! ## 5. `field_rat_eq_bytes_wp` -/

private theorem frat_polyq_check_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_polyq_check" fratPolyQCheckSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr totalWords workPtr workWords : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (probBs : List UInt8) (wXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hdiv : probBs.length % 8 = 0) (h32 : 32 ≤ probBs.length) (hlt : probBs.length < 2 ^ 64)
    (htot : totalWords.val.toNat = probBs.length / 8)
    (hwork : workWords.val.toNat ≤ wXs.length)
    (hmag : (littleEndian probBs &&& mask64) = fratMagicPolyQ)
    (hm : (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs ⋆ R) m)
    (hk : ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → validFratPolyQEq probBs) →
      (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "frat_polyq_check"
      (probPtr, totalWords, workPtr, workWords, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨probBs, wXs, R, hdiv, h32, hlt, htot, hwork, hmag, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem frat_eval_i64_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_eval_i64" fratEvalI64Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr totalWords workPtr workWords : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (probBs : List UInt8) (wXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hdiv : probBs.length % 8 = 0) (h32 : 32 ≤ probBs.length) (hlt : probBs.length < 2 ^ 64)
    (htot : totalWords.val.toNat = probBs.length / 8)
    (hwork : workWords.val.toNat ≤ wXs.length)
    (hmag : (littleEndian probBs &&& mask64) = fratMagicRpn)
    (hlOps : (littleEndian probBs >>> 64) &&& mask64 ≠ 0)
    (hrOps : (littleEndian probBs >>> 192) &&& mask64 ≠ 0)
    (hlW : 0 < (littleEndian probBs >>> 128) &&& mask64)
    (hltW : 4 + ((littleEndian probBs >>> 128) &&& mask64) < totalWords.val.toNat)
    (hm : (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs ⋆ R) m)
    (hk : ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → validFratRpnEq probBs) →
      (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "frat_eval_i64"
      (probPtr, totalWords, workPtr, workWords, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨probBs, wXs, R, hdiv, h32, hlt, htot, hwork, hmag,
      hlOps, hrOps, hlW, hltW, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem frat_eval_bn_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_eval_bn" fratEvalBnSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr totalWords workPtr workWords : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (probBs : List UInt8) (wXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hdiv : probBs.length % 8 = 0) (h32 : 32 ≤ probBs.length) (hlt : probBs.length < 2 ^ 64)
    (htot : totalWords.val.toNat = probBs.length / 8)
    (hwork : workWords.val.toNat ≤ wXs.length)
    (hmag : (littleEndian probBs &&& mask64) = fratMagicRpn)
    (hlOps : (littleEndian probBs >>> 64) &&& mask64 ≠ 0)
    (hrOps : (littleEndian probBs >>> 192) &&& mask64 ≠ 0)
    (hlW : 0 < (littleEndian probBs >>> 128) &&& mask64)
    (hltW : 4 + ((littleEndian probBs >>> 128) &&& mask64) < totalWords.val.toNat)
    (hm : (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs ⋆ R) m)
    (hk : ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → validFratRpnEq probBs) →
      (bytes probPtr.val probBs ⋆ array64 workPtr.val wXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "frat_eval_bn"
      (probPtr, totalWords, workPtr, workWords, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCallee _ m _ _ ⟨probBs, wXs, R, hdiv, h32, hlt, htot, hwork, hmag,
      hlOps, hrOps, hlW, hltW, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem region_to_array64_pad_sep {a : BitVec 64} {len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : len < 2 ^ 64) (hm : (region a len ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = len / 8 ∧
      (array64 a xs ⋆
        region (a + BitVec.ofNat 64 (8 * (len / 8))) (len % 8) ⋆ R) m := by
  have hsum : len = 8 * (len / 8) + len % 8 := (Nat.div_add_mod len 8).symm
  have h8lt : 8 * (len / 8) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_div_le len 8) hlen
  have hsplit : region a len =
      (region a (8 * (len / 8)) ⋆
        region (a + BitVec.ofNat 64 (8 * (len / 8))) (len % 8)) := by
    conv => lhs; rw [hsum]
    exact region_split (Nat.le_of_lt (hsum ▸ hlen))
  rw [hsplit] at hm
  have hm1 : (region a (8 * (len / 8)) ⋆
      (region (a + BitVec.ofNat 64 (8 * (len / 8))) (len % 8) ⋆ R)) m := sep_cast hm (by ac_rfl)
  obtain ⟨xs, hres⟩ :=
    sep_ex_l.mp (sep_mono (fun _ => region_to_array64 (len / 8) (Nat.le_of_lt h8lt)) hm1)
  obtain ⟨hxl, ha⟩ := sep_pure_l.mp hres
  exact ⟨xs, hxl, sep_cast ha (by ac_rfl)⟩

public theorem field_rat_eq_bytes_wp (Γ : Env)
    (hPolyQ : Γ.Has "frat_polyq_check" fratPolyQCheckSpec)
    (hEvalI64 : Γ.Has "frat_eval_i64" fratEvalI64Spec)
    (hEvalBn : Γ.Has "frat_eval_bn" fratEvalBnSpec) :
    ∀ xs m Q X, fieldRatEqBytesSpec xs m Q X →
      Func.wp Γ field_rat_eq_bytes.body xs m Q X := by
  rintro ⟨(probPtr : BitVec 64), (probLen : BitVec 64), (certPtr : BitVec 64),
      (certLen : BitVec 64), (workPtr : BitVec 64), (workLen : BitVec 64), ⟨⟩⟩
    m Q X ⟨probBs, certBs, R, hprobLen, _, hprobLt, _, hworkLt, hm, hQ⟩
  dsimp only [Func.wp, field_rat_eq_bytes, field_rat_eq_bytes_body]
  have hRej0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) (fun h => nomatch h) hm
  refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hRej0
  · intro h32B; dsimp only [Arg.val, CmpOp.evalBits] at h32B
    have h32 : 32 ≤ probBs.length := hprobLen ▸ Nat.le_of_not_lt (of_decide_eq_false h32B)
    refine wp_step_and_i64 ?_; refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hRej0
    · intro hdivB; dsimp only [Arg.val, CmpOp.evalBits] at hdivB
      have hdiv : probBs.length % 8 = 0 := by
        have h := congrArg BitVec.toNat (Classical.not_not.mp (of_decide_eq_false hdivB))
        rw [BitVec.toNat_and, hprobLen, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 by decide,
          show (0 : BitVec 64).toNat = 0 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
        exact h
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
      refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
      let totalWords := probLen >>> ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)
      let workWords := workLen >>> ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)
      have htotW : totalWords.toNat = probBs.length / 8 := by
        change (probLen >>> ((BitVec.signExtend 64 3#32).toNat % 64)).toNat = probBs.length / 8
        rw [pq_shift3_toNat probLen, hprobLen]
      have hworkW : workWords.toNat = workLen.toNat / 8 := pq_shift3_toNat workLen
      have hprobMul : probBs.length = 8 * totalWords.toNat := by
        rw [htotW]; exact pq_mul8_div8 hdiv
      have h4TotW : 4 ≤ totalWords.toNat := by
        rw [htotW]; exact Nat.le_div_iff_mul_le (by decide) |>.mpr h32
      obtain ⟨pWords, hpLen, hpVal, hbytesEq⟩ :=
        bytes_to_array64_field (a := probPtr) hprobMul (Nat.le_of_lt (hprobMul ▸ hprobLt))
      have hp4 : 4 ≤ pWords.length := hpLen.symm ▸ h4TotW
      have hmReg : (region workPtr workLen.toNat ⋆
          (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ R)) m := sep_cast hm (by ac_rfl)
      obtain ⟨wXs, hwXsL, hmWorkPad⟩ := region_to_array64_pad_sep hworkLt hmReg
      obtain ⟨Rpad, hRpad⟩ : ∃ P : Mem 64 → Prop, P =
          (region (workPtr + BitVec.ofNat 64 (8 * (workLen.toNat / 8))) (workLen.toNat % 8) ⋆
            bytes certPtr certBs ⋆ R) := ⟨_, rfl⟩
      have hFinishWork : ∀ (rc : BitVec 64) (wXs' : List (BitVec 64)) (m' : Mem 64),
          wXs'.length = wXs.length → (rc = 0#64 ∨ rc = 1#64) →
          (rc = 1#64 → validFratEq probBs) →
          (bytes probPtr probBs ⋆ array64 workPtr wXs' ⋆ Rpad) m' → Q (rc, ()) m' := by
        intro rc wXs' m' hw'L hrc hok hm'
        have hmReg' : (array64 workPtr wXs' ⋆ (bytes probPtr probBs ⋆ Rpad)) m' :=
          sep_cast hm' (by ac_rfl)
        have h8lt : 8 * wXs'.length < 2 ^ 64 := by
          rw [hw'L, hwXsL]; exact Nat.lt_of_le_of_lt (Nat.mul_div_le _ 8) hworkLt
        have hmToReg : (region workPtr (8 * (workLen.toNat / 8)) ⋆
            (bytes probPtr probBs ⋆ Rpad)) m' := by
          have h0 := sep_mono (@array64_to_region_len workPtr wXs' (Nat.le_of_lt h8lt)) hmReg'
          rwa [hw'L, hwXsL] at h0
        have hsum : workLen.toNat = 8 * (workLen.toNat / 8) + workLen.toNat % 8 :=
          (Nat.div_add_mod workLen.toNat 8).symm
        have hjoinReg : region workPtr workLen.toNat =
            (region workPtr (8 * (workLen.toNat / 8)) ⋆
              region (workPtr + BitVec.ofNat 64 (8 * (workLen.toNat / 8)))
                (workLen.toNat % 8)) := by
          conv => lhs; rw [hsum]
          exact region_split (Nat.le_of_lt (hsum ▸ hworkLt))
        have hmFinal : (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆
            region workPtr workLen.toNat ⋆ R) m' := by
          rw [hjoinReg]; rw [hRpad] at hmToReg; exact sep_cast hmToReg (by ac_rfl)
        exact hQ rc m' hrc hok hmFinal
      have hmCall0 : (bytes probPtr probBs ⋆ array64 workPtr wXs ⋆ Rpad) m := by
        rw [hRpad]; exact sep_cast hmWorkPad (by ac_rfl)
      have hmProb : (array64 probPtr pWords ⋆ (array64 workPtr wXs ⋆ Rpad)) m := by
        rw [← hbytesEq]; exact sep_cast hmCall0 (by ac_rfl)
      refine pq_wp_load_off 0 rfl (Nat.lt_of_lt_of_le (by decide) hp4) hmProb ?_
      have hw0Val : pWords[0]!.toNat = (littleEndian probBs &&& mask64) := by
        rw [limbsVal_elem_toNat (Nat.lt_of_lt_of_le (by decide) hp4), hpVal, Nat.mul_zero,
          Nat.shiftRight_zero]
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro hmagPQB; dsimp only [Arg.val, CmpOp.evalBits] at hmagPQB
        have hmagPQ : (littleEndian probBs &&& mask64) = fratMagicPolyQ := by
          rw [← hw0Val, of_decide_eq_true hmagPQB]; rfl
        apply frat_polyq_check_call_wp hPolyQ probBs wXs hdiv h32 hprobLt
          (by dsimp only [Arg.val]; exact htotW)
          (by dsimp only [Arg.val]; change workWords.toNat ≤ wXs.length
              rw [hworkW, hwXsL]; exact Nat.le_refl _)
          hmagPQ (R := Rpad) (by dsimp only [Arg.val]; exact hmCall0)
        intro rc wXs' m' hw'L hrc hok hm'
        rw [wp_ret]; dsimp only [Arg.val] at hm'
        exact hFinishWork rc wXs' m' hw'L hrc (fun h1 => Or.inr (hok h1)) hm'
      · intro _
        refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hRej0
        · intro hmagRpnB; dsimp only [Arg.val, CmpOp.evalBits] at hmagRpnB
          have hmagRpn : (littleEndian probBs &&& mask64) = fratMagicRpn := by
            rw [← hw0Val, Classical.not_not.mp (of_decide_eq_false hmagRpnB)]; rfl
          refine pq_wp_load_off 1 rfl (Nat.lt_of_lt_of_le (by decide) hp4) hmProb ?_
          refine pq_wp_load_off 2 rfl (Nat.lt_of_lt_of_le (by decide) hp4) hmProb ?_
          refine pq_wp_load_off 3 rfl (Nat.lt_of_lt_of_le (by decide) hp4) hmProb ?_
          have hw1Val : pWords[1]!.toNat = (littleEndian probBs >>> 64) &&& mask64 := by
            rw [limbsVal_elem_toNat (Nat.lt_of_lt_of_le (by decide) hp4), hpVal]
          have hw2Val : pWords[2]!.toNat = (littleEndian probBs >>> 128) &&& mask64 := by
            rw [limbsVal_elem_toNat (Nat.lt_of_lt_of_le (by decide) hp4), hpVal]
          have hw3Val : pWords[3]!.toNat = (littleEndian probBs >>> 192) &&& mask64 := by
            rw [limbsVal_elem_toNat (Nat.lt_of_lt_of_le (by decide) hp4), hpVal]
          refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hRej0
          · intro hlOpsB; dsimp only [Arg.val, CmpOp.evalBits] at hlOpsB
            have hlOpsNz : (littleEndian probBs >>> 64) &&& mask64 ≠ 0 := by
              rw [← hw1Val]; exact Nat.ne_of_gt (bv64_toNat_pos_of_ne (of_decide_eq_false hlOpsB))
            refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hRej0
            · intro hrOpsB; dsimp only [Arg.val, CmpOp.evalBits] at hrOpsB
              have hrOpsNz : (littleEndian probBs >>> 192) &&& mask64 ≠ 0 := by
                rw [← hw3Val]; exact Nat.ne_of_gt (bv64_toNat_pos_of_ne (of_decide_eq_false hrOpsB))
              refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
              · intro _; rw [wp_ret]; exact hRej0
              · intro hlWB; dsimp only [Arg.val, CmpOp.evalBits] at hlWB
                have hlWPos : 0 < (littleEndian probBs >>> 128) &&& mask64 := by
                  rw [← hw2Val]; exact bv64_toNat_pos_of_ne (of_decide_eq_false hlWB)
                refine wp_step_cmp_i64 .ult ?_; rw [wp_jnz]; constructor
                · intro _; rw [wp_ret]; exact hRej0
                · intro htot6B; dsimp only [Arg.val, CmpOp.evalBits] at htot6B
                  have htot6 : 6 ≤ totalWords.toNat :=
                    Nat.le_of_not_lt (of_decide_eq_false htot6B)
                  refine wp_step_sub_i64 ?_; refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]
                  constructor
                  · intro _; rw [wp_ret]; exact hRej0
                  · intro hltWB; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hltWB
                    have hltW : 4 + ((littleEndian probBs >>> 128) &&& mask64) <
                        totalWords.toNat := by
                      have h : pWords[2]!.toNat ≤ (totalWords - (5 : BitVec 64)).toNat :=
                        Nat.le_of_not_lt (of_decide_eq_false hltWB)
                      rw [hw2Val, BitVec.toNat_sub_of_le
                        (BitVec.le_def.mpr (Nat.le_trans (by decide) htot6)),
                        show (5 : BitVec 64).toNat = 5 from rfl] at h
                      have h5 := Nat.add_le_of_le_sub (Nat.le_trans (by decide) htot6) h
                      show 4 + _ + 1 ≤ totalWords.toNat
                      rw [Nat.add_right_comm, Nat.add_comm]; exact h5
                    apply frat_eval_i64_call_wp hEvalI64 probBs wXs hdiv h32 hprobLt
                      (by dsimp only [Arg.val]; exact htotW)
                      (by dsimp only [Arg.val]; change workWords.toNat ≤ wXs.length
                          rw [hworkW, hwXsL]; exact Nat.le_refl _)
                      hmagRpn hlOpsNz hrOpsNz hlWPos (by dsimp only [Arg.val]; exact hltW)
                      (R := Rpad) (by dsimp only [Arg.val]; exact hmCall0)
                    intro rcI wXs1 m1 hw1L hrcI hokI hm1; dsimp only [Arg.val] at hm1
                    refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
                    · intro hne2B; dsimp only [Arg.val, CmpOp.evalBits] at hne2B
                      have hrc01 : rcI = 0#64 ∨ rcI = 1#64 :=
                        hrcI.elim Or.inl (fun h => h.elim Or.inr
                          (fun h2 => absurd h2 (of_decide_eq_true hne2B)))
                      rw [wp_ret]
                      exact hFinishWork rcI wXs1 m1 hw1L hrc01 (fun h1 => Or.inl (hokI h1)) hm1
                    · intro _
                      apply frat_eval_bn_call_wp hEvalBn probBs wXs1 hdiv h32 hprobLt
                        (by dsimp only [Arg.val]; exact htotW)
                        (by dsimp only [Arg.val]; change workWords.toNat ≤ wXs1.length
                            rw [hworkW, hw1L, hwXsL]; exact Nat.le_refl _)
                        hmagRpn hlOpsNz hrOpsNz hlWPos (by dsimp only [Arg.val]; exact hltW)
                        (R := Rpad) (by dsimp only [Arg.val]; exact hm1)
                      intro rcB wXs2 m2 hw2L hrcB hokB hm2; rw [wp_ret]; dsimp only [Arg.val] at hm2
                      exact hFinishWork rcB wXs2 m2 (hw2L.trans hw1L) hrcB
                        (fun h1 => Or.inl (hokB h1)) hm2

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
