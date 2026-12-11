module

public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.ZeroPeelLemmasBase
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.TFlatShiftKitLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
public import Kraken.Mem
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Core Lemmas for `ZeroPeel`, `ZeroPeelAffine`, and `ZeroPeelUnroll2`

Centralizes shared WP opcode lifting lemmas (`liftOp_*_wp`), byte-packing and bitwise
algebra (`toBytes_add*`, `nat_lor_*`, `toBytes_bv_mod`, `bvW_setWidth64_add`), disjoint
memory reasoning (`ByteDisj`, `byteDisj_*`, `storeBytes_preserves_dom`,
`storeBytes_comm_disjoint`), environment/label/pair lookup helpers (`lookupL_2`,
`lookupV_lvl_*`, `allIdxPairs_mem`, `wfCheckB_cons_nil_eq`), and 4-lane `Scan4`/`PrefixSum4`
address-stepping and slot-disjointness helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T
open Std Std.ExtHashMap
open TFlatShiftKit
open PassFlatKit (pushTup_singleton)

namespace ZeroPeel

/-! ## Section 1: OpCode WP Lifting Helpers -/

public theorem liftOp_add_wp {w : Nat} (hw : w = 32 ∨ w = 64) {x y : BitVec w}
    {K : Tup Val [.bits w] → Prop} (hK : K (x + y, ())) :
    OpCode.wp (OpCode.add (.bits w))
      (vals ((.var x : Arg Val (.bits w)), (.imm y : Arg Val (.bits w)), ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_add]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat]; exact hK)

public theorem liftOp_add_args_wp {w : Nat} (hw : w = 32 ∨ w = 64)
    {a b : Arg Val (.bits w)} {K : Tup Val [.bits w] → Prop} (hK : K (a.val + b.val, ())) :
    OpCode.wp (OpCode.add (.bits w)) (vals (a, b, ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_add]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat];
     cases a <;> cases b <;> exact hK)

public theorem liftOp_add64_args_wp {a b : Arg Val i64} {K : Tup Val [i64] → Prop}
    (hK : K (a.val + b.val, ())) : OpCode.wp (OpCode.add i64) (vals (a, b, ())) K :=
  liftOp_add_args_wp (Or.inr rfl) hK

public theorem liftOp_sub_args_wp {w : Nat} (hw : w = 32 ∨ w = 64)
    {a b : Arg Val (.bits w)} {K : Tup Val [.bits w] → Prop} (hK : K (a.val - b.val, ())) :
    OpCode.wp (OpCode.sub (.bits w)) (vals (a, b, ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_sub]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat];
     cases a <;> cases b <;> exact hK)

public theorem liftOp_mul_args_wp {w : Nat} (hw : w = 32 ∨ w = 64)
    {a b : Arg Val (.bits w)} {K : Tup Val [.bits w] → Prop} (hK : K (a.val * b.val, ())) :
    OpCode.wp (OpCode.mul (.bits w)) (vals (a, b, ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_mul]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat];
     cases a <;> cases b <;> exact hK)

public theorem liftOp_cmp_args_wp {w : Nat} (hw : w = 32 ∨ w = 64) {o : CmpOp}
    {a b : Arg Val (.bits w)} {K : Tup Val [.bool] → Prop} (hK : K (o.evalBits a.val b.val, ())) :
    OpCode.wp (OpCode.cmp o (.bits w) .bool rfl) (vals (a, b, ())) K := by
  rcases hw with rfl | rfl <;>
    (rw [OpCode.wp_cmp _ _ rfl]; dsimp only [liftCmp, vals, Arg.val, Ty.hasFloat];
     cases a <;> cases b <;> exact hK)

public theorem liftOp_or_wp {a b : Arg Val .bool} {K : Tup Val [.bool] → Prop}
    (hK : K ((a.val || b.val), ())) : OpCode.wp (OpCode.or .bool) (vals (a, b, ())) K := by
  rw [OpCode.wp_or]; dsimp only [lift2, vals, Arg.val, Ty.hasFloat]
  cases a <;> cases b <;> exact hK

public theorem liftOp_or64_args_wp {a b : Arg Val i64} {K : Tup Val [i64] → Prop}
    (hK : K ((a.val ||| b.val), ())) : OpCode.wp (OpCode.or i64) (vals (a, b, ())) K := by
  rw [OpCode.wp_or]; dsimp only [lift2, vals, Arg.val, i64]
  cases a <;> cases b <;> exact hK

public theorem liftOp_shl_args_wp {a : Arg Val i64} {s : BitVec 64} {K : Tup Val [i64] → Prop}
    (hK : K (a.val <<< (s.toNat % 64), ())) :
    OpCode.wp (OpCode.shl i64) (vals (a, (.imm s : Arg Val i64), ())) K := by
  rw [OpCode.wp_shl]; dsimp only [lift2, vals, Arg.val, i64]; cases a <;> exact hK

public theorem liftOp_zext32_wp {a : Arg Val i32} {K : Tup Val [i64] → Prop}
    (hK : K (a.val.setWidth 64, ())) : OpCode.wp (OpCode.zext 32 64) (vals (a, ())) K := by
  rw [OpCode.wp_zext]; dsimp only [vals, Arg.val]; exact hK

public theorem liftOp_trunc64_32_wp {a : Arg Val i64} {K : Tup Val [i32] → Prop}
    (hK : K (a.val.setWidth 32, ())) : OpCode.wp (OpCode.trunc 64 32) (vals (a, ())) K := by
  rw [OpCode.wp_trunc]; dsimp only [vals, Arg.val]; exact hK

public theorem liftOp_copy_wp {w : Nat} (hw : w = 32 ∨ w = 64) {a : Arg Val (.bits w)}
    {K : Tup Val [.bits w] → Prop} (hK : K (a.val, ())) :
    OpCode.wp (OpCode.copy (.bits w)) (vals (a, ())) K := by
  rcases hw with rfl | rfl <;> (rw [OpCode.wp_copy]; dsimp only [vals, Arg.val]; exact hK)

public theorem liftOp_copy64_wp {a : Arg Val i64} {K : Tup Val [i64] → Prop}
    (hK : K (a.val, ())) : OpCode.wp (OpCode.copy i64) (vals (a, ())) K :=
  liftOp_copy_wp (Or.inr rfl) hK

/-! ## Section 2: Byte-Packing, Bitwise, & List Algebra -/

public theorem toBytes_add (a b : Nat) (x : Nat) :
    Int.toBytes (a + b) (x : Int) =
      Int.toBytes a (x : Int) ++ Int.toBytes b ((x / 256 ^ a : Nat) : Int) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [Int.toBytes]
    congr 1
    have hd : ((x : Int) / 256) = ((x / 256 : Nat) : Int) := by omega
    rw [hd, ih (x / 256), Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rfl

public theorem toBytes_add_mul (a b x y : Nat) (hx : x < 2 ^ (8 * a)) :
    Int.toBytes (a + b) ((x + 2 ^ (8 * a) * y : Nat) : Int) =
      Int.toBytes a (x : Int) ++ Int.toBytes b (y : Int) := by
  have hp : 256 ^ a = 2 ^ (8 * a) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [toBytes_add, hp]
  congr 1
  · rw [← Int.toBytes_emod a ((x + 2 ^ (8 * a) * y : Nat) : Int), ← Int.toBytes_emod a (x : Int)]
    congr 1
    simp only [Int.take]
    have hpz : ((2 ^ (8 * a) : Nat) : Int) = (2 : Int) ^ (8 * a) := by push_cast; rfl
    rw [← hpz]
    push_cast
    rw [Int.add_mul_emod_self_left]
  · have hd : (x + 2 ^ (8 * a) * y) / 2 ^ (8 * a) = y := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx]; omega
    rw [hd]

public theorem nat_lor_two_mul (a b : Nat) :
    a ||| (2 * b) = 2 * ((a / 2) ||| b) + a % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (2 * b) / 2 = b := by omega
    have h2 : (2 * ((a / 2) ||| b) + a % 2) / 2 = (a / 2) ||| b := by omega
    rw [h1, h2, Nat.testBit_or]

public theorem nat_lor_shiftLeft (k x y : Nat) (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + 2 ^ k * y := by
  induction k generalizing x y with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have hsh : y <<< (k + 1) = 2 * (y <<< k) := by rw [Nat.shiftLeft_succ, Nat.mul_comm]
    rw [hsh, nat_lor_two_mul, ih (x / 2) y (by rw [Nat.pow_succ] at hx; omega)]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    omega

public theorem toBytes_bv_mod {n m : Nat} (hm : 8 * m ≤ n) (x : BitVec n) :
    Int.toBytes m x.toInt = Int.toBytes m (x.toNat : Int) := by
  rw [← Int.toBytes_emod m x.toInt, ← Int.toBytes_emod m (x.toNat : Int)]
  congr 1
  simp only [Int.take]
  have hc := BitVec.toInt_eq_toNat_cond x
  have hd : ((2 : Int) ^ (8 * m)) ∣ ((2 ^ n : Nat) : Int) := by
    refine ⟨(2 : Int) ^ (n - 8 * m), ?_⟩
    have h1 : (2 : Int) ^ (8 * m) * (2 : Int) ^ (n - 8 * m) = (2 : Int) ^ n := by
      rw [← Int.pow_add, Nat.add_sub_cancel' hm]
    exact_mod_cast h1.symm
  split at hc
  · rw [hc]
  · rw [hc]
    obtain ⟨q, hq⟩ := hd
    have heq : (x.toNat : Int) - ((2 ^ n : Nat) : Int) =
        (x.toNat : Int) + (-q) * ((2 : Int) ^ (8 * m)) := by
      rw [hq, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_comm q]
    rw [heq, Int.add_mul_emod_self_right]

public theorem list_replicate_add {α : Type} (n m : Nat) (x : α) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

public theorem bvW_setWidth64_add {w : Nat} (hw : w = 32 ∨ w = 64)
    (iVal : BitVec w) (k : Nat) (hk : iVal.toNat + k < 2 ^ w) :
    (iVal + BitVec.ofNat w k).setWidth 64 = iVal.setWidth 64 + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hlt64 : iVal.toNat + k < 2 ^ 64 := by rcases hw with rfl | rfl <;> omega
  have hkW : k < 2 ^ w := by omega
  have hk64 : k < 2 ^ 64 := by omega
  have hIV64 : iVal.toNat < 2 ^ 64 := by rcases hw with rfl | rfl <;> omega
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hkW, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hIV64]

/-! ## Section 3: Disjoint Memory Algebra -/

@[expose] public def ByteDisj (a : BitVec 64) (lenA : Nat) (b : BitVec 64) (lenB : Nat) : Prop :=
  lenA ≤ 2 ^ 64 ∧ lenB ≤ 2 ^ 64 ∧
  ∀ j1 < lenA, ∀ j2 < lenB, a + BitVec.ofNat 64 j1 ≠ b + BitVec.ofNat 64 j2

public theorem byteDisj_symm {a : BitVec 64} {lenA : Nat} {b : BitVec 64} {lenB : Nat}
    (h : ByteDisj a lenA b lenB) : ByteDisj b lenB a lenA :=
  ⟨h.2.1, h.1, fun j2 hj2 j1 hj1 heq => h.2.2 j1 hj1 j2 hj2 heq.symm⟩

public theorem byteDisj_sub {a : BitVec 64} {lenA : Nat} {b : BitVec 64} {lenB : Nat}
    (h : ByteDisj a lenA b lenB) {offA subA offB subB : Nat}
    (hA : offA + subA ≤ lenA) (hB : offB + subB ≤ lenB) :
    ByteDisj (a + BitVec.ofNat 64 offA) subA (b + BitVec.ofNat 64 offB) subB := by
  have h1 := h.1; have h2 := h.2.1
  refine ⟨by omega, by omega, fun j1 hj1 j2 hj2 heq => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at heq
  exact h.2.2 (offA + j1) (by omega) (offB + j2) (by omega) heq

public theorem byteDisj_of_intervals {loA : BitVec 64} {totA : Nat}
    {loB : BitVec 64} {totB : Nat}
    (hNoA : loA.toNat + totA < 2 ^ 64) (hNoB : loB.toNat + totB < 2 ^ 64)
    (hSep : loA.toNat + totA ≤ loB.toNat ∨ loB.toNat + totB ≤ loA.toNat) :
    ByteDisj loA totA loB totB := by
  refine ⟨by omega, by omega, fun j1 hj1 j2 hj2 heq => ?_⟩
  have h1 : (loA + BitVec.ofNat 64 j1).toNat = loA.toNat + j1 := by
    have hlt1 : j1 < 2 ^ 64 := by omega
    have hlt2 : loA.toNat + j1 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have h2 : (loB + BitVec.ofNat 64 j2).toNat = loB.toNat + j2 := by
    have hlt1 : j2 < 2 ^ 64 := by omega
    have hlt2 : loB.toNat + j2 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hNat := congrArg BitVec.toNat heq
  rw [h1, h2] at hNat
  omega

public theorem storeBytes_preserves_dom (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (hmem : ∀ j < bs.length, (m.get? (a + BitVec.ofNat 64 j)).isSome = true) (q : BitVec 64) :
    ((m.storeBytes a bs).get? q).isSome = (m.get? q).isSome := by
  simp only [mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  by_cases hkb : q ∈ bs.At a
  · obtain ⟨j, hj, rfl⟩ := (mem_At_iff bs a q).1 hkb
    have hm := hmem j hj
    rw [Std.ExtHashMap.get?_eq_getElem?] at hm
    cases hk1 : m[a + BitVec.ofNat 64 j]? with
    | none => simp [hk1] at hm
    | some _ => simp
  · rw [Std.ExtHashMap.getElem?_eq_none hkb, Option.none_or]

public theorem storeBytes_comm_disjoint (m : Mem 64) (a : BitVec 64) (bs1 : List UInt8)
    (b : BitVec 64) (bs2 : List UInt8) (hDisj : ByteDisj a bs1.length b bs2.length) :
    (m.storeBytes a bs1).storeBytes b bs2 = (m.storeBytes b bs2).storeBytes a bs1 := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp only [mem_storeBytes_def, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  by_cases hk1 : k ∈ bs1.At a
  · obtain ⟨j1, hj1, rfl⟩ := (mem_At_iff bs1 a k).1 hk1
    have hk2 : a + BitVec.ofNat 64 j1 ∉ bs2.At b := by
      intro hm
      obtain ⟨j2, hj2, heq⟩ := (mem_At_iff bs2 b _).1 hm
      exact hDisj.2.2 j1 hj1 j2 hj2 heq
    rw [Std.ExtHashMap.getElem?_eq_none hk2]
    cases (bs1.At a)[a + BitVec.ofNat 64 j1]? <;> cases m[a + BitVec.ofNat 64 j1]? <;> rfl
  · rw [Std.ExtHashMap.getElem?_eq_none hk1]
    cases (bs2.At b)[k]? <;> cases m[k]? <;> rfl

/-! ## Section 4: Environment, Label, & Pair-List Helpers -/

public theorem lookupL_2 {V : List Ty → Type} {ts0 ts1 ts2 : List Ty}
    (l0 : V ts0) (l1 : V ts1) (l2 : V ts2) (ls : List ((ts : List Ty) × V ts)) :
    lookupL (⟨ts0, l0⟩ :: ⟨ts1, l1⟩ :: ⟨ts2, l2⟩ :: ls) ts2 2 = some l2 := by
  dsimp only [lookupL, listGet?]; exact PassFlatKit.castListTy_self _ _

public theorem lookupV_lvl_push {V : Ty → Type} {vs vsOuter : List ((t : Ty) × V t)}
    {t u : Ty} {x : V t} {y : V u} {lvl : Nat} (hlt : lvl < vs.length)
    (h : lookupV (vs ++ vsOuter) t (vs.length - 1 - lvl) = some x) :
    lookupV ((⟨u, y⟩ :: vs) ++ vsOuter) t ((⟨u, y⟩ :: vs).length - 1 - lvl) = some x := by
  rw [List.length_cons, List.cons_append,
    show vs.length + 1 - 1 - lvl = (vs.length - 1 - lvl) + 1 by omega]
  exact h

public theorem lookupV_lvl_push2 {V : Ty → Type} {vs vsOuter : List ((t : Ty) × V t)}
    {t u1 u2 : Ty} {x : V t} {y1 : V u1} {y2 : V u2} {lvl : Nat} (hlt : lvl < vs.length)
    (h : lookupV (vs ++ vsOuter) t (vs.length - 1 - lvl) = some x) :
    lookupV ((⟨u1, y1⟩ :: ⟨u2, y2⟩ :: vs) ++ vsOuter) t
      ((⟨u1, y1⟩ :: ⟨u2, y2⟩ :: vs).length - 1 - lvl) = some x :=
  lookupV_lvl_push (by rw [List.length_cons]; omega) (lookupV_lvl_push hlt h)

public theorem lookupV_lvl_append {V : Ty → Type} :
    (extra : List ((t' : Ty) × V t')) → {vs vsOuter : List ((t : Ty) × V t)} →
    {t : Ty} → {x : V t} → {lvl : Nat} → lvl < vs.length →
    lookupV (vs ++ vsOuter) t (vs.length - 1 - lvl) = some x →
    lookupV ((extra ++ vs) ++ vsOuter) t ((extra ++ vs).length - 1 - lvl) = some x
  | [], _, _, _, _, _, _, h => h
  | ⟨_, _⟩ :: rest, _, _, _, _, _, hlt, h => by
    have hRec := lookupV_lvl_append rest hlt h
    rw [List.cons_append]
    exact lookupV_lvl_push (by rw [List.length_append]; omega) hRec

public theorem allIdxPairs_mem {α : Type} {xs : List α} {p : α × α}
    (hp : p ∈ ZeroPeel.allIdxPairs xs) : p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
    dsimp only [ZeroPeel.allIdxPairs] at hp; rw [List.mem_append] at hp
    rcases hp with hmap | hrest
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmap
      exact ⟨List.Mem.head _, List.Mem.tail _ hy⟩
    · obtain ⟨h1, h2⟩ := ih hrest
      exact ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩

public theorem allIdxPairs_aff_mem {α : Type} {xs : List α} {p : α × α}
    (hp : p ∈ ZeroPeelAffine.allIdxPairs xs) : p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
    dsimp only [ZeroPeelAffine.allIdxPairs] at hp; rw [List.mem_append] at hp
    rcases hp with hmap | hrest
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmap
      exact ⟨List.Mem.head _, List.Mem.tail _ hy⟩
    · obtain ⟨h1, h2⟩ := ih hrest
      exact ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩

/-! ## Section 5: 4-Lane `Scan4` / `PrefixSum4` Address & Slot-Disjointness Helpers -/

public theorem bv64_shl2_add (a b : BitVec 64) :
    ((a + b) <<< 2) = (a <<< 2) + (b <<< 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add]
  change ((a.toNat + b.toNat) % 2 ^ 64) <<< 2 % 2 ^ 64 =
    ((a.toNat <<< 2) % 2 ^ 64 + (b.toNat <<< 2) % 2 ^ 64) % 2 ^ 64
  simp only [Nat.shiftLeft_eq]
  have h1 : ((a.toNat + b.toNat) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 =
      ((a.toNat + b.toNat) * 2 ^ 2) % 2 ^ 64 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, Nat.add_mul, Nat.add_mod]

public theorem disjoint_u32_slots (ptr : BitVec 64) {d1 d2 : Nat}
    (hd1 : d1 < 4) (hd2 : d2 < 4) (hne : d1 ≠ d2) :
    ∀ i < 4, ∀ j < 4,
      (ptr + BitVec.ofNat 64 (4 * d1)) + BitVec.ofNat 64 i ≠
      (ptr + BitVec.ofNat 64 (4 * d2)) + BitVec.ofNat 64 j := by
  intro i hi j hj heq
  have hL : (ptr + BitVec.ofNat 64 (4 * d1)) + BitVec.ofNat 64 i =
      ptr + BitVec.ofNat 64 (4 * d1 + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hR : (ptr + BitVec.ofNat 64 (4 * d2)) + BitVec.ofNat 64 j =
      ptr + BitVec.ofNat 64 (4 * d2 + j) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hL, hR] at heq
  have h1 : BitVec.ofNat 64 (4 * d1 + i) = BitVec.ofNat 64 (4 * d2 + j) := by
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using congrArg (fun x => x - ptr) heq
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (by omega : 4 * d1 + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * d2 + j < 2 ^ 64)] at h2
  omega

public theorem denoteArg_var_append {vsPre vsMid vsRest : List ((t : Ty) × Val t)}
    {t : Ty} {v : Val t} {idx : Nat}
    (h : listGet? vsMid idx = some ⟨t, v⟩) :
    denoteArg (vsPre ++ vsMid ++ vsRest) (.var (vsPre.length + idx)) = some (.var v) := by
  have hLt : idx < vsMid.length := by
    rw [PassFlatKit.listGet?_eq_getElem?] at h
    cases Nat.lt_or_ge idx vsMid.length with
    | inl hlt => exact hlt
    | inr hge => rw [List.getElem?_eq_none hge] at h; cases h
  have hGet : listGet? (vsPre ++ vsMid ++ vsRest) (vsPre.length + idx) = some ⟨t, v⟩ := by
    rw [List.append_assoc, PassFlatKit.listGet?_eq_getElem?, List.getElem?_append_right (by omega)]
    have hSub : vsPre.length + idx - vsPre.length = idx := by omega
    rw [hSub, List.getElem?_append_left hLt, ← PassFlatKit.listGet?_eq_getElem?]; exact h
  delta denoteArg lookupV; dsimp only; rw [hGet]; dsimp only; rw [PassFlatKit.castTy_self]

end ZeroPeel
end LeanQbe.T
