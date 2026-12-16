/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 1 WP Proofs: `lia_ceildiv_bn` & `lia_dvdtight_bn` (`GrindCheckers.Cutsat.ProofsBnDiv`)

Complete FrameCalc WP soundness proofs (`set_option framecalc.check true`) for Mode 1
(`LcnfC0BigNum`) division and divisibility-tightening rules:
- `lia_ceildiv_bn_wp` (`OP_CEIL_DIV`: Chvátal-Gomory ceiling division `LE`, exact `EQ`, `DVD`)
- `lia_dvdtight_bn_wp` (`OP_DVD_TIGHT`: `dvd_le_tight_mod` constant tightening)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 0. Pure Arithmetic & Zero-Grind WP Stepper Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem div_lt_of_add_le {a b c : Nat} (h : a + b ≤ c) (hb : 0 < b) : a < c :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) h
private theorem div_le_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h
private theorem div_ne_add_lt {k a d : Nat} (h : k < a) : k ≠ a + d :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right a d))
private theorem div_ne_add_ge {a d k : Nat} (h : a + d < k) : k ≠ a + d := Nat.ne_of_gt h
private theorem div_add_le_sub {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le' h
private theorem div_mul_le_of_lt {a b s m : Nat} (ha : a < b) (hm : b * s < m) : a * s < m :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right s (Nat.le_of_lt ha)) hm
private theorem div_mul_add_le {i n s : Nat} (hi : i < n) : i * s + s ≤ n * s := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right s (Nat.succ_le_of_lt hi)
private theorem div_take_drop_len {α : Type} {xs : List α} {off len : Nat}
    (h : off + len ≤ xs.length) : ((xs.drop off).take len).length = len := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
private theorem div_len_cons2_app {α : Type} {a b : List α} {x y : α} {n s : Nat}
    (hn : n ≤ a.length) (h2 : 2 + n ≤ s) (hb : b.length = s - 2) :
    (x :: y :: (a.take n ++ b.drop n)).length = s := by
  rw [List.length_cons, List.length_cons, List.length_append, List.length_take_of_le hn,
    List.length_drop, hb, Nat.add_sub_of_le (Nat.le_sub_of_add_le' h2)]
  exact Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right 2 n) h2)
private theorem div_bv64_add_k_mul8 (p idx : BitVec 64) (n k : Nat)
    (hn : idx.toNat = n) (hlt : n + k < 2 ^ 64) :
    p + (idx + BitVec.ofNat 64 k) * 8#64 = p + BitVec.ofNat 64 (8 * (n + k)) := by
  refine Common.addr_mul8 p (idx + BitVec.ofNat 64 k) (n + k) ?_
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hn,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k n) hlt), Nat.mod_eq_of_lt hlt]
private theorem div_wp_load_addr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m)
    (haddr : a = b + BitVec.ofNat 64 (8 * n)) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs.getD n 0#64)) m) : wp Γ Q X (.load i64 (.var a) k) m := by
  rw [array64_isArray.split_mul_at b a xs n haddr hn] at hm
  have hcell : (bytes a (Int.toBytes 8 (xs[n]'hn).toInt) ⋆ (array64 b (xs.take n) ⋆
      array64 (b + BitVec.ofNat 64 (8 * n + 8)) (xs.drop (n + 1)) ⋆ R)) m := by
    change (cell64 a (xs[n]'hn) ⋆ _ ⋆ _) m at hm; unfold cell64 at hm; unfold bytes; fperm hm
  exact FC.C0Stepper.wp_load_of Γ Q X i64 (.var a) k m (xs[n]'hn)
    (FC.C0Stepper.loadVal_toBytes_bv_of_bytes hcell FC.C0Stepper.ty_bytes_le_u64_8)
    (by rwa [← getD0_eq_getElem xs n hn])
private theorem div_wp_load_elem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m)
    (haddr : a = b + BitVec.ofNat 64 (8 * n)) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs[n]'hn)) m) : wp Γ Q X (.load i64 (.var a) k) m :=
  div_wp_load_addr hm haddr hn (by rwa [getD0_eq_getElem xs n hn])
private theorem div_wp_store_addr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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
private theorem div_wp_store_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : BitVec 64} (n : Nat) {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (hn : n < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 b (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var (b + BitVec.ofNat 64 n * 8#64)) k) m :=
  div_wp_store_addr hm (Common.addr_mul8_imm b n) hn hcont
private theorem div_wp_load_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : BitVec 64} (n : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs.getD n 0#64)) m) :
    wp Γ Q X (.load i64 (.var (b + BitVec.ofNat 64 n * 8#64)) k) m :=
  div_wp_load_addr hm (Common.addr_mul8_imm b n) hn hcont

/-! ## 1. Expression Abbreviations, Config Record & Pure / Frame / Call Helpers -/

public noncomputable abbrev eJnz0
    (x : BitVec 64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opCmp .eq (.var x) (.imm 0)) fun c => Expr.jnz (.var c.fst) eDivRet0 k
public noncomputable abbrev eJnzNe0
    (x : BitVec 64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opCmp .ne (.var x) (.imm 0)) fun c => Expr.jnz (.var c.fst) eDivRet0 k
public noncomputable abbrev eIdx
    (p i : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opMul (.imm i) (.imm 8)) fun p1 => Expr.let_ (opAdd (.var p) (.var p1.fst)) fun p2 =>
    k p2.fst
public noncomputable abbrev eSlotD
    (facts baseBv : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (opMul (.var baseBv) (.imm 8)) fun p1 =>
  Expr.let_ (opAdd (.var facts) (.var p1.fst)) fun p2 =>
  Expr.let_ (opMul (.imm 1) (.imm 8)) fun p3 =>
  Expr.let_ (opAdd (.var p2.fst) (.var p3.fst)) fun p4 => k p4.fst
public noncomputable abbrev eSlotV
    (facts baseBv ssBv v : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eSlotD facts baseBv fun p4 => Expr.let_ (opAdd (.imm 2) (.var v)) fun p5 =>
  Expr.let_ (opMul (.var p5.fst) (.var ssBv)) fun p6 =>
  Expr.let_ (opMul (.var p6.fst) (.imm 8)) fun p7 =>
  Expr.let_ (opAdd (.var p4) (.var p7.fst)) fun p8 => k p8.fst
public noncomputable abbrev eSlotC
    (facts baseBv ssBv : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eSlotD facts baseBv fun p4 => Expr.let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
    Expr.let_ (opAdd (.var p4) (.var p5.fst)) fun p6 => k p6.fst

public theorem wp_eSlotV {Γ : Env} {Q : Post [i64]} {X : XPost} {facts baseBv ssBv v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64)) m) :
    wp Γ Q X (eSlotV facts baseBv ssBv v k) m := h

private theorem wp_eSlotC {Γ : Env} {Q : Post [i64]} {X : XPost} {facts baseBv ssBv : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64)) m) :
    wp Γ Q X (eSlotC facts baseBv ssBv k) m := h

private theorem wp_eSlotC_tup {Γ : Env} {Q : Post [i64]} {X : XPost} {facts baseBv ssBv : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64, ())) m) :
    wp Γ Q X (eSlotD facts baseBv fun p4 =>
      Expr.let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
      Expr.let_ (opAdd (.var p4) (.var p5.fst)) fun oc => k oc) m := h

public theorem wp_eSlotD {Γ : Env} {Q : Post [i64]} {X : XPost} {facts baseBv : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64)) m) :
    wp Γ Q X (eSlotD facts baseBv k) m := h

private noncomputable abbrev eTmp3 (tmp tsBv : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (opMul (.imm 3) (.var tsBv)) fun p1 =>
  Expr.let_ (opMul (.var p1.fst) (.imm 8)) fun p2 =>
    Expr.let_ (opAdd (.var tmp) (.var p2.fst)) fun p3 => k p3.fst
public noncomputable abbrev eStoreAt (p : BitVec 64) (i v : Arg Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (opMul i (.imm 8)) fun a => Expr.let_ (opAdd (.var p) (.var a.fst)) fun b =>
  Expr.store (t := i64) v (.var b.fst) k
private noncomputable abbrev eWriteOcCq (ocPtr tmp0 cq cneg o0 : BitVec 64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun pNg => Expr.store (t := i64) (.var pNg.fst) (.var o0) <|
      eStoreAt ocPtr (.imm 1) (.var cq) <| eIdx ocPtr 2#64 fun o2 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (.var o2, .var tmp0, .var cq, ()) fun _ => exitExpr) Blocks.nil)
    fun Jng => Expr.let_ (opCmp .eq (.var cq) (.imm 0)) fun pCq0 =>
      Expr.jnz (.var pCq0.fst) (Expr.jump Jng.fst (.imm 0, ())) (Expr.jump Jng.fst (.var cneg, ()))
public noncomputable abbrev eAccModPair (acc oneP tP gP remP tmp tmp1 capBv s2 s1 : BitVec 64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_mul_acc"
    (.var acc, .var oneP, .var s2, .var tmp, .var tmp1, .var capBv, ()) fun ok1 => eJnz0 ok1.fst <|
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_mul_acc"
    (.var acc, .var tP, .var s1, .var tmp, .var tmp1, .var capBv, ()) fun ok2 => eJnz0 ok2.fst <|
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_finish_mod"
    (.var acc, .var gP, .var remP, .var tmp, .var tmp1, .var capBv, ()) fun ok3 =>
  eJnz0 ok3.fst exitExpr

private theorem wp_eIdx_ld {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p : BitVec 64} (n : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont [i64]} (hm : (array64 p xs ⋆ R) m) (hn : n < xs.length)
    (hcont : wp Γ Q X (k (xs.getD n 0#64)) m) :
    wp Γ Q X (eIdx p (BitVec.ofNat 64 n) fun a => Expr.load i64 (.var a) k) m :=
  div_wp_load_imm n hm hn hcont
private theorem wp_eStore_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p : BitVec 64} (n : Nat) {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]} (hm : (array64 p xs ⋆ R) m) (hn : n < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 p (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (eStoreAt p (.imm (BitVec.ofNat 64 n)) v k) m :=
  div_wp_store_imm n hm hn hcont
private theorem wp_eStore_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p idxBv : BitVec 64} {idx : Nat} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]} (hm : (array64 p xs ⋆ R) m) (hidx : idxBv.toNat = idx)
    (hn : idx < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 p (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (eStoreAt p (.var idxBv) v k) m :=
  div_wp_store_addr hm (Common.addr_mul8 p idxBv idx hidx) hn hcont
private theorem wp_eStore_k {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p idxBv : BitVec 64} {idx : Nat} (o : Nat) {v : Arg Val i64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hm : (array64 p xs ⋆ R) m)
    (hidx : idxBv.toNat = idx) (h64 : idx + o < 2 ^ 64) (hn : idx + o < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 p (xs.set (idx + o) v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.let_ (opAdd (.var idxBv) (.imm (BitVec.ofNat 64 o))) fun d =>
      eStoreAt p (.var d.fst) v k) m :=
  div_wp_store_addr hm (div_bv64_add_k_mul8 p idxBv idx o hidx h64) hn hcont
private theorem wp_eStore3_hdr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {facts dbaseBv : BitVec 64} {b : Nat} {kVal : Arg Val i64} {fs : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hm : (array64 facts fs ⋆ R) m)
    (hb : dbaseBv.toNat = b) (h64 : b + 2 < 2 ^ 64) (hn : b + 2 < fs.length)
    (hcont : ∀ m' : Mem 64,
      (array64 facts (((fs.set b kVal.val).set (b + 1) 0#64).set (b + 2) 0#64) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (eStoreAt facts (.var dbaseBv) kVal <|
      Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 => eStoreAt facts (.var d1.fst) (.imm 0) <|
      Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
        eStoreAt facts (.var d2.fst) (.imm 0) k) m :=
  wp_eStore_var hm hb (Nat.lt_of_le_of_lt (Nat.le_add_right b 2) hn) fun _ hm1 =>
  wp_eStore_k 1 hm1 hb (Nat.lt_of_le_of_lt (Nat.add_le_add_left (d_true rfl : 1 ≤ 2) b) h64)
    ((List.length_set ..).symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left (d_true rfl : 1 ≤ 2) b) hn)
    fun _ hm2 =>
  wp_eStore_k 2 hm2 hb h64 (((List.length_set ..).trans (List.length_set ..)).symm ▸ hn) hcont

public theorem wp_join_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Val [] → Expr Val Cont rs) (entry : Tup Cont [[]] → Expr Val Cont rs)
    (P : Mem 64 → Prop) (hbody : ∀ m', P m' → wp Γ Q X (body ()) m')
    (hentry : ∀ J : Tup Cont [[]], (∀ m', P m' → J.fst () m') → wp Γ Q X (entry J) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  wp_join_tup body entry (fun _ m' => P m') (fun ⟨⟩ m' h => hbody m' h)
    (fun J hJ => hentry J (fun m' h => hJ () m' h))
public theorem wp_loop_tup {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs)
    (entry : Tup Cont [ts] → Expr Val Cont rs) (Inv : Tup Val ts → Mem 64 → Prop)
    (μ : Tup Val ts → Nat)
    (hbody : ∀ xs mL, Inv xs mL → ∀ J : Tup Cont [ts],
      (∀ ys m', Inv ys m' → μ ys < μ xs → J.fst ys m') → wp Γ Q X (body J xs) mL)
    (hentry : ∀ J : Tup Cont [ts], (∀ xs m', Inv xs m' → J.fst xs m') → wp Γ Q X (entry J) m) :
    wp Γ Q X (Expr.group (fun J => Blocks.cons (body J) Blocks.nil) entry) m :=
  wp_while_record_mem id μ Inv (fun J hJ => hentry (J, ()) hJ)
    (fun J xs mL hI hRec => hbody xs mL hI (J, ()) (fun ys m' hI' hlt => hRec ys m' hlt hI'))
public theorem wp_load_array64_at {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p idxBv : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hidx : idxBv.toNat = idx) (hlt : idx < xs.length) (_h40 : idx < 2 ^ 40)
    (hm : (array64 p xs ⋆ R) m)
    (hK : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (p + idxBv * (8 : BitVec 64))) k) m :=
  div_wp_load_addr hm (Common.addr_mul8 p idxBv idx hidx) hlt hK

public structure DivCfg where
  nVars : Nat
  nFacts : Nat
  maxFacts : Nat
  maxLimbs : Nat
  ss : Nat
  fstr : Nat
  cap : Nat
  astr : Nat
  tstr : Nat
  hml1 : 1 ≤ maxLimbs
  hml64 : maxLimbs ≤ 64
  hnv : nVars ≤ 4096
  hmf : maxFacts ≤ 4096
  hss : ss = maxLimbs + 2
  hfstr : fstr = 1 + (nVars + 2) * ss
  hcap : cap = 2 * maxLimbs + 2
  hastr : astr = 2 * (cap + 1)
  htstr : tstr = cap + 2
  hssLe : ss ≤ 66
  hcapLe : cap ≤ 130
  htstrLe : tstr ≤ 132
  hmlTstr : maxLimbs + 2 ≤ tstr
  h2ssLe : 1 + 2 * ss ≤ fstr
  hmfFstr : maxFacts * fstr < 2 ^ 40

private theorem div_fstr_pos (c : DivCfg) : 0 < c.fstr :=
  c.hfstr.symm ▸ Nat.add_pos_left (d_true rfl) _
private theorem div_ss_ge2 (c : DivCfg) : 2 ≤ c.ss :=
  c.hss.symm ▸ Nat.le_add_left 2 c.maxLimbs
private theorem div_ss_ge3 (c : DivCfg) : 3 ≤ c.ss :=
  c.hss.symm ▸ Nat.add_le_add_right c.hml1 2
private theorem div_tstr_ge2 (c : DivCfg) : 2 ≤ c.tstr :=
  Nat.le_trans (div_ss_ge2 c) (c.hss.symm ▸ c.hmlTstr)
private theorem div_ml_le_tstr (c : DivCfg) : c.maxLimbs ≤ c.tstr :=
  Nat.le_trans (Nat.le_add_right c.maxLimbs 2) c.hmlTstr
private theorem div_ss_le_tstr (c : DivCfg) : c.ss ≤ c.tstr :=
  c.hss.symm ▸ c.hmlTstr
private theorem div_1_add_ss_le_fstr (c : DivCfg) : 1 + c.ss ≤ c.fstr :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left c.ss (d_true rfl : 0 < 2)) 1) c.h2ssLe
private theorem div_oc_off_le_fstr (c : DivCfg) : 1 + c.ss + c.ss ≤ c.fstr := by
  rw [Nat.add_assoc, ← Nat.two_mul]; exact c.h2ssLe
private theorem div_slot_off_le_fstr (c : DivCfg) {u : Nat} (hu : u < c.nVars) :
    1 + (2 + u) * c.ss + c.ss ≤ c.fstr := by
  rw [c.hfstr, Nat.add_assoc 1 _ c.ss, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right c.ss
    (Nat.add_comm 2 u ▸ Nat.add_le_add_right (Nat.succ_le_of_lt hu) 2)) 1
private theorem div_slot_off_bnd (c : DivCfg) {idx len u : Nat}
    (hb : idx * c.fstr + c.fstr ≤ len) (hu : u < c.nVars) :
    idx * c.fstr + 1 + (2 + u) * c.ss + c.ss ≤ len := by
  rw [Nat.add_assoc (idx * c.fstr) 1 _, Nat.add_assoc (idx * c.fstr) _ c.ss]
  exact Nat.le_trans (Nat.add_le_add_left (div_slot_off_le_fstr c hu) _) hb
private theorem div_oc_bnd (c : DivCfg) {idx len : Nat} (hb : idx * c.fstr + c.fstr ≤ len) :
    idx * c.fstr + 1 + c.ss + c.ss ≤ len := by
  rw [Nat.add_assoc (idx * c.fstr) 1 c.ss, Nat.add_assoc (idx * c.fstr) _ c.ss]
  exact Nat.le_trans (Nat.add_le_add_left (div_oc_off_le_fstr c) _) hb
private theorem div_d_bnd (c : DivCfg) {idx len : Nat} (hb : idx * c.fstr + c.fstr ≤ len) :
    idx * c.fstr + 1 + c.ss ≤ len := by
  rw [Nat.add_assoc (idx * c.fstr) 1 c.ss]
  exact Nat.le_trans (Nat.add_le_add_left (div_1_add_ss_le_fstr c) _) hb
private theorem div_1ss_bnd (c : DivCfg) {idx len : Nat} (hb : idx * c.fstr + c.fstr ≤ len) :
    idx * c.fstr + (1 + c.ss) ≤ len :=
  Nat.le_trans (Nat.add_le_add_left (div_1_add_ss_le_fstr c) _) hb

private noncomputable def mkDivCfg (ms : List (BitVec 64)) (hCfg : BnMetaCfg ms) : DivCfg :=
  have hml1 := hCfg.2.1; have hml64 := hCfg.2.2.1; have hnv := hCfg.2.2.2.1
  have hmf := hCfg.2.2.2.2.1; have hss := hCfg.2.2.2.2.2.2.2.2.1
  have hfstr := hCfg.2.2.2.2.2.2.2.2.2.1; have hcap := hCfg.2.2.2.2.2.2.2.2.2.2.1
  have hastr := hCfg.2.2.2.2.2.2.2.2.2.2.2
  let nVars := (ms.getD 0 0#64).toNat; let maxFacts := (ms.getD 2 0#64).toNat
  let maxLimbs := (ms.getD 5 0#64).toNat; let ss := (ms.getD 6 0#64).toNat
  let fstr := (ms.getD 7 0#64).toNat; let cap := (ms.getD 8 0#64).toNat
  have hssLe : ss ≤ 66 := by dsimp only [ss]; rw [hss]; exact Nat.add_le_add_right hml64 2
  have hcapLe : cap ≤ 130 := by
    dsimp only [cap]; rw [hcap]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hml64) 2
  have htstrLe : cap + 2 ≤ 132 := Nat.add_le_add_right hcapLe 2
  have hmlTstr : maxLimbs + 2 ≤ cap + 2 := by
    dsimp only [cap, maxLimbs]; rw [hcap]
    exact Nat.add_le_add_right (Nat.le_trans
      (Nat.le_mul_of_pos_left _ (d_true rfl : 0 < 2)) (Nat.le_add_right _ 2)) 2
  have h0 : 2 * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (Nat.le_add_left 2 nVars)
  have h2ssLe : 1 + 2 * ss ≤ fstr := by
    dsimp only [fstr, ss] at h0 ⊢; rw [hfstr]; exact Nat.add_le_add_left h0 1
  have h1 : (nVars + 2) * ss ≤ 4098 * 66 := Nat.mul_le_mul (Nat.add_le_add_right hnv 2) hssLe
  have hfstrLe : fstr ≤ 270470 := by
    dsimp only [fstr, nVars, ss] at h1 ⊢; rw [hfstr]
    exact Nat.le_trans (Nat.add_le_add_left h1 1) (d_true rfl)
  have hmfFstr : maxFacts * fstr < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hmf hfstrLe) (d_true rfl)
  { nVars, nFacts := (ms.getD 1 0#64).toNat, maxFacts, maxLimbs, ss, fstr, cap
    astr := (ms.getD 9 0#64).toNat, tstr := cap + 2, hml1, hml64, hnv, hmf, hss, hfstr, hcap
    hastr, htstr := rfl, hssLe, hcapLe, htstrLe, hmlTstr, h2ssLe, hmfFstr }

public theorem exists_divCfg (ms : List (BitVec 64)) (hCfg : BnMetaCfg ms) :
    ∃ c : DivCfg, c.nVars = (ms.getD 0 0#64).toNat ∧ c.nFacts = (ms.getD 1 0#64).toNat ∧
      c.maxFacts = (ms.getD 2 0#64).toNat ∧ c.maxLimbs = (ms.getD 5 0#64).toNat ∧
      c.ss = (ms.getD 6 0#64).toNat ∧ c.fstr = (ms.getD 7 0#64).toNat ∧
      c.cap = (ms.getD 8 0#64).toNat ∧ c.astr = (ms.getD 9 0#64).toNat :=
  ⟨mkDivCfg ms hCfg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem bn_meta_idx (ms : List (BitVec 64)) (h : ms.length = 16) :
    ms[0]'(by rw [h]; decide) = ms.getD 0 0#64 ∧
    ms[0 / 8]'(by rw [h]; decide) = ms.getD 0 0#64 ∧
    ms[8 / 8]'(by rw [h]; decide) = ms.getD 1 0#64 ∧
    ms[16 / 8]'(by rw [h]; decide) = ms.getD 2 0#64 ∧
    ms[40 / 8]'(by rw [h]; decide) = ms.getD 5 0#64 ∧
    ms[48 / 8]'(by rw [h]; decide) = ms.getD 6 0#64 ∧
    ms[56 / 8]'(by rw [h]; decide) = ms.getD 7 0#64 ∧
    ms[64 / 8]'(by rw [h]; decide) = ms.getD 8 0#64 ∧
    ms[80 / 8]'(by rw [h]; decide) = ms.getD 10 0#64 :=
  have g : ∀ k (hk : k < 16), ms[k]'(h.symm ▸ hk) = ms.getD k 0#64 := fun k hk =>
    (getD0_eq_getElem ms k (h.symm ▸ hk)).symm
  ⟨g 0 (d_true rfl), g 0 (d_true rfl), g 1 (d_true rfl), g 2 (d_true rfl), g 5 (d_true rfl),
    g 6 (d_true rfl), g 7 (d_true rfl), g 8 (d_true rfl), g 10 (d_true rfl)⟩
private theorem trimLenLoop_eq0_of_bv (xs : List (BitVec 64)) (n : Nat) (hn : n ≤ 64)
    (h : BitVec.ofNat 64 (trimLenLoop xs n) = 0#64) : trimLenLoop xs n = 0 := by
  have hle := trimLenLoop_le xs n; have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hle hn) (d_true rfl))]
    at h1
  exact h1
public theorem mod_eq0_of_trim0 (xs : List (BitVec 64)) (n a d : Nat) (hn : n ≤ 64)
    (hlen : n ≤ xs.length) (hrV : limbsVal (xs.take n) = a % d)
    (ht0 : BitVec.ofNat 64 (trimLenLoop xs n) = 0#64) : a % d = 0 := by
  have ht := limbLenNat_trimLenLoop hlen
  rw [trimLenLoop_eq0_of_bv xs n hn ht0, hrV] at ht
  cases h : a % d with
  | zero => rfl
  | succ k =>
    have hpos : 0 < limbLenNat (k + 1) := limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)
    rw [h] at ht; exact absurd ht (Nat.ne_of_gt hpos)
private theorem bn_trim_div_props (xs : List (BitVec 64)) (n a d : Nat) (hn : n ≤ 64)
    (hlen : n ≤ xs.length) (hqV : limbsVal (xs.take n) = a / d) :
    let qn := trimLenLoop xs n
    qn ≤ n ∧ (BitVec.ofNat 64 qn).toNat = qn ∧
    limbLenNat (a / d) = qn ∧ limbsVal (xs.take qn) = a / d :=
  have hle := trimLenLoop_le xs n
  ⟨hle, by rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hle hn) (d_true rfl))],
   by rw [← hqV]; exact limbLenNat_trimLenLoop hlen,
   by rw [limbsVal_trimLenLoop xs n hlen, hqV]⟩
private theorem list_take_drop_take_eq (xs : List (BitVec 64)) (off1 off2 len : Nat)
    (h12 : off1 + len ≤ off2) (h2 : off2 ≤ xs.length) :
    ((xs.take off2).drop off1).take len = (xs.drop off1).take len := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, List.length_take_of_le h2, List.length_take,
      List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h12),
      Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.le_trans h12 h2))]
  · intro _ _ _; simp only [List.getElem_take, List.getElem_drop]
public theorem bn_fact_base_bounds (idxBv fstrBv : BitVec 64) (c : DivCfg) (len : Nat)
    (hfBv : fstrBv.toNat = c.fstr) (hlt : idxBv.toNat < c.maxFacts)
    (hlen : len = c.maxFacts * c.fstr) :
    (idxBv * fstrBv).toNat = idxBv.toNat * c.fstr ∧ idxBv.toNat * c.fstr < 2 ^ 40 ∧
    idxBv.toNat * c.fstr + c.fstr ≤ len :=
  have hm := mul_step_le (k := c.fstr) hlt
  have h40 : idxBv.toNat * c.fstr < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ c.fstr) hm) c.hmfFstr
  ⟨by rw [BitVec.toNat_mul, hfBv, Nat.mod_eq_of_lt (Nat.lt_trans h40 (d_true rfl))], h40,
   hlen.symm ▸ hm⟩
public theorem bn_disj_fact_slots (i j fstr off ss : Nat) (hne : i ≠ j) (ho : off + ss ≤ fstr) :
    j * fstr + off + ss ≤ i * fstr + off ∨ i * fstr + off + ss ≤ j * fstr + off := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · right
    rw [Nat.add_assoc (i * fstr) off ss]
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left ho _) (mul_step_le (k := fstr) h))
      (Nat.le_add_right _ off)
  · left
    rw [Nat.add_assoc (j * fstr) off ss]
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left ho _) (mul_step_le (k := fstr) h))
      (Nat.le_add_right _ off)
public theorem meta_set10_props (ms : List (BitVec 64)) (k : Nat) (hk : k ≤ 2)
    (hmsL : ms.length = 16) (hBnd : (ms.getD 10 0#64).toNat + k < 2 ^ 64) :
    let ms1 := ms.set 10 (ms.getD 10 0#64 + BitVec.ofNat 64 k)
    (∀ j, j < 16 → j ≠ 10 → ms1.getD j 0#64 = ms.getD j 0#64) ∧
    (ms1.getD 10 0#64).toNat = (ms.getD 10 0#64).toNat + k :=
  ⟨fun j _ h10 => getD0_set_ne ms 10 j _ h10, by
    rw [getD0_set_self ms 10 _ (hmsL.symm ▸ d_true rfl), BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (d_true rfl)), Nat.mod_eq_of_lt hBnd]⟩
public theorem addr_slot_v (facts baseBv ssBv v : BitVec 64) (base ss : Nat)
    (hb : baseBv.toNat = base) (hss : ssBv.toNat = ss)
    (_hbLt : base < 2 ^ 40) (hssLt : ss ≤ 66) (hvLt : v.toNat ≤ 4096) :
    facts + baseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64 =
      facts + BitVec.ofNat 64 (8 * (base + 1 + (2 + v.toNat) * ss)) :=
  ptr_off_add3_eq facts baseBv 1#64 ((2#64 + v) * ssBv) base 1 ((2 + v.toNat) * ss) hb rfl <| by
    have h2vLe : 2 + v.toNat ≤ 4098 := Nat.add_le_add_left hvLt 2
    have h2v : (2#64 + v).toNat = 2 + v.toNat := by
      rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2vLe (d_true rfl))]
    rw [BitVec.toNat_mul, h2v, hss,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul h2vLe hssLt) (d_true rfl))]
public theorem addr_slot_c (facts baseBv ssBv : BitVec 64) (base ss : Nat)
    (hb : baseBv.toNat = base) (hss : ssBv.toNat = ss) (_hbLt : base < 2 ^ 40) (_hssLt : ss ≤ 66) :
    facts + baseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64 =
      facts + BitVec.ofNat 64 (8 * (base + 1 + ss)) :=
  ptr_off_add3_eq facts baseBv 1#64 ssBv base 1 ss hb rfl hss
public theorem addr_slot_d (facts baseBv : BitVec 64) (base : Nat)
    (hb : baseBv.toNat = base) (_hbLt : base < 2 ^ 40) :
    facts + baseBv * 8#64 + 1#64 * 8#64 = facts + BitVec.ofNat 64 (8 * (base + 1)) :=
  ptr_off_add2_eq facts baseBv 1#64 base 1 hb rfl
public theorem bn_slice2_ex (facts ptr1 ptr2 : BitVec 64) (fs : List (BitVec 64))
    (off1 off2 ss : Nat) (h12 : off1 + ss ≤ off2) (h2 : off2 + ss ≤ fs.length)
    (hp1 : ptr1 = facts + BitVec.ofNat 64 (8 * off1))
    (hp2 : ptr2 = facts + BitVec.ofNat 64 (8 * off2)) :
    ∃ G : Mem 64 → Prop, array64 facts fs =
        (array64 ptr1 ((fs.drop off1).take ss) ⋆ array64 ptr2 ((fs.drop off2).take ss) ⋆ G) ∧
      ∀ sl2' : List (BitVec 64), sl2'.length = ss →
        (array64 ptr1 ((fs.drop off1).take ss) ⋆ array64 ptr2 sl2' ⋆ G) =
          array64 facts (fs.take off2 ++ sl2' ++ fs.drop (off2 + ss)) := by
  have hoff2 : off2 ≤ fs.length := div_le_of_add_le h2
  have ht1 : off1 + ss ≤ (fs.take off2).length := (List.length_take_of_le hoff2).symm ▸ h12
  have heq := list_take_drop_take_eq fs off1 off2 ss h12 hoff2
  refine ⟨array64 facts ((fs.take off2).take off1) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (off1 + ss))) ((fs.take off2).drop (off1 + ss)) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (off2 + ss))) (fs.drop (off2 + ss)), ?_, fun sl2' h => ?_⟩
  · rw [hp1, hp2, array64_slice_out facts fs off2 ss h2,
      array64_slice_out facts (fs.take off2) off1 ss ht1, heq]; sep_perm!
  · rw [hp1, hp2, ← array64_slice_in facts fs sl2' off2 ss h2 h,
      array64_slice_out facts (fs.take off2) off1 ss ht1, heq]; sep_perm!
public theorem bn_slice2_ne_ex (facts ptr1 ptr2 : BitVec 64) (fs : List (BitVec 64))
    (off1 off2 ss : Nat) (hdisj : off1 + ss ≤ off2 ∨ off2 + ss ≤ off1)
    (h1 : off1 + ss ≤ fs.length) (h2 : off2 + ss ≤ fs.length)
    (hp1 : ptr1 = facts + BitVec.ofNat 64 (8 * off1))
    (hp2 : ptr2 = facts + BitVec.ofNat 64 (8 * off2)) :
    ∃ G : Mem 64 → Prop, array64 facts fs =
      (array64 ptr1 ((fs.drop off1).take ss) ⋆ array64 ptr2 ((fs.drop off2).take ss) ⋆ G) := by
  rcases hdisj with h12 | h21
  · rcases bn_slice2_ex facts ptr1 ptr2 fs off1 off2 ss h12 h2 hp1 hp2 with ⟨G, hOut, _⟩
    exact ⟨G, hOut⟩
  · rcases bn_slice2_ex facts ptr2 ptr1 fs off2 off1 ss h21 h1 hp2 hp1 with ⟨G, hOut, _⟩
    refine ⟨G, ?_⟩; funext m; apply propext; rw [hOut]
    exact ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem div_mul6_le (k t : Nat) (hk : k + 1 ≤ 6) : k * t + t ≤ 6 * t := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t hk
public theorem bn_tmp_split6_ptrs (tmp capBv : BitVec 64) (ts : List (BitVec 64)) (cap : Nat)
    (hcap : capBv.toNat = cap) (_hcapLe : cap ≤ 130) (hlen : ts.length = 6 * (cap + 2)) :
    ∃ t0 t1 t2 t3 t4 t5 : List (BitVec 64), t0.length = cap + 2 ∧ t1.length = cap + 2 ∧
      t2.length = cap + 2 ∧ t3.length = cap + 2 ∧ t4.length = cap + 2 ∧ t5.length = cap + 2 ∧
      array64 tmp ts = (array64 tmp t0 ⋆ array64 (tmp + (capBv + 2#64) * 8#64) t1 ⋆
        array64 (tmp + (2#64 * (capBv + 2#64)) * 8#64) t2 ⋆
        array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3 ⋆
        array64 (tmp + (4#64 * (capBv + 2#64)) * 8#64) t4 ⋆
        array64 (tmp + (5#64 * (capBv + 2#64)) * 8#64) t5) := by
  let t := cap + 2
  rcases bn_tmp_ptrs5_eq tmp capBv cap hcap with ⟨p1, p2, p3, p4, p5⟩
  refine ⟨ts.take t, (ts.drop t).take t, (ts.drop (2 * t)).take t, (ts.drop (3 * t)).take t,
    (ts.drop (4 * t)).take t, ts.drop (5 * t),
    List.length_take_of_le (hlen.symm ▸ Nat.le_mul_of_pos_left t (d_true rfl : 0 < 6)),
    div_take_drop_len (hlen.symm ▸ (show t + t ≤ 6 * t from by
      have h := div_mul6_le 1 t (d_true rfl); rwa [Nat.one_mul] at h)),
    div_take_drop_len (hlen.symm ▸ div_mul6_le 2 t (d_true rfl)),
    div_take_drop_len (hlen.symm ▸ div_mul6_le 3 t (d_true rfl)),
    div_take_drop_len (hlen.symm ▸ div_mul6_le 4 t (d_true rfl)),
    by rw [List.length_drop, hlen, show 6 * t = 5 * t + t from Nat.succ_mul 5 t,
      Nat.add_sub_cancel_left], ?_⟩
  rw [p1, p2, p3, p4, p5]; exact bn_tmp_split6 tmp ts t hlen
public theorem bn_tmp_rejoin6_ptrs (tmp capBv : BitVec 64)
    (a0 a1 a2 a3 a4 a5 : List (BitVec 64)) (cap tsLen : Nat) {F : Mem 64 → Prop} {m : Mem 64}
    (hcap : capBv.toNat = cap) (_hcapLe : cap ≤ 130) (htsL : tsLen = 6 * (cap + 2))
    (h0 : a0.length = cap + 2) (h1 : a1.length = cap + 2) (h2 : a2.length = cap + 2)
    (h3 : a3.length = cap + 2) (h4 : a4.length = cap + 2) (h5 : a5.length = cap + 2)
    (hm : (array64 tmp a0 ⋆ array64 (tmp + (capBv + 2#64) * 8#64) a1 ⋆
      array64 (tmp + (2#64 * (capBv + 2#64)) * 8#64) a2 ⋆
      array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) a3 ⋆
      array64 (tmp + (4#64 * (capBv + 2#64)) * 8#64) a4 ⋆
      array64 (tmp + (5#64 * (capBv + 2#64)) * 8#64) a5 ⋆ F) m) :
    ∃ ts' : List (BitVec 64), ts'.length = tsLen ∧ (array64 tmp ts' ⋆ F) m := by
  rcases bn_tmp_ptrs5_eq tmp capBv cap hcap with ⟨p1, p2, p3, p4, p5⟩
  rw [p1, p2, p3, p4, p5] at hm
  exact ⟨a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5, by
    simp only [List.length_append, h0, h1, h2, h3, h4, h5, htsL]
    let t := cap + 2
    exact (show (1 + 1 + 1 + 1 + 1 + 1) * t = t + t + t + t + t + t by
      simp only [Nat.add_mul, Nat.one_mul]).symm,
    by rw [← bn_tmp_join6 tmp a0 a1 a2 a3 a4 a5 (cap + 2) h0 h1 h2 h3 h4 h5]; fperm! hm⟩
public theorem bn_slot_slice_wf_dec (fs : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ fs.length) (hwf : sbnSlotWf fs off maxLimbs) :
    let sl := (fs.drop off).take ss
    sl.length = ss ∧ sbnSlotWf sl 0 maxLimbs ∧ decodeSbnAt sl 0 = decodeSbnAt fs off :=
  ⟨div_take_drop_len hb,
    sbnSlotWf_slice_of fs off maxLimbs ss hss hb hwf,
   decodeSbnAt_slice fs off maxLimbs ss hss hb hwf.2.2.1⟩
public theorem bn_slot_of_lt_dst (fs0 fsV : List (BitVec 64)) (off maxLimbs ss lim : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ lim) (hlim : lim ≤ fsV.length)
    (hLt : ∀ k, k < lim → fsV.getD k 0#64 = fs0.getD k 0#64) (hwf0 : sbnSlotWf fs0 off maxLimbs) :
    let sl := (fsV.drop off).take ss
    sl.length = ss ∧ sbnSlotWf sl 0 maxLimbs ∧ decodeSbnAt sl 0 = decodeSbnAt fs0 off := by
  have hbf : off + ss ≤ fsV.length := Nat.le_trans hb hlim
  have h2ml : off + 2 + maxLimbs ≤ fsV.length := by
    rw [Nat.add_assoc off 2 maxLimbs, Nat.add_comm 2 maxLimbs, ← hss]; exact hbf
  have heq : ∀ k, k < maxLimbs + 2 → fsV.getD (off + k) 0#64 = fs0.getD (off + k) 0#64 :=
    fun k hk => hLt (off + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hss.symm ▸ hk) off) hb)
  have hwfV := sbnSlotWf_of_eq_range fs0 fsV off maxLimbs h2ml heq hwf0
  rcases bn_slot_slice_wf_dec fsV off maxLimbs ss hss hbf hwfV with ⟨hl, hw, hd⟩
  exact ⟨hl, hw, hd.trans (decodeSbnAt_of_eq_range fs0 fsV off maxLimbs h2ml heq hwf0)⟩
public theorem sbnSlot_zero_dec (xs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf xs 0 maxLimbs) (hz : (xs.getD 1 0#64).toNat = 0) : decodeSbnAt xs 0 = 0 := by
  have h0 := hwf.2.2.2.1 hz
  simp only [decodeSbnAt, Nat.zero_add, h0, hz, ↓reduceIte, List.take_zero, limbsVal]; rfl
private theorem nat_eq0_of_limbLen0 {x : Nat} (h : limbLenNat x = 0) : x = 0 := by
  cases x with
  | zero => rfl
  | succ k => exact absurd h (Nat.ne_of_gt (limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)))
private theorem sbn_exact_div_trimmed (aNeg : BitVec 64) (aMag dVal qLen : Nat)
    (_h01 : aNeg = 0#64 ∨ aNeg = 1#64) (hqTrim : limbLenNat (aMag / dVal) = qLen)
    (hrem : aMag % dVal = 0) :
    (if aNeg = 0#64 then Int.ofNat aMag else -Int.ofNat aMag) =
      Int.ofNat dVal * (if (if qLen = 0 then 0#64 else aNeg) = 0#64
        then Int.ofNat (aMag / dVal) else -Int.ofNat (aMag / dVal)) := by
  have hneg : ∀ (b : BitVec 64) (n : Nat),
      (if b = 0#64 then Int.ofNat n else -Int.ofNat n) = signedInt (decide (b ≠ 0#64)) n := by
    intro b n; by_cases h : b = 0#64 <;> simp [signedInt, h]
  rw [hneg, hneg]
  by_cases hq0 : qLen = 0
  · have h0 : aMag / dVal = 0 := nat_eq0_of_limbLen0 (hqTrim.trans hq0)
    have ha0 : aMag = 0 := by
      have hdm := Nat.div_add_mod aMag dVal; rw [h0, hrem, Nat.mul_zero, Nat.add_zero] at hdm
      exact hdm.symm
    rw [h0, ha0, signedInt_zero_eq, signedInt_zero_eq, Int.mul_zero]
  · simp only [hq0, ↓reduceIte]; exact signedInt_exact_div _ hrem
private theorem sbn_ceil_div_int_add1 (cMag dVal : Nat) (hdPos : 0 < dVal)
    (hremNe : cMag % dVal ≠ 0) :
    Int.ofNat (cMag / dVal + 1) = ceilDivInt (Int.ofNat cMag) (Int.ofNat dVal) :=
  signedInt_ceilDiv_pos_rem hdPos hremNe
private theorem sbn_ceil_div_int_else (cNeg : BitVec 64) (cMag dVal qLen : Nat)
    (hdPos : 0 < dVal) (_h01 : cNeg = 0#64 ∨ cNeg = 1#64) (hqTrim : limbLenNat (cMag / dVal) = qLen)
    (hElse : cNeg = 1#64 ∨ cMag % dVal = 0) :
    (if (if qLen = 0 then 0#64 else cNeg) = 0#64
      then Int.ofNat (cMag / dVal) else -Int.ofNat (cMag / dVal)) =
      ceilDivInt (if cNeg = 0#64 then Int.ofNat cMag else -Int.ofNat cMag) (Int.ofNat dVal) := by
  have hneg : ∀ (b : BitVec 64) (n : Nat),
      (if b = 0#64 then Int.ofNat n else -Int.ofNat n) = signedInt (decide (b ≠ 0#64)) n := by
    intro b n; by_cases h : b = 0#64 <;> simp [signedInt, h]
  rw [hneg, hneg]
  have hEl : decide (cNeg ≠ 0#64) = true ∨ cMag % dVal = 0 := hElse.imp (fun h1 => by simp [h1]) id
  rw [← signedInt_ceilDiv_else _ hdPos hEl]
  by_cases hq0 : qLen = 0
  · have h0 : cMag / dVal = 0 := nat_eq0_of_limbLen0 (hqTrim.trans hq0)
    rw [h0, signedInt_zero_eq, signedInt_zero_eq]
  · simp only [hq0, ↓reduceIte]
public theorem sbn_slot_neg_xor1 (tXs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf tXs 0 maxLimbs) (hpos : 0 < (tXs.getD 1 0#64).toNat) :
    let tXs' := tXs.set 0 (tXs.getD 0 0#64 ^^^ 1#64)
    tXs'.length = tXs.length ∧ sbnSlotWf tXs' 0 maxLimbs ∧
      decodeSbnAt tXs' 0 = -decodeSbnAt tXs 0 := by
  rcases decodeSbnAt_eq_of_wf tXs maxLimbs hwf with ⟨hneg01, hlenLe, hblen, _, hnz, hdec⟩
  have h01 : tXs.getD 0 0#64 = 0#64 ∨ tXs.getD 0 0#64 = 1#64 :=
    hneg01.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  let tXs' := tXs.set 0 (tXs.getD 0 0#64 ^^^ 1#64)
  have h2le : 2 ≤ tXs.length := Nat.le_trans (Nat.le_add_right 2 maxLimbs) hblen
  have h0 : tXs'.getD 0 0#64 = tXs.getD 0 0#64 ^^^ 1#64 :=
    getD0_set_self tXs 0 _ (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) h2le)
  have h1 : tXs'.getD 1 0#64 = tXs.getD 1 0#64 := getD0_set_ne tXs 0 1 _ (d_true rfl)
  have hdrop : tXs'.drop 2 = tXs.drop 2 := by
    cases tXs with
    | nil => exact absurd h2le (d_true rfl)
    | cons _ r =>
      cases r with
      | nil => exact absurd h2le (d_true rfl)
      | cons _ _ => rfl
  have hx0 : (0#64 ^^^ 1#64 : BitVec 64).toNat = 1 := rfl
  have hx1 : (1#64 ^^^ 1#64 : BitVec 64).toNat = 0 := rfl
  refine ⟨List.length_set, ⟨(List.length_set ..).symm ▸ (Nat.zero_add 2).symm ▸ hblen,
    by rw [h0]; rcases h01 with ha | ha <;> rw [ha] <;> decide,
    by rw [h1]; exact hlenLe, fun hz => absurd (h1 ▸ hz) (Nat.ne_of_gt hpos), fun hp => by
      rw [h1] at hp ⊢
      have hg : tXs'.getD (0 + 2 + (tXs.getD 1 0#64).toNat - 1) 0#64 =
          tXs.getD (0 + 2 + (tXs.getD 1 0#64).toNat - 1) 0#64 :=
        getD0_set_ne tXs 0 _ _ (Nat.ne_of_gt (Nat.lt_sub_of_add_lt
          (Nat.lt_trans (d_true rfl : 0 + 1 < 0 + 2) (Nat.add_lt_add_left hpos 2))))
      rw [hg]; exact hnz hp⟩,
    by rw [hdec]; unfold decodeSbnAt; dsimp only; rw [Nat.zero_add, h0, h1, hdrop]
       rcases h01 with ha | ha
       · rw [ha, hx0, show (0#64 : BitVec 64).toNat = 0 from rfl]
         simp only [Nat.one_ne_zero, ↓reduceIte]
       · rw [ha, hx1, show (1#64 : BitVec 64).toNat = 1 from rfl]
         simp only [Nat.one_ne_zero, ↓reduceIte, Int.neg_neg]⟩
public theorem accBn_zero_write (as : List (BitVec 64)) (cap : Nat)
    (hlen : 2 * (cap + 1) ≤ as.length) :
    let as' := (as.set 0 0#64).set (cap + 1) 0#64
    as'.length = as.length ∧ accBnWf as' 0 cap ∧ accBnVal as' 0 cap = 0 := by
  let as' := (as.set 0 0#64).set (cap + 1) 0#64
  have hc1lt : cap + 1 < as.length :=
    Nat.lt_of_lt_of_le (Nat.two_mul (cap + 1) ▸ Nat.lt_add_of_pos_right (Nat.succ_pos cap)) hlen
  have h0lt : 0 < as.length := Nat.lt_trans (Nat.succ_pos cap) hc1lt
  have h0 : as'.getD 0 0#64 = 0#64 := by
    rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.succ_pos cap)), getD0_set_self _ _ _ h0lt]
  have hc : as'.getD (0 + cap + 1) 0#64 = 0#64 := by
    rw [Nat.zero_add]
    exact getD0_set_self (as.set 0 0#64) (cap + 1) 0#64 ((List.length_set ..).symm ▸ hc1lt)
  have hl' : as'.length = as.length := (List.length_set ..).trans (List.length_set ..)
  refine ⟨hl', ⟨hl'.symm ▸ (Nat.zero_add _).symm ▸ hlen, ?_, ?_⟩, ?_⟩
  · change (as'.getD 0 0#64).toNat ≤ cap; rw [h0]; exact Nat.zero_le _
  · change (as'.getD (0 + cap + 1) 0#64).toNat ≤ cap; rw [hc]; exact Nat.zero_le _
  · change accBnVal as' 0 cap = 0; unfold accBnVal; rw [h0, hc]; rfl
public theorem bnFact_pres_of_lt_dst (c : DivCfg) (fs fs' : List (BitVec 64))
    (hlen : fs'.length = fs.length) (hbnd : c.nFacts * c.fstr ≤ fs.length)
    (heq : ∀ k, k < c.nFacts * c.fstr → fs'.getD k 0#64 = fs.getD k 0#64)
    (hwf : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i) :
    (∀ i, i < c.nFacts → decodeBnFact fs' c.nVars c.ss c.fstr i =
      decodeBnFact fs c.nVars c.ss c.fstr i) ∧
    (∀ i, i < c.nFacts → bnFactSlotsWf fs' c.nVars c.maxLimbs c.ss c.fstr i) :=
  have hreg : ∀ i, i < c.nFacts → (i + 1) * c.fstr ≤ fs'.length ∧
      ∀ k, k < c.fstr → fs'.getD (i * c.fstr + k) 0#64 = fs.getD (i * c.fstr + k) 0#64 :=
    fun i hi => by
      have hm := mul_step_le (k := c.fstr) hi
      exact ⟨hlen.symm ▸ Nat.le_trans (Nat.succ_mul i c.fstr ▸ hm) hbnd,
        fun k hk => heq (i * c.fstr + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hm)⟩
  ⟨fun i hi => decodeBnFact_of_eq_region fs fs' c.nVars c.maxLimbs c.ss c.fstr i c.hss c.hfstr
      (hreg i hi).1 (hreg i hi).2 (hwf i hi),
   fun i hi => bnFactSlotsWf_of_eq_region fs fs' c.nVars c.maxLimbs c.ss c.fstr i c.hss c.hfstr
      (hreg i hi).1 (hreg i hi).2 (hwf i hi)⟩
public theorem bnFact_set_kind_div0 (c : DivCfg) (fsV : List (BitVec 64)) (kBv : BitVec 64)
    (hbnd : c.nFacts * c.fstr + c.fstr ≤ fsV.length) :
    let b := c.nFacts * c.fstr; let fs1 := ((fsV.set b kBv).set (b + 1) 0#64).set (b + 2) 0#64
    fs1.length = fsV.length ∧ (∀ k, k < b → fs1.getD k 0#64 = fsV.getD k 0#64) ∧
    (∀ k, b + 3 ≤ k → fs1.getD k 0#64 = fsV.getD k 0#64) ∧
    fs1.getD b 0#64 = kBv ∧ sbnSlotWf fs1 (b + 1) c.maxLimbs := by
  let b := c.nFacts * c.fstr; let fs1 := ((fsV.set b kBv).set (b + 1) 0#64).set (b + 2) 0#64
  have h1ss := div_1ss_bnd c hbnd
  have hb3 : b + 3 ≤ fsV.length :=
    Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (div_ss_ge2 c) 1) b) h1ss
  have hb2lt : b + 2 < fsV.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) b) hb3
  have hb1lt : b + 1 < fsV.length := Nat.lt_of_le_of_lt (Nat.add_le_add_left (d_true rfl) b) hb2lt
  have hblt : b < fsV.length := Nat.lt_of_le_of_lt (Nat.le_add_right b 2) hb2lt
  have h1 : fs1.getD (b + 1) 0#64 = 0#64 := by
    rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.add_lt_add_left (d_true rfl : 1 < 2) b)),
      getD0_set_self _ _ _ ((List.length_set ..).symm ▸ hb1lt)]
  have h2 : fs1.getD (b + 1 + 1) 0#64 = 0#64 :=
    getD0_set_self _ _ _ (((List.length_set ..).trans (List.length_set ..)).symm ▸ hb2lt)
  have h0 : fs1.getD b 0#64 = kBv := by
    rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (d_true rfl : 0 < 2))),
      getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (d_true rfl : 0 < 1))),
      getD0_set_self _ _ _ hblt]
  have hne : ∀ k, k < b ∨ b + 3 ≤ k → fs1.getD k 0#64 = fsV.getD k 0#64 := fun k hk => by
    rcases hk with hl | hr
    · rw [getD0_set_ne _ _ _ _ (div_ne_add_lt hl), getD0_set_ne _ _ _ _ (div_ne_add_lt hl),
        getD0_set_ne _ _ _ _ (Nat.ne_of_lt hl)]
    · rw [getD0_set_ne _ _ _ _
            (div_ne_add_ge (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) b) hr)),
        getD0_set_ne _ _ _ _
            (div_ne_add_ge (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl) b) hr)),
        getD0_set_ne _ _ _ _
            (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (d_true rfl : 0 < 3)) hr))]
  have hlen1 : fs1.length = fsV.length :=
    (List.length_set ..).trans ((List.length_set ..).trans (List.length_set ..))
  have hdivB : b + 1 + 2 + c.maxLimbs ≤ fs1.length := by
    rw [hlen1, Nat.add_assoc (b + 1) 2 c.maxLimbs, Nat.add_comm 2 c.maxLimbs, ← c.hss,
      Nat.add_assoc b 1 c.ss]; exact h1ss
  have hdivWf : sbnSlotWf fs1 (b + 1) c.maxLimbs :=
    ⟨hdivB, Or.inl (by rw [h1]; rfl), by rw [h2]; exact Nat.zero_le _,
     fun _ => by rw [h1]; rfl, fun hp => absurd (h2 ▸ hp) (d_true rfl)⟩
  exact ⟨hlen1, fun k hk => hne k (Or.inl hk), fun k hk => hne k (Or.inr hk), h0, hdivWf⟩
private theorem ceildiv_splice_gen (c : DivCfg) (fs0 fs1 ocSl' : List (BitVec 64))
    (kBv : BitVec 64) (srcId dVal : Nat) (hfs1L : fs1.length = fs0.length)
    (hdbBnd : c.nFacts * c.fstr + c.fstr ≤ fs1.length)
    (hLt1 : ∀ k, k < c.nFacts * c.fstr → fs1.getD k 0#64 = fs0.getD k 0#64)
    (hK1 : fs1.getD (c.nFacts * c.fstr) 0#64 = kBv)
    (hDiv1 : sbnSlotWf fs1 (c.nFacts * c.fstr + 1) c.maxLimbs)
    (hV1 : ∀ u, u < c.nVars → sbnSlotWf fs1 (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fs1 (c.nFacts * c.fstr + 1 + (2 + u) * c.ss))
    (hocL : ocSl'.length = c.ss) (hocWf : sbnSlotWf ocSl' 0 c.maxLimbs) :
    let ocOff := c.nFacts * c.fstr + 1 + c.ss
    let fsE := fs1.take ocOff ++ ocSl' ++ fs1.drop (ocOff + c.ss)
    fsE.length = fs0.length ∧ (∀ k, k < c.nFacts * c.fstr → fsE.getD k 0#64 = fs0.getD k 0#64) ∧
    fsE.getD (c.nFacts * c.fstr) 0#64 = kBv ∧ bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr
      c.nFacts ∧ decodeSbnAt fsE (c.nFacts * c.fstr + 1) = decodeSbnAt fs1 (c.nFacts * c.fstr + 1) ∧
    decodeSbnAt fsE ocOff = decodeSbnAt ocSl' 0 ∧
    (∀ u, u < c.nVars → decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
      Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1 + (2 + u) * c.ss)) := by
  let ocOff := c.nFacts * c.fstr + 1 + c.ss
  have hocBnd : ocOff + c.ss ≤ fs1.length := div_oc_bnd c hdbBnd
  have hdivDisj : c.nFacts * c.fstr + 1 + c.maxLimbs + 2 ≤ ocOff := by
    dsimp only [ocOff]; rw [Nat.add_assoc (c.nFacts * c.fstr + 1) c.maxLimbs 2, ← c.hss]
    exact Nat.le_refl _
  let fsE := fs1.take ocOff ++ ocSl' ++ fs1.drop (ocOff + c.ss)
  have hEC : ∀ u, u < c.nVars → sbnSlotWf fsE (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) := fun u hu => by
    rcases hV1 u hu with ⟨hwu, hdu⟩
    have hdisj : ocOff + c.ss ≤ c.nFacts * c.fstr + 1 + (2 + u) * c.ss := by
      dsimp only [ocOff]; rw [Nat.add_assoc (c.nFacts * c.fstr + 1) c.ss c.ss, ← Nat.two_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right c.ss (Nat.le_add_right 2 u)) _
    exact ⟨sbnSlotWf_splice_disjoint fs1 ocSl' ocOff c.ss _ c.maxLimbs hocBnd hocL
      (Or.inr hdisj) hwu,
      by rw [decodeSbnAt_splice_disjoint fs1 ocSl' ocOff c.ss _ c.maxLimbs hocBnd hocL
        (Or.inr hdisj) hwu]; exact hdu⟩
  have hWfE : bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr c.nFacts := by
    intro k hk
    match k with
    | 0 =>
      simp only [Nat.zero_mul, Nat.add_zero]
      exact sbnSlotWf_splice_disjoint fs1 ocSl' ocOff c.ss _ c.maxLimbs hocBnd hocL
        (Or.inl hdivDisj) hDiv1
    | 1 =>
      simp only [Nat.one_mul]
      exact sbnSlotWf_splice_self fs1 ocSl' ocOff c.maxLimbs c.ss c.hss hocBnd hocL hocWf
    | u + 2 =>
      rw [Nat.add_comm u 2]; exact (hEC u (Nat.lt_of_add_lt_add_right hk)).1
  have hltOc : c.nFacts * c.fstr < ocOff :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ c.ss)
  refine ⟨(list_splice_length fs1 ocSl' ocOff c.ss hocBnd hocL).trans hfs1L,
    fun k hk => by rw [list_splice_getD_lt fs1 ocSl' ocOff c.ss k hocBnd (Nat.lt_trans hk hltOc)]
                   exact hLt1 k hk,
    by rw [list_splice_getD_lt fs1 ocSl' ocOff c.ss _ hocBnd hltOc]; exact hK1,
    hWfE,
    decodeSbnAt_splice_disjoint fs1 ocSl' ocOff c.ss _ c.maxLimbs hocBnd hocL
      (Or.inl hdivDisj) hDiv1,
    decodeSbnAt_splice_self fs1 ocSl' ocOff c.maxLimbs c.ss c.hss hocBnd hocL hocWf,
    fun u hu => (hEC u hu).2⟩
private theorem ceildiv_set_hdr_v (c : DivCfg) (fs0 fsV : List (BitVec 64)) (kBv : BitVec 64)
    (srcId dVal : Nat) (hfsVL : fsV.length = fs0.length)
    (hdbBnd : c.nFacts * c.fstr + c.fstr ≤ fsV.length)
    (hLtV : ∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64)
    (hDoneV : ∀ u, u < c.nVars → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss)) :
    let b := c.nFacts * c.fstr; let fs3 := ((fsV.set b kBv).set (b + 1) 0#64).set (b + 2) 0#64
    fs3.length = fs0.length ∧ (∀ k, k < b → fs3.getD k 0#64 = fs0.getD k 0#64) ∧
    fs3.getD b 0#64 = kBv ∧ sbnSlotWf fs3 (b + 1) c.maxLimbs ∧
    (∀ u, u < c.nVars → sbnSlotWf fs3 (b + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fs3 (b + 1 + (2 + u) * c.ss)) := by
  rcases bnFact_set_kind_div0 c fsV kBv hdbBnd with ⟨h3L, h3Lt, h3Ge, h3K, h3Div⟩
  refine ⟨h3L.trans hfsVL, fun k hk => (h3Lt k hk).trans (hLtV k hk), h3K, h3Div, fun u hu => ?_⟩
  rcases hDoneV u hu with ⟨hw, hd⟩
  have h2le : 2 ≤ (2 + u) * c.ss :=
    Nat.le_trans (div_ss_ge2 c) (Nat.le_mul_of_pos_left c.ss (Nat.add_pos_left (d_true rfl) u))
  have hge3 : ∀ k, c.nFacts * c.fstr + 3 ≤ c.nFacts * c.fstr + 1 + (2 + u) * c.ss + k := fun k => by
    rw [Nat.add_assoc (c.nFacts * c.fstr) 1 _]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left h2le 1) _) (Nat.le_add_right _ k)
  exact ⟨sbnSlotWf_of_eq_range fsV _ _ c.maxLimbs (h3L.symm ▸ hw.1) (fun k _ => h3Ge _ (hge3 k)) hw,
    by rw [decodeSbnAt_of_eq_range fsV _ _ c.maxLimbs (h3L.symm ▸ hw.1)
         (fun k _ => h3Ge _ (hge3 k)) hw]
       exact hd⟩
public theorem bn_trim_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) {buf n : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hn : n.toNat ≤ xs.length) (hm : (array64 buf xs ⋆ R) m)
    (hK : wp Γ Q X (k (BitVec.ofNat 64 (trimLenLoop xs n.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (.var buf, .var n, ()) k) m := by
  apply wp_call_of_spec; apply hTrim; exact ⟨xs, R, hn, hm, hK⟩
public theorem bn_divmod_slots_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) {aPtr bPtr qPtr rPtr an bn : BitVec 64}
    {aSl bSl qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]} (hanPos : 0 < an.toNat) (hbnPos : 0 < bn.toNat)
    (haLen : 2 + an.toNat ≤ aSl.length) (hbLen : 2 + bn.toNat ≤ bSl.length)
    (hqLen : an.toNat ≤ qXs.length) (hrLen : bn.toNat ≤ rXs.length)
    (hbMsb : (bSl.drop 2)[bn.toNat - 1]! ≠ 0#64)
    (hm : (array64 aPtr aSl ⋆ array64 bPtr bSl ⋆ array64 qPtr qXs ⋆ array64 rPtr rXs ⋆ R) m)
    (hK : ∀ (qXs' rXs' : List (BitVec 64)) (m' : Mem 64), qXs'.length = qXs.length →
      rXs'.length = rXs.length → limbsVal (qXs'.take an.toNat) =
        limbsVal ((aSl.drop 2).take an.toNat) / limbsVal ((bSl.drop 2).take bn.toNat) →
      limbsVal (rXs'.take bn.toNat) =
        limbsVal ((aSl.drop 2).take an.toNat) % limbsVal ((bSl.drop 2).take bn.toNat) →
      (array64 aPtr aSl ⋆ array64 bPtr bSl ⋆ array64 qPtr qXs' ⋆ array64 rPtr rXs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
      (.var (aPtr + (2 : BitVec 64) * (8 : BitVec 64)), .var an,
       .var (bPtr + (2 : BitVec 64) * (8 : BitVec 64)), .var bn,
       .var qPtr, .var rPtr, ()) k) m := by
  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  have ha2 : 2 ≤ aSl.length := div_le_of_add_le haLen
  have hb2 : 2 ≤ bSl.length := div_le_of_add_le hbLen
  apply wp_call_of_spec; apply hDivMod
  dsimp only [bnDivModSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨aSl.drop 2, bSl.drop 2, qXs, rXs,
    array64 aPtr (aSl.take 2) ⋆ array64 bPtr (bSl.take 2) ⋆ R,
    hanPos, hbnPos, (List.length_drop ..).symm ▸ div_add_le_sub haLen,
    (List.length_drop ..).symm ▸ div_add_le_sub hbLen, hqLen, hrLen, hbMsb, by
      rw [sbnSlot_split2 aPtr aSl ha2, sbnSlot_split2 bPtr bSl hb2] at hm
      rw [h16]; fperm hm, fun qXs' rXs' m' hq' hr' hqV hrV hm' =>
      hK qXs' rXs' m' hq' hr' hqV hrV
        (by rw [sbnSlot_split2 aPtr aSl ha2, sbnSlot_split2 bPtr bSl hb2]
            rw [h16] at hm'; fperm hm')⟩
public theorem bn_copy_into_slot_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {dstPtr srcPtr ng ln : BitVec 64}
    {body srcXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]} (hdLen : ln.toNat ≤ body.length)
    (hsLen : ln.toNat ≤ srcXs.length)
    (hm : (array64 dstPtr (ng :: ln :: body) ⋆ array64 srcPtr srcXs ⋆ R) m)
    (hK : ∀ m', (array64 dstPtr (ng :: ln :: (srcXs.take ln.toNat ++ body.drop ln.toNat)) ⋆
      array64 srcPtr srcXs ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
      (.var (dstPtr + (2 : BitVec 64) * (8 : BitVec 64)), .var srcPtr, .var ln, ()) k) m := by
  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  apply wp_call_of_spec; apply hCopy
  dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨body, srcXs, array64 dstPtr [ng, ln] ⋆ R, hdLen, hsLen, by
      rw [← sbnSlot_join2 dstPtr ng ln body] at hm; rw [h16]; fperm hm,
    fun m' hm' => hK m' (by
      rw [← sbnSlot_join2 dstPtr ng ln _]; rw [h16] at hm'; fperm hm')⟩
public theorem bn_copy_slot_to_slot_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {dstPtr srcPtr ng ln : BitVec 64}
    {body srcSl : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]} (hdLen : ln.toNat ≤ body.length)
    (hsLen : 2 + ln.toNat ≤ srcSl.length)
    (hm : (array64 dstPtr (ng :: ln :: body) ⋆ array64 srcPtr srcSl ⋆ R) m)
    (hK : ∀ m', (array64 dstPtr (ng :: ln :: ((srcSl.drop 2).take ln.toNat ++ body.drop ln.toNat)) ⋆
      array64 srcPtr srcSl ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
      (.var (dstPtr + (2 : BitVec 64) * (8 : BitVec 64)),
       .var (srcPtr + (2 : BitVec 64) * (8 : BitVec 64)), .var ln, ()) k) m := by
  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  have hs2 : 2 ≤ srcSl.length := div_le_of_add_le hsLen
  refine bn_copy_into_slot_wp hCopy hdLen ((List.length_drop ..).symm ▸ div_add_le_sub hsLen) (by
      rw [sbnSlot_split2 srcPtr srcSl hs2] at hm; rw [h16]; fperm hm :
      (array64 dstPtr (ng :: ln :: body) ⋆ array64 (srcPtr + (2 : BitVec 64) * (8 : BitVec 64))
        (srcSl.drop 2) ⋆ (array64 srcPtr (srcSl.take 2) ⋆ R)) m) fun m' hm' => hK m' (by
    rw [sbnSlot_split2 srcPtr srcSl hs2]; rw [h16] at hm'; fperm hm')

/-! ## 2. `lia_ceildiv_bn` Helpers & `lia_ceildiv_bn_wp` -/

private theorem lia_ceildiv_bn_write_oc_cq {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {ocPtr tmp0 cq cneg o0 : BitVec 64}
    {ocSl t0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {maxLimbs : Nat}
    {exitExpr : Expr Val Cont [i64]}
    (ho0 : o0 = ocPtr + (0 : BitVec 64) * (8 : BitVec 64)) (hmlLe : maxLimbs ≤ 64)
    (hcqLe : cq.toNat ≤ maxLimbs) (hocL : 2 + maxLimbs ≤ ocSl.length) (ht0L : cq.toNat ≤ t0.length)
    (hcneg01 : cneg = 0#64 ∨ cneg = 1#64)
    (htrim : limbLenNat (limbsVal (t0.take cq.toNat)) = cq.toNat)
    (hm : (array64 ocPtr ocSl ⋆ array64 tmp0 t0 ⋆ R) m)
    (hK : ∀ (ocSl' : List (BitVec 64)) (m' : Mem 64), ocSl'.length = ocSl.length →
      sbnSlotWf ocSl' 0 maxLimbs → decodeSbnAt ocSl' 0 = (if (if cq.toNat = 0 then 0#64 else cneg)
        = 0#64 then Int.ofNat (limbsVal (t0.take cq.toNat))
        else -Int.ofNat (limbsVal (t0.take cq.toNat))) →
      (array64 ocPtr ocSl' ⋆ array64 tmp0 t0 ⋆ R) m' → wp Γ Q X exitExpr m') :
    wp Γ Q X (eWriteOcCq ocPtr tmp0 cq cneg o0 exitExpr) m := by
  rw [ho0]; unfold eWriteOcCq
  have hoc2 : 2 ≤ ocSl.length := div_le_of_add_le hocL
  refine wp_join_tup _ _ (fun p m1 => m1 = m ∧ p.1 = if cq = 0#64 then 0#64 else cneg) ?_ ?_
  · rintro ⟨ng, ⟨⟩⟩ m1 ⟨rfl, hng⟩; change ng = _ at hng
    refine div_wp_store_imm 0 (by fperm hm : (array64 ocPtr ocSl ⋆ (array64 tmp0 t0 ⋆ R)) m1)
      (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) hoc2) fun m1 hm1 => ?_
    refine wp_eStore_imm 1 hm1
      ((List.length_set ..).symm ▸ Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) hoc2) fun m2 hm2 => ?_
    change (array64 ocPtr ((ocSl.set 0 ng).set 1 cq) ⋆ (array64 tmp0 t0 ⋆ R)) m2 at hm2
    rw [list_set01_eq ocSl ng cq hoc2] at hm2; clear hm1 hm
    have hmlD : maxLimbs ≤ (ocSl.drop 2).length := (List.length_drop ..).symm ▸ div_add_le_sub hocL
    refine bn_copy_into_slot_wp (dstPtr := ocPtr) (ng := ng) (body := ocSl.drop 2) hCopy
      (Nat.le_trans hcqLe hmlD) ht0L (by fperm hm2) fun m3 hm3 => ?_
    have hng01 : ng = 0#64 ∨ ng = 1#64 := by
      by_cases h : cq = 0#64
      · exact Or.inl (by rw [hng]; simp only [h, ↓reduceIte])
      · rw [hng]; simp only [h, ↓reduceIte]; exact hcneg01
    have hngEq : ng = if cq.toNat = 0 then 0#64 else cneg := by
      rw [hng]; by_cases h : cq = 0#64
      · subst h; rfl
      · have hne : cq.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
        simp only [h, hne, ↓reduceIte]
    rcases sbnSlotWf_of_trimmed_copy ng t0 (ocSl.drop 2) maxLimbs cq.toNat hmlLe hcqLe ht0L hmlD
      hng01 (fun hz => by rw [hngEq]; simp only [hz, ↓reduceIte]) htrim with ⟨hwf, hdec⟩
    rw [bv64_ofNat_toNat cq] at hwf hdec
    have hdec' : decodeSbnAt (ng :: cq :: (t0.take cq.toNat ++ (ocSl.drop 2).drop cq.toNat)) 0 =
        if (if cq.toNat = 0 then 0#64 else cneg) = 0#64 then Int.ofNat (limbsVal (t0.take cq.toNat))
        else -Int.ofNat (limbsVal (t0.take cq.toNat)) := by
      rw [hdec, hngEq]
    exact hK _ m3 (div_len_cons2_app ht0L (Nat.le_trans (Nat.add_le_add_left hcqLe 2) hocL)
      (List.length_drop ..)) hwf hdec' hm3
  · intro Jng hJng
    refine wp_eq_imm_jnz (fun h0 => hJng (0#64, ()) m ⟨rfl, by
        change cq = 0#64 at h0; dsimp only; rw [h0]; rfl⟩)
      (fun hne => hJng (cneg, ()) m ⟨rfl, by
        change cq ≠ 0#64 at hne; dsimp only; simp only [hne, ↓reduceIte]⟩)

private theorem lia_ceildiv_bn_v_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (c : DivCfg)
    {asP osP tmp0 tmp1 dSlot dnBv v : BitVec 64}
    {aSl oSl t0V t1V dXs : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {dVal : Nat} {Jv : Cont [i64]}
    (haSlL : aSl.length = c.ss) (hoSlL : oSl.length = c.ss)
    (ht0VL : t0V.length = c.tstr) (ht1VL : t1V.length = c.tstr) (hdL : dXs.length = c.tstr)
    (_hdnBv : dnBv = dXs.getD 1 0#64) (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal)
    (haSlWf : sbnSlotWf aSl 0 c.maxLimbs)
    (hmSl : (array64 asP aSl ⋆ array64 osP oSl ⋆ array64 tmp0 t0V ⋆
      array64 tmp1 t1V ⋆ array64 dSlot dXs ⋆ R) mV)
    (hFail : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = c.tstr → t1'.length = c.tstr →
      (array64 asP aSl ⋆ array64 osP oSl ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ R) m' → Q (0#64, ()) m')
    (hStep : ∀ (oSl' t0' t1' : List (BitVec 64)) (mJ : Mem 64),
      oSl'.length = c.ss → t0'.length = c.tstr → t1'.length = c.tstr →
      sbnSlotWf oSl' 0 c.maxLimbs →
      decodeSbnAt aSl 0 = Int.ofNat dVal * decodeSbnAt oSl' 0 →
      (array64 asP aSl ⋆ array64 osP oSl' ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ R) mJ → Jv (v + 1#64, ()) mJ) :
    wp Γ Q X
      (eIdx asP 1#64 fun anA => Expr.load i64 (.var anA) fun an =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.let_ (opAdd (.var v) (.imm 1)) fun pv1 => Expr.jump Jv (.var pv1.fst, ()))
        Blocks.nil) fun Jif =>
        Expr.let_ (opCmp .eq (.var an) (.imm 0)) fun pAn0 => Expr.jnz (.var pAn0.fst)
          (eStoreAt osP (.imm 0) (.imm 0) <| eStoreAt osP (.imm 1) (.imm 0) <|
            Expr.jump Jif.fst ())
          (eIdx asP 2#64 fun a2 => eIdx dSlot 2#64 fun d2 =>
          Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
            (.var a2, .var an, .var d2, .var dnBv, .var tmp0, .var tmp1, ()) fun _ =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
            (.var tmp1, .var dnBv, ()) fun rRem => eJnzNe0 rRem.fst <|
          Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
            (.var tmp0, .var an, ()) fun qn => eIdx osP 0#64 fun o0 =>
          Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pNg =>
            Expr.store (t := i64) (.var pNg.fst) (.var o0) <|
            eStoreAt osP (.imm 1) (.var qn.fst) <| eIdx osP 2#64 fun o2 =>
            Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
              (.var o2, .var tmp0, .var qn.fst, ()) fun _ => Expr.jump Jif.fst ()) Blocks.nil)
            fun Jng => Expr.let_ (opCmp .eq (.var qn.fst) (.imm 0)) fun pQn0 =>
            Expr.jnz (.var pQn0.fst) (Expr.jump Jng.fst (.imm 0, ()))
              (eIdx asP 0#64 fun a0 => Expr.load i64 (.var a0) fun aNeg =>
               Expr.jump Jng.fst (.var aNeg, ())))) mV := by
  have ha2 : 2 ≤ aSl.length := haSlL.symm ▸ div_ss_ge2 c
  have ho2 : 2 ≤ oSl.length := hoSlL.symm ▸ div_ss_ge2 c
  refine wp_eIdx_ld 1 (by fperm hmSl : (array64 asP aSl ⋆ _) mV)
    (Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) ha2) ?_
  refine wp_join_unit _ _ (fun mJ => ∃ oSl' t0' t1' : List (BitVec 64),
    oSl'.length = c.ss ∧ t0'.length = c.tstr ∧ t1'.length = c.tstr ∧ sbnSlotWf oSl' 0 c.maxLimbs ∧
    decodeSbnAt aSl 0 = Int.ofNat dVal * decodeSbnAt oSl' 0 ∧
    (array64 asP aSl ⋆ array64 osP oSl' ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
      array64 dSlot dXs ⋆ R) mJ) ?_ ?_
  · rintro mJ ⟨oSl', t0', t1', ho'L, ht0', ht1', ho'Wf, hdec', hmJ⟩
    exact hStep oSl' t0' t1' mJ ho'L ht0' ht1' ho'Wf hdec' hmJ
  · intro Jif hJif
    refine wp_eq_imm_jnz (fun han0Bv => ?_) (fun hanNe => ?_)
    · have han0 : (aSl.getD 1 0#64).toNat = 0 := by rw [han0Bv]; rfl
      refine wp_eStore_imm 0 (by fperm hmSl : (array64 osP oSl ⋆ _) mV)
        (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) ho2) fun m1 hm1 => ?_
      refine wp_eStore_imm 1 hm1
        ((List.length_set ..).symm ▸ Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) ho2) fun m2 hm2 => ?_
      change (array64 osP ((oSl.set 0 0#64).set 1 0#64) ⋆ _) m2 at hm2
      rcases sbnSlotWf_zero_write oSl c.maxLimbs
        (hoSlL.symm ▸ c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.le_refl _) with ⟨hoWf, hoDec⟩
      exact hJif m2 ⟨(oSl.set 0 0#64).set 1 0#64, t0V, t1V,
        (List.length_set ..).trans ((List.length_set ..).trans hoSlL), ht0VL, ht1VL, hoWf,
        by rw [sbnSlot_zero_dec aSl c.maxLimbs haSlWf han0, hoDec, Int.mul_zero],
        by clear hm1 hmSl; fperm hm2⟩
    · have hanPos : 0 < (aSl.getD 1 0#64).toNat := bv64_toNat_pos_of_ne hanNe
      rcases decodeSbnAt_eq_of_wf aSl c.maxLimbs haSlWf with ⟨hneg01, hanLe, _, _, _, haDec⟩
      have haNeg01 : aSl.getD 0 0#64 = 0#64 ∨ aSl.getD 0 0#64 = 1#64 :=
        hneg01.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
      let anBv := aSl.getD 1 0#64; let aMag := limbsVal ((aSl.drop 2).take anBv.toNat)
      have hanMl : anBv.toNat ≤ c.maxLimbs := hanLe
      have hdnTstr : dnBv.toNat ≤ c.tstr := Nat.le_trans hdnLe (div_ml_le_tstr c)
      have hanTstr : anBv.toNat ≤ c.tstr := Nat.le_trans hanMl (div_ml_le_tstr c)
      refine bn_divmod_slots_wp hDivMod (aSl := aSl) (bSl := dXs) (qXs := t0V) (rXs := t1V)
        (R := array64 osP oSl ⋆ R) hanPos hdnPos
        (haSlL.symm ▸ c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left hanMl 2)
        (hdL.symm ▸ Nat.le_trans
          (Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left hdnLe 2) c.hmlTstr)
        (ht0VL.symm ▸ hanTstr) (ht1VL.symm ▸ hdnTstr)
        hdMsb (by fperm hmSl) fun t0' t1' m1 ht0' ht1' hqV hrV hm1 => ?_
      rw [hdVal] at hqV hrV; clear hmSl
      have ht0'L : t0'.length = c.tstr := ht0'.trans ht0VL
      have ht1'L : t1'.length = c.tstr := ht1'.trans ht1VL
      apply bn_trim_wp hTrim (xs := t1')
        (R := array64 asP aSl ⋆ array64 dSlot dXs ⋆ array64 tmp0 t0' ⋆
          array64 osP oSl ⋆ R) (ht1'L.symm ▸ hdnTstr) (by fperm hm1)
      refine wp_ne_imm_jnz (fun _ => hFail t0' t1' m1 ht0'L ht1'L (by fperm hm1))
        (fun hrem0Bv => ?_)
      have hrem0 := mod_eq0_of_trim0 t1' dnBv.toNat aMag dVal (Nat.le_trans hdnLe c.hml64)
        (ht1'L.symm ▸ hdnTstr) hrV hrem0Bv
      apply bn_trim_wp hTrim (xs := t0')
        (R := array64 asP aSl ⋆ array64 dSlot dXs ⋆ array64 tmp1 t1' ⋆
          array64 osP oSl ⋆ R) (ht0'L.symm ▸ hanTstr) (by fperm hm1)
      let qnN := trimLenLoop t0' anBv.toNat
      rcases bn_trim_div_props t0' anBv.toNat aMag dVal (Nat.le_trans hanMl c.hml64)
        (ht0'L.symm ▸ hanTstr) hqV with ⟨hqnLe, hqnBv, hqnTrim, hqTake⟩
      have hqnMl : qnN ≤ c.maxLimbs := Nat.le_trans hqnLe hanMl
      have hqnT0 : qnN ≤ t0'.length := ht0'L.symm ▸ Nat.le_trans hqnMl (div_ml_le_tstr c)
      refine wp_join_tup _ _ (fun p m2 => m2 = m1 ∧
        p.1 = if qnN = 0 then 0#64 else aSl.getD 0 0#64) ?_ ?_
      · rintro ⟨ng, ⟨⟩⟩ m2 ⟨rfl, hng⟩; change ng = _ at hng
        refine div_wp_store_imm 0 (by fperm hm1 : (array64 osP oSl ⋆ _) m2)
          (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) ho2) fun m2 hm2 => ?_
        refine wp_eStore_imm 1 hm2
          ((List.length_set ..).symm ▸ Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) ho2) fun m3 hm3 => ?_
        change (array64 osP ((oSl.set 0 ng).set 1 (BitVec.ofNat 64 qnN)) ⋆ _) m3 at hm3
        rw [list_set01_eq oSl ng _ ho2] at hm3; clear hm2 hm1
        have hmlOD : c.maxLimbs ≤ (oSl.drop 2).length :=
          (List.length_drop ..).symm ▸
            div_add_le_sub (hoSlL.symm ▸ c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.le_refl _)
        refine bn_copy_into_slot_wp (ng := ng) (body := oSl.drop 2) (srcXs := t0')
          (R := array64 asP aSl ⋆ array64 dSlot dXs ⋆ array64 tmp1 t1' ⋆ R) hCopy
          (hqnBv.symm ▸ Nat.le_trans hqnMl hmlOD) (hqnBv.symm ▸ hqnT0)
          (by fperm hm3) fun m4 hm4 => ?_
        rw [hqnBv] at hm4
        have hng01 : ng = 0#64 ∨ ng = 1#64 := by
          by_cases h0 : qnN = 0
          · exact Or.inl (by rw [hng]; simp only [h0, ↓reduceIte])
          · rw [hng]; simp only [h0, ↓reduceIte]; exact haNeg01
        rcases sbnSlotWf_of_trimmed_copy ng t0' (oSl.drop 2) c.maxLimbs qnN c.hml64
          hqnMl hqnT0 hmlOD
          hng01 (fun hz => by rw [hng]; simp only [hz, ↓reduceIte]) (by rw [hqTake]; exact hqnTrim)
          with ⟨ho'Wf, ho'Dec⟩
        rw [hqTake, hng] at ho'Dec
        have haDec' : decodeSbnAt aSl 0 = if aSl.getD 0 0#64 = 0#64 then Int.ofNat aMag
            else -Int.ofNat aMag := by
          rw [haDec]; rcases haNeg01 with h0 | h1
          · simp only [h0, ↓reduceIte]; rfl
          · have h10 : (1#64 : BitVec 64) ≠ 0#64 := d_true rfl
            simp only [h1, h10, ↓reduceIte]; rfl
        refine hJif m4 ⟨_, t0', t1',
          div_len_cons2_app hqnT0
            (c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left hqnMl 2)
            ((List.length_drop ..).trans (congrArg (· - 2) hoSlL)),
          ht0'L, ht1'L, ho'Wf,
          by rw [haDec', hng, ho'Dec]
             exact sbn_exact_div_trimmed (aSl.getD 0 0#64) aMag dVal qnN haNeg01 hqnTrim hrem0,
          (by fperm hm4)⟩
      · intro Jng hJng
        refine wp_eq_imm_jnz (fun hq0Bv => ?_) (fun hqNeBv => ?_)
        · have hq0 := trimLenLoop_eq0_of_bv t0' anBv.toNat (Nat.le_trans hanMl c.hml64) hq0Bv
          exact hJng (0#64, ()) m1 ⟨rfl, by dsimp only [qnN]; simp only [hq0, ↓reduceIte]⟩
        · have hne : qnN ≠ 0 := fun h0 => hqNeBv (by dsimp only [qnN] at h0; rw [h0]; rfl)
          refine wp_eIdx_ld 0 (by fperm hm1 : (array64 asP aSl ⋆ _) m1)
            (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) ha2) ?_
          exact hJng (aSl.getD 0 0#64, ()) m1 ⟨rfl, by simp only [hne, ↓reduceIte]⟩

private theorem lia_ceildiv_bn_v_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (c : DivCfg)
    {facts tmp0 tmp1 dSlot nVarsBv ssBv sbaseBv dbaseBv dnBv : BitVec 64}
    {fs0 t0 t1 dXs : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {srcId dVal : Nat} {exitExpr : Expr Val Cont [i64]}
    (hnvBv : nVarsBv.toNat = c.nVars) (hssBv : ssBv.toNat = c.ss)
    (hsbBv : sbaseBv.toNat = srcId * c.fstr) (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hfsL : fs0.length = c.maxFacts * c.fstr) (ht0L : t0.length = c.tstr)
    (ht1L : t1.length = c.tstr) (hdL : dXs.length = c.tstr)
    (hdnBv : dnBv = dXs.getD 1 0#64) (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal)
    (hsrcWf : bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr srcId)
    (hm0 : (array64 facts fs0 ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆ R) m0)
    (hFail : ∀ (fs' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs0.length → t0'.length = c.tstr → t1'.length = c.tstr →
      (array64 facts fs' ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ R) m' →
      Q (0#64, ()) m')
    (hDone : ∀ (fsV t0V t1V : List (BitVec 64)) (mV : Mem 64),
      fsV.length = fs0.length → t0V.length = c.tstr → t1V.length = c.tstr →
      (array64 facts fsV ⋆ array64 tmp0 t0V ⋆ array64 tmp1 t1V ⋆ array64 dSlot dXs ⋆ R) mV →
      (∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64) →
      (∀ u, u < c.nVars → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
        decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
          Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss)) →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
        Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pLt => Expr.jnz (.var pLt.fst)
          (eSlotV facts sbaseBv ssBv pv.fst fun asPtr =>
          eSlotV facts dbaseBv ssBv pv.fst fun osPtr =>
          eIdx asPtr 1#64 fun anA => Expr.load i64 (.var anA) fun an =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 => Expr.jump Jv.fst (.var pv1.fst, ()))
            Blocks.nil) fun Jif =>
            Expr.let_ (opCmp .eq (.var an) (.imm 0)) fun pAn0 => Expr.jnz (.var pAn0.fst)
              (eStoreAt osPtr (.imm 0) (.imm 0) <| eStoreAt osPtr (.imm 1) (.imm 0) <|
                Expr.jump Jif.fst ())
              (eIdx asPtr 2#64 fun a2 => eIdx dSlot 2#64 fun d2 =>
              Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                (.var a2, .var an, .var d2, .var dnBv, .var tmp0, .var tmp1, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp1, .var dnBv, ()) fun rRem => eJnzNe0 rRem.fst <|
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp0, .var an, ()) fun qn => eIdx osPtr 0#64 fun o0 =>
              Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pNg =>
                Expr.store (t := i64) (.var pNg.fst) (.var o0) <|
                eStoreAt osPtr (.imm 1) (.var qn.fst) <| eIdx osPtr 2#64 fun o2 =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (.var o2, .var tmp0, .var qn.fst, ()) fun _ => Expr.jump Jif.fst ()) Blocks.nil)
                fun Jng => Expr.let_ (opCmp .eq (.var qn.fst) (.imm 0)) fun pQn0 =>
                Expr.jnz (.var pQn0.fst) (Expr.jump Jng.fst (.imm 0, ()))
                  (eIdx asPtr 0#64 fun a0 => Expr.load i64 (.var a0) fun aNeg =>
                   Expr.jump Jng.fst (.var aNeg, ()))))
          exitExpr) Blocks.nil) fun Jv => Expr.jump Jv.fst (.imm 0, ())) m0 := by
  have hsBnd := mul_step_le (k := c.fstr) hsrcLt
  have hdBnd : c.nFacts * c.fstr + c.fstr ≤ fs0.length :=
    hfsL.symm ▸ mul_step_le (k := c.fstr) hnfLt
  have hnfFsL : c.nFacts * c.fstr ≤ fs0.length := div_le_of_add_le hdBnd
  have hsb40 : srcId * c.fstr < 2 ^ 40 := div_mul_le_of_lt (Nat.lt_trans hsrcLt hnfLt) c.hmfFstr
  have hdb40 : c.nFacts * c.fstr < 2 ^ 40 := div_mul_le_of_lt hnfLt c.hmfFstr
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun p mV =>
    ∃ fsV t0V t1V : List (BitVec 64), p.1.toNat ≤ c.nVars ∧ fsV.length = fs0.length ∧
      t0V.length = c.tstr ∧ t1V.length = c.tstr ∧
      (array64 facts fsV ⋆ array64 tmp0 t0V ⋆ array64 tmp1 t1V ⋆ array64 dSlot dXs ⋆ R) mV ∧
      (∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64) ∧
      (∀ u, u < p.1.toNat → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
        decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
          Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss))
  refine wp_loop_tup _ _ Inv (fun p => c.nVars - p.1.toNat) ?_ ?_
  · rintro ⟨v, ⟨⟩⟩ mV ⟨fsV, t0V, t1V, hvLe, hfsVL, ht0VL, ht1VL, hmV, hLtV, hDoneV⟩; intro Jv hJv
    refine wp_ult_jnz (fun hvLt' => ?_) (fun hvGe =>
      hDone fsV t0V t1V mV hfsVL ht0VL ht1VL hmV hLtV (fun u hu =>
        hDoneV u (Nat.lt_of_lt_of_le hu (hnvBv ▸ hvGe))))
    have hvLt : v.toNat < c.nVars := by dsimp only at hvLt'; rwa [hnvBv] at hvLt'
    let aOff := srcId * c.fstr + 1 + (2 + v.toNat) * c.ss
    let oOff := c.nFacts * c.fstr + 1 + (2 + v.toNat) * c.ss
    have haOffLe : aOff + c.ss ≤ c.nFacts * c.fstr := div_slot_off_bnd c hsBnd hvLt
    have hoOffBnd : oOff + c.ss ≤ fsV.length := div_slot_off_bnd c (hfsVL.symm ▸ hdBnd) hvLt
    have haLtO : aOff + c.ss ≤ oOff :=
      Nat.le_trans haOffLe (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
    let asPtr := facts + sbaseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
    let osPtr := facts + dbaseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
    let aSl := (fsV.drop aOff).take c.ss; let oSl := (fsV.drop oOff).take c.ss
    rcases bn_slot_of_lt_dst fs0 fsV aOff c.maxLimbs c.ss (c.nFacts * c.fstr) c.hss haOffLe
      (hfsVL.symm ▸ hnfFsL) hLtV
      (hsrcWf (2 + v.toNat) (Nat.add_comm 2 v.toNat ▸ Nat.add_lt_add_right hvLt 2)) with
      ⟨haSlL, haSlWf, haSlDec⟩
    have hoSlL : oSl.length = c.ss := div_take_drop_len hoOffBnd
    have hv4096 : v.toNat ≤ 4096 := Nat.le_trans hvLe c.hnv
    obtain ⟨Gf, hOut, hIn⟩ := bn_slice2_ex facts asPtr osPtr fsV aOff oOff c.ss haLtO hoOffBnd
      (addr_slot_v facts sbaseBv ssBv v _ c.ss hsbBv hssBv hsb40 c.hssLe hv4096)
      (addr_slot_v facts dbaseBv ssBv v _ c.ss hdbBv hssBv hdb40 c.hssLe hv4096)
    have hmSl : (array64 asPtr aSl ⋆ array64 osPtr oSl ⋆ array64 tmp0 t0V ⋆
        array64 tmp1 t1V ⋆ array64 dSlot dXs ⋆ Gf ⋆ R) mV := by
      rw [hOut] at hmV; fperm hmV
    clear hmV
    apply wp_eSlotV; apply wp_eSlotV
    refine lia_ceildiv_bn_v_step hTrim hCopy hDivMod c
      (asP := asPtr) (osP := osPtr) (R := Gf ⋆ R) (v := v) (Jv := Jv.fst)
      haSlL hoSlL ht0VL ht1VL hdL hdnBv hdnPos hdnLe hdMsb hdVal haSlWf (by fperm hmSl)
      (fun t0' t1' m' ht0' ht1' hm' => hFail fsV t0' t1' m' hfsVL ht0' ht1'
        (by rw [hOut]; fperm hm'))
      (fun oSl' t0' t1' mJ ho'L ht0' ht1' ho'Wf hdec' hmJ => ?_)
    let fs' := fsV.take oOff ++ oSl' ++ fsV.drop (oOff + c.ss)
    have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
      bv64_add1_toNat v (Nat.lt_of_le_of_lt (Nat.add_le_add_right hv4096 1) (d_true rfl))
    have hnfLtO : c.nFacts * c.fstr < oOff :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
    refine hJv (v + 1#64, ()) mJ ⟨fs', t0', t1', hv1.symm ▸ hvLt,
      (list_splice_length fsV oSl' oOff c.ss hoOffBnd ho'L).trans hfsVL, ht0', ht1',
      by dsimp only [fs']; rw [← hIn oSl' ho'L]; fperm hmJ, fun k hk => by
        rw [list_splice_getD_lt fsV oSl' oOff c.ss k hoOffBnd (Nat.lt_trans hk hnfLtO)]
        exact hLtV k hk,
      fun u hu => ?_⟩ (Nat.sub_lt_sub_left hvLt (hv1.symm ▸ Nat.lt_succ_self _))
    have hu' : u < v.toNat + 1 := hv1 ▸ hu
    by_cases heq : u = v.toNat
    · subst heq
      exact ⟨sbnSlotWf_splice_self fsV oSl' oOff c.maxLimbs c.ss c.hss hoOffBnd ho'L ho'Wf,
        by rw [decodeSbnAt_splice_self fsV oSl' oOff c.maxLimbs c.ss c.hss hoOffBnd ho'L ho'Wf,
          ← haSlDec]; exact hdec'⟩
    · have huLt : u < v.toNat := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu') heq
      rcases hDoneV u huLt with ⟨hwu, hdu⟩
      have hdisj : c.nFacts * c.fstr + 1 + (2 + u) * c.ss + c.maxLimbs + 2 ≤ oOff := by
        dsimp only [oOff]
        rw [Nat.add_assoc (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs 2, ← c.hss,
          Nat.add_assoc (c.nFacts * c.fstr + 1) ((2 + u) * c.ss) c.ss]
        exact Nat.add_le_add_left (mul_step_le (k := c.ss) (Nat.add_lt_add_left huLt 2)) _
      exact ⟨sbnSlotWf_splice_disjoint fsV oSl' oOff c.ss _ c.maxLimbs hoOffBnd ho'L (Or.inl hdisj)
          hwu,
        by rw [decodeSbnAt_splice_disjoint fsV oSl' oOff c.ss _ c.maxLimbs hoOffBnd ho'L
            (Or.inl hdisj) hwu]; exact hdu⟩
  · intro Jv hJv
    exact hJv (0#64, ()) m0 ⟨fs0, t0, t1, Nat.zero_le _, rfl, ht0L, ht1L, hm0,
      fun _ _ => rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩

private theorem lia_ceildiv_bn_kind2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (c : DivCfg)
    {facts tmp tmp1 dSlot tsBv ocPtr sbaseBv dbaseBv dnBv cneg cq cr : BitVec 64}
    {fs0 fsV t0 t1 dXs t3 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {srcId cMag dVal : Nat} {exitExpr : Expr Val Cont [i64]}
    (hsbBv : sbaseBv.toNat = srcId * c.fstr) (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hocPtr : ocPtr = facts + BitVec.ofNat 64 (8 * (c.nFacts * c.fstr + 1 + c.ss)))
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hfs0L : fs0.length = c.maxFacts * c.fstr) (hfsVL : fsV.length = fs0.length)
    (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr) (hdL : dXs.length = c.tstr)
    (ht3L : t3.length = c.tstr) (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal)
    (hcqLe : cq.toNat ≤ c.maxLimbs) (hcneg01 : cneg = 0#64 ∨ cneg = 1#64)
    (ht0Val : limbsVal (t0.take cq.toNat) = cMag / dVal)
    (hqTrim : limbLenNat (cMag / dVal) = cq.toNat) (hcrIff : cr = 0#64 ↔ cMag % dVal = 0)
    (hLtV : ∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64)
    (hsrcWf : bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr srcId)
    (hV1 : ∀ u, u < c.nVars → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss))
    (hm0 : (array64 facts fsV ⋆ array64 tmp t0 ⋆ array64 tmp1 t1 ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R) m0)
    (hFail : ∀ (fs' t0' t1' t3' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs0.length → t0'.length = c.tstr → t1'.length = c.tstr → t3'.length = c.tstr →
      (array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3' ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ (fsE t0E t1E t3E : List (BitVec 64)) (mE : Mem 64),
      fsE.length = fs0.length → t0E.length = c.tstr → t1E.length = c.tstr → t3E.length = c.tstr →
      (array64 facts fsE ⋆ array64 tmp t0E ⋆ array64 tmp1 t1E ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3E ⋆ R) mE →
      (∀ k, k < c.nFacts * c.fstr → fsE.getD k 0#64 = fs0.getD k 0#64) →
      fsE.getD (c.nFacts * c.fstr) 0#64 = 2#64 →
      bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr c.nFacts →
      0 < decodeSbnAt fsE (c.nFacts * c.fstr + 1) →
      decodeSbnAt fs0 (srcId * c.fstr + 1) =
        Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1) →
      (if cneg = 0#64 then Int.ofNat cMag else -Int.ofNat cMag) =
        Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1 + c.ss) →
      (∀ u, u < c.nVars → decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1 + (2 + u) * c.ss)) →
      wp Γ Q X exitExpr mE) :
    wp Γ Q X
      (eJnzNe0 cr <| eSlotD facts sbaseBv fun sdiv =>
       eIdx sdiv 1#64 fun sdnA => Expr.load i64 (.var sdnA) fun sdn =>
       eIdx sdiv 0#64 fun sd0A => Expr.load i64 (.var sd0A) fun sd0 =>
       Expr.let_ (opCmp .ne (.var sd0) (.imm 0)) fun pSd0 => Expr.jnz (.var pSd0.fst) eDivRet0
       (eJnz0 sdn <| eIdx sdiv 2#64 fun sd2 => eIdx dSlot 2#64 fun d2 =>
        eTmp3 tmp tsBv fun tmp3 =>
        Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
          (.var sd2, .var sdn, .var d2, .var dnBv, .var tmp1, .var tmp3, ()) fun _ =>
        eTmp3 tmp tsBv fun tmp3' =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (.var tmp3', .var dnBv, ()) fun rRem =>
        eJnzNe0 rRem.fst <|
        Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (.var tmp1, .var sdn, ()) fun ndn =>
        eJnz0 ndn.fst <| eStoreAt facts (.var dbaseBv) (.imm 2) <|
        eSlotD facts dbaseBv fun odiv => eStoreAt odiv (.imm 0) (.imm 0) <|
        eStoreAt odiv (.imm 1) (.var ndn.fst) <|
        eIdx odiv 2#64 fun od2 => Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (.var od2, .var tmp1, .var ndn.fst, ()) fun _ =>
        eIdx ocPtr 0#64 fun o0 => eWriteOcCq ocPtr tmp cq cneg o0 exitExpr)) m0 := by
  let tmp3P := tmp + (3#64 * tsBv) * 8#64
  have hsBnd := mul_step_le (k := c.fstr) hsrcLt
  have hdBnd : c.nFacts * c.fstr + c.fstr ≤ fsV.length :=
    hfsVL.symm ▸ hfs0L.symm ▸ mul_step_le (k := c.fstr) hnfLt
  have hnfFsL : c.nFacts * c.fstr ≤ fsV.length := div_le_of_add_le hdBnd
  have hsb40 : srcId * c.fstr < 2 ^ 40 := div_mul_le_of_lt (Nat.lt_trans hsrcLt hnfLt) c.hmfFstr
  let sdOff := srcId * c.fstr + 1; let sdivPtr := facts + sbaseBv * 8#64 + 1#64 * 8#64
  let sdSl := (fsV.drop sdOff).take c.ss
  have hsdOffLe : sdOff + c.ss ≤ c.nFacts * c.fstr := div_d_bnd c hsBnd
  rcases bn_slot_of_lt_dst fs0 fsV sdOff c.maxLimbs c.ss (c.nFacts * c.fstr) c.hss hsdOffLe hnfFsL
    hLtV (by rw [show sdOff = srcId * c.fstr + 1 + 0 * c.ss by rw [Nat.zero_mul, Nat.add_zero]]
             exact hsrcWf 0 (Nat.add_pos_right c.nVars (d_true rfl))) with ⟨hsdL, hsdWf, hsdDec⟩
  obtain ⟨Gsd, hSdOut, _⟩ := bn_slice1_ex facts sdivPtr fsV sdOff c.ss
    (Nat.le_trans hsdOffLe hnfFsL) (addr_slot_d facts sbaseBv _ hsbBv hsb40)
  have hmSd : (array64 sdivPtr sdSl ⋆ array64 tmp t0 ⋆ array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3 ⋆ Gsd ⋆ R) m0 := by rw [hSdOut] at hm0; fperm hm0
  have fail0 : Q (0#64, ()) m0 := hFail fsV t0 t1 t3 m0 hfsVL ht0L ht1L ht3L hm0
  have hsd2 : 2 ≤ sdSl.length := hsdL.symm ▸ div_ss_ge2 c
  clear hm0
  dsimp only [sdivPtr] at hmSd hSdOut
  refine wp_ne_imm_jnz (fun _ => fail0) (fun hcrZ => ?_)
  have hcr0 : cMag % dVal = 0 := hcrIff.mp hcrZ
  apply wp_eSlotD
  generalize facts + sbaseBv * 8#64 + 1#64 * 8#64 = sdP at hmSd hSdOut ⊢
  have hmSd0 : (array64 sdP sdSl ⋆ (array64 tmp t0 ⋆ array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3 ⋆ Gsd ⋆ R)) m0 := by fperm hmSd
  refine wp_eIdx_ld 1 hmSd0 (Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) hsd2) ?_
  refine wp_eIdx_ld 0 hmSd0 (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) hsd2) ?_
  refine wp_ne_imm_jnz (fun _ => fail0) (fun hsdNeg0 => ?_)
  refine wp_eq_imm_jnz (fun _ => fail0) (fun hsd1Ne => ?_)
  have hsdnPos : 0 < (sdSl.getD 1 0#64).toNat := bv64_toNat_pos_of_ne hsd1Ne
  rcases decodeSbnAt_eq_of_wf sdSl c.maxLimbs hsdWf with ⟨_, hsdnLe, _, _, _, hsdDec0⟩
  let sdnBv := sdSl.getD 1 0#64; let sdMag := limbsVal ((sdSl.drop 2).take sdnBv.toNat)
  have hsdnMl : sdnBv.toNat ≤ c.maxLimbs := hsdnLe
  have hdnTstr : dnBv.toNat ≤ c.tstr := Nat.le_trans hdnLe (div_ml_le_tstr c)
  have hsdnTstr : sdnBv.toNat ≤ c.tstr := Nat.le_trans hsdnMl (div_ml_le_tstr c)
  have hsdVal : decodeSbnAt fs0 sdOff = Int.ofNat sdMag := by
    rw [← hsdDec, hsdDec0]
    have h0n : (sdSl.getD 0 0#64).toNat = 0 := by rw [hsdNeg0]; rfl
    simp only [h0n, ↓reduceIte]; rfl
  refine bn_divmod_slots_wp hDivMod (aSl := sdSl) (bSl := dXs) (qXs := t1) (rXs := t3)
    (R := array64 tmp t0 ⋆ Gsd ⋆ R) hsdnPos hdnPos
    (hsdL.symm ▸ c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left hsdnMl 2)
    (hdL.symm ▸ Nat.le_trans (Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left hdnLe 2) c.hmlTstr)
    (ht1L.symm ▸ hsdnTstr) (ht3L.symm ▸ hdnTstr)
    hdMsb (by fperm hmSd) fun t1' t3' m1 ht1' ht3' hqV hrV hm1 => ?_
  rw [hdVal] at hqV hrV
  have ht1'L : t1'.length = c.tstr := ht1'.trans ht1L
  have ht3'L : t3'.length = c.tstr := ht3'.trans ht3L
  have hRest1 : (array64 facts fsV ⋆ array64 tmp t0 ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3' ⋆ R) m1 := by rw [hSdOut]; fperm hm1
  clear hmSd hm1
  apply bn_trim_wp hTrim (xs := t3') (R := array64 facts fsV ⋆ array64 tmp t0 ⋆ array64 tmp1 t1' ⋆
      array64 dSlot dXs ⋆ R) (ht3'L.symm ▸ hdnTstr) (by fperm hRest1)
  refine wp_ne_imm_jnz (fun _ => hFail fsV t0 t1' t3' m1 hfsVL ht0L ht1'L ht3'L hRest1)
    (fun hsdRem0Bv => ?_)
  have hsdRem0 := mod_eq0_of_trim0 t3' dnBv.toNat sdMag dVal (Nat.le_trans hdnLe c.hml64)
    (ht3'L.symm ▸ hdnTstr) hrV hsdRem0Bv
  apply bn_trim_wp hTrim (xs := t1') (R := array64 facts fsV ⋆ array64 tmp t0 ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3' ⋆ R) (ht1'L.symm ▸ hsdnTstr) (by fperm hRest1)
  let ndnN := trimLenLoop t1' sdnBv.toNat
  rcases bn_trim_div_props t1' sdnBv.toNat sdMag dVal (Nat.le_trans hsdnMl c.hml64)
    (ht1'L.symm ▸ hsdnTstr) hqV with ⟨hndnLe, hndnBv, hndnTrim, hndnTake⟩
  have hndnMl : ndnN ≤ c.maxLimbs := Nat.le_trans hndnLe hsdnMl
  have hndnT1 : ndnN ≤ t1'.length := ht1'L.symm ▸ Nat.le_trans hndnMl (div_ml_le_tstr c)
  have h1ssBnd : c.nFacts * c.fstr + (1 + c.ss) ≤ fsV.length := div_1ss_bnd c hdBnd
  let pDst := facts + dbaseBv * 8#64; let hdrSl := (fsV.drop (c.nFacts * c.fstr)).take (1 + c.ss)
  have hhdrL : hdrSl.length = 1 + c.ss := div_take_drop_len h1ssBnd
  obtain ⟨Ghdr, hHdrOut, hHdrIn⟩ := bn_slice1_ex facts pDst fsV (c.nFacts * c.fstr) (1 + c.ss)
    h1ssBnd (Common.addr_mul8 facts dbaseBv (c.nFacts * c.fstr) hdbBv)
  have hmHdr : (array64 pDst hdrSl ⋆ array64 tmp t0 ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3' ⋆ Ghdr ⋆ R) m1 := by rw [hHdrOut] at hRest1; fperm hRest1
  clear hRest1
  refine wp_eq_imm_jnz (fun _ => hFail fsV t0 t1' t3' m1 hfsVL ht0L ht1'L ht3'L
      (by rw [hHdrOut]; fperm hmHdr)) (fun hndnNe => ?_)
  have hndnPos : 0 < ndnN :=
    Nat.pos_of_ne_zero fun h0 => hndnNe (by dsimp only [ndnN] at h0; rw [h0]; rfl)
  have hqPos : 0 < sdMag / dVal := limbLenNat_pos_iff.mp (hndnTrim.symm ▸ hndnPos)
  have hhdrGe3 : 3 ≤ hdrSl.length :=
    hhdrL.symm ▸ Nat.add_le_add_left (div_ss_ge2 c) 1
  have hhdr0 : 0 < hdrSl.length := Nat.lt_of_lt_of_le (d_true rfl : 0 < 3) hhdrGe3
  have hhdr1 : 1 < hdrSl.length := Nat.lt_of_lt_of_le (d_true rfl : 1 < 3) hhdrGe3
  have hhdr2 : 2 < hdrSl.length := Nat.lt_of_lt_of_le (d_true rfl : 2 < 3) hhdrGe3
  refine div_wp_store_addr (by fperm hmHdr : (array64 pDst hdrSl ⋆ _) m1)
    (by change pDst = pDst + BitVec.ofNat 64 (8 * 0); simp) hhdr0 fun m2 hm2 => ?_
  apply wp_eSlotD
  refine div_wp_store_addr hm2 (by
      change facts + dbaseBv * 8#64 + 1#64 * 8#64 + 0#64 * 8#64 = pDst + BitVec.ofNat 64 (8 * 1)
      dsimp only [pDst]; simp) ((List.length_set ..).symm ▸ hhdr1) fun m3 hm3 => ?_
  refine div_wp_store_addr hm3 (by
      change facts + dbaseBv * 8#64 + 1#64 * 8#64 + 1#64 * 8#64 = pDst + BitVec.ofNat 64 (8 * 2)
      dsimp only [pDst]; rw [BitVec.add_assoc]; rfl)
    (((List.length_set ..).trans (List.length_set ..)).symm ▸ hhdr2) fun m4 hm4 => ?_
  change (array64 pDst (((hdrSl.set 0 2#64).set 1 0#64).set 2 (BitVec.ofNat 64 ndnN)) ⋆ _) m4 at hm4
  rw [list_set012_eq hdrSl 2#64 0#64 (BitVec.ofNat 64 ndnN) hhdrGe3] at hm4
  have hsplit3 : ∀ bs : List (BitVec 64), array64 pDst (2#64 :: 0#64 :: BitVec.ofNat 64 ndnN :: bs)
      = (array64 pDst [2#64, 0#64, BitVec.ofNat 64 ndnN] ⋆ array64 (pDst + 24#64) bs) := fun bs =>
    by simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] using
        array64_append pDst [2#64, 0#64, BitVec.ofNat 64 ndnN] bs
  have h24 : facts + dbaseBv * 8#64 + 1#64 * 8#64 + 2#64 * (8 : BitVec 64) = pDst + 24#64 := by
    dsimp only [pDst]; rw [BitVec.add_assoc]; rfl
  have hhdrDropL : (hdrSl.drop 3).length = c.maxLimbs := by
    rw [List.length_drop, hhdrL, c.hss, Nat.add_comm c.maxLimbs 2, ← Nat.add_assoc,
      Nat.add_sub_cancel_left]
  apply wp_call_of_spec; apply hCopy
  dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨hdrSl.drop 3, t1', array64 pDst [2#64, 0#64, BitVec.ofNat 64 ndnN] ⋆ array64 tmp t0 ⋆
      array64 dSlot dXs ⋆ array64 tmp3P t3' ⋆ Ghdr ⋆ R,
    hhdrDropL.symm ▸ hndnBv.symm ▸ hndnMl, hndnBv.symm ▸ hndnT1,
    by rw [hsplit3] at hm4; dsimp only [lift2, Arg.val]; rw [h24]; clear hmHdr hm2 hm3; fperm hm4,
    fun m5 hm5 => ?_⟩
  clear hmHdr hm2 hm3 hm4; dsimp only [lift2, Arg.val] at hm5; rw [hndnBv, h24] at hm5
  let body' := t1'.take ndnN ++ (hdrSl.drop 3).drop ndnN
  let odiv' := 0#64 :: BitVec.ofNat 64 ndnN :: body'
  have hodivL : odiv'.length = c.ss :=
    div_len_cons2_app hndnT1 (c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left hndnMl 2)
      (hhdrDropL.trans (by rw [c.hss, Nat.add_sub_cancel]))
  let fs1 := fsV.take (c.nFacts * c.fstr) ++ (2#64 :: odiv') ++
    fsV.drop (c.nFacts * c.fstr + (1 + c.ss))
  rcases sbnSlotWf_of_trimmed_copy 0#64 t1' (hdrSl.drop 3) c.maxLimbs ndnN c.hml64 hndnMl hndnT1
    (hhdrDropL.symm ▸ Nat.le_refl _) (Or.inl rfl) (fun _ => rfl) (by rw [hndnTake]; exact hndnTrim)
    with ⟨hodivWf, hodivDec⟩
  rw [hndnTake] at hodivDec; simp only [↓reduceIte] at hodivDec
  rcases sbnSlotWf_splice_cons fsV odiv' 2#64 (c.nFacts * c.fstr) c.maxLimbs c.ss c.hss h1ssBnd
    hodivL hodivWf with ⟨hfs1L0, hfs1K, hfs1DivWf, hfs1DivDec⟩
  have hfs1L : fs1.length = fsV.length := hfs1L0
  rw [hodivDec] at hfs1DivDec
  have hfs1Lt : ∀ k, k < c.nFacts * c.fstr → fs1.getD k 0#64 = fs0.getD k 0#64 := fun k hk => by
    rw [list_splice_getD_lt fsV (2#64 :: odiv') _ (1 + c.ss) k h1ssBnd hk]; exact hLtV k hk
  have hconsL : (2#64 :: odiv').length = 1 + c.ss := by
    rw [List.length_cons, hodivL, Nat.add_comm]
  have hfs1V : ∀ u, u < c.nVars → sbnSlotWf fs1 (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs
      ∧ decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fs1 (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) := fun u hu => by
    rcases hV1 u hu with ⟨hwu, hdu⟩
    have hdisj : c.nFacts * c.fstr + (1 + c.ss) ≤ c.nFacts * c.fstr + 1 + (2 + u) * c.ss := by
      rw [Nat.add_assoc (c.nFacts * c.fstr) 1 _]
      exact Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.le_mul_of_pos_left c.ss (Nat.add_pos_left (d_true rfl) u)) 1) _
    exact ⟨sbnSlotWf_splice_disjoint fsV (2#64 :: odiv') _ (1 + c.ss) _ c.maxLimbs h1ssBnd hconsL
        (Or.inr hdisj) hwu,
      by rw [decodeSbnAt_splice_disjoint fsV (2#64 :: odiv') _ (1 + c.ss) _ c.maxLimbs
           h1ssBnd hconsL (Or.inr hdisj) hwu]; exact hdu⟩
  let ocOff := c.nFacts * c.fstr + 1 + c.ss; let ocSl := (fs1.drop ocOff).take c.ss
  have hocBnd : ocOff + c.ss ≤ fs1.length := div_oc_bnd c (hfs1L.symm ▸ hdBnd)
  have hocSlL : ocSl.length = c.ss := div_take_drop_len hocBnd
  obtain ⟨Goc, hOcOut, hOcIn⟩ := bn_slice1_ex facts ocPtr fs1 ocOff c.ss hocBnd hocPtr
  have hmOc : (array64 ocPtr ocSl ⋆ array64 tmp t0 ⋆ (array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3' ⋆ Goc ⋆ R)) m5 := by
    have h : (array64 facts fs1 ⋆ array64 tmp t0 ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
        array64 tmp3P t3' ⋆ R) m5 := by
      dsimp only [fs1]; rw [← hHdrIn (2#64 :: odiv') hconsL, hsplit3 body']
      fperm hm5
    rw [hOcOut] at h; clear hm5; fperm h
  clear hm5
  refine lia_ceildiv_bn_write_oc_cq hCopy rfl c.hml64 hcqLe
    (hocSlL.symm ▸ c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.le_refl _)
    (ht0L.symm ▸ Nat.le_trans hcqLe (div_ml_le_tstr c))
    hcneg01 (by rw [ht0Val]; exact hqTrim) hmOc fun ocSl' m6 ho'L ho'Wf ho'Dec hm6 => ?_
  have ho'L' : ocSl'.length = c.ss := ho'L.trans hocSlL
  let fsE := fs1.take ocOff ++ ocSl' ++ fs1.drop (ocOff + c.ss)
  rcases ceildiv_splice_gen c fs0 fs1 ocSl' 2#64 srcId dVal (hfs1L.trans hfsVL)
    (hfs1L.symm ▸ hdBnd) hfs1Lt hfs1K hfs1DivWf hfs1V ho'L' ho'Wf with
    ⟨hEL, hELt, hEK, hEWf, hEDiv, hEOc, hEV⟩
  rw [hfs1DivDec] at hEDiv; rw [ho'Dec, ht0Val] at hEOc
  refine hDone fsE t0 t1' t3' m6 hEL ht0L ht1'L ht3'L
    (by dsimp only [fsE]; rw [← hOcIn ocSl' ho'L']; fperm hm6) hELt hEK hEWf
    (by rw [hEDiv]; exact Int.ofNat_lt.mpr hqPos) ?_ ?_ hEV
  · rw [hsdVal, hEDiv]
    have hdm : dVal * (sdMag / dVal) = sdMag := by
      have h := Nat.div_add_mod sdMag dVal; rw [hsdRem0, Nat.add_zero] at h; exact h
    change (sdMag : Int) = (dVal : Int) * ((sdMag / dVal : Nat) : Int); rw [← Int.natCast_mul, hdm]
  · rw [hEOc]; exact sbn_exact_div_trimmed cneg cMag dVal cq.toNat hcneg01 hqTrim hcr0

private theorem lia_ceildiv_bn_const_div {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (c : DivCfg)
    {facts tmp tmp1P dSlot ssBv sbaseBv dbaseBv dnBv : BitVec 64}
    {fs0 fsV t0V t1V dXs : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {srcId dVal : Nat}
    {exitExpr : Tup Val [i64] → BitVec 64 → Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hssBv : ssBv.toNat = c.ss) (hsbBv : sbaseBv.toNat = srcId * c.fstr)
    (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hfs0L : fs0.length = c.maxFacts * c.fstr) (hfsVL : fsV.length = fs0.length)
    (ht0VL : t0V.length = c.tstr) (ht1VL : t1V.length = c.tstr) (hdL : dXs.length = c.tstr)
    (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal)
    (hLtV : ∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64)
    (hsrcWf : bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr srcId)
    (hmV : (array64 facts fsV ⋆ array64 tmp t0V ⋆ array64 tmp1P t1V ⋆ array64 dSlot dXs ⋆ R) mV)
    (hDone : ∀ (ocP cnegBv cq cr : BitVec 64) (t0C t1C : List (BitVec 64)) (mC : Mem 64)
      (cMag : Nat),
      ocP = facts + BitVec.ofNat 64 (8 * (c.nFacts * c.fstr + 1 + c.ss)) →
      (cnegBv = 0#64 ∨ cnegBv = 1#64) →
      decodeSbnAt fs0 (srcId * c.fstr + 1 + c.ss) =
        (if cnegBv = 0#64 then Int.ofNat cMag else -Int.ofNat cMag) →
      t0C.length = c.tstr → t1C.length = c.tstr → cq.toNat ≤ c.maxLimbs →
      limbsVal (t0C.take cq.toNat) = cMag / dVal → limbLenNat (cMag / dVal) = cq.toNat →
      (cr = 0#64 ↔ cMag % dVal = 0) →
      (array64 facts fsV ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆ array64 dSlot dXs ⋆ R) mC →
      wp Γ Q X (exitExpr (ocP, ()) cnegBv (cq, cr, ())) mC) :
    wp Γ Q X
      (eSlotC facts sbaseBv ssBv fun cs =>
       eSlotD facts dbaseBv fun p4 =>
       Expr.let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
       Expr.let_ (opAdd (.var p4) (.var p5.fst)) fun oc =>
       eIdx cs 0#64 fun c0A => Expr.load i64 (.var c0A) fun cneg =>
       eIdx cs 1#64 fun c1A => Expr.load i64 (.var c1A) fun cn =>
       Expr.group (sig := [[i64, i64]])
         (fun _ => Blocks.cons (fun pCqCr => exitExpr oc cneg pCqCr) Blocks.nil)
         fun Jcn =>
           Expr.let_ (opCmp .ugt (.var cn) (.imm 0)) fun pGt =>
           Expr.jnz (.var pGt.fst)
             (eIdx cs 2#64 fun c2 => eIdx dSlot 2#64 fun d2 =>
              Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                (.var c2, .var cn, .var d2, .var dnBv, .var tmp, .var tmp1P, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp, .var cn, ()) fun cq =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp1P, .var dnBv, ()) fun cr =>
              Expr.jump Jcn.fst (.var cq.fst, .var cr.fst, ()))
             (Expr.jump Jcn.fst (.imm 0, .imm 0, ()))) mV := by
  have hsBnd := mul_step_le (k := c.fstr) hsrcLt
  have hdBnd : c.nFacts * c.fstr + c.fstr ≤ fsV.length :=
    hfsVL.symm ▸ hfs0L.symm ▸ mul_step_le (k := c.fstr) hnfLt
  have hnfFsL : c.nFacts * c.fstr ≤ fsV.length := div_le_of_add_le hdBnd
  have hsb40 : srcId * c.fstr < 2 ^ 40 := div_mul_le_of_lt (Nat.lt_trans hsrcLt hnfLt) c.hmfFstr
  have hdb40 : c.nFacts * c.fstr < 2 ^ 40 := div_mul_le_of_lt hnfLt c.hmfFstr
  let csOff := srcId * c.fstr + 1 + c.ss
  let csPtr := facts + sbaseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  let ocPtr := facts + dbaseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  have hocPtr : ocPtr = facts + BitVec.ofNat 64 (8 * (c.nFacts * c.fstr + 1 + c.ss)) :=
    addr_slot_c facts dbaseBv ssBv _ c.ss hdbBv hssBv hdb40 c.hssLe
  let csSl := (fsV.drop csOff).take c.ss
  have hcsOffLe : csOff + c.ss ≤ c.nFacts * c.fstr := div_oc_bnd c hsBnd
  rcases bn_slot_of_lt_dst fs0 fsV csOff c.maxLimbs c.ss (c.nFacts * c.fstr) c.hss hcsOffLe hnfFsL
    hLtV (by rw [show csOff = srcId * c.fstr + 1 + 1 * c.ss by rw [Nat.one_mul]]
             exact hsrcWf 1 (Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) (Nat.le_add_left 2 c.nVars)))
    with ⟨hcsSlL, hcsSlWf, hcsSlDec⟩
  rcases decodeSbnAt_eq_of_wf csSl c.maxLimbs hcsSlWf with ⟨hcNeg01N, hcnLe, _, _, _, hcsDec0⟩
  have hcNeg01 : csSl.getD 0 0#64 = 0#64 ∨ csSl.getD 0 0#64 = 1#64 :=
    hcNeg01N.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  let cnegBv := csSl.getD 0 0#64; let cnBv := csSl.getD 1 0#64
  let cMag := limbsVal ((csSl.drop 2).take cnBv.toNat)
  have hcsDec' : decodeSbnAt fs0 csOff = if cnegBv =
    0#64 then Int.ofNat cMag else -Int.ofNat cMag := by
    rw [← hcsSlDec, hcsDec0]; rcases hcNeg01 with h0 | h1
    · simp only [h0, ↓reduceIte, cnegBv]; rfl
    · have h10 : (1#64 : BitVec 64) ≠ 0#64 := d_true rfl
      simp only [h1, h10, ↓reduceIte, cnegBv]; rfl
  obtain ⟨Gcs, hCsOut, _⟩ := bn_slice1_ex facts csPtr fsV csOff c.ss (Nat.le_trans hcsOffLe hnfFsL)
    (addr_slot_c facts sbaseBv ssBv _ c.ss hsbBv hssBv hsb40 c.hssLe)
  have hmCs : (array64 csPtr csSl ⋆ array64 dSlot dXs ⋆ array64 tmp t0V ⋆ array64 tmp1P t1V ⋆
      (Gcs ⋆ R)) mV := by rw [hCsOut] at hmV; fperm hmV
  have hcs2 : 2 ≤ csSl.length := hcsSlL.symm ▸ div_ss_ge2 c
  clear hmV
  dsimp only [csPtr] at hmCs hCsOut; dsimp only [ocPtr] at hocPtr
  apply wp_eSlotC; apply wp_eSlotC_tup
  generalize facts + sbaseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64 = csP at hmCs hCsOut ⊢
  generalize facts + dbaseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64 = ocP at hocPtr ⊢
  have hmCs0 : (array64 csP csSl ⋆ (array64 dSlot dXs ⋆ array64 tmp t0V ⋆ array64 tmp1P t1V ⋆
      Gcs ⋆ R)) mV := by fperm hmCs
  refine wp_eIdx_ld 0 hmCs0 (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) hcs2) ?_
  refine wp_eIdx_ld 1 hmCs0 (Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) hcs2) ?_
  refine wp_join_tup _ _ (fun p mC => ∃ t0C t1C : List (BitVec 64), t0C.length = c.tstr ∧
    t1C.length = c.tstr ∧ p.1.toNat ≤ c.maxLimbs ∧ limbsVal (t0C.take p.1.toNat) = cMag / dVal ∧
    limbLenNat (cMag / dVal) = p.1.toNat ∧ (p.2.1 = 0#64 ↔ cMag % dVal = 0) ∧ (array64 csP csSl ⋆
      array64 dSlot dXs ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆ Gcs ⋆ R) mC) ?_ ?_
  · rintro ⟨cq, cr, ⟨⟩⟩ mC ⟨t0C, t1C, ht0CL, ht1CL, hcqLe, ht0Val, hqTrim, hcrIff, hmC⟩
    have hmCRe : (array64 facts fsV ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆
        array64 dSlot dXs ⋆ R) mC := by rw [hCsOut]; fperm hmC
    clear hmC hmCs
    exact hDone ocP cnegBv cq cr t0C t1C mC cMag hocPtr hcNeg01 hcsDec' ht0CL ht1CL hcqLe ht0Val
      hqTrim hcrIff hmCRe
  · intro Jcn hJcn
    refine wp_ugt_imm_jnz (fun hcnPos => ?_) (fun hcnLe0 => ?_)
    · have hcnMl : cnBv.toNat ≤ c.maxLimbs := hcnLe
      have hdnTstr : dnBv.toNat ≤ c.tstr := Nat.le_trans hdnLe (div_ml_le_tstr c)
      have hcnTstr : cnBv.toNat ≤ c.tstr := Nat.le_trans hcnMl (div_ml_le_tstr c)
      refine bn_divmod_slots_wp hDivMod hcnPos hdnPos
        (hcsSlL.symm ▸ c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left hcnMl 2)
        (hdL.symm ▸ Nat.le_trans
          (Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left hdnLe 2) c.hmlTstr)
        (ht0VL.symm ▸ hcnTstr) (ht1VL.symm ▸ hdnTstr)
        hdMsb hmCs fun t0' t1' m1 ht0' ht1' hqV hrV hm1 => ?_
      rw [hdVal] at hqV hrV
      have ht0'L : t0'.length = c.tstr := ht0'.trans ht0VL
      have ht1'L : t1'.length = c.tstr := ht1'.trans ht1VL
      clear hmCs; apply bn_trim_wp hTrim (xs := t0') (R := array64 csP csSl ⋆ array64 dSlot dXs ⋆
          array64 tmp1P t1' ⋆ Gcs ⋆ R) (ht0'L.symm ▸ hcnTstr) (by fperm hm1)
      apply bn_trim_wp hTrim (xs := t1') (R := array64 csP csSl ⋆ array64 dSlot dXs ⋆
          array64 tmp t0' ⋆ Gcs ⋆ R) (ht1'L.symm ▸ hdnTstr) (by fperm hm1)
      rcases bn_trim_div_props t0' cnBv.toNat cMag dVal (Nat.le_trans hcnMl c.hml64)
        (ht0'L.symm ▸ hcnTstr) hqV with ⟨hcqLe, hcqBv, hqTrim, hqTake⟩
      have hcrIff : BitVec.ofNat 64 (trimLenLoop t1' dnBv.toNat) = 0#64 ↔ cMag % dVal = 0 :=
        ⟨mod_eq0_of_trim0 t1' dnBv.toNat cMag dVal (Nat.le_trans hdnLe c.hml64)
          (ht1'L.symm ▸ hdnTstr) hrV, fun h0 => by
          have ht := limbLenNat_trimLenLoop (xs := t1') (n := dnBv.toNat) (ht1'L.symm ▸ hdnTstr)
          rw [hrV, h0] at ht; rw [← ht]; rfl⟩
      have hcqBv' : (BitVec.ofNat 64 (trimLenLoop t0' (csSl.getD 1 0#64).toNat)).toNat =
          trimLenLoop t0' cnBv.toNat := hcqBv
      exact hJcn (_, _, ()) m1 ⟨t0', t1', ht0'L, ht1'L,
        by simp only [arg_val_var]; rw [hcqBv']; exact Nat.le_trans hcqLe hcnMl,
        by simp only [arg_val_var]; rw [hcqBv']; exact hqTake,
        by simp only [arg_val_var]; rw [hcqBv']; exact hqTrim, hcrIff, (by fperm hm1)⟩
    · have hcn0 : cnBv.toNat = 0 := Nat.eq_zero_of_le_zero hcnLe0
      have hcMag0 : cMag = 0 := by dsimp only [cMag]; rw [hcn0]; rfl
      exact hJcn (0#64, 0#64, ()) mV ⟨t0V, t1V, ht0VL, ht1VL, Nat.zero_le _,
        by rw [hcMag0, Nat.zero_div]; rfl, by rw [hcMag0, Nat.zero_div]; rfl,
        by simp only [hcMag0, Nat.zero_mod], (by fperm hmCs)⟩

private theorem lia_ceildiv_bn_dispatch {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (c : DivCfg)
    {mPtr facts tmp tmp1P dSlot tsBv ocP nfBv maxLimbsBv sbaseBv dbaseBv dnBv skind cnegBv cq cr :
      BitVec 64}
    {ms0 ms2 fs0 fsV t0C t1C dXs t3 : List (BitVec 64)} {R : Mem 64 → Prop} {mC : Mem 64}
    {srcId cMag dVal : Nat}
    (hnfBv : nfBv = ms0.getD 1 0#64) (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts)
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs)
    (hsbBv : sbaseBv.toNat = srcId * c.fstr) (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hocPtr : ocP = facts + BitVec.ofNat 64 (8 * (c.nFacts * c.fstr + 1 + c.ss)))
    (hskEq : skind = fs0.getD (srcId * c.fstr) 0#64) (hskLe : skind.toNat ≤ 2)
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hms0L : ms0.length = 16) (hms2L : ms2.length = 16)
    (hms2Pres : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms0.getD k 0#64)
    (hfs0L : fs0.length = c.maxFacts * c.fstr) (hfsVL : fsV.length = fs0.length)
    (ht0CL : t0C.length = c.tstr) (ht1CL : t1C.length = c.tstr)
    (hdL : dXs.length = c.tstr) (ht3L : t3.length = c.tstr)
    (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal) (hdMagPos : 0 < dVal)
    (hcqLe : cq.toNat ≤ c.maxLimbs) (hcNeg01 : cnegBv = 0#64 ∨ cnegBv = 1#64)
    (ht0Val : limbsVal (t0C.take cq.toNat) = cMag / dVal)
    (hqTrim : limbLenNat (cMag / dVal) = cq.toNat) (hcrIff : cr = 0#64 ↔ cMag % dVal = 0)
    (hcsDec' : decodeSbnAt fs0 (srcId * c.fstr + 1 + c.ss) =
      if cnegBv = 0#64 then Int.ofNat cMag else -Int.ofNat cMag)
    (hLtV : ∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64)
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr i)
    (hDoneV : ∀ u, u < c.nVars → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss))
    (hmCRe : (array64 mPtr ms2 ⋆ array64 facts fsV ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R) mC)
    (hFail : ∀ (fs' t0' t1' t3' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs0.length → t0'.length = c.tstr → t1'.length = c.tstr → t3'.length = c.tstr →
      (array64 mPtr ms2 ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1P t1' ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms3 fsE t0E t1E t3E : List (BitVec 64)) (mF : Mem 64),
      ms3.length = 16 → fsE.length = fs0.length →
      t0E.length = c.tstr → t1E.length = c.tstr → t3E.length = c.tstr →
      (array64 mPtr ms3 ⋆ array64 facts fsE ⋆ array64 tmp t0E ⋆ array64 tmp1P t1E ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3E ⋆ R) mF →
      BnMetaSameCfg ms0 ms3 → ms3.getD 3 0#64 = ms0.getD 3 0#64 →
      (ms3.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 →
      ms3.getD 10 0#64 = ms2.getD 10 0#64 →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs0 c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (decodeBnFact fs0 c.nVars c.ss c.fstr srcId).holds ctx →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        eIdx mPtr 1#64 fun m1 => Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun nf1 =>
        Expr.store (t := i64) (.var nf1.fst) (.var m1) (Expr.ret (.imm (t := i64) 1, ())))
        Blocks.nil) fun Jend =>
        Expr.let_ (opCmp .eq (.var skind) (.imm 0)) fun pSk0 => Expr.jnz (.var pSk0.fst)
          (eStoreAt facts (.var dbaseBv) (.imm 0) <|
           Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 =>
             eStoreAt facts (.var d1.fst) (.imm 0) <|
           Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
             eStoreAt facts (.var d2.fst) (.imm 0) <|
           Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             Expr.jump Jend.fst ()) Blocks.nil)
             fun Jinner =>
             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               eIdx ocP 0#64 fun o0 => eWriteOcCq ocP tmp cq cnegBv o0 (Expr.jump Jinner.fst ()))
               Blocks.nil) fun Jscf =>
               Expr.let_ (opCmp .eq (.var cnegBv) (.imm 0)) fun pC0 =>
               Expr.jnz (.var pC0.fst)
                 (Expr.let_ (opCmp .ne (.var cr) (.imm 0)) fun pCr =>
                  Expr.jnz (.var pCr.fst)
                    (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
                      (.var tmp, .var cq, .var tmp1P, ()) fun q1 =>
                     Expr.let_ (opCmp .ugt (.var q1.fst) (.var maxLimbsBv)) fun pOv =>
                     Expr.jnz (.var pOv.fst) eDivRet0
                       (eStoreAt ocP (.imm 0) (.imm 0) <| eStoreAt ocP (.imm 1) (.var q1.fst) <|
                        eIdx ocP 2#64 fun o2 => Expr.call (as := [i64, i64, i64]) (bs :=
                          []) "bn_copy"
                          (.var o2, .var tmp1P, .var q1.fst, ()) fun _ => Expr.jump Jinner.fst ()))
                    (Expr.jump Jscf.fst ()))
                 (Expr.jump Jscf.fst ()))
          (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.jump Jend.fst ()) Blocks.nil)
            fun Jend1 =>
            Expr.let_ (opCmp .eq (.var skind) (.imm 1)) fun pSk1 => Expr.jnz (.var pSk1.fst)
              (eJnzNe0 cr <| eStoreAt facts (.var dbaseBv) (.imm 1) <|
               Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 =>
                 eStoreAt facts (.var d1.fst) (.imm 0) <|
               Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
                 eStoreAt facts (.var d2.fst) (.imm 0) <|
               eIdx ocP 0#64 fun o0 => eWriteOcCq ocP tmp cq cnegBv o0 (Expr.jump Jend1.fst ()))
              (eJnzNe0 cr <| eSlotD facts sbaseBv fun sdiv =>
               eIdx sdiv 1#64 fun sdnA => Expr.load i64 (.var sdnA) fun sdn =>
               eIdx sdiv 0#64 fun sd0A => Expr.load i64 (.var sd0A) fun sd0 =>
               Expr.let_ (opCmp .ne (.var sd0) (.imm 0)) fun pSd0 =>
                 Expr.jnz (.var pSd0.fst) eDivRet0
               (eJnz0 sdn <| eIdx sdiv 2#64 fun sd2 => eIdx dSlot 2#64 fun d2 =>
                eTmp3 tmp tsBv fun tmp3 =>
                Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                  (.var sd2, .var sdn, .var d2, .var dnBv, .var tmp1P, .var tmp3, ()) fun _ =>
                eTmp3 tmp tsBv fun tmp3' =>
                Expr.call (as := [i64, i64]) (bs :=
                  [i64]) "bn_trim" (.var tmp3', .var dnBv, ()) fun rRem =>
                eJnzNe0 rRem.fst <|
                Expr.call (as := [i64, i64]) (bs :=
                  [i64]) "bn_trim" (.var tmp1P, .var sdn, ()) fun ndn =>
                eJnz0 ndn.fst <| eStoreAt facts (.var dbaseBv) (.imm 2) <|
                eSlotD facts dbaseBv fun odiv => eStoreAt odiv (.imm 0) (.imm 0) <|
                eStoreAt odiv (.imm 1) (.var ndn.fst) <|
                eIdx odiv 2#64 fun od2 => Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (.var od2, .var tmp1P, .var ndn.fst, ()) fun _ =>
                eIdx ocP 0#64 fun o0 => eWriteOcCq ocP tmp cq cnegBv o0 (Expr.jump Jend1.fst
                  ()))))) mC := by
  let tmp3P := tmp + (3#64 * tsBv) * 8#64
  have hdIntPos : (0 : Int) < Int.ofNat dVal := Int.ofNat_lt.mpr hdMagPos
  have hdbBnd : c.nFacts * c.fstr + c.fstr ≤ fs0.length :=
    hfs0L.symm ▸ mul_step_le (k := c.fstr) hnfLt
  have hdbBndV : c.nFacts * c.fstr + c.fstr ≤ fsV.length := hfsVL.symm ▸ hdbBnd
  have hdb64 : c.nFacts * c.fstr + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt (div_mul_le_of_lt hnfLt c.hmfFstr)) 2)
      (d_true rfl)
  have hdb2LtV : c.nFacts * c.fstr + 2 < fsV.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (d_true rfl : 2 < 1 + 2)
      (Nat.add_le_add_left (div_ss_ge2 c) 1)) _) (div_1ss_bnd c hdbBndV)
  let ocOff := c.nFacts * c.fstr + 1 + c.ss
  let PostEnd : Mem 64 → Prop := fun mE => ∃ fsE t0E t1E t3E : List (BitVec 64),
    fsE.length = fs0.length ∧ t0E.length = c.tstr ∧ t1E.length = c.tstr ∧ t3E.length = c.tstr ∧
    (array64 mPtr ms2 ⋆ array64 facts fsE ⋆ array64 tmp t0E ⋆
      array64 tmp1P t1E ⋆ array64 dSlot dXs ⋆ array64 tmp3P t3E ⋆ R) mE ∧
    (∀ k, k < c.nFacts * c.fstr → fsE.getD k 0#64 = fs0.getD k 0#64) ∧
    bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr c.nFacts ∧
    ∀ ctx, (decodeBnFact fs0 c.nVars c.ss c.fstr srcId).holds ctx →
      (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx
  refine wp_join_unit _ _ PostEnd ?_ ?_
  · rintro mE ⟨fsE, t0E, t1E, t3E, hfsEL, ht0EL, ht1EL, ht3EL, hmE, hELt, hEWf, hESnd⟩
    refine div_wp_store_imm 1 (by fperm hmE : (array64 mPtr ms2 ⋆ _) mE) (hms2L.symm ▸ d_true rfl)
      fun mF hmF => ?_
    change (array64 mPtr (ms2.set 1 (nfBv + 1#64)) ⋆ _) mF at hmF
    rw [hnfBv] at hmF
    rcases bn_meta_finish_set1 ms0 ms2 hms0L hms2L
      (hnfEq.symm ▸ Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hnfLt)
        (Nat.lt_of_le_of_lt c.hmf (d_true rfl))) hms2Pres with
      ⟨hms3L', hSame, hSp, hNf, hOff3⟩
    rcases bnFact_pres_of_lt_dst c fs0 fsE hfsEL (div_le_of_add_le hdbBnd) hELt hfWfAll with
      ⟨hPresDec, hPresWf⟩
    refine hOk _ fsE t0E t1E t3E mF hms3L' hfsEL ht0EL ht1EL ht3EL (by clear hmE; fperm hmF)
      hSame hSp hNf hOff3 hPresDec (fun i hi => by
        by_cases hlt : i < c.nFacts; · exact hPresWf i hlt
        · rw [Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt hlt)]; exact hEWf) hESnd
  · intro Jend hJend; refine wp_eq_imm_jnz (fun hsk0 => ?_) (fun hskNe0 => ?_)
    · refine wp_eStore3_hdr (by fperm hmCRe : (array64 facts fsV ⋆ _) mC) hdbBv hdb64 hdb2LtV
        fun m5 hm5 => ?_
      let fs3 := ((fsV.set (c.nFacts * c.fstr) 0#64).set (c.nFacts * c.fstr + 1) 0#64).set
        (c.nFacts * c.fstr + 2) 0#64
      change (array64 facts fs3 ⋆ _) m5 at hm5
      rcases ceildiv_set_hdr_v c fs0 fsV 0#64 srcId dVal hfsVL hdbBndV hLtV hDoneV with
        ⟨h3L, h3Lt, h3K, h3Div, h3V⟩
      have hocBnd3 : ocOff + c.ss ≤ fs3.length := div_oc_bnd c (h3L.symm ▸ hdbBnd)
      obtain ⟨Goc, hOcOut, hOcIn⟩ := bn_slice1_ex facts ocP fs3 ocOff c.ss hocBnd3 hocPtr
      let ocSl := (fs3.drop ocOff).take c.ss
      have hocSlL : ocSl.length = c.ss := div_take_drop_len hocBnd3
      have hmOc : (array64 ocP ocSl ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆ (array64 mPtr ms2 ⋆
          array64 dSlot dXs ⋆ array64 tmp3P t3 ⋆ Goc ⋆ R)) m5 := by
        rw [hOcOut] at hm5; clear hmCRe; fperm hm5
      clear hm5 hmCRe
      let P0 : Mem 64 → Prop := fun mE => ∃ ocSl' t1' : List (BitVec 64), ocSl'.length = c.ss ∧
        t1'.length = c.tstr ∧ sbnSlotWf ocSl' 0 c.maxLimbs ∧
        decodeSbnAt ocSl' 0 = ceilDivInt (if cnegBv = 0#64 then Int.ofNat cMag else -Int.ofNat cMag)
          (Int.ofNat dVal) ∧ (array64 ocP ocSl' ⋆ array64 tmp t0C ⋆ array64 tmp1P t1' ⋆
          array64 mPtr ms2 ⋆ array64 dSlot dXs ⋆ array64 tmp3P t3 ⋆ Goc ⋆ R) mE
      refine wp_join_unit _ _ P0 ?_ ?_
      · rintro m6 ⟨ocSl', t1', ho'L, ht1', ho'Wf, ho'Dec, hm6⟩
        let fsE := fs3.take ocOff ++ ocSl' ++ fs3.drop (ocOff + c.ss)
        rcases ceildiv_splice_gen c fs0 fs3 ocSl' 0#64 srcId dVal h3L (h3L.symm ▸ hdbBnd) h3Lt h3K
          h3Div h3V ho'L ho'Wf with ⟨hEL, hELt, hEK, hEWf, _, hEOc, hEV⟩
        refine hJend m6 ⟨fsE, t0C, t1', t3, hEL, ht0CL, ht1', ht3L,
          by dsimp only [fsE]; rw [← hOcIn ocSl' ho'L]; fperm hm6, hELt, hEWf,
          fun ctx hsrc => (GrindScalarCoeff.bigNum c.nVars c.maxFacts 0 c.maxLimbs c.ss c.fstr c.cap
            c.astr).ceildiv_rule_holds ctx fs0 fsE srcId c.nFacts (Int.ofNat dVal) hdIntPos hsrc
            (by rw [hskEq] at hsk0; unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                rw [hEK, hsk0]; rfl)
            (fun v hv => by
              have hv' : v < c.nVars := hv
              unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
              fsimp [coeffRangeSimp, hv']
              exact hEV v hv')
            (Or.inl ⟨by rw [hskEq] at hsk0; unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                        rw [hsk0]; rfl,
              by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                 rw [hEOc, ho'Dec, hcsDec']⟩)⟩
      · intro Jinner hJinner
        refine wp_join_unit _ _ (fun mS => mS = m5 ∧ (cnegBv = 1#64 ∨ cMag % dVal = 0)) ?_ ?_
        · rintro mS ⟨rfl, hElse⟩
          refine lia_ceildiv_bn_write_oc_cq hCopy (ocSl := ocSl) (t0 := t0C)
            (R := array64 tmp1P t1C ⋆ array64 mPtr ms2 ⋆ array64 dSlot dXs ⋆
              array64 tmp3P t3 ⋆ Goc ⋆ R)
            rfl c.hml64 hcqLe (hocSlL.symm ▸ c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.le_refl _)
            (ht0CL.symm ▸ Nat.le_trans hcqLe (div_ml_le_tstr c))
            hcNeg01 (by rw [ht0Val]; exact hqTrim) (by fperm hmOc)
            fun ocSl' m6 ho'L hw hd hm6 => ?_
          rw [ht0Val] at hd
          exact hJinner m6 ⟨ocSl', t1C, ho'L.trans hocSlL, ht1CL, hw,
            (by rw [hd]
                exact sbn_ceil_div_int_else cnegBv cMag dVal cq.toNat
                  hdMagPos hcNeg01 hqTrim hElse),
            (by fperm hm6)⟩
        · intro Jscf hJscf
          refine wp_eq_imm_jnz (fun hc0 => ?_)
            (fun hcNe => hJscf m5 ⟨rfl, Or.inl (bv64_eq1 hcNeg01 hcNe)⟩)
          refine wp_ne_imm_jnz (fun hcrNe => ?_)
            (fun hcr0 => hJscf m5 ⟨rfl, Or.inr (hcrIff.mp hcr0)⟩)
          have hremNe : cMag % dVal ≠ 0 := fun h0 => hcrNe (hcrIff.mpr h0)
          have hcqTstr : cq.toNat ≤ c.tstr := Nat.le_trans hcqLe (div_ml_le_tstr c)
          have hcq1 : cq.toNat + 1 ≤ c.maxLimbs + 1 := Nat.add_le_add_right hcqLe 1
          have hcq1Tstr : cq.toNat + 1 ≤ c.tstr :=
            Nat.le_trans hcq1
              (Nat.le_trans (Nat.add_le_add_left (d_true rfl : 1 ≤ 2) c.maxLimbs) c.hmlTstr)
          apply wp_call_of_spec; apply hAddOne
          dsimp only [bnAddOneSpec, vals, Tup.map]; simp only [arg_val_var]
          refine ⟨t0C, t1C, array64 ocP ocSl ⋆ array64 mPtr ms2 ⋆ array64 dSlot dXs ⋆
              array64 tmp3P t3 ⋆ Goc ⋆ R, ht0CL.symm ▸ hcqTstr, ht1CL.symm ▸ hcq1Tstr,
            Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hcqLe c.hml64) 1) (d_true rfl),
            (by fperm hmOc), ?_⟩
          intro t1' m6 ht1' htnLe hsumVal hm6
          let tn := limbLenNat (limbsVal (t0C.take cq.toNat) + 1)
          have ht1'L : t1'.length = c.tstr := ht1'.trans ht1CL
          have htnLeT1 : tn ≤ t1'.length := ht1'.symm ▸ htnLe
          have htnBv : (BitVec.ofNat 64 tn).toNat = tn := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
              (Nat.lt_of_le_of_lt (ht1'L ▸ htnLeT1) (Nat.lt_of_le_of_lt c.htstrLe (d_true rfl)))]
          clear hmOc
          unfold opCmp
          fguard_ok (hFail fs3 t0C t1' t3 m6 h3L ht0CL ht1'L ht3L
              (by rw [hOcOut]; fperm hm6)) => htnLeBv
          have htnMl : tn ≤ c.maxLimbs := by rwa [htnBv, hmlBv] at htnLeBv
          have hoc2 : 2 ≤ ocSl.length := hocSlL.symm ▸ div_ss_ge2 c
          refine wp_eStore_imm 0 (by fperm hm6 : (array64 ocP ocSl ⋆ _) m6)
            (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) hoc2) fun m7 hm7 => ?_
          refine wp_eStore_imm 1 hm7
            ((List.length_set ..).symm ▸ Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) hoc2)
            fun m8 hm8 => ?_
          change (array64 ocP ((ocSl.set 0 0#64).set 1 (BitVec.ofNat 64 tn)) ⋆ _) m8 at hm8
          rw [list_set01_eq ocSl 0#64 (BitVec.ofNat 64 tn) hoc2] at hm8; clear hm7 hm6
          have hocDropL : (ocSl.drop 2).length = c.maxLimbs := by
            rw [List.length_drop, hocSlL, c.hss, Nat.add_sub_cancel]
          refine bn_copy_into_slot_wp (ng := 0#64) (body := ocSl.drop 2) (srcXs := t1')
            (R := array64 tmp t0C ⋆ array64 mPtr ms2 ⋆ array64 dSlot dXs ⋆
              array64 tmp3P t3 ⋆ Goc ⋆ R)
            hCopy (hocDropL.symm ▸ htnBv.symm ▸ htnMl) (htnBv.symm ▸ htnLeT1)
            (by fperm hm8) fun m9 hm9 => ?_
          rw [htnBv] at hm9
          rcases sbnSlotWf_of_trimmed_copy 0#64 t1' (ocSl.drop 2) c.maxLimbs tn c.hml64
            htnMl htnLeT1
            (hocDropL.symm ▸ Nat.le_refl _) (Or.inl rfl) (fun _ => rfl) (by rw [hsumVal]) with
            ⟨ho'Wf, ho'Dec⟩
          refine hJinner m9 ⟨_, t1',
            div_len_cons2_app htnLeT1
              (c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.add_le_add_left htnMl 2)
              (hocDropL.trans (by rw [c.hss, Nat.add_sub_cancel])),
            ht1'L, ho'Wf, ?_, (by fperm hm9)⟩
          rw [ho'Dec, hsumVal, hc0]; simp only [↓reduceIte]
          change Int.ofNat (limbsVal (t0C.take cq.toNat) + 1) = _
          rw [ht0Val]; exact sbn_ceil_div_int_add1 cMag dVal hdMagPos hremNe
    · refine wp_join_unit _ _ PostEnd (fun mE h => hJend mE h) ?_
      intro Jend1 hJend1; refine wp_eq_imm_jnz (fun hsk1 => ?_) (fun hskNe1 => ?_)
      · refine wp_ne_imm_jnz (fun _ => hFail fsV t0C t1C t3 mC hfsVL ht0CL ht1CL ht3L hmCRe)
          (fun hcr0 => ?_)
        refine wp_eStore3_hdr (by fperm hmCRe : (array64 facts fsV ⋆ _) mC) hdbBv hdb64 hdb2LtV
          fun m5 hm5 => ?_
        let fs3 := ((fsV.set (c.nFacts * c.fstr) 1#64).set (c.nFacts * c.fstr + 1) 0#64).set
          (c.nFacts * c.fstr + 2) 0#64
        change (array64 facts fs3 ⋆ _) m5 at hm5
        rcases ceildiv_set_hdr_v c fs0 fsV 1#64 srcId dVal hfsVL hdbBndV hLtV hDoneV with
          ⟨h3L, h3Lt, h3K, h3Div, h3V⟩
        have hocBnd3 : ocOff + c.ss ≤ fs3.length := div_oc_bnd c (h3L.symm ▸ hdbBnd)
        obtain ⟨Goc, hOcOut, hOcIn⟩ := bn_slice1_ex facts ocP fs3 ocOff c.ss hocBnd3 hocPtr
        let ocSl := (fs3.drop ocOff).take c.ss
        have hocSlL : ocSl.length = c.ss := div_take_drop_len hocBnd3
        have hmOc : (array64 ocP ocSl ⋆ array64 tmp t0C ⋆ (array64 mPtr ms2 ⋆
            array64 tmp1P t1C ⋆ array64 dSlot dXs ⋆ array64 tmp3P t3 ⋆ Goc ⋆ R)) m5 := by
          rw [hOcOut] at hm5; clear hmCRe; fperm hm5
        clear hm5 hmCRe
        refine lia_ceildiv_bn_write_oc_cq hCopy rfl c.hml64 hcqLe
          (hocSlL.symm ▸ c.hss.symm ▸ Nat.add_comm c.maxLimbs 2 ▸ Nat.le_refl _)
          (ht0CL.symm ▸ Nat.le_trans hcqLe (div_ml_le_tstr c))
          hcNeg01 (by rw [ht0Val]; exact hqTrim) hmOc fun ocSl' m6 ho'L ho'Wf ho'Dec hm6 => ?_
        have ho'L' : ocSl'.length = c.ss := ho'L.trans hocSlL
        let fsE := fs3.take ocOff ++ ocSl' ++ fs3.drop (ocOff + c.ss)
        rcases ceildiv_splice_gen c fs0 fs3 ocSl' 1#64 srcId dVal h3L (h3L.symm ▸ hdbBnd) h3Lt h3K
          h3Div h3V ho'L' ho'Wf with ⟨hEL, hELt, hEK, hEWf, _, hEOc, hEV⟩
        rw [ho'Dec, ht0Val] at hEOc
        refine hJend1 m6 ⟨fsE, t0C, t1C, t3, hEL, ht0CL, ht1CL, ht3L,
          by dsimp only [fsE]; rw [← hOcIn ocSl' ho'L']; fperm hm6, hELt, hEWf,
          fun ctx hsrc => (GrindScalarCoeff.bigNum c.nVars c.maxFacts 0 c.maxLimbs c.ss c.fstr c.cap
            c.astr).ceildiv_rule_holds ctx fs0 fsE srcId c.nFacts (Int.ofNat dVal) hdIntPos hsrc
            (by rw [hskEq] at hsk1; unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                rw [hEK, hsk1]; rfl)
            (fun v hv => by
              have hv' : v < c.nVars := hv
              unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
              fsimp [coeffRangeSimp, hv']
              exact hEV v hv')
            (Or.inr (Or.inl ⟨by rw [hskEq] at hsk1; unfold GrindScalarCoeff.bigNum decodeBnFact
                                dsimp only; rw [hsk1]; rfl,
              by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hcsDec', hEOc]
                 exact sbn_exact_div_trimmed cnegBv cMag dVal cq.toNat hcNeg01 hqTrim
                   (hcrIff.mp hcr0)⟩))⟩
      · have hsk2 : (fs0.getD (srcId * c.fstr) 0#64).toNat = 2 := by
          rw [← hskEq]
          have hne0 : skind.toNat ≠ 0 := fun h => hskNe0 (BitVec.eq_of_toNat_eq h)
          have hne1 : skind.toNat ≠ 1 := fun h => hskNe1 (BitVec.eq_of_toNat_eq h)
          cases hsk : skind.toNat with
          | zero => exact absurd hsk hne0
          | succ m =>
            cases m with
            | zero => exact absurd hsk hne1
            | succ k =>
              cases k with
              | zero => rfl
              | succ j =>
                rw [hsk] at hskLe
                exact absurd hskLe (Nat.not_le_of_gt
                  (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ j))))
        refine lia_ceildiv_bn_kind2 hTrim hCopy hDivMod c
          (facts := facts) (tmp := tmp) (tmp1 := tmp1P) (dSlot := dSlot) (tsBv := tsBv)
          (ocPtr := ocP) (sbaseBv := sbaseBv) (dbaseBv := dbaseBv) (dnBv := dnBv)
          (cneg := cnegBv) (cq := cq) (cr := cr)
          (t0 := t0C) (t1 := t1C) (dXs := dXs) (t3 := t3)
          (R := array64 mPtr ms2 ⋆ R) hsbBv hdbBv hocPtr hsrcLt hnfLt hfs0L
          hfsVL ht0CL ht1CL hdL ht3L hdnPos hdnLe hdMsb hdVal hcqLe hcNeg01 ht0Val
          hqTrim hcrIff hLtV (hfWfAll srcId hsrcLt) hDoneV (by fperm hmCRe)
          (fun fs' t0' t1' t3' m' hfl h0 h1 h3 hm' => hFail fs' t0' t1' t3' m' hfl h0
            h1 h3 ((by fperm hm')))
          fun fsE t0E t1E t3E mE hEL ht0E ht1E ht3E hmE hELt hEK hEWf hDivPos hDivEq hConstEq hEV =>
            hJend1 mE ⟨fsE, t0E, t1E, t3E, hEL, ht0E, ht1E, ht3E, (by fperm hmE),
              hELt, hEWf,
              fun ctx hsrc => (GrindScalarCoeff.bigNum c.nVars c.maxFacts 0 c.maxLimbs c.ss c.fstr
                c.cap c.astr).ceildiv_rule_holds ctx fs0 fsE srcId c.nFacts (Int.ofNat dVal)
                hdIntPos hsrc
                (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hEK, hsk2]; rfl)
                (fun v hv => by
                  have hv' : v < c.nVars := hv
                  unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                  fsimp [coeffRangeSimp, hv']
                  exact hEV v hv')
                (Or.inr (Or.inr ⟨by unfold GrindScalarCoeff.bigNum decodeBnFact; exact hsk2,
                  by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                     rw [hcsDec']; exact hConstEq,
                  by unfold GrindScalarCoeff.bigNum decodeBnFact; exact hDivEq,
                  by unfold GrindScalarCoeff.bigNum decodeBnFact; exact hDivPos⟩))⟩

private theorem lia_ceildiv_bn_after_kind {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (c : DivCfg)
    {mPtr facts tmp tmp1P dSlot tsBv nVarsBv nfBv maxLimbsBv ssBv sbaseBv dbaseBv dnBv skind :
      BitVec 64}
    {ms0 ms2 fs0 t0 t1 dXs t3 : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {srcId dVal : Nat}
    (hnvBv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms0.getD 1 0#64)
    (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts) (hmlBv : maxLimbsBv.toNat = c.maxLimbs)
    (hssBv : ssBv.toNat = c.ss) (hsbBv : sbaseBv.toNat = srcId * c.fstr)
    (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hskEq : skind = fs0.getD (srcId * c.fstr) 0#64) (hskLe : skind.toNat ≤ 2)
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hms0L : ms0.length = 16) (hms2L : ms2.length = 16)
    (hms2Pres : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms0.getD k 0#64)
    (hfs0L : fs0.length = c.maxFacts * c.fstr)
    (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr)
    (hdL : dXs.length = c.tstr) (ht3L : t3.length = c.tstr)
    (hdnBv : dnBv = dXs.getD 1 0#64) (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal) (hdMagPos : 0 < dVal)
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr i)
    (hm2 : (array64 mPtr ms2 ⋆ array64 facts fs0 ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R) m2)
    (hFail : ∀ (fs' t0' t1' t3' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs0.length → t0'.length = c.tstr → t1'.length = c.tstr → t3'.length = c.tstr →
      (array64 mPtr ms2 ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1P t1' ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms3 fsE t0E t1E t3E : List (BitVec 64)) (mF : Mem 64),
      ms3.length = 16 → fsE.length = fs0.length →
      t0E.length = c.tstr → t1E.length = c.tstr → t3E.length = c.tstr →
      (array64 mPtr ms3 ⋆ array64 facts fsE ⋆ array64 tmp t0E ⋆ array64 tmp1P t1E ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3E ⋆ R) mF →
      BnMetaSameCfg ms0 ms3 → ms3.getD 3 0#64 = ms0.getD 3 0#64 →
      (ms3.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 →
      ms3.getD 10 0#64 = ms2.getD 10 0#64 →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs0 c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (decodeBnFact fs0 c.nVars c.ss c.fstr srcId).holds ctx →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
        Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pLt => Expr.jnz (.var pLt.fst)
          (eSlotV facts sbaseBv ssBv pv.fst fun asPtr =>
          eSlotV facts dbaseBv ssBv pv.fst fun osPtr =>
          eIdx asPtr 1#64 fun anA => Expr.load i64 (.var anA) fun an =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 => Expr.jump Jv.fst (.var pv1.fst, ()))
            Blocks.nil) fun Jif =>
            Expr.let_ (opCmp .eq (.var an) (.imm 0)) fun pAn0 => Expr.jnz (.var pAn0.fst)
              (eStoreAt osPtr (.imm 0) (.imm 0) <| eStoreAt osPtr (.imm 1) (.imm 0) <|
                Expr.jump Jif.fst ())
              (eIdx asPtr 2#64 fun a2 => eIdx dSlot 2#64 fun d2 =>
              Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                (.var a2, .var an, .var d2, .var dnBv, .var tmp, .var tmp1P, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp1P, .var dnBv, ()) fun rRem => eJnzNe0 rRem.fst <|
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp, .var an, ()) fun qn => eIdx osPtr 0#64 fun o0 =>
              Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pNg =>
                Expr.store (t := i64) (.var pNg.fst) (.var o0) <|
                eStoreAt osPtr (.imm 1) (.var qn.fst) <| eIdx osPtr 2#64 fun o2 =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (.var o2, .var tmp, .var qn.fst, ()) fun _ => Expr.jump Jif.fst ()) Blocks.nil)
                fun Jng => Expr.let_ (opCmp .eq (.var qn.fst) (.imm 0)) fun pQn0 =>
                Expr.jnz (.var pQn0.fst) (Expr.jump Jng.fst (.imm 0, ()))
                  (eIdx asPtr 0#64 fun a0 => Expr.load i64 (.var a0) fun aNeg =>
                   Expr.jump Jng.fst (.var aNeg, ()))))
          (eSlotC facts sbaseBv ssBv fun cs =>
           eSlotD facts dbaseBv fun p4 =>
           Expr.let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
           Expr.let_ (opAdd (.var p4) (.var p5.fst)) fun oc =>
           eIdx cs 0#64 fun c0A => Expr.load i64 (.var c0A) fun cneg =>
           eIdx cs 1#64 fun c1A => Expr.load i64 (.var c1A) fun cn =>
           Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pCqCr =>
             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               eIdx mPtr 1#64 fun m1 => Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun nf1 =>
               Expr.store (t := i64) (.var nf1.fst) (.var m1) (Expr.ret (.imm (t := i64) 1, ())))
               Blocks.nil) fun Jend =>
               Expr.let_ (opCmp .eq (.var skind) (.imm 0)) fun pSk0 => Expr.jnz (.var pSk0.fst)
                 (eStoreAt facts (.var dbaseBv) (.imm 0) <|
                  Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 =>
                    eStoreAt facts (.var d1.fst) (.imm 0) <|
                  Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
                    eStoreAt facts (.var d2.fst) (.imm 0) <|
                  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                    Expr.jump Jend.fst ()) Blocks.nil)
                    fun Jinner =>
                    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                      eIdx oc.fst 0#64 fun o0 => eWriteOcCq oc.fst tmp pCqCr.fst cneg o0
                        (Expr.jump Jinner.fst ()))
                      Blocks.nil) fun Jscf =>
                      Expr.let_ (opCmp .eq (.var cneg) (.imm 0)) fun pC0 =>
                      Expr.jnz (.var pC0.fst)
                        (Expr.let_ (opCmp .ne (.var pCqCr.snd.fst) (.imm 0)) fun pCr =>
                         Expr.jnz (.var pCr.fst)
                           (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
                             (.var tmp, .var pCqCr.fst, .var tmp1P, ()) fun q1 =>
                            Expr.let_ (opCmp .ugt (.var q1.fst) (.var maxLimbsBv)) fun pOv =>
                            Expr.jnz (.var pOv.fst) eDivRet0
                              (eStoreAt oc.fst (.imm 0) (.imm 0) <|
                                eStoreAt oc.fst (.imm 1) (.var q1.fst) <|
                               eIdx oc.fst 2#64 fun o2 => Expr.call (as := [i64, i64, i64]) (bs :=
                                 []) "bn_copy"
                                 (.var o2, .var tmp1P, .var q1.fst, ()) fun _ =>
                                   Expr.jump Jinner.fst ()))
                           (Expr.jump Jscf.fst ()))
                        (Expr.jump Jscf.fst ()))
                 (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                   Expr.jump Jend.fst ()) Blocks.nil)
                   fun Jend1 =>
                   Expr.let_ (opCmp .eq (.var skind) (.imm 1)) fun pSk1 => Expr.jnz (.var pSk1.fst)
                     (eJnzNe0 pCqCr.snd.fst <| eStoreAt facts (.var dbaseBv) (.imm 1) <|
                      Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 =>
                        eStoreAt facts (.var d1.fst) (.imm 0) <|
                      Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
                        eStoreAt facts (.var d2.fst) (.imm 0) <|
                      eIdx oc.fst 0#64 fun o0 => eWriteOcCq oc.fst tmp pCqCr.fst cneg o0
                        (Expr.jump Jend1.fst ()))
                     (eJnzNe0 pCqCr.snd.fst <| eSlotD facts sbaseBv fun sdiv =>
                      eIdx sdiv 1#64 fun sdnA => Expr.load i64 (.var sdnA) fun sdn =>
                      eIdx sdiv 0#64 fun sd0A => Expr.load i64 (.var sd0A) fun sd0 =>
                      Expr.let_ (opCmp .ne (.var sd0) (.imm 0)) fun pSd0 =>
                        Expr.jnz (.var pSd0.fst) eDivRet0
                      (eJnz0 sdn <| eIdx sdiv 2#64 fun sd2 => eIdx dSlot 2#64 fun d2 =>
                       eTmp3 tmp tsBv fun tmp3 =>
                       Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                         (.var sd2, .var sdn, .var d2, .var dnBv, .var tmp1P, .var tmp3,
                           ()) fun _ =>
                       eTmp3 tmp tsBv fun tmp3' =>
                       Expr.call (as := [i64, i64]) (bs :=
                         [i64]) "bn_trim" (.var tmp3', .var dnBv, ()) fun rRem =>
                       eJnzNe0 rRem.fst <|
                       Expr.call (as := [i64, i64]) (bs :=
                         [i64]) "bn_trim" (.var tmp1P, .var sdn, ()) fun ndn =>
                       eJnz0 ndn.fst <| eStoreAt facts (.var dbaseBv) (.imm 2) <|
                       eSlotD facts dbaseBv fun odiv => eStoreAt odiv (.imm 0) (.imm 0) <|
                       eStoreAt odiv (.imm 1) (.var ndn.fst) <|
                       eIdx odiv 2#64 fun od2 => Expr.call (as := [i64, i64, i64]) (bs :=
                         []) "bn_copy"
                         (.var od2, .var tmp1P, .var ndn.fst, ()) fun _ =>
                       eIdx oc.fst 0#64 fun o0 => eWriteOcCq oc.fst tmp pCqCr.fst cneg o0
                         (Expr.jump Jend1.fst ())))))
             Blocks.nil) fun Jcn =>
             Expr.let_ (opCmp .ugt (.var cn) (.imm 0)) fun pGt => Expr.jnz (.var pGt.fst)
               (eIdx cs 2#64 fun c2 => eIdx dSlot 2#64 fun d2 =>
                Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                  (.var c2, .var cn, .var d2, .var dnBv, .var tmp, .var tmp1P, ()) fun _ =>
                Expr.call (as := [i64, i64]) (bs :=
                  [i64]) "bn_trim" (.var tmp, .var cn, ()) fun cq =>
                Expr.call (as := [i64, i64]) (bs :=
                  [i64]) "bn_trim" (.var tmp1P, .var dnBv, ()) fun cr =>
                Expr.jump Jcn.fst (.var cq.fst, .var cr.fst, ()))
               (Expr.jump Jcn.fst (.imm 0, .imm 0, ())))) Blocks.nil)
        fun Jv => Expr.jump Jv.fst (.imm 0, ())) m2 := by
  refine lia_ceildiv_bn_v_loop hTrim hCopy hDivMod c
    (facts := facts) (tmp0 := tmp) (tmp1 := tmp1P) (dSlot := dSlot)
    (nVarsBv := nVarsBv) (ssBv := ssBv) (sbaseBv := sbaseBv) (dbaseBv := dbaseBv)
    (t0 := t0) (t1 := t1) (dXs := dXs) (dnBv := dnBv) (dVal := dVal)
    (R := array64 mPtr ms2 ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R)
    hnvBv hssBv hsbBv hdbBv hsrcLt hnfLt hfs0L ht0L ht1L hdL hdnBv hdnPos hdnLe hdMsb hdVal
    (hfWfAll srcId hsrcLt) (by fperm hm2)
    (fun fs' t0' t1' m' hfl h0 h1 hm' =>
      hFail fs' t0' t1' t3 m' hfl h0 h1 ht3L ((by fperm hm'))) ?_
  intro fsV t0V t1V mV hfsVL ht0VL ht1VL hmV hLtV hDoneV
  clear hm2
  refine lia_ceildiv_bn_const_div hTrim hDivMod c
    (facts := facts) (tmp := tmp) (tmp1P := tmp1P) (dSlot := dSlot)
    (ssBv := ssBv) (sbaseBv := sbaseBv) (dbaseBv := dbaseBv) (dnBv := dnBv)
    (fs0 := fs0) (fsV := fsV) (t0V := t0V) (t1V := t1V) (dXs := dXs)
    (R := array64 mPtr ms2 ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R)
    hssBv hsbBv hdbBv hsrcLt hnfLt hfs0L hfsVL ht0VL ht1VL hdL hdnPos hdnLe hdMsb hdVal
    hLtV (hfWfAll srcId hsrcLt) hmV ?_
  intro ocP cnegBv cq cr t0C t1C mC cMag hocPtr hcNeg01 hcsDec' ht0CL ht1CL hcqLe ht0Val
    hqTrim hcrIff hmCRe
  clear hmV
  refine lia_ceildiv_bn_dispatch hTrim hCopy hAddOne hDivMod c
    (mPtr := mPtr) (facts := facts) (tmp := tmp) (tmp1P := tmp1P) (dSlot := dSlot)
    (tsBv := tsBv) (ocP := ocP) (nfBv := nfBv) (maxLimbsBv := maxLimbsBv)
    (sbaseBv := sbaseBv) (dbaseBv := dbaseBv) (dnBv := dnBv)
    (skind := skind) (cnegBv := cnegBv) (cq := cq) (cr := cr)
    (ms0 := ms0) (ms2 := ms2) (fs0 := fs0) (fsV := fsV) (t0C := t0C) (t1C := t1C) (dXs := dXs)
    (t3 := t3) (R := R)
    hnfBv hnfEq hmlBv hsbBv hdbBv hocPtr hskEq hskLe hsrcLt hnfLt hms0L hms2L hms2Pres
    hfs0L hfsVL ht0CL ht1CL hdL ht3L hdnPos hdnLe hdMsb hdVal hdMagPos hcqLe hcNeg01 ht0Val
    hqTrim hcrIff hcsDec' hLtV hfWfAll hDoneV ((by fperm hmCRe)) hFail hOk

private theorem div_wp_ld_meta8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {b : BitVec 64} {ms : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont [i64]}
    (hm : (array64 b ms ⋆ R) m) (hml : ms.length = 16)
    (hk : wp Γ Q X (k (ms.getD 0 0#64) (ms.getD 1 0#64) (ms.getD 2 0#64) (ms.getD 5 0#64)
      (ms.getD 6 0#64) (ms.getD 7 0#64) (ms.getD 8 0#64) (ms.getD 10 0#64)) m) :
    wp Γ Q X (eIdx b 0#64 fun p0 => Expr.load i64 (.var p0) fun v0 =>
      eIdx b 1#64 fun p1 => Expr.load i64 (.var p1) fun v1 =>
      eIdx b 2#64 fun p2 => Expr.load i64 (.var p2) fun v2 =>
      eIdx b 5#64 fun p5 => Expr.load i64 (.var p5) fun v5 =>
      eIdx b 6#64 fun p6 => Expr.load i64 (.var p6) fun v6 =>
      eIdx b 7#64 fun p7 => Expr.load i64 (.var p7) fun v7 =>
      eIdx b 8#64 fun p8 => Expr.load i64 (.var p8) fun v8 =>
      eIdx b 10#64 fun p10 => Expr.load i64 (.var p10) fun v10 =>
      k v0 v1 v2 v5 v6 v7 v8 v10) m :=
  wp_eIdx_ld 0 hm (hml.symm ▸ d_true rfl) <| wp_eIdx_ld 1 hm (hml.symm ▸ d_true rfl) <|
  wp_eIdx_ld 2 hm (hml.symm ▸ d_true rfl) <| wp_eIdx_ld 5 hm (hml.symm ▸ d_true rfl) <|
  wp_eIdx_ld 6 hm (hml.symm ▸ d_true rfl) <| wp_eIdx_ld 7 hm (hml.symm ▸ d_true rfl) <|
  wp_eIdx_ld 8 hm (hml.symm ▸ d_true rfl) <| wp_eIdx_ld 10 hm (hml.symm ▸ d_true rfl) hk

/-- WP soundness of `lia_ceildiv_bn(cert, cwords, meta, facts, tmp)`. -/
public theorem lia_ceildiv_bn_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hRead : Γ.Has "sbn_read" sbnReadSpec) :
    ∀ xs m Q X, liaCeilDivBnSpec xs m Q X → Func.wp Γ lia_ceildiv_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, ts, R, hcw, hcsLt, hCfg, hnfLe, hoffLe, hfsL, htsL, hfWfAll, hm, hQ⟩
  have hmsL : ms.length = 16 := hCfg.1
  obtain ⟨c, hcnv, hcnf, hcmf, hcml, hcss, hcfstr, hccap, _⟩ := exists_divCfg ms hCfg
  let off0 := (ms.getD 10 0#64).toNat
  have hFail0 : ∀ (ms' fs' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp ts' ⋆ R) m' →
      Q (0#64, ()) m' := fun ms' fs' ts' m' hml hfl htl hm' =>
    hQ 0#64 ms' fs' ts' m' (Or.inl rfl) hml hfl htl hm' (fun h => absurd h (d_true rfl))
  have hmM : (array64 mPtr ms ⋆ (array64 cert cs ⋆ array64 facts fs ⋆ array64 tmp ts ⋆ R)) m :=
    by fperm hm
  have hmC : (array64 cert cs ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 tmp ts ⋆ R)) m :=
    by fperm hm
  unfold Func.wp lia_ceildiv_bn_body
  refine div_wp_ld_meta8 hmM hmsL ?_
  fguard_ok (hFail0 ms fs ts m hmsL rfl rfl hm) => hnfLt0
  fguard_ok (hFail0 ms fs ts m hmsL rfl rfl hm) => hoffLt0
  have hnfLt : c.nFacts < c.maxFacts := hcnf.symm ▸ hcmf.symm ▸ hnfLt0
  have hoffLt : off0 < cs.length := hcw ▸ hoffLt0
  fsteps_straight
  refine div_wp_load_elem hmC (Common.addr_mul8_var cert (ms.getD 10 0#64)) hoffLt ?_
  let srcIdBv := cs[off0]'hoffLt; let srcId := srcIdBv.toNat
  fsteps_straight
  refine div_wp_store_imm 10 hmM (hmsL.symm ▸ d_true rfl) fun m1 hm1 => ?_
  let ms1 := ms.set 10 (ms.getD 10 0#64 + 1#64)
  change (array64 mPtr ms1 ⋆ _) m1 at hm1
  have hms1L : ms1.length = 16 := (List.length_set ..).trans hmsL
  fguard_ok (hFail0 ms1 fs ts m1 hms1L rfl rfl (by clear hm hmM hmC; fperm hm1)) => hsrcLt0
  have hsrcLt : srcId < c.nFacts := hcnf.symm ▸ hsrcLt0
  have hoff1Lt64 : off0 + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hoffLt) hcsLt) (d_true rfl)
  rcases meta_set10_props ms 1 (d_true rfl) hmsL hoff1Lt64 with ⟨hms1Pres, hms1Off⟩
  let capBv := ms.getD 8 0#64
  have htsL6 : ts.length = 6 * (c.cap + 2) := hccap.symm ▸ htsL
  obtain ⟨t0, t1, t2, t3, t4, t5, ht0L, ht1L, ht2L, ht3L, ht4L, ht5L, hTmpSp⟩ :=
    bn_tmp_split6_ptrs tmp capBv ts c.cap hccap.symm c.hcapLe htsL6
  let tmp1P := tmp + (capBv + 2#64) * 8#64
  let dSlot0 := tmp + (2#64 * (capBv + 2#64)) * 8#64
  let tmp3P := tmp + (3#64 * (capBv + 2#64)) * 8#64
  let T45 : Mem 64 → Prop := array64 (tmp + (4#64 * (capBv + 2#64)) * 8#64) t4 ⋆
    array64 (tmp + (5#64 * (capBv + 2#64)) * 8#64) t5 ⋆ R
  have hRejoin : ∀ (ms' fs' t0' t1' d' t3' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = c.tstr → t1'.length = c.tstr → d'.length = c.tstr → t3'.length = c.tstr →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1P t1' ⋆
        array64 dSlot0 d' ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3' ⋆
        (array64 cert cs ⋆ T45)) m' →
      ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp ts' ⋆ R) m' :=
    fun ms' fs' t0' t1' d' t3' m' h0 h1 h2 h3 hm' => by
      dsimp only [T45, tmp1P, dSlot0] at hm'
      obtain ⟨ts', hts', hm''⟩ := bn_tmp_rejoin6_ptrs tmp capBv t0' t1' d' t3' t4 t5 c.cap ts.length
        (m := m') hccap.symm c.hcapLe htsL6 (h0.trans c.htstr) (h1.trans c.htstr)
        (h2.trans c.htstr) (h3.trans c.htstr) ht4L ht5L
        (F := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ R) (by fperm hm')
      exact ⟨ts', hts', by clear hm'; fperm hm''⟩
  have hFailT : ∀ (ms' fs' t0' t1' d' t3' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → t0'.length = c.tstr → t1'.length = c.tstr →
      d'.length = c.tstr → t3'.length = c.tstr →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1P t1' ⋆
        array64 dSlot0 d' ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3' ⋆
        (array64 cert cs ⋆ T45)) m' → Q (0#64, ()) m' :=
    fun ms' fs' t0' t1' d' t3' m' hml hfl h0 h1 h2 h3 hm' => by
      obtain ⟨ts', hts', hm''⟩ := hRejoin ms' fs' t0' t1' d' t3' m' h0 h1 h2 h3 hm'
      exact hFail0 ms' fs' ts' m' hml hfl hts' hm''
  fsteps_straight
  dsimp only [dSlot0] at hRejoin hFailT
  generalize tmp + (2#64 * (capBv + 2#64)) * 8#64 = dSlot at hTmpSp hRejoin hFailT ⊢
  apply wp_call_of_spec; apply hRead
  dsimp only [sbnReadSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨cs, ms1, t2, array64 facts fs ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆ array64 tmp3P t3 ⋆
      T45, hcw, hcsLt, hms1L, hms1Off.symm ▸ hoffLt, hcml.symm ▸ c.hml1, hcml.symm ▸ c.hml64,
    hcml.symm ▸ ht2L.symm ▸ c.htstr ▸ c.hmlTstr,
    ht2L.symm ▸ c.htstr ▸ Nat.lt_of_le_of_lt c.htstrLe (d_true rfl),
    by rw [hTmpSp] at hm1; dsimp only [T45]; clear hm hmM hmC; fperm hm1, ?_⟩
  clear hm hmM hmC hm1; intro r1 ms2 dXs m2 hr1 hms2L hdL hm2 hRdOk
  have hm2Re : (array64 mPtr ms2 ⋆ array64 facts fs ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3 ⋆
      (array64 cert cs ⋆ T45)) m2 := by
    dsimp only [tmp3P, T45] at hm2 ⊢; fperm hm2
  have ht0LC : t0.length = c.tstr := ht0L.trans c.htstr.symm
  have ht1LC : t1.length = c.tstr := ht1L.trans c.htstr.symm
  have hdLC : dXs.length = c.tstr := hdL.trans (ht2L.trans c.htstr.symm)
  have ht3LC : t3.length = c.tstr := ht3L.trans c.htstr.symm
  have fail2 := hFailT ms2 fs t0 t1 dXs t3 m2 hms2L rfl ht0LC ht1LC hdLC ht3LC hm2Re
  have hd2 : 2 ≤ dXs.length := hdLC.symm ▸ div_tstr_ge2 c
  clear hm2
  fguard_ok fail2 => hr1Ne
  have hm2D : (array64 dSlot dXs ⋆ (array64 mPtr ms2 ⋆ array64 facts fs ⋆ array64 tmp t0 ⋆
      array64 tmp1P t1 ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3 ⋆
      (array64 cert cs ⋆ T45))) m2 := by fperm hm2Re
  fsteps_straight; refine div_wp_load_imm 1 hm2D (Nat.lt_of_lt_of_le (d_true rfl : 1 < 2) hd2) ?_
  fsteps_straight; refine div_wp_load_imm 0 hm2D (Nat.lt_of_lt_of_le (d_true rfl : 0 < 2) hd2) ?_
  fguard_ok fail2 => hd0Z
  fguard_ok fail2 => hd1Ne
  clear hm2D
  rcases hRdOk (bv64_eq1 hr1 hr1Ne) with ⟨hms2P1, hoff2Gt, hoff2Le, hdWf⟩
  rw [← hcml] at hdWf
  have hms2Pres : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms.getD k 0#64 :=
    fun k hk h10 => (hms2P1 k hk h10).trans (hms1Pres k hk h10)
  have hdnPos : 0 < (dXs.getD 1 0#64).toNat := bv64_toNat_pos_of_ne hd1Ne
  rcases decodeSbnAt_eq_of_wf dXs c.maxLimbs hdWf with ⟨_, hdnLe, _, _, _, _⟩
  rcases sbnSlot_msb_nz dXs c.maxLimbs hdWf hdnPos with ⟨hdMsb, hdMagPos, _⟩
  let dnBv := dXs.getD 1 0#64; let dVal := limbsVal ((dXs.drop 2).take dnBv.toNat)
  have hfsLC : fs.length = c.maxFacts * c.fstr := by rw [hfsL, ← hcmf, ← hcfstr]
  rcases bn_fact_base_bounds srcIdBv (ms.getD 7 0#64) c fs.length hcfstr.symm
    (Nat.lt_trans hsrcLt hnfLt) hfsLC with ⟨hsbBv, hsbLt, hsbBnd⟩
  rcases bn_fact_base_bounds (ms.getD 1 0#64) (ms.getD 7 0#64) c fs.length hcfstr.symm
    (hcnf ▸ hnfLt) hfsLC with ⟨hdbBv, hdbLt, hdbBnd⟩
  rw [← hcnf] at hdbBv hdbLt hdbBnd
  fsteps_straight
  generalize hsbase : srcIdBv * ms.getD 7 0#64 = sbaseBv at hsbBv ⊢
  generalize hdbase : ms.getD 1 0#64 * ms.getD 7 0#64 = dbaseBv at hdbBv ⊢
  have hsrcLtFs : srcId * c.fstr < fs.length := div_lt_of_add_le hsbBnd (div_fstr_pos c)
  refine wp_load_array64_at (p := facts) (idxBv := sbaseBv) (xs := fs) (idx := srcId * c.fstr)
    (R := array64 mPtr ms2 ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3 ⋆
      (array64 cert cs ⋆ T45))
    hsbBv hsrcLtFs hsbLt (by fperm hm2Re) ?_
  refine wp_ugt_imm_jnz (fun _ => fail2) (fun hskLe => ?_)
  change (fs.getD (srcId * c.fstr) 0#64).toNat ≤ 2 at hskLe
  have hfWfAllC : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i := by
    rw [hcnv, hcnf, hcml, hcss, hcfstr]; exact hfWfAll
  refine lia_ceildiv_bn_after_kind hTrim hCopy hAddOne hDivMod c
    (mPtr := mPtr) (facts := facts) (tmp := tmp) (tmp1P := tmp1P) (dSlot := dSlot)
    (tsBv := capBv + 2#64) (nVarsBv := ms.getD 0 0#64) (nfBv := ms.getD 1 0#64)
    (maxLimbsBv := ms.getD 5 0#64) (ssBv := ms.getD 6 0#64)
    (sbaseBv := sbaseBv) (dbaseBv := dbaseBv) (dnBv := dnBv)
    (skind := fs.getD (srcId * c.fstr) 0#64)
    (ms0 := ms) (ms2 := ms2) (fs0 := fs) (t0 := t0) (t1 := t1) (dXs := dXs) (t3 := t3)
    (R := array64 cert cs ⋆ T45)
    hcnv.symm rfl hcnf.symm hcml.symm hcss.symm hsbBv hdbBv rfl hskLe hsrcLt hnfLt
    hmsL hms2L hms2Pres hfsLC ht0LC ht1LC hdLC ht3LC rfl hdnPos hdnLe hdMsb rfl hdMagPos
    hfWfAllC hm2Re
    (fun fs' t0' t1' t3' m' hfl h0 h1 h3 hm' =>
      hFailT ms2 fs' t0' t1' dXs t3' m' hms2L hfl h0 h1 hdLC h3 hm')
    (fun ms3 fsE t0E t1E t3E mF hms3L hfsEL ht0EL ht1EL ht3EL hmF hSame hSp hNf hOff3
      hPresDec hPresWf hESnd => by
      rcases hRejoin ms3 fsE t0E t1E dXs t3E mF ht0EL ht1EL hdLC ht3EL hmF with ⟨ts', hts', hmF'⟩
      refine hQ 1#64 ms3 fsE ts' mF (Or.inr rfl) hms3L hfsEL hts' hmF'
        fun _ => ⟨hSame, hSp, hNf, hcnf ▸ hcmf ▸ hnfLt,
          by rw [hOff3]; dsimp only [ms1] at hoff2Gt; rw [hms1Off] at hoff2Gt
             exact Nat.le_of_lt (Nat.lt_of_succ_lt hoff2Gt),
          hOff3.symm ▸ hoff2Le,
          by rw [← hcnv, ← hcnf, ← hcss, ← hcfstr]; exact hPresDec,
          by rw [← hcnv, ← hcnf, ← hcml, ← hcss, ← hcfstr]; exact hPresWf,
          by rw [← hcnv, ← hcnf, ← hcss, ← hcfstr]; exact fun ctx hAll =>
            hESnd ctx (hAll srcId hsrcLt)⟩)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
