/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CscHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Csc.ParseAndEntry`: `BWN2` Parser & `canon3BufAbi` Entrypoint WP Proofs (`<= std3`)

Verifies the `BWN2` sparse CSC wire parser and top-level `canon3BufAbi` byte entrypoint:
1. `bwen_csc_parse_prob_bytes_wp`: zero-copy `BWN2` parser with bidirectional `CscProbMem` ↔ `bytes`
   framing via `CscHelpers.bwn2_probBuf_split`.
2. `bwen_csc_check_bytes_wp`: top-level `canon3BufAbi` sparse CSC checker producing
   `BwenCscCheckBytesWitness pb cb wb'` on return code `1#64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Csc.ParseAndEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.CscChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.CscSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CscHelpers
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Pure Arithmetic, Separation, & Direct WP Micro-Helpers -/

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem le_pow64_of_lt_pow60 {k : Nat} (h : k < 2 ^ 60) : k ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.le_of_lt h) (by decide)

private theorem lt_pow64_of_lt_pow60 {k : Nat} (h : k < 2 ^ 60) : k < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (by decide)

private theorem mul8_div8_eq {k : Nat} (h8 : k % 8 = 0) : 8 * (k / 8) = k := by
  have h := Nat.div_add_mod k 8
  rw [h8, Nat.add_zero] at h
  exact h

private theorem div8_mul8_eq {k : Nat} (h8 : k % 8 = 0) : (k / 8) * 8 = k := by
  rw [Nat.mul_comm]; exact mul8_div8_eq h8

private theorem div8_ge_of_not_lt {k m : Nat} (h8 : k % 8 = 0) (hge : ¬(k < 8 * m)) :
    m ≤ k / 8 := by
  have h1 : 8 * m ≤ 8 * (k / 8) := by rw [mul8_div8_eq h8]; exact Nat.le_of_not_lt hge
  exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 8)

private theorem le_bwenAlign8 (x : Nat) : x ≤ bwenAlign8 x := by
  unfold bwenAlign8
  have h := Nat.div_add_mod (x + 7) 8
  have hm : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide : 0 < 8))
  rw [Nat.mul_comm]
  exact Nat.le_of_add_le_add_right
    (Nat.le_trans (Nat.le_of_eq h.symm) (Nat.add_le_add_left hm _))

private theorem le_two_mul_align8_div8 (k : Nat) : k ≤ 2 * (bwenAlign8 (k * 4) / 8) := by
  have h1 : k * 4 ≤ bwenAlign8 (k * 4) := le_bwenAlign8 (k * 4)
  rw [← bwenAlign8_div8_mul8 (k * 4)] at h1
  have h2 : 4 * k ≤ 4 * (2 * (bwenAlign8 (k * 4) / 8)) := by
    rw [Nat.mul_comm 4 k, ← Nat.mul_assoc, Nat.mul_comm (4 * 2)]
    exact h1
  exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 4)

private theorem take_drop_len {α : Type} {xs : List α} {off k : Nat} (h : off + k ≤ xs.length) :
    ((xs.drop off).take k).length = k := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]

private theorem unpack_take_len {xs : List (BitVec 64)} {off w k : Nat}
    (hw : off + w ≤ xs.length) (hk : k ≤ 2 * w) :
    ((unpackU64ToU32 ((xs.drop off).take w)).take k).length = k := by
  rw [List.length_take, unpackU64ToU32_length, take_drop_len hw, Nat.min_eq_left hk]

private theorem add_le_right_of_sum {a b c d : Nat} (h : a + b + c ≤ d) : a + b ≤ d :=
  Nat.le_trans (Nat.le_add_right _ c) h

private theorem bv64_mul8 (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm x.toNat 8]

private theorem bv64_add8 (a b : Nat) :
    BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) = BitVec.ofNat 64 (8 * (a + b)) := by
  rw [← BitVec.ofNat_add, ← Nat.mul_add]

private theorem bv64_eq_of_bne_false {a b : BitVec 64} (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans h)

private theorem bv64_bne_false_of_eq {a b : BitVec 64} (h : a = b) : (a != b) = false := by
  rw [h]; simp only [bne, beq_self_eq_true, Bool.not_true]

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem wp_group_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [] → Expr Val Cont rs}
    {body : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], (∀ m', wp Γ Q X (cont ()) m' → J () m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun m' hm' => hJ () m' hm')

private theorem wp_group_1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {cont : Tup Val [t] → Expr Val Cont rs}
    {body : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t], (∀ v m', wp Γ Q X (cont (v, ())) m' → J (v, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v m' hm' => hJ (v, ()) m' hm')

private theorem wp_ld_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_st_i64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_st_f64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} (i : Nat)
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem sep_swap_2 {A B C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_pull_r3 {A B C D : Mem 64 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ D))) = (C ⋆ (A ⋆ (B ⋆ D))) := by
  rw [sep_swap_2 (A := B) (B := C), sep_swap_2 (A := A) (B := C)]

private theorem sep_pull_r4 {A B C D R : Mem 64 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) = (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) := by
  rw [sep_pull_r3 (A := B) (B := C) (C := D), sep_swap_2 (A := A) (B := D)]

private theorem sep_pull_r5 {A B C D E R : Mem 64 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) = (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) := by
  rw [sep_pull_r4 (A := B) (B := C) (C := D) (D := E), sep_swap_2 (A := A) (B := E)]

private theorem sep_pull_r6 {A B C D E F R : Mem 64 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) = (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) := by
  rw [sep_pull_r5 (A := B) (B := C) (C := D) (D := E) (E := F), sep_swap_2 (A := A) (B := F)]

private theorem sep_pull_r7 {A B C D E F G R : Mem 64 → Prop} :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ R))))))) =
      (G ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R))))))) := by
  rw [sep_pull_r6 (A := B) (B := C) (C := D) (D := E) (E := F) (F := G),
    sep_swap_2 (A := A) (B := G)]

private theorem sep_pull_l4_r {A B C D E : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) = (D ⋆ (A ⋆ B ⋆ C ⋆ E)) := by
  rw [sep_assoc (A ⋆ B ⋆ C) D E, sep_comm (A ⋆ B ⋆ C) (D ⋆ E),
    sep_assoc D E (A ⋆ B ⋆ C), sep_comm E (A ⋆ B ⋆ C)]

private theorem sep_w8_split {P C H T R : Mem 64 → Prop} :
    (P ⋆ C ⋆ (H ⋆ T) ⋆ R) = (H ⋆ (P ⋆ C ⋆ T ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_pull_r3 (A := P) (B := C) (C := H)]

private theorem sep_pack_no_theta {PR BT W2 O TH R0 H TL CH R : Mem 64 → Prop} :
    (PR ⋆ BT ⋆ W2 ⋆ O ⋆ (TH ⋆ (R0 ⋆ H ⋆ TL ⋆ CH ⋆ R))) =
      (H ⋆ (O ⋆ ((PR ⋆ R0) ⋆ ((W2 ⋆ TH ⋆ TL) ⋆ ((CH ⋆ BT) ⋆ R))))) := by
  simp only [sep_assoc]
  rw [sep_pull_r7 (G := H)]; congr 1
  rw [sep_pull_r4 (D := O)]; congr 1; congr 1
  rw [sep_pull_r4 (D := R0)]; congr 1
  rw [← sep_pull_r5 (E := BT)]

private theorem sep_pack_has_theta {PR BT W2 O TC TH R0 H TL CH R : Mem 64 → Prop} :
    (PR ⋆ BT ⋆ W2 ⋆ O ⋆ (TC ⋆ (TH ⋆ (R0 ⋆ H ⋆ TL ⋆ CH ⋆ R)))) =
      (H ⋆ (O ⋆ ((PR ⋆ R0) ⋆ ((W2 ⋆ TH ⋆ TL) ⋆ ((CH ⋆ (BT ⋆ TC)) ⋆ R))))) := by
  simp only [sep_assoc]
  rw [sep_swap_2 (A := R0) (B := H), sep_pull_r7 (G := H)]; congr 1
  rw [sep_pull_r4 (D := O)]; congr 1; congr 1
  rw [sep_pull_r5 (E := R0)]; congr 1
  rw [sep_swap_2 (A := BT) (B := W2)]; congr 1
  rw [sep_pull_r3 (C := TH)]; congr 1
  rw [sep_pull_r3 (C := TL)]; congr 1
  rw [sep_pull_r3 (C := CH)]

private theorem sep_mid_to_rejoin {H P PS C O A R : Mem 64 → Prop} :
    (H ⋆ ((C ⋆ (O ⋆ (A ⋆ R))) ⋆ (P ⋆ PS))) = (P ⋆ C ⋆ (H ⋆ PS ⋆ O ⋆ A) ⋆ R) := by
  simp only [sep_assoc]
  rw [sep_pull_r6 (F := P)]; congr 1
  rw [sep_swap_2 (A := H) (B := C)]; congr 1; congr 1
  rw [sep_comm R PS, sep_pull_r3 (C := PS)]

private theorem sep_mid_to_rejoin2 {H P PS C O A R : Mem 64 → Prop} :
    (H ⋆ (P ⋆ PS ⋆ (C ⋆ (O ⋆ (A ⋆ R))))) = (P ⋆ C ⋆ (H ⋆ PS ⋆ O ⋆ A) ⋆ R) := by
  simp only [sep_assoc]
  rw [sep_swap_2 (A := H) (B := P)]; congr 1
  rw [sep_pull_r3 (C := C)]

private theorem sep_mid_to_post {H P PS CH BT O A R : Mem 64 → Prop} :
    (H ⋆ (P ⋆ PS ⋆ ((CH ⋆ BT) ⋆ (O ⋆ (A ⋆ R))))) =
      (P ⋆ (CH ⋆ (BT ⋆ (H ⋆ (PS ⋆ (O ⋆ (A ⋆ R))))))) := by
  simp only [sep_assoc]
  rw [sep_swap_2 (A := H) (B := P)]; congr 1
  rw [sep_pull_r3 (C := CH)]; congr 1
  rw [sep_pull_r3 (C := BT)]

private theorem sep_post_to_split {P CH BT H PS O A R : Mem 64 → Prop} :
    (P ⋆ (CH ⋆ (BT ⋆ (H ⋆ (PS ⋆ (O ⋆ (A ⋆ R))))))) =
      ((P ⋆ PS ⋆ emp) ⋆ (O ⋆ (H ⋆ (A ⋆ ((CH ⋆ BT) ⋆ R))))) := by
  rw [sep_emp]; simp only [sep_assoc]
  congr 1
  rw [sep_pull_r4 (D := PS)]; congr 1
  rw [sep_pull_r4 (D := O)]; congr 1
  rw [sep_pull_r3 (C := H)]; congr 1
  rw [sep_pull_r3 (C := A)]

private theorem sep_post_from_split {PR R0 O H W2 TH TL CB R : Mem 64 → Prop} :
    ((PR ⋆ R0) ⋆ (O ⋆ (H ⋆ ((W2 ⋆ TH ⋆ TL) ⋆ (CB ⋆ R))))) =
      (O ⋆ (H ⋆ ((PR ⋆ R0) ⋆ ((W2 ⋆ TH ⋆ TL) ⋆ (CB ⋆ R))))) := by
  rw [sep_swap_2 (A := PR ⋆ R0) (B := O), sep_swap_2 (A := PR ⋆ R0) (B := H)]

private theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  induction xs with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 w.toInt ++ bytes64 (t ++ ys) =
      (Int.toBytes 8 w.toInt ++ bytes64 t) ++ bytes64 ys
    rw [ih, List.append_assoc]

private theorem and7_right_of_or (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b &&& 7#64 = 0#64 := by
  ext i hi
  have hi' := congrArg (fun x : BitVec 64 => x[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hi' ⊢
  cases hb : b[i] <;> cases h7 : (7#64 : BitVec 64)[i] <;>
    simp only [hb, h7, Bool.and_false, Bool.and_true, Bool.or_true, Bool.or_false] at hi' ⊢ <;>
    first | rfl | exact hi'

private theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat (and7_right_of_or a b h)
  rw [BitVec.toNat_and] at h1
  have h2 := Nat.and_two_pow_sub_one_eq_mod b.toNat 3
  exact h2.symm.trans h1

private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem list_take2_eq (ws : List (BitVec 64)) (h : 2 ≤ ws.length) :
    ws.take 2 = [ws.getD 0 0#64, ws.getD 1 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _⟩⟩ <;> simp_all

private theorem valid_dims_of_bwen2ProbBytesSize_ne_zero {n p ng nnz : Nat}
    (h : bwen2ProbBytesSize n p ng nnz ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p ∧ nnz ≤ n * p := by
  unfold bwen2ProbBytesSize at h
  split at h
  · exact absurd rfl h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnot
    obtain ⟨⟨⟨⟨⟨hn0, hp0⟩, hnM⟩, hpM⟩, hngP⟩, hnnz⟩ := hnot
    exact ⟨Nat.pos_of_ne_zero hn0, Nat.le_of_not_lt hnM,
      Nat.pos_of_ne_zero hp0, Nat.le_of_not_lt hpM,
      Nat.le_of_not_lt hngP, Nat.le_of_not_lt hnnz⟩

private theorem bwenAlign8_bv_eq' (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hle : bwenAlign8 x.toNat ≤ x.toNat + 7 := by
    unfold bwenAlign8; rw [Nat.mul_comm]; exact Nat.mul_div_le (x.toNat + 7) 8
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hx)]

private theorem dim_add1_lt64 {k : Nat} (hk : k ≤ bwenMaxDim) : k + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right hk 1) (by decide)

private theorem mul4_lt64 {k : Nat} (hk : k ≤ bwenMaxDim * bwenMaxDim) : k * 4 + 7 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hk) 7) (by decide)

private theorem align8_ofNat_eq (x : Nat) :
    BitVec.ofNat 64 (bwenAlign8 x) = BitVec.ofNat 64 (8 * (bwenAlign8 x / 8)) := by
  rw [Nat.mul_comm 8, bwenAlign8_div8_mul8]

private theorem bwen2Prob_ptrs_core (bufPtr nW pW nnzW : BitVec 64)
    (hnM : nW.toNat ≤ bwenMaxDim) (hpM : pW.toNat ≤ bwenMaxDim)
    (hnnzLe : nnzW.toNat ≤ nW.toNat * pW.toNat) :
    let n := nW.toNat; let p := pW.toNat; let nnz := nnzW.toNat
    let aR := (nnzW * 4#64 + 7#64) &&& ~~~7#64
    let oRow := 64#64 + (pW + 1#64) * 8#64
    let oVal := oRow + aR
    let oY := oVal + nnzW * 8#64
    let oLp := oY + nW * 8#64
    let oLn := oLp + pW * 8#64
    let oRho := oLn + pW * 8#64
    let oLo := oRho + pW * 8#64
    let oHi := oLo + pW * 8#64
    let oGp := oHi + pW * 8#64
    let offRow := 8 + (p + 1)
    let offVal := offRow + bwenAlign8 (nnz * 4) / 8
    let offY := offVal + nnz
    let offLp := offY + n
    let offLn := offLp + p
    let offRho := offLn + p
    let offLo := offRho + p
    let offHi := offLo + p
    let offGp := offHi + p
    bufPtr + 64#64 = bufPtr + BitVec.ofNat 64 (8 * 8) ∧
    bufPtr + oRow = bufPtr + BitVec.ofNat 64 (8 * offRow) ∧
    bufPtr + oVal = bufPtr + BitVec.ofNat 64 (8 * offVal) ∧
    bufPtr + oY = bufPtr + BitVec.ofNat 64 (8 * offY) ∧
    bufPtr + oLp = bufPtr + BitVec.ofNat 64 (8 * offLp) ∧
    bufPtr + oLn = bufPtr + BitVec.ofNat 64 (8 * offLn) ∧
    bufPtr + oRho = bufPtr + BitVec.ofNat 64 (8 * offRho) ∧
    bufPtr + oLo = bufPtr + BitVec.ofNat 64 (8 * offLo) ∧
    bufPtr + oHi = bufPtr + BitVec.ofNat 64 (8 * offHi) ∧
    bufPtr + oGp = bufPtr + BitVec.ofNat 64 (8 * offGp) := by
  have hnnzM : nnzW.toNat ≤ bwenMaxDim * bwenMaxDim :=
    Nat.le_trans hnnzLe (Nat.mul_le_mul hnM hpM)
  have hnnz4lt : nnzW.toNat * 4 + 7 < 2 ^ 64 := mul4_lt64 hnnzM
  have hnnz4 : (nnzW * 4#64).toNat = nnzW.toNat * 4 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) hnnz4lt)
  have haR : ((nnzW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (8 * (bwenAlign8 (nnzW.toNat * 4) / 8)) := by
    rw [bwenAlign8_bv_eq' _ (hnnz4 ▸ hnnz4lt), hnnz4, align8_ofNat_eq]
  have hp1 : (pW + 1#64) * 8#64 = BitVec.ofNat 64 (8 * (pW.toNat + 1)) := by
    rw [bv64_mul8, bv64_add_toNat pW 1#64 (dim_add1_lt64 hpM)]; rfl
  have hoRow : 64#64 + (pW + 1#64) * 8#64 = BitVec.ofNat 64 (8 * (8 + (pW.toNat + 1))) := by
    rw [hp1]; exact bv64_add8 8 (pW.toNat + 1)
  have hoVal : 64#64 + (pW + 1#64) * 8#64 + ((nnzW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (8 * (8 + (pW.toNat + 1) + bwenAlign8 (nnzW.toNat * 4) / 8)) := by
    rw [hoRow, haR, bv64_add8]
  have step : ∀ (k : BitVec 64) (a b : BitVec 64) (m : Nat),
      a = BitVec.ofNat 64 (8 * m) → b = k * 8#64 →
      a + b = BitVec.ofNat 64 (8 * (m + k.toNat)) := fun k a b m ha hb => by
    rw [ha, hb, bv64_mul8, bv64_add8]
  have hoY := step nnzW _ _ _ hoVal rfl
  have hoLp := step nW _ _ _ hoY rfl
  have hoLn := step pW _ _ _ hoLp rfl
  have hoRho := step pW _ _ _ hoLn rfl
  have hoLo := step pW _ _ _ hoRho rfl
  have hoHi := step pW _ _ _ hoLo rfl
  have hoGp := step pW _ _ _ hoHi rfl
  exact ⟨rfl, congrArg (bufPtr + ·) hoRow, congrArg (bufPtr + ·) hoVal,
    congrArg (bufPtr + ·) hoY, congrArg (bufPtr + ·) hoLp, congrArg (bufPtr + ·) hoLn,
    congrArg (bufPtr + ·) hoRho, congrArg (bufPtr + ·) hoLo, congrArg (bufPtr + ·) hoHi,
    congrArg (bufPtr + ·) hoGp⟩

private theorem bwen2Prob_ptrs_grp (bufPtr nW pW ngW nnzW : BitVec 64)
    (hnM : nW.toNat ≤ bwenMaxDim) (hpM : pW.toNat ≤ bwenMaxDim)
    (hngM : ngW.toNat ≤ bwenMaxDim) (hnnzLe : nnzW.toNat ≤ nW.toNat * pW.toNat) :
    let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat; let nnz := nnzW.toNat
    let aR := (nnzW * 4#64 + 7#64) &&& ~~~7#64
    let oGp := 64#64 + (pW + 1#64) * 8#64 + aR + nnzW * 8#64 + nW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64
    let a1 := ((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64
    let a2 := (ngW * 4#64 + 7#64) &&& ~~~7#64
    let offGp := 8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p
    let offGk := offGp + bwenAlign8 ((ng + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 (ng * 4) / 8
    bufPtr + (oGp + a1) = bufPtr + BitVec.ofNat 64 (8 * offGk) ∧
    bufPtr + (oGp + a1 + a2) = bufPtr + BitVec.ofNat 64 (8 * offGw) := by
  have hoGp :
      64#64 + (pW + 1#64) * 8#64 + ((nnzW * 4#64 + 7#64) &&& ~~~7#64) +
        nnzW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 =
      BitVec.ofNat 64 (8 * (8 + (pW.toNat + 1) + bwenAlign8 (nnzW.toNat * 4) / 8 +
        nnzW.toNat + nW.toNat + pW.toNat + pW.toNat + pW.toNat + pW.toNat + pW.toNat)) := by
    have h := (bwen2Prob_ptrs_core 0#64 nW pW nnzW hnM hpM hnnzLe).2.2.2.2.2.2.2.2.2
    simpa only [BitVec.zero_add] using h
  have h1lt : (ngW.toNat + 1) * 4 + 7 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) 7) (by decide)
  have h1 : ((ngW + 1#64) * 4#64).toNat = (ngW.toNat + 1) * 4 := by
    rw [BitVec.toNat_mul, bv64_add_toNat ngW 1#64 (dim_add1_lt64 hngM), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) h1lt)
  have ha1 : (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (8 * (bwenAlign8 ((ngW.toNat + 1) * 4) / 8)) := by
    rw [bwenAlign8_bv_eq' _ (h1 ▸ h1lt), h1, align8_ofNat_eq]
  have h2lt : ngW.toNat * 4 + 7 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hngM) 7) (by decide)
  have h2 : (ngW * 4#64).toNat = ngW.toNat * 4 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) h2lt)
  have ha2 : ((ngW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (8 * (bwenAlign8 (ngW.toNat * 4) / 8)) := by
    rw [bwenAlign8_bv_eq' _ (h2 ▸ h2lt), h2, align8_ofNat_eq]
  have hGk :
      64#64 + (pW + 1#64) * 8#64 + ((nnzW * 4#64 + 7#64) &&& ~~~7#64) +
        nnzW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 +
        (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (8 * (8 + (pW.toNat + 1) + bwenAlign8 (nnzW.toNat * 4) / 8 +
        nnzW.toNat + nW.toNat + pW.toNat + pW.toNat + pW.toNat + pW.toNat + pW.toNat +
        bwenAlign8 ((ngW.toNat + 1) * 4) / 8)) := by
    rw [hoGp, ha1, bv64_add8]
  have hGw :
      64#64 + (pW + 1#64) * 8#64 + ((nnzW * 4#64 + 7#64) &&& ~~~7#64) +
        nnzW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 + pW * 8#64 +
        (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) + ((ngW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (8 * (8 + (pW.toNat + 1) + bwenAlign8 (nnzW.toNat * 4) / 8 +
        nnzW.toNat + nW.toNat + pW.toNat + pW.toNat + pW.toNat + pW.toNat + pW.toNat +
        bwenAlign8 ((ngW.toNat + 1) * 4) / 8 + bwenAlign8 (ngW.toNat * 4) / 8)) := by
    rw [hGk, ha2, bv64_add8]
  exact ⟨congrArg (bufPtr + ·) hGk, congrArg (bufPtr + ·) hGw⟩

private def bwenCscProbOfList (ws : List (BitVec 64)) : BwenCscProbStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64,
   ws.getD 12 0#64, ws.getD 13 0#64, ws.getD 14 0#64, ws.getD 15 0#64⟩

private theorem bwenCscProbOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 16) :
    (bwenCscProbOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨w13, _ | ⟨w14,
    _ | ⟨w15, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenCscProbOfList, BwenCscProbStruct.toWords]

private def bwenCertOutOfList (ws : List (BitVec 64)) : BwenCertOutStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64, ws.getD 8 0#64⟩

private theorem bwenCertOutOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 9) :
    (bwenCertOutOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [bwenCertOutOfList, BwenCertOutStruct.toWords]

private theorem bwenCscProbStruct_toWords_length (s : BwenCscProbStruct) :
    s.toWords.length = 16 := rfl

private theorem mul8_base_eq (n p nnz : Nat) :
    (8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p) * 8 =
      64 + (p + 1) * 8 + bwenAlign8 (nnz * 4) + nnz * 8 + n * 8 + p * 40 := by
  have h5p : p * 8 + (p * 8 + (p * 8 + (p * 8 + p * 8))) = p * 40 := by
    simp only [← Nat.mul_add]
  simp only [Nat.add_mul, bwenAlign8_div8_mul8, Nat.add_assoc, h5p]

private theorem parsedCscProbLayout_buf_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenCscProbStruct} {pb : CscProbBufs}
    (hlay : ParsedCscProbLayout bufPtr pws ps pb) :
    pb.colPtrWs.length = ps.p.toNat + 1 ∧
    pb.rowIdxWs.length = ps.nnz.toNat ∧
    pb.valsWs.length = ps.nnz.toNat ∧
    pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧ pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧ pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hnnzLe, hsz, _,
    _, _, _, _, _, _, _, _, _, hcolW, hrowW, hvalW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  rw [bwen2ProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP hnnzLe] at hsz
  dsimp only [bwen2WireHdrBytes] at hsz
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat; let nnz := ps.nnz.toNat
  let baseW := 8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p + p
  have hbaseMul : baseW * 8 =
      64 + (p + 1) * 8 + bwenAlign8 (nnz * 4) + nnz * 8 + n * 8 + p * 40 :=
    mul8_base_eq n p nnz
  have hbaseLe : baseW ≤ pws.length := by
    have hmul : baseW * 8 ≤ pws.length * 8 := by
      rw [hbaseMul, ← hsz]
      by_cases h0 : ps.nGroups.toNat > 0
      · simp only [h0, ↓reduceIte]
        exact Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      · simp only [h0, ↓reduceIte]; exact Nat.le_refl _
    exact Nat.le_of_mul_le_mul_right hmul (by decide : 0 < 8)
  have hhiLe : (8 + (p + 1) + bwenAlign8 (nnz * 4) / 8 + nnz + n + p + p + p + p) + p ≤
      pws.length := hbaseLe
  have hloLe := add_le_right_of_sum hhiLe
  have hrhoLe := add_le_right_of_sum hloLe
  have hlnLe := add_le_right_of_sum hrhoLe
  have hlpLe := add_le_right_of_sum hlnLe
  have hyLe := add_le_right_of_sum hlpLe
  have hvalLe := add_le_right_of_sum hyLe
  have hrowLe := add_le_right_of_sum hvalLe
  have hcolLe := add_le_right_of_sum hrowLe
  refine ⟨hcolW ▸ take_drop_len hcolLe,
    hrowW ▸ unpack_take_len hrowLe (le_two_mul_align8_div8 nnz),
    hvalW ▸ take_drop_len hvalLe, hyW ▸ take_drop_len hyLe,
    hlpW ▸ take_drop_len hlpLe, hlnW ▸ take_drop_len hlnLe,
    hrhoW ▸ take_drop_len hrhoLe, hloW ▸ take_drop_len hloLe,
    hhiW ▸ take_drop_len hhiLe, fun hpos _ => ?_⟩
  obtain ⟨_, _, _, hgpW, hgkW, hgwW⟩ := hgPos hpos
  simp only [hpos, ↓reduceIte] at hsz
  have htotEq : (baseW + bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8 + ng) * 8 =
      pws.length * 8 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, hbaseMul,
      bwenAlign8_div8_mul8, bwenAlign8_div8_mul8]
    exact hsz
  have hgwLe : (baseW + bwenAlign8 ((ng + 1) * 4) / 8 + bwenAlign8 (ng * 4) / 8) + ng ≤
      pws.length := Nat.le_of_eq (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) htotEq)
  have hgkLe := add_le_right_of_sum hgwLe
  have hgpLe := add_le_right_of_sum hgkLe
  exact ⟨hgpW ▸ unpack_take_len hgpLe (le_two_mul_align8_div8 (ng + 1)),
    hgkW ▸ unpack_take_len hgkLe (le_two_mul_align8_div8 ng),
    hgwW ▸ take_drop_len hgwLe⟩

private theorem work_split33 (w : BitVec 64) (rest8 : List (BitVec 64)) (h25 : 25 ≤ rest8.length) :
    array64 (w + 64#64) rest8 =
      (BwenCscProbMem (w + 64#64) (bwenCscProbOfList (rest8.take 16)) ⋆
        BwenCertOutMem (w + 192#64) (bwenCertOutOfList ((rest8.drop 16).take 9)) ⋆
        array64 (w + 264#64) (rest8.drop 25)) := by
  have h16le : 16 ≤ rest8.length := Nat.le_trans (by decide : 16 ≤ 25) h25
  have h16 : (rest8.take 16).length = 16 := List.length_take_of_le h16le
  have h9le : 9 ≤ (rest8.drop 16).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' h25
  have h9 : ((rest8.drop 16).take 9).length = 9 := List.length_take_of_le h9le
  rw [array64_split_at (w + 64#64) rest8 16 h16le,
    array64_split_at (w + 64#64 + BitVec.ofNat 64 (8 * 16)) (rest8.drop 16) 9 h9le,
    List.drop_drop]
  have ha1 : w + 64#64 + BitVec.ofNat 64 (8 * 16) = w + 192#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : w + 192#64 + BitVec.ofNat 64 (8 * 9) = w + 264#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2]; dsimp only [BwenCscProbMem, BwenCertOutMem]
  rw [bwenCscProbOfList_toWords h16, bwenCertOutOfList_toWords h9, ← sep_assoc]

private theorem work_join33 (w : BitVec 64) (hdrWs : List (BitVec 64))
    (ps' : BwenCscProbStruct) (out' : BwenCertOutStruct) (rest33' : List (BitVec 64))
    (hhdr : hdrWs.length = 8) (h8len : 8 * (33 + rest33'.length) ≤ 2 ^ 64) :
    (array64 w hdrWs ⋆ BwenCscProbMem (w + 64#64) ps' ⋆
      BwenCertOutMem (w + 192#64) out' ⋆ array64 (w + 264#64) rest33') =
    bytes w (bytes64 (hdrWs ++ ps'.toWords ++ out'.toWords ++ rest33')) := by
  have hlen : (hdrWs ++ ps'.toWords ++ out'.toWords ++ rest33').length = 33 + rest33'.length := by
    simp only [List.length_append, hhdr, bwenCscProbStruct_toWords_length,
      bwenCertOutStruct_toWords_length]
  rw [← array64_eq_bytes w _ (hlen ▸ h8len)]
  dsimp only [BwenCscProbMem, BwenCertOutMem]
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, hhdr, bwenCscProbStruct_toWords_length,
    bwenCertOutStruct_toWords_length]

private theorem work_split3n (w : BitVec 64) (rest33 : List (BitVec 64)) (n : Nat)
    (h3n : 3 * n ≤ rest33.length) :
    array64 (w + 264#64) rest33 =
      (array64 (w + 264#64) (rest33.take (2 * n)) ⋆
        array64 (w + 264#64 + BitVec.ofNat 64 (8 * (2 * n))) ((rest33.drop (2 * n)).take n) ⋆
        array64 (w + 264#64 + BitVec.ofNat 64 (8 * (3 * n))) (rest33.drop (3 * n))) := by
  have h23 : 2 * n + n = 3 * n := (Nat.succ_mul 2 n).symm
  have h2n : 2 * n ≤ rest33.length := Nat.le_trans (Nat.mul_le_mul_right n (by decide)) h3n
  have hnD : n ≤ (rest33.drop (2 * n)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' (h23.symm ▸ h3n)
  have ha : w + 264#64 + BitVec.ofNat 64 (8 * (2 * n)) + BitVec.ofNat 64 (8 * n) =
      w + 264#64 + BitVec.ofNat 64 (8 * (3 * n)) := by
    rw [BitVec.add_assoc (w + 264#64), bv64_add8, h23]
  rw [array64_split_at (w + 264#64) rest33 (2 * n) h2n,
    array64_split_at (w + 264#64 + BitVec.ofNat 64 (8 * (2 * n))) (rest33.drop (2 * n)) n hnD,
    List.drop_drop, ha, h23, ← sep_assoc]

private theorem work_join3n (w : BitVec 64) (w2nWs thetaWs tailWs : List (BitVec 64)) (n : Nat)
    (hw2 : w2nWs.length = 2 * n) (hth : thetaWs.length = n) :
    (array64 (w + 264#64) w2nWs ⋆
      array64 (w + 264#64 + BitVec.ofNat 64 (8 * (2 * n))) thetaWs ⋆
      array64 (w + 264#64 + BitVec.ofNat 64 (8 * (3 * n))) tailWs) =
    array64 (w + 264#64) (w2nWs ++ thetaWs ++ tailWs) := by
  have h23 : 2 * n + n = 3 * n := (Nat.succ_mul 2 n).symm
  rw [array64_append, array64_append]
  simp only [List.length_append, hw2, hth, h23]

private theorem bytes64_take_hdr (hdrWs rest : List (BitVec 64)) (hhdr : hdrWs.length = 8) :
    (bytes64 (hdrWs ++ rest)).take bwenOutHdrBytes = bytes64 hdrWs := by
  rw [bytes64_append]
  have hlen : (bytes64 hdrWs).length = bwenOutHdrBytes := by rw [bytes64_length_eq, hhdr]; rfl
  rw [← hlen, List.take_left]

private theorem decodeCertWords_of_words {n p : Nat} {cws : List (BitVec 64)}
    (hlen : cws.length = 2 + p + if (cws.getD 1 0#64 &&& 1#64) != 0#64 then n else 0)
    (htolFin : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64)) :
    ∃ ci : CertInput, decodeCertWords n p cws = some ci ∧
      ci.tolBits = cws.getD 0 0#64 ∧ ci.betaBits = (cws.drop 2).take p := by
  unfold decodeCertWords
  have hge2 : ¬(cws.length < 2) := Nat.not_lt.mpr (by
    rw [hlen]; exact Nat.le_trans (Nat.le_add_right 2 p) (Nat.le_add_right _ _))
  have hne : ¬(cws.length ≠ 2 + p + if (cws.getD 1 0#64 &&& 1#64) != 0#64 then n else 0) :=
    fun hc => hc hlen
  have htol : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) :=
    ⟨htolFin, htolNN⟩
  simp only [hge2, hne, htol, ↓reduceIte]; exact ⟨_, rfl, rfl, rfl⟩

private theorem mk_bwenCscCheckBytesWitness {probPtr : BitVec 64}
    {pb cb : List UInt8} {pws cws rest : List (BitVec 64)}
    {ps : BwenCscProbStruct} {pbP : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {outC : BwenCertOutStruct}
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedCscProbLayout probPtr pws ps pbP)
    (hVal : ValidatedCscProb ps pbP M P)
    (hcLen : cws.length = 2 + ps.p.toNat +
      if (cws.getD 1 0#64 &&& 1#64) != 0#64 then ps.n.toNat else 0)
    (herr : outC.errCode = bwenErrOk)
    (hw : UnifiedCertWitness P ((cws.drop 2).take ps.p.toNat)
      (cws.getD 0 0#64) outC.D_lo outC.P_hi outC.gap_hi) :
    let ows := [1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
      outC.screenedCount, ps.n, ps.p]
    BwenCscCheckBytesWitness pb cb (bytes64 (ows ++ rest)) := by
  obtain ⟨P', hnE, hpE, hngE, hdecP, hXE, hYE, hCE, hGpE, hGkE⟩ :=
    decodeBwn2ProbWords_of_parsed_validated hLayout hVal
  have hw' := unifiedCertWitness_congr hnE hpE hngE hXE hYE hCE hGpE hGkE hw
  have hPn : P'.n = ps.n.toNat := hnE.trans hVal.hn.symm
  have hPp : P'.p = ps.p.toNat := hpE.trans hVal.hp.symm
  obtain ⟨ci, hdecC, htolE, hbetaE⟩ := decodeCertWords_of_words
    (n := P'.n) (p := P'.p) (by rw [hPn, hPp]; exact hcLen) hw'.2.1 hw'.2.2.1
  let ows := [1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
    outC.screenedCount, ps.n, ps.p]
  let hdr : OutHdr := ⟨1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
    outC.screenedCount, ps.n, ps.p⟩
  refine ⟨pws, cws, ows, P', ci, hdr, hpwsB, hdecP, hcwsB, hdecC,
    (bytes64_take_hdr ows rest rfl).symm, decodeOutHdr_of_words _ _ _ _ _ _ _ _ [],
    rfl, herr, hPn.symm, hPp.symm, ?_⟩
  rw [hbetaE, htolE, hPp]; exact hw'

private theorem rejoin_w8_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdrWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length) (hhl : hdrWs.length = 8)
    (hm' : (array64 workPtr hdrWs ⋆
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m') :
    Q (0#64, ()) m' := by
  have hlen : (hdrWs ++ wws.drop 8).length = wws.length := by
    rw [List.length_append, hhl, List.length_drop, Nat.add_sub_of_le h8]
  have h8eq : 8 * (hdrWs ++ wws.drop 8).length = wb.length := by
    rw [hlen, hwwsL, mul8_div8_eq hw8]
  refine hQ 0#64 (bytes64 (hdrWs ++ wws.drop 8)) m'
    (by rw [bytes64_length_eq, h8eq]) (Or.inl rfl) ?_ (fun h => nomatch h)
  rw [← array64_eq_bytes workPtr (hdrWs ++ wws.drop 8) (h8eq.symm ▸ le_pow64_of_lt_pow60 hwb60),
    array64_append workPtr hdrWs (wws.drop 8), hhl]
  exact sep_w8_split.symm ▸ hm'

private theorem rejoin_w33_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdrWs rest33' : List (BitVec 64)}
    {psP : BwenCscProbStruct} {out' : BwenCertOutStruct}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h33 : 33 ≤ wws.length)
    (hhl : hdrWs.length = 8) (hrl : rest33'.length = wws.length - 33)
    (hm' : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      (array64 workPtr hdrWs ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆
        BwenCertOutMem (workPtr + 192#64) out' ⋆ array64 (workPtr + 264#64) rest33') ⋆ R) m') :
    Q (0#64, ()) m' := by
  have h33add : 33 + rest33'.length = wws.length := by rw [hrl, Nat.add_sub_of_le h33]
  have h8eq : 8 * (33 + rest33'.length) = wb.length := by rw [h33add, hwwsL, mul8_div8_eq hw8]
  let ws' := hdrWs ++ psP.toWords ++ out'.toWords ++ rest33'
  have hwsL : ws'.length = 33 + rest33'.length := by
    dsimp only [ws']
    simp only [List.length_append, hhl, bwenCscProbStruct_toWords_length,
      bwenCertOutStruct_toWords_length]
  refine hQ 0#64 (bytes64 ws') m'
    (by rw [bytes64_length_eq, hwsL, h8eq]) (Or.inl rfl) ?_ (fun h => nomatch h)
  rw [← work_join33 workPtr hdrWs psP out' rest33' hhl (h8eq.symm ▸ le_pow64_of_lt_pow60 hwb60)]
  exact hm'

private theorem finish_csc_check_bytes {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws w2n' th' tailWs : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {out' : BwenCertOutStruct}
    {R Rtail0 : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} {okC : Bool}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h33 : 33 ≤ wws.length)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedCscProbLayout probPtr pws psP pbP)
    (hFromProb0 : ∀ m0, (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0 →
      (bytes probPtr (bytes64 pws) ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆ emp) m0)
    (hcLenIf : cws.length = 2 + psP.p.toNat +
      if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0)
    (hw2L : w2n'.length = 2 * psP.n.toNat) (hthL : th'.length = psP.n.toNat)
    (htailL : tailWs.length = (wws.length - 33) - 3 * psP.n.toNat)
    (h3nLe : 3 * psP.n.toNat ≤ wws.length - 33)
    (hm' : (array64 workPtr [if okC then 1#64 else 0#64, out'.D_lo, out'.P_hi, out'.gap_hi,
        out'.errCode, out'.screenedCount, psP.n, psP.p] ⋆
      (BwenCertOutMem (workPtr + 192#64) out' ⋆
        ((CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
          ((array64 (workPtr + 264#64) w2n' ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
          (bytes certPtr cb ⋆ R))))) m')
    (hok : okC = true → out'.errCode = bwenErrOk ∧
      ∃ (M : CscMat) (P : UnifiedProb), ValidatedCscProb psP pbP M P ∧
        UnifiedCertWitness P ((cws.drop 2).take psP.p.toNat)
          (cws.getD 0 0#64) out'.D_lo out'.P_hi out'.gap_hi) :
    Q (if okC then 1#64 else 0#64, ()) m' := by
  let hdrF : List (BitVec 64) :=
    [if okC then 1#64 else 0#64, out'.D_lo, out'.P_hi, out'.gap_hi,
      out'.errCode, out'.screenedCount, psP.n, psP.p]
  let rest33' := w2n' ++ th' ++ tailWs
  have hrl : rest33'.length = wws.length - 33 := by
    dsimp only [rest33']
    rw [List.length_append, List.length_append, hw2L, hthL, htailL,
      (Nat.succ_mul 2 psP.n.toNat).symm, Nat.add_sub_of_le h3nLe]
  have h33add : 33 + rest33'.length = wws.length := by rw [hrl, Nat.add_sub_of_le h33]
  have h8eq : 8 * (33 + rest33'.length) = wb.length := by rw [h33add, hwwsL, mul8_div8_eq hw8]
  let ws' := hdrF ++ psP.toWords ++ out'.toWords ++ rest33'
  have hwsL : ws'.length = 33 + rest33'.length := by
    dsimp only [ws', hdrF]
    simp only [List.length_append, List.length_cons, List.length_nil,
      bwenCscProbStruct_toWords_length, bwenCertOutStruct_toWords_length]
  refine hQ (if okC then 1#64 else 0#64) (bytes64 ws') m'
    (by rw [bytes64_length_eq, hwsL, h8eq]) (by cases okC <;> simp) ?_ ?_
  · rw [← work_join33 workPtr hdrF psP out' rest33' rfl (h8eq.symm ▸ le_pow64_of_lt_pow60 hwb60)]
    rw [work_join3n workPtr w2n' th' tailWs psP.n.toNat hw2L hthL] at hm'
    have hm1 : ((CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
        (array64 workPtr hdrF ⋆ (BwenCertOutMem (workPtr + 192#64) out' ⋆
          (array64 (workPtr + 264#64) rest33' ⋆ (bytes certPtr cb ⋆ R))))) m' :=
      sep_pull_r3 ▸ hm'
    have hm2 := sep_mono hFromProb0 hm1
    rw [hpwsB, sep_emp] at hm2
    have hfin : ((bytes probPtr pb ⋆ BwenCscProbMem (workPtr + 64#64) psP) ⋆
        (array64 workPtr hdrF ⋆ (BwenCertOutMem (workPtr + 192#64) out' ⋆
          (array64 (workPtr + 264#64) rest33' ⋆ (bytes certPtr cb ⋆ R))))) =
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆
          (array64 workPtr hdrF ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆
            BwenCertOutMem (workPtr + 192#64) out' ⋆ array64 (workPtr + 264#64) rest33') ⋆ R) := by
      let P0 := bytes probPtr pb; let C0 := bytes certPtr cb
      let H := array64 workPtr hdrF; let PS := BwenCscProbMem (workPtr + 64#64) psP
      let O := BwenCertOutMem (workPtr + 192#64) out'
      let A := array64 (workPtr + 264#64) rest33'
      change ((P0 ⋆ PS) ⋆ (H ⋆ (O ⋆ (A ⋆ (C0 ⋆ R))))) =
        (P0 ⋆ C0 ⋆ (H ⋆ PS ⋆ O ⋆ A) ⋆ R)
      rw [sep_assoc P0 PS, sep_swap_2 (A := PS) (B := H),
        ← sep_assoc H PS (O ⋆ (A ⋆ (C0 ⋆ R))), ← sep_assoc (H ⋆ PS) O (A ⋆ (C0 ⋆ R)),
        ← sep_assoc (H ⋆ PS ⋆ O) A (C0 ⋆ R), sep_swap_2 (A := H ⋆ PS ⋆ O ⋆ A) (B := C0),
        ← sep_assoc P0 C0, ← sep_assoc (P0 ⋆ C0) (H ⋆ PS ⋆ O ⋆ A) R]
    exact hfin ▸ hm2
  · intro hrc
    have hokT : okC = true := by cases okC <;> simp at hrc ⊢
    subst hokT
    obtain ⟨herr, M, P, hVal, hw⟩ := hok rfl
    have hwsEq : ws' = [1#64, out'.D_lo, out'.P_hi, out'.gap_hi, out'.errCode,
        out'.screenedCount, psP.n, psP.p] ++ (psP.toWords ++ out'.toWords ++ rest33') := by
      simp only [ws', hdrF, ↓reduceIte, List.append_assoc]
    rw [hwsEq]
    exact mk_bwenCscCheckBytesWitness hpwsB hcwsB hLayout hVal hcLenIf herr hw

/-! ## 2. `bwen_csc_parse_prob_bytes_wp` -/

public theorem bwen_csc_parse_prob_bytes_wp (Γ : Env)
    (hSize : Γ.Has "bwen_csc_prob_bytes_size" bwenCscProbBytesSizeSpec) :
    ∀ xs m Q X, bwenCscParseProbBytesSpec xs m Q X →
      Func.wp Γ bwen_csc_parse_prob_bytes_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hblen, hpBs60, hQ⟩
  unfold Func.wp bwen_csc_parse_prob_bytes_body
  have hFalse : Q (false, ()) mem := hQ false ps0 mem hm (fun h => nomatch h)
  fsteps_straight
  by_cases hBuf0 : bufPtr = 0#64
  · refine wp_jnz_t (beq_iff_eq.mpr hBuf0) ?_; fsteps_straight; exact hFalse
  refine wp_jnz_f (beq_eq_false_iff_ne.mpr hBuf0) ?_; fsteps_straight
  by_cases hProb0 : probOutPtr = 0#64
  · refine wp_jnz_t (beq_iff_eq.mpr hProb0) ?_; fsteps_straight; exact hFalse
  refine wp_jnz_f (beq_eq_false_iff_ne.mpr hProb0) ?_; fsteps_straight
  by_cases hLt64 : blen.toNat < 64
  · refine wp_jnz_t (decide_eq_true_iff.mpr hLt64) ?_; fsteps_straight; exact hFalse
  refine wp_jnz_f (decide_eq_false_iff_not.mpr hLt64) ?_; fsteps_straight
  by_cases hAl : ((bufPtr ||| blen) &&& 7#64) = 0#64
  · refine wp_jnz_f (by change (((bufPtr ||| blen) &&& 7#64) != 0#64) = false; rw [hAl]; rfl) ?_
    have hMod8 : pBs.length % 8 = 0 := hblen ▸ mod8_of_or_and7 bufPtr blen hAl
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs (mul8_div8_eq hMod8).symm
    have h8eq : 8 * pws.length = pBs.length := by rw [hpwsL, mul8_div8_eq hMod8]
    have h8pws : 8 * pws.length ≤ 2 ^ 64 := h8eq.symm ▸ le_pow64_of_lt_pow60 hpBs60
    have h8le : 8 ≤ pws.length := by
      rw [hpwsL]; exact div8_ge_of_not_lt hMod8 (hblen ▸ hLt64)
    have hSplit8 : array64 bufPtr pws =
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
            pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
          array64 (bufPtr + 64#64) (pws.drop 8)) := by
      rw [array64_split_at bufPtr pws 8 h8le, list_take8_eq pws h8le]
    let hdrBuf : List (BitVec 64) :=
      [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
       pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64]
    have hmBuf : (array64 bufPtr hdrBuf ⋆
        (array64 probOutPtr ps0.toWords ⋆ (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R))) mem := by
      have hm1 : (array64 bufPtr pws ⋆ BwenCscProbMem probOutPtr ps0 ⋆ R) mem := by
        rwa [array64_eq_bytes bufPtr pws h8pws, hpwsB]
      rw [hSplit8] at hm1
      dsimp only [BwenCscProbMem, hdrBuf] at hm1 ⊢
      rw [sep_assoc, sep_assoc, sep_swap_2 (A := array64 (bufPtr + 64#64) (pws.drop 8))] at hm1
      exact hm1
    have hBack : ∀ (ps' : BwenCscProbStruct) (m' : Mem 64),
        (array64 probOutPtr ps'.toWords ⋆
          (array64 bufPtr hdrBuf ⋆ (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R))) m' →
        (bytes bufPtr pBs ⋆ BwenCscProbMem probOutPtr ps' ⋆ R) m' := by
      intro ps' m' hm'
      rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
      dsimp only [BwenCscProbMem, hdrBuf] at hm' ⊢
      rw [sep_swap_2 (A := array64 probOutPtr ps'.toWords),
        sep_swap_2 (A := array64 probOutPtr ps'.toWords)
          (B := array64 (bufPtr + 64#64) (pws.drop 8)),
        ← sep_assoc (array64 bufPtr _), ← sep_assoc] at hm'
      exact hm'
    clear hm
    fsteps_straight
    refine wp_ld_i64_eq bufPtr hdrBuf 0 (pws.getD 0 0#64) hmBuf (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr hdrBuf 1 (pws.getD 1 0#64) hmBuf (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr hdrBuf 2 (pws.getD 2 0#64) hmBuf (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr hdrBuf 3 (pws.getD 3 0#64) hmBuf (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr hdrBuf 4 (pws.getD 4 0#64) hmBuf (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr hdrBuf 5 (pws.getD 5 0#64) hmBuf (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr hdrBuf 6 (pws.getD 6 0#64) hmBuf (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr hdrBuf 7 (pws.getD 7 0#64) hmBuf (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hFalse) (fun hMagF => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hFalse) (fun hVerF => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hFalse) (fun hFlF => ?_)
    have hmag : pws.getD 0 0#64 = bwen2WireMagic := bv64_eq_of_bne_false hMagF
    have hver : pws.getD 1 0#64 = bwen2WireVersion := bv64_eq_of_bne_false hVerF
    have hfl : pws.getD 6 0#64 = 0#64 := bv64_eq_of_bne_false hFlF
    let nW := pws.getD 2 0#64; let pW := pws.getD 3 0#64
    let ngW := pws.getD 4 0#64; let nnzW := pws.getD 5 0#64
    fsteps_straight
    refine head_wp_call (vs := (nW, pW, ngW, nnzW, ())) rfl
      (hSize (nW, pW, ngW, nnzW, ()) mem _ X ?_)
    dsimp only [bwenCscProbBytesSizeSpec]
    let expNat := bwen2ProbBytesSize nW.toNat pW.toNat ngW.toNat nnzW.toNat
    let expBv := BitVec.ofNat 64 expNat
    have hexpLt := bwen2ProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat nnzW.toNat
    have hexpBv : expBv.toNat = expNat := by
      dsimp only [expBv]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_pow64_of_lt_pow60 hexpLt)
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hFalse) (fun hexpNeB => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hFalse) (fun htotEqB => ?_)
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hFalse) (fun hblenEqB => ?_)
    have hszNe0 : expNat ≠ 0 := fun h0 =>
      beq_eq_false_iff_ne.mp hexpNeB (BitVec.eq_of_toNat_eq (hexpBv.trans h0))
    have ⟨hn1, hnM, hp1, hpM, hngP, hnnzLe⟩ := valid_dims_of_bwen2ProbBytesSize_ne_zero hszNe0
    have hblenEq : expNat = pws.length * 8 := by
      have hb := bv64_eq_of_bne_false hblenEqB
      have hbn := congrArg BitVec.toNat hb
      rw [hexpBv, hblen, ← h8eq, Nat.mul_comm] at hbn; exact hbn.symm
    have htotEq : (pws.getD 7 0#64).toNat = pws.length * 8 := by
      have ht := bv64_eq_of_bne_false htotEqB
      have htn := congrArg BitVec.toNat ht
      rw [hexpBv, hblenEq] at htn; exact htn
    have hmOut : (array64 probOutPtr ps0.toWords ⋆
        (array64 bufPtr hdrBuf ⋆ (array64 (bufPtr + 64#64) (pws.drop 8) ⋆ R))) mem :=
      sep_swap_2 ▸ hmBuf
    dsimp only [BwenCscProbStruct.toWords] at hmOut
    clear hmBuf
    -- 13 stores into `prob_out->n .. prob_out->hi`
    fsteps_straight
    refine wp_st_i64_at 0 hmOut (by simp) (list_lt 16 rfl (by decide)) fun m0 hm0 => ?_
    dsimp only [List.set, Arg.val] at hm0; fsteps_straight
    refine wp_st_i64_at 1 hm0 rfl (list_lt 16 rfl (by decide)) fun m1 hm1 => ?_
    dsimp only [List.set, Arg.val] at hm1; fsteps_straight
    refine wp_st_i64_at 2 hm1 rfl (list_lt 16 rfl (by decide)) fun m2 hm2 => ?_
    dsimp only [List.set, Arg.val] at hm2; fsteps_straight
    refine wp_st_i64_at 3 hm2 rfl (list_lt 16 rfl (by decide)) fun m3 hm3 => ?_
    dsimp only [List.set, Arg.val] at hm3; fsteps_straight
    refine wp_st_i64_at 4 hm3 rfl (list_lt 16 rfl (by decide)) fun m4 hm4 => ?_
    dsimp only [List.set, Arg.val] at hm4; fsteps_straight
    refine wp_st_i64_at 5 hm4 rfl (list_lt 16 rfl (by decide)) fun m5 hm5 => ?_
    dsimp only [List.set, Arg.val] at hm5; fsteps_straight
    refine wp_st_i64_at 6 hm5 rfl (list_lt 16 rfl (by decide)) fun m6 hm6 => ?_
    dsimp only [List.set, Arg.val] at hm6; fsteps_straight
    refine wp_st_i64_at 7 hm6 rfl (list_lt 16 rfl (by decide)) fun m7 hm7 => ?_
    dsimp only [List.set, Arg.val] at hm7; fsteps_straight
    refine wp_st_i64_at 8 hm7 rfl (list_lt 16 rfl (by decide)) fun m8 hm8 => ?_
    dsimp only [List.set, Arg.val] at hm8; fsteps_straight
    refine wp_st_i64_at 9 hm8 rfl (list_lt 16 rfl (by decide)) fun m9 hm9 => ?_
    dsimp only [List.set, Arg.val] at hm9; fsteps_straight
    refine wp_st_i64_at 10 hm9 rfl (list_lt 16 rfl (by decide)) fun m10 hm10 => ?_
    dsimp only [List.set, Arg.val] at hm10; fsteps_straight
    refine wp_st_i64_at 11 hm10 rfl (list_lt 16 rfl (by decide)) fun m11 hm11 => ?_
    dsimp only [List.set, Arg.val] at hm11; fsteps_straight
    refine wp_st_i64_at 12 hm11 rfl (list_lt 16 rfl (by decide)) fun m12 hm12 => ?_
    dsimp only [List.set, Arg.val] at hm12; fsteps_straight
    clear hmOut hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11
    have hcore := bwen2Prob_ptrs_core bufPtr nW pW nnzW hnM hpM hnnzLe
    let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat; let nnz := nnzW.toNat
    let offCol := 8
    let offRow := offCol + (p + 1)
    let offVal := offRow + bwenAlign8 (nnz * 4) / 8
    let offY := offVal + nnz
    let offLp := offY + n
    let offLn := offLp + p
    let offRho := offLn + p
    let offLo := offRho + p
    let offHi := offLo + p
    let offGPtr := offHi + p
    let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
    let offGW := offGKind + bwenAlign8 (ng * 4) / 8
    let pb : CscProbBufs := {
      colPtrWs := (pws.drop offCol).take (p + 1)
      rowIdxWs := (unpackU64ToU32
        ((pws.drop offRow).take (bwenAlign8 (nnz * 4) / 8))).take nnz
      valsWs := (pws.drop offVal).take nnz
      yWs := (pws.drop offY).take n
      lpWs := (pws.drop offLp).take p
      lnWs := (pws.drop offLn).take p
      rhoWs := (pws.drop offRho).take p
      loWs := (pws.drop offLo).take p
      hiWs := (pws.drop offHi).take p
      gPtrWs := (unpackU64ToU32
        ((pws.drop offGPtr).take (bwenAlign8 ((ng + 1) * 4) / 8))).take (ng + 1)
      gKindWs := (unpackU64ToU32
        ((pws.drop offGKind).take (bwenAlign8 (ng * 4) / 8))).take ng
      gWws := (pws.drop offGW).take ng }
    -- Join after `if (ng > 0)` (3 stores in each branch)
    refine wp_group_1 fun Jret hJret => ?_
    fsteps_straight
    refine wp_jnz_split (fun hngPosB => ?_) (fun hng0B => ?_)
    · have hngPos : ngW.toNat > 0 := decide_eq_true_iff.mp hngPosB
      have hgrp := bwen2Prob_ptrs_grp bufPtr nW pW ngW nnzW hnM hpM (Nat.le_trans hngP hpM) hnnzLe
      fsteps_straight
      refine wp_st_i64_at 13 hm12 rfl (list_lt 16 rfl (by decide)) fun m13 hm13 => ?_
      dsimp only [List.set, Arg.val] at hm13; fsteps_straight
      refine wp_st_i64_at 14 hm13 rfl (list_lt 16 rfl (by decide)) fun m14 hm14 => ?_
      dsimp only [List.set, Arg.val] at hm14; fsteps_straight
      refine wp_st_i64_at 15 hm14 rfl (list_lt 16 rfl (by decide)) fun m15 hm15 => ?_
      dsimp only [List.set, Arg.val] at hm15; fsteps_straight
      let ps' : BwenCscProbStruct := {
        n := nW, p := pW, nGroups := ngW, nnz := nnzW
        pColPtr := bufPtr + BitVec.ofNat 64 (8 * offCol)
        pRowIdx := bufPtr + BitVec.ofNat 64 (8 * offRow)
        pVals := bufPtr + BitVec.ofNat 64 (8 * offVal)
        pY := bufPtr + BitVec.ofNat 64 (8 * offY)
        pLamPos := bufPtr + BitVec.ofNat 64 (8 * offLp)
        pLamNeg := bufPtr + BitVec.ofNat 64 (8 * offLn)
        pRho := bufPtr + BitVec.ofNat 64 (8 * offRho)
        pLo := bufPtr + BitVec.ofNat 64 (8 * offLo)
        pHi := bufPtr + BitVec.ofNat 64 (8 * offHi)
        pGroupPtr := bufPtr + BitVec.ofNat 64 (8 * offGPtr)
        pGroupKind := bufPtr + BitVec.ofNat 64 (8 * offGKind)
        pGroupW := bufPtr + BitVec.ofNat 64 (8 * offGW) }
      have hLay : ParsedCscProbLayout bufPtr pws ps' pb :=
        ⟨h8le, hmag, hver, hfl, rfl, rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP, hnnzLe,
          hblenEq, htotEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun h0 => absurd hngPos (by dsimp only [ps'] at h0; rw [h0]; exact Nat.lt_irrefl 0)⟩
      obtain ⟨Rtail, hTo, hFrom⟩ := bwn2_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
      refine hQ true ps' m15 (hBack ps' m15 ?_) fun _ =>
        ⟨hBuf0, hProb0, pws, pb, Rtail, hpwsB, hLay,
          fun m0 hm0 => hTo m0 (by rwa [hpwsB]),
          fun m0 hm0 => by have := hFrom m0 hm0; rwa [hpwsB] at this⟩
      dsimp only [BwenCscProbStruct.toWords, ps', offCol, offRow, offVal, offY, offLp, offLn,
        offRho, offLo, offHi, offGPtr, offGKind, offGW, n, p, ng, nnz]
      rw [← hcore.1, ← hcore.2.1, ← hcore.2.2.1, ← hcore.2.2.2.1, ← hcore.2.2.2.2.1,
        ← hcore.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.2.1,
        ← hcore.2.2.2.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.2.2.2, ← hgrp.1, ← hgrp.2]
      exact hm15
    · have hng0 : ngW.toNat = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (decide_eq_false_iff_not.mp hng0B))
      fsteps_straight
      refine wp_st_i64_at 13 hm12 rfl (list_lt 16 rfl (by decide)) fun m13 hm13 => ?_
      dsimp only [List.set, Arg.val] at hm13; fsteps_straight
      refine wp_st_i64_at 14 hm13 rfl (list_lt 16 rfl (by decide)) fun m14 hm14 => ?_
      dsimp only [List.set, Arg.val] at hm14; fsteps_straight
      refine wp_st_i64_at 15 hm14 rfl (list_lt 16 rfl (by decide)) fun m15 hm15 => ?_
      dsimp only [List.set, Arg.val] at hm15; fsteps_straight
      let ps' : BwenCscProbStruct := {
        n := nW, p := pW, nGroups := ngW, nnz := nnzW
        pColPtr := bufPtr + BitVec.ofNat 64 (8 * offCol)
        pRowIdx := bufPtr + BitVec.ofNat 64 (8 * offRow)
        pVals := bufPtr + BitVec.ofNat 64 (8 * offVal)
        pY := bufPtr + BitVec.ofNat 64 (8 * offY)
        pLamPos := bufPtr + BitVec.ofNat 64 (8 * offLp)
        pLamNeg := bufPtr + BitVec.ofNat 64 (8 * offLn)
        pRho := bufPtr + BitVec.ofNat 64 (8 * offRho)
        pLo := bufPtr + BitVec.ofNat 64 (8 * offLo)
        pHi := bufPtr + BitVec.ofNat 64 (8 * offHi)
        pGroupPtr := 0#64, pGroupKind := 0#64, pGroupW := 0#64 }
      have hLay : ParsedCscProbLayout bufPtr pws ps' pb :=
        ⟨h8le, hmag, hver, hfl, rfl, rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP, hnnzLe,
          hblenEq, htotEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun hpos => absurd hpos (by dsimp only [ps']; rw [hng0]; exact Nat.lt_irrefl 0),
          fun _ => ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨Rtail, hTo, hFrom⟩ := bwn2_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
      refine hQ true ps' m15 (hBack ps' m15 ?_) fun _ =>
        ⟨hBuf0, hProb0, pws, pb, Rtail, hpwsB, hLay,
          fun m0 hm0 => hTo m0 (by rwa [hpwsB]),
          fun m0 hm0 => by have := hFrom m0 hm0; rwa [hpwsB] at this⟩
      dsimp only [BwenCscProbStruct.toWords, ps', offCol, offRow, offVal, offY, offLp, offLn,
        offRho, offLo, offHi, n, p, nnz]
      rw [← hcore.1, ← hcore.2.1, ← hcore.2.2.1, ← hcore.2.2.2.1, ← hcore.2.2.2.2.1,
        ← hcore.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.1, ← hcore.2.2.2.2.2.2.2.1,
        ← hcore.2.2.2.2.2.2.2.2.1]
      exact hm15
  · refine wp_jnz_t (bne_iff_ne.mpr hAl) ?_; fsteps_straight; exact hFalse

/-! ## 3. Opaque-`k` Structural Slices for `bwen_csc_check_bytes_body` -/

private def CscEpilogueInv (certPtr workPtr : BitVec 64) (cb : List UInt8)
    (cws tailWs : List (BitVec 64)) (psP : BwenCscProbStruct) (pbP : CscProbBufs)
    (R Rtail0 : Mem 64 → Prop) (ok : Bool) (m : Mem 64) : Prop :=
  ∃ (w2n' th' : List (BitVec 64)) (out' : BwenCertOutStruct),
    w2n'.length = 2 * psP.n.toNat ∧ th'.length = psP.n.toNat ∧
    (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        psP.n, psP.p] ⋆
      (BwenCertOutMem (workPtr + 192#64) out' ⋆
        ((CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
          ((array64 (workPtr + 264#64) w2n' ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
          (bytes certPtr cb ⋆ R))))) m ∧
    (ok = true → out'.errCode = bwenErrOk ∧
      ∃ (M : CscMat) (P : UnifiedProb), ValidatedCscProb psP pbP M P ∧
        UnifiedCertWitness P ((cws.drop 2).take psP.p.toNat)
          (cws.getD 0 0#64) out'.D_lo out'.P_hi out'.gap_hi)

private c0_subexpr_slice! cscCheckInitSlice from bwen_csc_check_bytes_body at [] cut
  [kMid at [to_jnz 3, jnzF,
            to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
            to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! cscCheckMidSlice from bwen_csc_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [kPost at [to_jnz 5, jnzF,
                 to_call "bwen_csc_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
                 to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]]

private c0_subexpr_slice! cscCheckPostSlice from bwen_csc_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF,
   to_call "bwen_csc_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]
  cut [kEp at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0],
       kNoTh at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
                 to_group 1, entry,
                 to_call "bwen_csc_validate_prob", callSkip 1, to_jnz 1, jnzT,
                 to_group 1, entry, to_group 1, entry,
                 to_jnz 1, jnzT, to_jnz 1, jnzT,
                 to_group 1, entry, to_jnz 1, jnzF, to_group 1, entry],
       kHasTh at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
                  to_group 1, entry,
                  to_call "bwen_csc_validate_prob", callSkip 1, to_jnz 1, jnzT,
                  to_group 1, entry, to_group 1, entry,
                  to_jnz 1, jnzT, to_jnz 1, jnzT,
                  to_group 1, entry, to_jnz 1, jnzT, to_group 1, entry]]

private c0_subexpr_slice! cscCheckEpilogueSlice from bwen_csc_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF,
   to_call "bwen_csc_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0]
  cut []

private c0_subexpr_slice! cscCheckNoThetaCoreSlice from bwen_csc_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF,
   to_call "bwen_csc_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry,
   to_call "bwen_csc_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry, to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzF, to_group 1, entry]
  cut []

private c0_subexpr_slice! cscCheckHasThetaCoreSlice from bwen_csc_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF,
   to_call "bwen_csc_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry,
   to_call "bwen_csc_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry, to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzT, to_group 1, entry]
  cut []

private theorem csc_check_decomp (probPtr plen certPtr clen workPtr wlen : BitVec 64) :
    bwen_csc_check_bytes_body Val Cont (probPtr, plen, certPtr, clen, workPtr, wlen, ()) =
      cscCheckInitSlice workPtr wlen
        (cscCheckMidSlice probPtr plen certPtr clen workPtr wlen
          (fun probPtrW outPtrW offW n p =>
            cscCheckPostSlice certPtr clen workPtr probPtrW outPtrW offW n p
              (fun ok => cscCheckEpilogueSlice workPtr outPtrW ok)
              (fun w2nPtrW thTmpPtrW tolW betaPtrW Js =>
                cscCheckNoThetaCoreSlice probPtrW outPtrW w2nPtrW thTmpPtrW tolW betaPtrW Js)
              (fun w2nPtrW tolW betaPtrW thCertPtrW Js =>
                cscCheckHasThetaCoreSlice probPtrW outPtrW w2nPtrW tolW betaPtrW thCertPtrW Js))) :=
  rfl

/-! ## 4. Epilogue, Core Branches, & Sliced Entrypoint Proofs -/

private theorem csc_check_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr outPtrW : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws tailWs : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs}
    {R Rtail0 : Mem 64 → Prop} {ok : Bool} {mEp : Mem 64}
    (hOW : outPtrW = workPtr + 192#64)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (hwwsGe33 : 33 ≤ wws.length)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedCscProbLayout probPtr pws psP pbP)
    (hFromProb0 : ∀ m0, (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0 →
      (bytes probPtr (bytes64 pws) ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆ emp) m0)
    (hcLenIf : cws.length = 2 + psP.p.toNat +
      if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0)
    (htailL : tailWs.length = (wws.length - 33) - 3 * psP.n.toNat)
    (h3nLe : 3 * psP.n.toNat ≤ wws.length - 33)
    (hEp : CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m') :
    wp Γ Q X (cscCheckEpilogueSlice workPtr outPtrW ok) mEp := by
  subst hOW
  rcases hEp with ⟨w2n', th', out', hw2L, hthL, hmEp, hokEp⟩
  dsimp only [cscCheckEpilogueSlice]
  fsteps_straight
  refine wp_group_1 fun Jt1 hJt1 => ?_; fsteps_straight
  have hAfterT1 : Jt1 (if ok then 1#64 else 0#64, ()) mEp := by
    apply hJt1 (if ok then 1#64 else 0#64) mEp
    fsteps_straight
    refine wp_group_unit fun Jw0 hJw0 => ?_; fsteps_straight
    refine wp_st_i64_at 0 hmEp (by simp) (list_lt 8 rfl (by decide)) fun mA hmA => ?_
    dsimp only [List.set, Arg.val] at hmA; fsteps_straight
    clear Jw0 hJw0; fsteps_straight
    have hOutA : (array64 (workPtr + 192#64) out'.toWords ⋆ _) mA := sep_swap_2 ▸ hmA
    refine wp_ld_f64_eq (workPtr + 192#64) out'.toWords 0 out'.D_lo hOutA (by simp)
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jf1 hJf1 => ?_; fsteps_straight
    refine wp_group_unit fun Ju1 hJu1 => ?_; fsteps_straight
    refine wp_st_i64_at 1 hmA (by simp) (list_lt 8 rfl (by decide)) fun mB hmB => ?_
    dsimp only [List.set, Arg.val] at hmB; fsteps_straight
    clear Ju1 hJu1 Jf1 hJf1 hOutA; fsteps_straight
    have hOutB : (array64 (workPtr + 192#64) out'.toWords ⋆ _) mB := sep_swap_2 ▸ hmB
    refine wp_ld_f64_eq (workPtr + 192#64) out'.toWords 1 out'.P_hi hOutB rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jf2 hJf2 => ?_; fsteps_straight
    refine wp_group_unit fun Ju2 hJu2 => ?_; fsteps_straight
    refine wp_st_i64_at 2 hmB (by simp) (list_lt 8 rfl (by decide)) fun mC hmC => ?_
    dsimp only [List.set, Arg.val] at hmC; fsteps_straight
    clear Ju2 hJu2 Jf2 hJf2 hOutB; fsteps_straight
    have hOutC : (array64 (workPtr + 192#64) out'.toWords ⋆ _) mC := sep_swap_2 ▸ hmC
    refine wp_ld_f64_eq (workPtr + 192#64) out'.toWords 2 out'.gap_hi hOutC rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jf3 hJf3 => ?_; fsteps_straight
    refine wp_group_unit fun Ju3 hJu3 => ?_; fsteps_straight
    refine wp_st_i64_at 3 hmC (by simp) (list_lt 8 rfl (by decide)) fun mD hmD => ?_
    dsimp only [List.set, Arg.val] at hmD; fsteps_straight
    clear Ju3 hJu3 Jf3 hJf3 hOutC; fsteps_straight
    have hOutD : (array64 (workPtr + 192#64) out'.toWords ⋆ _) mD := sep_swap_2 ▸ hmD
    refine wp_ld_i64_eq (workPtr + 192#64) out'.toWords 8 out'.errCode hOutD rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jw4 hJw4 => ?_; fsteps_straight
    refine wp_st_i64_at 4 hmD (by simp) (list_lt 8 rfl (by decide)) fun mE hmE => ?_
    dsimp only [List.set, Arg.val] at hmE; fsteps_straight
    clear Jw4 hJw4 hOutD; fsteps_straight
    have hOutE : (array64 (workPtr + 192#64) out'.toWords ⋆ _) mE := sep_swap_2 ▸ hmE
    refine wp_ld_i64_eq (workPtr + 192#64) out'.toWords 7 out'.screenedCount hOutE rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jw5 hJw5 => ?_; fsteps_straight
    refine wp_st_i64_at 5 hmE (by simp) (list_lt 8 rfl (by decide)) fun mF hmF => ?_
    dsimp only [List.set, Arg.val] at hmF; fsteps_straight
    clear Jw5 hJw5 hOutE; fsteps_straight
    refine wp_group_1 fun Jret hJret => ?_; fsteps_straight
    have hFin : Jret (if ok then 1#64 else 0#64, ()) mF := by
      apply hJret (if ok then 1#64 else 0#64) mF
      fsteps_straight
      exact finish_csc_check_bytes (okC := ok) (out' := out') hQ hwwsL hw8 hwb60 hwwsGe33
        hpwsB hcwsB hLayout hFromProb0 hcLenIf hw2L hthL htailL h3nLe hmF hokEp
    clear hJret
    cases ok
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hFin
    · refine wp_jnz_t rfl ?_; fsteps_straight; exact hFin
  clear hJt1
  cases ok
  · refine wp_jnz_f rfl ?_; fsteps_straight; exact hAfterT1
  · refine wp_jnz_t rfl ?_; fsteps_straight; exact hAfterT1

private theorem csc_check_no_theta_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPrimal : Γ.Has "bwen_csc_primal_upper" bwenCscPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_csc_rescale_dual" bwenCscRescaleDualSpec)
    (hFinalize : Γ.Has "bwen_csc_finalize_gap" bwenFinalizeGapSpec)
    {certPtr workPtr probPtrW outPtrW w2nPtrW thTmpPtrW tolW betaPtrW : BitVec 64}
    {cb : List UInt8} {cws w2n0 thTmp0 tailWs betaWs : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {outInit : BwenCertOutStruct} {R Rtail0 : Mem 64 → Prop} {mInit : Mem 64}
    {Js : Tup Cont [[.bool]]}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 192#64)
    (hW2 : w2nPtrW = workPtr + 264#64)
    (hTh : thTmpPtrW = workPtr + 264#64 + 2#64 * psP.n * 8#64)
    (hTol : tolW = cws.getD 0 0#64) (hBeta : betaPtrW = certPtr + 16#64)
    (hThetaTmpAddr : workPtr + 264#64 + 2#64 * psP.n * 8#64 =
      workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hbetaEq : betaWs = cws.drop 2) (hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs)
    (hbetaL : betaWs.length = psP.p.toNat) (hw2n0L : w2n0.length = 2 * psP.n.toNat)
    (hthTmp0L : thTmp0.length = psP.n.toNat)
    (hVal : ValidatedCscProb psP pbP M P)
    (htolF : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64))
    (hJep : ∀ (ok : Bool) (mEp : Mem 64),
      CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp → Js.1 (ok, ()) mEp)
    (hmInit : (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
      array64 (workPtr + 264#64) w2n0 ⋆ BwenCertOutMem (workPtr + 192#64) outInit ⋆
      (array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
        (Rtail0 ⋆ array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R))) mInit) :
    wp Γ Q X
      (cscCheckNoThetaCoreSlice probPtrW outPtrW w2nPtrW thTmpPtrW tolW betaPtrW Js) mInit := by
  subst hPW hOW hW2 hTh hTol hBeta
  have hPn := hVal.hn; have hPp := hVal.hp
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let Rrest : Mem 64 → Prop :=
    Rtail0 ⋆ array64 workPtr hdr2 ⋆
      array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R
  let betaOptMem : Mem 64 → Prop :=
    if certPtr + 16#64 = 0#64 then array64 (certPtr + 16#64) betaWs else emp
  have hBetaOptEq :
      array64 (certPtr + 16#64) betaWs =
        ((if certPtr + 16#64 = 0#64 then emp
          else array64 (certPtr + 16#64) betaWs) ⋆ betaOptMem) := by
    dsimp only [betaOptMem]
    by_cases h0 : certPtr + 16#64 = 0#64 <;> simp [h0, sep_emp, emp_sep]
  have hPack : ∀ (w2n' th' : List (BitVec 64)) (out' : BwenCertOutStruct) (m : Mem 64),
      (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
        array64 (workPtr + 264#64) w2n' ⋆ BwenCertOutMem (workPtr + 192#64) out' ⋆
        (array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆ Rrest)) m →
      (array64 workPtr hdr2 ⋆
        (BwenCertOutMem (workPtr + 192#64) out' ⋆
          ((CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
            ((array64 (workPtr + 264#64) w2n' ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
            (bytes certPtr cb ⋆ R))))) m := by
    intro w2n' th' out' m hm
    dsimp only [Rrest] at hm
    rw [hSpC, ← hbetaEq]
    exact sep_pack_no_theta ▸ hm
  dsimp only [cscCheckNoThetaCoreSlice]
  refine head_wp_call
    (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64, workPtr + 192#64, ())) rfl
    (hPrimal (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64, workPtr + 192#64, ()) _ _ X
      ⟨psP, pbP, M, P, betaWs, w2n0, outInit,
        array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆ Rrest,
        hmInit, hVal, hbetaL.trans hPp, by rw [hw2n0L, hPn],
        fun okP w2n1 out1 m2 hw2n1L hm2 hokP => ?_⟩)
  fsteps_straight
  cases okP
  · refine wp_jnz_f rfl ?_; fsteps_straight
    exact hJep false m2 ⟨w2n1, thTmp0, out1, by rw [hw2n1L, hPn], hthTmp0L,
      hPack w2n1 thTmp0 out1 m2 hm2, fun h => nomatch h⟩
  · obtain ⟨hPhiF, hBetaFin, hBox, sβ, hsβ, hPhiBd⟩ := hokP rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_ld_f64_eq (workPtr + 192#64) out1.toWords 1 out1.P_hi (sep_pull_l4_r ▸ hm2) rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    have hPnLe : P.n ≤ w2n1.length := by
      rw [hw2n1L]; exact Nat.le_mul_of_pos_left P.n (by decide : 0 < 2)
    have hw2Sp := array64_split_at (workPtr + 264#64) w2n1 P.n hPnLe
    have hResMem :
        (CscProbMem (workPtr + 64#64) psP pbP ⋆
          (if certPtr + 16#64 = 0#64 then emp else array64 (certPtr + 16#64) betaWs) ⋆
          array64 (workPtr + 264#64) (w2n1.take P.n) ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
          BwenCertOutMem (workPtr + 192#64) out1 ⋆
          (betaOptMem ⋆ array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * P.n)) (w2n1.drop P.n) ⋆
            Rrest)) m2 := by
      rw [hw2Sp, hBetaOptEq] at hm2
      let PR := CscProbMem (workPtr + 64#64) psP pbP
      let B1 := if certPtr + 16#64 = 0#64 then emp else array64 (certPtr + 16#64) betaWs
      let B2 := betaOptMem
      let W1 := array64 (workPtr + 264#64) (w2n1.take P.n)
      let W2 := array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * P.n)) (w2n1.drop P.n)
      let O := BwenCertOutMem (workPtr + 192#64) out1
      let TH := array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0
      change (PR ⋆ (B1 ⋆ B2) ⋆ (W1 ⋆ W2) ⋆ O ⋆ (TH ⋆ Rrest)) m2 at hm2
      change (PR ⋆ B1 ⋆ W1 ⋆ TH ⋆ O ⋆ (B2 ⋆ W2 ⋆ Rrest)) m2
      have heq : (PR ⋆ (B1 ⋆ B2) ⋆ (W1 ⋆ W2) ⋆ O ⋆ (TH ⋆ Rrest)) =
          (PR ⋆ B1 ⋆ W1 ⋆ TH ⋆ O ⋆ (B2 ⋆ W2 ⋆ Rrest)) := by
        rw [← sep_assoc PR B1 B2, sep_assoc (PR ⋆ B1) B2 (W1 ⋆ W2),
          sep_comm B2 (W1 ⋆ W2), ← sep_assoc (PR ⋆ B1) (W1 ⋆ W2) B2,
          ← sep_assoc (PR ⋆ B1) W1 W2, sep_assoc (PR ⋆ B1 ⋆ W1) W2 B2,
          sep_comm W2 B2, sep_assoc (PR ⋆ B1 ⋆ W1) (B2 ⋆ W2) O,
          sep_comm (B2 ⋆ W2) O, ← sep_assoc (PR ⋆ B1 ⋆ W1) O (B2 ⋆ W2),
          sep_assoc (PR ⋆ B1 ⋆ W1 ⋆ O) (B2 ⋆ W2) (TH ⋆ Rrest),
          sep_swap_2 (A := B2 ⋆ W2) (B := TH),
          ← sep_assoc (PR ⋆ B1 ⋆ W1 ⋆ O) TH ((B2 ⋆ W2) ⋆ Rrest),
          sep_assoc (PR ⋆ B1 ⋆ W1) O TH, sep_comm O TH,
          ← sep_assoc (PR ⋆ B1 ⋆ W1) TH O]
      exact heq ▸ hm2
    refine wp_group_1 fun J2 hJ2 => ?_; fsteps_straight
    apply head_wp_call
      (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64,
        workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)), workPtr + 192#64, ()))
    · change (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64,
          workPtr + 264#64 + 2#64 * psP.n * 8#64, workPtr + 192#64, ()) = _
      rw [hThetaTmpAddr]
    refine hRescale _ m2 _ X ⟨psP, pbP, M, P, betaWs, w2n1.take P.n, thTmp0, out1,
      betaOptMem ⋆ array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * P.n)) (w2n1.drop P.n) ⋆
        Rrest,
      hResMem, hVal, fun _ => hbetaL.trans hPp, List.length_take_of_le hPnLe,
      hthTmp0L.trans hPn, fun okR th1 out2 m3 hth1L hm3 hokR => ?_⟩
    have hm3Pack :
        (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
          array64 (workPtr + 264#64) w2n1 ⋆ BwenCertOutMem (workPtr + 192#64) out2 ⋆
          (array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th1 ⋆ Rrest))
          m3 := by
      rw [hw2Sp, hBetaOptEq]
      let PR := CscProbMem (workPtr + 64#64) psP pbP
      let B1 := if certPtr + 16#64 = 0#64 then emp else array64 (certPtr + 16#64) betaWs
      let B2 := betaOptMem
      let W1 := array64 (workPtr + 264#64) (w2n1.take P.n)
      let W2 := array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * P.n)) (w2n1.drop P.n)
      let O := BwenCertOutMem (workPtr + 192#64) out2
      let TH := array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th1
      change (PR ⋆ B1 ⋆ W1 ⋆ TH ⋆ O ⋆ (B2 ⋆ W2 ⋆ Rrest)) m3 at hm3
      change (PR ⋆ (B1 ⋆ B2) ⋆ (W1 ⋆ W2) ⋆ O ⋆ (TH ⋆ Rrest)) m3
      have heq : (PR ⋆ (B1 ⋆ B2) ⋆ (W1 ⋆ W2) ⋆ O ⋆ (TH ⋆ Rrest)) =
          (PR ⋆ B1 ⋆ W1 ⋆ TH ⋆ O ⋆ (B2 ⋆ W2 ⋆ Rrest)) := by
        rw [← sep_assoc PR B1 B2, sep_assoc (PR ⋆ B1) B2 (W1 ⋆ W2),
          sep_comm B2 (W1 ⋆ W2), ← sep_assoc (PR ⋆ B1) (W1 ⋆ W2) B2,
          ← sep_assoc (PR ⋆ B1) W1 W2, sep_assoc (PR ⋆ B1 ⋆ W1) W2 B2,
          sep_comm W2 B2, sep_assoc (PR ⋆ B1 ⋆ W1) (B2 ⋆ W2) O,
          sep_comm (B2 ⋆ W2) O, ← sep_assoc (PR ⋆ B1 ⋆ W1) O (B2 ⋆ W2),
          sep_assoc (PR ⋆ B1 ⋆ W1 ⋆ O) (B2 ⋆ W2) (TH ⋆ Rrest),
          sep_swap_2 (A := B2 ⋆ W2) (B := TH),
          ← sep_assoc (PR ⋆ B1 ⋆ W1 ⋆ O) TH ((B2 ⋆ W2) ⋆ Rrest),
          sep_assoc (PR ⋆ B1 ⋆ W1) O TH, sep_comm O TH,
          ← sep_assoc (PR ⋆ B1 ⋆ W1) TH O]
      exact heq.symm ▸ hm3
    have hm3W := hPack w2n1 th1 out2 m3 hm3Pack
    fsteps_straight
    cases okR
    · refine wp_jnz_f rfl ?_; fsteps_straight
      exact hJep false m3 ⟨w2n1, th1, out2, by rw [hw2n1L, hPn], hth1L.trans hPn.symm, hm3W,
        fun h => nomatch h⟩
    · obtain ⟨hDloF, _, C, hDloBd, hCb⟩ := hokR rfl
      refine wp_jnz_t rfl ?_; fsteps_straight
      refine head_wp_call (vs := (out1.P_hi, cws.getD 0 0#64, workPtr + 192#64, ())) rfl
        (hFinalize (out1.P_hi, cws.getD 0 0#64, workPtr + 192#64, ()) m3 _ X ⟨out2, _,
          sep_swap_2 ▸ hm3W, fun okF out3 m4 hm4 hokF => ?_⟩)
      fsteps_straight
      refine hJep okF m4 ⟨w2n1, th1, out3, by rw [hw2n1L, hPn], hth1L.trans hPn.symm,
        sep_swap_2 ▸ hm4, fun hT => ?_⟩
      obtain ⟨hp3, hd3, _, hErr3, hGapF, hGapNN, _, _, hDiff, hGapLe⟩ := hokF hT
      rw [hbetaTk]
      refine ⟨hErr3, M, P, hVal, hbetaL.trans hPp, htolF, htolNN, hd3 ▸ hDloF, hp3 ▸ hPhiF,
        hGapF, hGapNN, hGapLe htolF, hp3 ▸ hd3 ▸ hDiff, hBetaFin, sβ,
        fun i => f64ValRat (th1.getD i.val 0#64), C, hBox, hsβ, hp3 ▸ hPhiBd,
        hd3 ▸ hDloBd, hCb⟩

private theorem csc_check_has_theta_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPrimal : Γ.Has "bwen_csc_primal_upper" bwenCscPrimalUpperSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    (hFinalize : Γ.Has "bwen_csc_finalize_gap" bwenFinalizeGapSpec)
    {certPtr workPtr probPtrW outPtrW w2nPtrW tolW betaPtrW thCertPtrW : BitVec 64}
    {cb : List UInt8} {cws w2n0 thTmp0 tailWs betaWs thCertWs : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {M : CscMat} {P : UnifiedProb}
    {outInit : BwenCertOutStruct} {R Rtail0 : Mem 64 → Prop} {mInit : Mem 64}
    {Js : Tup Cont [[.bool]]}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 192#64)
    (hW2 : w2nPtrW = workPtr + 264#64)
    (hTol : tolW = cws.getD 0 0#64) (hBeta : betaPtrW = certPtr + 16#64)
    (hTh : thCertPtrW = certPtr + 16#64 + psP.p * 8#64)
    (hThetaCertAddr : certPtr + 16#64 + psP.p * 8#64 =
      certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat))
    (hCertSplitBeta : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        (array64 (certPtr + 16#64) betaWs ⋆
          array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs)))
    (hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs)
    (hbetaL : betaWs.length = psP.p.toNat) (hthCertL : thCertWs.length = psP.n.toNat)
    (hw2n0L : w2n0.length = 2 * psP.n.toNat) (hthTmp0L : thTmp0.length = psP.n.toNat)
    (hVal : ValidatedCscProb psP pbP M P)
    (htolF : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64))
    (hJep : ∀ (ok : Bool) (mEp : Mem 64),
      CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp → Js.1 (ok, ()) mEp)
    (hmInit : (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
      array64 (workPtr + 264#64) w2n0 ⋆ BwenCertOutMem (workPtr + 192#64) outInit ⋆
      (array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs ⋆
        (array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
          (Rtail0 ⋆ array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
            psP.n, psP.p] ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R)))) mInit) :
    wp Γ Q X
      (cscCheckHasThetaCoreSlice probPtrW outPtrW w2nPtrW tolW betaPtrW thCertPtrW Js) mInit := by
  subst hPW hOW hW2 hTol hBeta hTh
  have hPn := hVal.hn; have hPp := hVal.hp
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let Rrest : Mem 64 → Prop :=
    array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
      (Rtail0 ⋆ array64 workPtr hdr2 ⋆
        array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R)
  let betaOptMem : Mem 64 → Prop :=
    if certPtr + 16#64 = 0#64 then array64 (certPtr + 16#64) betaWs else emp
  have hBetaOptEq :
      array64 (certPtr + 16#64) betaWs =
        ((if certPtr + 16#64 = 0#64 then emp
          else array64 (certPtr + 16#64) betaWs) ⋆ betaOptMem) := by
    dsimp only [betaOptMem]
    by_cases h0 : certPtr + 16#64 = 0#64 <;> simp [h0, sep_emp, emp_sep]
  have hPack : ∀ (w2n' : List (BitVec 64)) (out' : BwenCertOutStruct) (m : Mem 64),
      (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
        array64 (workPtr + 264#64) w2n' ⋆ BwenCertOutMem (workPtr + 192#64) out' ⋆
        (array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs ⋆ Rrest)) m →
      (array64 workPtr hdr2 ⋆
        (BwenCertOutMem (workPtr + 192#64) out' ⋆
          ((CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
            ((array64 (workPtr + 264#64) w2n' ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
              array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
            (bytes certPtr cb ⋆ R))))) m := by
    intro w2n' out' m hm
    dsimp only [Rrest] at hm
    rw [hCertSplitBeta]
    exact sep_pack_has_theta ▸ hm
  dsimp only [cscCheckHasThetaCoreSlice]
  refine head_wp_call
    (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64, workPtr + 192#64, ())) rfl
    (hPrimal (workPtr + 64#64, certPtr + 16#64, workPtr + 264#64, workPtr + 192#64, ()) _ _ X
      ⟨psP, pbP, M, P, betaWs, w2n0, outInit,
        array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs ⋆ Rrest,
        hmInit, hVal, hbetaL.trans hPp, by rw [hw2n0L, hPn],
        fun okP w2n1 out1 m2 hw2n1L hm2 hokP => ?_⟩)
  fsteps_straight
  cases okP
  · refine wp_jnz_f rfl ?_; fsteps_straight
    exact hJep false m2 ⟨w2n1, thTmp0, out1, by rw [hw2n1L, hPn], hthTmp0L,
      hPack w2n1 out1 m2 hm2, fun h => nomatch h⟩
  · obtain ⟨hPhiF, hBetaFin, hBox, sβ, hsβ, hPhiBd⟩ := hokP rfl
    refine wp_jnz_t rfl ?_; fsteps_straight
    refine wp_ld_f64_eq (workPtr + 192#64) out1.toWords 1 out1.P_hi (sep_pull_l4_r ▸ hm2) rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    have hDualMem :
        (CscProbMem (workPtr + 64#64) psP pbP ⋆
          (if certPtr + 16#64 = 0#64 then emp else array64 (certPtr + 16#64) betaWs) ⋆
          array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs ⋆
          BwenCertOutMem (workPtr + 192#64) out1 ⋆
          (betaOptMem ⋆ array64 (workPtr + 264#64) w2n1 ⋆ Rrest)) m2 := by
      rw [hBetaOptEq] at hm2
      let PR := CscProbMem (workPtr + 64#64) psP pbP
      let B1 := if certPtr + 16#64 = 0#64 then emp else array64 (certPtr + 16#64) betaWs
      let B2 := betaOptMem
      let W2 := array64 (workPtr + 264#64) w2n1
      let O := BwenCertOutMem (workPtr + 192#64) out1
      let TC := array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs
      change (PR ⋆ (B1 ⋆ B2) ⋆ W2 ⋆ O ⋆ (TC ⋆ Rrest)) m2 at hm2
      change (PR ⋆ B1 ⋆ TC ⋆ O ⋆ (B2 ⋆ W2 ⋆ Rrest)) m2
      have heq : (PR ⋆ (B1 ⋆ B2) ⋆ W2 ⋆ O ⋆ (TC ⋆ Rrest)) =
          (PR ⋆ B1 ⋆ TC ⋆ O ⋆ (B2 ⋆ W2 ⋆ Rrest)) := by
        rw [← sep_assoc PR B1 B2, sep_assoc (PR ⋆ B1) B2 W2,
          sep_assoc (PR ⋆ B1) (B2 ⋆ W2) O, sep_comm (B2 ⋆ W2) O,
          ← sep_assoc (PR ⋆ B1) O (B2 ⋆ W2),
          sep_assoc (PR ⋆ B1 ⋆ O) (B2 ⋆ W2) (TC ⋆ Rrest),
          sep_swap_2 (A := B2 ⋆ W2) (B := TC),
          ← sep_assoc (PR ⋆ B1 ⋆ O) TC ((B2 ⋆ W2) ⋆ Rrest),
          sep_assoc (PR ⋆ B1) O TC, sep_comm O TC, ← sep_assoc (PR ⋆ B1) TC O]
      exact heq ▸ hm2
    refine wp_group_1 fun J2 hJ2 => ?_; fsteps_straight
    apply head_wp_call
      (vs := (workPtr + 64#64, certPtr + 16#64,
        certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat), workPtr + 192#64, ()))
    · change (workPtr + 64#64, certPtr + 16#64, certPtr + 16#64 + psP.p * 8#64,
          workPtr + 192#64, ()) = _
      rw [hThetaCertAddr]
    refine hDual _ m2 _ X ⟨psP, pbP, M, P, betaWs, thCertWs, out1,
      betaOptMem ⋆ array64 (workPtr + 264#64) w2n1 ⋆ Rrest,
      hDualMem, hVal, fun _ => hbetaL.trans hPp, hthCertL.trans hPn,
      fun okD out2 m3 hEqD hokD => ?_⟩
    have hm3Pack :
        (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
          array64 (workPtr + 264#64) w2n1 ⋆ BwenCertOutMem (workPtr + 192#64) out2 ⋆
          (array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs ⋆ Rrest))
          m3 := by
      have hm3 := hEqD.2.2.2.2.2
      rw [hBetaOptEq]
      let PR := CscProbMem (workPtr + 64#64) psP pbP
      let B1 := if certPtr + 16#64 = 0#64 then emp else array64 (certPtr + 16#64) betaWs
      let B2 := betaOptMem
      let W2 := array64 (workPtr + 264#64) w2n1
      let O := BwenCertOutMem (workPtr + 192#64) out2
      let TC := array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thCertWs
      change (PR ⋆ B1 ⋆ TC ⋆ O ⋆ (B2 ⋆ W2 ⋆ Rrest)) m3 at hm3
      change (PR ⋆ (B1 ⋆ B2) ⋆ W2 ⋆ O ⋆ (TC ⋆ Rrest)) m3
      have heq : (PR ⋆ (B1 ⋆ B2) ⋆ W2 ⋆ O ⋆ (TC ⋆ Rrest)) =
          (PR ⋆ B1 ⋆ TC ⋆ O ⋆ (B2 ⋆ W2 ⋆ Rrest)) := by
        rw [← sep_assoc PR B1 B2, sep_assoc (PR ⋆ B1) B2 W2,
          sep_assoc (PR ⋆ B1) (B2 ⋆ W2) O, sep_comm (B2 ⋆ W2) O,
          ← sep_assoc (PR ⋆ B1) O (B2 ⋆ W2),
          sep_assoc (PR ⋆ B1 ⋆ O) (B2 ⋆ W2) (TC ⋆ Rrest),
          sep_swap_2 (A := B2 ⋆ W2) (B := TC),
          ← sep_assoc (PR ⋆ B1 ⋆ O) TC ((B2 ⋆ W2) ⋆ Rrest),
          sep_assoc (PR ⋆ B1) O TC, sep_comm O TC, ← sep_assoc (PR ⋆ B1) TC O]
      exact heq.symm ▸ hm3
    have hm3W := hPack w2n1 out2 m3 hm3Pack
    fsteps_straight
    cases okD
    · refine wp_jnz_f rfl ?_; fsteps_straight
      exact hJep false m3 ⟨w2n1, thTmp0, out2, by rw [hw2n1L, hPn], hthTmp0L, hm3W,
        fun h => nomatch h⟩
    · obtain ⟨hDloF, _, C, hDloBd, hCb⟩ := hokD rfl
      refine wp_jnz_t rfl ?_; fsteps_straight
      refine head_wp_call (vs := (out1.P_hi, cws.getD 0 0#64, workPtr + 192#64, ())) rfl
        (hFinalize (out1.P_hi, cws.getD 0 0#64, workPtr + 192#64, ()) m3 _ X ⟨out2, _,
          sep_swap_2 ▸ hm3W, fun okF out3 m4 hm4 hokF => ?_⟩)
      fsteps_straight
      refine hJep okF m4 ⟨w2n1, thTmp0, out3, by rw [hw2n1L, hPn], hthTmp0L,
        sep_swap_2 ▸ hm4, fun hT => ?_⟩
      obtain ⟨hp3, hd3, _, hErr3, hGapF, hGapNN, _, _, hDiff, hGapLe⟩ := hokF hT
      rw [hbetaTk]
      refine ⟨hErr3, M, P, hVal, hbetaL.trans hPp, htolF, htolNN, hd3 ▸ hDloF, hp3 ▸ hPhiF,
        hGapF, hGapNN, hGapLe htolF, hp3 ▸ hd3 ▸ hDiff, hBetaFin, sβ,
        fun i => f64ValRat (thCertWs.getD i.val 0#64), C, hBox, hsβ, hp3 ▸ hPhiBd,
        hd3 ▸ hDloBd, hCb⟩

private theorem csc_check_post_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hValidate : Γ.Has "bwen_csc_validate_prob" bwenCscValidateProbSpec)
    {probPtr certPtr clen workPtr probPtrW outPtrW offW : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws rest33 : List (BitVec 64)}
    {psP : BwenCscProbStruct} {pbP : CscProbBufs} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {kEp : Val .bool → Expr Val Cont [i64]}
    {kNoTh : Val i64 → Val i64 → Val f64 → Val i64 → Tup Cont [[.bool]] → Expr Val Cont [i64]}
    {kHasTh : Val i64 → Val f64 → Val i64 → Val i64 → Tup Cont [[.bool]] → Expr Val Cont [i64]}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 192#64)
    (hW2 : offW = 264#64)
    (hcl : clen.toNat = cb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwwsGe33 : 33 ≤ wws.length) (hcwsL : cws.length = cb.length / 8)
    (_hcwsB : bytes64 cws = cb) (hcb8 : cb.length % 8 = 0)
    (hrest33L : rest33.length = wws.length - 33)
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hprobWorkNe : workPtr + 64#64 ≠ 0#64)
    (hpwsB : bytes64 pws = pb) (hLayout : ParsedCscProbLayout probPtr pws psP pbP)
    (h3nLe : 3 * psP.n.toNat ≤ rest33.length)
    (hm1 : (bytes probPtr pb ⋆
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        (array64 (certPtr + 16#64) (cws.drop 2) ⋆
          (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
            psP.n, psP.p] ⋆
            (BwenCscProbMem (workPtr + 64#64) psP ⋆
              (BwenCertOutMem (workPtr + 192#64) out0 ⋆
                (array64 (workPtr + 264#64) rest33 ⋆ R))))))) m1)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m')
    (hkEp : ∀ (Rtail0 : Mem 64 → Prop) (ok : Bool) (mEp : Mem 64),
      (∀ m0, (CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0 →
        (bytes probPtr (bytes64 pws) ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆ emp) m0) →
      cws.length = 2 + psP.p.toNat +
        (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0) →
      CscEpilogueInv certPtr workPtr cb cws (rest33.drop (3 * psP.n.toNat))
        psP pbP R Rtail0 ok mEp →
      wp Γ Q X (kEp ok) mEp)
    (hkNoTh : ∀ (M : CscMat) (P : UnifiedProb) (Rtail0 : Mem 64 → Prop)
      (Js : Tup Cont [[.bool]]) (mInit : Mem 64),
      (cws.getD 1 0#64 &&& 1#64) = 0#64 →
      cws.length = 2 + psP.p.toNat →
      ValidatedCscProb psP pbP M P →
      f64IsFinite (cws.getD 0 0#64) = true →
      0 ≤ f64ValRat (cws.getD 0 0#64) →
      (∀ (ok : Bool) (mEp : Mem 64),
        CscEpilogueInv certPtr workPtr cb cws (rest33.drop (3 * psP.n.toNat))
          psP pbP R Rtail0 ok mEp → Js.1 (ok, ()) mEp) →
      (CscProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) (cws.drop 2) ⋆
        array64 (workPtr + 264#64) (rest33.take (2 * psP.n.toNat)) ⋆
        BwenCertOutMem (workPtr + 192#64)
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
            out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk⟩ ⋆
        (array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
          ((rest33.drop (2 * psP.n.toNat)).take psP.n.toNat) ⋆
          (Rtail0 ⋆ array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
            psP.n, psP.p] ⋆
          array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat)))
            (rest33.drop (3 * psP.n.toNat)) ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R))) mInit →
      wp Γ Q X (kNoTh (workPtr + 264#64) (workPtr + 264#64 + 2#64 * psP.n * 8#64)
        (cws.getD 0 0#64) (certPtr + 16#64) Js) mInit)
    (hkHasTh : ∀ (M : CscMat) (P : UnifiedProb) (Rtail0 : Mem 64 → Prop)
      (Js : Tup Cont [[.bool]]) (mInit : Mem 64),
      (cws.getD 1 0#64 &&& 1#64) ≠ 0#64 →
      cws.length = 2 + psP.p.toNat + psP.n.toNat →
      ValidatedCscProb psP pbP M P →
      f64IsFinite (cws.getD 0 0#64) = true →
      0 ≤ f64ValRat (cws.getD 0 0#64) →
      (∀ (ok : Bool) (mEp : Mem 64),
        CscEpilogueInv certPtr workPtr cb cws (rest33.drop (3 * psP.n.toNat))
          psP pbP R Rtail0 ok mEp → Js.1 (ok, ()) mEp) →
      (CscProbMem (workPtr + 64#64) psP pbP ⋆
        array64 (certPtr + 16#64) ((cws.drop 2).take psP.p.toNat) ⋆
        array64 (workPtr + 264#64) (rest33.take (2 * psP.n.toNat)) ⋆
        BwenCertOutMem (workPtr + 192#64)
          ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
            out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk⟩ ⋆
        (array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat))
          ((cws.drop 2).drop psP.p.toNat) ⋆
          (array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
            ((rest33.drop (2 * psP.n.toNat)).take psP.n.toNat) ⋆
            (Rtail0 ⋆ array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
              0#64, psP.n, psP.p] ⋆
            array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat)))
              (rest33.drop (3 * psP.n.toNat)) ⋆
            array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R)))) mInit →
      wp Γ Q X (kHasTh (workPtr + 264#64) (cws.getD 0 0#64) (certPtr + 16#64)
        (certPtr + 16#64 + psP.p * 8#64) Js) mInit) :
    wp Γ Q X (cscCheckPostSlice certPtr clen workPtr probPtrW outPtrW offW psP.n psP.p
      kEp kNoTh kHasTh) m1 := by
  subst hPW hOW hW2
  have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.1
  have hpM : psP.p.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn2_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLayout
  have hBufLens := parsedCscProbLayout_buf_lens hLayout
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let w2n0 := rest33.take (2 * psP.n.toNat)
  let thTmp0 := (rest33.drop (2 * psP.n.toNat)).take psP.n.toNat
  let tailWs := rest33.drop (3 * psP.n.toNat)
  have h2nLe : 2 * psP.n.toNat ≤ rest33.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) h3nLe
  have hw2n0L : w2n0.length = 2 * psP.n.toNat := List.length_take_of_le h2nLe
  have hthTmp0L : thTmp0.length = psP.n.toNat := by
    dsimp only [thTmp0]
    exact take_drop_len ((Nat.succ_mul 2 psP.n.toNat).symm ▸ h3nLe)
  have hRet0 : Q (0#64, ()) m1 := by
    refine rejoin_w33_ret0 hQ hwwsL hw8 hwb60 hwwsGe33
      (hdrWs := hdr2) (psP := psP) (out' := out0) (rest33' := rest33) rfl hrest33L ?_
    rw [hSpC]; dsimp only [hdr2]; simp only [sep_assoc] at hm1 ⊢; exact hm1
  dsimp only [cscCheckPostSlice]
  fsteps_straight
  have hmCert : (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ _) m1 := sep_swap_2 ▸ hm1
  -- `tol = bwen_csc_rd_f64(cert_buf, 0)` & `flags = bwen_csc_rd_u64(cert_buf, 8)`
  refine wp_ld_i64_eq certPtr _ 0 (cws.getD 0 0#64) hmCert (by simp)
    (list_lt 2 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq certPtr _ 1 (cws.getD 1 0#64) hmCert (by simp)
    (list_lt 2 rfl (by decide)) rfl ?_
  clear hmCert; fsteps_straight
  -- `has_theta ? (n * 8) : 0`
  let hasTh : Bool := ((cws.getD 1 0#64 &&& 1#64) != 0#64)
  refine wp_group_1 fun Jcl hJcl => ?_; fsteps_straight
  have hAfterCl : Jcl (if hasTh then psP.n * 8#64 else 0#64, ()) m1 := by
    apply hJcl (if hasTh then psP.n * 8#64 else 0#64) m1
    fsteps_straight
    refine wp_jnz_split (fun _ => by fsteps_straight; exact hRet0) (fun hclEqB => ?_)
    have hclEq : clen = 16#64 + psP.p * 8#64 + (if hasTh then psP.n * 8#64 else 0#64) :=
      bv64_eq_of_bne_false hclEqB
    have hcLenIf : cws.length = 2 + psP.p.toNat + (if hasTh then psP.n.toNat else 0) := by
      have h8c : 8 * cws.length = clen.toNat := by rw [hcwsL, mul8_div8_eq hcb8, hcl]
      have hrhs : 16#64 + psP.p * 8#64 + (if hasTh then psP.n * 8#64 else 0#64) =
          BitVec.ofNat 64 (8 * (2 + psP.p.toNat + if hasTh then psP.n.toNat else 0)) := by
        cases hasTh
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.add_zero]
          rw [bv64_mul8]; exact bv64_add8 2 psP.p.toNat
        · simp only [↓reduceIte]
          rw [bv64_mul8 psP.p, bv64_mul8 psP.n, bv64_add8 2 psP.p.toNat, bv64_add8]
      have hlt64 : 8 * (2 + psP.p.toNat + if hasTh then psP.n.toNat else 0) < 2 ^ 64 := by
        cases hasTh
        · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hpM 2)) (by decide)
        · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8
            (Nat.add_le_add (Nat.add_le_add_left hpM 2) hnM)) (by decide)
      have htn := congrArg BitVec.toNat (hclEq.trans hrhs)
      rw [← h8c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at htn
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) htn
    fsteps_straight
    -- `theta = has_theta ? (cert_buf + 16 + p * 8) : theta_tmp`
    refine wp_group_1 fun Jth hJth => ?_; fsteps_straight
    have hAfterTh : Jth (if hasTh then certPtr + 16#64 + psP.p * 8#64
        else workPtr + 264#64 + 2#64 * psP.n * 8#64, ()) m1 := by
      apply hJth _ m1
      fsteps_straight
      -- Split `probBuf` and `rest33` into `CscProbMem`, `w2n0`, `thTmp0`, `tailWs`
      have hmPre : (array64 (workPtr + 192#64) out0.toWords ⋆
          (array64 workPtr hdr2 ⋆
            ((CscProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
              ((array64 (workPtr + 264#64) w2n0 ⋆
                array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
                array64 (workPtr + 264#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
              (bytes certPtr cb ⋆ R))))) m1 := by
        have hmS1 : ((bytes probPtr (bytes64 pws) ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆ emp) ⋆
            (BwenCertOutMem (workPtr + 192#64) out0 ⋆
              (array64 workPtr hdr2 ⋆
                (array64 (workPtr + 264#64) rest33 ⋆ (bytes certPtr cb ⋆ R))))) m1 := by
          rw [hpwsB, hSpC]; exact sep_post_to_split ▸ hm1
        have hmS2 := sep_mono hToProb0 hmS1
        rw [work_split3n workPtr rest33 psP.n.toNat h3nLe] at hmS2
        exact sep_post_from_split ▸ hmS2
      dsimp only [BwenCertOutStruct.toWords] at hmPre
      -- 7 stores initializing `out` (`outInit`)
      refine wp_st_f64_at 0 hmPre (by simp) (list_lt 9 rfl (by decide)) fun mA hmA => ?_
      dsimp only [List.set, Arg.val] at hmA; fsteps_straight
      refine wp_st_f64_at 1 hmA rfl (list_lt 9 rfl (by decide)) fun mB hmB => ?_
      dsimp only [List.set, Arg.val] at hmB; fsteps_straight
      refine wp_st_f64_at 2 hmB rfl (list_lt 9 rfl (by decide)) fun mC hmC => ?_
      dsimp only [List.set, Arg.val] at hmC; fsteps_straight
      refine wp_st_f64_at 3 hmC rfl (list_lt 9 rfl (by decide)) fun mD hmD => ?_
      dsimp only [List.set, Arg.val] at hmD; fsteps_straight
      refine wp_st_i64_at 6 hmD rfl (list_lt 9 rfl (by decide)) fun mE hmE => ?_
      dsimp only [List.set, Arg.val] at hmE; fsteps_straight
      refine wp_st_i64_at 7 hmE rfl (list_lt 9 rfl (by decide)) fun mF hmF => ?_
      dsimp only [List.set, Arg.val] at hmF; fsteps_straight
      refine wp_st_i64_at 8 hmF rfl (list_lt 9 rfl (by decide)) fun mInit hmInit => ?_
      dsimp only [List.set, Arg.val] at hmInit; fsteps_straight
      clear hmPre hmA hmB hmC hmD hmE hmF
      let outInit : BwenCertOutStruct :=
        ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
          out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk⟩
      -- Epilogue join (`ok : bool`)
      refine wp_join_group
        (fun (xs : Tup Val [.bool]) mEp =>
          CscEpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 mEp)
        (fun _ ⟨ok, ⟨⟩⟩ mEp hEp => hkEp Rtail0 ok mEp hFromProb0 hcLenIf hEp)
        (fun Jep hJep => ?_)
      fsteps_straight
      refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
        (hValidate (workPtr + 64#64, ()) mInit _ X
          ⟨fun h => absurd h hprobWorkNe, fun _ =>
            ⟨psP, pbP, _, by
              have h1 := sep_pull_r3 ▸ hmInit
              rw [sep_assoc (CscProbMem (workPtr + 64#64) psP pbP) Rtail0] at h1
              exact h1, fun _ _ _ => hBufLens, fun okV hokV => ?_⟩⟩)
      fsteps_straight
      cases okV
      · refine wp_jnz_f rfl ?_; fsteps_straight
        refine wp_st_i64_at 8 hmInit rfl (list_lt 9 rfl (by decide)) fun mErr hmErr => ?_
        dsimp only [List.set, Arg.val] at hmErr; fsteps_straight
        refine hJep (false, ()) mErr ⟨w2n0, thTmp0, { outInit with errCode := bwenErrBadProb },
          hw2n0L, hthTmp0L, sep_swap_2 ▸ hmErr, fun h => nomatch h⟩
      · obtain ⟨M, P, hVal⟩ := hokV rfl
        refine wp_jnz_t rfl ?_; fsteps_straight
        refine wp_group_1 fun Jval hJval => ?_; fsteps_straight
        refine wp_group_unit fun Jbad hJbad => ?_; fsteps_straight
        have hBad : Jbad () mInit := by
          apply hJbad mInit; fsteps_straight
          refine wp_st_i64_at 8 hmInit rfl (list_lt 9 rfl (by decide)) fun mErr hmErr => ?_
          dsimp only [List.set, Arg.val] at hmErr; fsteps_straight
          refine hJep (false, ()) mErr ⟨w2n0, thTmp0, { outInit with errCode := bwenErrBadProb },
            hw2n0L, hthTmp0L, sep_swap_2 ▸ hmErr, fun h => nomatch h⟩
        clear hJbad
        -- `iv_is_finite(tol)` & `tol >= 0.0`
        refine wp_jnz_split (fun hTolFinB => ?_) (fun _ => by fsteps_straight; exact hBad)
        fsteps_straight
        refine wp_jnz_split (fun hTolGeB => ?_) (fun _ => by fsteps_straight; exact hBad)
        clear hBad
        have htolF : f64IsFinite (cws.getD 0 0#64) = true :=
          (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hTolFinB)
        have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) :=
          (fcmpLeaf_ge_zero_iff htolF).mp hTolGeB
        fsteps_straight
        -- `if (!has_theta)` join -> dispatches to `kNoTh` or `kHasTh`
        refine wp_group_1 fun Jcore hJcore => ?_; fsteps_straight
        by_cases hThZ : (cws.getD 1 0#64 &&& 1#64) = 0#64
        · have hHasF : hasTh = false := by dsimp only [hasTh]; exact bv64_bne_false_of_eq hThZ
          have hcLenNo : cws.length = 2 + psP.p.toNat := by
            simp only [hHasF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcLenIf
            exact hcLenIf
          refine wp_jnz_f hHasF ?_; fsteps_straight
          refine wp_group_1 fun Js hJs => ?_; fsteps_straight
          refine hkNoTh M P Rtail0 (Js, ()) mInit hThZ hcLenNo hVal htolF htolNN
            (fun ok mEp hEp => hJs ok mEp (by fsteps_straight; exact hJep (ok, ()) mEp hEp)) ?_
          rw [hSpC] at hmInit
          exact sep_pack_no_theta.symm ▸ (sep_swap_2 ▸ hmInit)
        · have hHasT : hasTh = true := by dsimp only [hasTh]; exact bne_iff_ne.mpr hThZ
          have hcLenHas : cws.length = 2 + psP.p.toNat + psP.n.toNat := by
            simp only [hHasT, ↓reduceIte] at hcLenIf; exact hcLenIf
          have hpLeDrop : psP.p.toNat ≤ (cws.drop 2).length := by
            rw [List.length_drop, hcLenHas, Nat.add_assoc, Nat.add_sub_cancel_left]
            exact Nat.le_add_right _ _
          refine wp_jnz_t hHasT ?_; fsteps_straight
          refine wp_group_1 fun Js hJs => ?_; fsteps_straight
          simp only [hHasT, ↓reduceIte]
          refine hkHasTh M P Rtail0 (Js, ()) mInit hThZ hcLenHas hVal htolF htolNN
            (fun ok mEp hEp => hJs ok mEp (by fsteps_straight; exact hJep (ok, ()) mEp hEp)) ?_
          rw [hSpC, array64_split_at (certPtr + 16#64) (cws.drop 2) psP.p.toNat hpLeDrop] at hmInit
          exact sep_pack_has_theta.symm ▸ (sep_swap_2 ▸ hmInit)
    clear hJth
    by_cases hThZ : (cws.getD 1 0#64 &&& 1#64) = 0#64
    · have hHasF : hasTh = false := by dsimp only [hasTh]; exact bv64_bne_false_of_eq hThZ
      refine wp_jnz_f hHasF ?_; fsteps_straight
      have h := hAfterTh; simp only [hHasF, Bool.false_eq_true, ↓reduceIte] at h; exact h
    · have hHasT : hasTh = true := by dsimp only [hasTh]; exact bne_iff_ne.mpr hThZ
      refine wp_jnz_t hHasT ?_; fsteps_straight
      have h := hAfterTh; simp only [hHasT, ↓reduceIte] at h; exact h
  clear hJcl
  by_cases hThZ : (cws.getD 1 0#64 &&& 1#64) = 0#64
  · have hHasF : hasTh = false := by dsimp only [hasTh]; exact bv64_bne_false_of_eq hThZ
    refine wp_jnz_f hHasF ?_; fsteps_straight
    have h := hAfterCl; simp only [hHasF, Bool.false_eq_true, ↓reduceIte] at h; exact h
  · have hHasT : hasTh = true := by dsimp only [hasTh]; exact bne_iff_ne.mpr hThZ
    refine wp_jnz_t hHasT ?_; fsteps_straight
    have h := hAfterCl; simp only [hHasT, ↓reduceIte] at h; exact h

private theorem csc_check_init_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hwl : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m')
    (hK : ∀ (wws : List (BitVec 64)) (m0 : Mem 64),
      wws.length = wb.length / 8 → wb.length % 8 = 0 → 8 ≤ wws.length →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m0 →
      wp Γ Q X k m0) :
    wp Γ Q X (cscCheckInitSlice workPtr wlen k) mem := by
  have hRet0 : Q (0#64, ()) mem := hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  dsimp only [cscCheckInitSlice]; fsteps_straight
  by_cases hw0 : workPtr = 0#64
  · refine wp_jnz_t (beq_iff_eq.mpr hw0) ?_; fsteps_straight; exact hRet0
  refine wp_jnz_f (beq_eq_false_iff_ne.mpr hw0) ?_; fsteps_straight
  by_cases hwLt64 : wlen.toNat < 64
  · refine wp_jnz_t (decide_eq_true_iff.mpr hwLt64) ?_; fsteps_straight; exact hRet0
  refine wp_jnz_f (decide_eq_false_iff_not.mpr hwLt64) ?_; fsteps_straight
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64
  · refine wp_jnz_f (by change (((workPtr ||| wlen) &&& 7#64) != 0#64) = false; rw [hwAl]; rfl) ?_
    have hw8 : wb.length % 8 = 0 := hwl ▸ mod8_of_or_and7 workPtr wlen hwAl
    obtain ⟨wws, hwwsL, hwwsB⟩ :=
      GrindCheckers.Common.exists_words64 (wb.length / 8) wb (mul8_div8_eq hw8).symm
    have h8eq : 8 * wws.length = wb.length := by rw [hwwsL, mul8_div8_eq hw8]
    have h8wws : 8 * wws.length ≤ 2 ^ 64 := h8eq.symm ▸ le_pow64_of_lt_pow60 hwb60
    have hwwsGe8 : 8 ≤ wws.length := by
      rw [hwwsL]; exact div8_ge_of_not_lt hw8 (hwl ▸ hwLt64)
    have hmW8 : (array64 workPtr [wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64,
        wws.getD 3 0#64, wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64] ⋆
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R))
        mem := by
      rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
        array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
      exact sep_w8_split ▸ hm
    clear hm; fsteps_straight
    -- 8 header writes (0:u64, 1:f64, 2:f64, 3:f64, 4:u64, 5:u64, 6:u64, 7:u64)
    refine wp_group_unit fun J0 hJ0 => ?_; fsteps_straight
    refine wp_st_i64_at 0 hmW8 (by simp) (list_lt 8 rfl (by decide)) fun m0 hm0 => ?_
    dsimp only [List.set, Arg.val] at hm0; fsteps_straight; clear J0 hJ0; fsteps_straight
    refine wp_group_unit fun J1f hJ1f => ?_; fsteps_straight
    refine wp_group_unit fun J1u hJ1u => ?_; fsteps_straight
    refine wp_st_i64_at 1 hm0 (by simp) (list_lt 8 rfl (by decide)) fun m1 hm1 => ?_
    dsimp only [List.set, Arg.val] at hm1; fsteps_straight; clear J1u hJ1u J1f hJ1f; fsteps_straight
    refine wp_group_unit fun J2f hJ2f => ?_; fsteps_straight
    refine wp_group_unit fun J2u hJ2u => ?_; fsteps_straight
    refine wp_st_i64_at 2 hm1 (by simp) (list_lt 8 rfl (by decide)) fun m2 hm2 => ?_
    dsimp only [List.set, Arg.val] at hm2; fsteps_straight; clear J2u hJ2u J2f hJ2f; fsteps_straight
    refine wp_group_unit fun J3f hJ3f => ?_; fsteps_straight
    refine wp_group_unit fun J3u hJ3u => ?_; fsteps_straight
    refine wp_st_i64_at 3 hm2 (by simp) (list_lt 8 rfl (by decide)) fun m3 hm3 => ?_
    dsimp only [List.set, Arg.val] at hm3; fsteps_straight; clear J3u hJ3u J3f hJ3f; fsteps_straight
    refine wp_group_unit fun J4 hJ4 => ?_; fsteps_straight
    refine wp_st_i64_at 4 hm3 (by simp) (list_lt 8 rfl (by decide)) fun m4 hm4 => ?_
    dsimp only [List.set, Arg.val] at hm4; fsteps_straight; clear J4 hJ4; fsteps_straight
    refine wp_group_unit fun J5 hJ5 => ?_; fsteps_straight
    refine wp_st_i64_at 5 hm4 (by simp) (list_lt 8 rfl (by decide)) fun m5 hm5 => ?_
    dsimp only [List.set, Arg.val] at hm5; fsteps_straight; clear J5 hJ5; fsteps_straight
    refine wp_group_unit fun J6 hJ6 => ?_; fsteps_straight
    refine wp_st_i64_at 6 hm5 (by simp) (list_lt 8 rfl (by decide)) fun m6 hm6 => ?_
    dsimp only [List.set, Arg.val] at hm6; fsteps_straight; clear J6 hJ6; fsteps_straight
    refine wp_group_unit fun J7 hJ7 => ?_; fsteps_straight
    refine wp_st_i64_at 7 hm6 (by simp) (list_lt 8 rfl (by decide)) fun m7 hm7 => ?_
    dsimp only [List.set, Arg.val] at hm7; fsteps_straight; clear J7 hJ7; fsteps_straight
    exact hK wws m7 hwwsL hw8 hwwsGe8 hm7
  · refine wp_jnz_t (bne_iff_ne.mpr hwAl) ?_; fsteps_straight; exact hRet0

private theorem csc_check_mid_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hParse : Γ.Has "bwen_csc_parse_prob_bytes" bwenCscParseProbBytesSpec)
    {probPtr plen certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {wws : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0) (hwwsGe8 : 8 ≤ wws.length)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
      0#64, 0#64, 0#64] ⋆
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m0)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCscCheckBytesWitness pb cb wb') → Q (ret, ()) m')
    (hK : ∀ (pws cws rest33 : List (BitVec 64))
      (psP : BwenCscProbStruct) (pbP : CscProbBufs) (out0 : BwenCertOutStruct)
      (probPtrW outPtrW offW : BitVec 64) (m1 : Mem 64),
      probPtrW = workPtr + 64#64 → outPtrW = workPtr + 192#64 → offW = 264#64 →
      33 ≤ wws.length →
      cws.length = cb.length / 8 → bytes64 cws = cb → cb.length % 8 = 0 →
      rest33.length = wws.length - 33 →
      bytes certPtr cb = (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)) →
      workPtr + 64#64 ≠ 0#64 → bytes64 pws = pb → ParsedCscProbLayout probPtr pws psP pbP →
      3 * psP.n.toNat ≤ rest33.length →
      (bytes probPtr pb ⋆
        (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
          (array64 (certPtr + 16#64) (cws.drop 2) ⋆
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
              psP.n, psP.p] ⋆
              (BwenCscProbMem (workPtr + 64#64) psP ⋆
                (BwenCertOutMem (workPtr + 192#64) out0 ⋆
                  (array64 (workPtr + 264#64) rest33 ⋆ R))))))) m1 →
      wp Γ Q X (k probPtrW outPtrW offW psP.n psP.p) m1) :
    wp Γ Q X (cscCheckMidSlice probPtr plen certPtr clen workPtr wlen k) m0 := by
  have hRet0Hdr : Q (0#64, ()) m0 :=
    rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 rfl hm0
  dsimp only [cscCheckMidSlice]; fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hRet0Hdr) (fun _ => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hRet0Hdr) (fun _ => ?_); fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hRet0Hdr) (fun hclGe16B => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hRet0Hdr) (fun hcAlB => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hRet0Hdr) (fun hwGe264B => ?_)
  have hclGe16 : ¬(clen.toNat < 16) := decide_eq_false_iff_not.mp hclGe16B
  have hcAl : ((certPtr ||| clen) &&& 7#64) = 0#64 := bv64_eq_of_bne_false hcAlB
  have hwGe264 : ¬(wlen.toNat < 264) := decide_eq_false_iff_not.mp hwGe264B
  have hwwsGe33 : 33 ≤ wws.length := by
    rw [hwwsL]; exact div8_ge_of_not_lt hw8 (hwl ▸ hwGe264)
  have hcb8 : cb.length % 8 = 0 := hcl ▸ mod8_of_or_and7 certPtr clen hcAl
  obtain ⟨cws, hcwsL, hcwsB⟩ :=
    GrindCheckers.Common.exists_words64 (cb.length / 8) cb (mul8_div8_eq hcb8).symm
  have h8cEq : 8 * cws.length = cb.length := by rw [hcwsL, mul8_div8_eq hcb8]
  have h8cws : 8 * cws.length ≤ 2 ^ 64 := h8cEq.symm ▸ le_pow64_of_lt_pow60 hcb60
  have hcwsGe2 : 2 ≤ cws.length := by
    rw [hcwsL]; exact div8_ge_of_not_lt hcb8 (hcl ▸ hclGe16)
  have hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)) := by
    rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws,
      array64_split_at certPtr cws 2 hcwsGe2, list_take2_eq cws hcwsGe2]
  let rest8 := wws.drop 8
  have hrest8Ge25 : 25 ≤ rest8.length := by
    dsimp only [rest8]; rw [List.length_drop]; exact Nat.le_sub_of_add_le' hwwsGe33
  let hdr1 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  let ps0 := bwenCscProbOfList (rest8.take 16)
  let out0 := bwenCertOutOfList ((rest8.drop 16).take 9)
  let rest33 := rest8.drop 25
  have hrest33L : rest33.length = wws.length - 33 := by
    dsimp only [rest33, rest8]; rw [List.length_drop, List.length_drop, Nat.sub_sub]
  fsteps_straight
  have hmParse :
      (bytes probPtr pb ⋆ BwenCscProbMem (workPtr + 64#64) ps0 ⋆
        (array64 workPtr hdr1 ⋆
          (bytes certPtr cb ⋆ (BwenCertOutMem (workPtr + 192#64) out0 ⋆
            (array64 (workPtr + 264#64) rest33 ⋆ R))))) m0 := by
    rw [work_split33 workPtr rest8 hrest8Ge25] at hm0
    dsimp only [hdr1, ps0, out0, rest33, rest8] at hm0 ⊢
    have heq : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          0#64, 0#64] ⋆
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆
          (BwenCscProbMem (workPtr + 64#64) (bwenCscProbOfList ((wws.drop 8).take 16)) ⋆
            BwenCertOutMem (workPtr + 192#64) (bwenCertOutOfList (((wws.drop 8).drop 16).take 9)) ⋆
            array64 (workPtr + 264#64) ((wws.drop 8).drop 25)) ⋆ R)) =
        (bytes probPtr pb ⋆
          BwenCscProbMem (workPtr + 64#64) (bwenCscProbOfList ((wws.drop 8).take 16)) ⋆
          (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
            0#64, 0#64] ⋆
            (bytes certPtr cb ⋆
              (BwenCertOutMem (workPtr + 192#64)
                (bwenCertOutOfList (((wws.drop 8).drop 16).take 9)) ⋆
                (array64 (workPtr + 264#64) ((wws.drop 8).drop 25) ⋆ R))))) := by
      simp only [sep_assoc]
      rw [sep_swap_2 (B := bytes probPtr pb)]; congr 1
      rw [sep_pull_r3 (C := BwenCscProbMem (workPtr + 64#64) _)]
    exact heq ▸ hm0
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) m0 _ X
      ⟨pb, ps0,
        array64 workPtr hdr1 ⋆
          (bytes certPtr cb ⋆ (BwenCertOutMem (workPtr + 192#64) out0 ⋆
            (array64 (workPtr + 264#64) rest33 ⋆ R))),
        hmParse, hpl, hpb60, fun okP psP m1 hm1 hokP => ?_⟩)
  fsteps_straight
  cases okP
  · refine wp_jnz_f rfl ?_; fsteps_straight
    have hm1H : (array64 workPtr hdr1 ⋆
        ((bytes certPtr cb ⋆ (BwenCertOutMem (workPtr + 192#64) out0 ⋆
          (array64 (workPtr + 264#64) rest33 ⋆ R))) ⋆
          (bytes probPtr pb ⋆ BwenCscProbMem (workPtr + 64#64) psP))) m1 := by
      rw [sep_comm (bytes probPtr pb ⋆ BwenCscProbMem (workPtr + 64#64) psP),
        sep_assoc (array64 workPtr hdr1)] at hm1
      exact hm1
    refine wp_group_unit fun Jerr hJerr => ?_; fsteps_straight
    refine wp_st_i64_at 4 hm1H (by simp) (list_lt 8 rfl (by decide)) fun mErr hmErr => ?_
    dsimp only [List.set, Arg.val, hdr1] at hmErr; fsteps_straight
    clear Jerr hJerr; fsteps_straight
    refine rejoin_w33_ret0 hQ hwwsL hw8 hwb60 hwwsGe33
      (hdrWs := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64, 0#64, 0#64])
      (psP := psP) (out' := out0) (rest33' := rest33) rfl hrest33L ?_
    exact sep_mid_to_rejoin ▸ hmErr
  · obtain ⟨_, hprobWorkNe, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hokP rfl
    have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.1
    refine wp_jnz_t rfl ?_; fsteps_straight
    have hmPS : (array64 (workPtr + 64#64) psP.toWords ⋆
        (bytes probPtr pb ⋆ (array64 workPtr hdr1 ⋆ (bytes certPtr cb ⋆
          (BwenCertOutMem (workPtr + 192#64) out0 ⋆
            (array64 (workPtr + 264#64) rest33 ⋆ R)))))) m1 := by
      dsimp only [BwenCscProbMem] at hm1
      rw [sep_assoc (bytes probPtr pb), sep_swap_2 (A := bytes probPtr pb)] at hm1
      exact hm1
    refine wp_ld_i64_eq (workPtr + 64#64) psP.toWords 0 psP.n hmPS (by simp)
      (list_lt 16 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq (workPtr + 64#64) psP.toWords 1 psP.p hmPS rfl
      (list_lt 16 rfl (by decide)) rfl ?_
    clear hmPS; fsteps_straight
    have hm1H : (array64 workPtr hdr1 ⋆
        (bytes probPtr pb ⋆ BwenCscProbMem (workPtr + 64#64) psP ⋆
          (bytes certPtr cb ⋆ (BwenCertOutMem (workPtr + 192#64) out0 ⋆
            (array64 (workPtr + 264#64) rest33 ⋆ R))))) m1 := by
      rw [sep_comm (bytes probPtr pb ⋆ BwenCscProbMem (workPtr + 64#64) psP),
        sep_assoc (array64 workPtr hdr1)] at hm1
      rw [sep_comm (bytes certPtr cb ⋆ _)] at hm1
      exact hm1
    -- 2 header writes: `n` at offset 48, `p` at offset 56
    refine wp_group_unit fun Jn hJn => ?_; fsteps_straight
    refine wp_st_i64_at 6 hm1H (by simp) (list_lt 8 rfl (by decide)) fun mN hmN => ?_
    dsimp only [List.set, Arg.val, hdr1] at hmN; fsteps_straight; clear Jn hJn; fsteps_straight
    refine wp_group_unit fun Jp hJp => ?_; fsteps_straight
    refine wp_st_i64_at 7 hmN (by simp) (list_lt 8 rfl (by decide)) fun mP hmP => ?_
    dsimp only [List.set, Arg.val] at hmP; fsteps_straight; clear Jp hJp; fsteps_straight
    let hdr2 : List (BitVec 64) :=
      [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
    refine wp_jnz_split (fun _ => ?_) (fun hwGe3nB => ?_)
    · fsteps_straight
      refine rejoin_w33_ret0 hQ hwwsL hw8 hwb60 hwwsGe33
        (hdrWs := hdr2) (psP := psP) (out' := out0) (rest33' := rest33) rfl hrest33L ?_
      exact sep_mid_to_rejoin2 ▸ hmP
    · have h3nLe : 3 * psP.n.toNat ≤ rest33.length := by
        have hnot := decide_eq_false_iff_not.mp hwGe3nB
        have hrhs : (264#64 + 3#64 * psP.n * 8#64).toNat = 8 * (33 + 3 * psP.n.toNat) := by
          have h1 : 264#64 + 3#64 * psP.n * 8#64 =
              BitVec.ofNat 64 (8 * (33 + 3 * psP.n.toNat)) := by
            have h3n : (3#64 * psP.n).toNat = 3 * psP.n.toNat := by
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hnM) (by decide))
            rw [bv64_mul8 (3#64 * psP.n), h3n]
            exact bv64_add8 33 (3 * psP.n.toNat)
          rw [h1, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_left 8 (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnM) 33))
            (by decide))
        change ¬wlen.toNat < (264#64 + 3#64 * psP.n * 8#64).toNat at hnot
        rw [hrhs, hwl] at hnot
        have hle := div8_ge_of_not_lt hw8 hnot
        rw [hrest33L, hwwsL]; exact Nat.le_sub_of_add_le' hle
      fsteps_straight
      refine hK pws cws rest33 psP pbP out0 _ _ _ mP rfl (by congr 1) rfl hwwsGe33
        hcwsL hcwsB hcb8 hrest33L hSpC hprobWorkNe hpwsB hLayout h3nLe ?_
      rw [hSpC] at hmP
      exact sep_mid_to_post ▸ hmP

public theorem bwen_csc_check_bytes_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_csc_validate_prob" bwenCscValidateProbSpec)
    (hPrimal : Γ.Has "bwen_csc_primal_upper" bwenCscPrimalUpperSpec)
    (hDual : Γ.Has "bwen_csc_dual_lower" bwenCscDualLowerSpec)
    (hRescale : Γ.Has "bwen_csc_rescale_dual" bwenCscRescaleDualSpec)
    (hParse : Γ.Has "bwen_csc_parse_prob_bytes" bwenCscParseProbBytesSpec)
    (hFinalize : Γ.Has "bwen_csc_finalize_gap" bwenFinalizeGapSpec) :
    ∀ xs m Q X, bwenCscCheckBytesSpec xs m Q X →
      Func.wp Γ bwen_csc_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  refine func_wp_eq (csc_check_decomp probPtr plen certPtr clen workPtr wlen) ?_
  refine csc_check_init_slice_wp hm hwl hwb60 hQ fun wws m0 hwwsL hw8 hwwsGe8 hm0 => ?_
  refine csc_check_mid_slice_wp hParse hpl hcl hwl hpb60 hcb60 hwb60 hwwsL hw8 hwwsGe8 hm0 hQ
    fun pws cws rest33 psP pbP out0 probPtrW outPtrW offW m1
      hPW hOW hW2 hwwsGe33 hcwsL hcwsB hcb8 hrest33L hSpC hprobWorkNe hpwsB hLayout h3nLe hm1 => ?_
  have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.1
  have hThetaTmpAddr :
      workPtr + 264#64 + 2#64 * psP.n * 8#64 =
        workPtr + 264#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)) := by
    congr 1
    have h2n : (2#64 * psP.n).toNat = 2 * psP.n.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnM) (by decide))
    rw [bv64_mul8 (2#64 * psP.n), h2n]
  have hThetaCertAddr :
      certPtr + 16#64 + psP.p * 8#64 = certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat) := by
    rw [bv64_mul8]
  have htailL : (rest33.drop (3 * psP.n.toNat)).length = (wws.length - 33) - 3 * psP.n.toNat := by
    rw [List.length_drop, hrest33L]
  have h2nLe : 2 * psP.n.toNat ≤ rest33.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) h3nLe
  have hw2n0L : (rest33.take (2 * psP.n.toNat)).length = 2 * psP.n.toNat :=
    List.length_take_of_le h2nLe
  have hthTmp0L : ((rest33.drop (2 * psP.n.toNat)).take psP.n.toNat).length = psP.n.toNat :=
    take_drop_len ((Nat.succ_mul 2 psP.n.toNat).symm ▸ h3nLe)
  refine csc_check_post_slice_wp hValidate hPW hOW hW2 hcl hwb60 hwwsL hw8 hwwsGe33
    hcwsL hcwsB hcb8 hrest33L hSpC hprobWorkNe hpwsB hLayout h3nLe hm1 hQ ?_ ?_ ?_
  · intro Rtail0 ok mEp hFromProb0 hcLenIf hEp
    exact csc_check_epilogue_wp hOW hwwsL hw8 hwb60 hwwsGe33 hpwsB hcwsB hLayout
      hFromProb0 hcLenIf htailL (hrest33L ▸ h3nLe) hEp hQ
  · intro M P Rtail0 Js mInit _hThZ hcLen hVal htolF htolNN hJep hmInit
    have hbetaL : (cws.drop 2).length = psP.p.toNat := by
      rw [List.length_drop, hcLen, Nat.add_sub_cancel_left]
    exact csc_check_no_theta_core_wp hPrimal hRescale hFinalize hPW hOW rfl rfl rfl rfl
      hThetaTmpAddr hSpC rfl (List.take_of_length_le (Nat.le_of_eq hbetaL)) hbetaL
      hw2n0L hthTmp0L hVal htolF htolNN hJep hmInit
  · intro M P Rtail0 Js mInit _hThNz hcLen hVal htolF htolNN hJep hmInit
    have hpLeDrop : psP.p.toNat ≤ (cws.drop 2).length := by
      rw [List.length_drop, hcLen, Nat.add_assoc, Nat.add_sub_cancel_left]
      exact Nat.le_add_right _ _
    have hbetaL : ((cws.drop 2).take psP.p.toNat).length = psP.p.toNat :=
      List.length_take_of_le hpLeDrop
    have hthCertL : ((cws.drop 2).drop psP.p.toNat).length = psP.n.toNat := by
      rw [List.length_drop, List.length_drop, hcLen, Nat.add_assoc, Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left]
    have hCertSplitBeta : bytes certPtr cb =
        (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
          (array64 (certPtr + 16#64) ((cws.drop 2).take psP.p.toNat) ⋆
            array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat))
              ((cws.drop 2).drop psP.p.toNat))) := by
      rw [hSpC, array64_split_at (certPtr + 16#64) (cws.drop 2) psP.p.toNat hpLeDrop]
    exact csc_check_has_theta_core_wp hPrimal hDual hFinalize hPW hOW rfl rfl rfl rfl
      hThetaCertAddr hCertSplitBeta rfl hbetaL hthCertL hw2n0L hthTmp0L
      hVal htolF htolNN hJep hmInit

#assert_std3 bwen_csc_parse_prob_bytes_wp
#assert_std3 bwen_csc_check_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Csc.ParseAndEntry
