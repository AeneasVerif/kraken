/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.Checker.ParseAndEntry`: Wire Parser & Byte Entrypoint WP Proofs (`<= std3`)

Verifies the `BWN1` wire parser and top-level `canon3BufAbi` byte entrypoint of `bwen_checker.h`:
1. `bwen_parse_prob_bytes_wp`: zero-copy `BWN1` parser with exact bidirectional `ProbMem` ↔ `bytes`
   framing via `CheckerHelpers.bwn1_probBuf_split` AND full completeness converse.
2. `bwen_check_bytes_wp`: top-level byte-buffer certification entrypoint producing
   `BwenCheckBytesWitness` on return code `1#64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Pure Wire, Alignment, & Direct WP Micro-Helpers -/

private theorem wp_bind_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hP : P m) (hk : P m → wp Γ Q X e m) : wp Γ Q X e m :=
  hk hP

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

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

private theorem bv64_eq_of_bne_false {a b : BitVec 64} (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans h)

private theorem bv64_bne_false_of_eq {a b : BitVec 64} (h : a = b) : (a != b) = false := by
  rw [h]; simp only [bne, beq_self_eq_true, Bool.not_true]

private theorem wp_group_1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cont : Tup Val [t] → Expr Val Cont rs}
    {body : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J : Cont [t], (∀ v m', wp Γ Q X (cont (v, ())) m' → J (v, ()) m') →
      wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons cont .nil) body) m :=
  fun ⟨J, ⟨⟩⟩ ⟨hJ, _⟩ => h J (fun v m' hm' => hJ (v, ()) m' hm')

private theorem bytes64_inj {xs ys : List (BitVec 64)}
    (h : bytes64 xs = bytes64 ys) : xs = ys :=
  bytesOf64_inj (by rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, h])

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

private theorem sep_lc (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_rot3 (A B C D : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ D))) = (C ⋆ (A ⋆ (B ⋆ D))) := by
  rw [sep_lc B C, sep_lc A C]

private theorem toNat_mod8_of_and7 (b : BitVec 64) (h : (b &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 := by
  have h1 : b.toNat &&& 7 = 0 := by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and] at this; exact this
  rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.and_two_pow_sub_one_eq_mod]; exact h1

private theorem mod8_of_or_and7 (a b : BitVec 64) (h : ((a ||| b) &&& 7#64) = 0#64) :
    b.toNat % 8 = 0 :=
  toNat_mod8_of_and7 b (and7_right_of_or a b h)

private theorem list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | rfl
    | (simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide))

private theorem list_take2_eq (ws : List (BitVec 64)) (h : 2 ≤ ws.length) :
    ws.take 2 = [ws.getD 0 0#64, ws.getD 1 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _⟩⟩
  all_goals first
    | rfl
    | (simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide))

private theorem decodeProbWords_some_hdr {pws : List (BitVec 64)} {P : UnifiedProb}
    (h : decodeProbWords pws = some P) :
    8 ≤ pws.length ∧
    pws.getD 0 0#64 = bwenWireMagic ∧
    pws.getD 1 0#64 = bwenWireVersion ∧
    pws.getD 5 0#64 = 0#64 ∧
    1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
    1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
    (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
    bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      (pws.getD 4 0#64).toNat ≠ 0 ∧
    (pws.getD 7 0#64).toNat =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat ∧
    pws.length * 8 =
      bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
        (pws.getD 4 0#64).toNat := by
  unfold decodeProbWords at h
  by_cases hlt : pws.length < 8
  · simp only [hlt, ↓reduceIte] at h; cases h
  · simp only [hlt, ↓reduceIte] at h
    by_cases hhdr :
        pws.getD 0 0#64 = bwenWireMagic ∧
        pws.getD 1 0#64 = bwenWireVersion ∧
        pws.getD 5 0#64 = 0#64 ∧
        1 ≤ (pws.getD 2 0#64).toNat ∧ (pws.getD 2 0#64).toNat ≤ bwenMaxDim ∧
        1 ≤ (pws.getD 3 0#64).toNat ∧ (pws.getD 3 0#64).toNat ≤ bwenMaxDim ∧
        (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat ∧
        bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
          (pws.getD 4 0#64).toNat ≠ 0 ∧
        (pws.getD 7 0#64).toNat =
          bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
            (pws.getD 4 0#64).toNat ∧
        pws.length * 8 =
          bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
            (pws.getD 4 0#64).toNat
    · exact ⟨Nat.le_of_not_lt hlt, hhdr⟩
    · simp only [hhdr, ↓reduceDIte] at h; cases h

private theorem valid_dims_of_bwenProbBytesSize_ne_zero {n p ng : Nat}
    (h : bwenProbBytesSize n p ng ≠ 0) :
    1 ≤ n ∧ n ≤ bwenMaxDim ∧ 1 ≤ p ∧ p ≤ bwenMaxDim ∧ ng ≤ p := by
  unfold bwenProbBytesSize at h
  by_cases hbad : (n == 0 || p == 0 || n > bwenMaxDim || p > bwenMaxDim || ng > p) = true
  · simp only [hbad, ↓reduceIte] at h; exact absurd rfl h
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    rcases hbad with ⟨⟨⟨⟨hn0, hp0⟩, hnM⟩, hpM⟩, hngP⟩
    exact ⟨Nat.pos_of_ne_zero hn0, Nat.le_of_not_lt hnM,
      Nat.pos_of_ne_zero hp0, Nat.le_of_not_lt hpM, Nat.le_of_not_lt hngP⟩

private theorem bwenAlign8_le_add7 (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  unfold bwenAlign8
  have h := Nat.div_add_mod (x + 7) 8
  rw [Nat.mul_comm]
  exact Nat.le.intro h

private theorem bwenAlign8_bv_eq' (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (bwenAlign8 x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [bwenAlign8_bv_eq x hx, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (bwenAlign8_le_add7 x.toNat) hx)]

private theorem bv64_add_mul8_step {a : BitVec 64} {k : Nat} (x : BitVec 64)
    (h : a = BitVec.ofNat 64 (8 * k)) :
    a + x * 8#64 = BitVec.ofNat 64 (8 * (k + x.toNat)) := by
  rw [h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod]
  rw [Nat.mul_add, Nat.mul_comm x.toNat 8]

private theorem bv64_add_mul2_8_step {a : BitVec 64} {k : Nat} (x y : BitVec 64)
    (h : a = BitVec.ofNat 64 (8 * k)) :
    a + x * y * 8#64 = BitVec.ofNat 64 (8 * (k + x.toNat * y.toNat)) := by
  rw [h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
  rw [Nat.mul_add, Nat.mul_comm (x.toNat * y.toNat) 8]

private theorem bv64_add_ofNat8_step {a : BitVec 64} {k m : Nat}
    (h : a = BitVec.ofNat 64 (8 * k)) :
    a + BitVec.ofNat 64 (m * 8) = BitVec.ofNat 64 (8 * (k + m)) := by
  rw [h, ← BitVec.ofNat_add, Nat.mul_comm m 8, ← Nat.mul_add]

private theorem five_mul_eq (p : Nat) : p + p + p + p + p = 5 * p := by
  rw [show 5 = 4 + 1 from rfl, Nat.add_mul, Nat.one_mul,
    show 4 = 3 + 1 from rfl, Nat.add_mul, Nat.one_mul,
    show 3 = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul,
    show 2 = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]

private theorem bwenProb_ptrs_core (bufPtr nW pW : BitVec 64) :
    let n := nW.toNat; let p := pW.toNat
    let oY := 64#64 + nW * pW * 8#64
    let oLp := oY + nW * 8#64
    let oLn := oLp + pW * 8#64
    let oRho := oLn + pW * 8#64
    let oLo := oRho + pW * 8#64
    let oHi := oLo + pW * 8#64
    let oGp := oHi + pW * 8#64
    bufPtr + 64#64 = bufPtr + BitVec.ofNat 64 (8 * 8) ∧
    bufPtr + oY = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p)) ∧
    bufPtr + oLp = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n)) ∧
    bufPtr + oLn = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p)) ∧
    bufPtr + oRho = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p)) ∧
    bufPtr + oLo = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p)) ∧
    bufPtr + oHi = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p + p)) ∧
    bufPtr + oGp = bufPtr + BitVec.ofNat 64 (8 * (8 + n * p + n + p + p + p + p + p)) := by
  have h0 : (64#64 : BitVec 64) = BitVec.ofNat 64 (8 * 8) := rfl
  have h1 := bv64_add_mul2_8_step nW pW h0
  have h2 := bv64_add_mul8_step nW h1
  have h3 := bv64_add_mul8_step pW h2
  have h4 := bv64_add_mul8_step pW h3
  have h5 := bv64_add_mul8_step pW h4
  have h6 := bv64_add_mul8_step pW h5
  have h7 := bv64_add_mul8_step pW h6
  exact ⟨rfl, congrArg (bufPtr + ·) h1, congrArg (bufPtr + ·) h2, congrArg (bufPtr + ·) h3,
    congrArg (bufPtr + ·) h4, congrArg (bufPtr + ·) h5, congrArg (bufPtr + ·) h6,
    congrArg (bufPtr + ·) h7⟩

private theorem bwenProb_ptrs_grp (bufPtr nW pW ngW : BitVec 64)
    (hngM : ngW.toNat ≤ bwenMaxDim) :
    let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
    let oGp := 64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64
    let a1 := ((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64
    let a2 := (ngW * 4#64 + 7#64) &&& ~~~7#64
    let offGp := 8 + n * p + n + p + p + p + p + p
    let offGk := offGp + bwenAlign8 ((ng + 1) * 4) / 8
    let offGw := offGk + bwenAlign8 (ng * 4) / 8
    bufPtr + (oGp + a1) = bufPtr + BitVec.ofNat 64 (8 * offGk) ∧
    bufPtr + (oGp + a1 + a2) = bufPtr + BitVec.ofNat 64 (8 * offGw) := by
  have h1a : ngW.toNat + (1#64 : BitVec 64).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hngM 1) (by decide)
  have h1b : (ngW.toNat + 1) * 4 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) (by decide)
  have h1 : ((ngW + 1#64) * 4#64).toNat = (ngW.toNat + 1) * 4 := by
    rw [BitVec.toNat_mul, bv64_add_toNat ngW 1#64 h1a]
    exact Nat.mod_eq_of_lt h1b
  have h1c : ((ngW + 1#64) * 4#64).toNat + 7 < 2 ^ 64 := by
    rw [h1]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_right 4 (Nat.add_le_add_right hngM 1)) 7) (by decide)
  have ha1 : (((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 ((ngW.toNat + 1) * 4)) := by
    rw [bwenAlign8_bv_eq' _ h1c, h1]
  have h2b : ngW.toNat * 4 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 hngM) (by decide)
  have h2 : (ngW * 4#64).toNat = ngW.toNat * 4 := by
    rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt h2b
  have h2c : (ngW * 4#64).toNat + 7 < 2 ^ 64 := by
    rw [h2]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hngM) 7)
      (by decide)
  have ha2 : ((ngW * 4#64 + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 (bwenAlign8 (ngW.toNat * 4)) := by
    rw [bwenAlign8_bv_eq' _ h2c, h2]
  have hD1 := bwenAlign8_div8_mul8 ((ngW.toNat + 1) * 4)
  have hD2 := bwenAlign8_div8_mul8 (ngW.toNat * 4)
  have ha1' : ((ngW + 1#64) * 4#64 + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 ((bwenAlign8 ((ngW.toNat + 1) * 4) / 8) * 8) :=
    ha1.trans (congrArg (BitVec.ofNat 64) hD1.symm)
  have ha2' : (ngW * 4#64 + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 ((bwenAlign8 (ngW.toNat * 4) / 8) * 8) :=
    ha2.trans (congrArg (BitVec.ofNat 64) hD2.symm)
  have h0 : (64#64 : BitVec 64) = BitVec.ofNat 64 (8 * 8) := rfl
  have hGp : (64#64 + nW * pW * 8#64 + nW * 8#64 + pW * 8#64 + pW * 8#64 +
      pW * 8#64 + pW * 8#64 + pW * 8#64) =
      BitVec.ofNat 64 (8 * (8 + nW.toNat * pW.toNat + nW.toNat +
        pW.toNat + pW.toNat + pW.toNat + pW.toNat + pW.toNat)) :=
    bv64_add_mul8_step pW (bv64_add_mul8_step pW (bv64_add_mul8_step pW
      (bv64_add_mul8_step pW (bv64_add_mul8_step pW (bv64_add_mul8_step nW
        (bv64_add_mul2_8_step nW pW h0))))))
  have hGk := bv64_add_ofNat8_step (m := bwenAlign8 ((ngW.toNat + 1) * 4) / 8) hGp
  have hGw := bv64_add_ofNat8_step (m := bwenAlign8 (ngW.toNat * 4) / 8) hGk
  dsimp only
  rw [ha1', ha2']
  exact ⟨congrArg (bufPtr + ·) hGk, congrArg (bufPtr + ·) hGw⟩

private def bwenProbOfList (ws : List (BitVec 64)) : BwenProbStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64,
   ws.getD 8 0#64, ws.getD 9 0#64, ws.getD 10 0#64, ws.getD 11 0#64, ws.getD 12 0#64⟩

private theorem bwenProbOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 13) :
    (bwenProbOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨w12, _ | ⟨_, tl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · rfl
  · simp only [List.length_cons] at h
    exact absurd h (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 14 tl.length)))

private def bwenCertOutOfList (ws : List (BitVec 64)) : BwenCertOutStruct :=
  ⟨ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
   ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64, ws.getD 8 0#64⟩

private theorem bwenCertOutOfList_toWords {ws : List (BitVec 64)} (h : ws.length = 9) :
    (bwenCertOutOfList ws).toWords = ws := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6,
    _ | ⟨w7, _ | ⟨w8, _ | ⟨_, tl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · simp only [List.length_nil, List.length_cons] at h; exact absurd h (by decide)
  · rfl
  · simp only [List.length_cons] at h
    exact absurd h (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 10 tl.length)))

private theorem nat_div8_eq_of_mul8 {a b : Nat} (h : a * 8 = b * 8) : a = b :=
  Nat.eq_of_mul_eq_mul_right (by decide) h

private theorem nat_ge_add_right {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem nat_sub_ge_of_add_le {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le' h

private theorem len_drop_take_eq {α : Type} {xs : List α} {off len : Nat}
    (h : off + len ≤ xs.length) : ((xs.drop off).take len).length = len := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]

private theorem bwenAlign8_half_ge (k : Nat) : k ≤ 2 * (bwenAlign8 (k * 4) / 8) := by
  have h1 := bwenAlign8_div8_mul8 (k * 4)
  have h2 : k * 4 ≤ bwenAlign8 (k * 4) := by
    unfold bwenAlign8
    have hdm : 8 * ((k * 4 + 7) / 8) + (k * 4 + 7) % 8 = k * 4 + 7 := Nat.div_add_mod (k * 4 + 7) 8
    have hmod : (k * 4 + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    rw [Nat.mul_comm ((k * 4 + 7) / 8) 8]
    exact Nat.le_of_add_le_add_right
      (hdm ▸ Nat.add_le_add_left hmod (8 * ((k * 4 + 7) / 8)))
  have h3 : 4 * k ≤ 4 * (2 * (bwenAlign8 (k * 4) / 8)) := by
    rw [Nat.mul_comm 4 k, ← Nat.mul_assoc, show 4 * 2 = 8 by rfl, Nat.mul_comm 8, h1]; exact h2
  exact Nat.le_of_mul_le_mul_left h3 (by decide)

private theorem parsedProbLayout_buf_lens {bufPtr : BitVec 64} {pws : List (BitVec 64)}
    {ps : BwenProbStruct} {pb : ProbBufs}
    (hlay : ParsedProbLayout bufPtr pws ps pb) :
    pb.xWs.length = ps.n.toNat * ps.p.toNat ∧
    pb.yWs.length = ps.n.toNat ∧
    pb.lpWs.length = ps.p.toNat ∧
    pb.lnWs.length = ps.p.toNat ∧
    pb.rhoWs.length = ps.p.toNat ∧
    pb.loWs.length = ps.p.toNat ∧
    pb.hiWs.length = ps.p.toNat ∧
    (ps.nGroups.toNat > 0 → ps.nGroups.toNat ≤ ps.p.toNat →
      pb.gPtrWs.length = ps.nGroups.toNat + 1 ∧
      pb.gKindWs.length = ps.nGroups.toNat ∧
      pb.gWws.length = ps.nGroups.toNat) := by
  rcases hlay with ⟨_, _, _, _, _, _, _, hn1, hnM, hp1, hpM, hngP, hsz, _,
    _, _, _, _, _, _, _, hxW, hyW, hlpW, hlnW, hrhoW, hloW, hhiW, hgPos, _⟩
  let n := ps.n.toNat; let p := ps.p.toNat; let ng := ps.nGroups.toNat
  have hsz' := hsz
  rw [bwenProbBytesSize_eq_of_valid hn1 hnM hp1 hpM hngP] at hsz'
  dsimp only [bwenWireHdrBytes] at hsz'
  have hbase : 64 + n * p * 8 + n * 8 + p * 40 = (8 + n * p + n + 5 * p) * 8 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul,
      show 5 * p * 8 = p * 40 from by
        rw [Nat.mul_assoc, Nat.mul_comm 5 (p * 8), Nat.mul_assoc, show 8 * 5 = 40 from rfl]]
  have hlenEq : pws.length =
      if ng = 0 then 8 + n * p + n + 5 * p
      else 8 + n * p + n + 5 * p + bwenAlign8 ((ng + 1) * 4) / 8 +
        bwenAlign8 (ng * 4) / 8 + ng := by
    by_cases h0 : ng = 0
    · have hngt : ¬(ps.nGroups.toNat > 0) := by change ¬(0 < ng); rw [h0]; exact Nat.not_lt_zero 0
      simp only [hngt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      exact nat_div8_eq_of_mul8 (hsz'.symm.trans hbase)
    · have hgt : ps.nGroups.toNat > 0 := Nat.pos_of_ne_zero h0
      simp only [hgt, ↓reduceIte] at hsz'
      simp only [h0, ↓reduceIte]
      have h1 := bwenAlign8_div8_mul8 ((ng + 1) * 4)
      have h2 := bwenAlign8_div8_mul8 (ng * 4)
      have htot : 64 + n * p * 8 + n * 8 + p * 40 +
          bwenAlign8 ((ng + 1) * 4) + bwenAlign8 (ng * 4) + ng * 8 =
          (8 + n * p + n + 5 * p + bwenAlign8 ((ng + 1) * 4) / 8 +
            bwenAlign8 (ng * 4) / 8 + ng) * 8 := by
        rw [Nat.add_mul _ ng, Nat.add_mul _ (bwenAlign8 (ng * 4) / 8),
          Nat.add_mul _ (bwenAlign8 ((ng + 1) * 4) / 8), ← hbase, h1, h2]
      exact nat_div8_eq_of_mul8 (hsz'.symm.trans htot)
  have hCoreGe : 8 + n * p + n + 5 * p ≤ pws.length := by
    by_cases h0 : ng = 0
    · simp only [h0, ↓reduceIte] at hlenEq; exact Nat.le_of_eq hlenEq.symm
    · simp only [h0, ↓reduceIte] at hlenEq; rw [hlenEq]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _))
  have hSumEq : 8 + n * p + n + p + p + p + p + p = 8 + n * p + n + 5 * p := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
      ← Nat.add_assoc p p, ← Nat.add_assoc (p + p) p, ← Nat.add_assoc (p + p + p) p,
      five_mul_eq]
  have hC1 : 8 + n * p + n + p + p + p + p + p ≤ pws.length := by
    rw [hSumEq]; exact hCoreGe
  have hC2 := nat_ge_add_right hC1
  have hC3 := nat_ge_add_right hC2
  have hC4 := nat_ge_add_right hC3
  have hC5 := nat_ge_add_right hC4
  have hC6 := nat_ge_add_right hC5
  have hC7 := nat_ge_add_right hC6
  refine ⟨by rw [hxW]; exact len_drop_take_eq hC7,
    by rw [hyW]; exact len_drop_take_eq hC6,
    by rw [hlpW]; exact len_drop_take_eq hC5,
    by rw [hlnW]; exact len_drop_take_eq hC4,
    by rw [hrhoW]; exact len_drop_take_eq hC3,
    by rw [hloW]; exact len_drop_take_eq hC2,
    by rw [hhiW]; exact len_drop_take_eq hC1, fun hpos _ => ?_⟩
  have hne0 : ng ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne0, ↓reduceIte] at hlenEq
  obtain ⟨_, _, _, hgpW, hgkW, hgwW⟩ := hgPos hpos
  have hGpLen := bwenAlign8_half_ge (ng + 1)
  have hGkLen := bwenAlign8_half_ge ng
  have hG3 : 8 + n * p + n + p + p + p + p + p + bwenAlign8 ((ng + 1) * 4) / 8 +
      bwenAlign8 (ng * 4) / 8 + ng ≤ pws.length := by
    rw [hSumEq, hlenEq]; exact Nat.le_refl _
  have hG2 := nat_ge_add_right hG3
  have hG1 := nat_ge_add_right hG2
  refine ⟨?_, ?_, ?_⟩
  · rw [hgpW, List.length_take, unpackU64ToU32_length, len_drop_take_eq hG1,
      Nat.min_eq_left hGpLen]
  · rw [hgkW, List.length_take, unpackU64ToU32_length, len_drop_take_eq hG2,
      Nat.min_eq_left hGkLen]
  · rw [hgwW]; exact len_drop_take_eq hG3

private theorem work_split30 (w : BitVec 64) (rest8 : List (BitVec 64)) (h22 : 22 ≤ rest8.length) :
    array64 (w + 64#64) rest8 =
      (BwenProbMem (w + 64#64) (bwenProbOfList (rest8.take 13)) ⋆
        BwenCertOutMem (w + 168#64) (bwenCertOutOfList ((rest8.drop 13).take 9)) ⋆
        array64 (w + 240#64) (rest8.drop 22)) := by
  have h13le : 13 ≤ rest8.length := Nat.le_trans (by decide) h22
  have h9le : 9 ≤ (rest8.drop 13).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' h22
  have h13 : (rest8.take 13).length = 13 := List.length_take_of_le h13le
  have h9 : ((rest8.drop 13).take 9).length = 9 := List.length_take_of_le h9le
  rw [array64_split_at (w + 64#64) rest8 13 h13le,
    array64_split_at (w + 64#64 + BitVec.ofNat 64 (8 * 13)) (rest8.drop 13) 9 h9le,
    List.drop_drop]
  have ha1 : w + 64#64 + BitVec.ofNat 64 (8 * 13) = w + 168#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha2 : w + 168#64 + BitVec.ofNat 64 (8 * 9) = w + 240#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2]
  dsimp only [BwenProbMem, BwenCertOutMem]
  rw [bwenProbOfList_toWords h13, bwenCertOutOfList_toWords h9, sep_assoc]

private theorem work_join30 (w : BitVec 64) (hdrWs : List (BitVec 64))
    (ps' : BwenProbStruct) (out' : BwenCertOutStruct) (rest30' : List (BitVec 64))
    (hhdr : hdrWs.length = 8) (h8len : 8 * (30 + rest30'.length) ≤ 2 ^ 64) :
    (array64 w hdrWs ⋆ BwenProbMem (w + 64#64) ps' ⋆
      BwenCertOutMem (w + 168#64) out' ⋆ array64 (w + 240#64) rest30') =
    bytes w (bytes64 (hdrWs ++ ps'.toWords ++ out'.toWords ++ rest30')) := by
  have hlen : (hdrWs ++ ps'.toWords ++ out'.toWords ++ rest30').length = 30 + rest30'.length := by
    simp only [List.length_append, hhdr, bwenProbStruct_toWords_length,
      bwenCertOutStruct_toWords_length]
  rw [← array64_eq_bytes w _ (hlen.symm ▸ h8len)]
  dsimp only [BwenProbMem, BwenCertOutMem]
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, hhdr, bwenProbStruct_toWords_length,
    bwenCertOutStruct_toWords_length, sep_assoc]

private theorem two_mul_add_eq_three_mul (n : Nat) : 2 * n + n = 3 * n := by
  rw [Nat.succ_mul 2]

private theorem work_split3n (w : BitVec 64) (rest30 : List (BitVec 64)) (n : Nat)
    (h3n : 3 * n ≤ rest30.length) :
    array64 (w + 240#64) rest30 =
      (array64 (w + 240#64) (rest30.take (2 * n)) ⋆
        array64 (w + 240#64 + BitVec.ofNat 64 (8 * (2 * n))) ((rest30.drop (2 * n)).take n) ⋆
        array64 (w + 240#64 + BitVec.ofNat 64 (8 * (3 * n))) (rest30.drop (3 * n))) := by
  have h23 : 2 * n + n = 3 * n := two_mul_add_eq_three_mul n
  have h2le : 2 * n ≤ rest30.length := Nat.le_trans (h23 ▸ Nat.le_add_right (2 * n) n) h3n
  have hnle : n ≤ (rest30.drop (2 * n)).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' (h23.symm ▸ h3n)
  have ha : w + 240#64 + BitVec.ofNat 64 (8 * (2 * n)) + BitVec.ofNat 64 (8 * n) =
      w + 240#64 + BitVec.ofNat 64 (8 * (3 * n)) := by
    rw [BitVec.add_assoc (w + 240#64), ← BitVec.ofNat_add, ← Nat.mul_add, h23]
  rw [array64_split_at (w + 240#64) rest30 (2 * n) h2le,
    array64_split_at (w + 240#64 + BitVec.ofNat 64 (8 * (2 * n))) (rest30.drop (2 * n)) n hnle,
    List.drop_drop, ha, h23, sep_assoc]

private theorem work_join3n (w : BitVec 64) (w2nWs thetaWs tailWs : List (BitVec 64)) (n : Nat)
    (hw2 : w2nWs.length = 2 * n) (hth : thetaWs.length = n) :
    (array64 (w + 240#64) w2nWs ⋆
      array64 (w + 240#64 + BitVec.ofNat 64 (8 * (2 * n))) thetaWs ⋆
      array64 (w + 240#64 + BitVec.ofNat 64 (8 * (3 * n))) tailWs) =
    array64 (w + 240#64) (w2nWs ++ thetaWs ++ tailWs) := by
  rw [array64_append, array64_append]
  simp only [List.length_append, hw2, hth, two_mul_add_eq_three_mul n, sep_assoc]

private theorem bytes64_take_hdr (hdrWs rest : List (BitVec 64)) (hhdr : hdrWs.length = 8) :
    (bytes64 (hdrWs ++ rest)).take bwenOutHdrBytes = bytes64 hdrWs := by
  rw [bytes64_append]
  have hlen : (bytes64 hdrWs).length = bwenOutHdrBytes := by
    rw [bytes64_length_eq, hhdr]; rfl
  rw [← hlen, List.take_left]

private theorem decodeCertWords_of_words {n p : Nat} {cws : List (BitVec 64)}
    (hlen : cws.length = 2 + p + if (cws.getD 1 0#64 &&& 1#64) != 0#64 then n else 0)
    (htolFin : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64)) :
    ∃ ci : CertInput,
      decodeCertWords n p cws = some ci ∧
      ci.tolBits = cws.getD 0 0#64 ∧
      ci.betaBits = (cws.drop 2).take p := by
  unfold decodeCertWords
  have h2le : 2 ≤ cws.length := by
    rw [hlen]; exact Nat.le_trans (Nat.le_add_right 2 p) (Nat.le_add_right _ _)
  have hge2 : ¬(cws.length < 2) := Nat.not_lt.mpr h2le
  have hne : ¬(cws.length ≠ 2 + p + if (cws.getD 1 0#64 &&& 1#64) != 0#64 then n else 0) :=
    fun hc => hc hlen
  have htol : f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) :=
    ⟨htolFin, htolNN⟩
  simp only [hge2, hne, htol, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem mk_bwenCheckBytesWitness {probPtr : BitVec 64}
    {pb cb : List UInt8} {pws cws rest : List (BitVec 64)}
    {ps : BwenProbStruct} {pbP : ProbBufs} {P : UnifiedProb} {outC : BwenCertOutStruct}
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedProbLayout probPtr pws ps pbP)
    (hVal : ValidatedProb ps pbP P)
    (hcLen : cws.length = 2 + ps.p.toNat +
      if (cws.getD 1 0#64 &&& 1#64) != 0#64 then ps.n.toNat else 0)
    (herr : outC.errCode = bwenErrOk)
    (hw : UnifiedCertWitness P ((cws.drop 2).take ps.p.toNat)
      (cws.getD 0 0#64) outC.D_lo outC.P_hi outC.gap_hi) :
    let ows := [1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
      outC.screenedCount, ps.n, ps.p]
    BwenCheckBytesWitness pb cb (bytes64 (ows ++ rest)) := by
  obtain ⟨P', hnE, hpE, hngE, hdecP, hXE, hYE, hCE, hGpE, hGkE⟩ :=
    decodeProbWords_of_parsed_validated hLayout hVal
  have hw' := unifiedCertWitness_congr hnE hpE hngE hXE hYE hCE hGpE hGkE hw
  have hPn : P'.n = ps.n.toNat := hnE.trans hVal.1.symm
  have hPp : P'.p = ps.p.toNat := hpE.trans hVal.2.1.symm
  obtain ⟨ci, hdecC, htolE, hbetaE⟩ := decodeCertWords_of_words
    (n := P'.n) (p := P'.p) (by rw [hPn, hPp]; exact hcLen) hw'.2.1 hw'.2.2.1
  let ows := [1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
    outC.screenedCount, ps.n, ps.p]
  let hdr : OutHdr := ⟨1#64, outC.D_lo, outC.P_hi, outC.gap_hi, outC.errCode,
    outC.screenedCount, ps.n, ps.p⟩
  refine ⟨pws, cws, ows, P', ci, hdr, hpwsB, hdecP, hcwsB, hdecC,
    (bytes64_take_hdr ows rest rfl).symm, decodeOutHdr_of_words _ _ _ _ _ _ _ _ [],
    rfl, herr, hPn.symm, hPp.symm, ?_⟩
  rw [hbetaE, htolE, hPp]
  exact hw'

private theorem mul8_div8_eq {a : Nat} (hm : a % 8 = 0) : 8 * (a / 8) = a := by
  have h := Nat.div_add_mod a 8; rw [hm, Nat.add_zero] at h; exact h

private theorem le_pow64_of_lt_pow60 {a : Nat} (h : a < 2 ^ 60) : a ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))

private theorem lt_pow64_of_lt_pow60 {a : Nat} (h : a < 2 ^ 60) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem div8_ge_of_not_lt {a k : Nat} (hm : a % 8 = 0) (hge : ¬(a < 8 * k)) :
    k ≤ a / 8 := by
  have h1 : 8 * k ≤ 8 * (a / 8) := by rw [mul8_div8_eq hm]; exact Nat.le_of_not_lt hge
  exact Nat.le_of_mul_le_mul_left h1 (by decide)

private theorem rejoin_w8_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdrWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h8 : 8 ≤ wws.length) (hhl : hdrWs.length = 8)
    (hm' : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) (wws.drop 8) ⋆ R) m') :
    Q (0#64, ()) m' := by
  have hlen : (hdrWs ++ wws.drop 8).length = wws.length := by
    rw [List.length_append, hhl, List.length_drop, Nat.add_sub_of_le h8]
  have h8len : 8 * (hdrWs ++ wws.drop 8).length = wb.length := by
    rw [hlen, hwwsL, mul8_div8_eq hw8]
  have hcomb : (array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) (wws.drop 8)) =
      bytes workPtr (bytes64 (hdrWs ++ wws.drop 8)) := by
    rw [← array64_eq_bytes workPtr _ (h8len.symm ▸ le_pow64_of_lt_pow60 hwb60),
      array64_append, hhl]
  refine hQ 0#64 (bytes64 (hdrWs ++ wws.drop 8)) m'
    ((bytes64_length_eq _).trans h8len) (Or.inl rfl) ?_ (fun h => nomatch h)
  simp only [sep_assoc] at hm' ⊢
  rw [← sep_assoc (array64 workPtr hdrWs), hcomb] at hm'
  exact hm'

private theorem rejoin_w30_ret0 {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {wws hdrWs rest30' : List (BitVec 64)}
    {psP : BwenProbStruct} {out' : BwenCertOutStruct}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h30 : 30 ≤ wws.length)
    (hhl : hdrWs.length = 8) (hrl : rest30'.length = wws.length - 30)
    (hm' : (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
      array64 workPtr hdrWs ⋆ BwenCertOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 240#64) rest30' ⋆ bytes certPtr cb ⋆ R) m') :
    Q (0#64, ()) m' := by
  have h30r : 30 + rest30'.length = wws.length := by rw [hrl, Nat.add_sub_of_le h30]
  have h8len : 8 * (30 + rest30'.length) = wb.length := by rw [h30r, hwwsL, mul8_div8_eq hw8]
  have hcomb := work_join30 workPtr hdrWs psP out' rest30' hhl
    (h8len.symm ▸ le_pow64_of_lt_pow60 hwb60)
  have hlen : (bytes64 (hdrWs ++ psP.toWords ++ out'.toWords ++ rest30')).length = wb.length := by
    rw [bytes64_length_eq]
    simp only [List.length_append, hhl, bwenProbStruct_toWords_length,
      bwenCertOutStruct_toWords_length]
    exact h8len
  refine hQ 0#64 _ m' hlen (Or.inl rfl) ?_ (fun h => nomatch h)
  have hm1 : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      (array64 workPtr hdrWs ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
        BwenCertOutMem (workPtr + 168#64) out' ⋆ array64 (workPtr + 240#64) rest30') ⋆ R) m' := by
    simp only [sep_assoc] at hm' ⊢
    rw [sep_lc (BwenProbMem (workPtr + 64#64) psP) (array64 workPtr hdrWs)] at hm'
    rw [sep_lc (array64 (workPtr + 240#64) rest30') (bytes certPtr cb)] at hm'
    rw [sep_lc (BwenCertOutMem (workPtr + 168#64) out') (bytes certPtr cb)] at hm'
    rw [sep_lc (BwenProbMem (workPtr + 64#64) psP) (bytes certPtr cb)] at hm'
    rw [sep_lc (array64 workPtr hdrWs) (bytes certPtr cb)] at hm'
    exact hm'
  rw [hcomb] at hm1; exact hm1

private def EpilogueInv (certPtr workPtr : BitVec 64)
    (cb : List UInt8) (cws tailWs : List (BitVec 64))
    (psP : BwenProbStruct) (pbP : ProbBufs) (R Rtail0 : Mem 64 → Prop)
    (ok : Bool) (m : Mem 64) : Prop :=
  ∃ (w2n' th' : List (BitVec 64)) (out' : BwenCertOutStruct),
    w2n'.length = 2 * psP.n.toNat ∧
    th'.length = psP.n.toNat ∧
    (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
        bwenErrBadBuf, 0#64, psP.n, psP.p] ⋆
      BwenCertOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 240#64) w2n' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      bytes certPtr cb ⋆ R) m ∧
    (ok = true →
      out'.errCode = bwenErrOk ∧
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P ((cws.drop 2).take psP.p.toNat) (cws.getD 0 0#64)
          out'.D_lo out'.P_hi out'.gap_hi)

private theorem finish_check_bytes {probPtr certPtr workPtr : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws w2n' th' tailWs : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {out' : BwenCertOutStruct}
    {R Rtail0 : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} {okC : Bool}
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (rc, ()) m')
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (h30 : 30 ≤ wws.length)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hFromProb0 : ∀ m0, (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0 →
      (bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) psP ⋆ emp) m0)
    (hcLen : cws.length = 2 + psP.p.toNat +
      (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0))
    (hw2L : w2n'.length = 2 * psP.n.toNat) (hthL : th'.length = psP.n.toNat)
    (htailL : tailWs.length = (wws.length - 30) - 3 * psP.n.toNat)
    (h3nLe : 3 * psP.n.toNat ≤ wws.length - 30)
    (hm' : (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
      array64 workPtr [if okC then 1#64 else 0#64, out'.D_lo, out'.P_hi,
        out'.gap_hi, out'.errCode, out'.screenedCount, psP.n, psP.p] ⋆
      BwenCertOutMem (workPtr + 168#64) out' ⋆
      array64 (workPtr + 240#64) w2n' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      bytes certPtr cb ⋆ R) m')
    (hokC : okC = true →
      out'.errCode = bwenErrOk ∧
      ∃ P : UnifiedProb, ValidatedProb psP pbP P ∧
        UnifiedCertWitness P ((cws.drop 2).take psP.p.toNat) (cws.getD 0 0#64)
          out'.D_lo out'.P_hi out'.gap_hi) :
    Q (if okC then 1#64 else 0#64, ()) m' := by
  let hdrOut := [if okC then 1#64 else 0#64, out'.D_lo, out'.P_hi, out'.gap_hi,
    out'.errCode, out'.screenedCount, psP.n, psP.p]
  let rest30' := w2n' ++ th' ++ tailWs
  have hr30L : rest30'.length = wws.length - 30 := by
    dsimp only [rest30']
    rw [List.length_append, List.length_append, hw2L, hthL, htailL,
      two_mul_add_eq_three_mul, Nat.add_sub_of_le h3nLe]
  have h8len : 8 * (30 + rest30'.length) = wb.length := by
    rw [hr30L, Nat.add_sub_of_le h30, hwwsL, mul8_div8_eq hw8]
  have h1 : ((ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
      (array64 workPtr hdrOut ⋆ BwenCertOutMem (workPtr + 168#64) out' ⋆
        array64 (workPtr + 240#64) w2n' ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
        bytes certPtr cb ⋆ R)) m' := by
    simp only [sep_assoc] at hm' ⊢; exact hm'
  have hmP := sep_mono hFromProb0 h1
  rw [hpwsB, sep_emp] at hmP
  simp only [sep_assoc] at hmP
  rw [← sep_assoc (array64 (workPtr + 240#64) w2n'),
    ← sep_assoc (array64 (workPtr + 240#64) w2n' ⋆ _),
    work_join3n workPtr w2n' th' tailWs psP.n.toNat hw2L hthL] at hmP
  rw [sep_lc (BwenProbMem (workPtr + 64#64) psP) (array64 workPtr hdrOut),
    ← sep_assoc (array64 workPtr hdrOut),
    ← sep_assoc (array64 workPtr hdrOut ⋆ _),
    ← sep_assoc ((array64 workPtr hdrOut ⋆ _) ⋆ _)] at hmP
  change (bytes probPtr pb ⋆
    ((array64 workPtr hdrOut ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
      BwenCertOutMem (workPtr + 168#64) out' ⋆ array64 (workPtr + 240#64) rest30') ⋆
      (bytes certPtr cb ⋆ R))) m' at hmP
  rw [work_join30 workPtr hdrOut psP out' rest30' rfl
    (h8len.symm ▸ le_pow64_of_lt_pow60 hwb60)] at hmP
  have hwbLen :
      (bytes64 (hdrOut ++ psP.toWords ++ out'.toWords ++ rest30')).length = wb.length := by
    rw [bytes64_length_eq]
    have hL : (hdrOut ++ psP.toWords ++ out'.toWords ++ rest30').length = 30 + rest30'.length := by
      simp only [List.length_append, hdrOut, List.length_cons, List.length_nil,
        bwenProbStruct_toWords_length, bwenCertOutStruct_toWords_length]
    rw [hL]; exact h8len
  have hmFin : (bytes probPtr pb ⋆ bytes certPtr cb ⋆
      bytes workPtr (bytes64 (hdrOut ++ psP.toWords ++ out'.toWords ++ rest30')) ⋆ R) m' := by
    simp only [sep_assoc] at hmP ⊢
    rwa [sep_lc (bytes workPtr _) (bytes certPtr cb)] at hmP
  cases okC
  · exact hQ 0#64 _ m' hwbLen (Or.inl rfl) hmFin (fun h => nomatch h)
  · refine hQ 1#64 _ m' hwbLen (Or.inr rfl) hmFin fun _ => ?_
    obtain ⟨herr, P, hVal, hw⟩ := hokC rfl
    have heq : hdrOut ++ psP.toWords ++ out'.toWords ++ rest30' =
        [1#64, out'.D_lo, out'.P_hi, out'.gap_hi, out'.errCode,
          out'.screenedCount, psP.n, psP.p] ++
        (psP.toWords ++ out'.toWords ++ rest30') := by
      dsimp only [hdrOut]; simp only [List.append_assoc, ↓reduceIte]
    rw [heq]
    exact mk_bwenCheckBytesWitness hpwsB hcwsB hLayout hVal hcLen herr hw

private def probBufsOfWords (pws : List (BitVec 64)) (n p ng : Nat) : ProbBufs :=
  let offX := 8
  let offY := offX + n * p
  let offLp := offY + n
  let offLn := offLp + p
  let offRho := offLn + p
  let offLo := offRho + p
  let offHi := offLo + p
  let offGPtr := offHi + p
  let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
  let offGW := offGKind + bwenAlign8 (ng * 4) / 8
  { xWs := (pws.drop offX).take (n * p)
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

/-! ## 2. `bwen_parse_prob_bytes_wp` -/

private c0_subexpr_slice! parseHeadSlice from bwen_parse_prob_bytes_body at [] cut
  [kWrite at [to_jnz 7, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 3, jnzF]]

private c0_subexpr! parseWriteSub from bwen_parse_prob_bytes_body at
  [to_jnz 7, jnzF, to_call "bwen_prob_bytes_size", callSkip 1, to_jnz 3, jnzF]

private theorem parse_write_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {bufPtr probOutPtr : BitVec 64} {pBs : List UInt8} {pws : List (BitVec 64)}
    {ps0 : BwenProbStruct} {R : Mem 64 → Prop} {mem : Mem 64}
    (hbuf0 : bufPtr ≠ 0#64) (hpo0 : probOutPtr ≠ 0#64)
    (hpwsB : bytes64 pws = pBs) (h8pws : 8 * pws.length ≤ 2 ^ 64) (hpwsGe8 : 8 ≤ pws.length)
    (hMag : pws.getD 0 0#64 = bwenWireMagic) (hVer : pws.getD 1 0#64 = bwenWireVersion)
    (hFlg : pws.getD 5 0#64 = 0#64)
    (hn1 : 1 ≤ (pws.getD 2 0#64).toNat) (hnM : (pws.getD 2 0#64).toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ (pws.getD 3 0#64).toNat) (hpM : (pws.getD 3 0#64).toNat ≤ bwenMaxDim)
    (hngP : (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat)
    (hszEq : bwenProbBytesSize (pws.getD 2 0#64).toNat (pws.getD 3 0#64).toNat
      (pws.getD 4 0#64).toNat = pws.length * 8)
    (htotNat : (pws.getD 7 0#64).toNat = pws.length * 8)
    (hSplit8 : array64 bufPtr pws =
      (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
        pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
       array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8)))
    (hmP0 : (array64 probOutPtr [ps0.n, ps0.p, ps0.nGroups, ps0.pX, ps0.pY, ps0.pLamPos,
      ps0.pLamNeg, ps0.pRho, ps0.pLo, ps0.pHi, ps0.pGroupPtr, ps0.pGroupKind, ps0.pGroupW] ⋆
      (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
        pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
       array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆ R)) mem)
    (hQ : ∀ (ok : Bool) (ps' : BwenProbStruct) (m' : Mem 64),
      (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' →
      (bufPtr ≠ 0#64 → probOutPtr ≠ 0#64 →
        (∃ pws' P, bytes64 pws' = pBs ∧ decodeProbWords pws' = some P) → ok = true) →
      (ok = true →
        bufPtr ≠ 0#64 ∧ probOutPtr ≠ 0#64 ∧
        ∃ (pws' : List (BitVec 64)) (pb : ProbBufs) (Rtail : Mem 64 → Prop),
          bytes64 pws' = pBs ∧ ParsedProbLayout bufPtr pws' ps' pb ∧
          (∀ m0, (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m0 →
            (ProbMem probOutPtr ps' pb ⋆ Rtail) m0) ∧
          (∀ m0, (ProbMem probOutPtr ps' pb ⋆ Rtail) m0 →
            (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m0)) →
      Q (ok, ()) m') :
    wp Γ Q X (parseWriteSub bufPtr probOutPtr (pws.getD 2 0#64) (pws.getD 3 0#64)
      (pws.getD 4 0#64)) mem := by
  let nW := pws.getD 2 0#64
  let pW := pws.getD 3 0#64
  let ngW := pws.getD 4 0#64
  have hBack : ∀ (ps' : BwenProbStruct) (m' : Mem 64),
      (BwenProbMem probOutPtr ps' ⋆
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
          pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
         array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆ R)) m' →
      (bytes bufPtr pBs ⋆ BwenProbMem probOutPtr ps' ⋆ R) m' := by
    intro ps' m' hm'
    rw [← hpwsB, ← array64_eq_bytes bufPtr pws h8pws, hSplit8]
    simp only [sep_assoc] at hm' ⊢
    rw [sep_lc (BwenProbMem probOutPtr ps'), sep_lc (BwenProbMem probOutPtr ps')] at hm'
    exact hm'
  unfold parseWriteSub
  fsteps_straight
  refine wp_st_i64_at 0 hmP0 (BitVec.add_zero _).symm (list_lt 13 rfl (by decide)) fun m1 hm1 => ?_
  dsimp only [List.set, Arg.val] at hm1; fsteps_straight
  refine wp_st_i64_at 1 hm1 rfl (list_lt 13 rfl (by decide)) fun m2 hm2 => ?_
  dsimp only [List.set, Arg.val] at hm2; fsteps_straight
  refine wp_st_i64_at 2 hm2 rfl (list_lt 13 rfl (by decide)) fun m3 hm3 => ?_
  dsimp only [List.set, Arg.val] at hm3; fsteps_straight
  refine wp_st_i64_at 3 hm3 rfl (list_lt 13 rfl (by decide)) fun m4 hm4 => ?_
  dsimp only [List.set, Arg.val] at hm4; fsteps_straight
  refine wp_st_i64_at 4 hm4 rfl (list_lt 13 rfl (by decide)) fun m5 hm5 => ?_
  dsimp only [List.set, Arg.val] at hm5; fsteps_straight
  refine wp_st_i64_at 5 hm5 rfl (list_lt 13 rfl (by decide)) fun m6 hm6 => ?_
  dsimp only [List.set, Arg.val] at hm6; fsteps_straight
  refine wp_st_i64_at 6 hm6 rfl (list_lt 13 rfl (by decide)) fun m7 hm7 => ?_
  dsimp only [List.set, Arg.val] at hm7; fsteps_straight
  refine wp_st_i64_at 7 hm7 rfl (list_lt 13 rfl (by decide)) fun m8 hm8 => ?_
  dsimp only [List.set, Arg.val] at hm8; fsteps_straight
  refine wp_st_i64_at 8 hm8 rfl (list_lt 13 rfl (by decide)) fun m9 hm9 => ?_
  dsimp only [List.set, Arg.val] at hm9; fsteps_straight
  refine wp_st_i64_at 9 hm9 rfl (list_lt 13 rfl (by decide)) fun m10 hm10 => ?_
  dsimp only [List.set, Arg.val] at hm10; fsteps_straight
  clear hmP0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
  have hCore := bwenProb_ptrs_core bufPtr nW pW
  let n := nW.toNat; let p := pW.toNat; let ng := ngW.toNat
  let offX := 8; let offY := offX + n * p; let offLp := offY + n
  let offLn := offLp + p; let offRho := offLn + p
  let offLo := offRho + p; let offHi := offLo + p
  let offGPtr := offHi + p
  let offGKind := offGPtr + bwenAlign8 ((ng + 1) * 4) / 8
  let offGW := offGKind + bwenAlign8 (ng * 4) / 8
  refine wp_group_1 fun Jret hJret => ?_
  fsteps_straight
  refine wp_jnz_split (fun hNgGt => ?_) (fun hNgLe => ?_)
  · have hngPos : 0 < ngW.toNat := decide_eq_true_iff.mp hNgGt
    fsteps_straight
    refine wp_st_i64_at 10 hm10 rfl (list_lt 13 rfl (by decide)) fun m11 hm11 => ?_
    dsimp only [List.set, Arg.val] at hm11; fsteps_straight
    refine wp_st_i64_at 11 hm11 rfl (list_lt 13 rfl (by decide)) fun m12 hm12 => ?_
    dsimp only [List.set, Arg.val] at hm12; fsteps_straight
    refine wp_st_i64_at 12 hm12 rfl (list_lt 13 rfl (by decide)) fun m13 hm13 => ?_
    dsimp only [List.set, Arg.val] at hm13; fsteps_straight
    clear Jret hJret; fsteps_straight
    let ps' : BwenProbStruct :=
      ⟨nW, pW, ngW,
       bufPtr + BitVec.ofNat 64 (8 * offX),
       bufPtr + BitVec.ofNat 64 (8 * offY),
       bufPtr + BitVec.ofNat 64 (8 * offLp),
       bufPtr + BitVec.ofNat 64 (8 * offLn),
       bufPtr + BitVec.ofNat 64 (8 * offRho),
       bufPtr + BitVec.ofNat 64 (8 * offLo),
       bufPtr + BitVec.ofNat 64 (8 * offHi),
       bufPtr + BitVec.ofNat 64 (8 * offGPtr),
       bufPtr + BitVec.ofNat 64 (8 * offGKind),
       bufPtr + BitVec.ofNat 64 (8 * offGW)⟩
    have hLay : ParsedProbLayout bufPtr pws ps' (probBufsOfWords pws n p ng) :=
      ⟨hpwsGe8, hMag, hVer, hFlg, rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP,
        hszEq, htotNat, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun h0 => absurd h0 (Nat.ne_of_gt hngPos)⟩
    obtain ⟨Rtail, hToProb, hFromProb⟩ :=
      bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
    have hGrp := bwenProb_ptrs_grp bufPtr nW pW ngW (Nat.le_trans hngP hpM)
    refine hQ true ps' m13 ?_ (fun _ _ _ => rfl) fun _ =>
      ⟨hbuf0, hpo0, pws, probBufsOfWords pws n p ng, Rtail, hpwsB, hLay,
        fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
        fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
    apply hBack
    dsimp only [BwenProbMem, BwenProbStruct.toWords, ps', offX, offY, offLp,
      offLn, offRho, offLo, offHi, offGPtr, offGKind, offGW, n, p, ng]
    rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
      ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.2,
      ← hGrp.1, ← hGrp.2]
    exact hm13
  · have hng0 : ngW.toNat = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (decide_eq_false_iff_not.mp hNgLe))
    fsteps_straight
    refine wp_st_i64_at 10 hm10 rfl (list_lt 13 rfl (by decide)) fun m11 hm11 => ?_
    dsimp only [List.set, Arg.val] at hm11; fsteps_straight
    refine wp_st_i64_at 11 hm11 rfl (list_lt 13 rfl (by decide)) fun m12 hm12 => ?_
    dsimp only [List.set, Arg.val] at hm12; fsteps_straight
    refine wp_st_i64_at 12 hm12 rfl (list_lt 13 rfl (by decide)) fun m13 hm13 => ?_
    dsimp only [List.set, Arg.val] at hm13; fsteps_straight
    clear Jret hJret; fsteps_straight
    let ps' : BwenProbStruct :=
      ⟨nW, pW, ngW,
       bufPtr + BitVec.ofNat 64 (8 * offX),
       bufPtr + BitVec.ofNat 64 (8 * offY),
       bufPtr + BitVec.ofNat 64 (8 * offLp),
       bufPtr + BitVec.ofNat 64 (8 * offLn),
       bufPtr + BitVec.ofNat 64 (8 * offRho),
       bufPtr + BitVec.ofNat 64 (8 * offLo),
       bufPtr + BitVec.ofNat 64 (8 * offHi),
       0#64, 0#64, 0#64⟩
    have hLay : ParsedProbLayout bufPtr pws ps' (probBufsOfWords pws n p ng) :=
      ⟨hpwsGe8, hMag, hVer, hFlg, rfl, rfl, rfl, hn1, hnM, hp1, hpM, hngP,
        hszEq, htotNat, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun hpos => absurd hpos (by change ¬(0 < ngW.toNat); rw [hng0]; exact Nat.not_lt_zero 0),
        fun _ => ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨Rtail, hToProb, hFromProb⟩ :=
      bwn1_probBuf_split (probOutPtr := probOutPtr) (R := R) hLay
    refine hQ true ps' m13 ?_ (fun _ _ _ => rfl) fun _ =>
      ⟨hbuf0, hpo0, pws, probBufsOfWords pws n p ng, Rtail, hpwsB, hLay,
        fun m0 hm0 => hToProb m0 (hpwsB ▸ hm0),
        fun m0 hm0 => hpwsB ▸ hFromProb m0 hm0⟩
    apply hBack
    dsimp only [BwenProbMem, BwenProbStruct.toWords, ps', offX, offY, offLp,
      offLn, offRho, offLo, offHi, n, p, ng]
    rw [← hCore.1, ← hCore.2.1, ← hCore.2.2.1, ← hCore.2.2.2.1, ← hCore.2.2.2.2.1,
      ← hCore.2.2.2.2.2.1, ← hCore.2.2.2.2.2.2.1]
    exact hm13

/-- `bwen_parse_prob_bytes` parses a `BWN1` byte buffer into `BwenProb` zero-copy, with exact
bidirectional `ProbMem` ↔ `bytes` framing via `bwn1_probBuf_split` and full completeness. -/
public theorem bwen_parse_prob_bytes_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenParseProbBytesSpec xs m Q X →
      Func.wp Γ bwen_parse_prob_bytes_body xs m Q X := by
  rintro ⟨bufPtr, blen, probOutPtr, ⟨⟩⟩ mem Q X ⟨pBs, ps0, R, hm, hbl, hp60, hQ⟩
  refine func_wp_eq (parseHeadSlice_eq bufPtr blen probOutPtr) ?_
  unfold parseHeadSlice
  have hRetFalse :
      (bufPtr ≠ 0#64 → probOutPtr ≠ 0#64 → ((bufPtr ||| blen) &&& 7#64) = 0#64 →
        (∃ pws P, bytes64 pws = pBs ∧ decodeProbWords pws = some P) → False) →
      Q (false, ()) mem := fun hno =>
    hQ false ps0 mem hm
      (fun h1 h2 h3 h4 => False.elim (hno h1 h2 h3 h4)) (fun h => nomatch h)
  fsteps_straight
  by_cases hbuf0 : bufPtr = 0#64
  · refine wp_jnz_t (beq_iff_eq.mpr hbuf0) ?_
    fsteps_straight; exact hRetFalse fun h _ _ _ => h hbuf0
  refine wp_jnz_f (beq_false_of_ne hbuf0) ?_
  fsteps_straight
  by_cases hpo0 : probOutPtr = 0#64
  · refine wp_jnz_t (beq_iff_eq.mpr hpo0) ?_
    fsteps_straight; exact hRetFalse fun _ h _ _ => h hpo0
  refine wp_jnz_f (beq_false_of_ne hpo0) ?_
  fsteps_straight
  by_cases hlt64 : blen.toNat < 64
  · refine wp_jnz_t (decide_eq_true_iff.mpr hlt64) ?_
    fsteps_straight
    refine hRetFalse fun _ _ _ ⟨pws, P, hbp, hdec⟩ => ?_
    have h8 := (decodeProbWords_some_hdr hdec).1
    have hlen : pBs.length = 8 * pws.length := by rw [← hbp, bytes64_length_eq]
    have h64 : 64 ≤ blen.toNat := by
      rw [hbl, hlen]; exact Nat.mul_le_mul_left 8 h8
    exact Nat.not_lt.mpr h64 hlt64
  refine wp_jnz_f (decide_eq_false_iff_not.mpr hlt64) ?_
  fsteps_straight
  by_cases hal : ((bufPtr ||| blen) &&& 7#64) = 0#64
  · refine wp_jnz_f (by change (((bufPtr ||| blen) &&& 7#64) != 0#64) = false; rw [hal]; rfl) ?_
    have hbl8 : blen.toNat % 8 = 0 := mod8_of_or_and7 bufPtr blen hal
    have hpBs8 : pBs.length % 8 = 0 := hbl ▸ hbl8
    obtain ⟨pws, hpwsL, hpwsB⟩ :=
      GrindCheckers.Common.exists_words64 (pBs.length / 8) pBs (mul8_div8_eq hpBs8).symm
    have h8pwsEq : 8 * pws.length = pBs.length := by rw [hpwsL, mul8_div8_eq hpBs8]
    have h8pws : 8 * pws.length ≤ 2 ^ 64 := h8pwsEq.symm ▸ le_pow64_of_lt_pow60 hp60
    have hpwsGe8 : 8 ≤ pws.length := by
      rw [hpwsL]; exact div8_ge_of_not_lt hpBs8 (hbl ▸ hlt64)
    have hSplit8 : array64 bufPtr pws =
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
          pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
         array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8)) := by
      rw [array64_split_at bufPtr pws 8 hpwsGe8, list_take8_eq pws hpwsGe8]
    have hmArr : (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64,
          pws.getD 3 0#64, pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
        (array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆
        array64 probOutPtr [ps0.n, ps0.p, ps0.nGroups, ps0.pX, ps0.pY, ps0.pLamPos,
          ps0.pLamNeg, ps0.pRho, ps0.pLo, ps0.pHi, ps0.pGroupPtr, ps0.pGroupKind,
          ps0.pGroupW] ⋆ R)) mem := by
      have hm1 : (array64 bufPtr pws ⋆ BwenProbMem probOutPtr ps0 ⋆ R) mem := by
        rwa [array64_eq_bytes bufPtr pws h8pws, hpwsB]
      rw [hSplit8] at hm1
      simp only [sep_assoc] at hm1 ⊢
      exact hm1
    have hDecSame : ∀ (pws' : List (BitVec 64)) (P : UnifiedProb),
        bytes64 pws' = pBs → decodeProbWords pws' = some P → decodeProbWords pws = some P := by
      intro pws' P hb hdec
      have heq : pws' = pws := bytes64_inj (hb.trans hpwsB.symm)
      rwa [← heq]
    clear hm
    -- Read header words 0, 1, 2, 3, 4, 5, 7 via inlined `bwen_rd_u64`
    fsteps_straight
    refine wp_ld_i64_eq bufPtr _ 0 (pws.getD 0 0#64) hmArr (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr _ 1 (pws.getD 1 0#64) hmArr (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr _ 2 (pws.getD 2 0#64) hmArr (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr _ 3 (pws.getD 3 0#64) hmArr (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr _ 4 (pws.getD 4 0#64) hmArr (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr _ 5 (pws.getD 5 0#64) hmArr (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq bufPtr _ 7 (pws.getD 7 0#64) hmArr (by simp)
      (list_lt 8 rfl (by decide)) rfl ?_
    fsteps_straight
    -- Check `magic != BWEN_WIRE_MAGIC || ver != BWEN_WIRE_VERSION || flags != 0`
    refine wp_jnz_split (fun hMagNe => ?_) (fun hMagEq => ?_)
    · fsteps_straight
      refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ =>
        (bne_iff_ne.mp hMagNe) (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.1
    fsteps_straight
    refine wp_jnz_split (fun hVerNe => ?_) (fun hVerEq => ?_)
    · fsteps_straight
      refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ =>
        (bne_iff_ne.mp hVerNe) (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.1
    fsteps_straight
    refine wp_jnz_split (fun hFlgNe => ?_) (fun hFlgEq => ?_)
    · fsteps_straight
      refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ =>
        (bne_iff_ne.mp hFlgNe) (decodeProbWords_some_hdr (hDecSame pws' P hb hdec)).2.2.2.1
    have hMag : pws.getD 0 0#64 = bwenWireMagic := bv64_eq_of_bne_false hMagEq
    have hVer : pws.getD 1 0#64 = bwenWireVersion := bv64_eq_of_bne_false hVerEq
    have hFlg : pws.getD 5 0#64 = 0#64 := bv64_eq_of_bne_false hFlgEq
    fsteps_straight
    let nW := pws.getD 2 0#64
    let pW := pws.getD 3 0#64
    let ngW := pws.getD 4 0#64
    let totW := pws.getD 7 0#64
    refine head_wp_call (vs := (nW, pW, ngW, ())) rfl (hSz (nW, pW, ngW, ()) mem _ X ?_)
    dsimp only [bwenProbBytesSizeSpec]
    let expNat := bwenProbBytesSize nW.toNat pW.toNat ngW.toNat
    let expBv := BitVec.ofNat 64 expNat
    have hexpLt : expNat < 2 ^ 60 := bwenProbBytesSize_lt_2_60 nW.toNat pW.toNat ngW.toNat
    have hexpToNat : expBv.toNat = expNat := toNat_ofNat_lt64 (lt_pow64_of_lt_pow60 hexpLt)
    fsteps_straight
    refine wp_jnz_split (fun hExp0 => ?_) (fun hExpNeB => ?_)
    · fsteps_straight
      refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
      have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
      have h0n : expNat = 0 := by
        rw [← hexpToNat]; dsimp only [expBv]; rw [beq_iff_eq.mp hExp0]; rfl
      exact hhdr.2.2.2.2.2.2.2.2.2.1 h0n
    fsteps_straight
    refine wp_jnz_split (fun hTotNe => ?_) (fun hTotEqB => ?_)
    · fsteps_straight
      refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
      have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
      exact (bne_iff_ne.mp hTotNe) (BitVec.eq_of_toNat_eq
        (hhdr.2.2.2.2.2.2.2.2.2.2.1.trans hexpToNat.symm))
    fsteps_straight
    refine wp_jnz_split (fun hBlenNe => ?_) (fun hBlenEqB => ?_)
    · fsteps_straight
      refine hRetFalse fun _ _ _ ⟨pws', P, hb, hdec⟩ => ?_
      have hhdr := decodeProbWords_some_hdr (hDecSame pws' P hb hdec)
      have hblEq : blen.toNat = expBv.toNat := by
        rw [hexpToNat]; dsimp only [expNat, nW, pW, ngW]
        rw [← hhdr.2.2.2.2.2.2.2.2.2.2.2, hbl, ← h8pwsEq, Nat.mul_comm]
      exact (bne_iff_ne.mp hBlenNe) (BitVec.eq_of_toNat_eq hblEq)
    have hexpNe : expBv ≠ 0#64 := ne_of_beq_false hExpNeB
    have hexpNeN : expNat ≠ 0 := fun h0 =>
      hexpNe (BitVec.eq_of_toNat_eq (by rw [hexpToNat, h0]; rfl))
    obtain ⟨hn1, hnM, hp1, hpM, hngP⟩ := valid_dims_of_bwenProbBytesSize_ne_zero hexpNeN
    have hblEq : blen = expBv := bv64_eq_of_bne_false hBlenEqB
    have htotEq : totW = expBv := bv64_eq_of_bne_false hTotEqB
    have hszEq : expNat = pws.length * 8 := by
      have h1 : blen.toNat = expBv.toNat := congrArg BitVec.toNat hblEq
      rw [hexpToNat, hbl, ← h8pwsEq, Nat.mul_comm] at h1; exact h1.symm
    have htotNat : totW.toNat = pws.length * 8 := by rw [htotEq, hexpToNat, hszEq]
    have hmP0 : (array64 probOutPtr [ps0.n, ps0.p, ps0.nGroups, ps0.pX, ps0.pY, ps0.pLamPos,
        ps0.pLamNeg, ps0.pRho, ps0.pLo, ps0.pHi, ps0.pGroupPtr, ps0.pGroupKind, ps0.pGroupW] ⋆
        (array64 bufPtr [pws.getD 0 0#64, pws.getD 1 0#64, pws.getD 2 0#64, pws.getD 3 0#64,
          pws.getD 4 0#64, pws.getD 5 0#64, pws.getD 6 0#64, pws.getD 7 0#64] ⋆
         array64 (bufPtr + BitVec.ofNat 64 (8 * 8)) (pws.drop 8) ⋆ R)) mem := by
      simp only [sep_assoc] at hmArr ⊢
      rwa [sep_rot3 (array64 bufPtr _)] at hmArr
    exact parse_write_wp hbuf0 hpo0 hpwsB h8pws hpwsGe8 hMag hVer hFlg
      hn1 hnM hp1 hpM hngP hszEq htotNat hSplit8 hmP0 (fun ok ps' m' hm' hcomp hok =>
        hQ ok ps' m' hm' (fun h1 h2 _ h4 => hcomp h1 h2 h4) hok)
  · refine wp_jnz_t (bne_iff_ne.mpr hal) ?_
    fsteps_straight; exact hRetFalse fun _ _ h _ => hal h

/-! ## 3. `bwen_check_bytes_wp` -/

private c0_subexpr! checkBytesPostWlenSub from bwen_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 5, jnzF,
   to_call "bwen_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! checkBytesEpSub from checkBytesPostWlenSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr_slice! checkBytesPostWlenSlice from checkBytesPostWlenSub at [] cut
  [kEp at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0],
   kNoTh at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
     to_group 1, entry, to_jnz 1, jnzF],
   kHasTh at [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
     to_group 1, entry, to_jnz 1, jnzT]]

private c0_subexpr_slice! checkBytesNoThetaSlice from checkBytesPostWlenSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzF] cut
  [kResc at [to_group 1, entry, to_group 1, entry,
    to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
    to_jnz 1, jnzT, to_jnz 1, jnzT,
    to_group 1, entry,
    to_call "bwen_primal_upper", callSkip 1, to_jnz 1, jnzT]]

private c0_subexpr! checkBytesHasThetaSub from checkBytesPostWlenSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzT]

private c0_subexpr! checkBytesRescaleSub from checkBytesPostWlenSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzF,
   to_group 1, entry, to_group 1, entry,
   to_call "bwen_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, entry,
   to_call "bwen_primal_upper", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr_slice! checkBytesHdrInitSlice from bwen_check_bytes_body at [] cut
  [kGuards at [to_jnz 3, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! checkBytesParseSlice from bwen_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0] cut
  [kPost at [to_jnz 5, jnzF,
    to_call "bwen_parse_prob_bytes", callSkip 1, to_jnz 1, jnzT,
    to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF]]

private theorem check_bytes_decomp (probPtr plen certPtr clen workPtr wlen : BitVec 64) :
    bwen_check_bytes_body Val Cont (probPtr, plen, certPtr, clen, workPtr, wlen, ()) =
      checkBytesHdrInitSlice workPtr wlen
        (checkBytesParseSlice probPtr plen certPtr clen workPtr wlen
          fun probPtrW outPtrW offW n p =>
            checkBytesPostWlenSlice certPtr clen workPtr offW n p
              (fun ok => checkBytesEpSub workPtr outPtrW ok)
              (fun w2n th tol beta Js =>
                checkBytesNoThetaSlice probPtrW outPtrW w2n tol beta Js
                  fun Js' => checkBytesRescaleSub probPtrW outPtrW w2n th tol beta Js')
              (fun w2n tol beta th Js =>
                checkBytesHasThetaSub probPtrW outPtrW w2n tol beta th Js)) :=
  rfl

private theorem sep_cb_out_front {P B W O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ W ⋆ O ⋆ (T ⋆ R)) m) : (O ⋆ (P ⋆ B ⋆ W ⋆ T ⋆ R)) m :=
  (by fperm : (P ⋆ B ⋆ W ⋆ O ⋆ (T ⋆ R)) = (O ⋆ (P ⋆ B ⋆ W ⋆ T ⋆ R))) ▸ h

private theorem sep_cb_resc_b0 {P B W1 W2 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ (W1 ⋆ W2) ⋆ O ⋆ (T ⋆ R)) m) :
    (P ⋆ W1 ⋆ T ⋆ O ⋆ (B ⋆ W2 ⋆ R)) m :=
  (by fperm : (P ⋆ B ⋆ (W1 ⋆ W2) ⋆ O ⋆ (T ⋆ R)) = (P ⋆ W1 ⋆ T ⋆ O ⋆ (B ⋆ W2 ⋆ R))) ▸ h

private theorem sep_cb_unresc_b0 {P B W1 W2 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ W1 ⋆ T ⋆ O ⋆ (B ⋆ W2 ⋆ R)) m) :
    (P ⋆ B ⋆ (W1 ⋆ W2) ⋆ T ⋆ O ⋆ R) m :=
  (by fperm : (P ⋆ W1 ⋆ T ⋆ O ⋆ (B ⋆ W2 ⋆ R)) = (P ⋆ B ⋆ (W1 ⋆ W2) ⋆ T ⋆ O ⋆ R)) ▸ h

private theorem sep_cb_resc_bnz {P B W1 W2 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ (W1 ⋆ W2) ⋆ O ⋆ (T ⋆ R)) m) :
    (P ⋆ B ⋆ W1 ⋆ T ⋆ O ⋆ (W2 ⋆ R)) m :=
  (by fperm : (P ⋆ B ⋆ (W1 ⋆ W2) ⋆ O ⋆ (T ⋆ R)) = (P ⋆ B ⋆ W1 ⋆ T ⋆ O ⋆ (W2 ⋆ R))) ▸ h

private theorem sep_cb_unresc_bnz {P B W1 W2 O T R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ W1 ⋆ T ⋆ O ⋆ (W2 ⋆ R)) m) :
    (P ⋆ B ⋆ (W1 ⋆ W2) ⋆ T ⋆ O ⋆ R) m :=
  (by fperm : (P ⋆ B ⋆ W1 ⋆ T ⋆ O ⋆ (W2 ⋆ R)) = (P ⋆ B ⋆ (W1 ⋆ W2) ⋆ T ⋆ O ⋆ R)) ▸ h

private theorem sep_cb_rfr_to_ep {P B W T O Rt H Tw C0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ W ⋆ T ⋆ O ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R)) m) :
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ B) ⋆ R) m :=
  (by fperm : (P ⋆ B ⋆ W ⋆ T ⋆ O ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R)) =
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ B) ⋆ R)) ▸ h

private theorem sep_cb_fin_in {P B W T O Rfr : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ W ⋆ T ⋆ O ⋆ Rfr) m) : (O ⋆ (P ⋆ B ⋆ W ⋆ T ⋆ Rfr)) m :=
  (by fperm : (P ⋆ B ⋆ W ⋆ T ⋆ O ⋆ Rfr) = (O ⋆ (P ⋆ B ⋆ W ⋆ T ⋆ Rfr))) ▸ h

private theorem sep_cb_fin_to_ep {P B W T O Rt H Tw C0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ (P ⋆ B ⋆ W ⋆ T ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R))) m) :
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ B) ⋆ R) m :=
  (by fperm : (O ⋆ (P ⋆ B ⋆ W ⋆ T ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R))) =
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ B) ⋆ R)) ▸ h

private theorem sep_cb_ep_to_w {P Rt H O W T Tw C R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ C ⋆ R) m) :
    (H ⋆ (O ⋆ (P ⋆ Rt ⋆ W ⋆ T ⋆ Tw ⋆ C ⋆ R))) m :=
  (by fperm : (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ C ⋆ R) =
    (H ⋆ (O ⋆ (P ⋆ Rt ⋆ W ⋆ T ⋆ Tw ⋆ C ⋆ R)))) ▸ h

private theorem sep_cb_ep_back {P Rt H O W T Tw C R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (O ⋆ (P ⋆ Rt ⋆ W ⋆ T ⋆ Tw ⋆ C ⋆ R))) m) :
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ C ⋆ R) m :=
  (by fperm : (H ⋆ (O ⋆ (P ⋆ Rt ⋆ W ⋆ T ⋆ Tw ⋆ C ⋆ R))) =
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ C ⋆ R)) ▸ h

private theorem sep_cb_m1_c {Pb Ps H O W3 C0 C2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R) m) :
    (C0 ⋆ (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C2 ⋆ R)) m :=
  (by fperm : (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R) =
    (C0 ⋆ (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C2 ⋆ R))) ▸ h

private theorem sep_cb_m1_ret0 {Pb Ps H O W3 C0 C2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R) m) :
    (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ (C0 ⋆ C2) ⋆ R) m :=
  (by fperm : (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R) =
    (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ (C0 ⋆ C2) ⋆ R)) ▸ h

private theorem sep_cb_m1_prob {Pb Ps H O W3 C0 C2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R) m) :
    ((Pb ⋆ Ps) ⋆ (H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R)) m :=
  (by fperm : (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R) =
    ((Pb ⋆ Ps) ⋆ (H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R))) ▸ h

private theorem sep_cb_prob_to_pre {P Rt H O W T Tw C0 B R : Mem 64 → Prop} {m : Mem 64}
    (h : ((P ⋆ Rt) ⋆ (H ⋆ O ⋆ (W ⋆ T ⋆ Tw) ⋆ C0 ⋆ B ⋆ R)) m) :
    (O ⋆ (P ⋆ W ⋆ T ⋆ B ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R))) m :=
  (by fperm : ((P ⋆ Rt) ⋆ (H ⋆ O ⋆ (W ⋆ T ⋆ Tw) ⋆ C0 ⋆ B ⋆ R)) =
    (O ⋆ (P ⋆ W ⋆ T ⋆ B ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R)))) ▸ h

private theorem sep_cb_pre_to_s {O P W T B Rfr : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ (P ⋆ W ⋆ T ⋆ B ⋆ Rfr)) m) : (P ⋆ (O ⋆ W ⋆ T ⋆ B ⋆ Rfr)) m :=
  (by fperm : (O ⋆ (P ⋆ W ⋆ T ⋆ B ⋆ Rfr)) = (P ⋆ (O ⋆ W ⋆ T ⋆ B ⋆ Rfr))) ▸ h

private theorem sep_cb_bad_to_ep {O P W T B Rt H Tw C0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ (P ⋆ W ⋆ T ⋆ B ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R))) m) :
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ B) ⋆ R) m :=
  (by fperm : (O ⋆ (P ⋆ W ⋆ T ⋆ B ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R))) =
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ B) ⋆ R)) ▸ h

private theorem sep_cb_s_to_primal {P O W T B Rfr : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (O ⋆ W ⋆ T ⋆ B ⋆ Rfr)) m) : (P ⋆ B ⋆ W ⋆ O ⋆ (T ⋆ Rfr)) m :=
  (by fperm : (P ⋆ (O ⋆ W ⋆ T ⋆ B ⋆ Rfr)) = (P ⋆ B ⋆ W ⋆ O ⋆ (T ⋆ Rfr))) ▸ h

private theorem sep_cb_primal_to_ep {P B W O T Rt H Tw C0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ W ⋆ O ⋆ (T ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R))) m) :
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ B) ⋆ R) m :=
  (by fperm : (P ⋆ B ⋆ W ⋆ O ⋆ (T ⋆ (Rt ⋆ H ⋆ Tw ⋆ C0 ⋆ R))) =
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ B) ⋆ R)) ▸ h

private theorem sep_cb_prob_to_cc {P Rt H O W T Tw C0 B Th R : Mem 64 → Prop} {m : Mem 64}
    (h : ((P ⋆ Rt) ⋆ (H ⋆ O ⋆ (W ⋆ T ⋆ Tw) ⋆ C0 ⋆ (B ⋆ Th) ⋆ R)) m) :
    (P ⋆ B ⋆ Th ⋆ W ⋆ O ⋆ (Rt ⋆ H ⋆ T ⋆ Tw ⋆ C0 ⋆ R)) m :=
  (by fperm : ((P ⋆ Rt) ⋆ (H ⋆ O ⋆ (W ⋆ T ⋆ Tw) ⋆ C0 ⋆ (B ⋆ Th) ⋆ R)) =
    (P ⋆ B ⋆ Th ⋆ W ⋆ O ⋆ (Rt ⋆ H ⋆ T ⋆ Tw ⋆ C0 ⋆ R))) ▸ h

private theorem sep_cb_cc_to_ep {P B Th W O Rt H T Tw C0 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ B ⋆ Th ⋆ W ⋆ O ⋆ (Rt ⋆ H ⋆ T ⋆ Tw ⋆ C0 ⋆ R)) m) :
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ (B ⋆ Th)) ⋆ R) m :=
  (by fperm : (P ⋆ B ⋆ Th ⋆ W ⋆ O ⋆ (Rt ⋆ H ⋆ T ⋆ Tw ⋆ C0 ⋆ R)) =
    (P ⋆ Rt ⋆ H ⋆ O ⋆ W ⋆ T ⋆ Tw ⋆ (C0 ⋆ (B ⋆ Th)) ⋆ R)) ▸ h

private theorem sep_cb_hdr_init {Pb Cb H W8 R : Mem 64 → Prop} {m : Mem 64}
    (h : (Pb ⋆ Cb ⋆ (H ⋆ W8) ⋆ R) m) : (H ⋆ (Pb ⋆ Cb ⋆ W8 ⋆ R)) m :=
  (by fperm : (Pb ⋆ Cb ⋆ (H ⋆ W8) ⋆ R) = (H ⋆ (Pb ⋆ Cb ⋆ W8 ⋆ R))) ▸ h

private theorem sep_cb_w8_ret0 {H Pb Cb W8 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (Pb ⋆ Cb ⋆ W8 ⋆ R)) m) : (Pb ⋆ Cb ⋆ H ⋆ W8 ⋆ R) m :=
  (by fperm : (H ⋆ (Pb ⋆ Cb ⋆ W8 ⋆ R)) = (Pb ⋆ Cb ⋆ H ⋆ W8 ⋆ R)) ▸ h

private theorem sep_cb_parse_in {H Pb Cb Ps O W3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (Pb ⋆ Cb ⋆ (Ps ⋆ O ⋆ W3) ⋆ R)) m) :
    (Pb ⋆ Ps ⋆ (H ⋆ O ⋆ W3 ⋆ Cb ⋆ R)) m :=
  (by fperm : (H ⋆ (Pb ⋆ Cb ⋆ (Ps ⋆ O ⋆ W3) ⋆ R)) =
    (Pb ⋆ Ps ⋆ (H ⋆ O ⋆ W3 ⋆ Cb ⋆ R))) ▸ h

private theorem sep_cb_parse_err {Pb Ps H O W3 Cb R : Mem 64 → Prop} {m : Mem 64}
    (h : (Pb ⋆ Ps ⋆ (H ⋆ O ⋆ W3 ⋆ Cb ⋆ R)) m) :
    (H ⋆ (Pb ⋆ Ps ⋆ O ⋆ W3 ⋆ Cb ⋆ R)) m :=
  (by fperm : (Pb ⋆ Ps ⋆ (H ⋆ O ⋆ W3 ⋆ Cb ⋆ R)) =
    (H ⋆ (Pb ⋆ Ps ⋆ O ⋆ W3 ⋆ Cb ⋆ R))) ▸ h

private theorem sep_cb_parse_err_ret0 {H Pb Ps O W3 Cb R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (Pb ⋆ Ps ⋆ O ⋆ W3 ⋆ Cb ⋆ R)) m) :
    (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ Cb ⋆ R) m :=
  (by fperm : (H ⋆ (Pb ⋆ Ps ⋆ O ⋆ W3 ⋆ Cb ⋆ R)) =
    (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ Cb ⋆ R)) ▸ h

private theorem sep_cb_parse_ok {Pb Ps H O W3 C0 C2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (Pb ⋆ Ps ⋆ (H ⋆ O ⋆ W3 ⋆ (C0 ⋆ C2) ⋆ R)) m) :
    (H ⋆ (Ps ⋆ (Pb ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R))) m :=
  (by fperm : (Pb ⋆ Ps ⋆ (H ⋆ O ⋆ W3 ⋆ (C0 ⋆ C2) ⋆ R)) =
    (H ⋆ (Ps ⋆ (Pb ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R)))) ▸ h

private theorem sep_cb_parse_ret0 {H Ps Pb O W3 C0 C2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (Ps ⋆ (Pb ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R))) m) :
    (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ (C0 ⋆ C2) ⋆ R) m :=
  (by fperm : (H ⋆ (Ps ⋆ (Pb ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R))) =
    (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ (C0 ⋆ C2) ⋆ R)) ▸ h

private theorem sep_cb_parse_out {H Ps Pb O W3 C0 C2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (Ps ⋆ (Pb ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R))) m) :
    (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R) m :=
  (by fperm : (H ⋆ (Ps ⋆ (Pb ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R))) =
    (Pb ⋆ Ps ⋆ H ⋆ O ⋆ W3 ⋆ C0 ⋆ C2 ⋆ R)) ▸ h

private theorem check_bytes_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr : BitVec 64} {ok : Bool}
    {pb cb wb : List UInt8} {pws cws wws tailWs : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {R Rtail0 : Mem 64 → Prop} {mEp : Mem 64}
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwb60 : wb.length < 2 ^ 60) (hwwsGe30 : 30 ≤ wws.length)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hFromProb0 : ∀ m0, (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0 →
      (bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) psP ⋆ emp) m0)
    (hcLenIf : cws.length = 2 + psP.p.toNat +
      (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0))
    (htailL : tailWs.length = (wws.length - 30) - 3 * psP.n.toNat)
    (h3nLe : 3 * psP.n.toNat ≤ wws.length - 30)
    (hEp : EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 ok mEp)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (ret, ()) m') :
    wp Γ Q X (checkBytesEpSub workPtr (workPtr + 168#64) ok) mEp := by
  rcases hEp with ⟨w2n', th', out', hw2L, hthL, hmEp, hokEp⟩
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  have hmEpW : (array64 workPtr hdr2 ⋆
      (array64 (workPtr + 168#64) [out'.D_lo, out'.P_hi, out'.gap_hi, out'.rad_hi,
        out'.tmp_lo, out'.tmp_hi, out'.certified, out'.screenedCount, out'.errCode] ⋆
      (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
        array64 (workPtr + 240#64) w2n' ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
        bytes certPtr cb ⋆ R))) mEp := sep_cb_ep_to_w hmEp
  clear hmEp
  unfold checkBytesEpSub
  fsteps_straight
  refine wp_group_1 fun Jt3 hJt3 => ?_; fsteps_straight
  have hAfterT1 : ∀ (m0 : Mem 64),
      (array64 workPtr hdr2 ⋆
        (array64 (workPtr + 168#64) [out'.D_lo, out'.P_hi, out'.gap_hi, out'.rad_hi,
          out'.tmp_lo, out'.tmp_hi, out'.certified, out'.screenedCount, out'.errCode] ⋆
        (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0 ⋆
          array64 (workPtr + 240#64) w2n' ⋆
          array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
          array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
          bytes certPtr cb ⋆ R))) m0 →
      Jt3 (if ok then 1#64 else 0#64, ()) m0 := by
    intro m0 hm0
    apply hJt3 (if ok then 1#64 else 0#64) m0
    fsteps_straight
    refine wp_group_unit fun Jw0 hJw0 => ?_; fsteps_straight
    refine wp_st_i64_at 0 hm0 (by simp) (list_lt 8 rfl (by decide)) fun mA hmA => ?_
    dsimp only [List.set, Arg.val, hdr2] at hmA; fsteps_straight
    clear Jw0 hJw0; fsteps_straight
    refine wp_ld_f64_eq (workPtr + 168#64) _ 0 out'.D_lo
      (sep_lc (array64 workPtr _) _ _ ▸ hmA) (BitVec.add_zero _).symm
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jf1 hJf1 => ?_; fsteps_straight
    refine wp_group_unit fun Ju1 hJu1 => ?_; fsteps_straight
    refine wp_st_i64_at 1 hmA (by simp) (list_lt 8 rfl (by decide)) fun mB hmB => ?_
    dsimp only [List.set, Arg.val] at hmB; fsteps_straight
    clear Ju1 hJu1; fsteps_straight; clear Jf1 hJf1; fsteps_straight
    refine wp_ld_f64_eq (workPtr + 168#64) _ 1 out'.P_hi
      (sep_lc (array64 workPtr _) _ _ ▸ hmB) rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jf2 hJf2 => ?_; fsteps_straight
    refine wp_group_unit fun Ju2 hJu2 => ?_; fsteps_straight
    refine wp_st_i64_at 2 hmB (by simp) (list_lt 8 rfl (by decide)) fun mC hmC => ?_
    dsimp only [List.set, Arg.val] at hmC; fsteps_straight
    clear Ju2 hJu2; fsteps_straight; clear Jf2 hJf2; fsteps_straight
    refine wp_ld_f64_eq (workPtr + 168#64) _ 2 out'.gap_hi
      (sep_lc (array64 workPtr _) _ _ ▸ hmC) rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jf3 hJf3 => ?_; fsteps_straight
    refine wp_group_unit fun Ju3 hJu3 => ?_; fsteps_straight
    refine wp_st_i64_at 3 hmC (by simp) (list_lt 8 rfl (by decide)) fun mD hmD => ?_
    dsimp only [List.set, Arg.val] at hmD; fsteps_straight
    clear Ju3 hJu3; fsteps_straight; clear Jf3 hJf3; fsteps_straight
    refine wp_ld_i64_eq (workPtr + 168#64) _ 8 out'.errCode
      (sep_lc (array64 workPtr _) _ _ ▸ hmD) rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jw4 hJw4 => ?_; fsteps_straight
    refine wp_st_i64_at 4 hmD (by simp) (list_lt 8 rfl (by decide)) fun mE hmE => ?_
    dsimp only [List.set, Arg.val] at hmE; fsteps_straight
    clear Jw4 hJw4; fsteps_straight
    refine wp_ld_i64_eq (workPtr + 168#64) _ 7 out'.screenedCount
      (sep_lc (array64 workPtr _) _ _ ▸ hmE) rfl
      (list_lt 9 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jw5 hJw5 => ?_; fsteps_straight
    refine wp_st_i64_at 5 hmE (by simp) (list_lt 8 rfl (by decide)) fun mF hmF => ?_
    dsimp only [List.set, Arg.val] at hmF; fsteps_straight
    clear Jw5 hJw5; fsteps_straight
    refine wp_group_1 fun Jret hJret => ?_; fsteps_straight
    have hFin : Jret (if ok then 1#64 else 0#64, ()) mF := by
      apply hJret (if ok then 1#64 else 0#64) mF
      fsteps_straight
      refine finish_check_bytes (okC := ok) (out' := out') hQ hwwsL hw8 hwb60 hwwsGe30
        hpwsB hcwsB hLayout hFromProb0 hcLenIf hw2L hthL htailL h3nLe ?_ hokEp
      exact sep_cb_ep_back hmF
    clear hJret
    cases ok
    · refine wp_jnz_f rfl ?_; fsteps_straight; exact hFin
    · refine wp_jnz_t rfl ?_; fsteps_straight; exact hFin
  clear hJt3
  cases ok
  · refine wp_jnz_f rfl ?_; fsteps_straight; exact hAfterT1 mEp hmEpW
  · refine wp_jnz_t rfl ?_; fsteps_straight; exact hAfterT1 mEp hmEpW

private theorem check_bytes_rescale_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hFinalize : Γ.Has "bwen_finalize_gap" bwenFinalizeGapSpec)
    {certPtr workPtr thPtrW : BitVec 64}
    {cb : List UInt8} {cws w2n1 thTmp0 tailWs betaWs : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {P : UnifiedProb} {out1 : BwenCertOutStruct}
    {R Rtail0 Rfr : Mem 64 → Prop} {m2 : Mem 64}
    {Js : Tup Cont [[.bool]]}
    (hThPtr : thPtrW = workPtr + 240#64 + 2#64 * psP.n * 8#64)
    (hPn : psP.n.toNat = P.n) (hPp : psP.p.toNat = P.p)
    (hThetaTmpAddr : workPtr + 240#64 + 2#64 * psP.n * 8#64 =
      workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)))
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hbetaEq : betaWs = cws.drop 2)
    (hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs)
    (hbetaL : betaWs.length = psP.p.toNat)
    (hw2n1 : w2n1.length = 2 * P.n)
    (hthTmp0L : thTmp0.length = psP.n.toNat)
    (hVal : ValidatedProb psP pbP P)
    (htolF : f64IsFinite (cws.getD 0 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64))
    (hPhiF : f64IsFinite out1.P_hi = true)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true)
    (hBox : P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)))
    {sβ : Fin P.effNg → Rat}
    (hsβ : P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ)
    (hPhiBd : P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤
      f64ValRat out1.P_hi)
    (hRfr : Rfr = (Rtail0 ⋆
      array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
        psP.n, psP.p] ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
      array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R))
    (hm2 : (ProbMem (workPtr + 64#64) psP pbP ⋆
      array64 (certPtr + 16#64) betaWs ⋆
      array64 (workPtr + 240#64) w2n1 ⋆
      BwenCertOutMem (workPtr + 168#64) out1 ⋆
      (array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆ Rfr)) m2)
    (hJep : ∀ xs m, EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 m →
      Js.1 xs m) :
    wp Γ Q X (checkBytesRescaleSub (workPtr + 64#64) (workPtr + 168#64)
      (workPtr + 240#64) thPtrW (cws.getD 0 0#64) (certPtr + 16#64) Js) m2 := by
  subst hThPtr
  unfold checkBytesRescaleSub
  have hm2Out : (array64 (workPtr + 168#64)
      [out1.D_lo, out1.P_hi, out1.gap_hi, out1.rad_hi, out1.tmp_lo, out1.tmp_hi,
       out1.certified, out1.screenedCount, out1.errCode] ⋆
      (ProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
        array64 (workPtr + 240#64) w2n1 ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆ Rfr)) m2 :=
    sep_cb_out_front hm2
  fsteps_straight
  refine wp_ld_f64_eq (workPtr + 168#64) _ 1 out1.P_hi hm2Out rfl
    (list_lt 9 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_group_1 fun Jr hJr => ?_; fsteps_straight
  have hPnLe2n : P.n ≤ w2n1.length := by rw [hw2n1, Nat.two_mul]; exact Nat.le_add_right P.n P.n
  have hSplitW2 :
      array64 (workPtr + 240#64) w2n1 =
      (array64 (workPtr + 240#64) (w2n1.take P.n) ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * P.n)) (w2n1.drop P.n)) :=
    array64_split_at (workPtr + 240#64) w2n1 P.n hPnLe2n
  have hRescCall :
      ∃ Rr, (ProbMem (workPtr + 64#64) psP pbP ⋆
        (if certPtr + 16#64 = 0#64 then emp
         else array64 (certPtr + 16#64) betaWs) ⋆
        array64 (workPtr + 240#64) (w2n1.take P.n) ⋆
        array64 (workPtr + 240#64 + 2#64 * psP.n * 8#64) thTmp0 ⋆
        BwenCertOutMem (workPtr + 168#64) out1 ⋆ Rr) m2 ∧
      ∀ (th' : List (BitVec 64)) (out2 : BwenCertOutStruct) (m3 : Mem 64),
        (ProbMem (workPtr + 64#64) psP pbP ⋆
          (if certPtr + 16#64 = 0#64 then emp
           else array64 (certPtr + 16#64) betaWs) ⋆
          array64 (workPtr + 240#64) (w2n1.take P.n) ⋆
          array64 (workPtr + 240#64 + 2#64 * psP.n * 8#64) th' ⋆
          BwenCertOutMem (workPtr + 168#64) out2 ⋆ Rr) m3 →
        (ProbMem (workPtr + 64#64) psP pbP ⋆
          array64 (certPtr + 16#64) betaWs ⋆
          array64 (workPtr + 240#64) w2n1 ⋆
          array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th' ⋆
          BwenCertOutMem (workPtr + 168#64) out2 ⋆ Rfr) m3 := by
    by_cases hb0 : certPtr + 16#64 = 0#64
    · refine ⟨array64 (certPtr + 16#64) betaWs ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * P.n)) (w2n1.drop P.n) ⋆ Rfr, ?_, ?_⟩
      · simp only [hb0, ↓reduceIte, sep_emp]
        rw [hThetaTmpAddr]; rw [hSplitW2, hb0] at hm2; exact sep_cb_resc_b0 hm2
      · intro th' out2 m3 hm3
        simp only [hb0, ↓reduceIte, sep_emp] at hm3
        rw [hThetaTmpAddr] at hm3; rw [hSplitW2, hb0]; exact sep_cb_unresc_b0 hm3
    · refine ⟨array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * P.n)) (w2n1.drop P.n) ⋆ Rfr,
        ?_, ?_⟩
      · simp only [hb0, ↓reduceIte]
        rw [hThetaTmpAddr]; rw [hSplitW2] at hm2; exact sep_cb_resc_bnz hm2
      · intro th' out2 m3 hm3
        simp only [hb0, ↓reduceIte] at hm3
        rw [hThetaTmpAddr] at hm3; rw [hSplitW2]; exact sep_cb_unresc_bnz hm3
  obtain ⟨Rr, hmResc, hUnResc⟩ := hRescCall
  refine head_wp_call
    (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 240#64,
      workPtr + 240#64 + 2#64 * psP.n * 8#64, workPtr + 168#64, ())) rfl
    (hRescale (workPtr + 64#64, certPtr + 16#64, workPtr + 240#64,
      workPtr + 240#64 + 2#64 * psP.n * 8#64, workPtr + 168#64, ()) m2 _ X
      ⟨psP, pbP, P, betaWs, w2n1.take P.n, thTmp0, out1, Rr, hmResc, hVal,
        fun _ => by rw [hbetaL, hPp], List.length_take_of_le hPnLe2n,
        by rw [hthTmp0L, hPn], fun okR th1 out2 m3 hth1L hm3 hokR => ?_⟩)
  have hm3' := hUnResc th1 out2 m3 hm3
  clear hm3 hUnResc hmResc hm2Out hm2
  fsteps_straight
  cases okR
  · refine wp_jnz_f rfl ?_
    fsteps_straight
    refine hJep (false, ()) m3 ⟨w2n1, th1, out2, by rw [hw2n1, hPn], by rw [hth1L, hPn],
      ?_, fun h => nomatch h⟩
    rw [hSpC]; rw [hRfr, hbetaEq] at hm3'; exact sep_cb_rfr_to_ep hm3'
  · obtain ⟨hDloF, _, C, hDloBd, hCb⟩ := hokR rfl
    refine wp_jnz_t rfl ?_
    fsteps_straight
    refine head_wp_call
      (vs := (out1.P_hi, cws.getD 0 0#64, workPtr + 168#64, ())) rfl
      (hFinalize (out1.P_hi, cws.getD 0 0#64, workPtr + 168#64, ()) m3 _ X
        ⟨out2,
          ProbMem (workPtr + 64#64) psP pbP ⋆ array64 (certPtr + 16#64) betaWs ⋆
            array64 (workPtr + 240#64) w2n1 ⋆
            array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) th1 ⋆ Rfr,
          sep_cb_fin_in hm3', fun okF out3 m4 hm4 hokF => ?_⟩)
    fsteps_straight
    refine hJep (okF, ()) m4 ⟨w2n1, th1, out3, by rw [hw2n1, hPn], by rw [hth1L, hPn],
      ?_, fun h1 => ?_⟩
    · rw [hSpC]; rw [hRfr, hbetaEq] at hm4; exact sep_cb_fin_to_ep hm4
    · obtain ⟨hp3, hd3, _, herr, hgapF, hgapNN, _, _, hSubBd, hgapLe⟩ := hokF h1
      rw [hbetaTk]
      refine ⟨herr, P, hVal, by rw [hbetaL, hPp], htolF, htolNN, hd3 ▸ hDloF, hp3 ▸ hPhiF,
        hgapF, hgapNN, hgapLe htolF, hp3 ▸ hd3 ▸ hSubBd, hBetaFin, sβ,
        fun i => f64ValRat (th1.getD i.val 0#64), C, hBox, hsβ, hp3 ▸ hPhiBd, hd3 ▸ hDloBd, hCb⟩

private theorem clen_toNat_no_theta {clen p : BitVec 64} {cb : List UInt8} {cws : List (BitVec 64)}
    (hcl : clen.toNat = cb.length) (hcwsL : cws.length = cb.length / 8) (hcb8 : cb.length % 8 = 0)
    (hpM : p.toNat ≤ bwenMaxDim) (hclEq : clen = 16#64 + p * 8#64 + 0#64) :
    cws.length = 2 + p.toNat := by
  have hp8 : p.toNat * 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hpM) (by decide)
  have h16p : 16 + p.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpM) 16) (by decide)
  have h1 := congrArg BitVec.toNat hclEq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt hp8, Nat.mod_eq_of_lt h16p, Nat.add_zero, Nat.mod_eq_of_lt h16p] at h1
  have h2 : cws.length * 8 = (2 + p.toNat) * 8 := by
    rw [hcwsL, Nat.mul_comm, mul8_div8_eq hcb8, ← hcl, h1, Nat.add_mul, Nat.mul_comm 2 8]
  exact nat_div8_eq_of_mul8 h2

private theorem clen_toNat_has_theta {clen n p : BitVec 64} {cb : List UInt8}
    {cws : List (BitVec 64)} (hcl : clen.toNat = cb.length)
    (hcwsL : cws.length = cb.length / 8) (hcb8 : cb.length % 8 = 0)
    (hnM : n.toNat ≤ bwenMaxDim) (hpM : p.toNat ≤ bwenMaxDim)
    (hclEq : clen = 16#64 + p * 8#64 + n * 8#64) :
    cws.length = 2 + p.toNat + n.toNat := by
  have hp8 : p.toNat * 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hpM) (by decide)
  have hn8 : n.toNat * 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hnM) (by decide)
  have h16p : 16 + p.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpM) 16) (by decide)
  have h16pn : 16 + p.toNat * 8 + n.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hpM) 16)
      (Nat.mul_le_mul_right 8 hnM)) (by decide)
  have h1 := congrArg BitVec.toNat hclEq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp8, Nat.mod_eq_of_lt hn8, Nat.mod_eq_of_lt h16p,
    Nat.mod_eq_of_lt h16pn] at h1
  have h2 : cws.length * 8 = (2 + p.toNat + n.toNat) * 8 := by
    rw [hcwsL, Nat.mul_comm, mul8_div8_eq hcb8, ← hcl, h1, Nat.add_mul, Nat.add_mul]
  exact nat_div8_eq_of_mul8 h2

private theorem check_bytes_no_theta_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hFinalize : Γ.Has "bwen_finalize_gap" bwenFinalizeGapSpec)
    {probPtr certPtr workPtr : BitVec 64}
    {pb cb : List UInt8} {pws cws rest30 : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {out0 : BwenCertOutStruct}
    {R Rtail0 : Mem 64 → Prop} {m1 : Mem 64} {Js : Tup Cont [[.bool]]}
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hprobWorkNe : workPtr + 64#64 ≠ 0#64)
    (hpwsB : bytes64 pws = pb) (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hToProb0 : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) psP ⋆ emp) m0 →
      (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0)
    (h3nLe : 3 * psP.n.toNat ≤ rest30.length)
    (hcLen : cws.length = 2 + psP.p.toNat)
    (hm1 : (bytes probPtr pb ⋆
        array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1)
    (hJ : ∀ xs m, EpilogueInv certPtr workPtr cb cws (rest30.drop (3 * psP.n.toNat))
      psP pbP R Rtail0 xs.1 m → Js.1 xs m) :
    wp Γ Q X (checkBytesNoThetaSlice (workPtr + 64#64) (workPtr + 168#64)
      (workPtr + 240#64) (cws.getD 0 0#64) (certPtr + 16#64) Js
      fun Js' => checkBytesRescaleSub (workPtr + 64#64) (workPtr + 168#64)
        (workPtr + 240#64) (workPtr + 240#64 + 2#64 * psP.n * 8#64)
        (cws.getD 0 0#64) (certPtr + 16#64) Js') m1 := by
  have hThetaTmpAddr :
      workPtr + 240#64 + 2#64 * psP.n * 8#64 =
        workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod]
    rw [Nat.mul_comm _ 8]
  have hBufLens := parsedProbLayout_buf_lens hLayout
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let w2n0 := rest30.take (2 * psP.n.toNat)
  let thTmp0 := (rest30.drop (2 * psP.n.toNat)).take psP.n.toNat
  let tailWs := rest30.drop (3 * psP.n.toNat)
  have h2nLe : 2 * psP.n.toNat ≤ rest30.length :=
    Nat.le_trans (two_mul_add_eq_three_mul psP.n.toNat ▸ Nat.le_add_right _ _) h3nLe
  have hw2n0L : w2n0.length = 2 * psP.n.toNat := List.length_take_of_le h2nLe
  have hthTmp0L : thTmp0.length = psP.n.toNat :=
    len_drop_take_eq (two_mul_add_eq_three_mul psP.n.toNat ▸ h3nLe)
  let betaWs := cws.drop 2
  have hbetaL : betaWs.length = psP.p.toNat := by
    dsimp only [betaWs]; rw [List.length_drop, hcLen, Nat.add_sub_cancel_left]
  have hbetaTk : (cws.drop 2).take psP.p.toNat = betaWs :=
    List.take_of_length_le (Nat.le_of_eq hbetaL)
  let outInit : BwenCertOutStruct :=
    ⟨ivNInfBits, ivPInfBits, ivPInfBits, ivPInfBits,
      out0.tmp_lo, out0.tmp_hi, 0#64, 0#64, bwenErrOk⟩
  obtain ⟨Rfr, hRfr⟩ : ∃ Rfr : Mem 64 → Prop,
      Rfr = (Rtail0 ⋆ array64 workPtr hdr2 ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R) := ⟨_, rfl⟩
  have hmPre : (array64 (workPtr + 168#64) [out0.D_lo, out0.P_hi, out0.gap_hi,
      out0.rad_hi, out0.tmp_lo, out0.tmp_hi, out0.certified,
      out0.screenedCount, out0.errCode] ⋆
    (ProbMem (workPtr + 64#64) psP pbP ⋆
      array64 (workPtr + 240#64) w2n0 ⋆
      array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
      array64 (certPtr + 16#64) betaWs ⋆ Rfr)) m1 := by
    rw [hRfr]
    have hA : ((ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
        (array64 workPtr hdr2 ⋆ BwenCertOutMem (workPtr + 168#64) out0 ⋆
          (array64 (workPtr + 240#64) w2n0 ⋆
            array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
            array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
          array64 (certPtr + 16#64) betaWs ⋆ R)) m1 := by
      rw [← work_split3n workPtr rest30 psP.n.toNat h3nLe]
      refine sep_mono hToProb0 ?_
      rw [hpwsB, sep_emp]
      exact sep_cb_m1_prob hm1
    exact sep_cb_prob_to_pre hA
  clear hm1
  unfold checkBytesNoThetaSlice
  fsteps_straight
  refine wp_st_f64_at 0 hmPre (BitVec.add_zero _).symm (list_lt 9 rfl (by decide)) fun mA hmA => ?_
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
  refine wp_st_i64_at 8 hmF rfl (list_lt 9 rfl (by decide)) fun mAfterInit hmAfterInit => ?_
  dsimp only [List.set, Arg.val] at hmAfterInit; fsteps_straight
  clear hmPre hmA hmB hmC hmD hmE hmF
  refine wp_group_1 fun Jbool hJbool => ?_; fsteps_straight
  refine wp_group_unit fun Jbad hJbad => ?_; fsteps_straight
  have hmS : (ProbMem (workPtr + 64#64) psP pbP ⋆
      (BwenCertOutMem (workPtr + 168#64) outInit ⋆
        array64 (workPtr + 240#64) w2n0 ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
        array64 (certPtr + 16#64) betaWs ⋆ Rfr)) mAfterInit :=
    sep_cb_pre_to_s hmAfterInit
  have hBad : Jbad () mAfterInit := by
    apply hJbad mAfterInit
    fsteps_straight
    refine wp_st_i64_at 8 hmAfterInit rfl (list_lt 9 rfl (by decide)) fun mErr hmErr => ?_
    dsimp only [List.set, Arg.val] at hmErr; fsteps_straight
    refine hJ (false, ()) mErr ⟨w2n0, thTmp0, { outInit with errCode := bwenErrBadProb },
      hw2n0L, hthTmp0L, ?_, fun h => nomatch h⟩
    rw [hSpC]; rw [hRfr] at hmErr
    exact sep_cb_bad_to_ep hmErr
  clear hJbad hmAfterInit
  refine head_wp_call (vs := (workPtr + 64#64, ())) rfl
    (hValidate (workPtr + 64#64, ()) mAfterInit _ X
      ⟨fun h0 => absurd h0 hprobWorkNe,
       fun _ => ⟨psP, pbP, _, hmS, fun _ _ => hBufLens, fun okV hokV => ?_⟩⟩)
  fsteps_straight
  cases okV
  · refine wp_jnz_f rfl ?_; fsteps_straight; exact hBad
  obtain ⟨P, hVal⟩ := hokV.mp rfl
  have hPn : psP.n.toNat = P.n := hVal.1
  have hPp : psP.p.toNat = P.p := hVal.2.1
  refine wp_jnz_t rfl ?_; fsteps_straight
  refine wp_jnz_split (fun hTolFinB => ?_) (fun _ => ?_)
  · fsteps_straight
    refine wp_jnz_split (fun hTolGeB => ?_) (fun _ => ?_)
    · have htolF : f64IsFinite (cws.getD 0 0#64) = true :=
        (f64IsFinite_iff_expMask _).mpr (bne_iff_ne.mp hTolFinB)
      have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) :=
        (fcmpLeaf_ge_zero_iff htolF).mp hTolGeB
      clear hBad
      fsteps_straight
      refine wp_group_1 fun Jp hJp => ?_; fsteps_straight
      refine head_wp_call
        (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 240#64, workPtr + 168#64, ())) rfl
        (hPrimal (workPtr + 64#64, certPtr + 16#64, workPtr + 240#64, workPtr + 168#64, ())
          mAfterInit _ X
          ⟨psP, pbP, P, betaWs, w2n0, outInit,
            array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆ Rfr,
            sep_cb_s_to_primal hmS, hVal, by rw [hbetaL, hPp], by rw [hw2n0L, hPn],
            fun okPr w2n1 out1 m2 hw2n1 hm2 hokPr => ?_⟩)
      fsteps_straight
      cases okPr
      · refine wp_jnz_f rfl ?_; fsteps_straight
        refine hJ (false, ()) m2 ⟨w2n1, thTmp0, out1, by rw [hw2n1, hPn], hthTmp0L,
          ?_, fun h => nomatch h⟩
        rw [hSpC]; rw [hRfr] at hm2; exact sep_cb_primal_to_ep hm2
      · obtain ⟨hPhiF, hBetaFin, hBox, sβ, hsβ, hPhiBd⟩ := hokPr rfl
        refine wp_jnz_t rfl ?_
        have hJep : ∀ xs m,
            EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 m →
            (Jp, ()).1 xs m := by
          rintro ⟨b, ⟨⟩⟩ m h
          apply hJp b m; fsteps_straight
          exact hJ (b, ()) m h
        exact check_bytes_rescale_wp hRescale hFinalize rfl hPn hPp
          hThetaTmpAddr hSpC rfl hbetaTk hbetaL hw2n1 hthTmp0L hVal htolF htolNN
          hPhiF hBetaFin hBox hsβ hPhiBd hRfr hm2 hJep
    · fsteps_straight; exact hBad
  · fsteps_straight; exact hBad

private theorem check_bytes_has_theta_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCheckCert : Γ.Has "bwen_check_cert" bwenCheckCertSpec)
    {probPtr certPtr workPtr : BitVec 64}
    {pb cb : List UInt8} {pws cws rest30 : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {out0 : BwenCertOutStruct}
    {R Rtail0 : Mem 64 → Prop} {m1 : Mem 64} {Js : Tup Cont [[.bool]]}
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hprobWorkNe : workPtr + 64#64 ≠ 0#64)
    (hpwsB : bytes64 pws = pb) (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (hToProb0 : ∀ m0, (bytes probPtr (bytes64 pws) ⋆ BwenProbMem (workPtr + 64#64) psP ⋆ emp) m0 →
      (ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) m0)
    (h3nLe : 3 * psP.n.toNat ≤ rest30.length)
    (hcLen : cws.length = 2 + psP.p.toNat + psP.n.toNat)
    (hm1 : (bytes probPtr pb ⋆
        array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1)
    (hJ : ∀ xs m, EpilogueInv certPtr workPtr cb cws (rest30.drop (3 * psP.n.toNat))
      psP pbP R Rtail0 xs.1 m → Js.1 xs m) :
    wp Γ Q X (checkBytesHasThetaSub (workPtr + 64#64) (workPtr + 168#64)
      (workPtr + 240#64) (cws.getD 0 0#64) (certPtr + 16#64)
      (certPtr + 16#64 + psP.p * 8#64) Js) m1 := by
  have hThetaCertAddr :
      certPtr + 16#64 + psP.p * 8#64 =
        certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mul_comm _ 8]
  have hBufLens := parsedProbLayout_buf_lens hLayout
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let w2n0 := rest30.take (2 * psP.n.toNat)
  let thTmp0 := (rest30.drop (2 * psP.n.toNat)).take psP.n.toNat
  let tailWs := rest30.drop (3 * psP.n.toNat)
  have h2nLe : 2 * psP.n.toNat ≤ rest30.length :=
    Nat.le_trans (two_mul_add_eq_three_mul psP.n.toNat ▸ Nat.le_add_right _ _) h3nLe
  have hw2n0L : w2n0.length = 2 * psP.n.toNat := List.length_take_of_le h2nLe
  have hthTmp0L : thTmp0.length = psP.n.toNat :=
    len_drop_take_eq (two_mul_add_eq_three_mul psP.n.toNat ▸ h3nLe)
  let betaWs := (cws.drop 2).take psP.p.toNat
  let thetaWs := (cws.drop 2).drop psP.p.toNat
  have hdrop2L : (cws.drop 2).length = psP.p.toNat + psP.n.toNat := by
    rw [List.length_drop, hcLen, Nat.add_assoc, Nat.add_sub_cancel_left]
  have hpLeDrop2 : psP.p.toNat ≤ (cws.drop 2).length :=
    hdrop2L.symm ▸ Nat.le_add_right _ _
  have hbetaL : betaWs.length = psP.p.toNat := List.length_take_of_le hpLeDrop2
  have hthetaL : thetaWs.length = psP.n.toNat := by
    dsimp only [thetaWs]; rw [List.length_drop, hdrop2L, Nat.add_sub_cancel_left]
  have hSplitC3 : array64 (certPtr + 16#64) (cws.drop 2) =
      (array64 (certPtr + 16#64) betaWs ⋆
        array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thetaWs) :=
    array64_split_at (certPtr + 16#64) (cws.drop 2) psP.p.toNat hpLeDrop2
  unfold checkBytesHasThetaSub
  fsteps_straight
  refine wp_bind_mem (P := ProbMem (workPtr + 64#64) psP pbP ⋆
      array64 (certPtr + 16#64) betaWs ⋆
      array64 (certPtr + 16#64 + psP.p * 8#64) thetaWs ⋆
      array64 (workPtr + 240#64) w2n0 ⋆
      BwenCertOutMem (workPtr + 168#64) out0 ⋆
      (Rtail0 ⋆ array64 workPtr hdr2 ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
        array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆ R))
      ?_ fun hmCC => ?_
  · rw [hThetaCertAddr]
    have hA : ((ProbMem (workPtr + 64#64) psP pbP ⋆ Rtail0) ⋆
        (array64 workPtr hdr2 ⋆ BwenCertOutMem (workPtr + 168#64) out0 ⋆
          (array64 (workPtr + 240#64) w2n0 ⋆
            array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (2 * psP.n.toNat))) thTmp0 ⋆
            array64 (workPtr + 240#64 + BitVec.ofNat 64 (8 * (3 * psP.n.toNat))) tailWs) ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
          (array64 (certPtr + 16#64) betaWs ⋆
            array64 (certPtr + 16#64 + BitVec.ofNat 64 (8 * psP.p.toNat)) thetaWs) ⋆ R)) m1 := by
      rw [← work_split3n workPtr rest30 psP.n.toNat h3nLe, ← hSplitC3]
      refine sep_mono hToProb0 ?_
      rw [hpwsB, sep_emp]
      exact sep_cb_m1_prob hm1
    exact sep_cb_prob_to_cc hA
  refine head_wp_call
    (vs := (workPtr + 64#64, certPtr + 16#64, certPtr + 16#64 + psP.p * 8#64,
      cws.getD 0 0#64, workPtr + 240#64, workPtr + 168#64, ())) rfl
    (hCheckCert (workPtr + 64#64, certPtr + 16#64, certPtr + 16#64 + psP.p * 8#64,
      cws.getD 0 0#64, workPtr + 240#64, workPtr + 168#64, ()) _ _ X
      ⟨psP, pbP, betaWs, thetaWs, w2n0, out0, _, hmCC, hprobWorkNe,
        fun _ _ => ⟨hBufLens.1, hBufLens.2.1, hBufLens.2.2.1, hBufLens.2.2.2.1,
          hBufLens.2.2.2.2.1, hBufLens.2.2.2.2.2.1, hBufLens.2.2.2.2.2.2.1,
          hbetaL, hthetaL, hw2n0L, hBufLens.2.2.2.2.2.2.2⟩,
        fun okC w2n2 out3 m4 hw2n2 hm4 hokC => ?_⟩)
  fsteps_straight
  refine hJ (okC, ()) m4 ⟨w2n2, thTmp0, out3, by rw [hw2n2, hw2n0L], hthTmp0L, ?_, fun h1 => ?_⟩
  · rw [hSpC, hSplitC3]; rw [hThetaCertAddr] at hm4; exact sep_cb_cc_to_ep hm4
  · obtain ⟨_, herr, P', hVal', hw'⟩ := hokC h1
    exact ⟨herr, P', hVal', hw'⟩

private theorem check_bytes_post_wlen_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckCert : Γ.Has "bwen_check_cert" bwenCheckCertSpec)
    (hFinalize : Γ.Has "bwen_finalize_gap" bwenFinalizeGapSpec)
    {probPtr certPtr clen workPtr probPtrW outPtrW offW : BitVec 64}
    {pb cb wb : List UInt8} {pws cws wws rest30 : List (BitVec 64)}
    {psP : BwenProbStruct} {pbP : ProbBufs} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hPW : probPtrW = workPtr + 64#64) (hOW : outPtrW = workPtr + 168#64)
    (hW2 : offW = 240#64)
    (hcl : clen.toNat = cb.length) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0)
    (hwwsGe30 : 30 ≤ wws.length) (hcwsL : cws.length = cb.length / 8)
    (hcwsB : bytes64 cws = cb) (hcb8 : cb.length % 8 = 0)
    (hrest30L : rest30.length = wws.length - 30)
    (hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)))
    (hprobWorkNe : workPtr + 64#64 ≠ 0#64)
    (hpwsB : bytes64 pws = pb) (hLayout : ParsedProbLayout probPtr pws psP pbP)
    (h3nLe : 3 * psP.n.toNat ≤ rest30.length)
    (hm1 : (bytes probPtr pb ⋆
        array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (ret, ()) m') :
    wp Γ Q X (checkBytesPostWlenSlice certPtr clen workPtr offW psP.n psP.p
      (fun ok => checkBytesEpSub workPtr outPtrW ok)
      (fun w2n th tol beta Js =>
        checkBytesNoThetaSlice probPtrW outPtrW w2n tol beta Js
          fun Js' => checkBytesRescaleSub probPtrW outPtrW w2n th tol beta Js')
      (fun w2n tol beta th Js =>
        checkBytesHasThetaSub probPtrW outPtrW w2n tol beta th Js)) m1 := by
  subst hPW hOW hW2
  have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.1
  have hpM : psP.p.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Rtail0, hToProb0, hFromProb0⟩ :=
    bwn1_probBuf_split (probOutPtr := workPtr + 64#64) (R := emp) hLayout
  let hdr2 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p]
  let tailWs := rest30.drop (3 * psP.n.toNat)
  have htailL : tailWs.length = (wws.length - 30) - 3 * psP.n.toNat := by
    dsimp only [tailWs]; rw [List.length_drop, hrest30L]
  have hm1C : (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
      (bytes probPtr pb ⋆
        array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        array64 workPtr hdr2 ⋆ BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆ array64 (certPtr + 16#64) (cws.drop 2) ⋆ R)) m1 :=
    sep_cb_m1_c hm1
  unfold checkBytesPostWlenSlice
  fsteps_straight
  refine wp_ld_i64_eq certPtr _ 0 (cws.getD 0 0#64) hm1C (by simp)
    (list_lt 2 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq certPtr _ 1 (cws.getD 1 0#64) hm1C (by simp)
    (list_lt 2 rfl (by decide)) rfl ?_
  fsteps_straight
  by_cases hHasTheta : (cws.getD 1 0#64 &&& 1#64) = 0#64
  · refine wp_group_1 fun Jt1 hJt1 => ?_; fsteps_straight
    refine wp_jnz_f (bv64_bne_false_of_eq hHasTheta) ?_
    fsteps_straight; clear Jt1 hJt1; fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hClEqB => ?_)
    · fsteps_straight
      refine rejoin_w30_ret0 hQ hwwsL hw8 hwb60 hwwsGe30
        (hdrWs := hdr2) (psP := psP) (out' := out0) (rest30' := rest30) rfl hrest30L ?_
      rw [hSpC]; exact sep_cb_m1_ret0 hm1
    have hclEq : clen = 16#64 + psP.p * 8#64 + 0#64 := bv64_eq_of_bne_false hClEqB
    have hcLen : cws.length = 2 + psP.p.toNat :=
      clen_toNat_no_theta hcl hcwsL hcb8 hpM hclEq
    have hcLenIf : cws.length = 2 + psP.p.toNat +
        (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0) := by
      rw [hHasTheta]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hcLen
    fsteps_straight
    refine wp_group_1 fun Jt2 hJt2 => ?_; fsteps_straight
    refine wp_jnz_f (bv64_bne_false_of_eq hHasTheta) ?_
    fsteps_straight; clear Jt2 hJt2; fsteps_straight
    refine wp_join_group
      (fun (xs : Tup Val [.bool]) m =>
        EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 m)
      (fun _ ⟨ok, ⟨⟩⟩ mEp hEp =>
        check_bytes_epilogue_wp hwwsL hw8 hwb60 hwwsGe30 hpwsB hcwsB hLayout hFromProb0
          hcLenIf htailL (hrest30L ▸ h3nLe) hEp hQ)
      (fun J hJ => ?_)
    clear hm1C; fsteps_straight
    refine wp_jnz_f (bv64_bne_false_of_eq hHasTheta) ?_
    exact check_bytes_no_theta_slice_wp hValidate hPrimal hRescale hFinalize
      hSpC hprobWorkNe hpwsB hLayout hToProb0 h3nLe hcLen hm1 hJ
  · have hFlagB : ((cws.getD 1 0#64 &&& 1#64) != 0#64) = true := bne_iff_ne.mpr hHasTheta
    refine wp_group_1 fun Jt1 hJt1 => ?_; fsteps_straight
    refine wp_jnz_t hFlagB ?_
    fsteps_straight; clear Jt1 hJt1; fsteps_straight
    refine wp_jnz_split (fun _ => ?_) (fun hClEqB => ?_)
    · fsteps_straight
      refine rejoin_w30_ret0 hQ hwwsL hw8 hwb60 hwwsGe30
        (hdrWs := hdr2) (psP := psP) (out' := out0) (rest30' := rest30) rfl hrest30L ?_
      rw [hSpC]; exact sep_cb_m1_ret0 hm1
    have hclEq : clen = 16#64 + psP.p * 8#64 + psP.n * 8#64 := bv64_eq_of_bne_false hClEqB
    have hcLen : cws.length = 2 + psP.p.toNat + psP.n.toNat :=
      clen_toNat_has_theta hcl hcwsL hcb8 hnM hpM hclEq
    have hcLenIf : cws.length = 2 + psP.p.toNat +
        (if (cws.getD 1 0#64 &&& 1#64) != 0#64 then psP.n.toNat else 0) := by
      rw [hFlagB]; simp only [↓reduceIte]; exact hcLen
    fsteps_straight
    refine wp_group_1 fun Jt2 hJt2 => ?_; fsteps_straight
    refine wp_jnz_t hFlagB ?_
    fsteps_straight; clear Jt2 hJt2; fsteps_straight
    refine wp_join_group
      (fun (xs : Tup Val [.bool]) m =>
        EpilogueInv certPtr workPtr cb cws tailWs psP pbP R Rtail0 xs.1 m)
      (fun _ ⟨ok, ⟨⟩⟩ mEp hEp =>
        check_bytes_epilogue_wp hwwsL hw8 hwb60 hwwsGe30 hpwsB hcwsB hLayout hFromProb0
          hcLenIf htailL (hrest30L ▸ h3nLe) hEp hQ)
      (fun J hJ => ?_)
    clear hm1C; fsteps_straight
    refine wp_jnz_t hFlagB ?_
    exact check_bytes_has_theta_sub_wp hCheckCert
      hSpC hprobWorkNe hpwsB hLayout hToProb0 h3nLe hcLen hm1 hJ

private theorem check_bytes_wlen_3n {wlen nW : BitVec 64} {wb : List UInt8}
    {wws rest30 : List (BitVec 64)}
    (hwl : wlen.toNat = wb.length) (hwwsL : wws.length = wb.length / 8)
    (hw8 : wb.length % 8 = 0) (hrest30L : rest30.length = wws.length - 30)
    (hnM : nW.toNat ≤ bwenMaxDim)
    (hGe : decide (wlen.toNat < (240#64 + 3#64 * nW * 8#64).toNat) = false) :
    3 * nW.toNat ≤ rest30.length := by
  have h3n : 3 * nW.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hnM) (by decide)
  have h24n : 3 * nW.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 3 hnM)) (by decide)
  have htot : 240 + 3 * nW.toNat * 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 3 hnM)) 240) (by decide)
  have hRhs : (240#64 + 3#64 * nW * 8#64).toNat = 8 * (30 + 3 * nW.toNat) := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h3n, Nat.mod_eq_of_lt h24n, Nat.mod_eq_of_lt htot]
    rw [Nat.mul_add, Nat.mul_comm 8 (3 * nW.toNat)]
  have hNotLt : ¬(wb.length < 8 * (30 + 3 * nW.toNat)) := by
    rw [← hwl, ← hRhs]; exact decide_eq_false_iff_not.mp hGe
  have h303n : 30 + 3 * nW.toNat ≤ wws.length := by
    rw [hwwsL]; exact div8_ge_of_not_lt hw8 hNotLt
  rw [hrest30L]; exact Nat.le_sub_of_add_le' h303n

private theorem check_bytes_hdr_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {k : Expr Val Cont [i64]}
    (hm : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) mem)
    (hwl : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (ret, ()) m')
    (hK : ∀ (wws : List (BitVec 64)) (mH : Mem 64),
      wws.length = wb.length / 8 → wb.length % 8 = 0 → 8 ≤ wws.length →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
        bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆
          array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) mH →
      wp Γ Q X k mH) :
    wp Γ Q X (checkBytesHdrInitSlice workPtr wlen k) mem := by
  unfold checkBytesHdrInitSlice
  fsteps_straight
  by_cases hw0 : workPtr = 0#64
  · refine wp_jnz_t (beq_iff_eq.mpr hw0) ?_
    fsteps_straight; exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  refine wp_jnz_f (beq_false_of_ne hw0) ?_
  fsteps_straight
  by_cases hwLt64 : wlen.toNat < 64
  · refine wp_jnz_t (decide_eq_true_iff.mpr hwLt64) ?_
    fsteps_straight; exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)
  refine wp_jnz_f (decide_eq_false_iff_not.mpr hwLt64) ?_
  fsteps_straight
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64
  · refine wp_jnz_f (bv64_bne_false_of_eq hwAl) ?_
    have hw8 : wb.length % 8 = 0 := hwl ▸ mod8_of_or_and7 workPtr wlen hwAl
    obtain ⟨wws, hwwsL, hwwsB⟩ :=
      GrindCheckers.Common.exists_words64 (wb.length / 8) wb (mul8_div8_eq hw8).symm
    have h8wwsEq : 8 * wws.length = wb.length := by rw [hwwsL, mul8_div8_eq hw8]
    have h8wws : 8 * wws.length ≤ 2 ^ 64 := h8wwsEq.symm ▸ le_pow64_of_lt_pow60 hwb60
    have hwwsGe8 : 8 ≤ wws.length := by rw [hwwsL]; exact div8_ge_of_not_lt hw8 (hwl ▸ hwLt64)
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmW8⟩ :
        ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
          (array64 workPtr [w0, w1, w2, w3, w4, w5, w6, w7] ⋆
            (bytes probPtr pb ⋆ bytes certPtr cb ⋆
              array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) mem := by
      refine ⟨wws.getD 0 0#64, wws.getD 1 0#64, wws.getD 2 0#64, wws.getD 3 0#64,
        wws.getD 4 0#64, wws.getD 5 0#64, wws.getD 6 0#64, wws.getD 7 0#64, ?_⟩
      rw [← hwwsB, ← array64_eq_bytes workPtr wws h8wws,
        array64_split_at workPtr wws 8 hwwsGe8, list_take8_eq wws hwwsGe8] at hm
      exact sep_cb_hdr_init hm
    clear hm
    fsteps_straight
    refine wp_group_unit fun Jw0 hJw0 => ?_; fsteps_straight
    refine wp_st_i64_at 0 hmW8 (by simp) (list_lt 8 rfl (by decide)) fun mA hmA => ?_
    dsimp only [List.set, Arg.val] at hmA; fsteps_straight
    clear Jw0 hJw0; fsteps_straight
    refine wp_group_unit fun Jf1 hJf1 => ?_; fsteps_straight
    refine wp_group_unit fun Ju1 hJu1 => ?_; fsteps_straight
    refine wp_st_i64_at 1 hmA (by simp) (list_lt 8 rfl (by decide)) fun mB hmB => ?_
    dsimp only [List.set, Arg.val] at hmB; fsteps_straight
    clear Ju1 hJu1; fsteps_straight; clear Jf1 hJf1; fsteps_straight
    refine wp_group_unit fun Jf2 hJf2 => ?_; fsteps_straight
    refine wp_group_unit fun Ju2 hJu2 => ?_; fsteps_straight
    refine wp_st_i64_at 2 hmB (by simp) (list_lt 8 rfl (by decide)) fun mC hmC => ?_
    dsimp only [List.set, Arg.val] at hmC; fsteps_straight
    clear Ju2 hJu2; fsteps_straight; clear Jf2 hJf2; fsteps_straight
    refine wp_group_unit fun Jf3 hJf3 => ?_; fsteps_straight
    refine wp_group_unit fun Ju3 hJu3 => ?_; fsteps_straight
    refine wp_st_i64_at 3 hmC (by simp) (list_lt 8 rfl (by decide)) fun mD hmD => ?_
    dsimp only [List.set, Arg.val] at hmD; fsteps_straight
    clear Ju3 hJu3; fsteps_straight; clear Jf3 hJf3; fsteps_straight
    refine wp_group_unit fun Jw4 hJw4 => ?_; fsteps_straight
    refine wp_st_i64_at 4 hmD (by simp) (list_lt 8 rfl (by decide)) fun mE hmE => ?_
    dsimp only [List.set, Arg.val] at hmE; fsteps_straight
    clear Jw4 hJw4; fsteps_straight
    refine wp_group_unit fun Jw5 hJw5 => ?_; fsteps_straight
    refine wp_st_i64_at 5 hmE (by simp) (list_lt 8 rfl (by decide)) fun mF hmF => ?_
    dsimp only [List.set, Arg.val] at hmF; fsteps_straight
    clear Jw5 hJw5; fsteps_straight
    refine wp_group_unit fun Jw6 hJw6 => ?_; fsteps_straight
    refine wp_st_i64_at 6 hmF (by simp) (list_lt 8 rfl (by decide)) fun mG hmG => ?_
    dsimp only [List.set, Arg.val] at hmG; fsteps_straight
    clear Jw6 hJw6; fsteps_straight
    refine wp_group_unit fun Jw7 hJw7 => ?_; fsteps_straight
    refine wp_st_i64_at 7 hmG (by simp) (list_lt 8 rfl (by decide)) fun mH hmH => ?_
    dsimp only [List.set, Arg.val] at hmH; fsteps_straight
    clear Jw7 hJw7; fsteps_straight
    exact hK wws mH hwwsL hw8 hwwsGe8 hmH
  · refine wp_jnz_t (bne_iff_ne.mpr hwAl) ?_
    fsteps_straight; exact hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => nomatch h)

private theorem check_bytes_parse_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec)
    {probPtr plen certPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {wws : List (BitVec 64)} {R : Mem 64 → Prop} {mH : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (hwl : wlen.toNat = wb.length)
    (hpb60 : pb.length < 2 ^ 60) (hcb60 : cb.length < 2 ^ 60) (hwb60 : wb.length < 2 ^ 60)
    (hwwsL : wws.length = wb.length / 8) (hw8 : wb.length % 8 = 0) (hwwsGe8 : 8 ≤ wws.length)
    (hmH : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
      bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆
        array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) mH)
    (hQ : ∀ (ret : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (ret = 0#64 ∨ ret = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (ret = 1#64 → BwenCheckBytesWitness pb cb wb') → Q (ret, ()) m')
    (hK : ∀ (pws cws rest30 : List (BitVec 64))
      (psP : BwenProbStruct) (pbP : ProbBufs) (out0 : BwenCertOutStruct)
      (probPtrW outPtrW offW : BitVec 64) (m1 : Mem 64),
      probPtrW = workPtr + 64#64 → outPtrW = workPtr + 168#64 → offW = 240#64 →
      30 ≤ wws.length → cws.length = cb.length / 8 → bytes64 cws = cb → cb.length % 8 = 0 →
      rest30.length = wws.length - 30 →
      bytes certPtr cb = (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)) →
      workPtr + 64#64 ≠ 0#64 → bytes64 pws = pb → ParsedProbLayout probPtr pws psP pbP →
      3 * psP.n.toNat ≤ rest30.length →
      (bytes probPtr pb ⋆
        array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
          psP.n, psP.p] ⋆
        BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆
        array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2) ⋆ R) m1 →
      wp Γ Q X (k probPtrW outPtrW offW psP.n psP.p) m1) :
    wp Γ Q X (checkBytesParseSlice probPtr plen certPtr clen workPtr wlen k) mH := by
  have hBadBuf : ∀ m0,
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
        bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆
          array64 (workPtr + 64#64) (wws.drop 8) ⋆ R)) m0 → Q (0#64, ()) m0 := fun m0 hm0 =>
    rejoin_w8_ret0 hQ hwwsL hw8 hwb60 hwwsGe8 rfl (sep_cb_w8_ret0 hm0)
  unfold checkBytesParseSlice
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hBadBuf mH hmH) (fun _ => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hBadBuf mH hmH) (fun _ => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hBadBuf mH hmH) (fun hClGeB => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hBadBuf mH hmH) (fun hcAlB => ?_)
  fsteps_straight
  refine wp_jnz_split (fun _ => by fsteps_straight; exact hBadBuf mH hmH) (fun hwGe240B => ?_)
  fsteps_straight
  have hclGe16 : ¬(clen.toNat < 16) := decide_eq_false_iff_not.mp hClGeB
  have hcAl : ((certPtr ||| clen) &&& 7#64) = 0#64 := bv64_eq_of_bne_false hcAlB
  have hwGe240 : ¬(wlen.toNat < 240) := decide_eq_false_iff_not.mp hwGe240B
  have hwwsGe30 : 30 ≤ wws.length := by rw [hwwsL]; exact div8_ge_of_not_lt hw8 (hwl ▸ hwGe240)
  have hcb8 : cb.length % 8 = 0 := hcl ▸ mod8_of_or_and7 certPtr clen hcAl
  obtain ⟨cws, hcwsL, hcwsB⟩ :=
    GrindCheckers.Common.exists_words64 (cb.length / 8) cb (mul8_div8_eq hcb8).symm
  have h8cwsEq : 8 * cws.length = cb.length := by rw [hcwsL, mul8_div8_eq hcb8]
  have h8cws : 8 * cws.length ≤ 2 ^ 64 := h8cwsEq.symm ▸ le_pow64_of_lt_pow60 hcb60
  have hcwsGe2 : 2 ≤ cws.length := by rw [hcwsL]; exact div8_ge_of_not_lt hcb8 (hcl ▸ hclGe16)
  have hSpC : bytes certPtr cb =
      (array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
        array64 (certPtr + 16#64) (cws.drop 2)) := by
    rw [← hcwsB, ← array64_eq_bytes certPtr cws h8cws,
      array64_split_at certPtr cws 2 hcwsGe2, list_take2_eq cws hcwsGe2]
  let rest8 := wws.drop 8
  have hrest8Ge22 : 22 ≤ rest8.length := by
    dsimp only [rest8]; rw [List.length_drop]; exact Nat.le_sub_of_add_le' hwwsGe30
  let hdr1 : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  let ps0 := bwenProbOfList (rest8.take 13)
  let out0 := bwenCertOutOfList ((rest8.drop 13).take 9)
  let rest30 := rest8.drop 22
  have hrest30L : rest30.length = wws.length - 30 := by
    dsimp only [rest30, rest8]; rw [List.length_drop, List.length_drop, Nat.sub_sub]
  refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
    (hParse (probPtr, plen, workPtr + 64#64, ()) mH _ X
      ⟨pb, ps0, array64 workPtr hdr1 ⋆ BwenCertOutMem (workPtr + 168#64) out0 ⋆
        array64 (workPtr + 240#64) rest30 ⋆ bytes certPtr cb ⋆ R,
        by
          rw [show wws.drop 8 = rest8 from rfl, work_split30 workPtr rest8 hrest8Ge22] at hmH
          exact sep_cb_parse_in hmH,
        hpl, hpb60, fun okP psP m1 hm1 _ hokP => ?_⟩)
  clear hmH hBadBuf
  fsteps_straight
  cases okP
  · refine wp_jnz_f rfl ?_; fsteps_straight
    have hm1W : (array64 workPtr hdr1 ⋆
        (bytes probPtr pb ⋆ BwenProbMem (workPtr + 64#64) psP ⋆
          BwenCertOutMem (workPtr + 168#64) out0 ⋆
          array64 (workPtr + 240#64) rest30 ⋆ bytes certPtr cb ⋆ R)) m1 :=
      sep_cb_parse_err hm1
    clear hm1
    refine wp_group_unit fun Jwe hJwe => ?_; fsteps_straight
    refine wp_st_i64_at 4 hm1W (by simp) (list_lt 8 rfl (by decide)) fun mErr hmErr => ?_
    dsimp only [List.set, Arg.val, hdr1] at hmErr; fsteps_straight
    clear Jwe hJwe; fsteps_straight
    refine rejoin_w30_ret0 hQ hwwsL hw8 hwb60 hwwsGe30
      (hdrWs := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadProb, 0#64, 0#64, 0#64])
      (psP := psP) (out' := out0) (rest30' := rest30) rfl hrest30L ?_
    exact sep_cb_parse_err_ret0 hmErr
  · obtain ⟨_, hprobWorkNe, pws, pbP, _, hpwsB, hLayout, _, _⟩ := hokP rfl
    have hnM : psP.n.toNat ≤ bwenMaxDim := hLayout.2.2.2.2.2.2.2.2.1
    refine wp_jnz_t rfl ?_; fsteps_straight
    have hm1A : (array64 workPtr hdr1 ⋆
        (array64 (workPtr + 64#64) [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
          psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi, psP.pGroupPtr, psP.pGroupKind, psP.pGroupW] ⋆
        (bytes probPtr pb ⋆ BwenCertOutMem (workPtr + 168#64) out0 ⋆
          array64 (workPtr + 240#64) rest30 ⋆
          array64 certPtr [cws.getD 0 0#64, cws.getD 1 0#64] ⋆
          array64 (certPtr + 16#64) (cws.drop 2) ⋆ R))) m1 := by
      rw [hSpC] at hm1; exact sep_cb_parse_ok hm1
    clear hm1
    refine wp_ld_i64_eq (workPtr + 64#64) _ 0 psP.n
      (sep_lc (array64 workPtr hdr1) _ _ ▸ hm1A) (BitVec.add_zero _).symm
      (list_lt 13 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_ld_i64_eq (workPtr + 64#64) _ 1 psP.p
      (sep_lc (array64 workPtr hdr1) _ _ ▸ hm1A) rfl
      (list_lt 13 rfl (by decide)) rfl ?_
    fsteps_straight
    refine wp_group_unit fun Jw6 hJw6 => ?_; fsteps_straight
    refine wp_st_i64_at 6 hm1A (by simp) (list_lt 8 rfl (by decide)) fun m2 hm2 => ?_
    dsimp only [List.set, Arg.val, hdr1] at hm2; fsteps_straight
    clear Jw6 hJw6; fsteps_straight
    refine wp_group_unit fun Jw7 hJw7 => ?_; fsteps_straight
    refine wp_st_i64_at 7 hm2 (by simp) (list_lt 8 rfl (by decide)) fun m3 hm3 => ?_
    dsimp only [List.set, Arg.val] at hm3; fsteps_straight
    clear Jw7 hJw7; fsteps_straight
    clear hm1A hm2
    refine wp_jnz_split (fun _ => ?_) (fun hwGe3nB => ?_)
    · fsteps_straight
      refine rejoin_w30_ret0 hQ hwwsL hw8 hwb60 hwwsGe30
        (hdrWs := [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, psP.n, psP.p])
        (psP := psP) (out' := out0) (rest30' := rest30) rfl hrest30L ?_
      rw [hSpC]; exact sep_cb_parse_ret0 hm3
    · fsteps_straight
      have h3nLe : 3 * psP.n.toNat ≤ rest30.length :=
        check_bytes_wlen_3n hwl hwwsL hw8 hrest30L hnM hwGe3nB
      exact hK pws cws rest30 psP pbP out0 _ _ _ m3
        rfl rfl rfl hwwsGe30 hcwsL hcwsB hcb8 hrest30L hSpC
        hprobWorkNe hpwsB hLayout h3nLe (sep_cb_parse_out hm3)

/-- Master `bwen_check_bytes` WP theorem (`<= std3`): whenever `bwen_check_bytes` returns `1#64`,
produces `BwenCheckBytesWitness pb cb wb'` carrying BOTH Tier-1 `BwenProblem` optimality gap +
universal dual sphere AND Tier-2 weak-duality gap. -/
public theorem bwen_check_bytes_wp (Γ : Env)
    (hValidate : Γ.Has "bwen_validate_prob" bwenValidateProbSpec)
    (hPrimal : Γ.Has "bwen_primal_upper" bwenPrimalUpperSpec)
    (hRescale : Γ.Has "bwen_rescale_dual_for_beta" bwenRescaleDualForBetaSpec)
    (hCheckCert : Γ.Has "bwen_check_cert" bwenCheckCertSpec)
    (hParse : Γ.Has "bwen_parse_prob_bytes" bwenParseProbBytesSpec)
    (hFinalize : Γ.Has "bwen_finalize_gap" bwenFinalizeGapSpec) :
    ∀ xs m Q X, bwenCheckBytesSpec xs m Q X → Func.wp Γ bwen_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, certPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  refine func_wp_eq (check_bytes_decomp probPtr plen certPtr clen workPtr wlen) ?_
  refine check_bytes_hdr_init_wp hm hwl hwb60 hQ fun wws mH hwwsL hw8 hwwsGe8 hmH => ?_
  refine check_bytes_parse_slice_wp hParse hpl hcl hwl hpb60 hcb60 hwb60
    hwwsL hw8 hwwsGe8 hmH hQ fun pws cws rest30 psP pbP out0 probPtrW outPtrW offW m1
      hPW hOW hW2 hwwsGe30 hcwsL hcwsB hcb8 hrest30L hSpC hprobWorkNe hpwsB hLayout h3nLe hm1 => ?_
  exact check_bytes_post_wlen_wp hValidate hPrimal hRescale hCheckCert hFinalize
    hPW hOW hW2 hcl hwb60 hwwsL hw8 hwwsGe30 hcwsL hcwsB hcb8 hrest30L hSpC
    hprobWorkNe hpwsB hLayout h3nLe hm1 hQ

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.ParseAndEntry
