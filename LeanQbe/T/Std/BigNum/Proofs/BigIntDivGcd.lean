/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind

/-!
# WP Soundness Proofs for `BigInt` DivMod & GCD (`Proofs/BigIntDivGcd.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
`bi_divmod`, `bi_gcd`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.LimbGrind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Pointer, Slice, Arithmetic & Scratch-Join Helpers -/

private theorem bi_qneg_bit (za zb : Int) :
    let qn := (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)
    (qn = 0#64 ∨ qn = 1#64) ∧
    ∀ m : Nat, (if qn = 0#64 then (m : Int) else -(m : Int)) =
      (if (za < 0) ≠ (zb < 0) then -(m : Int) else (m : Int)) := by
  dsimp only
  by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;> simp only [ha, hb, ↓reduceIte] <;>
    exact ⟨by decide, fun _ => by
      simp only [show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 by decide,
        show (1#64 ^^^ 0#64 : BitVec 64) = 1#64 by decide,
        show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 by decide,
        show (0#64 ^^^ 0#64 : BitVec 64) = 0#64 by decide,
        show ((1#64 : BitVec 64) = 0#64) = False by decide,
        show (True ≠ True) = False by decide, show (True ≠ False) = True by decide,
        show (False ≠ True) = True by decide, show (False ≠ False) = False by decide,
        ↓reduceIte]⟩

private theorem le_of_le_eq {a b c : Nat} (h1 : a ≤ b) (h2 : c = b) : a ≤ c := h2 ▸ h1

private theorem lt_pow64_of_le_limit {a n : Nat} (h1 : a ≤ n) (h2 : n ≤ biOpLimbLimit) :
    a < 2 ^ 64 := by
  unfold biOpLimbLimit at h2; omega

private theorem lt_pow58_of_le_limit {n : Nat} (h : n ≤ biOpLimbLimit) : n < 2 ^ 58 := by
  unfold biOpLimbLimit at h; omega

private theorem take_len_of_add_le {α : Type} {xs : List α} {k1 k2 : Nat}
    (h : k1 + k2 ≤ xs.length) : ((xs.drop k1).take k2).length = k2 := by
  simp only [List.length_take, List.length_drop]; omega

private theorem add_drop_len {α : Type} {xs : List α} {k : Nat}
    (h : k ≤ xs.length) : k + (xs.drop k).length = xs.length := by
  simp only [List.length_drop]; omega

private theorem array64_split5 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 k4 : Nat)
    (hk : k1 + k2 + k3 + k4 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4)))
         (xs.drop (k1 + k2 + k3 + k4))) := by
  rw [array64_split4 a xs k1 k2 k3 (by omega)]
  have hk4 : k4 ≤ (xs.drop (k1 + k2 + k3)).length := by simp only [List.length_drop]; omega
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3)))
    (xs.drop (k1 + k2 + k3)) k4 hk4,
    ptr_add_nat_bn, List.drop_drop,
    show 8 * (k1 + k2 + k3) + 8 * k4 = 8 * (k1 + k2 + k3 + k4) by omega]
  simp only [← sep_assoc]

private theorem array64_join5 (a : BitVec 64) (s1 s2 s3 s4 s5 : List (BitVec 64))
    (k1 k2 k3 k4 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3) (h4 : s4.length = k4) :
    (array64 a s1 ⋆
     array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) s5) =
      array64 a (s1 ++ s2 ++ s3 ++ s4 ++ s5) := by
  have h1234 := array64_join4 a s1 s2 s3 s4 k1 k2 k3 h1 h2 h3
  have hlen : (s1 ++ s2 ++ s3 ++ s4).length = k1 + k2 + k3 + k4 := by
    simp only [List.length_append, h1, h2, h3, h4]
  rw [array64_append, hlen, ← h1234]

private theorem array64_split7 (a : BitVec 64) (xs : List (BitVec 64))
    (k1 k2 k3 k4 k5 k6 : Nat) (hk : k1 + k2 + k3 + k4 + k5 + k6 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) ((xs.drop (k1 + k2 + k3)).take k4) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4)))
         ((xs.drop (k1 + k2 + k3 + k4)).take k5) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5)))
         ((xs.drop (k1 + k2 + k3 + k4 + k5)).take k6) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5 + k6)))
         (xs.drop (k1 + k2 + k3 + k4 + k5 + k6))) := by
  rw [array64_split6 a xs k1 k2 k3 k4 k5 (by omega)]
  have hk6 : k6 ≤ (xs.drop (k1 + k2 + k3 + k4 + k5)).length := by
    simp only [List.length_drop]; omega
  rw [array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5)))
    (xs.drop (k1 + k2 + k3 + k4 + k5)) k6 hk6,
    ptr_add_nat_bn, List.drop_drop,
    show 8 * (k1 + k2 + k3 + k4 + k5) + 8 * k6 = 8 * (k1 + k2 + k3 + k4 + k5 + k6) by omega]
  simp only [← sep_assoc]

private theorem array64_join7 (a : BitVec 64) (s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64))
    (k1 k2 k3 k4 k5 k6 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3)
    (h4 : s4.length = k4) (h5 : s5.length = k5) (h6 : s6.length = k6) :
    (array64 a s1 ⋆
     array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4))) s5 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5))) s6 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3 + k4 + k5 + k6))) s7) =
      array64 a (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) := by
  have h123456 := array64_join6 a s1 s2 s3 s4 s5 s6 k1 k2 k3 k4 k5 h1 h2 h3 h4 h5
  have hlen : (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length = k1 + k2 + k3 + k4 + k5 + k6 := by
    simp only [List.length_append, h1, h2, h3, h4, h5, h6]
  rw [array64_append, hlen, ← h123456]

private theorem nat_gcd_step (u v : Nat) : Nat.gcd v (u % v) = Nat.gcd u v := by
  rw [Nat.gcd_comm v (u % v), ← Nat.gcd_rec v u, Nat.gcd_comm]

private theorem bv64_hdr_sign_bit {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) &&& 1) =
      if z < 0 then 1#64 else 0#64 := by
  have h1 := (bv64_hdr_decode (neg := if z < 0 then 1 else 0) hn (by split <;> decide)).1
  change (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) &&& 1#64) = _
  rw [h1]; split <;> rfl

private theorem bv64_hdr_limbs {n : Nat} {z : Int} (hn : n < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * n + if z < 0 then 1 else 0) >>> 1) = BitVec.ofNat 64 n :=
  (bv64_hdr_decode (neg := if z < 0 then 1 else 0) hn (by split <;> decide)).2

private abbrev scratch7 (p : BitVec 64) (na nb : Nat)
    (s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)) : Mem 64 → Prop :=
  array64 p s1 ⋆
  array64 (p + BitVec.ofNat 64 (8 * na)) s2 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7

private abbrev scratch5 (p : BitVec 64) (maxn : Nat)
    (s1 s2 s3 s4 s5 : List (BitVec 64)) : Mem 64 → Prop :=
  array64 p s1 ⋆
  array64 (p + BitVec.ofNat 64 (8 * maxn)) s2 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
  array64 (p + BitVec.ofNat 64 (8 * (4 * maxn))) s5

private theorem sep_swap12 (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem bipool_at_repack_opt {pool : BitVec 64} {st : PoolState}
    {scr' : List (BitVec 64)} {Opt R : Mem 64 → Prop} {m : Mem 64}
    (hlen : scr'.length = st.scratch.length)
    (hm : (BiPool.LimbsAt pool st ⋆ Opt ⋆ array64 st.scratchPtr scr' ⋆ R) m) :
    (BiPool.At pool { st with scratch := scr' } ⋆ Opt ⋆ R) m := by
  have hL : BiPool.LimbsAt pool { st with scratch := scr' } = BiPool.LimbsAt pool st := by
    unfold BiPool.LimbsAt; dsimp only; rw [hlen]
  unfold BiPool.At; rw [hL]
  have h0 : (BiPool.LimbsAt pool st ⋆ (Opt ⋆ (array64 st.scratchPtr scr' ⋆ R))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 Opt (array64 st.scratchPtr scr')] at h0
  simpa only [sep_assoc] using h0

private theorem scr7_focus3 {L Opt S1 S2 S3 S4 S5 S6 S7 R : Mem 64 → Prop} :
    (L ⋆ Opt ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ S6 ⋆ S7) ⋆ R) =
    (L ⋆ S3 ⋆ Opt ⋆ (S1 ⋆ S2 ⋆ S4 ⋆ S5 ⋆ S6 ⋆ S7 ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_swap12 S2 S3, sep_swap12 S1 S3, sep_swap12 Opt S3]

private theorem scr7_focus4 {L Opt S1 S2 S3 S4 S5 S6 S7 R : Mem 64 → Prop} :
    (L ⋆ Opt ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ S6 ⋆ S7) ⋆ R) =
    (L ⋆ S4 ⋆ Opt ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S5 ⋆ S6 ⋆ S7 ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_swap12 S3 S4, sep_swap12 S2 S4, sep_swap12 S1 S4, sep_swap12 Opt S4]

private theorem scr7_focus5 {L Opt S1 S2 S3 S4 S5 S6 S7 R : Mem 64 → Prop} :
    (L ⋆ Opt ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ S6 ⋆ S7) ⋆ R) =
    (L ⋆ S5 ⋆ Opt ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S6 ⋆ S7 ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_swap12 S4 S5, sep_swap12 S3 S5, sep_swap12 S2 S5, sep_swap12 S1 S5, sep_swap12 Opt S5]

private theorem scr7_focus6 {L Opt S1 S2 S3 S4 S5 S6 S7 R : Mem 64 → Prop} :
    (L ⋆ Opt ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ S6 ⋆ S7) ⋆ R) =
    (L ⋆ S6 ⋆ Opt ⋆ (S1 ⋆ S2 ⋆ S3 ⋆ S4 ⋆ S5 ⋆ S7 ⋆ R)) := by
  simp only [sep_assoc]
  rw [sep_swap12 S5 S6, sep_swap12 S4 S6, sep_swap12 S3 S6, sep_swap12 S2 S6, sep_swap12 S1 S6,
    sep_swap12 Opt S6]

private theorem unpack_f1 {C0 C1 C2 C3 C4 Limbs S1 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs ⋆ S1 ⋆ Rest)) m) :
    (C0 ⋆ Limbs ⋆ S1 ⋆ ((C1 ⋆ C2 ⋆ C3 ⋆ C4) ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (S1 ⋆ Rest))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 C4 Limbs, sep_swap12 C3 Limbs, sep_swap12 C2 Limbs, sep_swap12 C1 Limbs,
    sep_swap12 C4 S1, sep_swap12 C3 S1, sep_swap12 C2 S1, sep_swap12 C1 S1] at h0
  simpa only [sep_assoc] using h0

private theorem unpack_f2 {C0 Limbs A PM Opt S2 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ A ⋆ (PM ⋆ Opt ⋆ S2 ⋆ Rest)) m) :
    (C0 ⋆ Limbs ⋆ S2 ⋆ (PM ⋆ Opt ⋆ A ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (A ⋆ (PM ⋆ (Opt ⋆ (S2 ⋆ Rest)))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 Opt S2, sep_swap12 PM S2, sep_swap12 A S2, sep_swap12 A PM, sep_swap12 A Opt] at h0
  simpa only [sep_assoc] using h0

private theorem unpack_f3_div {C0 Limbs B C1 C2 C3 C4 Opt A S3 S4 Tail : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ B ⋆ ((C1 ⋆ C2 ⋆ C3 ⋆ C4) ⋆ Opt ⋆ A ⋆ S3 ⋆ S4 ⋆ Tail)) m) :
    (A ⋆ B ⋆ S3 ⋆ S4 ⋆ ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ Opt ⋆ Tail)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (B ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Opt ⋆ (A ⋆ (S3 ⋆ (S4 ⋆ Tail))))))))))) m :=
    by simpa only [sep_assoc] using hm
  rw [sep_swap12 Opt A, sep_swap12 C4 A, sep_swap12 C3 A, sep_swap12 C2 A, sep_swap12 C1 A,
    sep_swap12 B A, sep_swap12 Limbs A, sep_swap12 C0 A,
    sep_swap12 Limbs B, sep_swap12 C0 B,
    sep_swap12 Opt S3, sep_swap12 C4 S3, sep_swap12 C3 S3, sep_swap12 C2 S3, sep_swap12 C1 S3,
    sep_swap12 Limbs S3, sep_swap12 C0 S3,
    sep_swap12 Opt S4, sep_swap12 C4 S4, sep_swap12 C3 S4, sep_swap12 C2 S4, sep_swap12 C1 S4,
    sep_swap12 Limbs S4, sep_swap12 C0 S4,
    sep_swap12 Limbs C1, sep_swap12 Limbs C2, sep_swap12 Limbs C3, sep_swap12 Limbs C4] at h0
  simpa only [sep_assoc] using h0

private theorem div_after_f {A B Q R_ L Opt Tail : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ Q ⋆ R_ ⋆ (L ⋆ Opt ⋆ Tail)) m) :
    (Q ⋆ (L ⋆ Opt ⋆ A ⋆ B ⋆ R_ ⋆ Tail)) m ∧
    (R_ ⋆ (L ⋆ Opt ⋆ A ⋆ B ⋆ Q ⋆ Tail)) m ∧
    (L ⋆ Opt ⋆ (A ⋆ B ⋆ Q ⋆ R_ ⋆ Tail)) m := by
  have h0 : (A ⋆ (B ⋆ (Q ⋆ (R_ ⋆ (L ⋆ (Opt ⋆ Tail)))))) m := by simpa only [sep_assoc] using hm
  have hclean := h0
  rw [sep_swap12 R_ L, sep_swap12 Q L, sep_swap12 B L, sep_swap12 A L,
    sep_swap12 R_ Opt, sep_swap12 Q Opt, sep_swap12 B Opt, sep_swap12 A Opt] at hclean
  have hq := hclean
  rw [sep_swap12 B Q, sep_swap12 A Q, sep_swap12 Opt Q, sep_swap12 L Q] at hq
  have hr := hclean
  rw [sep_swap12 Q R_, sep_swap12 B R_, sep_swap12 A R_, sep_swap12 Opt R_, sep_swap12 L R_] at hr
  exact ⟨by simpa only [sep_assoc] using hq,
    by simpa only [sep_assoc] using hr,
    by simpa only [sep_assoc] using hclean⟩

private theorem unpack_f3_gcd {C0 Limbs B C1 C2 C3 C4 A Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ Limbs ⋆ B ⋆ ((C1 ⋆ C2 ⋆ C3 ⋆ C4) ⋆ A ⋆ Rest)) m) :
    ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ (A ⋆ B ⋆ Rest)) m := by
  have h0 : (C0 ⋆ (Limbs ⋆ (B ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (A ⋆ Rest)))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 B C1, sep_swap12 B C2, sep_swap12 B C3, sep_swap12 B C4,
    sep_swap12 Limbs C1, sep_swap12 Limbs C2, sep_swap12 Limbs C3, sep_swap12 Limbs C4,
    sep_swap12 B A] at h0
  simpa only [sep_assoc] using h0

private noncomputable abbrev divmodPackRetExpr (pool remOut qNeg qPtr qLen rPtr rLen :
    Arg Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
    (pool, qNeg, qPtr, qLen, PUnit.unit) fun pq =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
    (Arg.var pq.fst, Arg.imm 0, PUnit.unit)) fun p0 =>
  Expr.jnz (Arg.var p0.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
    (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var pq.fst, PUnit.unit)) Blocks.nil)
      fun Js =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
      (remOut, Arg.imm 0, PUnit.unit)) fun p1 =>
    Expr.jnz (Arg.var p1.fst)
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
        (pool, Arg.imm 0, rPtr, rLen, PUnit.unit) fun pr =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool rfl)
        (Arg.var pr.fst, Arg.imm 0, PUnit.unit)) fun p2 =>
      Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
        (Expr.store (Arg.var pr.fst) remOut
          (Expr.jump Js.fst (Arg.var pr.fst, PUnit.unit))))
      (Expr.jump Js.fst (Arg.imm 1, PUnit.unit)))

private noncomputable abbrev gcdLoopExpr (pool pU pV pQ pR u0 v0 : Arg Val i64) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun puv =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
      (Arg.var puv.snd.fst, Arg.imm 0, PUnit.unit)) fun p_17 =>
    Expr.jnz (Arg.var p_17.fst)
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
        (pU, Arg.var puv.fst, pV, Arg.var puv.snd.fst, pQ, pR, PUnit.unit) fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
        (pR, Arg.var puv.snd.fst, PUnit.unit) fun p_18 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (pU, pV, Arg.var puv.snd.fst, PUnit.unit) fun _ =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (pV, pR, Arg.var p_18.fst, PUnit.unit) fun _ =>
      Expr.jump Js.fst (Arg.var puv.snd.fst, Arg.var p_18.fst, PUnit.unit))
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
        (pool, Arg.imm 0, pU, Arg.var puv.fst, PUnit.unit) fun pr =>
      Expr.ret (Arg.var pr.fst, PUnit.unit)))
    Blocks.nil) fun Js => Expr.jump Js.fst (u0, v0, PUnit.unit)

private theorem inline_mag_join_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {z : Int}
    (hneg : encodeInline z >>> 63#64 = if z < 0 then 1#64 else 0#64)
    (hmag : (if z < 0 then 0#64 - (encodeInline z >>> 1#64 ||| encodeInline z &&& biSignBit)
      else encodeInline z >>> 1#64 ||| encodeInline z &&& biSignBit).toNat = z.natAbs) :
    ∀ (J : Cont [i64]),
      (∀ (xs : Tup Val [i64]) (m_1 : Mem 64), m_1 = m ∧ xs.fst.toNat = z.natAbs → J xs m_1) →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
            (Arg.var (encodeInline z >>> 63#64), Arg.imm 0, PUnit.unit)) fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ (Op.mk (OpCode.sub (Ty.bits 64))
                (Arg.imm 0, Arg.var ((encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)),
                  PUnit.unit)) fun p =>
              Expr.jump J (Arg.var p.fst, PUnit.unit))
            (Expr.jump J (Arg.var ((encodeInline z >>> 1#64) ||| (encodeInline z &&& biSignBit)),
              PUnit.unit))) m := by
  intro J hJ
  sym =>
    fsteps
    · ftactic =>
        have hne0 : ¬ encodeInline z >>> 63#64 = 0#64 := by assumption
        have hlt : z < 0 := by
          by_cases h : z < 0
          · exact h
          · rw [hneg] at hne0; simp only [h, ↓reduceIte] at hne0
            exact False.elim (hne0 trivial)
        exact ⟨rfl, by
          change (0#64 - ((encodeInline z >>> 1#64) |||
            (encodeInline z &&& biSignBit))).toNat = z.natAbs
          simpa only [hlt, ↓reduceIte] using hmag⟩
    · ftactic =>
        have heq0 : encodeInline z >>> 63#64 = 0#64 := by assumption
        have hnn : ¬ z < 0 := fun h => by
          rw [hneg] at heq0; simp only [h, ↓reduceIte] at heq0
          exact absurd heq0 (by decide)
        exact ⟨rfl, by
          change ((encodeInline z >>> 1#64) |||
            (encodeInline z &&& biSignBit)).toNat = z.natAbs
          simpa only [hnn, ↓reduceIte] using hmag⟩

/-- Shared tail helper for `bi_divmod`: packs `qBuf` & optional `rBuf`, stores `*rem_out`,
and rejoins the 7-slice scratch buffer. -/
private theorem wp_divmod_pack_ret {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool remOut oldRem qNeg qPtr rPtr : BitVec 64}
    {st : PoolState} {za zb : Int} {qLen rLen : Nat}
    {s1 s2 s3 s4 s5 s6 s7 qXs rXs : List (BitVec 64)}
    {R Rq Rr : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hbNe0 : zb ≠ 0)
    (hqNeg : qNeg = 0#64 ∨ qNeg = 1#64)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (hs1 : s1.length = biLimbs za) (hs2 : s2.length = biLimbs zb)
    (hs3 : s3.length = biLimbs za) (hs4 : s4.length = biLimbs zb)
    (hs5 : s5.length = biLimbs za + 1) (hs6 : s6.length = biLimbs zb)
    (hs7 : 3 * biLimbs za + 3 * biLimbs zb + 1 + s7.length = st.scratch.length)
    (hqLenLe : qLen ≤ qXs.length) (hqLenLt : qLen < 2 ^ 64)
    (hrLenLe : rLen ≤ rXs.length) (hrLenLt : rLen < 2 ^ 64)
    (hqVal : (if qNeg = 0#64 then (limbsVal (qXs.take qLen) : Int)
        else -(limbsVal (qXs.take qLen) : Int)) = za.ediv zb)
    (hrVal : (limbsVal (rXs.take rLen) : Int) = za.emod zb)
    (hSplitQ : ∀ m', (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
        scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) s1 s2 s3 s4 s5 s6 s7 ⋆ R) m' →
        (BiPool.LimbsAt pool st ⋆ array64 qPtr qXs ⋆ optCell64 remOut oldRem ⋆ Rq) m')
    (hRejoinQ : ∀ st1 m' w,
        (BiPool.LimbsAt pool st1 ⋆ array64 qPtr qXs ⋆ optCell64 remOut w ⋆ Rq) m' →
        (BiPool.LimbsAt pool st1 ⋆ optCell64 remOut w ⋆
         scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) s1 s2 s3 s4 s5 s6 s7 ⋆ R) m')
    (hSplitR : ∀ st1 m' w,
        (BiPool.LimbsAt pool st1 ⋆ array64 qPtr qXs ⋆ optCell64 remOut w ⋆ Rq) m' →
        (BiPool.LimbsAt pool st1 ⋆ array64 rPtr rXs ⋆ optCell64 remOut w ⋆ Rr) m')
    (hRejoinR : ∀ st2 m' w,
        (BiPool.LimbsAt pool st2 ⋆ array64 rPtr rXs ⋆ optCell64 remOut w ⋆ Rr) m' →
        (BiPool.LimbsAt pool st2 ⋆ optCell64 remOut w ⋆
         scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) s1 s2 s3 s4 s5 s6 s7 ⋆ R) m')
    (hm : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
        scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) s1 s2 s3 s4 s5 s6 s7 ⋆ R) m)
    (hQ : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (divmodPackRetExpr (.var pool) (.var remOut) (.var qNeg) (.var qPtr)
      (.var (BitVec.ofNat 64 qLen)) (.var rPtr) (.var (BitVec.ofNat 64 rLen))) m := by
  let na := biLimbs za; let nb := biLimbs zb
  have hwf3 := hwf.2.2
  have hqLim : biLimbs (za.ediv zb) ≤ na := biLimbs_ediv_le za zb hbNe0
  have hrLim : biLimbs (za.emod zb) ≤ nb := biLimbs_emod_le za zb hbNe0
  have hqMax : biLimbs (za.ediv zb) < biMaxLimbs := by
    unfold biOpLimbLimit at hnaLim; unfold biMaxLimbs; omega
  have hrMax : biLimbs (za.emod zb) < biMaxLimbs := by
    unfold biOpLimbLimit at hnbLim; unfold biMaxLimbs; omega
  have hqToNat : (BitVec.ofNat 64 qLen).toNat = qLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLenLt]
  have hrToNat : (BitVec.ofNat 64 rLen).toNat = rLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLenLt]
  have hfree' : na + nb + 2 ≤ st.limbs.length - st.len := hfree
  obtain ⟨scr', hscr'Def⟩ : ∃ l, l = s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 := ⟨_, rfl⟩
  have hscr'Len : scr'.length = st.scratch.length := by
    rw [hscr'Def]; simp only [List.length_append, hs1, hs2, hs3, hs4, hs5, hs6]; omega
  have hjn' : scratch7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 = array64 st.scratchPtr scr' := by
    have hjn := array64_join7 st.scratchPtr s1 s2 s3 s4 s5 s6 s7 na nb na nb (na + 1) nb
      hs1 hs2 hs3 hs4 hs5 hs6
    rw [show na + nb + na = 2 * na + nb by omega,
      show 2 * na + nb + nb = 2 * na + 2 * nb by omega,
      show 2 * na + 2 * nb + (na + 1) = 3 * na + 2 * nb + 1 by omega,
      show 3 * na + 2 * nb + 1 + nb = 3 * na + 3 * nb + 1 by omega, ← hscr'Def] at hjn
    exact hjn
  have hmQ := hSplitQ m hm
  refine wp_call_spec hPack ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qXs, optCell64 remOut oldRem ⋆ Rq, hwf, hqNeg, by rw [hqToNat]; exact hqLenLe,
    by rw [hqToNat, hqVal]; exact hqMax,
    by rw [hqToNat, hqVal]; unfold PoolState.freeLimbs; omega,
    by simpa only [sep_assoc] using hmQ, ?_⟩
  dsimp only
  intro qh st1 m1 hwf1 hExt1 hlen1 hscr1 hqNe hqDen hm1
  rw [hqToNat, hqVal] at hlen1 hqDen
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64]) (fun _ m' => Q (qh, ()) m') (fun _ _ _ h => h) ?_
      intro J hJ
      sym =>
        fsteps
        · ftactic =>
            have hremNe : remOut ≠ 0#64 := hc
            have h00 : ((0 : BitVec 64) = 0#64) = True := by decide
            have hm1R := hSplitR st1 m1 oldRem (by simpa only [sep_assoc] using hm1)
            refine wp_call_spec hPack ?_
            dsimp only [vals, Arg.val]
            refine ⟨st1, rXs, optCell64 remOut oldRem ⋆ Rr, hwf1, Or.inl rfl,
              by rw [hrToNat]; exact hrLenLe,
              by simp only [hrToNat, hrVal, h00, ↓reduceIte]; exact hrMax,
              by simp only [hrToNat, hrVal, h00, ↓reduceIte]
                 unfold PoolState.freeLimbs
                 have h1 := hExt1.2.2.1; have h2 := hwf.1; omega,
              by simpa only [sep_assoc] using hm1R, ?_⟩
            dsimp only
            intro rh st2 m2 hwf2 hExt2 hlen2 hscr2 hrNe hrDen hm2
            simp only [hrToNat, hrVal, h00, ↓reduceIte] at hlen2 hrDen
            unfold optCell64 at hm2
            simp only [hremNe, ↓reduceIte] at hm2
            sym =>
              fsteps
              ftactic =>
                rename_i m3 hm3
                have hm3Opt : (BiPool.LimbsAt pool st2 ⋆ array64 rPtr rXs ⋆
                    optCell64 remOut rh ⋆ Rr) m3 := by
                  unfold optCell64; simp only [hremNe, ↓reduceIte]
                  simpa only [sep_assoc] using hm3
                have hm3Full := hRejoinR st2 m3 rh hm3Opt
                let st'' : PoolState := { st2 with scratch := scr' }
                have hExt12 : st.Extends st2 := PoolState.Extends.trans hExt1 hExt2
                have hwf'' : st''.Wf :=
                  ⟨hwf2.1, hwf2.2.1, by dsimp only [st'']; rw [hscr'Len]; exact hwf3⟩
                have hExt'' : st.Extends st'' :=
                  ⟨hExt12.1, hExt12.2.1, hExt12.2.2.1, by dsimp only [st'']; exact hscr'Len,
                   hExt12.2.2.2.2.1, hExt12.2.2.2.2.2⟩
                have hExt2'' : st2.Extends st'' :=
                  ⟨rfl, rfl, rfl, by dsimp only [st'']; rw [hscr'Len, hscr2, hscr1],
                   Nat.le_refl _, rfl⟩
                have hqDen'' : BigInt.Denotes st'' qh (za.ediv zb) :=
                  BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExt2'') hqDen
                have hrDen'' : BigInt.Denotes st'' rh (za.emod zb) :=
                  BigInt.Denotes.mono hExt2'' hrDen
                apply hQ qh rh st'' m3 hwf'' hExt''
                  (by dsimp only [st'']; simp only [hremNe, ↓reduceIte]
                      change _ ≤ st.len + (na + nb + 2); omega)
                  hqNe hqDen'' (fun _ => ⟨hrNe, hrDen''⟩) ?_
                rw [hjn', ← hExt12.2.1] at hm3Full
                exact bipool_at_repack_opt (hscr'Len.trans hExt12.2.2.2.1.symm) hm3Full
        · ftactic =>
            have hrem0 : remOut = 0#64 := hc
            have hm1Full := hRejoinQ st1 m1 oldRem (by simpa only [sep_assoc] using hm1)
            let st'' : PoolState := { st1 with scratch := scr' }
            have hwf'' : st''.Wf :=
              ⟨hwf1.1, hwf1.2.1, by dsimp only [st'']; rw [hscr'Len]; exact hwf3⟩
            have hExt'' : st.Extends st'' :=
              ⟨hExt1.1, hExt1.2.1, hExt1.2.2.1, by dsimp only [st'']; exact hscr'Len,
               hExt1.2.2.2.2.1, hExt1.2.2.2.2.2⟩
            have hExt1'' : st1.Extends st'' :=
              ⟨rfl, rfl, rfl, by dsimp only [st'']; rw [hscr'Len, hscr1], Nat.le_refl _, rfl⟩
            have hqDen'' : BigInt.Denotes st'' qh (za.ediv zb) :=
              BigInt.Denotes.mono hExt1'' hqDen
            apply hQ qh oldRem st'' m1 hwf'' hExt''
              (by dsimp only [st'']; simp only [hrem0, ↓reduceIte]
                  change _ ≤ st.len + (na + 1); omega) hqNe hqDen''
              (fun h => absurd hrem0 h) ?_
            rw [hjn', ← hExt1.2.1] at hm1Full
            exact bipool_at_repack_opt (hscr'Len.trans hExt1.2.2.2.1.symm) hm1Full

private noncomputable def biDivModGeneralWorkExpr
    (pool a b remOut naBv nbBv pA pB pQ pR pTq pTr : Arg Val i64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
    (pool, a, pA, PUnit.unit) fun p_22 =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
    (pool, b, pB, PUnit.unit) fun p_23 =>
  Expr.let_ (Op.mk (OpCode.and (Ty.bits 64))
    (Arg.var p_22.fst, Arg.imm 1, PUnit.unit)) fun p_24 =>
  Expr.let_ (Op.mk (OpCode.and (Ty.bits 64))
    (Arg.var p_23.fst, Arg.imm 1, PUnit.unit)) fun p_25 =>
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
    (pA, naBv, pB, nbBv, pQ, pR, PUnit.unit) fun _ =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
    (pQ, naBv, PUnit.unit) fun p_26 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
    (pR, nbBv, PUnit.unit) fun p_27 =>
  Expr.let_ (Op.mk (OpCode.xor (Ty.bits 64))
    (Arg.var p_24.fst, Arg.var p_25.fst, PUnit.unit)) fun p_28 =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    divmodPackRetExpr pool remOut (.var p_28.fst) pQ
      (.var p_26.fst) pR (.var p_27.fst)) Blocks.nil) fun JsOuter =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
    (Arg.var p_24.fst, Arg.imm 0, PUnit.unit)) fun p_29 =>
  Expr.jnz (Arg.var p_29.fst)
    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool rfl)
      (Arg.var p_27.fst, Arg.imm 0, PUnit.unit)) fun p_30 =>
    Expr.jnz (Arg.var p_30.fst)
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
        (pQ, Arg.var p_26.fst, pTq, PUnit.unit) fun p_31 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
        (pB, nbBv, pR, Arg.var p_27.fst, pTr, PUnit.unit) fun p_32 =>
      divmodPackRetExpr pool remOut (.var p_28.fst) pTq
        (.var p_31.fst) pTr (.var p_32.fst))
      (Expr.jump JsOuter.fst PUnit.unit))
    (Expr.jump JsOuter.fst PUnit.unit)

/-- Residual expression for the general multi-limb path of `bi_divmod`. -/
private noncomputable abbrev biDivModGeneralExpr (pool a b remOut : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i64]) "bi_limb_len"
    (Arg.var pool, Arg.var a, PUnit.unit) fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "bi_limb_len"
      (Arg.var pool, Arg.var b, PUnit.unit) fun p_1 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
      (Arg.var p.fst, Arg.imm 268435455, PUnit.unit)) fun p_2 =>
    Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
        (Arg.var p_1.fst, Arg.imm 268435455, PUnit.unit)) fun p_3 =>
      Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
        (Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
          (Arg.imm 3, Arg.var p.fst, PUnit.unit)) fun p_4 =>
        Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
          (Arg.imm 3, Arg.var p_1.fst, PUnit.unit)) fun p_5 =>
        Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
          (Arg.var p_4.fst, Arg.var p_5.fst, PUnit.unit)) fun p_6 =>
        Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
          (Arg.var p_6.fst, Arg.imm 1, PUnit.unit)) fun p_7 =>
        Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
          (Arg.var pool, Arg.imm 32, PUnit.unit)) fun p_8 =>
        Expr.load (Ty.bits 64) (Arg.var p_8.fst) fun ld =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
          (Arg.var p_7.fst, Arg.var ld, PUnit.unit)) fun p_9 =>
        Expr.jnz (Arg.var p_9.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
          (Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var pool, Arg.imm 24, PUnit.unit)) fun p_10 =>
          Expr.load (Ty.bits 64) (Arg.var p_10.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p.fst, Arg.imm 8, PUnit.unit)) fun p_11 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var ld, Arg.var p_11.fst, PUnit.unit)) fun p_12 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p_1.fst, Arg.imm 8, PUnit.unit)) fun p_13 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_12.fst, Arg.var p_13.fst, PUnit.unit)) fun p_14 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p.fst, Arg.imm 8, PUnit.unit)) fun p_15 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_14.fst, Arg.var p_15.fst, PUnit.unit)) fun p_16 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p_1.fst, Arg.imm 8, PUnit.unit)) fun p_17 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_16.fst, Arg.var p_17.fst, PUnit.unit)) fun p_18 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.var p.fst, Arg.imm 8, PUnit.unit)) fun p_19 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_18.fst, Arg.var p_19.fst, PUnit.unit)) fun p_20 =>
          Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.imm 1, Arg.imm 8, PUnit.unit)) fun p_21a =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var p_20.fst, Arg.var p_21a.fst, PUnit.unit)) fun p_21 =>
          biDivModGeneralWorkExpr (.var pool) (.var a) (.var b) (.var remOut)
            (.var p.fst) (.var p_1.fst) (.var ld) (.var p_12.fst) (.var p_14.fst)
            (.var p_16.fst) (.var p_18.fst) (.var p_21.fst))))

private theorem bi_divmod_nonneg_pack_wp {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool remOut oldRem qNeg : BitVec 64}
    {st : PoolState} {za zb : Int} {qLen rLen : Nat}
    {aBuf bBuf qBuf rBuf s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hbNe0 : zb ≠ 0)
    (hqBit : qNeg = 0#64 ∨ qNeg = 1#64)
    (hqSignEq : ∀ m : Nat, (if qNeg = 0#64 then (m : Int) else -(m : Int)) =
      (if (za < 0) ≠ (zb < 0) then -(m : Int) else (m : Int)))
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (haLen : aBuf.length = biLimbs za) (hbLen : bBuf.length = biLimbs zb)
    (hqLen : qBuf.length = biLimbs za) (hrLen : rBuf.length = biLimbs zb)
    (hs5 : s5.length = biLimbs za + 1) (hs6 : s6.length = biLimbs zb)
    (hs7 : 3 * biLimbs za + 3 * biLimbs zb + 1 + s7.length = st.scratch.length)
    (hqLenLe : qLen ≤ biLimbs za) (hrLenLe : rLen ≤ biLimbs zb)
    (hqLenVal : limbsVal (qBuf.take qLen) = za.natAbs / zb.natAbs)
    (hrLenVal : limbsVal (rBuf.take rLen) = za.natAbs % zb.natAbs)
    (hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0))
    (hm4Clean : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
      scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) aBuf bBuf qBuf rBuf s5 s6 s7 ⋆ R) m4)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb
    wp Γ Q X (divmodPackRetExpr (.var pool) (.var remOut) (.var qNeg)
      (.var (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)))) (.var (BitVec.ofNat 64 qLen))
      (.var (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)))) (.var (BitVec.ofNat 64 rLen)))
      m4 := by
  let na := biLimbs za; let nb := biLimbs zb
  let ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  let Rq0 := array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  let Rr0 := array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  refine wp_divmod_pack_ret
    (s1 := aBuf) (s2 := bBuf) (s3 := qBuf) (s4 := rBuf)
    (s5 := s5) (s6 := s6) (s7 := s7) (qXs := qBuf) (rXs := rBuf)
    (Rq := Rq0) (Rr := Rr0)
    hPack hwf hbNe0 hqBit hnaLim hnbLim hfree
    haLen hbLen hqLen hrLen hs5 hs6 hs7
    (le_of_le_eq hqLenLe hqLen)
    (lt_pow64_of_le_limit hqLenLe hnaLim)
    (le_of_le_eq hrLenLe hrLen)
    (lt_pow64_of_le_limit hrLenLe hnbLim)
    (by rw [hqLenVal, hqSignEq]; simpa only [hnot, ↓reduceIte] using hediv.symm)
    (by rw [hrLenVal]; simpa only [hnot, ↓reduceIte] using hemod.symm)
    (fun _ hm' => by dsimp only [Rq0]; unfold scratch7 at hm'; rwa [scr7_focus3] at hm')
    (fun _ _ _ hm' => by dsimp only [Rq0] at hm'; unfold scratch7; rwa [scr7_focus3])
    (fun _ _ _ hm' => by
      dsimp only [Rq0] at hm'; dsimp only [Rr0]
      rwa [← scr7_focus3, scr7_focus4] at hm')
    (fun _ _ _ hm' => by dsimp only [Rr0] at hm'; unfold scratch7; rwa [scr7_focus4])
    hm4Clean hOk

private theorem bi_divmod_neg_adjust_wp {Γ : Env}
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool remOut oldRem : BitVec 64}
    {st : PoolState} {za zb : Int} {qLen rLen : Nat}
    {aBuf bBuf qBuf rBuf s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (haNeg : za < 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (haLen : aBuf.length = biLimbs za) (hbLen : bBuf.length = biLimbs zb)
    (hqLen : qBuf.length = biLimbs za) (hrLen : rBuf.length = biLimbs zb)
    (hs5 : s5.length = biLimbs za + 1) (hs6 : s6.length = biLimbs zb)
    (hs7 : 3 * biLimbs za + 3 * biLimbs zb + 1 + s7.length = st.scratch.length)
    (hbVal : limbsVal (bBuf.take (biLimbs zb)) = zb.natAbs)
    (hqLenLe : qLen ≤ biLimbs za) (hrLenLe : rLen ≤ biLimbs zb)
    (hqLenVal : limbsVal (qBuf.take qLen) = za.natAbs / zb.natAbs)
    (hrLenVal : limbsVal (rBuf.take rLen) = za.natAbs % zb.natAbs)
    (hrNe0 : za.natAbs % zb.natAbs ≠ 0)
    (hm4Clean : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
      scratch7 st.scratchPtr (biLimbs za) (biLimbs zb) aBuf bBuf qBuf rBuf s5 s6 s7 ⋆ R) m4)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb
    let pB := st.scratchPtr + BitVec.ofNat 64 (8 * na)
    let pQ := st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))
    let pR := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))
    let pTq := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))
    let pTr := st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))
    let qNegBv : BitVec 64 := 1#64 ^^^ (if zb < 0 then 1#64 else 0#64)
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
        (Arg.var pQ, Arg.var (BitVec.ofNat 64 qLen), Arg.var pTq, PUnit.unit) fun p_31 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
        (Arg.var pB, Arg.var (BitVec.ofNat 64 nb), Arg.var pR,
         Arg.var (BitVec.ofNat 64 rLen), Arg.var pTr, PUnit.unit) fun p_32 =>
      divmodPackRetExpr (.var pool) (.var remOut) (.var qNegBv)
        (.var pTq) (.var p_31.fst) (.var pTr) (.var p_32.fst)) m4 := by
  dsimp only
  let na := biLimbs za; let nb := biLimbs zb
  let ⟨hqBit, hqSignEq⟩ := bi_qneg_bit za zb
  let ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  have hqLenToNat : (BitVec.ofNat 64 qLen).toNat = qLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_pow64_of_le_limit hqLenLe hnaLim)]
  have hrLenToNat : (BitVec.ofNat 64 rLen).toNat = rLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_pow64_of_le_limit hrLenLe hnbLim)]
  have hcond : za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 := ⟨haNeg, hrNe0⟩
  have hqNegEq : (1#64 : BitVec 64) ^^^ (if zb < 0 then 1#64 else 0#64) =
      (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
    simp only [haNeg, ↓reduceIte]
  refine wp_call_spec hAdd1 ?_
  dsimp only [vals, Arg.val]
  refine ⟨qBuf, s5,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
    array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
    by rw [hqLenToNat]; exact le_of_le_eq hqLenLe hqLen,
    by rw [hqLenToNat, hs5]; omega,
    by rw [hqLenToNat]; unfold biOpLimbLimit at hnaLim; omega,
    by
      unfold scratch7 at hm4Clean
      have h0 := hm4Clean; rw [scr7_focus3] at h0
      have h1 : (BiPool.LimbsAt pool st ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
           (optCell64 remOut oldRem ⋆ (array64 st.scratchPtr aBuf ⋆
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
             (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
               (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆
                 R))))))))) m4 := by simpa only [sep_assoc] using h0
      rw [sep_swap12 (array64 _ rBuf) (array64 _ s5),
        sep_swap12 (array64 _ bBuf) (array64 _ s5),
        sep_swap12 (array64 _ aBuf) (array64 _ s5),
        sep_swap12 (optCell64 remOut oldRem) (array64 _ s5),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ qBuf),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ s5)] at h1
      simpa only [sep_assoc] using h1, ?_⟩
  dsimp only
  intro tqBuf m5 htqLen htqTn htqVal hm5
  clear hm4Clean
  rw [hqLenToNat, hqLenVal] at htqTn htqVal ⊢
  refine wp_call_spec hSub ?_
  dsimp only [vals, Arg.val]
  refine ⟨bBuf, rBuf, s6,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
    array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) tqBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R,
    by rw [hnbToNat]; exact Nat.le_of_eq hbLen.symm,
    by rw [hrLenToNat]; exact le_of_le_eq hrLenLe hrLen,
    by rw [hnbToNat, hs6]; exact Nat.le_refl _,
    by rw [hnbToNat, hrLenToNat, hbVal, hrLenVal]
       exact Nat.le_of_lt (Nat.mod_lt _ (Int.natAbs_pos.mpr hbNe0)),
    by
      have h0 : (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) tqBuf ⋆
           (BiPool.LimbsAt pool st ⋆ (optCell64 remOut oldRem ⋆ (array64 st.scratchPtr aBuf ⋆
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
             (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
               (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆
                R))))))))) m5 := by simpa only [sep_assoc] using hm5
      rw [sep_swap12 (array64 _ aBuf) (array64 _ bBuf),
        sep_swap12 (optCell64 remOut oldRem) (array64 _ bBuf),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ bBuf),
        sep_swap12 (array64 _ tqBuf) (array64 _ bBuf),
        sep_swap12 (array64 _ qBuf) (array64 _ bBuf),
        sep_swap12 (array64 _ aBuf) (array64 _ rBuf),
        sep_swap12 (optCell64 remOut oldRem) (array64 _ rBuf),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ rBuf),
        sep_swap12 (array64 _ tqBuf) (array64 _ rBuf),
        sep_swap12 (array64 _ qBuf) (array64 _ rBuf),
        sep_swap12 (array64 _ aBuf) (array64 _ s6),
        sep_swap12 (optCell64 remOut oldRem) (array64 _ s6),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ s6),
        sep_swap12 (array64 _ tqBuf) (array64 _ s6),
        sep_swap12 (array64 _ qBuf) (array64 _ s6),
        sep_swap12 (array64 _ tqBuf) (BiPool.LimbsAt pool st),
        sep_swap12 (array64 _ qBuf) (BiPool.LimbsAt pool st),
        sep_swap12 (array64 _ tqBuf) (optCell64 remOut oldRem),
        sep_swap12 (array64 _ qBuf) (optCell64 remOut oldRem),
        sep_swap12 (array64 _ tqBuf) (array64 _ aBuf),
        sep_swap12 (array64 _ qBuf) (array64 _ aBuf)] at h0
      simpa only [sep_assoc] using h0, ?_⟩
  dsimp only
  intro trBuf m6 htrLen htrTn htrVal hm6
  clear hm5
  rw [hnbToNat, hrLenToNat, hbVal, hrLenVal] at htrTn htrVal ⊢
  rw [hqNegEq]
  let Rq1 := array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) trBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  let Rr1 := array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) tqBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  refine wp_divmod_pack_ret
    (s1 := aBuf) (s2 := bBuf) (s3 := qBuf) (s4 := rBuf)
    (s5 := tqBuf) (s6 := trBuf) (s7 := s7) (qXs := tqBuf) (rXs := trBuf)
    (Rq := Rq1) (Rr := Rr1)
    hPack hwf hbNe0 hqBit hnaLim hnbLim hfree
    haLen hbLen hqLen hrLen (htqLen.trans hs5) (htrLen.trans hs6) hs7
    (by omega)
    (by unfold biOpLimbLimit at hnaLim; omega)
    (by omega)
    (lt_pow64_of_le_limit (Nat.le_trans htrTn (Nat.le_of_eq hs6)) hnbLim)
    (by rw [htqVal, hqSignEq]
        have h1 := hediv
        rw [ite_eq_left_of_eq_true (a := za.natAbs / zb.natAbs + 1)
          (b := za.natAbs / zb.natAbs) (eq_true hcond)] at h1
        exact h1.symm)
    (by rw [htrVal]
        have h1 := hemod
        rw [ite_eq_left_of_eq_true (a := zb.natAbs - za.natAbs % zb.natAbs)
          (b := za.natAbs % zb.natAbs) (eq_true hcond)] at h1
        exact h1.symm)
    (fun _ hm' => by dsimp only [Rq1]; unfold scratch7 at hm'; rwa [scr7_focus5] at hm')
    (fun _ _ _ hm' => by dsimp only [Rq1] at hm'; unfold scratch7; rwa [scr7_focus5])
    (fun _ _ _ hm' => by
      dsimp only [Rq1] at hm'; dsimp only [Rr1]
      rwa [← scr7_focus5, scr7_focus6] at hm')
    (fun _ _ _ hm' => by dsimp only [Rr1] at hm'; unfold scratch7; rwa [scr7_focus6])
    (by
      have h0 : (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆
           (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) trBuf ⋆
            (BiPool.LimbsAt pool st ⋆ (optCell64 remOut oldRem ⋆
             (array64 st.scratchPtr aBuf ⋆
              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆
               (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) tqBuf ⋆
                (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆
                 R))))))))) m6 := by simpa only [sep_assoc] using hm6
      rw [sep_swap12 (array64 _ trBuf) (BiPool.LimbsAt pool st),
        sep_swap12 (array64 _ rBuf) (BiPool.LimbsAt pool st),
        sep_swap12 (array64 _ bBuf) (BiPool.LimbsAt pool st),
        sep_swap12 (array64 _ trBuf) (optCell64 remOut oldRem),
        sep_swap12 (array64 _ rBuf) (optCell64 remOut oldRem),
        sep_swap12 (array64 _ bBuf) (optCell64 remOut oldRem),
        sep_swap12 (array64 _ trBuf) (array64 _ aBuf),
        sep_swap12 (array64 _ rBuf) (array64 _ aBuf),
        sep_swap12 (array64 _ bBuf) (array64 _ aBuf),
        sep_swap12 (array64 _ trBuf) (array64 _ qBuf),
        sep_swap12 (array64 _ rBuf) (array64 _ qBuf),
        sep_swap12 (array64 _ trBuf) (array64 _ tqBuf)] at h0
      unfold scratch7; simpa only [sep_assoc] using h0) hOk

private theorem bi_divmod_general_work_wp {Γ : Env}
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b remOut oldRem naBv nbBv pB pQ pR pTq pTr : Val i64}
    {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (hscr : 3 * biLimbs za + 3 * biLimbs zb + 1 ≤ st.scratch.length)
    (hnaBv : naBv = BitVec.ofNat 64 (biLimbs za))
    (hnbBv : nbBv = BitVec.ofNat 64 (biLimbs zb))
    (hpBEq : pB = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8)
    (hpQEq : pQ = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8)
    (hpREq : pR = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8 + BitVec.ofNat 64 (biLimbs za) * 8)
    (hpTqEq : pTq = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8 + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8)
    (hpTrEq : pTr = st.scratchPtr + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8 + BitVec.ofNat 64 (biLimbs za) * 8 +
      BitVec.ofNat 64 (biLimbs zb) * 8 + BitVec.ofNat 64 (biLimbs za) * 8 + 1 * 8)
    (hm : (cell64 pool st.limbsPtr ⋆
      cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      array64 st.limbsPtr st.limbs ⋆
      array64 st.scratchPtr st.scratch ⋆
      optCell64 remOut oldRem ⋆ R) m)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (biDivModGeneralWorkExpr (.var pool) (.var a) (.var b) (.var remOut)
      (.var naBv) (.var nbBv) (.var st.scratchPtr) (.var pB) (.var pQ) (.var pR)
      (.var pTq) (.var pTr)) m := by
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnbPos : 0 < nb := biLimbs_pos_of_ne_zero hbNe0
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  have ⟨hqBit, hqSignEq⟩ := bi_qneg_bit za zb
  have ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
  have hnaToNat : naBv.toNat = na := by
    rw [hnaBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : nbBv.toNat = nb := by
    rw [hnbBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hsp7⟩ :
      ∃ s1 s2 s3 s4 s5 s6 s7,
        s1.length = na ∧ s2.length = nb ∧ s3.length = na ∧ s4.length = nb ∧
        s5.length = na + 1 ∧ s6.length = nb ∧
        3 * na + 3 * nb + 1 + s7.length = st.scratch.length ∧
        array64 st.scratchPtr st.scratch =
          scratch7 st.scratchPtr na nb s1 s2 s3 s4 s5 s6 s7 := by
    refine ⟨st.scratch.take na, (st.scratch.drop na).take nb,
      (st.scratch.drop (na + nb)).take na, (st.scratch.drop (2 * na + nb)).take nb,
      (st.scratch.drop (2 * na + 2 * nb)).take (na + 1),
      (st.scratch.drop (3 * na + 2 * nb + 1)).take nb,
      st.scratch.drop (3 * na + 3 * nb + 1),
      List.length_take_of_le (Nat.le_trans (by omega) hscr),
      take_len_of_add_le (Nat.le_trans (by omega) hscr),
      take_len_of_add_le (Nat.le_trans (by omega) hscr),
      take_len_of_add_le (Nat.le_trans (by omega) hscr),
      take_len_of_add_le (Nat.le_trans (by omega) hscr),
      take_len_of_add_le (by omega), add_drop_len hscr, ?_⟩
    have h := array64_split7 st.scratchPtr st.scratch na nb na nb (na + 1) nb (by omega)
    rw [show na + nb + na = 2 * na + nb by omega,
      show 2 * na + nb + nb = 2 * na + 2 * nb by omega,
      show 2 * na + 2 * nb + (na + 1) = 3 * na + 2 * nb + 1 by omega,
      show 3 * na + 2 * nb + 1 + nb = 3 * na + 3 * nb + 1 by omega] at h
    exact h
  have hlimA : na < 2 ^ 58 := lt_pow58_of_le_limit hnaLim
  have hlimB : nb < 2 ^ 58 := lt_pow58_of_le_limit hnbLim
  have hA8 : st.scratchPtr + BitVec.ofNat 64 na * (8 : BitVec 64) =
      st.scratchPtr + BitVec.ofNat 64 (8 * na) := by
    rw [show (8 : BitVec 64) = 8#64 by decide]; exact bv64_ptr_mul8 st.scratchPtr hlimA
  have hpB' : pB = st.scratchPtr + BitVec.ofNat 64 (8 * na) := by
    rw [hpBEq, show biLimbs za = na from rfl, hA8]
  have hpQ' : pQ = st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb)) := by
    rw [hpQEq, show biLimbs za = na from rfl, show biLimbs zb = nb from rfl, hA8,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := na) (k2 := nb) hlimA hlimB]
  have hpR' : pR = st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb)) := by
    rw [hpREq, show biLimbs za = na from rfl, show biLimbs zb = nb from rfl, hA8,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := na) (k2 := nb) hlimA hlimB,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := na + nb) (k2 := na) (by omega) hlimA]
    congr 2; omega
  have hpTq' : pTq = st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb)) := by
    rw [hpTqEq, show biLimbs za = na from rfl, show biLimbs zb = nb from rfl, hA8,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := na) (k2 := nb) hlimA hlimB,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := na + nb) (k2 := na) (by omega) hlimA,
      show BitVec.ofNat 64 (8 * (na + nb + na)) = BitVec.ofNat 64 (8 * (2 * na + nb))
        by congr 2; omega,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := 2 * na + nb) (k2 := nb) (by omega) hlimB]
    congr 2; omega
  have hpTr' : pTr = st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1)) := by
    rw [hpTrEq, show biLimbs za = na from rfl, show biLimbs zb = nb from rfl, hA8,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := na) (k2 := nb) hlimA hlimB,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := na + nb) (k2 := na) (by omega) hlimA,
      show BitVec.ofNat 64 (8 * (na + nb + na)) = BitVec.ofNat 64 (8 * (2 * na + nb))
        by congr 2; omega,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := 2 * na + nb) (k2 := nb) (by omega) hlimB,
      show BitVec.ofNat 64 (8 * (2 * na + nb + nb)) = BitVec.ofNat 64 (8 * (2 * na + 2 * nb))
        by congr 2; omega,
      show (1 : BitVec 64) * 8 = (8 : BitVec 64) from by decide,
      bv64_ptr_add_mul8 st.scratchPtr (k1 := 2 * na + 2 * nb) (k2 := na) (by omega) hlimA,
      bv64_ptr_add8 st.scratchPtr (2 * na + 2 * nb + na) (by omega)]
    congr 2; omega
  let poolMeta :=
    cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length)
  let scrTail :=
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7 ⋆ R
  dsimp only [biDivModGeneralWorkExpr]
  refine wp_call_spec hUnpack ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, za, s1,
    poolMeta ⋆ optCell64 remOut oldRem ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆ scrTail,
    hwf, hda, by omega,
    by
      rw [hsp7] at hm; unfold scratch7 at hm
      dsimp only [poolMeta, scrTail]
      have h0 : (cell64 pool st.limbsPtr ⋆
          (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
           cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
           cell64 (pool + 24#64) st.scratchPtr ⋆
           cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
           array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr s1 ⋆
           (optCell64 remOut oldRem ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆ scrTail))) m := by
        dsimp only [scrTail]
        have hm0 : (cell64 pool st.limbsPtr ⋆
            (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
              (cell64 (pool + 24#64) st.scratchPtr ⋆
               (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                (array64 st.limbsPtr st.limbs ⋆
                 (array64 st.scratchPtr s1 ⋆
                  ((array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) s2 ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 2 * nb))) s5 ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 2 * nb + 1))) s6 ⋆
                    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7) ⋆
                   (optCell64 remOut oldRem ⋆ R))))))))) m := by
          simpa only [sep_assoc] using hm
        rw [sep_swap12
          (_ ⋆ array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * na + 3 * nb + 1))) s7)
          (optCell64 remOut oldRem)] at hm0
        simpa only [sep_assoc] using hm0
      dsimp only [scrTail] at h0
      simpa only [sep_assoc] using unpack_f1 h0, ?_⟩
  intro aBuf m2 haLen haVal _ hm2
  refine wp_call_spec hUnpack ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, zb, s2,
    poolMeta ⋆ optCell64 remOut oldRem ⋆
    array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3 ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4 ⋆ scrTail,
    hwf, hdb, by omega,
    by rw [hpB']; simpa only [sep_assoc] using unpack_f2 (PM := poolMeta)
         (Opt := optCell64 remOut oldRem) (by simpa only [sep_assoc] using hm2), ?_⟩
  intro bBuf m3 hbLen hbVal hbTop hm3
  dsimp only; clear hm hm2; rw [hpB'] at hm3
  refine wp_call_spec hDiv ?_
  dsimp only [vals, Arg.val]
  refine ⟨aBuf, bBuf, s3, s4,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆ scrTail,
    by rw [hnaToNat]; exact hnaPos, by rw [hnbToNat]; exact hnbPos,
    by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
    by rw [hnaToNat]; omega, by rw [hnbToNat]; omega,
    by rw [hnbToNat]; exact hbTop hnbPos,
    by rw [hpB', hpQ', hpR']; unfold BiPool.LimbsAt; dsimp only [poolMeta] at hm3
       simpa only [sep_assoc] using unpack_f3_div (C1 := cell64 (pool + 8#64) _)
         (C2 := cell64 (pool + 16#64) _) (C3 := cell64 (pool + 24#64) _)
         (C4 := cell64 (pool + 32#64) _) (Opt := optCell64 remOut oldRem)
         (A := array64 st.scratchPtr aBuf)
         (S3 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) s3)
         (S4 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) s4)
         (Tail := scrTail) (by simpa only [sep_assoc] using hm3), ?_⟩
  dsimp only
  intro qBuf rBuf m4 hqBufLen hrBufLen hqBufVal hrBufVal hm4
  clear hm3; rw [hpB', hpQ', hpR'] at hm4
  rw [hnaToNat, hnbToNat, haVal, hbVal] at hqBufVal hrBufVal
  have ⟨hm4Q, hm4R, hm4C⟩ := div_after_f (m := m4)
    (A := array64 st.scratchPtr aBuf)
    (B := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf)
    (Q := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf)
    (R_ := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf)
    (L := BiPool.LimbsAt pool st) (Opt := optCell64 remOut oldRem) (Tail := scrTail)
    (by simpa only [sep_assoc] using hm4)
  clear hm4
  refine wp_call_spec hTrim ?_
  dsimp only [vals, Arg.val]
  refine ⟨qBuf,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
    array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + nb))) rBuf ⋆ scrTail,
    by rw [hnaToNat]; omega, by rw [hpQ']; simpa only [sep_assoc] using hm4Q, ?_⟩
  refine wp_call_spec hTrim ?_
  dsimp only [vals, Arg.val]
  refine ⟨rBuf,
    BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
    array64 st.scratchPtr aBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) bBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nb))) qBuf ⋆ scrTail,
    by rw [hnbToNat]; omega, by rw [hpR']; simpa only [sep_assoc] using hm4R, ?_⟩
  rw [hnaToNat, hnbToNat]
  let qLen := trimLenLoop qBuf na; let rLen := trimLenLoop rBuf nb
  have hqLenLe : qLen ≤ na := trimLenLoop_le qBuf na
  have hrLenLe : rLen ≤ nb := trimLenLoop_le rBuf nb
  have hqLenVal : limbsVal (qBuf.take qLen) = za.natAbs / zb.natAbs := by
    rw [limbsVal_trimLenLoop qBuf na (by omega)]; exact hqBufVal
  have hrLenVal : limbsVal (rBuf.take rLen) = za.natAbs % zb.natAbs := by
    rw [limbsVal_trimLenLoop rBuf nb (by omega)]; exact hrBufVal
  have hqLenToNat : (BitVec.ofNat 64 qLen).toNat = qLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrLenToNat : (BitVec.ofNat 64 rLen).toNat = rLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hanegEq := bv64_hdr_sign_bit (z := za) hnaMax
  have hbnegEq := bv64_hdr_sign_bit (z := zb) hnbMax
  have hm4Clean : (BiPool.LimbsAt pool st ⋆ optCell64 remOut oldRem ⋆
      scratch7 st.scratchPtr na nb aBuf bBuf qBuf rBuf s5 s6 s7 ⋆ R) m4 := by
    unfold scratch7; dsimp only [scrTail] at hm4C; simpa only [sep_assoc] using hm4C
  clear hm4Q hm4R hm4C
  wp_unfold
  refine wp_join_group (ts := [])
    (fun _ m' => m' = m4 ∧ ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0)) ?_ ?_
  · rintro _ _ _ ⟨rfl, hnot⟩
    dsimp only [Blocks.get_here, lift2, Arg.val]
    rw [hpQ', hpR', hanegEq, hbnegEq]
    exact bi_divmod_nonneg_pack_wp hPack hwf hbNe0 hqBit hqSignEq
      hnaLim hnbLim hfree (haLen.trans hs1) (hbLen.trans hs2)
      (hqBufLen.trans hs3) (hrBufLen.trans hs4) hs5 hs6 hs7
      hqLenLe hrLenLe hqLenVal hrLenVal hnot hm4Clean hOk
  · intro J hJ
    wp_unfold
    rw [hanegEq]
    by_cases haNeg : za < 0
    · simp only [haNeg, ↓reduceIte]
      refine ⟨fun _ => ⟨fun hr0 => ?_, fun hr0 => ?_⟩, fun h1 => absurd h1 (by decide)⟩
      · have hrNe0 : za.natAbs % zb.natAbs ≠ 0 := by
          intro h0; apply hr0
          have hrZero : trimLenLoop rBuf nb = 0 :=
            (trimLenLoop_eq_zero_iff rBuf nb (by omega)).mpr (by rw [hrBufVal, h0])
          rw [hrZero]; rfl
        rw [hpB', hpQ', hpR', hpTq', hpTr', hnbBv, hbnegEq]
        exact bi_divmod_neg_adjust_wp hAdd1 hSub hPack hwf haNeg hbNe0
          hnaLim hnbLim hfree (haLen.trans hs1) (hbLen.trans hs2)
          (hqBufLen.trans hs3) (hrBufLen.trans hs4) hs5 hs6 hs7
          hbVal hqLenLe hrLenLe hqLenVal hrLenVal hrNe0 hm4Clean hOk
      · have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := by
          intro ⟨_, h2⟩
          have hrZero : rLen = 0 := by
            have := congrArg BitVec.toNat hr0
            rw [hrLenToNat] at this; exact this
          have hmod0 : za.natAbs % zb.natAbs = 0 := by rw [← hrLenVal, hrZero]; rfl
          exact h2 hmod0
        exact hJ () m4 ⟨rfl, hnot⟩
    · simp only [haNeg, ↓reduceIte]
      exact ⟨fun h1 => absurd rfl h1, fun _ => hJ () m4 ⟨rfl, fun ⟨h1, _⟩ => haNeg h1⟩⟩

/-- Private helper for the general multi-limb path of `bi_divmod`. -/
private theorem bi_divmod_general_wp {Γ : Env}
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b remOut oldRem : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs)
    (hscr : 3 * biLimbs za + 3 * biLimbs zb + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ optCell64 remOut oldRem ⋆ R) m)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then biLimbs za + 1 else biLimbs za + biLimbs zb + 2) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X (biDivModGeneralExpr pool a b remOut) m := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  refine wp_call_spec hLen ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, za, optCell64 remOut oldRem ⋆ R, hwf, hda, by simpa only [sep_assoc] using hm, ?_⟩
  refine wp_call_spec hLen ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, zb, optCell64 remOut oldRem ⋆ R, hwf, hdb, by simpa only [sep_assoc] using hm, ?_⟩
  sym =>
    fsteps
    · ftactic => exfalso; unfold biOpLimbLimit at hnaLim; c0_grind
    · ftactic => exfalso; unfold biOpLimbLimit at hnbLim; c0_grind
    · ftactic =>
        have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
             array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆
             optCell64 remOut oldRem ⋆ R)) m := by
          have h0 : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
              (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
               (cell64 (pool + 24#64) st.scratchPtr ⋆
                (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                 (array64 st.limbsPtr st.limbs ⋆ (array64 st.scratchPtr st.scratch ⋆
                  (optCell64 remOut oldRem ⋆ R)))))))) m := by
            unfold BiPool.At BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
          rw [sep_swap12 (cell64 (pool + 16#64) _) (cell64 (pool + 24#64) _),
            sep_swap12 (cell64 (pool + 8#64) _) (cell64 (pool + 24#64) _),
            sep_swap12 (cell64 pool _) (cell64 (pool + 24#64) _),
            sep_swap12 (cell64 (pool + 16#64) _) (cell64 (pool + 32#64) _),
            sep_swap12 (cell64 (pool + 8#64) _) (cell64 (pool + 32#64) _),
            sep_swap12 (cell64 pool _) (cell64 (pool + 32#64) _)] at h0
          simpa only [sep_assoc] using h0
        generalize hRdv : (cell64 pool st.limbsPtr ⋆
          cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆
          optCell64 remOut oldRem ⋆ R) = Rdv at hmBox
        clear hRdv
        sym =>
          fsteps
          ftactic =>
            clear hmBox Rdv
            unfold BiPool.At BiPool.LimbsAt at hm
            exact bi_divmod_general_work_wp hUnpack hDiv hTrim hAdd1 hSub hPack hwf
              hda hdb haNe0 hbNe0 hnaLim hnbLim hfree hscr rfl rfl rfl rfl rfl rfl rfl
              (by simpa only [sep_assoc] using hm) hOk

private theorem bi_divmod_inline_wp {Γ : Env}
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    {pool remOut aNeg bNeg amag bmag oldRem : Val i64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hbNe0 : zb ≠ 0)
    (hia : isInlineInt za)
    (hfree : 4 ≤ st.limbs.length - st.len)
    (haneg : aNeg = if za < 0 then 1#64 else 0#64)
    (hbneg : bNeg = if zb < 0 then 1#64 else 0#64)
    (hamagEq : amag.toNat = za.natAbs) (hbmagEq : bmag.toNat = zb.natAbs)
    (hqBit : ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 0#64 ∨
      ((if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64)) = 1#64)
    (hqSignEq : ∀ m : Nat, (if ((if za < 0 then 1#64 else 0#64) ^^^
        (if zb < 0 then 1#64 else 0#64)) = 0#64 then (m : Int) else -(m : Int)) =
      if ¬(za < 0) = (zb < 0) then -(m : Int) else (m : Int))
    (hediv : za.ediv zb = if ¬(za < 0) = (zb < 0) then
      -((if za < 0 ∧ ¬za.natAbs % zb.natAbs = 0
        then za.natAbs / zb.natAbs + 1 else za.natAbs / zb.natAbs : Nat) : Int)
      else ((if za < 0 ∧ ¬za.natAbs % zb.natAbs = 0
        then za.natAbs / zb.natAbs + 1 else za.natAbs / zb.natAbs : Nat) : Int))
    (hemod : za.emod zb =
      ((if za < 0 ∧ ¬za.natAbs % zb.natAbs = 0
        then zb.natAbs - za.natAbs % zb.natAbs else za.natAbs % zb.natAbs : Nat) : Int))
    (hm : (BiPool.At pool st ⋆ optCell64 remOut oldRem ⋆ R) m)
    (hOk : ∀ qh rh st' m',
      st'.Wf → st.Extends st' →
      st'.len ≤ st.len + (if remOut = 0#64 then 2 else 4) →
      qh ≠ 0#64 → BigInt.Denotes st' qh (za.ediv zb) →
      (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st' rh (za.emod zb)) →
      (BiPool.At pool st' ⋆ optCell64 remOut rh ⋆ R) m' → Q (qh, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.xor i64) (Arg.var aNeg, Arg.var bNeg, ())) fun p =>
      Expr.group (sig := [[i64, i64]])
        (fun _ => Blocks.cons (fun p_1 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_from_mag1"
            (Arg.var pool, Arg.var p.fst, Arg.var p_1.fst, ()) fun p =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p.fst, Arg.imm 0, ())) fun p_2 =>
          Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
              fun Js =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                (Arg.var remOut, Arg.imm 0, ())) fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_from_mag1"
                  (Arg.var pool, Arg.imm 0, Arg.var p_1.snd.fst, ()) fun p =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                  (Arg.var p.fst, Arg.imm 0, ())) fun p_3 =>
                Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0, ()))
                  (Expr.store (t := i64) (Arg.var p.fst) (Arg.var remOut)
                    (Expr.jump Js.fst ())))
                (Expr.jump Js.fst ())))
          Blocks.nil)
        fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
          (Arg.var aNeg, Arg.imm 0, ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
            (Arg.var (amag % bmag), Arg.imm 0, ())) fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (amag / bmag), Arg.imm 1, ())) fun p =>
            Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var bmag, Arg.var (amag % bmag), ())) fun p_1 =>
            Expr.jump Js.fst (Arg.var p.fst, Arg.var p_1.fst, ()))
            (Expr.jump Js.fst (Arg.var (amag / bmag), Arg.var (amag % bmag), ())))
          (Expr.jump Js.fst (Arg.var (amag / bmag), Arg.var (amag % bmag), ()))) m := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hbmagNe0 : bmag ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [hbmagEq] at this; exact hbNe0 (Int.natAbs_eq_zero.mp this)
  have hq0Nat : (amag / bmag).toNat = za.natAbs / zb.natAbs := by
    rw [BitVec.toNat_udiv, hamagEq, hbmagEq]
  have hr0Nat : (amag % bmag).toNat = za.natAbs % zb.natAbs := by
    rw [BitVec.toNat_umod, hamagEq, hbmagEq]
  have hqnEq : aNeg ^^^ bNeg =
      (if za < 0 then 1#64 else 0#64) ^^^ (if zb < 0 then 1#64 else 0#64) := by
    rw [haneg, hbneg]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64, i64])
        (fun mv m' => m' = m ∧
          mv.1.toNat = (if za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 then
            za.natAbs / zb.natAbs + 1 else za.natAbs / zb.natAbs) ∧
          mv.2.1.toNat = (if za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 then
            zb.natAbs - za.natAbs % zb.natAbs else za.natAbs % zb.natAbs)) ?_ ?_
      · rintro _ ⟨qMag, rVal, ⟨⟩⟩ m3 ⟨hm3, hqMagEq, hrValEq⟩
        subst m3; dsimp only [Blocks.get_here]
        refine wp_call_spec hMag1 ?_
        dsimp only [vals, Arg.val, lift2]
        unfold BiPool.At at hm
        refine ⟨st, array64 st.scratchPtr st.scratch ⋆ optCell64 remOut oldRem ⋆ R,
          hwf, by change (aNeg ^^^ bNeg) = 0#64 ∨ (aNeg ^^^ bNeg) = 1#64; rw [hqnEq]; exact hqBit,
          by unfold PoolState.freeLimbs; omega, by simpa only [sep_assoc] using hm, ?_⟩
        dsimp only
        intro qh st1 m4 hwf1' hExt1 hlen1 hscr1 hqNe hqDen hm4
        have hqZ : (if (aNeg ^^^ bNeg) = 0#64 then (qMag.toNat : Int) else -(qMag.toNat : Int)) =
            za.ediv zb := by
          rw [hqnEq, hqSignEq, hqMagEq]; exact hediv.symm
        have hqDen' : BigInt.Denotes st1 qh (za.ediv zb) := by
          change BigInt.Denotes st1 qh
            (if (aNeg ^^^ bNeg) = 0#64 then (qMag.toNat : Int) else -(qMag.toNat : Int)) at hqDen
          rwa [hqZ] at hqDen
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ m' => Q (qh, ()) m')
              (fun _ _ _ h => h) ?_
            intro J hJ
            sym =>
              fsteps
              · ftactic =>
                  have hremNe : remOut ≠ 0#64 := hc
                  refine wp_call_spec hMag1 ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨st1, array64 st.scratchPtr st.scratch ⋆ optCell64 remOut oldRem ⋆ R,
                    hwf1', Or.inl rfl,
                    by unfold PoolState.freeLimbs; have := hExt1.2.2.1; omega,
                    by simpa only [sep_assoc] using hm4, ?_⟩
                  dsimp only
                  intro rh st2 m5 hwf2' hExt2 hlen2 hscr2 hrNe hrDen hm5
                  simp only [hrValEq, ← hemod] at hrDen
                  unfold optCell64 at hm5; simp only [hremNe, ↓reduceIte] at hm5
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i m6 hm6
                      have hExt12 := PoolState.Extends.trans hExt1 hExt2
                      have hqDen2 := BigInt.Denotes.mono hExt2 hqDen'
                      refine hOk qh rh st2 m6 hwf2' hExt12
                        (by simp only [hremNe, ↓reduceIte]; omega)
                        hqNe hqDen2 (fun _ => ⟨hrNe, hrDen⟩) ?_
                      unfold BiPool.At optCell64
                      simp only [hremNe, ↓reduceIte]
                      rw [hExt12.2.1, hscr2, hscr1]; simpa only [sep_assoc] using hm6
              · ftactic =>
                  have hrem0 : remOut = 0#64 := hc
                  refine hOk qh oldRem st1 m4 hwf1' hExt1
                    (by simp only [hrem0, ↓reduceIte]; omega)
                    hqNe hqDen' (fun h => absurd hrem0 h) ?_
                  unfold BiPool.At; rw [hExt1.2.1, hscr1]; simpa only [sep_assoc] using hm4
      · intro J hJ
        sym =>
          fsteps
          · ftactic =>
              have hanegT : za < 0 := by
                by_cases h : za < 0
                · exact h
                · have hne : ¬ aNeg = 0#64 := by assumption
                  rw [haneg] at hne; simp only [h, ↓reduceIte] at hne
                  exact False.elim (hne trivial)
              have hr0Ne : za.natAbs % zb.natAbs ≠ 0 := by
                intro h0; apply hc
                apply BitVec.eq_of_toNat_eq; rw [hr0Nat, h0]; rfl
              have hcond : za < 0 ∧ za.natAbs % zb.natAbs ≠ 0 := ⟨hanegT, hr0Ne⟩
              have hq1 : (amag / bmag + 1#64).toNat = za.natAbs / zb.natAbs + 1 := by
                rw [BitVec.toNat_add, hq0Nat, show (1#64).toNat = 1 from rfl]
                unfold isInlineInt at hia
                have := Nat.div_le_self za.natAbs zb.natAbs
                rw [Nat.mod_eq_of_lt (by omega)]
              have hr1 : (bmag - amag % bmag).toNat = zb.natAbs - za.natAbs % zb.natAbs := by
                have hlt : (amag % bmag).toNat < bmag.toNat := by
                  rw [hr0Nat, hbmagEq]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr hbNe0)
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt)),
                  hbmagEq, hr0Nat]
              exact ⟨rfl, by simp only [hcond]; exact hq1,
                by simp only [hcond]; exact hr1⟩
          · ftactic =>
              have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := by
                intro ⟨_, h2⟩
                have := congrArg BitVec.toNat hc; rw [hr0Nat] at this; exact h2 this
              exact ⟨rfl, by simp only [hnot, ↓reduceIte]; exact hq0Nat,
                by simp only [hnot, ↓reduceIte]; exact hr0Nat⟩
          · ftactic =>
              have hnot : ¬ (za < 0 ∧ za.natAbs % zb.natAbs ≠ 0) := by
                intro ⟨h1, _⟩
                have heq : aNeg = 0#64 := by assumption
                rw [haneg] at heq; simp only [h1, ↓reduceIte] at heq
                exact absurd heq (by decide)
              exact ⟨rfl, by simp only [hnot, ↓reduceIte]; exact hq0Nat,
                by simp only [hnot, ↓reduceIte]; exact hr0Nat⟩

/-! ## 15. `bi_divmod_wp` -/

public section

theorem bi_divmod_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAdd1 : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, biDivModSpec xs m Q X → Func.wp Γ bi_divmod.body xs m Q X := by
  rintro ⟨pool, a, b, remOut, ⟨⟩⟩ m Q X
    ⟨st, za, zb, oldRem, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hZero, hOk⟩
  let na := biLimbs za; let nb := biLimbs zb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : na + nb + 2 ≤ st.limbs.length - st.len := hfree
  dsimp only [Func.wp, bi_divmod, bi_divmod_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact hZero ((BigInt.Denotes.eq_one_iff hdb).mp hc)
    · ftactic =>
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; c0_grind
        have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp hc
        have hden0 : BigInt.Denotes st 1#64 (za.ediv zb) := by
          rw [ha0]; change BigInt.Denotes st 1#64 (0 / zb); rw [Int.zero_ediv]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
        have hrem0 : BigInt.Denotes st 1#64 (za.emod zb) := by
          rw [ha0]; change BigInt.Denotes st 1#64 (0 % zb); rw [Int.zero_emod]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
        refine wp_join_group (ts := []) (fun _ m' =>
            ∃ rh, (remOut ≠ 0#64 → rh ≠ 0#64 ∧ BigInt.Denotes st rh (za.emod zb)) ∧
              (BiPool.At pool st ⋆ optCell64 remOut rh ⋆ R) m') ?_ ?_
        · rintro _ ⟨⟩ m1 ⟨rh, hrh, hm1⟩
          dsimp only [Blocks.get_here]
          sym =>
            fsteps
            ftactic =>
              exact hOk hbNe0 1#64 rh st m1 hwf (PoolState.Extends.refl st) (by split <;> omega)
                (by decide) hden0 hrh hm1
        · intro J hJ
          sym =>
            fsteps
            · ftactic =>
                have hne : remOut ≠ 0#64 := hc
                unfold optCell64 at hm; simp only [hne, ↓reduceIte] at hm
                sym =>
                  fsteps
                  ftactic =>
                    rename_i m1 hm1
                    refine ⟨1#64, fun _ => ⟨by decide, hrem0⟩, ?_⟩
                    unfold optCell64; simp only [hne, ↓reduceIte]
                    simpa only [sep_assoc] using hm1
            · ftactic => exact ⟨oldRem, fun h => absurd hc h, hm⟩
    · ftactic =>
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; c0_grind
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; c0_grind
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by c0_grind
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        have hna1 : na = 1 := by
          change biLimbs za = 1; rw [biLimbs_inline hia]; simp only [haNe0, ↓reduceIte]
        have hnb1 : nb = 1 := by
          change biLimbs zb = 1; rw [biLimbs_inline hib]; simp only [hbNe0, ↓reduceIte]
        have ⟨hqBit, hqSignEq⟩ := bi_qneg_bit za zb
        have ⟨hediv, hemod⟩ := int_ediv_emod_of_mag za zb hbNe0
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have ⟨haneg, hamag⟩ := bv64_inline_mag hia
            have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
            refine wp_join_group (ts := [i64])
              (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
            · rintro _ ⟨amag, ⟨⟩⟩ m1 ⟨hm1, hamagEq⟩
              subst m1; dsimp only [Blocks.get_here]
              refine wp_join_group (ts := [i64])
                (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
              · rintro _ ⟨bmag, ⟨⟩⟩ m2 ⟨hm2, hbmagEq⟩
                subst m2; dsimp only [Blocks.get_here]
                have hbmagNe0 : bmag ≠ 0#64 := by
                  intro h0; have := congrArg BitVec.toNat h0
                  rw [hbmagEq] at this; exact hbNe0 (Int.natAbs_eq_zero.mp this)
                refine wp_udiv_of hbmagNe0 ?_
                refine wp_urem_of hbmagNe0 ?_
                exact bi_divmod_inline_wp hMag1 hwf hbNe0 hia (by omega) haneg hbneg hamagEq hbmagEq
                  hqBit hqSignEq hediv hemod hm (fun qh rh st' m' hwf' hExt hlen' =>
                    hOk hbNe0 qh rh st' m' hwf' hExt (by
                      dsimp only [na, nb] at hna1 hnb1
                      by_cases hrem : remOut = 0#64 <;> simp only [hrem, ↓reduceIte] at hlen' ⊢ <;>
                        omega))
              · exact inline_mag_join_wp hbneg hbmag
            · exact inline_mag_join_wp haneg hamag
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; c0_grind
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; c0_grind
        exact bi_divmod_general_wp hLen hUnpack hDiv hTrim hAdd1 hSub hPack hwf hda hdb
          haNe0 hbNe0 hnaLim hnbLim hfree hscr hm (hOk hbNe0)

end

private theorem bi_gcd_loop_step_wp {Γ : Env}
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {pool nu nv : BitVec 64} {st : PoolState} {za zb : Int} {maxn n : Nat}
    {uBuf vBuf qBuf rBuf s5 : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {J : Cont [i64, i64]}
    (hmaxLim : maxn ≤ biOpLimbLimit)
    (huL : uBuf.length = maxn) (hvL : vBuf.length = maxn)
    (hqL : qBuf.length = maxn) (hrL : rBuf.length = maxn)
    (hnuPos : 0 < nu.toNat) (hnuLe : nu.toNat ≤ maxn)
    (hnvPos : 0 < nv.toNat) (hnvLe : nv.toNat ≤ maxn)
    (hvTop : vBuf[nv.toNat - 1]! ≠ 0#64)
    (hvEqN : limbsVal (vBuf.take nv.toNat) = n)
    (hgcd : Nat.gcd (limbsVal (uBuf.take nu.toNat))
      (limbsVal (vBuf.take nv.toNat)) = Nat.gcd za.natAbs zb.natAbs)
    (hml : (BiPool.LimbsAt pool st ⋆
        scratch5 st.scratchPtr maxn uBuf vBuf qBuf rBuf s5 ⋆ R) ml)
    (hBack : ∀ n' uv' m', n' < n →
      (∃ uBuf vBuf qBuf rBuf : List (BitVec 64),
        uBuf.length = maxn ∧ vBuf.length = maxn ∧
        qBuf.length = maxn ∧ rBuf.length = maxn ∧
        0 < uv'.1.toNat ∧ uv'.1.toNat ≤ maxn ∧ uv'.2.1.toNat ≤ maxn ∧
        (0 < uv'.2.1.toNat → vBuf[uv'.2.1.toNat - 1]! ≠ 0#64) ∧
        limbsVal (vBuf.take uv'.2.1.toNat) = n' ∧
        Nat.gcd (limbsVal (uBuf.take uv'.1.toNat))
          (limbsVal (vBuf.take uv'.2.1.toNat)) = Nat.gcd za.natAbs zb.natAbs ∧
        (BiPool.LimbsAt pool st ⋆
          scratch5 st.scratchPtr maxn uBuf vBuf qBuf rBuf s5 ⋆ R) m') →
      J uv' m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
        (Arg.var st.scratchPtr, Arg.var nu,
         Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)), Arg.var nv,
         Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))),
         Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))), PUnit.unit) fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
        (Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))), Arg.var nv, PUnit.unit)
        fun p_18 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var st.scratchPtr, Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)),
         Arg.var nv, PUnit.unit) fun _ =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)),
         Arg.var (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))), Arg.var p_18.fst, PUnit.unit)
        fun _ => Expr.jump J (Arg.var nv, Arg.var p_18.fst, PUnit.unit)) ml := by
  have hvPos : 0 < limbsVal (vBuf.take nv.toNat) :=
    limbsVal_pos_of_top hnvPos (le_of_le_eq hnvLe hvL) hvTop
  refine wp_call_spec hDiv ?_
  dsimp only [vals, Arg.val]
  refine ⟨uBuf, vBuf, qBuf, rBuf,
    BiPool.LimbsAt pool st ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    hnuPos, hnvPos, le_of_le_eq hnuLe huL, le_of_le_eq hnvLe hvL,
    le_of_le_eq hnuLe hqL, le_of_le_eq hnvLe hrL, hvTop,
    by
      unfold scratch5 at hml
      have h0 : (BiPool.LimbsAt pool st ⋆ (array64 st.scratchPtr uBuf ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
           (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf ⋆
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf ⋆
             (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R)))))) ml := by
        simpa only [sep_assoc] using hml
      rw [sep_swap12 (BiPool.LimbsAt pool st) (array64 _ uBuf),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ vBuf),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ qBuf),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ rBuf)] at h0
      simpa only [sep_assoc] using h0, ?_⟩
  dsimp only
  intro qBuf' rBuf' m4 hqL' hrL' _ hrVal hm4
  clear hml
  refine wp_call_spec hTrim ?_
  dsimp only [vals, Arg.val]
  refine ⟨rBuf',
    BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr uBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    le_of_le_eq hnvLe (hrL'.trans hrL),
    by
      have h0 : (array64 st.scratchPtr uBuf ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
           (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf' ⋆
             (BiPool.LimbsAt pool st ⋆
              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R)))))) m4 := by
        simpa only [sep_assoc] using hm4
      rw [sep_swap12 (array64 _ qBuf') (array64 _ rBuf'),
        sep_swap12 (array64 _ vBuf) (array64 _ rBuf'),
        sep_swap12 (array64 _ uBuf) (array64 _ rBuf'),
        sep_swap12 (array64 _ qBuf') (BiPool.LimbsAt pool st),
        sep_swap12 (array64 _ vBuf) (BiPool.LimbsAt pool st),
        sep_swap12 (array64 _ uBuf) (BiPool.LimbsAt pool st)] at h0
      simpa only [sep_assoc] using h0, ?_⟩
  obtain ⟨nr, hnrDef⟩ : ∃ k, k = trimLenLoop rBuf' nv.toNat := ⟨_, rfl⟩
  rw [← hnrDef]
  have hnrLe : nr ≤ nv.toNat := hnrDef ▸ trimLenLoop_le rBuf' nv.toNat
  have hnrToNat : (BitVec.ofNat 64 nr).toNat = nr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (lt_pow64_of_le_limit (Nat.le_trans hnrLe hnvLe) hmaxLim)]
  refine wp_call_spec hCopy ?_
  dsimp only [vals, Arg.val]
  refine ⟨uBuf, vBuf,
    BiPool.LimbsAt pool st ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    le_of_le_eq hnvLe huL, le_of_le_eq hnvLe hvL,
    by
      have h0 : (array64 st.scratchPtr uBuf ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
           (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf' ⋆
             (BiPool.LimbsAt pool st ⋆
              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R)))))) m4 := by
        simpa only [sep_assoc] using hm4
      rw [sep_swap12 (array64 _ rBuf') (BiPool.LimbsAt pool st),
        sep_swap12 (array64 _ qBuf') (BiPool.LimbsAt pool st)] at h0
      simpa only [sep_assoc] using h0, ?_⟩
  intro m5 hm5
  clear hm4
  obtain ⟨uBuf', hu'Def⟩ : ∃ l, l = vBuf.take nv.toNat ++ uBuf.drop nv.toNat := ⟨_, rfl⟩
  rw [← hu'Def] at hm5
  have hu'L : uBuf'.length = maxn := by
    rw [hu'Def]; simp only [List.length_append, List.length_take, List.length_drop, huL, hvL]; omega
  refine wp_call_spec hCopy ?_
  dsimp only [vals, Arg.val]
  refine ⟨vBuf, rBuf',
    BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr uBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    by rw [hnrToNat]; exact Nat.le_trans hnrLe (le_of_le_eq hnvLe hvL),
    by rw [hnrToNat]; exact Nat.le_trans hnrLe (le_of_le_eq hnvLe (hrL'.trans hrL)),
    by
      have h0 : (array64 st.scratchPtr uBuf' ⋆
          (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
           (BiPool.LimbsAt pool st ⋆
            (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
             (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf' ⋆
              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R)))))) m5 := by
        simpa only [sep_assoc] using hm5
      rw [sep_swap12 (array64 _ uBuf') (array64 _ vBuf),
        sep_swap12 (array64 _ qBuf') (array64 _ rBuf'),
        sep_swap12 (BiPool.LimbsAt pool st) (array64 _ rBuf'),
        sep_swap12 (array64 _ uBuf') (array64 _ rBuf'),
        sep_swap12 (array64 _ uBuf') (BiPool.LimbsAt pool st)] at h0
      simpa only [sep_assoc] using h0, ?_⟩
  intro m6 hm6
  clear hm5
  rw [hnrToNat] at hm6
  obtain ⟨vBuf', hv'Def⟩ : ∃ l, l = rBuf'.take nr ++ vBuf.drop nr := ⟨_, rfl⟩
  rw [← hv'Def] at hm6
  have hv'L : vBuf'.length = maxn := by
    rw [hv'Def]; simp only [List.length_append, List.length_take, List.length_drop, hvL, hrL', hrL]
    omega
  have hu'Tk : uBuf'.take nv.toNat = vBuf.take nv.toNat := by
    rw [hu'Def, List.take_append_of_le_length (by simp only [List.length_take, hvL]; omega),
      List.take_take, Nat.min_self]
  have hv'Tk : vBuf'.take nr = rBuf'.take nr := by
    rw [hv'Def, List.take_append_of_le_length (by simp only [List.length_take, hrL', hrL]; omega),
      List.take_take, Nat.min_self]
  have hv'Val : limbsVal (vBuf'.take nr) =
      limbsVal (uBuf.take nu.toNat) % limbsVal (vBuf.take nv.toNat) := by
    rw [hv'Tk, hnrDef, limbsVal_trimLenLoop rBuf' nv.toNat (le_of_le_eq hnvLe (hrL'.trans hrL)),
      hrVal]
  have hltN : limbsVal (vBuf'.take nr) < n := by
    rw [hv'Val, ← hvEqN]; exact Nat.mod_lt _ hvPos
  have hv'Top : 0 < nr → vBuf'[nr - 1]! ≠ 0#64 := by
    intro hpos
    have hlt1 : nr - 1 < (rBuf'.take nr).length := by
      simp only [List.length_take, hrL', hrL]; omega
    have hg : vBuf'[nr - 1]! = rBuf'[nr - 1]! := by
      rw [hv'Def,
        getElem!_pos (rBuf'.take nr ++ vBuf.drop nr) (nr - 1)
          (by simp only [List.length_append, List.length_take, List.length_drop, hvL, hrL', hrL]
              omega),
        getElem!_pos rBuf' (nr - 1) (by omega),
        List.getElem_append_left hlt1, List.getElem_take]
    rw [hg, hnrDef]; exact trimLenLoop_nonzero rBuf' nv.toNat (hnrDef ▸ hpos)
  dsimp only [wp]
  refine hBack (limbsVal (vBuf'.take nr)) (nv, BitVec.ofNat 64 nr, ()) m6 hltN
    ⟨uBuf', vBuf', qBuf', rBuf', hu'L, hv'L, hqL'.trans hqL, hrL'.trans hrL,
     hnvPos, hnvLe, by rw [hnrToNat]; exact Nat.le_trans hnrLe hnvLe,
     by rw [hnrToNat]; exact hv'Top, by rw [hnrToNat],
     by rw [hnrToNat, hu'Tk, hv'Val, nat_gcd_step, hgcd],
     by
       unfold scratch5
       have h0 : (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf' ⋆
           (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf' ⋆
            (BiPool.LimbsAt pool st ⋆ (array64 st.scratchPtr uBuf' ⋆
             (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf' ⋆
              (array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R)))))) m6 := by
         simpa only [sep_assoc] using hm6
       rw [sep_swap12 (array64 _ rBuf') (BiPool.LimbsAt pool st),
         sep_swap12 (array64 _ vBuf') (BiPool.LimbsAt pool st),
         sep_swap12 (array64 _ rBuf') (array64 _ uBuf'),
         sep_swap12 (array64 _ vBuf') (array64 _ uBuf'),
         sep_swap12 (array64 _ rBuf') (array64 _ qBuf')] at h0
       simpa only [sep_assoc] using h0⟩

private theorem bi_gcd_loop_exit_wp {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool nu nv : BitVec 64} {st : PoolState} {za zb : Int} {maxn : Nat}
    {uBuf vBuf qBuf rBuf s5 : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hmaxLim : maxn ≤ biOpLimbLimit)
    (hmaxEq : maxn = max (biLimbs za) (biLimbs zb))
    (hfree : maxn + 1 ≤ st.limbs.length - st.len)
    (huL : uBuf.length = maxn) (hvL : vBuf.length = maxn)
    (hqL : qBuf.length = maxn) (hrL : rBuf.length = maxn)
    (hs5 : 4 * maxn + s5.length = st.scratch.length)
    (hnuLe : nu.toNat ≤ maxn)
    (hnv0 : nv.toNat = 0)
    (hgcd : Nat.gcd (limbsVal (uBuf.take nu.toNat))
      (limbsVal (vBuf.take nv.toNat)) = Nat.gcd za.natAbs zb.natAbs)
    (hml : (BiPool.LimbsAt pool st ⋆
        scratch5 st.scratchPtr maxn uBuf vBuf qBuf rBuf s5 ⋆ R) ml)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
        (Arg.var pool, Arg.imm 0, Arg.var st.scratchPtr, Arg.var nu, PUnit.unit) fun pr =>
        Expr.ret (Arg.var pr.fst, PUnit.unit)) ml := by
  have hwf3 := hwf.2.2
  have huVal : limbsVal (uBuf.take nu.toNat) = Nat.gcd za.natAbs zb.natAbs := by
    rw [← hgcd, hnv0, List.take_zero, limbsVal, Nat.gcd_zero_right]
  have hgcdLimbs : biLimbs (Nat.gcd za.natAbs zb.natAbs : Int) ≤ maxn :=
    hmaxEq ▸ biLimbs_gcd_le za zb
  have hgcdMax : biLimbs (Nat.gcd za.natAbs zb.natAbs : Int) < biMaxLimbs := by
    unfold biOpLimbLimit at hmaxLim; unfold biMaxLimbs; omega
  have h00 : ((0 : BitVec 64) = 0#64) = True := by decide
  refine wp_call_spec hPack ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, uBuf,
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) vBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) qBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) rBuf ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
    hwf, Or.inl rfl, le_of_le_eq hnuLe huL,
    by simp only [huVal, h00, ↓reduceIte]; exact hgcdMax,
    by simp only [huVal, h00, ↓reduceIte]; unfold PoolState.freeLimbs; omega,
    by unfold scratch5 at hml; simpa only [sep_assoc] using hml, ?_⟩
  dsimp only
  intro res st' m' hwf' hExt hlen' hscrEq hne' hden' hm'
  simp only [huVal, h00, ↓reduceIte] at hlen' hden'
  obtain ⟨scr', hscr'Def⟩ : ∃ l, l = uBuf ++ vBuf ++ qBuf ++ rBuf ++ s5 := ⟨_, rfl⟩
  have hscr'Len : scr'.length = st.scratch.length := by
    rw [hscr'Def]; simp only [List.length_append, huL, hvL, hqL, hrL]; omega
  have hwf'' : PoolState.Wf { st' with scratch := scr' } :=
    ⟨hwf'.1, hwf'.2.1, by dsimp only; rw [hscr'Len]; exact hwf3⟩
  have hExt'' : st.Extends { st' with scratch := scr' } :=
    ⟨hExt.1, hExt.2.1, hExt.2.2.1, hscr'Len, hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
  have hden'' : BigInt.Denotes { st' with scratch := scr' } res
      (Nat.gcd za.natAbs zb.natAbs : Int) :=
    BigInt.Denotes.mono (st := st') (st' := { st' with scratch := scr' })
      ⟨rfl, rfl, rfl, by dsimp only; rw [hscr'Len, hscrEq], Nat.le_refl _, rfl⟩ hden'
  refine hQ res { st' with scratch := scr' } m' hwf'' hExt''
    (by dsimp only; omega) hne' hden'' ?_
  have hjn := array64_join5 st.scratchPtr uBuf vBuf qBuf rBuf s5
    maxn maxn maxn maxn huL hvL hqL hrL
  rw [show maxn + maxn = 2 * maxn by omega,
    show 2 * maxn + maxn = 3 * maxn by omega,
    show 3 * maxn + maxn = 4 * maxn by omega, ← hscr'Def] at hjn
  have hm'' : (BiPool.LimbsAt pool st' ⋆ array64 st'.scratchPtr scr' ⋆ R) m' := by
    rw [hExt.2.1, ← hjn]; simpa only [sep_assoc] using hm'
  have hL : BiPool.LimbsAt pool { st' with scratch := scr' } = BiPool.LimbsAt pool st' := by
    unfold BiPool.LimbsAt; dsimp only; rw [hscr'Len, ← hExt.2.2.2.1]
  unfold BiPool.At; rwa [hL]

/-- Private helper for the multi-limb Euclidean GCD loop of `bi_gcd`. -/
private theorem bi_gcd_loop_wp {Γ : Env}
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool : BitVec 64} {st : PoolState} {za zb : Int} {maxn : Nat}
    {u0Buf v0Buf s3 s4 s5 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (haNe0 : za ≠ 0) (_hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hmaxEq : maxn = max (biLimbs za) (biLimbs zb))
    (hfree : maxn + 1 ≤ st.freeLimbs)
    (hu0L : u0Buf.length = maxn) (hv0L : v0Buf.length = maxn)
    (hs3 : s3.length = maxn) (hs4 : s4.length = maxn)
    (hs5 : 4 * maxn + s5.length = st.scratch.length)
    (hu0Val : limbsVal (u0Buf.take (biLimbs za)) = za.natAbs)
    (hv0Val : limbsVal (v0Buf.take (biLimbs zb)) = zb.natAbs)
    (hv0Top : 0 < biLimbs zb → v0Buf[biLimbs zb - 1]! ≠ 0#64)
    (hm3 : (BiPool.LimbsAt pool st ⋆
        scratch5 st.scratchPtr maxn u0Buf v0Buf s3 s4 s5 ⋆ R) m3)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + maxn + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    let na := biLimbs za; let nb := biLimbs zb
    let pV := st.scratchPtr + BitVec.ofNat 64 (8 * maxn)
    let pQ := st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))
    let pR := st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))
    wp Γ Q X (gcdLoopExpr (.var pool) (.var st.scratchPtr) (.var pV) (.var pQ) (.var pR)
      (.var (BitVec.ofNat 64 na)) (.var (BitVec.ofNat 64 nb))) m3 := by
  dsimp only
  let na := biLimbs za; let nb := biLimbs zb
  have hmaxLim : maxn ≤ biOpLimbLimit := hmaxEq ▸ Nat.max_le.mpr ⟨hnaLim, hnbLim⟩
  have hfree' : maxn + 1 ≤ st.limbs.length - st.len := hfree
  have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  refine wp_loop_group (fun n uv ml =>
    ∃ uBuf vBuf qBuf rBuf : List (BitVec 64),
      uBuf.length = maxn ∧ vBuf.length = maxn ∧
      qBuf.length = maxn ∧ rBuf.length = maxn ∧
      0 < uv.1.toNat ∧ uv.1.toNat ≤ maxn ∧ uv.2.1.toNat ≤ maxn ∧
      (0 < uv.2.1.toNat → vBuf[uv.2.1.toNat - 1]! ≠ 0#64) ∧
      limbsVal (vBuf.take uv.2.1.toNat) = n ∧
      Nat.gcd (limbsVal (uBuf.take uv.1.toNat))
        (limbsVal (vBuf.take uv.2.1.toNat)) = Nat.gcd za.natAbs zb.natAbs ∧
      (BiPool.LimbsAt pool st ⋆ scratch5 st.scratchPtr maxn uBuf vBuf qBuf rBuf s5 ⋆ R) ml)
    ?_ ?_
  · rintro J n ⟨nu, nv, ⟨⟩⟩ ml hBack
      ⟨uBuf, vBuf, qBuf, rBuf, huL, hvL, hqL, hrL, hnuPos, hnuLe, hnvLe,
       hvTop, hvEqN, hgcd, hml⟩
    dsimp only [Blocks.get_here]
    dsimp only at hnuPos hnuLe hnvLe hvTop hvEqN hgcd
    sym =>
      fsteps
      · ftactic =>
          have hnvPos : 0 < nv.toNat := by c0_grind
          exact bi_gcd_loop_step_wp hDiv hTrim hCopy hmaxLim huL hvL hqL hrL
            hnuPos hnuLe hnvPos hnvLe (hvTop hnvPos) hvEqN hgcd hml hBack
      · ftactic =>
          have hnv0' : nv.toNat = 0 := by c0_grind
          exact bi_gcd_loop_exit_wp hPack hwf hmaxLim hmaxEq hfree' huL hvL hqL hrL hs5
            hnuLe hnv0' hgcd hml hQ
  · intro J hJ
    dsimp only [wp]
    refine hJ (limbsVal (v0Buf.take nb)) (BitVec.ofNat 64 na, BitVec.ofNat 64 nb, ()) m3
      ⟨u0Buf, v0Buf, s3, s4, hu0L, hv0L, hs3, hs4,
       by rw [hnaToNat]; exact hnaPos,
       by rw [hnaToNat, hmaxEq]; exact Nat.le_max_left _ _,
       by rw [hnbToNat, hmaxEq]; exact Nat.le_max_right _ _,
       by rw [hnbToNat]; exact hv0Top, by rw [hnbToNat],
       by rw [hnaToNat, hnbToNat, hu0Val, hv0Val], hm3⟩

/-- Private helper for the general multi-limb Euclidean GCD loop of `bi_gcd`. -/
private theorem bi_gcd_general_wp {Γ : Env}
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool a b : BitVec 64} {st : PoolState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (haNe0 : za ≠ 0) (hbNe0 : zb ≠ 0)
    (hnaLim : biLimbs za ≤ biOpLimbLimit) (hnbLim : biLimbs zb ≤ biOpLimbLimit)
    (hfree : max (biLimbs za) (biLimbs zb) + 1 ≤ st.freeLimbs)
    (hscr : 4 * max (biLimbs za) (biLimbs zb) ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + max (biLimbs za) (biLimbs zb) + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_limb_len"
      (Arg.var pool, Arg.var a, PUnit.unit) fun p =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "bi_limb_len"
      (Arg.var pool, Arg.var b, PUnit.unit) fun p_1 =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pm =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
          (Arg.var pm.fst, Arg.imm 268435455, PUnit.unit)) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
          (Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
            (Arg.imm 4, Arg.var pm.fst, PUnit.unit)) fun p_3 =>
          Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
            (Arg.var pool, Arg.imm 32, PUnit.unit)) fun p_4 =>
          Expr.load (Ty.bits 64) (Arg.var p_4.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
            (Arg.var p_3.fst, Arg.var ld, PUnit.unit)) fun p_5 =>
          Expr.jnz (Arg.var p_5.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
            (Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
              (Arg.var pool, Arg.imm 24, PUnit.unit)) fun p_6 =>
            Expr.load (Ty.bits 64) (Arg.var p_6.fst) fun ld =>
            Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
              (Arg.var pm.fst, Arg.imm 8, PUnit.unit)) fun p_7 =>
            Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
              (Arg.var ld, Arg.var p_7.fst, PUnit.unit)) fun p_8 =>
            Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
              (Arg.var pm.fst, Arg.imm 8, PUnit.unit)) fun p_9 =>
            Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
              (Arg.var p_8.fst, Arg.var p_9.fst, PUnit.unit)) fun p_10 =>
            Expr.let_ (Op.mk (OpCode.mul (Ty.bits 64))
              (Arg.var pm.fst, Arg.imm 8, PUnit.unit)) fun p_11 =>
            Expr.let_ (Op.mk (OpCode.add (Ty.bits 64))
              (Arg.var p_10.fst, Arg.var p_11.fst, PUnit.unit)) fun p_12 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
              (Arg.var pool, Arg.var a, Arg.var ld, PUnit.unit) fun p_13 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_unpack_mag"
              (Arg.var pool, Arg.var b, Arg.var p_8.fst, PUnit.unit) fun p_14 =>
            Expr.let_ (Op.mk (OpCode.lshr (Ty.bits 64))
              (Arg.var p_13.fst, Arg.imm 1, PUnit.unit)) fun p_15 =>
            Expr.let_ (Op.mk (OpCode.lshr (Ty.bits 64))
              (Arg.var p_14.fst, Arg.imm 1, PUnit.unit)) fun p_16 =>
            gcdLoopExpr (.var pool) (.var ld) (.var p_8.fst) (.var p_10.fst) (.var p_12.fst)
              (.var p_15.fst) (.var p_16.fst))))
        Blocks.nil) fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt (Ty.bits 64) Ty.bool rfl)
          (Arg.var p.fst, Arg.var p_1.fst, PUnit.unit)) fun p_2 =>
        Expr.jnz (Arg.var p_2.fst) (Expr.jump Js.fst (Arg.var p.fst, PUnit.unit))
          (Expr.jump Js.fst (Arg.var p_1.fst, PUnit.unit))) m := by
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : maxn + 1 ≤ st.limbs.length - st.len := hfree
  have hnaPos : 0 < na := biLimbs_pos_of_ne_zero haNe0
  have hnbPos : 0 < nb := biLimbs_pos_of_ne_zero hbNe0
  have hnaMax : na < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hda
  have hnbMax : nb < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hdb
  refine wp_call_spec hLen ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, za, R, hwf, hda, hm, ?_⟩
  refine wp_call_spec hLen ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
  have hnaToNat : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim; omega)]
  have hnbToNat : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnbLim; omega)]
  refine wp_join_group (ts := [i64])
    (fun mv m' => m' = m ∧ mv.1 = BitVec.ofNat 64 maxn) ?_ ?_
  · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨hm1, hmv⟩
    subst m1; subst hmv; dsimp only [Blocks.get_here]
    have hmaxToNat : (BitVec.ofNat 64 maxn).toNat = maxn := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biOpLimbLimit at hnaLim hnbLim; omega)]
    have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
        (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
         cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
         array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R)) m := by
      have h0 : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
           (cell64 (pool + 24#64) st.scratchPtr ⋆
            (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             (array64 st.limbsPtr st.limbs ⋆ (array64 st.scratchPtr st.scratch ⋆ R))))))) m := by
        unfold BiPool.At BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
      rw [sep_swap12 (cell64 (pool + 16#64) _) (cell64 (pool + 24#64) _),
        sep_swap12 (cell64 (pool + 8#64) _) (cell64 (pool + 24#64) _),
        sep_swap12 (cell64 pool _) (cell64 (pool + 24#64) _),
        sep_swap12 (cell64 (pool + 16#64) _) (cell64 (pool + 32#64) _),
        sep_swap12 (cell64 (pool + 8#64) _) (cell64 (pool + 32#64) _),
        sep_swap12 (cell64 pool _) (cell64 (pool + 32#64) _)] at h0
      simpa only [sep_assoc] using h0
    generalize hRgcd : (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆ R) = Rgcd at hmBox
    clear hRgcd
    sym =>
      fsteps
      · ftactic => exfalso; unfold biOpLimbLimit at hnaLim hnbLim; c0_grind
      · ftactic =>
          clear hmBox Rgcd
          unfold BiPool.At BiPool.LimbsAt at hm
          obtain ⟨s1, s2, s3, s4, s5, hs1, hs2, hs3, hs4, hs5, hsp5⟩ :
              ∃ s1 s2 s3 s4 s5, s1.length = maxn ∧ s2.length = maxn ∧
                s3.length = maxn ∧ s4.length = maxn ∧
                4 * maxn + s5.length = st.scratch.length ∧
                array64 st.scratchPtr st.scratch =
                  scratch5 st.scratchPtr maxn s1 s2 s3 s4 s5 := by
            refine ⟨st.scratch.take maxn, (st.scratch.drop maxn).take maxn,
              (st.scratch.drop (2 * maxn)).take maxn, (st.scratch.drop (3 * maxn)).take maxn,
              st.scratch.drop (4 * maxn),
              List.length_take_of_le (Nat.le_trans (by omega) hscr),
              take_len_of_add_le (Nat.le_trans (by omega) hscr),
              take_len_of_add_le (Nat.le_trans (by omega) hscr),
              take_len_of_add_le (by omega), add_drop_len hscr, ?_⟩
            have h := array64_split5 st.scratchPtr st.scratch maxn maxn maxn maxn (by omega)
            rw [show maxn + maxn = 2 * maxn by omega,
              show 2 * maxn + maxn = 3 * maxn by omega,
              show 3 * maxn + maxn = 4 * maxn by omega] at h
            exact h
          have hlimM : maxn < 2 ^ 58 := by
            unfold biOpLimbLimit at hnaLim hnbLim; omega
          have hpV : st.scratchPtr + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * maxn) := bv64_ptr_mul8 st.scratchPtr hlimM
          have hpQ : st.scratchPtr + BitVec.ofNat 64 (8 * maxn) + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) := by
            rw [bv64_ptr_add_mul8 st.scratchPtr (k1 := maxn) (k2 := maxn) hlimM hlimM]
            congr 2; omega
          have hpR : st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn)) + BitVec.ofNat 64 maxn * 8 =
              st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn)) := by
            rw [bv64_ptr_add_mul8 st.scratchPtr (k1 := 2 * maxn) (k2 := maxn)
              (by omega) hlimM]
            congr 2; omega
          refine wp_call_spec hUnpack ?_
          dsimp only [vals, Arg.val]
          refine ⟨st, za, s1,
            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            cell64 (pool + 24#64) st.scratchPtr ⋆
            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) s2 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            hwf, hda, by omega,
            by rw [hsp5] at hm; unfold scratch5 at hm
               simpa only [sep_assoc] using unpack_f1 (S1 := array64 st.scratchPtr s1)
                 (by simpa only [sep_assoc] using hm), ?_⟩
          intro u0Buf m2 hu0Len hu0Val _ hm2
          refine wp_call_spec hUnpack ?_
          dsimp only [vals, Arg.val]
          refine ⟨st, zb, s2,
            cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
            cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
            cell64 (pool + 24#64) st.scratchPtr ⋆
            cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            array64 st.scratchPtr u0Buf ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * maxn))) s3 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (3 * maxn))) s4 ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (4 * maxn))) s5 ⋆ R,
            hwf, hdb, by omega,
            by
              rw [hpV]
              simpa only [sep_assoc] using unpack_f2
                (PM := cell64 (pool + 8#64) _ ⋆ cell64 (pool + 16#64) _ ⋆
                  cell64 (pool + 24#64) _)
                (Opt := cell64 (pool + 32#64) _)
                (S2 := array64 (st.scratchPtr + BitVec.ofNat 64 (8 * maxn)) s2)
                (by simpa only [sep_assoc] using hm2), ?_⟩
          intro v0Buf m3 hv0Len hv0Val hv0Top hm3
          dsimp only; clear hm hm2; rw [hpV] at hm3
          have hnu0 := bv64_hdr_limbs (z := za) hnaMax
          have hnv0 := bv64_hdr_limbs (z := zb) hnbMax
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hpV, hpQ, hpR, hnu0, hnv0]
              exact bi_gcd_loop_wp hDiv hTrim hCopy hPack hwf haNe0 hbNe0 hnaLim hnbLim rfl hfree
                (hu0Len.trans hs1) (hv0Len.trans hs2) hs3 hs4 hs5 hu0Val hv0Val hv0Top
                (by unfold BiPool.LimbsAt scratch5
                    simpa only [sep_assoc] using unpack_f3_gcd
                      (C1 := cell64 (pool + 8#64) _) (C2 := cell64 (pool + 16#64) _)
                      (C3 := cell64 (pool + 24#64) _) (C4 := cell64 (pool + 32#64) _)
                      (A := array64 st.scratchPtr u0Buf)
                      (by simpa only [sep_assoc] using hm3)) hQ
  · intro J hJ
    sym =>
      fsteps
      · ftactic =>
          have hgt : nb < na := by c0_grind
          exact ⟨rfl, by congr 1; exact (Nat.max_eq_left (by omega)).symm⟩
      · ftactic =>
          have hle : na ≤ nb := by c0_grind
          exact ⟨rfl, by congr 1; exact (Nat.max_eq_right hle).symm⟩

/-! ## 16. `bi_gcd_wp` -/

public section

theorem bi_gcd_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "bi_neg" biNegSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hDiv : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, biGcdSpec xs m Q X → Func.wp Γ bi_gcd.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X
    ⟨st, za, zb, R, hwf, hda, hdb, hnaLim, hnbLim, hfree, hscr, hm, hQ⟩
  let na := biLimbs za; let nb := biLimbs zb; let maxn := max na nb
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hfree' : maxn + 1 ≤ st.limbs.length - st.len := hfree
  dsimp only [Func.wp, bi_gcd, bi_gcd_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp (by assumption)
        have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hc
        have hden0 : BigInt.Denotes st 1#64 (Nat.gcd za.natAbs zb.natAbs : Int) := by
          rw [ha0, hb0]; simp only [Int.natAbs_zero, Nat.gcd_zero_left]
          exact Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) (by decide) hden0 hm
    · ftactic =>
        have ha0 : za = 0 := (BigInt.Denotes.eq_one_iff hda).mp (by assumption)
        have hnbLe : nb ≤ maxn := Nat.le_max_right _ _
        refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
        intro J hJ
        refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, zb, R, hwf, hdb, hm, ?_⟩
        sym =>
          fsteps
          · ftactic =>
              have hlt : zb < 0 := by
                by_cases h : zb < 0
                · exact h
                · simp only [h, ↓reduceIte] at hc; exact False.elim (hc rfl)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = -zb := by
                rw [ha0]; simp only [Int.natAbs_zero, Nat.gcd_zero_left]; omega
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨st, zb, R, hwf, hdb,
                by unfold PoolState.freeLimbs; change nb + 1 ≤ _; omega, hm, ?_⟩
              intro res st' m' hwf' hExt hlen' hne' hden' hm'
              have hden'' : BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) := by
                rwa [hgEq]
              exact hJ _ _ (hQ res st' m' hwf' hExt (by omega) hne' hden'' hm')
          · ftactic =>
              have hnn : ¬ zb < 0 := fun h => by
                simp only [h, ↓reduceIte] at hc; exact absurd hc (by decide)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = zb := by
                rw [ha0]; simp only [Int.natAbs_zero, Nat.gcd_zero_left]; omega
              have hden'' : BigInt.Denotes st b (Nat.gcd za.natAbs zb.natAbs : Int) := by
                rwa [hgEq]
              exact hQ b st m hwf (PoolState.Extends.refl st) (by omega)
                (BigInt.Denotes.ne_zero hdb) hden'' hm
    · ftactic =>
        have hb0 : zb = 0 := (BigInt.Denotes.eq_one_iff hdb).mp hc
        have hnaLe : na ≤ maxn := Nat.le_max_left _ _
        refine wp_join_group (ts := [i64]) (fun r m' => Q r m') (fun _ _ _ h => h) ?_
        intro J hJ
        refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st, za, R, hwf, hda, hm, ?_⟩
        sym =>
          fsteps
          · ftactic =>
              have hlt : za < 0 := by
                by_cases h : za < 0
                · exact h
                · simp only [h, ↓reduceIte] at hc; exact False.elim (hc rfl)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = -za := by
                rw [hb0]; simp only [Int.natAbs_zero, Nat.gcd_zero_right]; omega
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨st, za, R, hwf, hda,
                by unfold PoolState.freeLimbs; change na + 1 ≤ _; omega, hm, ?_⟩
              intro res st' m' hwf' hExt hlen' hne' hden' hm'
              have hden'' : BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int) := by
                rwa [hgEq]
              exact hJ _ _ (hQ res st' m' hwf' hExt (by omega) hne' hden'' hm')
          · ftactic =>
              have hnn : ¬ za < 0 := fun h => by
                simp only [h, ↓reduceIte] at hc; exact absurd hc (by decide)
              have hgEq : (Nat.gcd za.natAbs zb.natAbs : Int) = za := by
                rw [hb0]; simp only [Int.natAbs_zero, Nat.gcd_zero_right]; omega
              have hden'' : BigInt.Denotes st a (Nat.gcd za.natAbs zb.natAbs : Int) := by
                rwa [hgEq]
              exact hQ a st m hwf (PoolState.Extends.refl st) (by omega)
                (BigInt.Denotes.ne_zero hda) hden'' hm
    · ftactic =>
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; c0_grind
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; c0_grind
        have hodd : ((a &&& b) &&& 1#64) ≠ 0#64 := by c0_grind
        have ⟨hia, hib⟩ := bv64_inline_both hda hdb hodd
        have hna1 : na = 1 := by
          change biLimbs za = 1; rw [biLimbs_inline hia]; simp only [haNe0, ↓reduceIte]
        have hnb1 : nb = 1 := by
          change biLimbs zb = 1; rw [biLimbs_inline hib]; simp only [hbNe0, ↓reduceIte]
        rcases hda with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rcases hdb with ⟨_, rfl⟩ | ⟨hni, _⟩
          · have ⟨haneg, hamag⟩ := bv64_inline_mag hia
            have ⟨hbneg, hbmag⟩ := bv64_inline_mag hib
            refine wp_join_group (ts := [i64])
              (fun mv m' => m' = m ∧ mv.1.toNat = za.natAbs) ?_ ?_
            · rintro _ ⟨u0, ⟨⟩⟩ m1 ⟨hm1, hu0⟩
              subst m1; dsimp only [Blocks.get_here]
              refine wp_join_group (ts := [i64])
                (fun mv m' => m' = m ∧ mv.1.toNat = zb.natAbs) ?_ ?_
              · rintro _ ⟨v0, ⟨⟩⟩ m2 ⟨hm2, hv0⟩
                subst m2; dsimp only [Blocks.get_here]
                refine wp_loop_inv
                  (fun uv m' => m' = m ∧ Nat.gcd uv.1.toNat uv.2.1.toNat =
                    Nat.gcd za.natAbs zb.natAbs)
                  (fun uv _ => uv.2.1.toNat) ?_ ?_
                · intro J hJ
                  dsimp only [wp]
                  exact hJ (u0, v0, ()) m ⟨rfl, by rw [hu0, hv0]⟩
                · rintro J ⟨u, v, ⟨⟩⟩ m3 ⟨hm3, hgcd⟩ hBack
                  subst m3; dsimp only [Blocks.get_here]
                  dsimp only at hgcd
                  wp_unfold
                  constructor
                  · intro hvNe0
                    have hvNe : v ≠ 0#64 := hvNe0
                    have hvPos : 0 < v.toNat := by
                      by_cases h0 : v.toNat = 0
                      · exact absurd (BitVec.eq_of_toNat_eq h0) hvNe
                      · omega
                    refine wp_urem_of hvNe ?_
                    dsimp only [wp]
                    refine hBack (v, u % v, ()) m ?_ ⟨rfl, ?_⟩
                    · dsimp only; rw [BitVec.toNat_umod]; exact Nat.mod_lt u.toNat hvPos
                    · dsimp only; rw [BitVec.toNat_umod, nat_gcd_step, hgcd]
                  · intro hvEq0
                    have hv0 : v = 0#64 := hvEq0
                    have hv0' : v.toNat = 0 := by rw [hv0]; rfl
                    have huEq : u.toNat = Nat.gcd za.natAbs zb.natAbs := by
                      rw [← hgcd, hv0', Nat.gcd_zero_right]
                    refine wp_call_spec hMag1 ?_
                    dsimp only [vals, Arg.val]
                    unfold BiPool.At at hm
                    refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl,
                      by unfold PoolState.freeLimbs; change 2 ≤ _; omega,
                      by simpa only [sep_assoc] using hm, ?_⟩
                    dsimp only
                    intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
                    simp only [huEq] at hden'
                    refine hQ res st' m' hwf' hExt (by omega) hne' hden' ?_
                    unfold BiPool.At; rw [hExt.2.1, hscr']; simpa only [sep_assoc] using hm'
              · exact inline_mag_join_wp hbneg hbmag
            · exact inline_mag_join_wp haneg hamag
          · exact absurd hib hni
        · exact absurd hia hni
    · ftactic =>
        have haNe0 : za ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hda).mpr h; c0_grind
        have hbNe0 : zb ≠ 0 := fun h => by
          have := (BigInt.Denotes.eq_one_iff hdb).mpr h; c0_grind
        exact bi_gcd_general_wp hLen hUnpack hDiv hTrim hCopy hPack hwf hda hdb
          haNe0 hbNe0 hnaLim hnbLim hfree hscr hm hQ

end

end LeanQbe.T.Std.BigNum.Proofs
