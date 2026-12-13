/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Pure Arithmetic & Limb-Slice Lemmas for Phase 2 BigNum (`MulMath`)

Pure `Nat` / `BitVec 64` / `limbsVal` / `array64` algebraic lemmas backing Phase 2
`bn_add`, `bn_sub`, and `bn_mul` (`mul4x4`, `sqr_basecase`, `mul_1_u4`, `addmul_1_u4`):
1. `BitVec 64` mask-by-`~3` (`bv64_and_neg4_*`), clean `addc`/`subb`/`umulw` wrappers, and
   `array64` non-aliasing (`array64_ne_of_pos`).
2. 4-limb `limbsVal` slice/update lemmas (`limbsVal_take_add4`, `limbsVal_set4_take`,
   `limbsVal_set4_window`).
3. 4-limb carry/borrow step lemmas (`addc_limbs_step4`, `subb_limbs_step4`).
4. 4×4 multiply row & combine identities (`mul4x4_row0_nat`, `mul4x4_rowAcc_nat`,
   `mul4x4_combine_nat`).
5. 1-limb and 4-limb `mul_1` and dual-carry `addmul_1` identities (`mul1_step1_nat`,
   `mul1_step4_nat`, `addmul1_step1_nat`, `addmul1_step4_nat`).
6. Squaring decomposition (`offDiagSum`, `diagSum`, `sqr_decomp_nat`) and fused
   double-plus-diagonal 2-limb step (`sqr_fused_step_nat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.LimbGrind

/-! ## 1. `BitVec 64` Helpers, Clean Carry/Borrow Predicates, and Non-Aliasing -/

@[expose] public def p2AddcCarry (n : Nat) (a b : BitVec n) (c : Bool) : Bool :=
  decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat)

@[expose] public def p2SubbBorrow (n : Nat) (a b : BitVec n) (c : Bool) : Bool :=
  decide (a.toNat < b.toNat + c.toNat)

public theorem wp_let_addc_p2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (n : Nat) (args : Tup (Arg Val) [.bits n, .bits n, .bool])
    (k : Tup Val [.bits n, .bool] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.addc n) args) k) m =
      wp Γ Q X (k (args.1.val + args.2.1.val + BitVec.ofNat n args.2.2.1.val.toNat,
        p2AddcCarry n args.1.val args.2.1.val args.2.2.1.val, ())) m :=
  wp_let_addc_eq n args k

public theorem wp_let_subb_p2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (n : Nat) (args : Tup (Arg Val) [.bits n, .bits n, .bool])
    (k : Tup Val [.bits n, .bool] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.subb n) args) k) m =
      wp Γ Q X (k (args.1.val - args.2.1.val - BitVec.ofNat n args.2.2.1.val.toNat,
        p2SubbBorrow n args.1.val args.2.1.val args.2.2.1.val, ())) m :=
  wp_let_subb_eq n args k

public theorem p2_addc_nat (x y : BitVec 64) (cin : Bool) :
    (p2AddcCarry 64 x y cin).toNat * 2 ^ 64 +
        (x + y + BitVec.ofNat 64 cin.toNat).toNat =
      x.toNat + y.toNat + cin.toNat :=
  bv64_addc_eq x y cin

public theorem p2_subb_nat (x y : BitVec 64) (bin : Bool) :
    (x - y - BitVec.ofNat 64 bin.toNat).toNat + y.toNat + bin.toNat =
      x.toNat + (p2SubbBorrow 64 x y bin).toNat * 2 ^ 64 :=
  bv64_subb_eq x y bin

public theorem bv64_and_neg4_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffffc#64).toNat = x.toNat - x.toNat % 4 := by
  have hmask : (x &&& 0xfffffffffffffffc#64) = (x >>> 2) <<< 2 := by c0_bv_bit_grind
  rw [hmask, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self x.toNat 4) x.isLt)]
  omega

public theorem bv64_mul8_ofNat_eq (i : Nat) :
    BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_comm]

public theorem bv64_8_mul_ofNat_eq (i : Nat) :
    8#64 * BitVec.ofNat 64 i = BitVec.ofNat 64 (8 * i) := by
  rw [BitVec.mul_comm]; exact bv64_mul8_ofNat_eq i

public theorem bv64_ofNat_add_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

public theorem bv64_ofNat_mul_eq (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

/-- Two non-empty `array64` footprints separated by `⋆` cannot share the same base address. -/
public theorem array64_ne_of_pos {a b : BitVec 64} {aXs bXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : 0 < aXs.length) (hb : 0 < bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ R) m) : a ≠ b := by
  rcases aXs with _ | ⟨x0, ax⟩; · simp at ha
  rcases bXs with _ | ⟨y0, bx⟩; · simp at hb
  have hm' : (cell64 a x0 ⋆ cell64 b y0 ⋆ (array64 (a + 8) ax ⋆ array64 (b + 8) bx ⋆ R)) m := by
    simp only [array64] at hm; fperm hm
  exact cell64_sep_ne hm'

/-! ## 2. 4-Limb `limbsVal` Slice & Update Lemmas -/

private theorem limbsVal4_toNat (x0 x1 x2 x3 : BitVec 64) :
    limbsVal [x0, x1, x2, x3] =
      x0.toNat + 2 ^ 64 * (x1.toNat + 2 ^ 64 * (x2.toNat + 2 ^ 64 * x3.toNat)) := by
  simp [limbsVal]

private theorem limbsVal5_toNat (x0 x1 x2 x3 x4 : BitVec 64) :
    limbsVal [x0, x1, x2, x3, x4] =
      x0.toNat + 2 ^ 64 * (x1.toNat + 2 ^ 64 * (x2.toNat +
        2 ^ 64 * (x3.toNat + 2 ^ 64 * x4.toNat))) := by
  simp [limbsVal]

private theorem limbsVal4_lt_256 (x0 x1 x2 x3 : BitVec 64) :
    limbsVal [x0, x1, x2, x3] < 2 ^ 256 :=
  (congrArg (2 ^ ·) (rfl : 64 * ([x0, x1, x2, x3] : List (BitVec 64)).length = 256)) ▸
    limbsVal_lt_pow [x0, x1, x2, x3]

public theorem pow64_mul4_eq :
    (2 : Nat) ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) = 2 ^ 256 := by
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

public theorem limbsVal_take_add4 (xs : List (BitVec 64)) {i : Nat} (hi : i + 4 ≤ xs.length) :
    limbsVal (xs.take (i + 4)) =
      limbsVal (xs.take i) + 2 ^ (64 * i) *
        limbsVal [xs[i]'(by omega), xs[i + 1]'(by omega),
                  xs[i + 2]'(by omega), xs[i + 3]'(by omega)] := by
  have h1 := limbsVal_take_succ (xs := xs) (i := i) (by omega)
  have h2 := limbsVal_take_succ (xs := xs) (i := i + 1) (by omega)
  have h3 := limbsVal_take_succ (xs := xs) (i := i + 2) (by omega)
  have h4 := limbsVal_take_succ (xs := xs) (i := i + 3) (by omega)
  rw [show i + 4 = (i + 3) + 1 by omega, h4, h3, h2, h1, limbsVal4_toNat,
    show 64 * (i + 1) = 64 * i + 64 by omega,
    show 64 * (i + 2) = 64 * i + 64 + 64 by omega,
    show 64 * (i + 3) = 64 * i + 64 + 64 + 64 by omega]
  simp only [Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc]; omega

public theorem limbsVal_set4_take (xs : List (BitVec 64)) {i : Nat} (v0 v1 v2 v3 : BitVec 64)
    (hi : i + 4 ≤ xs.length) :
    limbsVal (((((xs.set i v0).set (i + 1) v1).set (i + 2) v2).set (i + 3) v3).take (i + 4)) =
      limbsVal (xs.take i) + 2 ^ (64 * i) * limbsVal [v0, v1, v2, v3] := by
  rw [show i + 4 = (i + 3) + 1 by omega, limbsVal_take_set_succ _ v3 (by simp; omega),
    show i + 3 = (i + 2) + 1 by omega, limbsVal_take_set_succ _ v2 (by simp; omega),
    show i + 2 = (i + 1) + 1 by omega, limbsVal_take_set_succ _ v1 (by simp; omega),
    limbsVal_take_set_succ _ v0 (by omega), limbsVal4_toNat,
    show 64 * (i + 1) = 64 * i + 64 by omega,
    show 64 * (i + 2) = 64 * i + 64 + 64 by omega,
    show 64 * (i + 3) = 64 * i + 64 + 64 + 64 by omega]
  simp only [Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc]; omega

public theorem limbsVal_set4_window (xs : List (BitVec 64)) {i M : Nat} (v0 v1 v2 v3 : BitVec 64)
    (hi : i + 4 ≤ M) (hM : M ≤ xs.length) :
    let xs4 := (((xs.set i v0).set (i + 1) v1).set (i + 2) v2).set (i + 3) v3
    limbsVal (xs4.take M) +
        2 ^ (64 * i) * limbsVal [xs[i]'(by omega), xs[i + 1]'(by omega),
          xs[i + 2]'(by omega), xs[i + 3]'(by omega)] =
      limbsVal (xs.take M) + 2 ^ (64 * i) * limbsVal [v0, v1, v2, v3] := by
  dsimp only
  have h1 := limbsVal_take_set_of_lt xs v0 (p := i) (M := M) (by omega) hM
  have h2 := limbsVal_take_set_of_lt (xs.set i v0) v1 (p := i + 1) (M := M) (by omega)
    (by simp [hM])
  have h3 := limbsVal_take_set_of_lt ((xs.set i v0).set (i + 1) v1) v2 (p := i + 2) (M := M)
    (by omega) (by simp [hM])
  have h4 := limbsVal_take_set_of_lt (((xs.set i v0).set (i + 1) v1).set (i + 2) v2) v3
    (p := i + 3) (M := M) (by omega) (by simp [hM])
  simp only [List.getElem_set_ne (by omega : i ≠ i + 1),
    List.getElem_set_ne (by omega : i ≠ i + 2), List.getElem_set_ne (by omega : i + 1 ≠ i + 2),
    List.getElem_set_ne (by omega : i ≠ i + 3), List.getElem_set_ne (by omega : i + 1 ≠ i + 3),
    List.getElem_set_ne (by omega : i + 2 ≠ i + 3),
    show 64 * (i + 1) = 64 * i + 64 by omega,
    show 64 * (i + 2) = 64 * i + 64 + 64 by omega,
    show 64 * (i + 3) = 64 * i + 64 + 64 + 64 by omega,
    Nat.pow_add] at h2 h3 h4
  rw [limbsVal4_toNat, limbsVal4_toNat]
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h2 h3 h4 ⊢
  omega

/-! ## 3. 4-Limb Carry / Borrow Step Lemmas (`bn_add` / `bn_sub`) -/

public theorem addc_limbs_step4 {outP aP bP : Nat}
    {a0 a1 a2 a3 b0 b1 b2 b3 s0 s1 s2 s3 : BitVec 64} {c0 c1 c2 c3 c4 : Bool} {i : Nat}
    (hInv : outP + (if c0 then 1 else 0) * 2 ^ (64 * i) = aP + bP)
    (h0 : c1.toNat * 2 ^ 64 + s0.toNat = a0.toNat + b0.toNat + c0.toNat)
    (h1 : c2.toNat * 2 ^ 64 + s1.toNat = a1.toNat + b1.toNat + c1.toNat)
    (h2 : c3.toNat * 2 ^ 64 + s2.toNat = a2.toNat + b2.toNat + c2.toNat)
    (h3 : c4.toNat * 2 ^ 64 + s3.toNat = a3.toNat + b3.toNat + c3.toNat) :
    (outP + 2 ^ (64 * i) * limbsVal [s0, s1, s2, s3]) +
        (if c4 then 1 else 0) * 2 ^ (64 * (i + 4)) =
      (aP + 2 ^ (64 * i) * limbsVal [a0, a1, a2, a3]) +
        (bP + 2 ^ (64 * i) * limbsVal [b0, b1, b2, b3]) := by
  have hs3 := addc_limbs_step (i := i + 3)
    (addc_limbs_step (i := i + 2) (addc_limbs_step (i := i + 1) (addc_limbs_step hInv h0) h1) h2) h3
  rw [show i + 3 + 1 = i + 4 by omega,
    show 64 * (i + 1) = 64 * i + 64 by omega,
    show 64 * (i + 2) = 64 * i + 64 + 64 by omega,
    show 64 * (i + 3) = 64 * i + 64 + 64 + 64 by omega] at hs3
  rw [show 64 * (i + 4) = 64 * i + 64 + 64 + 64 + 64 by omega] at hs3 ⊢
  simp only [limbsVal4_toNat, Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm (if c4 = true then 1 else 0)] at hs3 ⊢
  omega

public theorem subb_limbs_step4 {outP bP aP : Nat}
    {a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 : BitVec 64} {w0 w1 w2 w3 w4 : Bool} {i : Nat}
    (hInv : outP + bP = aP + (if w0 then 1 else 0) * 2 ^ (64 * i))
    (h0 : d0.toNat + b0.toNat + w0.toNat = a0.toNat + w1.toNat * 2 ^ 64)
    (h1 : d1.toNat + b1.toNat + w1.toNat = a1.toNat + w2.toNat * 2 ^ 64)
    (h2 : d2.toNat + b2.toNat + w2.toNat = a2.toNat + w3.toNat * 2 ^ 64)
    (h3 : d3.toNat + b3.toNat + w3.toNat = a3.toNat + w4.toNat * 2 ^ 64) :
    (outP + 2 ^ (64 * i) * limbsVal [d0, d1, d2, d3]) +
        (bP + 2 ^ (64 * i) * limbsVal [b0, b1, b2, b3]) =
      (aP + 2 ^ (64 * i) * limbsVal [a0, a1, a2, a3]) +
        (if w4 then 1 else 0) * 2 ^ (64 * (i + 4)) := by
  have hs3 := subb_limbs_step (i := i + 3)
    (subb_limbs_step (i := i + 2) (subb_limbs_step (i := i + 1) (subb_limbs_step hInv h0) h1) h2) h3
  rw [show i + 3 + 1 = i + 4 by omega,
    show 64 * (i + 1) = 64 * i + 64 by omega,
    show 64 * (i + 2) = 64 * i + 64 + 64 by omega,
    show 64 * (i + 3) = 64 * i + 64 + 64 + 64 by omega] at hs3
  rw [show 64 * (i + 4) = 64 * i + 64 + 64 + 64 + 64 by omega] at hs3 ⊢
  simp only [limbsVal4_toNat, Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm (if w4 = true then 1 else 0)] at hs3 ⊢
  omega

/-! ## 4. 4×4 Multiply Row & Combine Identities (`mul4x4`) -/

public theorem mul4x4_rowAcc_nat
    {a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 o0 o1 o2 o3 o4 : BitVec 64}
    {l0 h0 l1 h1 l2 h2 l3 h3 u1 u2 u3 u4 : Nat}
    {cx0 cx1 cx2 cx3 cx4 ox0 ox1 ox2 ox3 : Bool}
    (hm0 : h0 * 2 ^ 64 + l0 = a0.toNat * bj.toNat)
    (hm1 : h1 * 2 ^ 64 + l1 = a1.toNat * bj.toNat)
    (hm2 : h2 * 2 ^ 64 + l2 = a2.toNat * bj.toNat)
    (hm3 : h3 * 2 ^ 64 + l3 = a3.toNat * bj.toNat)
    (hcx0 : cx0.toNat * 2 ^ 64 + o0.toNat = acc0.toNat + l0)
    (hox0 : ox0.toNat * 2 ^ 64 + u1 = acc1.toNat + h0)
    (hcx1 : cx1.toNat * 2 ^ 64 + o1.toNat = u1 + l1 + cx0.toNat)
    (hox1 : ox1.toNat * 2 ^ 64 + u2 = acc2.toNat + h1 + ox0.toNat)
    (hcx2 : cx2.toNat * 2 ^ 64 + o2.toNat = u2 + l2 + cx1.toNat)
    (hox2 : ox2.toNat * 2 ^ 64 + u3 = acc3.toNat + h2 + ox1.toNat)
    (hcx3 : cx3.toNat * 2 ^ 64 + o3.toNat = u3 + l3 + cx2.toNat)
    (hox3 : ox3.toNat * 2 ^ 64 + u4 = h3 + 0 + ox2.toNat)
    (hcx4 : cx4.toNat * 2 ^ 64 + o4.toNat = u4 + 0 + cx3.toNat) :
    limbsVal [o0, o1, o2, o3, o4] =
      limbsVal [a0, a1, a2, a3] * bj.toNat + limbsVal [acc0, acc1, acc2, acc3] := by
  let B : Nat := 2 ^ 64
  have hox := add4_base (B := B) (a0 := acc1.toNat) (a1 := acc2.toNat) (a2 := acc3.toNat)
    (a3 := 0) (b0 := h0) (b1 := h1) (b2 := h2) (b3 := h3) hox0 hox1 hox2
    (by simpa [Nat.zero_add, Nat.add_zero] using hox3)
  have hcx := add4_base (B := B) (a0 := u1 + cx0.toNat) (a1 := u2) (a2 := u3) (a3 := u4)
    (b0 := l1) (b1 := l2) (b2 := l3) (b3 := 0) (by rw [hcx1]; omega) hcx2 hcx3
    (by simpa [Nat.add_zero] using hcx4)
  have halg : (ox3.toNat + cx4.toNat) * (B * (B * (B * (B * B)))) +
      (o0.toNat + B * (o1.toNat + B * (o2.toNat + B * (o3.toNat + B * o4.toNat)))) =
      (a0.toNat + B * (a1.toNat + B * (a2.toNat + B * a3.toNat))) * bj.toNat +
      (acc0.toNat + B * (acc1.toNat + B * (acc2.toNat + B * acc3.toNat))) := by
    have hoxB := congrArg (B * ·) hox
    have hcxB := congrArg (B * ·) hcx
    have hm1B := congrArg (B * ·) hm1
    have hm2B := congrArg ((B * B) * ·) hm2
    have hm3B := congrArg ((B * B * B) * ·) hm3
    rw [Nat.mul_comm (ox3.toNat + cx4.toNat), Nat.mul_add]
    rw [Nat.mul_comm ox3.toNat] at hoxB
    rw [Nat.mul_comm cx4.toNat] at hcxB
    rw [Nat.mul_comm cx0.toNat] at hcx0
    rw [Nat.mul_comm h0] at hm0
    rw [Nat.mul_comm h1] at hm1B
    rw [Nat.mul_comm h2] at hm2B
    rw [Nat.mul_comm h3] at hm3B
    dsimp only [B] at hoxB hcxB hm1B hm2B hm3B ⊢
    simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at hoxB hcxB hm1B hm2B hm3B ⊢
    omega
  have hlt1 := Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_right bj.toNat (Nat.le_of_lt (limbsVal4_lt_256 a0 a1 a2 a3)))
    (limbsVal4_lt_256 acc0 acc1 acc2 acc3)
  have hlt2 : 2 ^ 256 * bj.toNat + 2 ^ 256 ≤ B * (B * (B * (B * B))) := by
    rw [← Nat.mul_succ, ← pow64_mul4_eq,
      show B * (B * (B * (B * B))) = B * (B * (B * B)) * B from Nat.mul_comm B _]
    exact Nat.mul_le_mul_left _ bj.isLt
  rw [limbsVal5_toNat, limbsVal4_toNat, limbsVal4_toNat]
  exact drop_high_carry halg (by simpa only [limbsVal4_toNat] using Nat.lt_of_lt_of_le hlt1 hlt2)

public theorem mul4x4_row0_nat
    {a0 a1 a2 a3 b0 r0 t1 t2 t3 t4 : BitVec 64}
    {h0 l1 h1 l2 h2 l3 h3 : Nat} {c0 c1 c2 c3 : Bool}
    (hm0 : h0 * 2 ^ 64 + r0.toNat = a0.toNat * b0.toNat)
    (hm1 : h1 * 2 ^ 64 + l1 = a1.toNat * b0.toNat)
    (hm2 : h2 * 2 ^ 64 + l2 = a2.toNat * b0.toNat)
    (hm3 : h3 * 2 ^ 64 + l3 = a3.toNat * b0.toNat)
    (ha0 : c0.toNat * 2 ^ 64 + t1.toNat = h0 + l1)
    (ha1 : c1.toNat * 2 ^ 64 + t2.toNat = h1 + l2 + c0.toNat)
    (ha2 : c2.toNat * 2 ^ 64 + t3.toNat = h2 + l3 + c1.toNat)
    (ha3 : c3.toNat * 2 ^ 64 + t4.toNat = h3 + 0 + c2.toNat) :
    limbsVal [r0, t1, t2, t3, t4] = limbsVal [a0, a1, a2, a3] * b0.toNat := by
  simpa using mul4x4_rowAcc_nat (acc0 := 0#64) (acc1 := 0#64) (acc2 := 0#64) (acc3 := 0#64)
    (u1 := h0) (u2 := h1) (u3 := h2) (u4 := h3)
    (cx0 := false) (ox0 := false) (ox1 := false) (ox2 := false) (ox3 := false)
    hm0 hm1 hm2 hm3 (by simp) (by simp) (by simpa using ha0) (by simp) ha1 (by simp) ha2
    (by simp) ha3

public theorem mul4x4_combine_nat
    {a0 a1 a2 a3 b0 b1 b2 b3 r0 r1 r2 r3 r4 r5 r6 r7 t1 t2 t3 t4 u2 u3 u4 u5 v3 v4 v5 v6 :
      BitVec 64}
    (hr0 : limbsVal [r0, t1, t2, t3, t4] = limbsVal [a0, a1, a2, a3] * b0.toNat)
    (hr1 : limbsVal [r1, u2, u3, u4, u5] =
      limbsVal [a0, a1, a2, a3] * b1.toNat + limbsVal [t1, t2, t3, t4])
    (hr2 : limbsVal [r2, v3, v4, v5, v6] =
      limbsVal [a0, a1, a2, a3] * b2.toNat + limbsVal [u2, u3, u4, u5])
    (hr3 : limbsVal [r3, r4, r5, r6, r7] =
      limbsVal [a0, a1, a2, a3] * b3.toNat + limbsVal [v3, v4, v5, v6]) :
    limbsVal [r0, r1, r2, r3, r4, r5, r6, r7] =
      limbsVal [a0, a1, a2, a3] * limbsVal [b0, b1, b2, b3] := by
  generalize limbsVal [a0, a1, a2, a3] = A at hr0 hr1 hr2 hr3 ⊢
  let B : Nat := 2 ^ 64
  have hr1B := congrArg (B * ·) hr1
  have hr2B := congrArg ((B * B) * ·) hr2
  have hr3B := congrArg ((B * B * B) * ·) hr3
  dsimp only [B] at hr1B hr2B hr3B
  simp only [limbsVal, Nat.mul_zero, Nat.add_zero] at hr0 hr1B hr2B hr3B ⊢
  simp only [Nat.mul_add, Nat.mul_left_comm A (2 ^ 64)] at hr0 hr1B hr2B hr3B ⊢
  simp only [← Nat.mul_assoc] at hr0 hr1B hr2B hr3B ⊢
  omega

/-! ## 5. `mul_1` and Dual-Carry `addmul_1` Algebraic Step Lemmas (1× and 4×) -/

public theorem mul1_step1_nat {b m carry s cy : BitVec 64} {lo hi : Nat} {c d : Bool}
    (hm : hi * 2 ^ 64 + lo = b.toNat * m.toNat)
    (ha : c.toNat * 2 ^ 64 + s.toNat = lo + carry.toNat)
    (hc : d.toNat * 2 ^ 64 + cy.toNat = hi + 0 + c.toNat) :
    s.toNat + 2 ^ 64 * cy.toNat = b.toNat * m.toNat + carry.toNat := by
  have halg : d.toNat * (2 ^ 64 * 2 ^ 64) + (s.toNat + 2 ^ 64 * cy.toNat) =
      b.toNat * m.toNat + carry.toNat := by
    have hc' := congrArg (2 ^ 64 * ·) hc
    rw [Nat.mul_comm d.toNat] at hc' ⊢
    rw [Nat.mul_comm c.toNat] at ha
    rw [Nat.mul_comm hi] at hm
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hc' ⊢
    omega
  have hlt : b.toNat * m.toNat + carry.toNat < 2 ^ 64 * 2 ^ 64 := by
    have h := mac_bound b m carry 0#64; simpa using h
  exact drop_high_carry halg hlt

public theorem mul1_step4_nat
    {b0 b1 b2 b3 m carry s0 s1 s2 s3 cy : BitVec 64}
    {l0 h0 l1 h1 l2 h2 l3 h3 : Nat} {c0 c1 c2 c3 d : Bool}
    (hm0 : h0 * 2 ^ 64 + l0 = b0.toNat * m.toNat)
    (hm1 : h1 * 2 ^ 64 + l1 = b1.toNat * m.toNat)
    (hm2 : h2 * 2 ^ 64 + l2 = b2.toNat * m.toNat)
    (hm3 : h3 * 2 ^ 64 + l3 = b3.toNat * m.toNat)
    (ha0 : c0.toNat * 2 ^ 64 + s0.toNat = l0 + carry.toNat)
    (ha1 : c1.toNat * 2 ^ 64 + s1.toNat = l1 + h0 + c0.toNat)
    (ha2 : c2.toNat * 2 ^ 64 + s2.toNat = l2 + h1 + c1.toNat)
    (ha3 : c3.toNat * 2 ^ 64 + s3.toNat = l3 + h2 + c2.toNat)
    (hcy : d.toNat * 2 ^ 64 + cy.toNat = h3 + 0 + c3.toNat) :
    limbsVal [s0, s1, s2, s3] + 2 ^ 256 * cy.toNat =
      limbsVal [b0, b1, b2, b3] * m.toNat + carry.toNat := by
  have h := mul4x4_rowAcc_nat (a0 := b0) (a1 := b1) (a2 := b2) (a3 := b3) (bj := m)
    (acc0 := carry) (acc1 := 0#64) (acc2 := 0#64) (acc3 := 0#64)
    (o0 := s0) (o1 := s1) (o2 := s2) (o3 := s3) (o4 := cy)
    (u1 := h0) (u2 := h1) (u3 := h2) (u4 := h3)
    (cx0 := c0) (cx1 := c1) (cx2 := c2) (cx3 := c3) (cx4 := d)
    (ox0 := false) (ox1 := false) (ox2 := false) (ox3 := false)
    hm0 hm1 hm2 hm3 (by rw [ha0]; omega) (by simp)
    (by rw [ha1]; omega) (by simp) (by rw [ha2]; omega) (by simp) (by rw [ha3]; omega)
    (by simp) hcy
  have h5 : limbsVal [s0, s1, s2, s3, cy] = limbsVal [s0, s1, s2, s3] + 2 ^ 256 * cy.toNat := by
    rw [limbsVal5_toNat, limbsVal4_toNat, ← pow64_mul4_eq]
    simp only [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [h5] at h
  simpa [limbsVal4_toNat] using h

public theorem addmul1_step1_nat
    {cur b m carry o0 c2 : BitVec 64} {lo hi t0 c1 : Nat} {ox cx d1 d2 : Bool}
    (hm : hi * 2 ^ 64 + lo = b.toNat * m.toNat)
    (ht : ox.toNat * 2 ^ 64 + t0 = lo + carry.toNat)
    (ho : cx.toNat * 2 ^ 64 + o0.toNat = cur.toNat + t0)
    (hc1 : d1.toNat * 2 ^ 64 + c1 = hi + 0 + ox.toNat)
    (hc2 : d2.toNat * 2 ^ 64 + c2.toNat = c1 + 0 + cx.toNat) :
    o0.toNat + 2 ^ 64 * c2.toNat = cur.toNat + b.toNat * m.toNat + carry.toNat := by
  have halg : (d1.toNat + d2.toNat) * (2 ^ 64 * 2 ^ 64) + (o0.toNat + 2 ^ 64 * c2.toNat) =
      cur.toNat + b.toNat * m.toNat + carry.toNat := by
    have hc1' := congrArg (2 ^ 64 * ·) hc1
    have hc2' := congrArg (2 ^ 64 * ·) hc2
    rw [Nat.mul_comm (d1.toNat + d2.toNat), Nat.mul_add]
    rw [Nat.mul_comm d1.toNat] at hc1'
    rw [Nat.mul_comm d2.toNat] at hc2'
    rw [Nat.mul_comm ox.toNat] at ht
    rw [Nat.mul_comm cx.toNat] at ho
    rw [Nat.mul_comm hi] at hm
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hc1' hc2' ⊢
    omega
  have hlt : cur.toNat + b.toNat * m.toNat + carry.toNat < 2 ^ 64 * 2 ^ 64 := by
    have h := mac_bound b m cur carry; omega
  exact drop_high_carry halg hlt

public theorem addmul1_step4_nat
    {cur0 cur1 cur2 cur3 b0 b1 b2 b3 m carry o0 o1 o2 o3 c2 : BitVec 64}
    {l0 h0 l1 h1 l2 h2 l3 h3 t0 t1 t2 t3 c1 : Nat}
    {ox0 ox1 ox2 ox3 cx0 cx1 cx2 cx3 d1 d2 : Bool}
    (hm0 : h0 * 2 ^ 64 + l0 = b0.toNat * m.toNat)
    (hm1 : h1 * 2 ^ 64 + l1 = b1.toNat * m.toNat)
    (hm2 : h2 * 2 ^ 64 + l2 = b2.toNat * m.toNat)
    (hm3 : h3 * 2 ^ 64 + l3 = b3.toNat * m.toNat)
    (ht0 : ox0.toNat * 2 ^ 64 + t0 = l0 + carry.toNat)
    (ho0 : cx0.toNat * 2 ^ 64 + o0.toNat = cur0.toNat + t0)
    (ht1 : ox1.toNat * 2 ^ 64 + t1 = l1 + h0 + ox0.toNat)
    (ho1 : cx1.toNat * 2 ^ 64 + o1.toNat = cur1.toNat + t1 + cx0.toNat)
    (ht2 : ox2.toNat * 2 ^ 64 + t2 = l2 + h1 + ox1.toNat)
    (ho2 : cx2.toNat * 2 ^ 64 + o2.toNat = cur2.toNat + t2 + cx1.toNat)
    (ht3 : ox3.toNat * 2 ^ 64 + t3 = l3 + h2 + ox2.toNat)
    (ho3 : cx3.toNat * 2 ^ 64 + o3.toNat = cur3.toNat + t3 + cx2.toNat)
    (hc1 : d1.toNat * 2 ^ 64 + c1 = h3 + 0 + ox3.toNat)
    (hc2 : d2.toNat * 2 ^ 64 + c2.toNat = c1 + 0 + cx3.toNat) :
    limbsVal [o0, o1, o2, o3] + 2 ^ 256 * c2.toNat =
      limbsVal [cur0, cur1, cur2, cur3] + limbsVal [b0, b1, b2, b3] * m.toNat + carry.toNat := by
  let B : Nat := 2 ^ 64
  have hox := add4_base (B := B) (a0 := l1 + ox0.toNat) (a1 := l2) (a2 := l3) (a3 := 0)
    (b0 := h0) (b1 := h1) (b2 := h2) (b3 := h3)
    (by rw [ht1]; omega) ht2 ht3 (by simpa [Nat.zero_add, Nat.add_zero] using hc1)
  have hcx := add4_base (B := B) (a0 := cur0.toNat) (a1 := cur1.toNat) (a2 := cur2.toNat)
    (a3 := cur3.toNat) (b0 := t0) (b1 := t1) (b2 := t2) (b3 := t3) ho0 ho1 ho2 ho3
  have halg : (d1.toNat + d2.toNat) * (B * (B * (B * (B * B)))) +
      (limbsVal [o0, o1, o2, o3] + B * (B * (B * B)) * c2.toNat) =
      limbsVal [cur0, cur1, cur2, cur3] + limbsVal [b0, b1, b2, b3] * m.toNat + carry.toNat := by
    rw [limbsVal4_toNat, limbsVal4_toNat, limbsVal4_toNat]
    have hoxB := congrArg (B * ·) hox
    have hc2B := congrArg ((B * (B * (B * B))) * ·) hc2
    have hm1B := congrArg (B * ·) hm1
    have hm2B := congrArg ((B * B) * ·) hm2
    have hm3B := congrArg ((B * B * B) * ·) hm3
    rw [Nat.mul_comm (d1.toNat + d2.toNat), Nat.mul_add]
    rw [Nat.mul_comm d1.toNat] at hoxB
    rw [Nat.mul_comm d2.toNat] at hc2B
    rw [Nat.mul_comm cx3.toNat] at hcx
    rw [Nat.mul_comm ox0.toNat] at ht0
    rw [Nat.mul_comm h0] at hm0
    rw [Nat.mul_comm h1] at hm1B
    rw [Nat.mul_comm h2] at hm2B
    rw [Nat.mul_comm h3] at hm3B
    dsimp only [B] at hoxB hcx hc2B hm1B hm2B hm3B ⊢
    simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at hoxB hcx hc2B hm1B hm2B hm3B ⊢
    omega
  have hB4 : B * (B * (B * B)) = 2 ^ 256 := pow64_mul4_eq
  have hlt : limbsVal [cur0, cur1, cur2, cur3] + limbsVal [b0, b1, b2, b3] * m.toNat +
      carry.toNat < B * (B * (B * (B * B))) := by
    have hsumLe : limbsVal [cur0, cur1, cur2, cur3] + limbsVal [b0, b1, b2, b3] * m.toNat +
        carry.toNat ≤ (2 ^ 256 - 1) + (2 ^ 256 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_pred_of_lt (limbsVal4_lt_256 cur0 cur1 cur2 cur3))
        (Nat.mul_le_mul (Nat.le_pred_of_lt (limbsVal4_lt_256 b0 b1 b2 b3))
          (Nat.le_pred_of_lt m.isLt))) (Nat.le_pred_of_lt carry.isLt)
    rw [show B * (B * (B * (B * B))) = 2 ^ 256 * 2 ^ 64 by rw [hB4, Nat.mul_comm]]
    exact Nat.lt_of_le_of_lt hsumLe (by decide)
  rw [← hB4]
  exact drop_high_carry halg hlt

/-! ## 6. Squaring Decomposition & Fused Double+Diagonal Step (`bn_sqr_basecase`) -/

/-- Strict upper-triangle off-diagonal sum over rows `0 ≤ r < i` for an `n`-limb number `xs`:
`∑_{r < i} a[r] * B^r * (limbsVal ((xs.take n).drop (r + 1)) * B^(r + 1))`. -/
@[expose] public def sqrOffDiagSum (xs : List (BitVec 64)) (n : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    sqrOffDiagSum xs n i +
      2 ^ (64 * (2 * i + 1)) * ((xs[i]!).toNat * limbsVal ((xs.take n).drop (i + 1)))

/-- Diagonal square sum over `0 ≤ r < i`: `∑_{r < i} a[r]^2 * B^(2*r)`. -/
@[expose] public def sqrDiagSum (xs : List (BitVec 64)) : Nat → Nat
  | 0 => 0
  | i + 1 => sqrDiagSum xs i + 2 ^ (64 * (2 * i)) * ((xs[i]!).toNat * (xs[i]!).toNat)

private theorem sqrOffDiagSum_succ_n (xs : List (BitVec 64)) (n i : Nat)
    (hin : i ≤ n) (hn : n + 1 ≤ xs.length) :
    sqrOffDiagSum xs (n + 1) i =
      sqrOffDiagSum xs n i + 2 ^ (64 * n) * ((xs[n]'(by omega)).toNat * limbsVal (xs.take i)) := by
  induction i with
  | zero => simp [sqrOffDiagSum]
  | succ i ih =>
    simp only [sqrOffDiagSum]
    rw [ih (by omega)]
    have hdrop : (xs.take (n + 1)).drop (i + 1) =
        (xs.take n).drop (i + 1) ++ [xs[n]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by omega),
        List.drop_append_of_le_length (by rw [List.length_take_of_le (by omega)]; omega)]
    have hlenDrop : ((xs.take n).drop (i + 1)).length = n - (i + 1) := by
      rw [List.length_drop, List.length_take_of_le (by omega)]
    rw [hdrop, limbsVal_append, hlenDrop, limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
    rw [limbsVal_take_succ (by omega : i < xs.length), getElem!_pos xs i (by omega)]
    have hpow1 : 2 ^ (64 * (2 * i + 1)) * 2 ^ (64 * (n - (i + 1))) =
        2 ^ (64 * n) * 2 ^ (64 * i) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    generalize 2 ^ (64 * (2 * i + 1)) = P1 at hpow1 ⊢
    generalize 2 ^ (64 * (n - (i + 1))) = P2 at hpow1 ⊢
    generalize 2 ^ (64 * n) = Pn at hpow1 ⊢
    generalize 2 ^ (64 * i) = Pi at hpow1 ⊢
    generalize (xs[i]'(by omega)).toNat = xi
    generalize (xs[n]'(by omega)).toNat = xn
    have hkey : P1 * (xi * (P2 * xn)) = Pn * (xn * (Pi * xi)) := by
      calc P1 * (xi * (P2 * xn)) = (P1 * P2) * (xi * xn) := by
              rw [← Nat.mul_assoc xi P2 xn, Nat.mul_comm xi P2, Nat.mul_assoc P2 xi xn,
                ← Nat.mul_assoc P1 P2]
        _ = (Pn * Pi) * (xn * xi) := by rw [hpow1, Nat.mul_comm xi xn]
        _ = Pn * (xn * (Pi * xi)) := by
              rw [Nat.mul_assoc Pn Pi, ← Nat.mul_assoc Pi xn xi, Nat.mul_comm Pi xn,
                Nat.mul_assoc xn Pi xi]
    simp only [Nat.mul_add]
    omega

public theorem sqrOffDiagSum_self_eq_pred (xs : List (BitVec 64)) {n : Nat} (hn : 1 ≤ n) :
    sqrOffDiagSum xs n n = sqrOffDiagSum xs n (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [sqrOffDiagSum, Nat.add_sub_cancel]
  have hnil : (xs.take (k + 1)).drop (k + 1) = [] :=
    List.drop_eq_nil_of_le (List.length_take_le _ _)
  rw [hnil, limbsVal_nil, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

/-- Exact squaring decomposition: `2 * offDiag + diag = (limbsVal (xs.take n))^2`. -/
public theorem sqr_decomp_nat (xs : List (BitVec 64)) (n : Nat) (hn : n ≤ xs.length) :
    2 * sqrOffDiagSum xs n n + sqrDiagSum xs n =
      limbsVal (xs.take n) * limbsVal (xs.take n) := by
  induction n with
  | zero => simp [sqrOffDiagSum, sqrDiagSum]
  | succ n ih =>
    rw [sqrOffDiagSum_self_eq_pred xs (by omega), Nat.add_sub_cancel,
      sqrOffDiagSum_succ_n xs n n (Nat.le_refl _) hn, sqrDiagSum,
      getElem!_pos xs n (by omega), limbsVal_take_succ (by omega : n < xs.length)]
    have hprev := ih (by omega)
    have hpow : 2 ^ (64 * (2 * n)) = 2 ^ (64 * n) * 2 ^ (64 * n) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    generalize limbsVal (xs.take n) = A at hprev ⊢
    generalize (xs[n]'(by omega)).toNat = an
    generalize (2 : Nat) ^ (64 * n) = P
    rw [Nat.mul_add (A + P * an), Nat.add_mul A (P * an) A, Nat.add_mul A (P * an) (P * an),
      Nat.mul_comm A (P * an), Nat.mul_add 2]
    have h1 : 2 * (P * (an * A)) = P * an * A + P * an * A := by
      rw [Nat.two_mul]; simp only [← Nat.mul_assoc]
    have h2 : P * an * (P * an) = P * P * (an * an) := by
      rw [← Nat.mul_assoc (P * an) P an, Nat.mul_assoc P an P, Nat.mul_comm an P,
        ← Nat.mul_assoc P P an, Nat.mul_assoc (P * P) an an]
    rw [h1, h2]; omega

/-- Fused 2-limb shift-by-1 + diagonal add step for `bn_sqr_basecase`. -/
public theorem sqr_fused_step_nat
    {w0 w1 ai s0 s1 sh_c : BitVec 64} {dlo dhi : Nat} {cy0 cy1 cy2 : Bool}
    (hsh : sh_c.toNat ≤ 1)
    (hm : dhi * 2 ^ 64 + dlo = ai.toNat * ai.toNat)
    (ha0 : cy1.toNat * 2 ^ 64 + s0.toNat =
      ((w0 <<< (1#64 : BitVec 64)) ||| sh_c).toNat + dlo + cy0.toNat)
    (ha1 : cy2.toNat * 2 ^ 64 + s1.toNat =
      ((w1 <<< (1#64 : BitVec 64)) ||| (w0 >>> (63#64 : BitVec 64))).toNat + dhi + cy1.toNat) :
    (s0.toNat + 2 ^ 64 * s1.toNat) +
        (cy2.toNat + (w1 >>> (63#64 : BitVec 64)).toNat) * 2 ^ 128 =
      2 * (w0.toNat + 2 ^ 64 * w1.toNat) + ai.toNat * ai.toNat + (cy0.toNat + sh_c.toNat) ∧
    (w1 >>> (63#64 : BitVec 64)).toNat ≤ 1 := by
  have h1 : (1#64 : BitVec 64).toNat < 64 := by decide
  have hsh0 := shl_step_nat w0 1#64 sh_c h1 (by change sh_c.toNat < 2 ^ 1; omega)
  have hsh1 := shl_step_nat w1 1#64 (w0 >>> 63#64) h1
    (by simpa [show (64#64 : BitVec 64) - 1#64 = 63#64 from rfl] using hsh0.2)
  rw [show (64#64 : BitVec 64) - 1#64 = 63#64 from rfl,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.pow_one] at hsh0 hsh1
  have hadd := add128_combine_ci ha0 ha1
  refine ⟨?_, by omega⟩
  have h2_128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  have hsh0' := hsh0.1
  have hsh1' := congrArg (2 ^ 64 * ·) hsh1.1
  rw [h2_128, hm, Nat.mul_comm cy2.toNat, Nat.mul_comm s1.toNat,
    Nat.mul_comm (w1 <<< 1#64 ||| w0 >>> 63#64).toNat] at hadd
  rw [h2_128, Nat.mul_comm (cy2.toNat + _)]
  rw [Nat.mul_comm w0.toNat 2] at hsh0'
  rw [Nat.mul_comm w1.toNat 2] at hsh1'
  simp only [Nat.mul_add, ← Nat.mul_assoc,
    Nat.mul_left_comm (2 ^ 64) 2 w1.toNat] at hadd hsh0' hsh1' ⊢
  omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
