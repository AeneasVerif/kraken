module

public import LeanQbe.T.Amd64.IselVecF64Lemmas

/-!
# SysV x64 AVX2 `v4f64` & Pure-XMM Bitwise Soundness (`IselVecAvx2Lemmas`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves `x64Mach.FallsTo` soundness for:
* Pure-VEX bitwise `.and` / `.xor` on `f64`, `v2f64`, and `v4f64`.
* VEX256 `v4f64` `.fadd` (`vaddpd`), `.fsub` (`vsubpd`), `.fmul` (`vmulpd`), `.ffma`
  (`vfmadd231pd`), `.fabs`, and `.fneg`.
* VEX128/VEX256 `mkpair` / `unpair` bridges between `f64`, `v2f64`, and `v4f64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Kraken.X64
open scoped LeanQbe.T.BvHom

/-! ## 1. `RegMm` BEq, Frame & `v2f64` / `v4f64` Bit-Layout Helpers -/

private theorem regMm_beq_self (r : RegMm) : (r == r) = true := by
  cases r <;> rfl

private theorem setWidth_512_128_64_local (v : BitVec 64) :
    ((v.setWidth 128).setWidth 512).setWidth 64 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]
private theorem setWidth_512_256 (v : BitVec 256) : (v.setWidth 512).setWidth 256 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq]
private theorem setWidth_512_128 (v : BitVec 128) : (v.setWidth 512).setWidth 128 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq]
private theorem not_mem_vecScratch1 {vd vr : RegMm} (hvr : vr ∉ [vd] ++ x64VecScratch) :
    vr ≠ vd ∧ vr ≠ .mm14 ∧ vr ≠ .mm15 :=
  ⟨fun h => hvr (h ▸ List.mem_cons_self),
   fun h => hvr (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)),
   fun h => hvr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)))⟩
private theorem not_mem_vecScratch2 {v0 v1 vr : RegMm} (hvr : vr ∉ [v0, v1] ++ x64VecScratch) :
    vr ≠ v0 ∧ vr ≠ v1 ∧ vr ≠ .mm14 ∧ vr ≠ .mm15 :=
  ⟨fun h => hvr (h ▸ List.mem_cons_self),
   fun h => hvr (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)),
   fun h => hvr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))),
   fun h => hvr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
     (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))))⟩
private theorem mem_pargVecs_self {t : Ty} (vr : RegMm) : vr ∈ pargVecs (t := t) (.vec vr) :=
  List.mem_cons_self
private theorem mem_tupArgVecs1 {t : Ty} (vr : RegMm) :
    vr ∈ tupArgVecs (R := Reg64) (C := CondCode) (ts := [t]) (.vec vr, ()) := List.mem_cons_self
private theorem mem_tupDstVecs1 {t : Ty} (vr : RegMm) :
    vr ∈ tupDstVecs (R := Reg64) (C := CondCode) (ts := [t]) (.vec vr, ()) := List.mem_cons_self

private theorem toBits_vec_eq_append {k : Nat} (lo hi : Val (Ty.vec k f64)) :
    toBits (Ty.vec (k + 1) f64) (lo, hi) =
      toBits (Ty.vec k f64) hi ++ toBits (Ty.vec k f64) lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [Ty.vec, toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append]

private theorem getLsbD_bvOfLanes_64 {k : Nat} (f : Nat → BitVec 64) (i : Nat) (hi : i < 64 * k) :
    (LeanQbe.T.bvOfLanes (64 * k) 64 f).getLsbD i = (f (i / 64)).getLsbD (i % 64) := by
  have hfold : ∀ (n : Nat),
      ((List.range n).foldl (fun acc j => acc ||| ((f j).setWidth (64 * k) <<< (64 * j)))
        0#(64 * k)).getLsbD i = if i / 64 < n then (f (i / 64)).getLsbD (i % 64) else false := by
    intro n
    induction n with
    | zero => simp [Nat.not_lt_zero]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        ih, hi, decide_true, Bool.true_and]
      rcases Nat.lt_or_ge i (64 * n) with hlt | hge
      · have hd1 : i / 64 < n := by omega
        have hd2 : i / 64 < n + 1 := by omega
        simp [hlt, hd1, hd2]
      · have hge1 : ¬(i / 64 < n) := by omega
        have hnotlt : ¬(i < 64 * n) := by omega
        rcases Nat.lt_or_ge i (64 * (n + 1)) with hlt2 | hge2
        · have hd : i / 64 = n := by omega
          have hsub : i - 64 * n = i % 64 := by omega
          have hmod : i % 64 < 64 * k := by omega
          simp [hnotlt, hd, hsub, hmod]
        · have hd2 : ¬(i / 64 < n + 1) := by omega
          have hgec : 64 ≤ i - 64 * n := by omega
          simp [hge1, hd2, BitVec.getLsbD_of_ge (f n) _ hgec]
  rw [LeanQbe.T.bvOfLanes, hfold]
  have hdiv : i / 64 < k := by omega
  rw [show 64 * k / 64 = k from by omega, ite_eq_left (by simp [hdiv])]

private theorem ofLanes64_append {n : Nat} (f : Nat → BitVec 64) :
    LeanQbe.T.bvOfLanes (64 * (n + n)) 64 f =
      (LeanQbe.T.bvOfLanes (64 * n) 64 (fun j => f (n + j)) ++
       LeanQbe.T.bvOfLanes (64 * n) 64 f).cast (Nat.mul_add 64 n n).symm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvOfLanes_64 f i hi, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt : i < 64 * n
  · simp only [hlt, ↓reduceIte, getLsbD_bvOfLanes_64 f i hlt]
  · simp only [hlt, ↓reduceIte]
    have hge := Nat.le_of_not_lt hlt
    have hsub := Nat.sub_lt_left_of_lt_add hge (Nat.mul_add 64 n n ▸ hi)
    rw [getLsbD_bvOfLanes_64 _ (i - 64 * n) hsub]
    conv => lhs; rw [(Nat.add_sub_of_le hge).symm]
    rw [Nat.mul_add_div (by decide : 0 < 64), Nat.mul_add_mod]

private theorem ofLanes64_succ {k : Nat} (f : Nat → BitVec 64) :
    LeanQbe.T.bvOfLanes (64 * (k + 1)) 64 f =
      (LeanQbe.T.bvOfLanes (64 * k) 64 (fun j => f (j + 1)) ++ f 0).cast
        (Nat.mul_succ 64 k).symm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvOfLanes_64 f i hi, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp only [hlt, ↓reduceIte, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    have hge := Nat.le_of_not_lt hlt
    have hsub := Nat.sub_lt_left_of_lt_add hge (Nat.add_comm (64 * k) 64 ▸ (Nat.mul_succ 64 k ▸ hi))
    rw [getLsbD_bvOfLanes_64 _ (i - 64) hsub]
    conv => lhs; rw [(Nat.add_sub_of_le hge).symm]
    rw [Nat.add_div_left _ (by decide : 0 < 64), Nat.add_mod_left]

private theorem ofLanes64_4_eq (f : Nat → BitVec 64) :
    LeanQbe.T.bvOfLanes 256 64 f = toBits (Ty.vec 2 f64) ((f 0, f 1), (f 2, f 3)) := by
  have h1 (g : Nat → BitVec 64) : LeanQbe.T.bvOfLanes 64 64 g = g 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_bvOfLanes_64 (k := 1) g i hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  have h2 (g : Nat → BitVec 64) : LeanQbe.T.bvOfLanes 128 64 g = g 1 ++ g 0 := by
    have h := ofLanes64_append (n := 1) g; rw [h1, h1, BitVec.cast_eq] at h; exact h
  have h4 : LeanQbe.T.bvOfLanes 256 64 f = (f 3 ++ f 2) ++ (f 1 ++ f 0) := by
    have h := ofLanes64_append (n := 2) f; rw [h2, h2, BitVec.cast_eq] at h; exact h
  rw [h4, toBits_vec_eq_append (k := 1), toBits_vec_eq_append (k := 0),
    toBits_vec_eq_append (k := 0)]; rfl

private theorem toBits_v4f64_eq_ofLanes (x0 x1 x2 x3 : BitVec 64) :
    toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3)) =
      LeanQbe.T.bvOfLanes 256 64 (fun j => [x0, x1, x2, x3].getD j 0#64) :=
  (ofLanes64_4_eq (fun j => [x0, x1, x2, x3].getD j 0#64)).symm

private theorem ofLanes64_eq_of_lt {k : Nat} {g h : Nat → BitVec 64}
    (heq : ∀ j, j < k → g j = h j) :
    LeanQbe.T.bvOfLanes (64 * k) 64 g = LeanQbe.T.bvOfLanes (64 * k) 64 h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvOfLanes_64 g i hi, getLsbD_bvOfLanes_64 h i hi,
    heq _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_comm 64 k ▸ hi))]

private theorem lane_ofLanes64 {k : Nat} (f : Nat → BitVec 64) {j : Nat} (hj : j < k) :
    (LeanQbe.T.bvOfLanes (64 * k) 64 f).lane 64 j = f j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (64 * j))
    (Nat.mul_succ 64 j ▸ Nat.mul_le_mul_left 64 hj)
  rw [getLsbD_bvOfLanes_64 f _ hlt,
    Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt hi, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem fin4_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (j : Nat) (hj : j < 4) : P j := by
  rcases j with _ | _ | _ | _ | j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 4 j))

private theorem packedBinOp64_v4f64 (f : BitVec 64 → BitVec 64 → BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    BitVec.packedBinOp (simdW := .W256) .W64 f
      (toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)))
      (toBits (Ty.vec 2 f64) ((b0, b1), (b2, b3))) =
    toBits (Ty.vec 2 f64) ((f a0 b0, f a1 b1), (f a2 b2, f a3 b3)) := by
  rw [toBits_v4f64_eq_ofLanes, toBits_v4f64_eq_ofLanes, toBits_v4f64_eq_ofLanes]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 256 := hi
  have hdiv : i / 64 < 4 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi'
  rw [getLsbD_packedBinOp .W64 _ _ _ (by decide) i hi,
    getLsbD_bvOfLanes_64 (k := 4) _ i hi',
    lane_ofLanes64 (k := 4) _ hdiv, lane_ofLanes64 (k := 4) _ hdiv]
  revert hdiv; generalize i / 64 = j
  intro hj; exact fin4_cases (P := fun k =>
    (f ([a0, a1, a2, a3].getD k 0#64) ([b0, b1, b2, b3].getD k 0#64)).getLsbD (i % 64) =
      ([f a0 b0, f a1 b1, f a2 b2, f a3 b3].getD k 0#64).getLsbD (i % 64)) rfl rfl rfl rfl j hj

private theorem packedTerOp64_cast {m1 m2 : Nat}
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (h : m1 = m2) (x y z : BitVec m1) :
    BitVec.packedTerOp 64 f (x.cast h) (y.cast h) (z.cast h) =
      (BitVec.packedTerOp 64 f x y z).cast h := by
  subst h; rfl

private theorem packedTerOp64_step {n : Nat}
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (hi1 hi2 hi3 : BitVec n) (lo1 lo2 lo3 : BitVec 64) :
    BitVec.packedTerOp 64 f (hi1 ++ lo1) (hi2 ++ lo2) (hi3 ++ lo3) =
      BitVec.packedTerOp 64 f hi1 hi2 hi3 ++ f lo1 lo2 lo3 := by
  have ht : ∀ (a : BitVec n) (b : BitVec 64), (a ++ b).take 64 = b := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  have hd : ∀ (a : BitVec n) (b : BitVec 64),
      (a ++ b).drop 64 = a.cast (Nat.add_sub_cancel n 64).symm := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hge : ¬(64 + i < 64) := Nat.not_lt.mpr (Nat.le_add_right 64 i)
    simp only [BitVec.drop, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_cast,
      hi, decide_true, Bool.true_and, hge, ↓reduceIte, Nat.add_sub_cancel_left]
  have hcond : ¬(64 = 0 ∨ n + 64 < 64) :=
    fun h => h.elim (by decide) (Nat.not_lt.mpr (Nat.le_add_left 64 n))
  conv => lhs; unfold BitVec.packedTerOp
  rw [dite_eq_right hcond, ht, ht, ht, hd, hd, hd, packedTerOp64_cast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [show BitVec.append = HAppend.hAppend from rfl]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]

private theorem packedTerOp64_ofLanes (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (k : Nat) (g h l : Nat → BitVec 64) :
    BitVec.packedTerOp 64 f (LeanQbe.T.bvOfLanes (64 * k) 64 g)
      (LeanQbe.T.bvOfLanes (64 * k) 64 h) (LeanQbe.T.bvOfLanes (64 * k) 64 l) =
    LeanQbe.T.bvOfLanes (64 * k) 64 (fun j => f (g j) (h j) (l j)) := by
  induction k generalizing g h l with
  | zero => unfold BitVec.packedTerOp LeanQbe.T.bvOfLanes; rfl
  | succ k ih =>
    rw [ofLanes64_succ g, ofLanes64_succ h, ofLanes64_succ l,
      ofLanes64_succ (fun j => f (g j) (h j) (l j)),
      packedTerOp64_cast, packedTerOp64_step, ih]

private theorem packedTerOp64_v4f64 (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    BitVec.packedTerOp 64 f
      (toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)))
      (toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)))
      (toBits (Ty.vec 2 f64) ((b0, b1), (b2, b3))) =
    toBits (Ty.vec 2 f64) ((f c0 a0 b0, f c1 a1 b1), (f c2 a2 b2, f c3 a3 b3)) := by
  rw [toBits_v4f64_eq_ofLanes, toBits_v4f64_eq_ofLanes, toBits_v4f64_eq_ofLanes,
    toBits_v4f64_eq_ofLanes, packedTerOp64_ofLanes f 4]
  exact ofLanes64_eq_of_lt (k := 4) (fin4_cases rfl rfl rfl rfl)

private theorem packedBinOp64_256_bitop (bop : BitVec 256 → BitVec 256 → BitVec 256)
    (f : BitVec 64 → BitVec 64 → BitVec 64) (op : Bool → Bool → Bool)
    (h256 : ∀ (x y : BitVec 256) i, i < 256 →
      (bop x y).getLsbD i = op (x.getLsbD i) (y.getLsbD i))
    (hf : ∀ a b k, k < 64 → (f a b).getLsbD k = op (a.getLsbD k) (b.getLsbD k))
    (x y : BitVec 256) : bop x y = BitVec.packedBinOp (simdW := .W256) .W64 f x y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmod : i % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [h256 x y i hi, getLsbD_packedBinOp .W64 _ x y (by decide) i hi, hf _ _ _ hmod]
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and,
    Nat.div_add_mod]

private theorem packedBinOp64_256_xor (x y : BitVec 256) :
    x ^^^ y = BitVec.packedBinOp (simdW := .W256) .W64 (· ^^^ ·) x y :=
  packedBinOp64_256_bitop (· ^^^ ·) (· ^^^ ·) xor
    (fun _ _ _ _ => BitVec.getLsbD_xor) (fun _ _ _ _ => BitVec.getLsbD_xor) x y
private theorem packedBinOp64_256_and (x y : BitVec 256) :
    x &&& y = BitVec.packedBinOp (simdW := .W256) .W64 (· &&& ·) x y :=
  packedBinOp64_256_bitop (· &&& ·) (· &&& ·) and
    (fun _ _ _ _ => BitVec.getLsbD_and) (fun _ _ _ _ => BitVec.getLsbD_and) x y
private theorem ofLanes_256_64_splat (x : BitVec 64) :
    BitVec.ofLanes .W256 .W64 (fun _ => x) = x64Splat256 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi256 : i < 256 := hi
  rw [getLsbD_ofLanes _ (by decide) i hi]
  simp only [x64Splat256, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi256, decide_true, Bool.true_and]
  by_cases h1 : i < 64
  · have h3 : i < 128 := by omega
    have h4 : i < 192 := by omega
    simp [h1, h3, h4, Nat.mod_eq_of_lt h1]
  · by_cases h2 : i < 128
    · have h3 : i < 192 := by omega
      have hge : 64 ≤ i := by omega
      have hmod : i % 64 = i - 64 := by omega
      simp [h1, h2, h3, hmod, BitVec.getLsbD_of_ge x i hge]; omega
    · by_cases h3 : i < 192
      · have hge1 : 64 ≤ i := by omega
        have hge2 : 64 ≤ i - 64 := by omega
        have hmod : i % 64 = i - 128 := by omega
        simp [h1, h2, h3, hmod, BitVec.getLsbD_of_ge x i hge1,
          BitVec.getLsbD_of_ge x (i - 64) hge2]; omega
      · have hge1 : 64 ≤ i := by omega
        have hge2 : 64 ≤ i - 64 := by omega
        have hge3 : 64 ≤ i - 128 := by omega
        have hmod : i % 64 = i - 192 := by omega
        simp [h1, h2, h3, hmod, BitVec.getLsbD_of_ge x i hge1,
          BitVec.getLsbD_of_ge x (i - 64) hge2, BitVec.getLsbD_of_ge x (i - 128) hge3]; omega
private theorem x64Splat256_eq_toBits (m : BitVec 64) :
    x64Splat256 m = toBits (Ty.vec 2 f64) ((m, m), (m, m)) := by
  rw [← ofLanes_256_64_splat, ← bvOfLanes_eq_ofLanes .W256 .W64 (fun _ => m) (by decide),
    ofLanes64_4_eq]
private theorem toBits_v4f64_xor_splat (a0 a1 a2 a3 m : BitVec 64) :
    toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) ^^^ x64Splat256 m =
      toBits (Ty.vec 2 f64) ((a0 ^^^ m, a1 ^^^ m), (a2 ^^^ m, a3 ^^^ m)) := by
  rw [x64Splat256_eq_toBits, packedBinOp64_256_xor, packedBinOp64_v4f64]
private theorem toBits_v4f64_and_splat (a0 a1 a2 a3 m : BitVec 64) :
    toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) &&& x64Splat256 m =
      toBits (Ty.vec 2 f64) ((a0 &&& m, a1 &&& m), (a2 &&& m, a3 &&& m)) := by
  rw [x64Splat256_eq_toBits, packedBinOp64_256_and, packedBinOp64_v4f64]

private theorem toBits_v2f64_bitop (bop128 : BitVec 128 → BitVec 128 → BitVec 128)
    (bop64 : BitVec 64 → BitVec 64 → BitVec 64) (op : Bool → Bool → Bool)
    (h128 : ∀ (x y : BitVec 128) i, (bop128 x y).getLsbD i = op (x.getLsbD i) (y.getLsbD i))
    (h64 : ∀ (x y : BitVec 64) i, (bop64 x y).getLsbD i = op (x.getLsbD i) (y.getLsbD i))
    (a0 a1 b0 b1 : BitVec 64) :
    bop128 (toBits (Ty.vec 1 f64) (a0, a1)) (toBits (Ty.vec 1 f64) (b0, b1)) =
      toBits (Ty.vec 1 f64) (bop64 a0 b0, bop64 a1 b1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [h128, toBits_vec_eq_append (k := 0), toBits_vec_eq_append (k := 0),
    toBits_vec_eq_append (k := 0)]
  simp only [Ty.vec, toBits, BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp only [h, ↓reduceIte, h64]
  · simp only [h, ↓reduceIte, h64]

private theorem vunpcklpd128_eq (a b : BitVec 128) :
    BitVec.unpack (w := .W128) .W64 (high := false) a b =
    toBits (Ty.vec 1 f64) (a.setWidth 64, b.setWidth 64) := by
  rw [toBits_vec_eq_append (k := 0)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi128 : i < 128 := hi
  rw [BitVec.unpack, getLsbD_ofLanes _ (by decide) i hi]
  by_cases h64 : i < 64
  · have hd : i / 64 = 0 := Nat.div_eq_of_lt h64
    have hm : i % 64 = i := Nat.mod_eq_of_lt h64
    simp only [hd, hm, Ty.vec, toBits, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      BitVec.lane, BitVec.getLsbD_extractLsb', h64, ↓reduceIte, decide_true, Bool.true_and,
      LaneWidth.bits]
    simp
  · have hd : i / 64 = 1 := by omega
    have hm : i % 64 = i - 64 := by omega
    have hsub : i - 64 < 64 := by omega
    simp only [hd, hm, Ty.vec, toBits, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      BitVec.lane, BitVec.getLsbD_extractLsb', h64, hsub, ↓reduceIte, decide_true, Bool.true_and,
      LaneWidth.bits]
    simp

private theorem vunpckhpd128_lo64 (a0 a1 : BitVec 64) :
    (BitVec.unpack (w := .W128) .W64 (high := true)
      (toBits (Ty.vec 1 f64) (a0, a1)) (toBits (Ty.vec 1 f64) (a0, a1))).setWidth 64 = a1 := by
  have hbv : (BitVec.unpack (w := .W128) .W64 (high := true)
      (a1 ++ a0) (a1 ++ a0)).setWidth 64 = a1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi128 : i < 128 := by omega
    have hd : i / 64 = 0 := Nat.div_eq_of_lt hi
    have hm : i % 64 = i := Nat.mod_eq_of_lt hi
    have hge : ¬(64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    rw [BitVec.getLsbD_setWidth, BitVec.unpack,
      getLsbD_ofLanes (simdW := .W128) (laneW := .W64) _ (by decide) i hi128]
    simp only [hd, hm, hi, decide_true, Bool.true_and, LaneWidth.bits, BitVec.lane,
      BitVec.getLsbD_extractLsb']
    change (a1 ++ a0).getLsbD (64 + i) = a1.getLsbD i
    rw [BitVec.getLsbD_append, ite_eq_right (fun h => absurd h hge), hsub]
  rw [toBits_vec_eq_append (k := 0)]
  exact hbv

private theorem setWidth_64_toBits_v2f64 (a0 a1 : BitVec 64) :
    (toBits (Ty.vec 1 f64) (a0, a1)).setWidth 64 = a0 := by
  rw [toBits_vec_eq_append (k := 0)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsz : (Ty.vec 0 f64).size = 64 := rfl
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hsz, hi, ↓reduceIte,
    decide_true, Bool.true_and]; rfl

private theorem setWidth_128_toBits_v4f64 (a0 a1 a2 a3 : BitVec 64) :
    (toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3))).setWidth 128 = toBits (Ty.vec 1 f64) (a0, a1) := by
  rw [toBits_vec_eq_append (k := 1)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsz : (Ty.vec 1 f64).size = 128 := rfl
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hsz, hi, ↓reduceIte,
    decide_true, Bool.true_and]

private theorem extractLsb'_128_toBits_v4f64 (a0 a1 a2 a3 : BitVec 64) :
    (toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3))).extractLsb' 128 128 =
      toBits (Ty.vec 1 f64) (a2, a3) := by
  rw [toBits_vec_eq_append (k := 1)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hge : ¬(128 + i < 128) := Nat.not_lt.mpr (Nat.le_add_right 128 i)
  have hsz : (Ty.vec 1 f64).size = 128 := rfl
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hsz, hi, hge, ↓reduceIte,
    decide_true, Bool.true_and, Nat.add_sub_cancel_left]

private theorem extractLsb'_0_128_setWidth (x : BitVec 512) :
    (x.setWidth 256).extractLsb' 0 128 = x.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi256 : i < 256 := Nat.lt_trans hi (by decide)
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, hi256, decide_true,
    Bool.true_and, Nat.zero_add]

private theorem vinsertf128_eq (lo hi : BitVec 128) :
    ((hi.setWidth 256) <<< 128) ||| (lo.setWidth 256) = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, hlt, decide_true, Bool.true_and]
  by_cases h : i < 128
  · simp only [h, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
  · have hge := Nat.le_of_not_lt h
    have hsub : i - 128 < 256 := Nat.lt_of_le_of_lt (Nat.sub_le i 128) hlt
    simp only [h, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and, hsub, decide_true,
      BitVec.getLsbD_of_ge lo i hge, Bool.or_false]

private theorem mapLanes64_allOnes256_shr1 :
    BitVec.mapLanes (simdW := .W256) .W64
      (fun x => if ((Int64.toBitVec 1).take 8).toNat < 64 then
        x >>> ((Int64.toBitVec 1).take 8).toNat else 0#64)
      (BitVec.allOnes 256) = x64Splat256 0x7FFFFFFFFFFFFFFF#64 := by
  rw [← ofLanes_256_64_splat]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi256 : i < 256 := hi
  rw [getLsbD_mapLanes .W64 _ _ (by decide) i hi, getLsbD_ofLanes _ (by decide) i hi]
  have hlane : (BitVec.allOnes 256).lane 64 (i / 64) = BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hlt : 64 * (i / 64) + j < 256 := by omega
    simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hj, hlt,
      decide_true, Bool.true_and]
  rw [hlane]; rfl

private theorem mapLanes64_allOnes256_shl63 :
    BitVec.mapLanes (simdW := .W256) .W64
      (fun x => if ((Int64.toBitVec 63).take 8).toNat < 64 then
        x <<< ((Int64.toBitVec 63).take 8).toNat else 0#64)
      (BitVec.allOnes 256) = x64Splat256 0x8000000000000000#64 := by
  rw [← ofLanes_256_64_splat]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi256 : i < 256 := hi
  rw [getLsbD_mapLanes .W64 _ _ (by decide) i hi, getLsbD_ofLanes _ (by decide) i hi]
  have hlane : (BitVec.allOnes 256).lane 64 (i / 64) = BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hlt : 64 * (i / 64) + j < 256 := by omega
    simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hj, hlt,
      decide_true, Bool.true_and]
  rw [hlane]; rfl

private theorem vecHolds_f64_local {s : MachineData} {vr : RegMm} {v : BitVec 64}
    (h : (x64Mach.getVec s vr).setWidth 64 = v) : x64Mach.PDstHolds s f64 (.vec vr) v :=
  ⟨by decide, h⟩
private theorem vecHolds_v2f64_of_setWidth {s : MachineData} {vr : RegMm} {v : Val (Ty.vec 1 f64)}
    (h : (x64Mach.getVec s vr).setWidth 128 = toBits (Ty.vec 1 f64) v) :
    x64Mach.PDstHolds s (Ty.vec 1 f64) (.vec vr) v := ⟨by decide, h⟩
private theorem vecHolds_v4f64_of_setWidth {s : MachineData} {vr : RegMm} {v : Val (Ty.vec 2 f64)}
    (h : (x64Mach.getVec s vr).setWidth 256 = toBits (Ty.vec 2 f64) v) :
    x64Mach.PDstHolds s (Ty.vec 2 f64) (.vec vr) v := ⟨by decide, h⟩

/-! ## 2. Named Single-Instruction `FallsTo` Helpers -/

private theorem vunpcklpd128_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vunpcklpd (.xmm vd) (.xmm r1) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (BitVec.unpack (w := .W128) .W64 (high := false)
          (s.zmms.get (.xmm r1)) (s.zmms.get (.xmm r2)))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl
private theorem vunpckhpd128_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vunpckhpd (.xmm vd) (.xmm r1) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (BitVec.unpack (w := .W128) .W64 (high := true)
          (s.zmms.get (.xmm r1)) (s.zmms.get (.xmm r2)))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl
private theorem vmovups128_reg_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmovups (.avx (.xmm vd)) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms :=
        (s.zmms.set (.xmm vd) ((s.zmms.get512 vs).setWidth 128)) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; exact hk _ rfl
private theorem vmovups256_reg_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vmovups (.avx (.ymm vd)) (.avx (.ymm vs)))) s
      (fun s' => s' = { s with zmms :=
        (s.zmms.set (.ymm vd) ((s.zmms.get512 vs).setWidth 256)) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; exact hk _ rfl
private theorem vbroadcastsd_reg_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vbroadcastsd (.ymm vd) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (BitVec.ofLanes .W256 .W64 (fun _ => (s.zmms.get (.xmm vs)).take 64))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg]; exact hk _ rfl
private theorem vinsertf128_1_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo
      (x64Avx .w256 (.vinsertf128 (.ymm vd) (.ymm r1) (.avx (.xmm r2)) (.int64 1))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        ((((s.zmms.get (.xmm r2)).setWidth 256) <<< 128) |||
          ((s.zmms.get (.ymm r1)).extractLsb' 0 128).setWidth 256)) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg, ConstExpr.interp!]
  simp only [show (Int64.toBitVec 1).getLsbD 0 = true by decide, ↓reduceIte]; exact hk _ rfl
private theorem vextractf128_1_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vextractf128 (.avx (.xmm vd)) (.ymm vs) (.int64 1))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        ((s.zmms.get (.ymm vs)).extractLsb' 128 128)) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, MachineData.setAvx, MachineData.setAvxReg, ConstExpr.interp!]
  simp only [show (Int64.toBitVec 1).getLsbD 0 = true by decide, ↓reduceIte]; exact hk _ rfl
private theorem vpcmpeqd256_self_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpcmpeq .W32 (.avx (.ymm vd)) (.avx (.ymm vd))
      (.avx (.ymm vd)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd) (BitVec.allOnes 256)) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg,
    Width.toLaneWidth]
  erw [packedBinOp32_cmpeq_self (w := .W256)]; exact hk _ rfl
private theorem vpsrlq256_1_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpsrl .W64 (.avx (.ymm vd)) (.avx (.ymm vd))
      (.imm8 (.int64 1)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        ((s.zmms.get (.ymm vd)).mapLanes (simdW := .W256) .W64
          (fun x => if ((Int64.toBitVec 1).take 8).toNat < 64 then
            x >>> ((Int64.toBitVec 1).take 8).toNat else 0#64))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, ConstExpr.interp!, Width.toLaneWidth, Width.bits]; exact hk _ rfl
private theorem vpsllq256_63_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpsll .W64 (.avx (.ymm vd)) (.avx (.ymm vd))
      (.imm8 (.int64 63)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        ((s.zmms.get (.ymm vd)).mapLanes (simdW := .W256) .W64
          (fun x => if ((Int64.toBitVec 63).take 8).toNat < 64 then
            x <<< ((Int64.toBitVec 63).take 8).toNat else 0#64))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, ConstExpr.interp!, Width.toLaneWidth, Width.bits]; exact hk _ rfl
private theorem vpand256_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpand (.avx (.ymm vd)) (.avx (.ymm r1)) (.avx (.ymm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (s.zmms.get (.ymm r1) &&& s.zmms.get (.ymm r2))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg]; exact hk _ rfl
private theorem vpxor256_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpxor (.avx (.ymm vd)) (.avx (.ymm r1)) (.avx (.ymm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (s.zmms.get (.ymm r1) ^^^ s.zmms.get (.ymm r2))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg]; exact hk _ rfl
private theorem vpand128_reg_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpand (.avx (.xmm vd)) (.avx (.xmm r1)) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (s.zmms.get (.xmm r1) &&& s.zmms.get (.xmm r2))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg]; exact hk _ rfl
private theorem vpxor128_reg_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpxor (.avx (.xmm vd)) (.avx (.xmm r1)) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (s.zmms.get (.xmm r1) ^^^ s.zmms.get (.xmm r2))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg]; exact hk _ rfl
private theorem vfmadd231pd_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vfmadd231pd (.ymm vd) (.ymm r1) (.avx (.ymm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd) (BitVec.packedTerOp 64 sseFma231_64
        ((s.zmms.get512 vd).setWidth 256) ((s.zmms.get512 r1).setWidth 256)
        ((s.zmms.get512 r2).setWidth 256))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]; exact hk _ rfl

/-! ## 3. Staging Helpers (`stageF64_wp`, `x64Movi128Vex_wp`, `x64StageV4F64_wp`) -/

private def StagePost1 (s : MachineData) (tmp ra : RegMm) (w : Nat) (v : BitVec w)
    (s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.status = s.status ∧
  (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
  (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
  (s'.zmms.get512 ra).setWidth w = v

private def StagePost2 (s : MachineData) (t1 t2 : RegMm) (w : Nat) (ra rb : RegMm)
    (va vb : BitVec w) (s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.status = s.status ∧
  (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
  (∀ vr, vr ≠ t1 → vr ≠ t2 → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
  (s'.zmms.get512 ra).setWidth w = va ∧ (s'.zmms.get512 rb).setWidth w = vb

private def StagePost3 (s : MachineData) (t1 t2 t3 : RegMm) (w : Nat) (ra rb : RegMm)
    (va vb : BitVec w) (s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.status = s.status ∧
  (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
  (∀ vr, vr ≠ t1 → vr ≠ t2 → vr ≠ t3 → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
  (s'.zmms.get512 ra).setWidth w = va ∧ (s'.zmms.get512 rb).setWidth w = vb

private def SavePost (s : MachineData) (tmp ra : RegMm) (w : Nat) (v : BitVec w)
    (s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.regs = s.regs ∧
  (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
  (s'.zmms.get512 ra).setWidth w = v

private theorem stageF64_wp [Host] (tmp : RegMm) {pa : PArg Reg64 RegMm CondCode f64}
    {va : BitVec 64} {la : List Instr} {ra : RegMm} {s : MachineData}
    (hc : x64StageF64Ins tmp pa = some (la, ra))
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hh : x64Mach.PArgHolds s f64 pa va) :
    ((ra ≠ .mm14 ∧ ra ≠ .mm15) ∨ ra = tmp) ∧
    @Program.wp _ (emitClean la) (StagePost1 s tmp ra 64 va) (fun _ _ => False) s := by
  cases pa with
  | gpr _ => delta x64StageF64Ins at hc; cases hc
  | vec vr =>
    delta x64StageF64Ins at hc; cases hc
    have hvr := ne_of_not_mem_x64VecScratch (hpaV ra (mem_pargVecs_self ra))
    exact ⟨Or.inl hvr, Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, hh.2⟩⟩
  | imm ca =>
    delta x64StageF64Ins at hc; cases hc; rcases hh with rfl
    refine ⟨Or.inr rfl, Program.wp.mono (x64Movi64_wp tmp ca s) fun s' h => ?_⟩
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, setWidth_512_128_64_local]⟩

private theorem stageF64Pair_wp [Host] {pa pb : PArg Reg64 RegMm CondCode f64}
    {la lb : List Instr} {ra rb : RegMm} {va vb : BitVec 64} {s : MachineData}
    (hla : x64StageF64Ins .mm14 pa = some (la, ra))
    (hlb : x64StageF64Ins .mm15 pb = some (lb, rb))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s f64 pa va) (hhb : x64Mach.PArgHolds s f64 pb vb) :
    @Program.wp _ (emitClean (la ++ lb)) (StagePost2 s .mm14 .mm15 64 ra rb va vb)
      (fun _ _ => False) s := by
  have ⟨hra, hwa⟩ := stageF64_wp .mm14 hla (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
  have hne15 : ra ≠ .mm15 := hra.elim (fun h => h.2) (fun h => h ▸ by decide)
  rw [emitClean_append]
  refine Program.wp.append hwa fun s1 h1 => ?_
  have hhb1 : x64Mach.PArgHolds s1 f64 pb vb := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr (mem_pargVecs_self vr)))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [h1.2.2.2.1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := stageF64_wp .mm15 hlb (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
  refine Program.wp.mono hwb fun s2 h2 => ?_
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
    fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun vr h14 h15 => (h2.2.2.2.1 vr h15).trans (h1.2.2.2.1 vr h14),
    by rw [h2.2.2.2.1 ra hne15, h1.2.2.2.2], h2.2.2.2.2⟩

private theorem x64Movi128Vex_wp [Host] (vd tmp : RegMm) (hne : tmp ≠ vd) (lo hi : BitVec 64)
    (s : MachineData) :
    @Program.wp _ (emitClean (x64Movi128VexIns vd tmp lo hi))
      (StagePost2 s vd tmp 128 vd vd (toBits (Ty.vec 1 f64) (lo, hi))
        (toBits (Ty.vec 1 f64) (lo, hi)))
      (fun _ _ => False) s := by
  dsimp only [x64Movi128VexIns]
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append (x64Movi64_wp vd lo s) fun s1 h1 => ?_
  refine Program.wp.append (x64Movi64_wp tmp hi s1) fun s2 h2 => ?_
  refine Program.wp.mono (Directive.FallsTo.wp (vunpcklpd128_fallsTo vd vd tmp s2)) fun _ h3 => ?_
  subst h3
  have hval : ((s2.zmms.set (.xmm vd)
      (BitVec.unpack (w := .W128) .W64 (high := false)
        (s2.zmms.get (.xmm vd)) (s2.zmms.get (.xmm tmp)))).get512 vd).setWidth 128 =
      toBits (Ty.vec 1 f64) (lo, hi) := by
    rw [RegZmms.get512_set_xmm_same, setWidth_512_128, vunpcklpd128_eq,
      RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
    dsimp only [AvxReg.base]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
      h2.2.2.2.1 vd hne.symm, h1.2.2.2.2, h2.2.2.2.2,
      setWidth_512_128_64_local, setWidth_512_128_64_local]
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
    fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun vr hv1 hv2 => by
      rw [RegZmms.get512_set_xmm_of_ne _ hv1.symm, h2.2.2.2.1 vr hv2, h1.2.2.2.1 vr hv1],
    hval, hval⟩

private theorem vmovi_w256_one_wp [Host] {vd : RegMm} {ins : Instr} {v : BitVec 256}
    {s : MachineData}
    (hf : Directive.FallsTo (.instr ins) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd) v) })) :
    @Program.wp _ (emitClean [ins]) (StagePost1 s vd vd 256 v) (fun _ _ => False) s := by
  simp only [emitClean_cons, emitClean_nil]
  refine Program.wp.mono (Directive.FallsTo.wp hf) fun _ h => ?_; subst h
  exact ⟨rfl, rfl, fun _ _ => rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
    by rw [RegZmms.get512_set_ymm_same, setWidth_512_256]⟩
private theorem vmovi_w256_mask_wp [Host] {vd : RegMm} {ins : Instr} {v : BitVec 256}
    {s : MachineData}
    (hf : ∀ s1 : MachineData, (s1.zmms.get512 vd).setWidth 256 = BitVec.allOnes 256 →
      Directive.FallsTo (.instr ins) s1
        (fun s' => s' = { s1 with zmms := (s1.zmms.set (.ymm vd) v) })) :
    @Program.wp _ (emitClean [x64AvxI .w256 (.vpcmpeq .W32 (.avx (.ymm vd)) (.avx (.ymm vd))
      (.avx (.ymm vd))), ins])
      (StagePost1 s vd vd 256 v) (fun _ _ => False) s := by
  simp only [emitClean_cons, emitClean_nil]
  refine Program.wp.cons (Directive.FallsTo.wp (vpcmpeqd256_self_fallsTo vd s)) fun _ h1 => ?_
  subst h1
  have hall : ((s.zmms.set (.ymm vd) (BitVec.allOnes 256)).get512 vd).setWidth 256 =
      BitVec.allOnes 256 := by rw [RegZmms.get512_set_ymm_same, setWidth_512_256]
  refine Program.wp.mono (Directive.FallsTo.wp (hf _ hall)) fun _ h2 => ?_; subst h2
  exact ⟨rfl, rfl, fun _ _ => rfl, fun vr hvr => by
    rw [RegZmms.get512_set_ymm_of_ne _ hvr.symm, RegZmms.get512_set_ymm_of_ne _ hvr.symm],
    by rw [RegZmms.get512_set_ymm_same, setWidth_512_256]⟩

public theorem x64VmoviWith_w256_only_vd [Host] {vd : RegMm} {c : BitVec 512} {ci : List Instr}
    (hv : x64VmoviWithIns .mm14 .w256 vd c = some ci) (s : MachineData) :
    @Program.wp _ (emitClean ci)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 256 = c.setWidth 256)
      (fun _ _ => False) s := by
  dsimp only [x64VmoviWithIns] at hv
  by_cases h0 : (c.setWidth 256 == 0#256) = true
  · rw [ite_eq_left h0] at hv; cases hv; rw [beq_iff_eq.mp h0]
    have hf := vpxor256_fallsTo vd vd vd s
    rw [BitVec.xor_self] at hf
    exact vmovi_w256_one_wp hf
  rw [ite_eq_right h0] at hv
  by_cases h1 : (c.setWidth 256 == BitVec.allOnes 256) = true
  · rw [ite_eq_left h1] at hv; cases hv; rw [beq_iff_eq.mp h1]
    exact vmovi_w256_one_wp (vpcmpeqd256_self_fallsTo vd s)
  rw [ite_eq_right h1] at hv
  by_cases h2 : (c.setWidth 256 == x64Splat256 0x7FFFFFFFFFFFFFFF#64) = true
  · rw [ite_eq_left h2] at hv; cases hv; rw [beq_iff_eq.mp h2]
    refine vmovi_w256_mask_wp fun s1 hall => fallsTo_mono (vpsrlq256_1_fallsTo vd s1) fun _ h => ?_
    rw [RegZmms.get_eq_setWidth, show AvxReg.base (.ymm vd) = vd from rfl,
      hall, mapLanes64_allOnes256_shr1] at h; exact h
  rw [ite_eq_right h2] at hv
  by_cases h3 : (c.setWidth 256 == x64Splat256 0x8000000000000000#64) = true
  · rw [ite_eq_left h3] at hv; cases hv; rw [beq_iff_eq.mp h3]
    refine vmovi_w256_mask_wp fun s1 hall => fallsTo_mono (vpsllq256_63_fallsTo vd s1) fun _ h => ?_
    rw [RegZmms.get_eq_setWidth, show AvxReg.base (.ymm vd) = vd from rfl,
      hall, mapLanes64_allOnes256_shl63] at h; exact h
  rw [ite_eq_right h3] at hv
  by_cases h4 : (c.setWidth 256 == x64Splat256 ((c.setWidth 256).extractLsb' 0 64)) = true
  · rw [ite_eq_left h4] at hv; cases hv
    let lane0 := (c.setWidth 256).extractLsb' 0 64
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine Program.wp.append (x64Movi64_wp vd lane0 s) fun s1 h1 => ?_
    refine Program.wp.mono (Directive.FallsTo.wp (vbroadcastsd_reg_fallsTo vd vd s1)) fun _ h2 => ?_
    subst h2
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun vr hvr => by
      rw [RegZmms.get512_set_ymm_of_ne _ hvr.symm, h1.2.2.2.1 vr hvr], ?_⟩
    rw [RegZmms.get512_set_ymm_same, setWidth_512_256, RegZmms.get_eq_setWidth, take_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
    dsimp only [AvxReg.base]
    rw [h1.2.2.2.2, setWidth_512_128_64_local, ofLanes_256_64_splat, ← beq_iff_eq.mp h4]
  · rw [ite_eq_right h4] at hv; cases hv

public theorem x64StageV4F64_wp [Host] (tmp : RegMm)
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)}
    {va : Val (Ty.vec 2 f64)} {la : List Instr} {ra : RegMm} {s : MachineData}
    (hst : x64StageV4F64Ins tmp pa = some (la, ra))
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 2 f64) pa va) :
    ((ra ∉ x64VecScratch) ∨ ra = tmp) ∧
    @Program.wp _ (emitClean la)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 ra).setWidth 256 = toBits (Ty.vec 2 f64) va)
      (fun _ _ => False) s := by
  cases pa with
  | vec vr =>
    dsimp only [x64StageV4F64Ins] at hst; cases hst
    refine ⟨Or.inl (hpaV ra (mem_pargVecs_self ra)), ?_⟩
    rw [emitClean_nil]
    exact Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, hha.2⟩
  | imm ca =>
    dsimp only [x64StageV4F64Ins] at hst
    cases hv : x64VmoviWithIns .mm14 .w256 tmp ((toBits (Ty.vec 2 f64) ca).setWidth 512) with
    | none => rw [hv] at hst; cases hst
    | some ci =>
      rw [hv] at hst; cases hst; rcases hha with rfl
      refine ⟨Or.inr rfl, Program.wp.mono (x64VmoviWith_w256_only_vd hv s) fun s' h => ?_⟩
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, setWidth_512_256]⟩
  | gpr _ => dsimp only [x64StageV4F64Ins] at hst; cases hst

private theorem stageV4F64Pair_wp [Host] {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)}
    {la lb : List Instr} {ra rb : RegMm} {va vb : Val (Ty.vec 2 f64)} {s : MachineData}
    (hla : x64StageV4F64Ins .mm14 pa = some (la, ra))
    (hlb : x64StageV4F64Ins .mm15 pb = some (lb, rb))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 2 f64) pa va)
    (hhb : x64Mach.PArgHolds s (Ty.vec 2 f64) pb vb) :
    ra ≠ .mm15 ∧ rb ≠ .mm14 ∧
    @Program.wp _ (emitClean (la ++ lb))
      (StagePost2 s .mm14 .mm15 256 ra rb (toBits (Ty.vec 2 f64) va) (toBits (Ty.vec 2 f64) vb))
      (fun _ _ => False) s := by
  have ⟨hra, hwa⟩ := x64StageV4F64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
  have hne15 : ra ≠ .mm15 :=
    hra.elim (fun h => (ne_of_not_mem_x64VecScratch h).2) (fun h => h ▸ by decide)
  have hrb14 : rb ≠ .mm14 := by
    cases pb with
    | vec vr =>
      dsimp only [x64StageV4F64Ins] at hlb; cases hlb
      exact (ne_of_not_mem_x64VecScratch
        (hpaV rb (pargVecs_sub_2_2 pa (.vec rb) rb (mem_pargVecs_self rb)))).1
    | imm cb =>
      dsimp only [x64StageV4F64Ins] at hlb
      obtain ⟨_, _, hmk⟩ := Option.map_eq_some_iff.mp hlb
      cases hmk; decide
    | gpr _ => dsimp only [x64StageV4F64Ins] at hlb; cases hlb
  refine ⟨hne15, hrb14, ?_⟩
  rw [emitClean_append]
  refine Program.wp.append hwa fun s1 h1 => ?_
  have hhb1 : x64Mach.PArgHolds s1 (Ty.vec 2 f64) pb vb := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr (mem_pargVecs_self vr)))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [h1.2.2.2.1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := x64StageV4F64_wp .mm15 hlb
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
  refine Program.wp.mono hwb fun s2 h2 => ?_
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
    fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun vr h14 h15 => (h2.2.2.2.1 vr h15).trans (h1.2.2.2.1 vr h14),
    by rw [h2.2.2.2.1 ra hne15, h1.2.2.2.2], h2.2.2.2.2⟩

/-! ## 4. VEX256 `v4f64` Arithmetic (`vaddpd`/`vsubpd`/`vmulpd`/`vfmadd231pd`) & `fabs`/`fneg` -/

public theorem x64EmitV4F64Bin_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (mk : RegMm → RegMm → RegMm → Instr)
    (sem : BitVec 64 → BitVec 64 → BitVec 64)
    (hstep : ∀ d s1 s2 st, Directive.FallsTo (.instr (mk d s1 s2)) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.ymm d)
        (BitVec.packedBinOp (simdW := .W256) .W64 sem ((st.zmms.get512 s1).setWidth 256)
          ((st.zmms.get512 s2).setWidth 256))) }))
    (hbridge : P (((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)), ()))
    (hc : x64EmitV4F64BinIns vd pa pb mk = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64, Ty.vec 2 f64])
      (pa, pb, ()) (((a0, a1), (a2, a3)), ((b0, b1), (b2, b3)), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV4F64BinIns] at hc
  obtain ⟨⟨la, ra⟩, hla, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨⟨lb, rb⟩, hlb, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases hc
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have ⟨_, _, hstage⟩ := stageV4F64Pair_wp hla hlb hpaV hha hhb
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  rw [← emitClean_append]
  refine Program.wp.append hstage fun s2 h2 => ?_
  refine Program.wp.mono (Directive.FallsTo.wp (hstep vd ra rb s2)) fun _ h3 => ?_
  subst h3
  refine ⟨⟨⟨(((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)), ()),
    hbridge, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, h2.1⟩, ?_⟩
  · dsimp only [x64Mach]
    rw [RegZmms.get512_set_ymm_same, setWidth_512_256, h2.2.2.2.2.1, h2.2.2.2.2.2]
    exact packedBinOp64_v4f64 sem a0 a1 a2 a3 b0 b1 b2 b3
  · refine vecFrame_upd
      (fun r hr => h2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have h := not_mem_vecScratch1 hvr
        dsimp only
        rw [RegZmms.get512_set_ymm_of_ne _ h.1.symm, h2.2.2.2.1 vr h.2.1 h.2.2])
      (Or.inr h2.2.1)

private def saveAlias256 (tmp vd r0 : RegMm) : List Instr × RegMm :=
  if r0 == vd then ([x64AvxI .w256 (.vmovups (.avx (.ymm tmp)) (.avx (.ymm vd)))], tmp)
  else ([], r0)

private theorem saveAlias256_wp [Host] (tmp vd r0 : RegMm) (val : BitVec 256) (s : MachineData)
    (htmp : tmp ≠ vd) (hr0 : (s.zmms.get512 r0).setWidth 256 = val) :
    (saveAlias256 tmp vd r0).2 ≠ vd ∧
    ((saveAlias256 tmp vd r0).2 = r0 ∨ (saveAlias256 tmp vd r0).2 = tmp) ∧
    @Program.wp _ (emitClean (saveAlias256 tmp vd r0).1)
      (SavePost s tmp (saveAlias256 tmp vd r0).2 256 val) (fun _ _ => False) s := by
  dsimp only [saveAlias256]
  by_cases h1 : r0 = vd
  · subst h1
    simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine ⟨htmp, Or.inr trivial,
      Program.wp.mono (Directive.FallsTo.wp (vmovups256_reg_fallsTo tmp r0 s)) fun _ h => ?_⟩
    subst h
    exact ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
      by rw [RegZmms.get512_set_ymm_same, setWidth_512_256, hr0]⟩
  · simp only [regMm_beq_false h1, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
    exact ⟨h1, Or.inl trivial, Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, hr0⟩⟩

private theorem saveAlias256Pair_wp [Host] {vd ra0 rb0 : RegMm}
    {va vb : BitVec 256} {s : MachineData}
    (hneVd : vd ≠ .mm14 ∧ vd ≠ .mm15) (hne15 : ra0 ≠ .mm15) (hrb14 : rb0 ≠ .mm14)
    (hra : (s.zmms.get512 ra0).setWidth 256 = va)
    (hrb : (s.zmms.get512 rb0).setWidth 256 = vb) :
    (saveAlias256 .mm14 vd ra0).2 ≠ vd ∧ (saveAlias256 .mm15 vd rb0).2 ≠ vd ∧
    @Program.wp _ (emitClean ((saveAlias256 .mm14 vd ra0).1 ++ (saveAlias256 .mm15 vd rb0).1))
      (StagePost2 s .mm14 .mm15 256 (saveAlias256 .mm14 vd ra0).2 (saveAlias256 .mm15 vd rb0).2
        va vb)
      (fun _ _ => False) s := by
  have ⟨hrane, hra_or, hsaveA⟩ := saveAlias256_wp .mm14 vd ra0 va s hneVd.1.symm hra
  have hra15 : (saveAlias256 .mm14 vd ra0).2 ≠ .mm15 := fun e =>
    hra_or.elim (fun h => hne15 (h.symm.trans e)) (fun h => nomatch h.symm.trans e)
  have hrbne : (saveAlias256 .mm15 vd rb0).2 ≠ vd := by
    dsimp only [saveAlias256]
    by_cases h : rb0 = vd
    · subst h; simp only [regMm_beq_self, ↓reduceIte]; exact hneVd.2.symm
    · simp only [regMm_beq_false h, Bool.false_eq_true, ↓reduceIte]; exact h
  refine ⟨hrane, hrbne, ?_⟩
  rw [emitClean_append]
  refine Program.wp.append hsaveA fun s3 h3 => ?_
  have hrb3 : (s3.zmms.get512 rb0).setWidth 256 = vb := by rw [h3.2.2.2.1 rb0 hrb14, hrb]
  have ⟨_, _, hsaveB⟩ := saveAlias256_wp .mm15 vd rb0 vb s3 hneVd.2.symm hrb3
  refine Program.wp.mono hsaveB fun s4 h4 => ?_
  exact ⟨h4.1.trans h3.1, h4.2.1.trans h3.2.1,
    fun r _ => by rw [h4.2.2.1, h3.2.2.1],
    fun vr h14 h15 => (h4.2.2.2.1 vr h15).trans (h3.2.2.2.1 vr h14),
    by rw [h4.2.2.2.1 _ hra15, h3.2.2.2.2], h4.2.2.2.2⟩

private theorem v4f64_fma_finish [Host] {vd ra rb : RegMm}
    {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : BitVec 64}
    {P : Tup Val [Ty.vec 2 f64] → Prop} {s s0 : MachineData}
    (hP0 : P (((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
      (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)), ()))
    (hd : s0.dmem = s.dmem) (hs : s0.status = s.status)
    (hg : ∀ r, r ≠ .r10 → s0.regs.get64 r = s.regs.get64 r)
    (hz : ∀ vr, vr ≠ vd → vr ≠ .mm14 → vr ≠ .mm15 → s0.zmms.get512 vr = s.zmms.get512 vr)
    (hc : (s0.zmms.get512 vd).setWidth 256 = toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)))
    (ha : (s0.zmms.get512 ra).setWidth 256 = toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)))
    (hb : (s0.zmms.get512 rb).setWidth 256 = toBits (Ty.vec 2 f64) ((b0, b1), (b2, b3))) :
    @Program.wp _ (emitClean [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm ra) (.avx (.ymm rb)))])
      (fun s' => ((∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
          x64Mach.mem s' = x64Mach.mem s) ∧
        x64Mach.Frame x64CondReads s s' ([] ++ x64Scratch) ([vd] ++ x64VecScratch) maskNone)
      (fun _ _ => False) s0 := by
  simp only [emitClean_cons, emitClean_nil]
  refine Program.wp.mono (Directive.FallsTo.wp (vfmadd231pd_fallsTo vd ra rb s0)) fun _ h => ?_
  subst h
  refine ⟨⟨⟨_, hP0, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, hd⟩,
    vecFrame_upd (fun r hr => hg r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have h := not_mem_vecScratch1 hvr
        dsimp only
        rw [RegZmms.get512_set_ymm_of_ne _ h.1.symm, hz vr h.1 h.2.1 h.2.2])
      (Or.inr hs)⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_ymm_same, setWidth_512_256, hc, ha, hb]
  exact packedTerOp64_v4f64 sseFma231_64 c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3

private theorem ffma_v4f64_hP {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : BitVec 64}
    {P : Tup Val [Ty.vec 2 f64] → Prop}
    (hw : (OpCode.ffma (Ty.vec 2 f64)).wp
      (((a0, a1), (a2, a3)), ((b0, b1), (b2, b3)), ((c0, c1), (c2, c3)), ()) P) :
    P (((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
        (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)), ()) := by
  dsimp only [OpCode.wp, Ty.vec, liftFloatRel3, Fmt.format] at hw
  exact sseFma231_64_wp a3 b3 c3 _ (sseFma231_64_wp a2 b2 c2 _
    (sseFma231_64_wp a1 b1 c1 _ (sseFma231_64_wp a0 b0 c0 _ hw)))

public theorem x64EmitV4F64Fma_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb pc : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {c : List Instr} {clob : FlagMask}
    {va vb vc : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitV4F64FmaIns vd pa pb pc = some (c, clob))
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, pc, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64])
      (pa, pb, pc, ()) (va, vb, vc, ()))
    (hwp : (OpCode.ffma (Ty.vec 2 f64)).wp (va, vb, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV4F64FmaIns] at hc
  obtain ⟨⟨la, ra0⟩, hla, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨⟨lb, rb0⟩, hlb, hc⟩ := Option.bind_eq_some_iff.mp hc
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _ | ⟨hhc, _⟩⟩⟩
  have hneVd := ne_of_not_mem_x64VecScratch hdV
  have hpaAB : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch := fun vr hr => by
    dsimp only [tupArgVecs, tupFlatMap] at hr; rw [List.append_nil] at hr
    exact hpaV vr (by
      dsimp only [tupArgVecs, tupFlatMap]; rw [← List.append_assoc]
      exact List.mem_append_left _ hr)
  have ⟨hne15, hrb14, hstageAB⟩ := stageV4F64Pair_wp hla hlb hpaAB hha hhb
  rcases va with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; rcases vb with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rcases vc with ⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩
  have hP0 := ffma_v4f64_hP hwp
  cases pc with
  | gpr _ => cases hc
  | vec rvc =>
    have hrvc := ne_of_not_mem_x64VecScratch
      (hpaV rvc (pargVecs_sub_3_3 pa pb (.vec rvc) rvc (mem_pargVecs_self rvc)))
    by_cases hcv : rvc = vd
    · subst hcv; simp only [regMm_beq_self, ↓reduceIte] at hc; cases hc
      apply vecFallsTo_of_wp; rw [emitClean_append]
      refine Program.wp.append hstageAB fun s2 h2 => ?_
      exact v4f64_fma_finish hP0 h2.1 h2.2.1 h2.2.2.1 (fun vr _ => h2.2.2.2.1 vr)
        (by rw [h2.2.2.2.1 rvc hneVd.1 hneVd.2]; exact hhc.2) h2.2.2.2.2.1 h2.2.2.2.2.2
    · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
      apply vecFallsTo_of_wp
      change @Program.wp h (emitClean (la ++ lb ++
        (saveAlias256 .mm14 vd ra0).1 ++ (saveAlias256 .mm15 vd rb0).1 ++
        [x64AvxI .w256 (.vmovups (.avx (.ymm vd)) (.avx (.ymm rvc))),
         x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm (saveAlias256 .mm14 vd ra0).2)
           (.avx (.ymm (saveAlias256 .mm15 vd rb0).2)))])) _ _ s
      rw [List.append_assoc (la ++ lb), List.append_assoc (la ++ lb), emitClean_append]
      refine Program.wp.append hstageAB fun s2 h2 => ?_
      rw [emitClean_append]
      have ⟨hrane, hrbne, hsave⟩ :=
        saveAlias256Pair_wp hneVd hne15 hrb14 h2.2.2.2.2.1 h2.2.2.2.2.2
      refine Program.wp.append hsave fun s4 h4 => ?_
      rw [emitClean_cons]
      refine Program.wp.cons (Directive.FallsTo.wp (vmovups256_reg_fallsTo vd rvc s4))
        fun _ h5 => ?_
      subst h5
      exact v4f64_fma_finish hP0 (h4.1.trans h2.1) (h4.2.1.trans h2.2.1)
        (fun r hr => (h4.2.2.1 r hr).trans (h2.2.2.1 r hr))
        (fun vr h1 h14 h15 => by
          rw [RegZmms.get512_set_ymm_of_ne _ h1.symm, h4.2.2.2.1 vr h14 h15,
            h2.2.2.2.1 vr h14 h15])
        (by rw [RegZmms.get512_set_ymm_same, setWidth_512_256,
          h4.2.2.2.1 rvc hrvc.1 hrvc.2, h2.2.2.2.1 rvc hrvc.1 hrvc.2]; exact hhc.2)
        (by rw [RegZmms.get512_set_ymm_of_ne _ hrane.symm, h4.2.2.2.2.1])
        (by rw [RegZmms.get512_set_ymm_of_ne _ hrbne.symm, h4.2.2.2.2.2])
  | imm cc =>
    rcases hhc with rfl
    obtain ⟨lc, hlc, hc⟩ := Option.bind_eq_some_iff.mp hc; cases hc
    apply vecFallsTo_of_wp
    change @Program.wp h (emitClean (la ++ lb ++
      (saveAlias256 .mm14 vd ra0).1 ++ (saveAlias256 .mm15 vd rb0).1 ++ lc ++
      [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm (saveAlias256 .mm14 vd ra0).2)
        (.avx (.ymm (saveAlias256 .mm15 vd rb0).2)))])) _ _ s
    rw [List.append_assoc (la ++ lb), List.append_assoc (la ++ lb), List.append_assoc (la ++ lb),
      emitClean_append]
    refine Program.wp.append hstageAB fun s2 h2 => ?_
    rw [List.append_assoc ((saveAlias256 .mm14 vd ra0).1 ++ _), emitClean_append]
    have ⟨hrane, hrbne, hsave⟩ :=
      saveAlias256Pair_wp hneVd hne15 hrb14 h2.2.2.2.2.1 h2.2.2.2.2.2
    refine Program.wp.append hsave fun s4 h4 => ?_
    rw [emitClean_append]
    refine Program.wp.append (x64VmoviWith_w256_only_vd hlc s4) fun s5 h5 => ?_
    exact v4f64_fma_finish hP0
      (h5.1.trans (h4.1.trans h2.1)) (h5.2.1.trans (h4.2.1.trans h2.2.1))
      (fun r hr => (h5.2.2.1 r hr).trans ((h4.2.2.1 r hr).trans (h2.2.2.1 r hr)))
      (fun vr h1 h14 h15 => (h5.2.2.2.1 vr h1).trans
        ((h4.2.2.2.1 vr h14 h15).trans (h2.2.2.2.1 vr h14 h15)))
      (by rw [h5.2.2.2.2, setWidth_512_256])
      (by rw [h5.2.2.2.1 _ hrane, h4.2.2.2.2.1])
      (by rw [h5.2.2.2.1 _ hrbne, h4.2.2.2.2.2])

private theorem v4f64_bitUnary_tail [Host] {vd ra : RegMm} {s s1 : MachineData}
    {ins1 ins2 : Instr} {mask : BitVec 64} {res : Val (Ty.vec 2 f64)}
    {P : Tup Val [Ty.vec 2 f64] → Prop}
    (hP : P (res, ()))
    (hd1 : s1.dmem = s.dmem) (hs1 : s1.status = s.status)
    (hg1 : ∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r)
    (hv1 : ∀ vr, vr ≠ .mm14 → s1.zmms.get512 vr = s.zmms.get512 vr)
    (hshift : ∀ st : MachineData, (st.zmms.get512 .mm15).setWidth 256 = BitVec.allOnes 256 →
      Directive.FallsTo (.instr ins1) st
        (fun st' => st' = { st with zmms := st.zmms.set (.ymm .mm15) (x64Splat256 mask) }))
    (hop : ∀ st : MachineData,
      (st.zmms.get512 .mm15).setWidth 256 = x64Splat256 mask →
      (st.zmms.get512 ra).setWidth 256 = (s1.zmms.get512 ra).setWidth 256 →
      Directive.FallsTo (.instr ins2) st
        (fun st' => st' = { st with zmms := st.zmms.set (.ymm vd) (toBits (Ty.vec 2 f64) res) }))
    (hne15 : ra ≠ .mm15) :
    @Program.wp _
      (emitClean [x64AvxI .w256 (.vpcmpeq .W32 (.avx (.ymm .mm15)) (.avx (.ymm .mm15))
        (.avx (.ymm .mm15))), ins1, ins2])
      (fun s' => ((∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
          x64Mach.mem s' = x64Mach.mem s) ∧
        x64Mach.Frame x64CondReads s s' ([] ++ x64Scratch) ([vd] ++ x64VecScratch) maskNone)
      (fun _ _ => False) s1 := by
  simp only [emitClean_cons, emitClean_nil]
  refine Program.wp.cons (Directive.FallsTo.wp (vpcmpeqd256_self_fallsTo .mm15 s1)) fun s2 h2 => ?_
  have hall : (s2.zmms.get512 .mm15).setWidth 256 = BitVec.allOnes 256 := by
    rw [h2, RegZmms.get512_set_ymm_same, setWidth_512_256]
  refine Program.wp.cons (Directive.FallsTo.wp (hshift s2 hall)) fun s3 h3 => ?_
  have hm15 : (s3.zmms.get512 .mm15).setWidth 256 = x64Splat256 mask := by
    rw [h3, RegZmms.get512_set_ymm_same, setWidth_512_256]
  have hra' : (s3.zmms.get512 ra).setWidth 256 = (s1.zmms.get512 ra).setWidth 256 := by
    rw [h3, h2, RegZmms.get512_set_ymm_of_ne _ hne15.symm,
      RegZmms.get512_set_ymm_of_ne _ hne15.symm]
  refine Program.wp.mono (Directive.FallsTo.wp (hop s3 hm15 hra')) fun s4 h4 => ?_
  subst h4; subst h3; subst h2
  exact ⟨⟨⟨(res, ()), hP, .cons (vecHolds_v4f64_of_setWidth (by
      dsimp only [x64Mach]; rw [RegZmms.get512_set_ymm_same, setWidth_512_256])) .nil⟩, hd1⟩,
    vecFrame_upd (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have h := not_mem_vecScratch1 hvr; dsimp only
        rw [RegZmms.get512_set_ymm_of_ne _ h.1.symm,
          RegZmms.get512_set_ymm_of_ne _ h.2.2.symm,
          RegZmms.get512_set_ymm_of_ne _ h.2.2.symm, hv1 vr h.2.1])
      (Or.inr hs1)⟩

public theorem x64EmitV4F64BitUnary_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {isAbs : Bool}
    {c : List Instr} {clob : FlagMask}
    {va : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitV4F64BitUnaryIns vd pa isAbs = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64]) (pa, ()) (va, ()))
    (hwp : (if isAbs then (OpCode.fabs (Ty.vec 2 f64)).wp (va, ()) P
            else (OpCode.fneg (Ty.vec 2 f64)).wp (va, ()) P)) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV4F64BitUnaryIns] at hc
  obtain ⟨⟨la, ra⟩, hla, hc⟩ := Option.bind_eq_some_iff.mp hc; cases hc
  rcases hhold with _ | ⟨hha, _⟩
  have ⟨hra, hwa⟩ := x64StageV4F64_wp .mm14 hla
    (fun vr hr => hpaV vr (by cases pa <;> exact hr)) hha
  have hne15 : ra ≠ .mm15 :=
    hra.elim (fun h => (ne_of_not_mem_x64VecScratch h).2) (fun h => h ▸ by decide)
  rcases va with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  apply vecFallsTo_of_wp; rw [emitClean_append]
  refine Program.wp.append hwa fun s1 h1 => ?_
  cases isAbs
  · simp only [Bool.false_eq_true, ↓reduceIte] at hwp ⊢
    refine v4f64_bitUnary_tail (mask := 0x8000000000000000#64) hwp h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
      (fun st hall => fallsTo_mono (vpsllq256_63_fallsTo .mm15 st) fun _ h => by
        rw [RegZmms.get_eq_setWidth, show AvxReg.base (.ymm .mm15) = .mm15 from rfl,
          hall, mapLanes64_allOnes256_shl63] at h; exact h)
      (fun st hm15 hra' => fallsTo_mono (vpxor256_fallsTo vd ra .mm15 st) fun _ h => by
        rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth,
          show AvxReg.base (.ymm ra) = ra from rfl, show AvxReg.base (.ymm .mm15) = .mm15 from rfl,
          hra', h1.2.2.2.2, hm15, toBits_v4f64_xor_splat] at h; exact h)
      hne15
  · simp only [↓reduceIte] at hwp ⊢
    refine v4f64_bitUnary_tail (mask := 0x7FFFFFFFFFFFFFFF#64) hwp h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
      (fun st hall => fallsTo_mono (vpsrlq256_1_fallsTo .mm15 st) fun _ h => by
        rw [RegZmms.get_eq_setWidth, show AvxReg.base (.ymm .mm15) = .mm15 from rfl,
          hall, mapLanes64_allOnes256_shr1] at h; exact h)
      (fun st hm15 hra' => fallsTo_mono (vpand256_fallsTo vd ra .mm15 st) fun _ h => by
        rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth,
          show AvxReg.base (.ymm ra) = ra from rfl, show AvxReg.base (.ymm .mm15) = .mm15 from rfl,
          hra', h1.2.2.2.2, hm15, toBits_v4f64_and_splat] at h; exact h)
      hne15

/-! ## 5. Pure-VEX Bitwise `.and` / `.xor` on `f64`, `v2f64`, `v4f64` -/

private theorem f64_bitBin_step (isAnd : Bool) (vd ra rb : RegMm) (va vb : BitVec 64)
    (s : MachineData) (ha : (s.zmms.get512 ra).setWidth 64 = va)
    (hb : (s.zmms.get512 rb).setWidth 64 = vb) :
    Directive.FallsTo (.instr (if isAnd then
      x64Avx128I (.vpand (.avx (.xmm vd)) (.avx (.xmm ra)) (.avx (.xmm rb)))
      else x64Avx128I (.vpxor (.avx (.xmm vd)) (.avx (.xmm ra)) (.avx (.xmm rb))))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.regs = s.regs ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 64 = if isAnd then va &&& vb else va ^^^ vb) := by
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine fallsTo_mono (vpxor128_reg_fallsTo vd ra rb s) fun _ h => ?_; subst h
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
    rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      BitVec.setWidth_xor, RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
    dsimp only [AvxReg.base]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), ha, hb]
  · simp only [↓reduceIte]
    refine fallsTo_mono (vpand128_reg_fallsTo vd ra rb s) fun _ h => ?_; subst h
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
    rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      BitVec.setWidth_and, RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
    dsimp only [AvxReg.base]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), ha, hb]

private theorem x64EmitF64BitBin_core {h : Host} {k : Nat} {vd : RegMm} (isAnd : Bool)
    {pa pb : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 64} {P : Tup Val [f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BinIns vd pa pb (fun d s1 s2 =>
      if isAnd then x64Avx128I (.vpand (.avx (.xmm d)) (.avx (.xmm s1)) (.avx (.xmm s2)))
      else x64Avx128I (.vpxor (.avx (.xmm d)) (.avx (.xmm s1)) (.avx (.xmm s2)))) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : P (if isAnd then va &&& vb else va ^^^ vb, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitF64BinIns] at hc
  obtain ⟨⟨la, ra⟩, hla, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨⟨lb, rb⟩, hlb, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases hc
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  rw [← emitClean_append]
  refine Program.wp.append (stageF64Pair_wp hla hlb hpaV hha hhb) fun s2 h2 => ?_
  refine Program.wp.mono (Directive.FallsTo.wp (f64_bitBin_step isAnd vd ra rb va vb s2
    h2.2.2.2.2.1 h2.2.2.2.2.2)) fun s' h3 => ?_
  exact ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_f64_local h3.2.2.2.2) .nil⟩, h3.1.trans h2.1⟩,
    vecFrame_upd (fun r hr => by rw [h3.2.2.1]; exact h2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have h := not_mem_vecScratch1 hvr
        exact (h3.2.2.2.1 vr h.1).trans (h2.2.2.2.1 vr h.2.1 h.2.2))
      (Or.inr (h3.2.1.trans h2.2.1))⟩

private def stageV2F64Arg (tmp helper : RegMm) :
    PArg Reg64 RegMm CondCode (Ty.vec 1 f64) → Option (List Instr × RegMm)
  | .vec vr => some ([], vr)
  | .imm c => some (x64Movi128VexIns tmp helper c.1 c.2, tmp)
  | _ => none

private def stageV2Save (vd ra rb : RegMm) (la : List Instr) : List Instr × RegMm :=
  if rb == .mm15 && ra == vd then
    (la ++ [x64Avx128I (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm vd)))], .mm14)
  else (la, ra)

private theorem x64StageV2F64Pair_wp [Host] {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)}
    {la lb : List Instr} {ra rb : RegMm}
    {a0 a1 b0 b1 : BitVec 64} {s : MachineData}
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 1 f64, Ty.vec 1 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 1 f64) pa (a0, a1))
    (hhb : x64Mach.PArgHolds s (Ty.vec 1 f64) pb (b0, b1))
    (hla : stageV2F64Arg .mm14 .mm15 pa = some (la, ra))
    (hlb : stageV2F64Arg .mm15 vd pb = some (lb, rb)) :
    @Program.wp _ (emitClean ((stageV2Save vd ra rb la).1 ++ lb))
      (StagePost3 s vd .mm14 .mm15 128 (stageV2Save vd ra rb la).2 rb
        (toBits (Ty.vec 1 f64) (a0, a1)) (toBits (Ty.vec 1 f64) (b0, b1)))
      (fun _ _ => False) s := by
  have hneVd := ne_of_not_mem_x64VecScratch hdV
  dsimp only [stageV2Save]
  cases pa with
  | gpr _ => cases hla
  | vec rva =>
    delta stageV2F64Arg at hla; cases hla
    have hrva := ne_of_not_mem_x64VecScratch
      (hpaV ra (pargVecs_sub_2_1 (.vec ra) pb ra (mem_pargVecs_self ra)))
    cases pb with
    | gpr _ => cases hlb
    | vec rvb =>
      delta stageV2F64Arg at hlb; cases hlb
      have hrvb := ne_of_not_mem_x64VecScratch
        (hpaV rb (pargVecs_sub_2_2 (.vec ra) (.vec rb) rb (mem_pargVecs_self rb)))
      simp only [regMm_beq_false hrvb.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, emitClean_nil]
      exact Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, hha.2, hhb.2⟩
    | imm cb =>
      delta stageV2F64Arg at hlb; cases hlb; rcases hhb with rfl
      by_cases hav : ra = vd
      · subst hav
        simp only [regMm_beq_self, Bool.and_self, ↓reduceIte, List.nil_append,
          emitClean_append, emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (vmovups128_reg_fallsTo .mm14 ra s))
          fun _ h1 => ?_
        subst h1
        refine Program.wp.mono (x64Movi128Vex_wp .mm15 ra hneVd.2 b0 b1 _) fun s2 h2 => ?_
        exact ⟨h2.1, h2.2.1, h2.2.2.1,
          fun vr h1 h2' h3 => (h2.2.2.2.1 vr h3 h1).trans
            (RegZmms.get512_set_xmm_of_ne _ h2'.symm _),
          by rw [h2.2.2.2.1 .mm14 (by decide) hneVd.1.symm, RegZmms.get512_set_xmm_same,
            setWidth_512_128]; exact hha.2,
          h2.2.2.2.2.1⟩
      · simp only [regMm_beq_self, regMm_beq_false hav, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, List.nil_append]
        refine Program.wp.mono (x64Movi128Vex_wp .mm15 vd hneVd.2 b0 b1 s) fun s2 h2 => ?_
        exact ⟨h2.1, h2.2.1, h2.2.2.1, fun vr h1 _ h3 => h2.2.2.2.1 vr h3 h1,
          by rw [h2.2.2.2.1 ra hrva.2 hav]; exact hha.2, h2.2.2.2.2.1⟩
  | imm ca =>
    delta stageV2F64Arg at hla; cases hla; rcases hha with rfl
    cases pb with
    | gpr _ => cases hlb
    | vec rvb =>
      delta stageV2F64Arg at hlb; cases hlb
      have hrvb := ne_of_not_mem_x64VecScratch
        (hpaV rb (pargVecs_sub_2_2 (.imm (a0, a1) : PArg Reg64 RegMm CondCode (Ty.vec 1 f64))
          (.vec rb) rb (mem_pargVecs_self rb)))
      simp only [regMm_beq_false hrvb.2, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]
      refine Program.wp.mono (x64Movi128Vex_wp .mm14 .mm15 (by decide) a0 a1 s) fun s1 h1 => ?_
      exact ⟨h1.1, h1.2.1, h1.2.2.1, fun vr _ h2 h3 => h1.2.2.2.1 vr h2 h3,
        h1.2.2.2.2.1, by rw [h1.2.2.2.1 rb hrvb.1 hrvb.2]; exact hhb.2⟩
    | imm cb =>
      delta stageV2F64Arg at hlb; cases hlb; rcases hhb with rfl
      simp only [regMm_beq_self, regMm_beq_false hneVd.1.symm, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, emitClean_append]
      refine Program.wp.append (x64Movi128Vex_wp .mm14 .mm15 (by decide) a0 a1 s) fun s1 h1 => ?_
      refine Program.wp.mono (x64Movi128Vex_wp .mm15 vd hneVd.2 b0 b1 s1) fun s2 h2 => ?_
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
        fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
        fun vr h1' h2' h3 => (h2.2.2.2.1 vr h3 h1').trans (h1.2.2.2.1 vr h2' h3),
        by rw [h2.2.2.2.1 .mm14 (by decide) hneVd.1.symm, h1.2.2.2.2.1], h2.2.2.2.2.1⟩

private theorem v2f64_bitBin_step (isAnd : Bool) (vd ra rb : RegMm) (a0 a1 b0 b1 : BitVec 64)
    (s : MachineData) (ha : (s.zmms.get512 ra).setWidth 128 = toBits (Ty.vec 1 f64) (a0, a1))
    (hb : (s.zmms.get512 rb).setWidth 128 = toBits (Ty.vec 1 f64) (b0, b1)) :
    Directive.FallsTo (.instr (if isAnd then
      x64Avx128I (.vpand (.avx (.xmm vd)) (.avx (.xmm ra)) (.avx (.xmm rb)))
      else x64Avx128I (.vpxor (.avx (.xmm vd)) (.avx (.xmm ra)) (.avx (.xmm rb))))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.regs = s.regs ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 128 = toBits (Ty.vec 1 f64)
          (if isAnd then (a0 &&& b0, a1 &&& b1) else (a0 ^^^ b0, a1 ^^^ b1))) := by
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine fallsTo_mono (vpxor128_reg_fallsTo vd ra rb s) fun _ h => ?_
    subst h
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
    rw [RegZmms.get512_set_xmm_same, setWidth_512_128, RegZmms.get_eq_setWidth,
      RegZmms.get_eq_setWidth, show AvxReg.base (.xmm ra) = ra from rfl,
      show AvxReg.base (.xmm rb) = rb from rfl, ha, hb]
    exact toBits_v2f64_bitop (· ^^^ ·) (· ^^^ ·) xor
      (fun _ _ _ => BitVec.getLsbD_xor) (fun _ _ _ => BitVec.getLsbD_xor) a0 a1 b0 b1
  · simp only [↓reduceIte]
    refine fallsTo_mono (vpand128_reg_fallsTo vd ra rb s) fun _ h => ?_
    subst h
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
    rw [RegZmms.get512_set_xmm_same, setWidth_512_128, RegZmms.get_eq_setWidth,
      RegZmms.get_eq_setWidth, show AvxReg.base (.xmm ra) = ra from rfl,
      show AvxReg.base (.xmm rb) = rb from rfl, ha, hb]
    exact toBits_v2f64_bitop (· &&& ·) (· &&& ·) and
      (fun _ _ _ => BitVec.getLsbD_and) (fun _ _ _ => BitVec.getLsbD_and) a0 a1 b0 b1

private theorem x64EmitF64VecBitBinIns_v2_eq (isAnd : Bool) (vd : RegMm)
    (pa pb : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)) :
    x64EmitF64VecBitBinIns isAnd (pa, pb, ()) (.vec vd, ()) =
      (do
        let (la, ra) ← stageV2F64Arg .mm14 .mm15 pa
        let (lb, rb) ← stageV2F64Arg .mm15 vd pb
        let p := stageV2Save vd ra rb la
        let op := if isAnd then
            x64Avx128I (.vpand (.avx (.xmm vd)) (.avx (.xmm p.2)) (.avx (.xmm rb)))
          else x64Avx128I (.vpxor (.avx (.xmm vd)) (.avx (.xmm p.2)) (.avx (.xmm rb)))
        some (p.1 ++ lb ++ [op], maskNone)) := by
  cases pa <;> cases pb <;> rfl

private theorem x64EmitF64VecBitBin_v2_spec {h : Host} {k : Nat} (isAnd : Bool) {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 b0 b1 : BitVec 64} {P : Tup Val [Ty.vec 1 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64VecBitBinIns isAnd (pa, pb, ()) (.vec vd, ()) = some (c, clob))
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 1 f64, Ty.vec 1 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 1 f64, Ty.vec 1 f64])
      (pa, pb, ()) ((a0, a1), (b0, b1), ()))
    (hwp : P (if isAnd then (a0 &&& b0, a1 &&& b1) else (a0 ^^^ b0, a1 ^^^ b1), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 1 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rw [x64EmitF64VecBitBinIns_v2_eq] at hc
  obtain ⟨⟨la, ra⟩, hla, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨⟨lb, rb⟩, hlb, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases hc
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  apply vecFallsTo_of_wp
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine Program.wp.append (x64StageV2F64Pair_wp hdV hpaV hha hhb hla hlb) fun s2 h2 => ?_
  refine Program.wp.mono (Directive.FallsTo.wp (v2f64_bitBin_step isAnd vd
    (stageV2Save vd ra rb la).2 rb a0 a1 b0 b1 s2 h2.2.2.2.2.1 h2.2.2.2.2.2)) fun s' h3 => ?_
  exact ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_v2f64_of_setWidth h3.2.2.2.2) .nil⟩,
      h3.1.trans h2.1⟩,
    vecFrame_upd (fun r hr => by rw [h3.2.2.1]; exact h2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have h := not_mem_vecScratch1 hvr
        exact (h3.2.2.2.1 vr h.1).trans (h2.2.2.2.1 vr h.1 h.2.1 h.2.2))
      (Or.inr (h3.2.1.trans h2.2.1))⟩

public theorem x64EmitF64VecBitBin_spec {h : Host} {k : Nat} {t : Ty} (isAnd : Bool)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {c : List Instr} {clob : FlagMask}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64VecBitBinIns isAnd pas dsts = some (c, clob))
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (if isAnd then (OpCode.and t).wp vs P else (OpCode.xor t).wp vs P))
    (ht3 : t ≠ Ty.vec 3 f64) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) (tupDstGprs dsts ++ x64Scratch)
      (tupDstVecs dsts ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  by_cases ht0 : t = .float .d
  · subst ht0
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases d with
    | gpr _ => cases hc
    | vec vd =>
      delta x64EmitF64VecBitBinIns f64VecShape? at hc
      dsimp (config := { zeta := false }) only at hc
      exact x64EmitF64BitBin_core isAnd hc hpaV hhold (by cases isAnd <;> exact hwp)
  · by_cases ht1 : t = .pair (.float .d) (.float .d)
    · subst ht1
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      rcases vs with ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨⟩⟩
      cases d with
      | gpr _ => cases hc
      | vec vd =>
        exact x64EmitF64VecBitBin_v2_spec isAnd hc (hdV vd (mem_tupDstVecs1 vd)) hpaV hhold
          (by cases isAnd <;> exact hwp)
    · by_cases ht2 : t = .pair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d))
      · subst ht2
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
        rcases vs with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟩⟩
        cases d with
        | gpr _ => cases hc
        | vec vd =>
          delta x64EmitF64VecBitBinIns f64VecShape? at hc
          dsimp (config := { zeta := false }) only at hc
          cases isAnd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc hwp
            refine x64EmitV4F64Bin_spec
              (fun d s1 s2 =>
                x64AvxI .w256 (.vpxor (.avx (.ymm d)) (.avx (.ymm s1)) (.avx (.ymm s2))))
              (· ^^^ ·) ?_ hwp hc hpaV hhold
            intro d s1 s2 st _ _ _ _ _ hk; simp only [t_step_simp]
            dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
              MachineData.setAvxReg]
            rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth, packedBinOp64_256_xor]
            exact hk _ rfl
          · simp only [↓reduceIte] at hc hwp
            refine x64EmitV4F64Bin_spec
              (fun d s1 s2 =>
                x64AvxI .w256 (.vpand (.avx (.ymm d)) (.avx (.ymm s1)) (.avx (.ymm s2))))
              (· &&& ·) ?_ hwp hc hpaV hhold
            intro d s1 s2 st _ _ _ _ _ hk; simp only [t_step_simp]
            dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
              MachineData.setAvxReg]
            rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth, packedBinOp64_256_and]
            exact hk _ rfl
      · exfalso
        delta x64EmitF64VecBitBinIns at hc
        rcases hs : f64VecShape? t with _ | (_ | _ | _ | _)
        · rw [hs] at hc; cases hc
        · exact ht0 rfl
        · exact ht1 rfl
        · exact ht2 rfl
        · exact ht3 rfl

/-! ## 6. VEX128/VEX256 `mkpair` / `unpair` Bridges (`f64 ↔ v2f64 ↔ v4f64`) -/

private theorem x64EmitMkpairIns_f64_eq (vd : RegMm) (pa pb : PArg Reg64 RegMm CondCode f64) :
    x64EmitMkpairIns (a := f64) (b := f64) (pa, pb, ()) (.vec vd, ()) = (do
      let (la, ra) ← x64StageF64Ins .mm14 pa; let (lb, rb) ← x64StageF64Ins .mm15 pb
      some (la ++ lb ++ [x64Avx128I (.vunpcklpd (.xmm vd) (.xmm ra) (.avx (.xmm rb)))],
        maskNone)) := rfl
private theorem x64EmitMkpairIns_v2f64_eq (vd : RegMm)
    (pa pb : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)) :
    x64EmitMkpairIns (a := Ty.vec 1 f64) (b := Ty.vec 1 f64) (pa, pb, ()) (.vec vd, ()) = (do
      let (la, ra) ← stageV2F64Arg .mm14 .mm15 pa; let (lb, rb) ← stageV2F64Arg .mm15 vd pb
      let p := stageV2Save vd ra rb la
      some (p.1 ++ lb ++ [x64AvxI .w256 (.vinsertf128 (.ymm vd) (.ymm p.2)
        (.avx (.xmm rb)) (.int64 1))], maskNone)) := by cases pa <;> cases pb <;> rfl
private theorem x64EmitUnpairIns_f64_eq (v0 v1 : RegMm)
    (pa : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)) :
    x64EmitUnpairIns (a := f64) (b := f64) (pa, ()) (.vec v0, .vec v1, ()) =
      (if v0 == v1 then none else match pa with
        | .vec vs => some ([x64Avx128I (.vunpckhpd (.xmm .mm14) (.xmm vs) (.avx (.xmm vs))),
            x64Avx128I (.vmovq (.xmm v0) (.xmm vs)),
            x64Avx128I (.vmovq (.xmm v1) (.xmm .mm14))], maskNone)
        | .imm c => some (x64Movi64Ins v0 c.1 ++ x64Movi64Ins v1 c.2, maskNone)
        | _ => none) := rfl
private theorem x64EmitUnpairIns_v2f64_eq (v0 v1 : RegMm)
    (pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)) :
    x64EmitUnpairIns (a := Ty.vec 1 f64) (b := Ty.vec 1 f64) (pa, ()) (.vec v0, .vec v1, ()) =
      (if v0 == v1 then none else match pa with
        | .vec vs => some ([x64AvxI .w256 (.vextractf128 (.avx (.xmm .mm14)) (.ymm vs) (.int64 1)),
            x64Avx128I (.vmovups (.avx (.xmm v0)) (.avx (.xmm vs))),
            x64Avx128I (.vmovups (.avx (.xmm v1)) (.avx (.xmm .mm14)))], maskNone)
        | .imm c => some (x64Movi128VexIns v0 .mm14 c.1.1 c.1.2 ++
            x64Movi128VexIns v1 .mm14 c.2.1 c.2.2, maskNone)
        | _ => none) := rfl

public theorem x64EmitMkpairF64_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 64} {P : Tup Val [Ty.vec 1 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitMkpairIns (a := f64) (b := f64) (pa, pb, ()) (.vec vd, ()) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : P ((va, vb), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 1 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rw [x64EmitMkpairIns_f64_eq] at hc
  obtain ⟨⟨la, ra⟩, hla, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨⟨lb, rb⟩, hlb, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases hc
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  rw [← emitClean_append]
  refine Program.wp.append (stageF64Pair_wp hla hlb hpaV hha hhb) fun s2 h2 => ?_
  refine Program.wp.mono (Directive.FallsTo.wp (vunpcklpd128_fallsTo vd ra rb s2)) fun _ h3 => ?_
  subst h3
  refine ⟨⟨⟨((va, vb), ()), hwp, .cons (vecHolds_v2f64_of_setWidth ?_) .nil⟩, h2.1⟩,
    vecFrame_upd (fun r hr => h2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have h := not_mem_vecScratch1 hvr; dsimp only
        rw [RegZmms.get512_set_xmm_of_ne _ h.1.symm, h2.2.2.2.1 vr h.2.1 h.2.2])
      (Or.inr h2.2.1)⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_xmm_same, setWidth_512_128, vunpcklpd128_eq,
    RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
  dsimp only [AvxReg.base]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), h2.2.2.2.2.1, h2.2.2.2.2.2]

public theorem x64EmitMkpairV2F64_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 b0 b1 : BitVec 64} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitMkpairIns (a := Ty.vec 1 f64) (b := Ty.vec 1 f64)
      (pa, pb, ()) (.vec vd, ()) = some (c, clob))
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 1 f64, Ty.vec 1 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 1 f64, Ty.vec 1 f64])
      (pa, pb, ()) ((a0, a1), (b0, b1), ()))
    (hwp : P (((a0, a1), (b0, b1)), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rw [x64EmitMkpairIns_v2f64_eq] at hc
  obtain ⟨⟨la, ra⟩, hla, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨⟨lb, rb⟩, hlb, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases hc
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  apply vecFallsTo_of_wp
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine Program.wp.append (x64StageV2F64Pair_wp hdV hpaV hha hhb hla hlb) fun s2 h2 => ?_
  refine Program.wp.mono (Directive.FallsTo.wp
    (vinsertf128_1_fallsTo vd (stageV2Save vd ra rb la).2 rb s2)) fun _ h3 => ?_
  subst h3
  refine ⟨⟨⟨(((a0, a1), (b0, b1)), ()), hwp, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩,
      h2.1⟩,
    vecFrame_upd (fun r hr => h2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have h := not_mem_vecScratch1 hvr; dsimp only
        rw [RegZmms.get512_set_ymm_of_ne _ h.1.symm, h2.2.2.2.1 vr h.1 h.2.1 h.2.2])
      (Or.inr h2.2.1)⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_ymm_same, setWidth_512_256, RegZmms.get_eq_setWidth,
    RegZmms.get_eq_setWidth, show AvxReg.base (.xmm rb) = rb from rfl,
    show AvxReg.base (.ymm (stageV2Save vd ra rb la).2) = (stageV2Save vd ra rb la).2 from rfl,
    extractLsb'_0_128_setWidth, h2.2.2.2.2.1, h2.2.2.2.2.2, vinsertf128_eq,
    toBits_vec_eq_append (k := 1)]

public theorem x64EmitUnpairF64_spec {h : Host} {k : Nat} {v0 v1 : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 : BitVec 64} {P : Tup Val [f64, f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitUnpairIns (a := f64) (b := f64) (pa, ()) (.vec v0, .vec v1, ()) = some (c, clob))
    (hdV : ∀ vr ∈ [v0, v1], vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 1 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 1 f64]) (pa, ()) ((a0, a1), ()))
    (hwp : P (a0, a1, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([v0, v1] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64, f64])
        (.vec v0, .vec v1, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  rw [x64EmitUnpairIns_f64_eq] at hc
  by_cases h01 : v0 = v1
  · subst h01; rw [regMm_beq_self, ite_eq_left rfl] at hc; cases hc
  rw [regMm_beq_false h01, ite_eq_right Bool.false_ne_true] at hc
  rcases hhold with _ | ⟨hha, _⟩
  have hv0 := ne_of_not_mem_x64VecScratch (hdV v0 List.mem_cons_self)
  cases pa with
  | gpr _ => cases hc
  | vec vs =>
    cases hc
    have hvs := ne_of_not_mem_x64VecScratch (hpaV vs (mem_tupArgVecs1 vs))
    apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.cons (Directive.FallsTo.wp (vunpckhpd128_fallsTo .mm14 vs vs s))
      fun _ h1 => ?_
    subst h1
    refine Program.wp.cons (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg v0 vs _))
      fun _ h2 => ?_
    subst h2
    refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg v1 .mm14 _))
      fun _ h3 => ?_
    subst h3
    have h128 : (s.zmms.get512 vs).setWidth 128 = toBits (Ty.vec 1 f64) (a0, a1) := hha.2
    refine ⟨⟨⟨(a0, a1, ()), hwp, .cons (vecHolds_f64_local ?_)
      (.cons (vecHolds_f64_local ?_) .nil)⟩, rfl⟩,
      vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
        have h := not_mem_vecScratch2 hvr; dsimp only
        rw [RegZmms.get512_set_xmm_of_ne _ h.2.1.symm,
          RegZmms.get512_set_xmm_of_ne _ h.1.symm,
          RegZmms.get512_set_xmm_of_ne _ h.2.2.1.symm]) (Or.inr rfl)⟩
    · dsimp only [x64Mach]
      rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm h01), RegZmms.get512_set_xmm_same,
        setWidth_512_128_64_local, RegZmms.get512_set_xmm_of_ne _ hvs.1.symm,
        ← BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), h128, setWidth_64_toBits_v2f64]
    · dsimp only [x64Mach]
      rw [RegZmms.get512_set_xmm_same, setWidth_512_128_64_local,
        RegZmms.get512_set_xmm_of_ne _ hv0.1, RegZmms.get512_set_xmm_same,
        BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
        RegZmms.get_eq_setWidth, show AvxReg.base (.xmm vs) = vs from rfl, h128, vunpckhpd128_lo64]
  | imm ca =>
    cases hc; rcases hha with rfl
    apply vecFallsTo_of_wp; rw [emitClean_append]
    refine Program.wp.append (x64Movi64_wp v0 a0 s) fun s1 h1 => ?_
    refine Program.wp.mono (x64Movi64_wp v1 a1 s1) fun s2 h2 => ?_
    exact ⟨⟨⟨(a0, a1, ()), hwp,
        .cons (vecHolds_f64_local (by
          dsimp only [x64Mach]; rw [h2.2.2.2.1 v0 h01, h1.2.2.2.2, setWidth_512_128_64_local]))
        (.cons (vecHolds_f64_local (by
          dsimp only [x64Mach]; rw [h2.2.2.2.2, setWidth_512_128_64_local])) .nil)⟩,
        h2.1.trans h1.1⟩,
      vecFrame_upd (fun r hr => (h2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1).trans
          (h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1))
        (fun vr hvr => by
          have h := not_mem_vecScratch2 hvr
          exact (h2.2.2.2.1 vr h.2.1).trans (h1.2.2.2.1 vr h.1))
        (Or.inr (h2.2.1.trans h1.2.1))⟩

public theorem x64EmitUnpairV2F64_spec {h : Host} {k : Nat} {v0 v1 : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 a2 a3 : BitVec 64} {P : Tup Val [Ty.vec 1 f64, Ty.vec 1 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitUnpairIns (a := Ty.vec 1 f64) (b := Ty.vec 1 f64)
      (pa, ()) (.vec v0, .vec v1, ()) = some (c, clob))
    (hdV : ∀ vr ∈ [v0, v1], vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64]) (pa, ()) (((a0, a1), (a2, a3)), ()))
    (hwp : P ((a0, a1), (a2, a3), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([v0, v1] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 1 f64, Ty.vec 1 f64])
        (.vec v0, .vec v1, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  rw [x64EmitUnpairIns_v2f64_eq] at hc
  by_cases h01 : v0 = v1
  · subst h01; rw [regMm_beq_self, ite_eq_left rfl] at hc; cases hc
  rw [regMm_beq_false h01, ite_eq_right Bool.false_ne_true] at hc
  rcases hhold with _ | ⟨hha, _⟩
  have hv0 := ne_of_not_mem_x64VecScratch (hdV v0 List.mem_cons_self)
  have hv1 := ne_of_not_mem_x64VecScratch (hdV v1 (List.mem_cons_of_mem _ List.mem_cons_self))
  cases pa with
  | gpr _ => cases hc
  | vec vs =>
    cases hc
    have hvs := ne_of_not_mem_x64VecScratch (hpaV vs (mem_tupArgVecs1 vs))
    apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.cons (Directive.FallsTo.wp (vextractf128_1_fallsTo .mm14 vs s)) fun _ h1 => ?_
    subst h1
    refine Program.wp.cons (Directive.FallsTo.wp (vmovups128_reg_fallsTo v0 vs _)) fun _ h2 => ?_
    subst h2
    refine Program.wp.mono (Directive.FallsTo.wp (vmovups128_reg_fallsTo v1 .mm14 _)) fun _ h3 => ?_
    subst h3
    have h256 :
        (s.zmms.get512 vs).setWidth 256 = toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) := hha.2
    refine ⟨⟨⟨((a0, a1), (a2, a3), ()), hwp, .cons (vecHolds_v2f64_of_setWidth ?_)
      (.cons (vecHolds_v2f64_of_setWidth ?_) .nil)⟩, rfl⟩,
      vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
        have h := not_mem_vecScratch2 hvr; dsimp only
        rw [RegZmms.get512_set_xmm_of_ne _ h.2.1.symm,
          RegZmms.get512_set_xmm_of_ne _ h.1.symm,
          RegZmms.get512_set_xmm_of_ne _ h.2.2.1.symm]) (Or.inr rfl)⟩
    · dsimp only [x64Mach]
      rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm h01), RegZmms.get512_set_xmm_same,
        setWidth_512_128, RegZmms.get512_set_xmm_of_ne _ hvs.1.symm,
        ← BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 256), h256,
        setWidth_128_toBits_v4f64]
    · dsimp only [x64Mach]
      rw [RegZmms.get512_set_xmm_same, setWidth_512_128, RegZmms.get512_set_xmm_of_ne _ hv0.1,
        RegZmms.get512_set_xmm_same, setWidth_512_128, RegZmms.get_eq_setWidth,
        show AvxReg.base (.ymm vs) = vs from rfl, h256, extractLsb'_128_toBits_v4f64]
  | imm ca =>
    cases hc; rcases hha with rfl
    apply vecFallsTo_of_wp; rw [emitClean_append]
    refine Program.wp.append (x64Movi128Vex_wp v0 .mm14 hv0.1.symm a0 a1 s) fun s1 h1 => ?_
    refine Program.wp.mono (x64Movi128Vex_wp v1 .mm14 hv1.1.symm a2 a3 s1) fun s2 h2 => ?_
    exact ⟨⟨⟨((a0, a1), (a2, a3), ()), hwp,
        .cons (vecHolds_v2f64_of_setWidth (by
          dsimp only [x64Mach]; rw [h2.2.2.2.1 v0 h01 hv0.1, h1.2.2.2.2.1]))
        (.cons (vecHolds_v2f64_of_setWidth h2.2.2.2.2.1) .nil)⟩,
        h2.1.trans h1.1⟩,
      vecFrame_upd (fun r hr => (h2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1).trans
          (h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1))
        (fun vr hvr => by
          have h := not_mem_vecScratch2 hvr
          exact (h2.2.2.2.1 vr h.2.1 h.2.2.1).trans (h1.2.2.2.1 vr h.1 h.2.2.1))
        (Or.inr (h2.2.1.trans h1.2.1))⟩

/-! ## 7. Memory-Operand FMA (`vfmadd231sd` / `vfmadd231pd`) -/

private theorem vfmadd231sd_mem_fallsTo (addr : AddrExpr) (a : BitVec 64) (vd r1 : RegMm)
    (i : Int) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a 8 = some i) :
    Directive.FallsTo (x64Avx128 (.vfmadd231sd (.xmm vd) (.xmm r1) (.mem addr))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 vd).setWidth 128).replaceLow
          (sseFma231_64 ((s.zmms.get512 vd).setWidth 64)
            ((s.zmms.get512 r1).setWidth 64) (BitVec.ofInt 64 i)))) }) := by
  intro _ p _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [load_All_of_loadInt _ _ .W64 _ _ i hload, RegZmms.get_eq_setWidth,
    RegZmms.get_eq_setWidth, AvxReg.base, take_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

private theorem vfmadd231pd256_mem_fallsTo (addr : AddrExpr) (a : BitVec 64) (vd r1 : RegMm)
    (i : Int) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a 32 = some i) :
    Directive.FallsTo (x64Avx .w256 (.vfmadd231pd (.ymm vd) (.ymm r1) (.mem addr))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (BitVec.packedTerOp 64 sseFma231_64 ((s.zmms.get512 vd).setWidth 256)
          ((s.zmms.get512 r1).setWidth 256) (BitVec.ofInt 256 i))) }) := by
  intro _ p _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [loadAvx_All_of_loadInt _ _ .W256 _ _ i hload, RegZmms.get_eq_setWidth,
    RegZmms.get_eq_setWidth]
  exact hk _ rfl

private def saveAlias64 (vd r0 : RegMm) : List Instr × RegMm :=
  if r0 == vd then ([x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))], .mm14) else ([], r0)

private theorem saveAlias64_wp [Host] (vd r0 : RegMm) (val : BitVec 64) (s : MachineData)
    (hne : vd ≠ .mm14) (hr0 : (s.zmms.get512 r0).setWidth 64 = val) :
    (saveAlias64 vd r0).2 ≠ vd ∧
    @Program.wp _ (emitClean (saveAlias64 vd r0).1)
      (SavePost s .mm14 (saveAlias64 vd r0).2 64 val) (fun _ _ => False) s := by
  dsimp only [saveAlias64]
  by_cases h1 : r0 = vd
  · subst h1
    simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine ⟨hne.symm,
      Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg .mm14 r0 s)) fun _ h => ?_⟩
    subst h
    exact ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _,
      by rw [RegZmms.get512_set_xmm_same, setWidth_512_128_64_local, hr0]⟩
  · simp only [regMm_beq_false h1, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
    exact ⟨h1, Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, hr0⟩⟩

private theorem fmaMem_common {h : Host} {t : Ty} {vd : RegMm}
    {addrB : AddrArg Reg64} {pre : List Instr} {fmaIns : Instr} {s s0 : MachineData}
    {P : Tup Val [t] → Prop} {res : Val t}
    (hP0 : P (res, ())) (hpre : pre = (x64AddrPrepIns addrB).1)
    (haR : ∀ r ∈ addrB.regs, r ∉ x64Scratch)
    (hd : s0.dmem = s.dmem) (hs : s0.status = s.status) (hg : s0.regs = s.regs)
    (hz : ∀ vr, vr ≠ vd → vr ≠ .mm14 → s0.zmms.get512 vr = s.zmms.get512 vr)
    (hstep : ∀ s1 : MachineData,
      s1.dmem = s.dmem → s1.zmms = s0.zmms →
      (∀ [Kraken.Labels] (p : Std.Rco Int64),
        (@AddrExpr.interp _ ⟨.W64⟩ (x64AddrPrepIns addrB).2 s1.regs p).zeroExtend 64 =
          addrB.eval s.regs.get64) →
      Directive.FallsTo (.instr fmaIns) s1
        (fun s' => s'.dmem = s1.dmem ∧ s'.status = s1.status ∧ s'.regs = s1.regs ∧
          (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s1.zmms.get512 vr) ∧
          x64Mach.PDstHolds s' t (.vec vd) res)) :
    @Program.wp h (emitClean (pre ++ [fmaIns]))
      (fun s' => ((∃ r, P r ∧ x64Mach.PDstHolds s' t (.vec vd) r.1) ∧
          x64Mach.mem s' = x64Mach.mem s) ∧
        x64Mach.Frame x64CondReads s s' x64Scratch (vd :: x64VecScratch) maskNone)
      (fun _ _ => False) s0 := by
  subst hpre
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  have hprep := x64AddrPrep_fallsTo haR (s := s0)
  dsimp only [x64AddrPrep] at hprep
  refine Program.wp.append hprep fun s1 h1 => ?_
  have hev : addrB.eval s0.regs.get64 = addrB.eval s.regs.get64 := by rw [hg]
  refine Program.wp.mono (Directive.FallsTo.wp (hstep s1 (h1.1.trans hd) h1.2.2.1
    (fun {_} p => hev ▸ h1.2.2.2.2 p))) fun s' h2 => ?_
  exact ⟨⟨⟨(res, ()), hP0, h2.2.2.2.2⟩, h2.1.trans (h1.1.trans hd)⟩,
    vecFrame_upd (fun r hr => by
        rw [h2.2.2.1, h1.2.2.2.1 r (ne_of_not_mem_x64Scratch hr).1, hg])
      (fun vr hvr => by
        have hv := not_mem_vecScratch1 hvr
        rw [h2.2.2.2.1 vr hv.1, h1.2.2.1, hz vr hv.1 hv.2.1])
      (Or.inr (h2.2.1.trans (h1.2.1.trans hs)))⟩

private theorem x64EmitFmaMem_f64_spec {h : Host} {k : Nat} {vd ra rvc : RegMm}
    {addrB : AddrArg Reg64} {ins : List Instr} {clob : FlagMask}
    {va vB vc : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hci :
      (let (pre, memAddr) := x64AddrPrepIns addrB
       if rvc == vd then
         some (pre ++ [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra) (.mem memAddr))], maskNone)
       else
         let (sa, ra') :=
           if ra == vd then ([x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))], .mm14) else ([], ra)
         some (sa ++ [x64Avx128I (.vmovq (.xmm vd) (.xmm rvc))] ++ pre ++
           [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra') (.mem memAddr))], maskNone)) =
      some (ins, clob))
    (haR : ∀ r ∈ addrB.regs, r ∉ x64Scratch)
    (hvd : vd ∉ x64VecScratch) (hrvc' : rvc ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s f64 (.vec ra) va)
    (hload : loadVal (x64Mach.mem s) f64 (addrB.eval (x64Mach.getGpr s)) = some vB)
    (hhc : x64Mach.PArgHolds s f64 (.vec rvc) vc)
    (hwp : OpCode.wp (.ffma f64) (va, vB, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean ins) x64Scratch (vd :: x64VecScratch) clob s
      (fun s' => (∃ r, P r ∧ x64Mach.PDstHolds s' f64 (.vec vd) r.1) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  have hneVd := ne_of_not_mem_x64VecScratch hvd
  have hrvc := ne_of_not_mem_x64VecScratch hrvc'
  obtain ⟨im, him, hveq⟩ := Option.bind_eq_some_iff.mp hload; cases hveq
  have hP0 : P (sseFma231_64 vc va (BitVec.ofInt 64 im), ()) :=
    sseFma231_64_wp va (BitVec.ofInt 64 im) vc (fun r => P (r, ())) hwp
  have hstep : ∀ (r1 : RegMm) (s0 s1 : MachineData),
      (s0.zmms.get512 vd).setWidth 64 = vc → (s0.zmms.get512 r1).setWidth 64 = va →
      s1.dmem = s.dmem → s1.zmms = s0.zmms →
      (∀ [Kraken.Labels] (p : Std.Rco Int64),
        (@AddrExpr.interp _ ⟨.W64⟩ (x64AddrPrepIns addrB).2 s1.regs p).zeroExtend 64 =
          addrB.eval s.regs.get64) →
      Directive.FallsTo (x64Avx128 (.vfmadd231sd (.xmm vd) (.xmm r1)
        (.mem (x64AddrPrepIns addrB).2))) s1
        (fun s' => s'.dmem = s1.dmem ∧ s'.status = s1.status ∧ s'.regs = s1.regs ∧
          (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s1.zmms.get512 vr) ∧
          x64Mach.PDstHolds s' f64 (.vec vd) (sseFma231_64 vc va (BitVec.ofInt 64 im))) := by
    intro r1 s0 s1 hc0 ha0 hd1 hz1 haddr
    refine fallsTo_mono (vfmadd231sd_mem_fallsTo _ _ vd r1 im s1 haddr (hd1 ▸ him))
      fun _ h => ?_
    subst h
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _,
      vecHolds_f64_local ?_⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      setWidth_replaceLow (by decide : 64 ≤ 128), hz1, hc0, ha0]
  by_cases hcv : rvc = vd
  · subst hcv; simp only [regMm_beq_self, ↓reduceIte] at hci; cases hci
    apply vecFallsTo_of_wp
    exact fmaMem_common hP0 rfl haR rfl rfl rfl (fun _ _ _ => rfl) (hstep ra s · hhc.2 hha.2)
  · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte] at hci; cases hci
    apply vecFallsTo_of_wp
    change @Program.wp h (emitClean ((saveAlias64 vd ra).1 ++
      [x64Avx128I (.vmovq (.xmm vd) (.xmm rvc))] ++ (x64AddrPrepIns addrB).1 ++
      [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm (saveAlias64 vd ra).2)
        (.mem (x64AddrPrepIns addrB).2))])) _ _ s
    rw [List.append_assoc (saveAlias64 vd ra).1, List.append_assoc (saveAlias64 vd ra).1,
      emitClean_append]
    have ⟨hneRa, hsave⟩ := saveAlias64_wp vd ra va s hneVd.1 hha.2
    refine Program.wp.append hsave fun s1 h1 => ?_
    rw [List.append_assoc, List.singleton_append, emitClean_cons]
    refine Program.wp.cons (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg vd rvc s1))
      fun _ h2 => ?_
    subst h2
    exact fmaMem_common hP0 rfl haR h1.1 h1.2.1 h1.2.2.1
      (fun vr hv h14 => by rw [RegZmms.get512_set_xmm_of_ne _ hv.symm, h1.2.2.2.1 vr h14])
      (hstep _ _ ·
        (by rw [RegZmms.get512_set_xmm_same, setWidth_512_128_64_local,
          h1.2.2.2.1 rvc hrvc.1]; exact hhc.2)
        (by rw [RegZmms.get512_set_xmm_of_ne _ hneRa.symm, h1.2.2.2.2]))

private theorem x64EmitFmaMem_v4f64_spec {h : Host} {k : Nat} {vd ra rvc : RegMm}
    {addrB : AddrArg Reg64} {ins : List Instr} {clob : FlagMask}
    {va vB vc : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hci :
      (let (pre, memAddr) := x64AddrPrepIns addrB
       let vmov256 (d s : RegMm) := x64AvxI .w256 (.vmovups (.avx (.ymm d)) (.avx (.ymm s)))
       if rvc == vd then
         some (pre ++ [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm ra) (.mem memAddr))], maskNone)
       else
         let (sa, ra') := if ra == vd then ([vmov256 .mm14 vd], .mm14) else ([], ra)
         some (sa ++ [vmov256 vd rvc] ++ pre ++
           [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm ra') (.mem memAddr))], maskNone)) =
      some (ins, clob))
    (haR : ∀ r ∈ addrB.regs, r ∉ x64Scratch)
    (hvd : vd ∉ x64VecScratch) (hrvc' : rvc ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 2 f64) (.vec ra) va)
    (hload : loadVal (x64Mach.mem s) (Ty.vec 2 f64) (addrB.eval (x64Mach.getGpr s)) = some vB)
    (hhc : x64Mach.PArgHolds s (Ty.vec 2 f64) (.vec rvc) vc)
    (hwp : OpCode.wp (.ffma (Ty.vec 2 f64)) (va, vB, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean ins) x64Scratch (vd :: x64VecScratch) clob s
      (fun s' => (∃ r, P r ∧ x64Mach.PDstHolds s' (Ty.vec 2 f64) (.vec vd) r.1) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  have hneVd := ne_of_not_mem_x64VecScratch hvd
  have hrvc := ne_of_not_mem_x64VecScratch hrvc'
  rcases va with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases vc with ⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩
  obtain ⟨im, him, hveq⟩ := Option.bind_eq_some_iff.mp hload; cases hveq
  have hvb : toBits (Ty.vec 2 f64) (ofBits (Ty.vec 2 f64) (BitVec.ofInt 256 im)) =
      BitVec.ofInt 256 im := toBits_ofBits (Ty.vec 2 f64) _
  rcases hbEq : ofBits (Ty.vec 2 f64) (BitVec.ofInt 256 im) with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rw [hbEq] at hvb
  have hP0 := ffma_v4f64_hP (hbEq ▸ hwp)
  have hha256 : (s.zmms.get512 ra).setWidth 256 =
      toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) := hha.2
  have hhc256 : (s.zmms.get512 rvc).setWidth 256 =
      toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)) := hhc.2
  have hstep : ∀ (r1 : RegMm) (s0 s1 : MachineData),
      (s0.zmms.get512 vd).setWidth 256 = toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)) →
      (s0.zmms.get512 r1).setWidth 256 = toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) →
      s1.dmem = s.dmem → s1.zmms = s0.zmms →
      (∀ [Kraken.Labels] (p : Std.Rco Int64),
        (@AddrExpr.interp _ ⟨.W64⟩ (x64AddrPrepIns addrB).2 s1.regs p).zeroExtend 64 =
          addrB.eval s.regs.get64) →
      Directive.FallsTo (x64Avx .w256 (.vfmadd231pd (.ymm vd) (.ymm r1)
        (.mem (x64AddrPrepIns addrB).2))) s1
        (fun s' => s'.dmem = s1.dmem ∧ s'.status = s1.status ∧ s'.regs = s1.regs ∧
          (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s1.zmms.get512 vr) ∧
          x64Mach.PDstHolds s' (Ty.vec 2 f64) (.vec vd)
            ((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
             (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3))) := by
    intro r1 s0 s1 hc0 ha0 hd1 hz1 haddr
    refine fallsTo_mono (vfmadd231pd256_mem_fallsTo _ _ vd r1 im s1 haddr (hd1 ▸ him))
      fun _ h => ?_
    subst h
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
      vecHolds_v4f64_of_setWidth ?_⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_ymm_same, setWidth_512_256, hz1, hc0, ha0, ← hvb]
    exact packedTerOp64_v4f64 sseFma231_64 c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3
  by_cases hcv : rvc = vd
  · subst hcv; simp only [regMm_beq_self, ↓reduceIte] at hci; cases hci
    apply vecFallsTo_of_wp
    exact fmaMem_common hP0 rfl haR rfl rfl rfl (fun _ _ _ => rfl) (hstep ra s · hhc256 hha256)
  · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte] at hci; cases hci
    apply vecFallsTo_of_wp
    change @Program.wp h (emitClean ((saveAlias256 .mm14 vd ra).1 ++
      [x64AvxI .w256 (.vmovups (.avx (.ymm vd)) (.avx (.ymm rvc)))] ++ (x64AddrPrepIns addrB).1 ++
      [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm (saveAlias256 .mm14 vd ra).2)
        (.mem (x64AddrPrepIns addrB).2))])) _ _ s
    rw [List.append_assoc (saveAlias256 .mm14 vd ra).1,
      List.append_assoc (saveAlias256 .mm14 vd ra).1, emitClean_append]
    have ⟨hneRa, _, hsave⟩ := saveAlias256_wp .mm14 vd ra _ s hneVd.1.symm hha256
    refine Program.wp.append hsave fun s1 h1 => ?_
    rw [List.append_assoc, List.singleton_append, emitClean_cons]
    refine Program.wp.cons (Directive.FallsTo.wp (vmovups256_reg_fallsTo vd rvc s1)) fun _ h2 => ?_
    subst h2
    exact fmaMem_common hP0 rfl haR h1.1 h1.2.1 h1.2.2.1
      (fun vr hv h14 => by rw [RegZmms.get512_set_ymm_of_ne _ hv.symm, h1.2.2.2.1 vr h14])
      (hstep _ _ ·
        (by rw [RegZmms.get512_set_ymm_same, setWidth_512_256, h1.2.2.2.1 rvc hrvc.1, hhc256])
        (by rw [RegZmms.get512_set_ymm_of_ne _ hneRa.symm, h1.2.2.2.2]))

private theorem x64EmitFmaMemIns_match1_none {α : Type}
    (h1 h2 : RegMm → RegMm → α) (h3 : α) {t : Ty}
    (pa pc : PArg Reg64 RegMm CondCode t) (ht1 : t ≠ f64) (ht2 : t ≠ Ty.vec 2 f64) :
    x64EmitFmaMemIns.match_1 (fun _ _ _ => α) t pa pc h1 h2 (fun _ _ _ => h3) = h3 := by
  cases t with
  | float f => cases f <;> first | exact absurd rfl ht1 | rfl
  | pair t1 t2 =>
    cases t1 <;> try rfl
    rename_i t11 t12; cases t11 <;> try rfl
    rename_i f11; cases f11 <;> try rfl
    cases t12 <;> try rfl
    rename_i f12; cases f12 <;> try rfl
    cases t2 <;> try rfl
    rename_i t21 t22; cases t21 <;> try rfl
    rename_i f21; cases f21 <;> try rfl
    cases t22 <;> try rfl
    rename_i f22; cases f22 <;> first | exact absurd rfl ht2 | rfl
  | _ => rfl

private theorem x64EmitFmaMemIns_none_of_ne {t : Ty} (vd : RegMm)
    (pa : PArg Reg64 RegMm CondCode t) (addrB : AddrArg Reg64)
    (pc : PArg Reg64 RegMm CondCode t) (ht1 : t ≠ f64) (ht2 : t ≠ Ty.vec 2 f64) :
    x64EmitFmaMemIns t vd pa addrB pc = none := by
  delta x64EmitFmaMemIns
  cases x64AddrValid addrB
  · rfl
  · dsimp only [Bool.not_true, ↓reduceIte]
    exact x64EmitFmaMemIns_match1_none _ _ none pa pc ht1 ht2

public theorem x64EmitFmaMem_spec {h : Host} {k : Nat} {t : Ty} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode t} {addrB : AddrArg Reg64}
    {pc : PArg Reg64 RegMm CondCode t} {c : List Directive} {clob : FlagMask}
    {va vB vc : Val t} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitFmaMem t vd pa addrB pc = some (c, clob))
    (haR : ∀ r ∈ addrB.regs, r ∉ x64Scratch)
    (hvd : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ pa.vecs ++ pc.vecs, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s t pa va)
    (hload : loadVal (x64Mach.mem s) t (addrB.eval (x64Mach.getGpr s)) = some vB)
    (hhc : x64Mach.PArgHolds s t pc vc)
    (hwp : OpCode.wp (.ffma t) (va, vB, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k c x64Scratch (vd :: x64VecScratch) clob s
      (fun s' => (∃ r, P r ∧ x64Mach.PDstHolds s' t (.vec vd) r.1) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitFmaMem, emitCleanPair] at hc
  obtain ⟨⟨ins, clob'⟩, hci, hce⟩ := Option.map_eq_some_iff.mp hc; cases hce
  cases hva : x64AddrValid addrB
  · delta x64EmitFmaMemIns at hci; rw [hva] at hci; cases hci
  by_cases ht1 : t = f64
  · subst ht1
    delta x64EmitFmaMemIns at hci; rw [hva] at hci; dsimp only [Bool.not_true, ↓reduceIte] at hci
    cases pa with
    | vec ra =>
      cases pc with
      | vec rvc =>
        exact x64EmitFmaMem_f64_spec hci haR hvd
          (hpaV rvc (List.mem_append_right _ List.mem_cons_self)) hha hload hhc hwp
      | _ => cases hci
    | _ => cases hci
  · by_cases ht2 : t = Ty.vec 2 f64
    · subst ht2
      delta x64EmitFmaMemIns at hci; rw [hva] at hci; dsimp only [Bool.not_true, ↓reduceIte] at hci
      cases pa with
      | vec ra =>
        cases pc with
        | vec rvc =>
          exact x64EmitFmaMem_v4f64_spec hci haR hvd
            (hpaV rvc (List.mem_append_right _ List.mem_cons_self)) hha hload hhc hwp
        | _ => cases hci
      | _ => cases hci
    · rw [x64EmitFmaMemIns_none_of_ne vd pa addrB pc ht1 ht2] at hci; cases hci

/-! ## 8. VEX256 `vcvtps2pd` (`v4f32 → v4f64` reg & fused memory operand) -/

private theorem toBits_v4f32_eq_append (x0 x1 x2 x3 : BitVec 32) :
    toBits v4f32 ((x0, x1), (x2, x3)) = (x3 ++ x2) ++ (x1 ++ x0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [v4f32, Ty.vec, toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append]
private theorem extractLsb'_append_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' 0 n = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', ↓reduceIte, decide_true,
    Bool.true_and, Nat.zero_add]
private theorem extractLsb'_append_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' n m = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have hge : ¬(n + i < n) := Nat.not_lt.mpr (Nat.le_add_right n i)
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', hge, ↓reduceIte, decide_true,
    Bool.true_and, Nat.add_sub_cancel_left]

private theorem lane32_toBits_v4f32 (x0 x1 x2 x3 : BitVec 32) :
    (toBits v4f32 ((x0, x1), (x2, x3))).lane 32 0 = x0 ∧
    (toBits v4f32 ((x0, x1), (x2, x3))).lane 32 1 = x1 ∧
    (toBits v4f32 ((x0, x1), (x2, x3))).lane 32 2 = x2 ∧
    (toBits v4f32 ((x0, x1), (x2, x3))).lane 32 3 = x3 := by
  rw [toBits_v4f32_eq_append]
  have hlo (a b : BitVec 64) (s : Nat) (hs : s + 32 ≤ 64) :
      (a ++ b).extractLsb' s 32 = b.extractLsb' s 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt : s + i < 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi s) hs
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, hlt, ↓reduceIte,
      decide_true, Bool.true_and]
  have hhi (a b : BitVec 64) (s : Nat) :
      (a ++ b).extractLsb' (64 + s) 32 = a.extractLsb' s 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hge : ¬(64 + s + i < 64) :=
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right 64 s) (Nat.le_add_right _ i))
    have hsub : 64 + s + i - 64 = s + i := by rw [Nat.add_assoc, Nat.add_sub_cancel_left]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, hge, hsub, ↓reduceIte,
      decide_true, Bool.true_and]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [BitVec.lane]
  · rw [Nat.mul_zero, hlo _ _ 0 (by decide), extractLsb'_append_lo]
  · rw [Nat.mul_one, hlo _ _ 32 (by decide), extractLsb'_append_hi]
  · rw [show 32 * 2 = 64 + 0 from rfl, hhi, extractLsb'_append_lo]
  · rw [show 32 * 3 = 64 + 32 from rfl, hhi, extractLsb'_append_hi]

private theorem ofLanes_vcvtps2pd_v4f32 (x0 x1 x2 x3 : BitVec 32) :
    BitVec.ofLanes .W256 .W64
      (fun i => sseCvtPs2PdLane ((toBits v4f32 ((x0, x1), (x2, x3))).lane 32 i)) =
    toBits (Ty.vec 2 f64)
      ((sseCvtPs2PdLane x0, sseCvtPs2PdLane x1),
       (sseCvtPs2PdLane x2, sseCvtPs2PdLane x3)) := by
  have hl := lane32_toBits_v4f32 x0 x1 x2 x3
  rw [← bvOfLanes_eq_ofLanes .W256 .W64
    (fun i => sseCvtPs2PdLane ((toBits v4f32 ((x0, x1), (x2, x3))).lane 32 i)) (by decide),
    ofLanes64_4_eq, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]

private theorem toBits_v2f64_extract_v4f32 (x0 x1 x2 x3 : BitVec 32) :
    let bits := toBits v4f32 ((x0, x1), (x2, x3))
    toBits (Ty.vec 1 f64) (bits.extractLsb' 0 64, bits.extractLsb' 64 64) = bits := by
  dsimp only
  rw [toBits_v4f32_eq_append, toBits_vec_eq_append (k := 0),
    extractLsb'_append_lo, extractLsb'_append_hi]; rfl

private theorem vcvtps2pd256_reg_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vcvtps2pd (.ymm vd) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd) (BitVec.ofLanes .W256 .W64 (fun i =>
        sseCvtPs2PdLane (((s.zmms.get512 vs).setWidth 128).lane 32 i)))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; exact hk _ rfl
private theorem vcvtps2pd256_mem_fallsTo (addr : AddrExpr) (a : BitVec 64) (vd : RegMm)
    (i : Int) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a 16 = some i) :
    Directive.FallsTo (x64Avx .w256 (.vcvtps2pd (.ymm vd) (.mem addr))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd) (BitVec.ofLanes .W256 .W64 (fun j =>
        sseCvtPs2PdLane ((BitVec.ofInt 128 i).lane 32 j)))) }) := by
  intro _ p _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [loadAvx_All_of_loadInt _ _ .W128 _ _ i hload]; exact hk _ rfl
private theorem convertFloatTree_v4f32_v4f64 {x0 x1 x2 x3 : BitVec 32}
    {P : Tup Val [v4f64] → Prop}
    (hwp : OpCode.wp (.vfcvt v4f32 v4f64) (((x0, x1), (x2, x3)), ()) P) :
    P (((sseCvtPs2PdLane x0, sseCvtPs2PdLane x1),
        (sseCvtPs2PdLane x2, sseCvtPs2PdLane x3)), ()) := by
  dsimp only [OpCode.wp, v4f32, v4f64, Ty.vec, convertFloatTree] at hwp
  exact sseCvtPs2PdLane_sound x3 (sseCvtPs2PdLane_sound x2
    (sseCvtPs2PdLane_sound x1 (sseCvtPs2PdLane_sound x0 hwp)))

public theorem x64EmitVfcvt_spec {h : Host} {k : Nat} {sTy dTy : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [sTy]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [dTy]}
    {ins : List Instr} {clob : FlagMask} {vs : Tup Val [sTy]}
    {P : Tup Val [dTy] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hci : x64VopIns (.vfcvt sTy dTy) pas dsts = some (ins, clob))
    (hhold : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : OpCode.wp (.vfcvt sTy dTy) vs P) :
    x64Mach.FallsTo x64CondReads h k (emitClean ins)
      (tupDstGprs dsts ++ x64Scratch) (tupDstVecs dsts ++ x64VecScratch) clob s
      (fun s' => (∃ r, P r ∧ TRel (x64Mach.PDstHolds s') dsts r) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64VopIns] at hci; delta x64EmitVfcvtIns at hci
  by_cases hty : sTy = v4f32 ∧ dTy = v4f64
  · rw [dite_eq_left hty] at hci
    rcases hty with ⟨rfl, rfl⟩
    dsimp only at hci
    rcases vs with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟩⟩
    rcases pas with ⟨pa, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    rcases hhold with _ | ⟨hpa, _⟩
    have hP0 := convertFloatTree_v4f32_v4f64 hwp
    cases pd with
    | gpr _ => cases pa <;> cases hci
    | vec vd =>
      cases pa with
      | gpr _ => cases hci
      | vec rvs =>
        cases hci
        apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (vcvtps2pd256_reg_fallsTo vd rvs s))
          fun _ h1 => ?_
        subst h1
        refine ⟨⟨⟨_, hP0, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, rfl⟩,
          vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
            have hv := not_mem_vecScratch1 hvr; dsimp only
            rw [RegZmms.get512_set_ymm_of_ne _ hv.1.symm]) (Or.inr rfl)⟩
        have hpa128 : (s.zmms.get512 rvs).setWidth 128 = toBits v4f32 ((x0, x1), (x2, x3)) := hpa.2
        dsimp only [x64Mach]
        rw [RegZmms.get512_set_ymm_same, setWidth_512_256, hpa128]
        exact ofLanes_vcvtps2pd_v4f32 x0 x1 x2 x3
      | imm ci =>
        cases hci; rcases hpa with rfl
        apply vecFallsTo_of_wp; simp only [emitClean_append, emitClean_cons, emitClean_nil]
        let bits := toBits v4f32 ((x0, x1), (x2, x3))
        refine Program.wp.append (x64Movi128Vex_wp .mm14 .mm15 (by decide)
          (bits.extractLsb' 0 64) (bits.extractLsb' 64 64) s) fun s1 h1 => ?_
        refine Program.wp.mono (Directive.FallsTo.wp (vcvtps2pd256_reg_fallsTo vd .mm14 s1))
          fun _ h2 => ?_
        subst h2
        refine ⟨⟨⟨_, hP0, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, h1.1⟩,
          vecFrame_upd (fun r hr => h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
            (fun vr hvr => by
              have hv := not_mem_vecScratch1 hvr; dsimp only
              rw [RegZmms.get512_set_ymm_of_ne _ hv.1.symm, h1.2.2.2.1 vr hv.2.1 hv.2.2])
            (Or.inr h1.2.1)⟩
        dsimp only [x64Mach]
        rw [RegZmms.get512_set_ymm_same, setWidth_512_256, h1.2.2.2.2.1, toBits_v2f64_extract_v4f32]
        exact ofLanes_vcvtps2pd_v4f32 x0 x1 x2 x3
  · rw [dite_eq_right hty] at hci; cases hci

public theorem x64EmitVfcvtMem_spec {h : Host} {k : Nat} {sTy dTy : Ty} {vd : RegMm}
    {addr : AddrArg Reg64} {c : List Directive} {clob : FlagMask}
    {vSrc : Val sTy} {P : Tup Val [dTy] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitVfcvtMem sTy dTy vd addr = some (c, clob))
    (haR : ∀ r ∈ addr.regs, r ∉ x64Scratch)
    (hload : loadVal (x64Mach.mem s) sTy (addr.eval (x64Mach.getGpr s)) = some vSrc)
    (hwp : OpCode.wp (.vfcvt sTy dTy) (vSrc, ()) P) :
    x64Mach.FallsTo x64CondReads h k c x64Scratch (vd :: x64VecScratch) clob s
      (fun s' => (∃ r, P r ∧ x64Mach.PDstHolds s' dTy (.vec vd) r.1) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitVfcvtMem, emitCleanPair] at hc
  obtain ⟨⟨ins, clob'⟩, hci, hce⟩ := Option.map_eq_some_iff.mp hc; cases hce
  delta x64EmitVfcvtMemIns at hci
  cases hva : x64AddrValid addr
  · rw [hva] at hci; cases hci
  rw [hva] at hci; dsimp only [Bool.not_true, ↓reduceIte] at hci
  by_cases hty : (sTy == v4f32 && dTy == v4f64) = true
  · rw [ite_eq_left hty] at hci; cases hci
    obtain ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp hty
    have hs' := beq_iff_eq.mp hs; have hd' := beq_iff_eq.mp hd
    subst hs'; subst hd'
    obtain ⟨im, him, hveq⟩ := Option.bind_eq_some_iff.mp hload; cases hveq
    have hvs : toBits v4f32 (ofBits v4f32 (BitVec.ofInt 128 im)) = BitVec.ofInt 128 im :=
      toBits_ofBits v4f32 _
    rcases hsEq : ofBits v4f32 (BitVec.ofInt 128 im) with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
    rw [hsEq] at hvs
    have hP0 := convertFloatTree_v4f32_v4f64 (hsEq ▸ hwp)
    apply vecFallsTo_of_wp
    refine fmaMem_common hP0 rfl haR rfl rfl rfl (fun _ _ _ => rfl) fun s1 hd1 _ haddr => ?_
    refine fallsTo_mono
      (vcvtps2pd256_mem_fallsTo _ _ vd im s1 haddr (hd1 ▸ him)) fun _ h => ?_
    subst h
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
      vecHolds_v4f64_of_setWidth ?_⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_ymm_same, setWidth_512_256, ← hvs]
    exact ofLanes_vcvtps2pd_v4f32 x0 x1 x2 x3
  · rw [ite_eq_right hty] at hci; cases hci

end LeanQbe.T.Amd64
