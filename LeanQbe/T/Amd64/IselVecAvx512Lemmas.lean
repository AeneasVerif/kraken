module

public import LeanQbe.T.Amd64.IselVecAvx2Lemmas
import LeanQbe.T.Logic.PeelTactics

/-!
# SysV x64 AVX-512F `v8f64` Soundness (`IselVecAvx512Lemmas`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves `x64Mach.FallsTo` soundness for:
* EVEX-512 `v8f64` `.fadd` (`vaddpd`), `.fsub` (`vsubpd`), `.fmul` (`vmulpd`), `.ffma`
  (`vfmadd231pd`), `.fabs`, `.fneg`, `.and` (`vpandq`), and `.xor` (`vpxorq`).
* EVEX-512 `mkpair` / `unpair` bridges between `v4f64` and `v8f64` (`vinsertf64x4`/`vextractf64x4`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Kraken.X64
open scoped LeanQbe.T.BvHom

/-! ## 1. `v8f64` Bit-Layout & Packed-Op Helpers -/

private theorem regMm_beq_self (r : RegMm) : (r == r) = true := by
  cases r <;> rfl

private theorem vecHolds_v4f64_of_setWidth {s : MachineData} {vr : RegMm} {v : Val (Ty.vec 2 f64)}
    (h : (x64Mach.getVec s vr).setWidth 256 = toBits (Ty.vec 2 f64) v) :
    x64Mach.PDstHolds s (Ty.vec 2 f64) (.vec vr) v :=
  ⟨by decide, h⟩

private theorem vecHolds_v8f64_of_setWidth {s : MachineData} {vr : RegMm} {v : Val (Ty.vec 3 f64)}
    (h : (x64Mach.getVec s vr).setWidth 512 = toBits (Ty.vec 3 f64) v) :
    x64Mach.PDstHolds s (Ty.vec 3 f64) (.vec vr) v :=
  ⟨by decide, h⟩

private theorem toBits_vec_eq_append {k : Nat} (lo hi : Val (Ty.vec k f64)) :
    toBits (Ty.vec (k + 1) f64) (lo, hi) =
      toBits (Ty.vec k f64) hi ++ toBits (Ty.vec k f64) lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [Ty.vec, toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append]

private theorem getLsbD_bvOfLanes_64_512 {k : Nat} (f : Nat → BitVec 64) (i : Nat)
    (hi : i < 64 * k) :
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

private theorem ofLanes64_single (f : Nat → BitVec 64) : LeanQbe.T.bvOfLanes 64 64 f = f 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvOfLanes_64_512 (k := 1) f i hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

private theorem ofLanes64_append {n : Nat} (f : Nat → BitVec 64) :
    LeanQbe.T.bvOfLanes (64 * (n + n)) 64 f =
      (LeanQbe.T.bvOfLanes (64 * n) 64 (fun j => f (n + j)) ++
       LeanQbe.T.bvOfLanes (64 * n) 64 f).cast (Nat.mul_add 64 n n).symm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvOfLanes_64_512 f i hi, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt : i < 64 * n
  · simp only [hlt, ↓reduceIte, getLsbD_bvOfLanes_64_512 f i hlt]
  · simp only [hlt, ↓reduceIte]
    have hge := Nat.le_of_not_lt hlt
    have hsub := Nat.sub_lt_left_of_lt_add hge (Nat.mul_add 64 n n ▸ hi)
    rw [getLsbD_bvOfLanes_64_512 _ (i - 64 * n) hsub]
    conv => lhs; rw [(Nat.add_sub_of_le hge).symm]
    rw [Nat.mul_add_div (by decide : 0 < 64), Nat.mul_add_mod]

private theorem ofLanes64_succ {k : Nat} (f : Nat → BitVec 64) :
    LeanQbe.T.bvOfLanes (64 * (k + 1)) 64 f =
      (LeanQbe.T.bvOfLanes (64 * k) 64 (fun j => f (j + 1)) ++ f 0).cast
        (Nat.mul_succ 64 k).symm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvOfLanes_64_512 f i hi, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · simp only [hlt, ↓reduceIte, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    have hge := Nat.le_of_not_lt hlt
    have hsub := Nat.sub_lt_left_of_lt_add hge (Nat.add_comm (64 * k) 64 ▸ (Nat.mul_succ 64 k ▸ hi))
    rw [getLsbD_bvOfLanes_64_512 _ (i - 64) hsub]
    conv => lhs; rw [(Nat.add_sub_of_le hge).symm]
    rw [Nat.add_div_left _ (by decide : 0 < 64), Nat.add_mod_left]

private theorem toBits_v8f64_eq_ofLanes (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    toBits (Ty.vec 3 f64) (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) =
      LeanQbe.T.bvOfLanes 512 64 (fun j => [x0, x1, x2, x3, x4, x5, x6, x7].getD j 0#64) := by
  have h2 (f : Nat → BitVec 64) : LeanQbe.T.bvOfLanes 128 64 f = f 1 ++ f 0 := by
    have h := ofLanes64_append (n := 1) f
    rw [ofLanes64_single, ofLanes64_single, BitVec.cast_eq] at h; exact h
  have h4 (f : Nat → BitVec 64) : LeanQbe.T.bvOfLanes 256 64 f = (f 3 ++ f 2) ++ (f 1 ++ f 0) := by
    have h := ofLanes64_append (n := 2) f
    rw [h2, h2, BitVec.cast_eq] at h; exact h
  have h8 : LeanQbe.T.bvOfLanes 512 64 (fun j => [x0, x1, x2, x3, x4, x5, x6, x7].getD j 0#64) =
      ((x7 ++ x6) ++ (x5 ++ x4)) ++ ((x3 ++ x2) ++ (x1 ++ x0)) := by
    have h := ofLanes64_append (n := 4) (fun j => [x0, x1, x2, x3, x4, x5, x6, x7].getD j 0#64)
    rw [h4, h4, BitVec.cast_eq] at h; exact h
  rw [h8, toBits_vec_eq_append (k := 2), toBits_vec_eq_append (k := 1),
    toBits_vec_eq_append (k := 1), toBits_vec_eq_append (k := 0), toBits_vec_eq_append (k := 0),
    toBits_vec_eq_append (k := 0), toBits_vec_eq_append (k := 0)]; rfl

private theorem ofLanes64_eq_of_lt {k : Nat} {g h : Nat → BitVec 64}
    (heq : ∀ j, j < k → g j = h j) :
    LeanQbe.T.bvOfLanes (64 * k) 64 g = LeanQbe.T.bvOfLanes (64 * k) 64 h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvOfLanes_64_512 g i hi, getLsbD_bvOfLanes_64_512 h i hi,
    heq _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_comm 64 k ▸ hi))]

private theorem lane_ofLanes64 {k : Nat} (f : Nat → BitVec 64) {j : Nat} (hj : j < k) :
    (LeanQbe.T.bvOfLanes (64 * k) 64 f).lane 64 j = f j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (64 * j))
    (Nat.mul_succ 64 j ▸ Nat.mul_le_mul_left 64 hj)
  rw [getLsbD_bvOfLanes_64_512 f _ hlt,
    Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt hi, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem packedBinOp64_ofLanes (f : BitVec 64 → BitVec 64 → BitVec 64)
    (g h : Nat → BitVec 64) :
    BitVec.packedBinOp (simdW := .W512) .W64 f
      (LeanQbe.T.bvOfLanes 512 64 g) (LeanQbe.T.bvOfLanes 512 64 h) =
      LeanQbe.T.bvOfLanes 512 64 (fun j => f (g j) (h j)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi512 : i < 512 := hi
  rw [getLsbD_packedBinOp .W64 _ _ _ (by decide) i hi,
    getLsbD_bvOfLanes_64_512 (k := 8) _ i hi512]
  have hdiv : i / 64 < 8 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi512
  rw [lane_ofLanes64 (k := 8) g hdiv, lane_ofLanes64 (k := 8) h hdiv]

private theorem fin8_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (j : Nat) (hj : j < 8) : P j := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 8 j))

private theorem packedBinOp64_v8f64 (f : BitVec 64 → BitVec 64 → BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64) :
    BitVec.packedBinOp (simdW := .W512) .W64 f
      (toBits (Ty.vec 3 f64) (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))))
      (toBits (Ty.vec 3 f64) (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7)))) =
    toBits (Ty.vec 3 f64)
      (((f a0 b0, f a1 b1), (f a2 b2, f a3 b3)), ((f a4 b4, f a5 b5), (f a6 b6, f a7 b7))) := by
  rw [toBits_v8f64_eq_ofLanes, toBits_v8f64_eq_ofLanes, toBits_v8f64_eq_ofLanes,
    packedBinOp64_ofLanes]
  exact ofLanes64_eq_of_lt (k := 8) (fin8_cases rfl rfl rfl rfl rfl rfl rfl rfl)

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

private theorem packedTerOp64_v8f64 (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64) :
    BitVec.packedTerOp 64 f
      (toBits (Ty.vec 3 f64) (((c0, c1), (c2, c3)), ((c4, c5), (c6, c7))))
      (toBits (Ty.vec 3 f64) (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))))
      (toBits (Ty.vec 3 f64) (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7)))) =
    toBits (Ty.vec 3 f64)
      (((f c0 a0 b0, f c1 a1 b1), (f c2 a2 b2, f c3 a3 b3)),
       ((f c4 a4 b4, f c5 a5 b5), (f c6 a6 b6, f c7 a7 b7))) := by
  rw [toBits_v8f64_eq_ofLanes, toBits_v8f64_eq_ofLanes, toBits_v8f64_eq_ofLanes,
    toBits_v8f64_eq_ofLanes, packedTerOp64_ofLanes f 8]
  exact ofLanes64_eq_of_lt (k := 8) (fin8_cases rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem packedBinOp64_bitop_eq (bop512 : BitVec 512 → BitVec 512 → BitVec 512)
    (f : BitVec 64 → BitVec 64 → BitVec 64) (op : Bool → Bool → Bool)
    (h512 : ∀ (x y : BitVec 512) i, i < 512 →
      (bop512 x y).getLsbD i = op (x.getLsbD i) (y.getLsbD i))
    (hf : ∀ a b k, k < 64 → (f a b).getLsbD k = op (a.getLsbD k) (b.getLsbD k))
    (x y : BitVec 512) : bop512 x y = BitVec.packedBinOp (simdW := .W512) .W64 f x y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : i % 64 < 64 := Nat.mod_lt i (by decide)
  rw [h512 x y i hi, getLsbD_packedBinOp .W64 _ x y (by decide) i hi, hf _ _ _ hm]
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hm, decide_true, Bool.true_and,
    Nat.div_add_mod]

private theorem bv_or_shl_setWidth {m w : Nat} (hm : m + m ≤ w) (hi lo : BitVec m) :
    (hi.setWidth w <<< m) ||| lo.setWidth w = (hi ++ lo).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, hi_lt, decide_true, Bool.true_and]
  by_cases h1 : i < m
  · simp only [h1, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, ↓reduceIte]
  · have hge : m ≤ i := Nat.le_of_not_lt h1
    simp only [h1, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte,
      BitVec.getLsbD_of_ge lo _ hge, Bool.or_false]
    by_cases h2 : i < m + m
    · have hsub : i - m < m := Nat.sub_lt_left_of_lt_add hge h2
      have hsub_w : i - m < w :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hsub (Nat.le_add_right m m)) hm
      simp only [hsub_w, decide_true, Bool.true_and]
    · have hsub_ge : m ≤ i - m := Nat.le_sub_of_add_le (Nat.le_of_not_lt h2)
      simp only [BitVec.getLsbD_of_ge hi _ hsub_ge, Bool.and_false]

private theorem bv_or_shl_eq_append {m : Nat} (hi lo : BitVec m) :
    (hi.setWidth (m + m) <<< m) ||| lo.setWidth (m + m) = hi ++ lo := by
  rw [bv_or_shl_setWidth (Nat.le_refl _), BitVec.setWidth_eq]

private theorem x64Splat512_eq_toBits (x : BitVec 64) :
    x64Splat512 x = toBits (Ty.vec 3 f64) (((x, x), (x, x)), ((x, x), (x, x))) := by
  have h256 : x64Splat256 x = toBits (Ty.vec 2 f64) ((x, x), (x, x)) := by
    rw [toBits_vec_eq_append (k := 1), toBits_vec_eq_append (k := 0)]
    dsimp only [x64Splat256]
    have hhi : (x.setWidth 256 <<< 192) ||| (x.setWidth 256 <<< 128) =
        (x ++ x).setWidth 256 <<< 128 := by
      rw [← bv_or_shl_setWidth (m := 64) (w := 256) (by decide) x x,
        BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add]
    rw [BitVec.or_assoc, bv_or_shl_setWidth (m := 64) (w := 256) (by decide) x x, hhi]
    exact bv_or_shl_eq_append (x ++ x) (x ++ x)
  rw [toBits_vec_eq_append (k := 2), ← h256]
  exact bv_or_shl_eq_append (x64Splat256 x) (x64Splat256 x)

private theorem extractLsb'_zero_eq_setWidth {n m : Nat} (x : BitVec n) :
    x.extractLsb' 0 m = x.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]

private theorem setWidth_append_lo {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    (hi ++ lo).setWidth m = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi_lt, decide_true, Bool.true_and,
    ↓reduceIte]

private theorem extractLsb'_append_hi {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    (hi ++ lo).extractLsb' m n = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  have hge : ¬(m + i < m) := Nat.not_lt.mpr (Nat.le_add_right m i)
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi_lt, decide_true, Bool.true_and,
    hge, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem not_mem_vecClob {vd vr : RegMm} (h : vr ∉ [vd] ++ x64VecScratch) :
    vr ≠ vd ∧ vr ≠ .mm14 ∧ vr ≠ .mm15 := by
  simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at h; exact h

private theorem not_mem_vecClob_scr {vd vr : RegMm} (h : vr ∉ [vd] ++ x64VecScratch) :
    vr ≠ vd ∧ vr ∉ x64VecScratch := by
  have ⟨h1, h2, h3⟩ := not_mem_vecClob h
  exact ⟨h1, by
    simp only [x64VecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h2, h3⟩⟩

/-! ## 2. `v8f64` Staging & Single-Instruction FallsTo Helpers -/

private theorem x64StageV8F64_wp [Host] (tmp : RegMm)
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)}
    {va : Val (Ty.vec 3 f64)} {la : List Instr} {ra : RegMm} {s : MachineData}
    (hst : x64StageV8F64Ins tmp pa = some (la, ra))
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 3 f64) pa va) :
    ((ra ∉ x64VecScratch) ∨ ra = tmp) ∧
    @Program.wp _ (emitClean la)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        s'.zmms.get512 ra = toBits (Ty.vec 3 f64) va)
      (fun _ _ => False) s := by
  cases pa with
  | vec vr =>
    dsimp only [x64StageV8F64Ins] at hst; simp only [Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    refine ⟨Or.inl (hpaV vr (by simp [pargVecs])), ?_⟩
    simp only [emitClean_nil]
    exact Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      by have h2 : (s.zmms.get512 vr).setWidth 512 = toBits (Ty.vec 3 f64) va := hha.2
         rwa [BitVec.setWidth_eq] at h2⟩
  | imm ca =>
    dsimp only [x64StageV8F64Ins] at hst
    cases hv : x64VmoviWithIns .mm14 .w512 tmp ((toBits (Ty.vec 3 f64) ca).setWidth 512) with
    | none => rw [hv] at hst; cases hst
    | some ci =>
      rw [hv] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      rcases hst with ⟨rfl, rfl⟩; rcases hha with rfl
      refine ⟨Or.inr rfl, Program.wp.mono (x64VmoviWith_w512_only_vd hv s) ?_⟩
      rintro s' ⟨hd, hs, hg, hv', hvd⟩
      exact ⟨hd, hs, hg, hv', by
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hvd
        exact hvd.trans (BitVec.setWidth_eq (toBits (Ty.vec 3 f64) ca))⟩
  | gpr _ => dsimp only [x64StageV8F64Ins] at hst; cases hst

private theorem x64StageV8F64Pair_wp [Host]
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)}
    {va vb : Val (Ty.vec 3 f64)} {la lb : List Instr} {ra rb : RegMm} {s : MachineData}
    (hla : x64StageV8F64Ins .mm14 pa = some (la, ra))
    (hlb : x64StageV8F64Ins .mm15 pb = some (lb, rb))
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hpbV : ∀ vr ∈ pargVecs pb, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 3 f64) pa va)
    (hhb : x64Mach.PArgHolds s (Ty.vec 3 f64) pb vb) :
    ra ≠ .mm15 ∧ rb ≠ .mm14 ∧
    @Program.wp _ (emitClean (la ++ lb))
      (fun s2 => s2.dmem = s.dmem ∧ s2.status = s.status ∧
        (∀ r, r ≠ .r10 → s2.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ∉ x64VecScratch → s2.zmms.get512 vr = s.zmms.get512 vr) ∧
        s2.zmms.get512 ra = toBits (Ty.vec 3 f64) va ∧
        s2.zmms.get512 rb = toBits (Ty.vec 3 f64) vb)
      (fun _ _ => False) s := by
  have ⟨hra, hwa⟩ := x64StageV8F64_wp .mm14 hla hpaV hha
  have hne15 : ra ≠ .mm15 :=
    hra.elim (fun h => (ne_of_not_mem_x64VecScratch h).2) (fun h => h ▸ by decide)
  have hrb14 : rb ≠ .mm14 := by
    have ⟨hrb, _⟩ := x64StageV8F64_wp .mm15 hlb hpbV hhb
    exact hrb.elim (fun h => (ne_of_not_mem_x64VecScratch h).1) (fun h => h ▸ by decide)
  refine ⟨hne15, hrb14, ?_⟩
  rw [emitClean_append]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hhb1 : x64Mach.PArgHolds s1 (Ty.vec 3 f64) pb vb := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch (hpbV vr (by simp [pargVecs]))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := x64StageV8F64_wp .mm15 hlb hpbV hhb1
  refine Program.wp.mono hwb ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
  refine ⟨hd2.trans hd1, hs2.trans hs1, fun r hr => (hg2 r hr).trans (hg1 r hr),
    fun vr hvr => by have hv := ne_of_not_mem_x64VecScratch hvr; rw [hv2 vr hv.2, hv1 vr hv.1],
    by rw [hv2 ra hne15, hra1], hrb2⟩

private theorem vmovdqu32_512_reg_fallsTo [Host] (d s0 : RegMm) (st : MachineData) :
    Directive.FallsTo (x64Avx .w512 (.vmovdqu32 (.avx (.zmm d)) (.avx (.zmm s0)))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d) (st.zmms.get512 s0)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
  rw [BitVec.setWidth_eq]; exact hk _ rfl

private theorem vmovups256_reg_fallsTo [Host] (d s0 : RegMm) (st : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vmovups (.avx (.ymm d)) (.avx (.ymm s0)))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.ymm d)
        ((st.zmms.get512 s0).setWidth 256)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; exact hk _ rfl

private theorem vinsertf64x4_1_fallsTo [Host] (d r1 r2 : RegMm) (st : MachineData) :
    Directive.FallsTo
      (x64Avx .w512 (.vinsertf64x4 (.zmm d) (.zmm r1) (.avx (.ymm r2)) (.int64 1))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
        ((st.zmms.get512 r2).setWidth 256 ++ (st.zmms.get512 r1).setWidth 256)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg, ConstExpr.interp!]
  have hbit : (Int64.toBitVec 1).getLsbD 0 = true := by decide
  simp only [hbit, ↓reduceIte]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
  dsimp only [AvxReg.base, AvxWidth.bits]
  rw [BitVec.setWidth_eq, extractLsb'_zero_eq_setWidth,
    bv_or_shl_eq_append ((st.zmms.get512 r2).setWidth 256) ((st.zmms.get512 r1).setWidth 256)]
  exact hk _ rfl

private theorem vextractf64x4_1_fallsTo [Host] (d rs : RegMm) (st : MachineData) :
    Directive.FallsTo
      (x64Avx .w512 (.vextractf64x4 (.avx (.ymm d)) (.zmm rs) (.int64 1))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.ymm d)
        ((st.zmms.get512 rs).extractLsb' 256 256)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, MachineData.setAvx, MachineData.setAvxReg, ConstExpr.interp!]
  have hbit : (Int64.toBitVec 1).getLsbD 0 = true := by decide
  simp only [hbit, ↓reduceIte]
  rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
  rw [BitVec.setWidth_eq]; exact hk _ rfl

private theorem vfmadd231pd_512_fallsTo [Host] (d s1 s2 : RegMm) (st : MachineData) :
    Directive.FallsTo (x64Avx .w512 (.vfmadd231pd (.zmm d) (.zmm s1) (.avx (.zmm s2)))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
        (BitVec.packedTerOp 64 sseFma231_64 (st.zmms.get512 d)
          (st.zmms.get512 s1) (st.zmms.get512 s2))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
  dsimp only [AvxReg.base, AvxWidth.bits]
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact hk _ rfl

private theorem saveIfEq_wp [Host] (tmp r vd : RegMm) (st : MachineData) (hvd : tmp ≠ vd) :
    (if r == vd then tmp else r) ≠ vd ∧
    @Program.wp _
      (emitClean (if r == vd then
        [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm tmp)) (.avx (.zmm vd)))] else []))
      (fun st' => st'.dmem = st.dmem ∧ st'.status = st.status ∧
        (∀ g, st'.regs.get64 g = st.regs.get64 g) ∧
        (∀ vr, vr ≠ tmp → st'.zmms.get512 vr = st.zmms.get512 vr) ∧
        st'.zmms.get512 (if r == vd then tmp else r) = st.zmms.get512 r)
      (fun _ _ => False) st := by
  by_cases h : r = vd
  · subst h
    simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine ⟨hvd, Program.wp.mono (Directive.FallsTo.wp (vmovdqu32_512_reg_fallsTo tmp r st)) ?_⟩
    rintro s' rfl
    exact ⟨rfl, rfl, fun _ => rfl, fun vr hvr => RegZmms.get512_set_zmm_of_ne _ hvr.symm _,
      RegZmms.get512_set_zmm_same _ _ _⟩
  · simp only [regMm_beq_false h, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
    exact ⟨h, Program.wp_nil ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩⟩

private theorem savePair_wp [Host] {ra0 rb0 vd : RegMm} {s2 : MachineData}
    (hneVd : vd ≠ .mm14 ∧ vd ≠ .mm15) (hne15 : ra0 ≠ .mm15) (hrb14 : rb0 ≠ .mm14) :
    let sa := if ra0 == vd then
      [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm14)) (.avx (.zmm vd)))] else []
    let ra := if ra0 == vd then .mm14 else ra0
    let sb := if rb0 == vd then
      [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm15)) (.avx (.zmm vd)))] else []
    let rb := if rb0 == vd then .mm15 else rb0
    ra ≠ vd ∧ rb ≠ vd ∧
    @Program.wp _ (emitClean (sa ++ sb))
      (fun s4 => s4.dmem = s2.dmem ∧ s4.status = s2.status ∧
        (∀ g, s4.regs.get64 g = s2.regs.get64 g) ∧
        (∀ vr, vr ∉ x64VecScratch → s4.zmms.get512 vr = s2.zmms.get512 vr) ∧
        s4.zmms.get512 ra = s2.zmms.get512 ra0 ∧ s4.zmms.get512 rb = s2.zmms.get512 rb0)
      (fun _ _ => False) s2 := by
  dsimp only
  have ⟨hraNe, hwa⟩ := saveIfEq_wp .mm14 ra0 vd s2 hneVd.1.symm
  have hra15 : (if ra0 == vd then .mm14 else ra0) ≠ .mm15 := by
    by_cases h : ra0 = vd
    · simp only [h, regMm_beq_self, ↓reduceIte]; decide
    · simp only [regMm_beq_false h, Bool.false_eq_true, ↓reduceIte]; exact hne15
  have hrbNe := (saveIfEq_wp .mm15 rb0 vd s2 hneVd.2.symm).1
  refine ⟨hraNe, hrbNe, ?_⟩
  rw [emitClean_append]
  refine Program.wp.append hwa ?_
  rintro s3 ⟨hd3, hs3, hg3, hv3, hra3⟩
  refine Program.wp.mono (saveIfEq_wp .mm15 rb0 vd s3 hneVd.2.symm).2 ?_
  rintro s4 ⟨hd4, hs4, hg4, hv4, hrb4⟩
  refine ⟨hd4.trans hd3, hs4.trans hs3, fun g => (hg4 g).trans (hg3 g),
    fun vr hvr => by have hv := ne_of_not_mem_x64VecScratch hvr; rw [hv4 vr hv.2, hv3 vr hv.1],
    by rw [hv4 _ hra15, hra3], by rw [hrb4, hv3 rb0 hrb14]⟩

/-! ## 3. EVEX-512 `v8f64` Arithmetic (`vaddpd`/`vsubpd`/`vmulpd`/`vfmadd231pd`) & `fabs`/`fneg` -/

public theorem x64EmitV8F64Bin_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64}
    {P : Tup Val [Ty.vec 3 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (mk : RegMm → RegMm → RegMm → Instr)
    (sem : BitVec 64 → BitVec 64 → BitVec 64)
    (hstep : ∀ d s1 s2 st, Directive.FallsTo (.instr (mk d s1 s2)) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
        (BitVec.packedBinOp (simdW := .W512) .W64 sem (st.zmms.get512 s1) (st.zmms.get512 s2))) }))
    (hbridge : P ((((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)),
                   ((sem a4 b4, sem a5 b5), (sem a6 b6, sem a7 b7))), ()))
    (hc : x64EmitV8F64BinIns vd pa pb mk = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64, Ty.vec 3 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64, Ty.vec 3 f64])
      (pa, pb, ()) ((((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))),
                    (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7))), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV8F64BinIns] at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra⟩; rcases prb with ⟨lb, rb⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have ⟨_, _, hpair⟩ := x64StageV8F64Pair_wp hla hlb
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr))
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hha hhb
  apply vecFallsTo_of_wp
  rw [emitClean_append]
  refine Program.wp.append hpair ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
  simp only [emitClean_cons, emitClean_nil]
  refine Program.wp.mono (Directive.FallsTo.wp (hstep vd ra rb s2)) ?_
  rintro s' rfl
  refine ⟨⟨⟨((((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)),
              ((sem a4 b4, sem a5 b5), (sem a6 b6, sem a7 b7))), ()),
    hbridge, .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd2⟩,
    vecFrame_upd (fun r hr => hg2 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have ⟨hvd, hns⟩ := not_mem_vecClob_scr hvr
        dsimp only; rw [RegZmms.get512_set_zmm_of_ne _ hvd.symm, hv2 vr hns])
      (Or.inr hs2)⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hra2, hrb2]
  exact packedBinOp64_v8f64 sem a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7

private theorem fma_finish_wp [Host] {vd ra rb : RegMm} {s st : MachineData}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64}
    {P : Tup Val [Ty.vec 3 f64] → Prop}
    (hP' : P ((((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
                (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)),
               ((sseFma231_64 c4 a4 b4, sseFma231_64 c5 a5 b5),
                (sseFma231_64 c6 a6 b6, sseFma231_64 c7 a7 b7))), ()))
    (hd : st.dmem = s.dmem) (hs : st.status = s.status)
    (hg : ∀ r, r ≠ .r10 → st.regs.get64 r = s.regs.get64 r)
    (hv : ∀ vr, vr ∉ [vd] ++ x64VecScratch → st.zmms.get512 vr = s.zmms.get512 vr)
    (hvd : st.zmms.get512 vd = toBits (Ty.vec 3 f64) (((c0, c1), (c2, c3)), ((c4, c5), (c6, c7))))
    (hra : st.zmms.get512 ra = toBits (Ty.vec 3 f64) (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))))
    (hrb : st.zmms.get512 rb = toBits (Ty.vec 3 f64) (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7)))) :
    @Program.wp _ [x64Avx .w512 (.vfmadd231pd (.zmm vd) (.zmm ra) (.avx (.zmm rb)))]
      (fun s' => ((∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) ∧
        x64Mach.Frame x64CondReads s s' ([] ++ x64Scratch) ([vd] ++ x64VecScratch) maskNone)
      (fun _ _ => False) st := by
  refine Program.wp.mono (Directive.FallsTo.wp (vfmadd231pd_512_fallsTo vd ra rb st)) ?_
  rintro s' rfl
  refine ⟨⟨⟨_, hP', .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd⟩,
    vecFrame_upd (fun r hr => hg r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        dsimp only
        rw [RegZmms.get512_set_zmm_of_ne _ (not_mem_vecClob hvr).1.symm, hv vr hvr])
      (Or.inr hs)⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hvd, hra, hrb]
  exact packedTerOp64_v8f64 sseFma231_64
    c0 c1 c2 c3 c4 c5 c6 c7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7

public theorem x64EmitV8F64Fma_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb pc : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {c : List Instr} {clob : FlagMask}
    {va vb vc : Val (Ty.vec 3 f64)} {P : Tup Val [Ty.vec 3 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitV8F64FmaIns vd pa pb pc = some (c, clob))
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64]) (pa, pb, pc, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64])
      (pa, pb, pc, ()) (va, vb, vc, ()))
    (hwp : (OpCode.ffma (Ty.vec 3 f64)).wp (va, vb, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV8F64FmaIns] at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra0⟩; rcases prb with ⟨lb, rb0⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _ | ⟨hhc, _⟩⟩⟩
  have hneVd := ne_of_not_mem_x64VecScratch hdV
  have ⟨hne15, hrb14, hstageAB⟩ := x64StageV8F64Pair_wp hla hlb
    (fun vr hr => hpaV vr (pargVecs_sub_3_1 pa pb pc vr hr))
    (fun vr hr => hpaV vr (pargVecs_sub_3_2 pa pb pc vr hr)) hha hhb
  rcases va with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases vb with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  rcases vc with ⟨⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩, ⟨⟨c4, c5⟩, ⟨c6, c7⟩⟩⟩
  have hP' : P ((((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
                  (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)),
                 ((sseFma231_64 c4 a4 b4, sseFma231_64 c5 a5 b5),
                  (sseFma231_64 c6 a6 b6, sseFma231_64 c7 a7 b7))), ()) := by
    dsimp only [OpCode.wp, liftFloatRel3, Fmt.format] at hwp
    exact sseFma231_64_wp a7 b7 c7 _ (sseFma231_64_wp a6 b6 c6 _ (sseFma231_64_wp a5 b5 c5 _
      (sseFma231_64_wp a4 b4 c4 _ (sseFma231_64_wp a3 b3 c3 _ (sseFma231_64_wp a2 b2 c2 _
        (sseFma231_64_wp a1 b1 c1 _ (sseFma231_64_wp a0 b0 c0 _ hwp)))))))
  have hfst : ∀ {α β : Type} (b : Bool) (x y : α × β),
      (if b then x else y).1 = if b then x.1 else y.1 := fun b _ _ => by cases b <;> rfl
  have hsnd : ∀ {α β : Type} (b : Bool) (x y : α × β),
      (if b then x else y).2 = if b then x.2 else y.2 := fun b _ _ => by cases b <;> rfl
  cases pc with
  | gpr _ => cases hc
  | vec vc =>
    by_cases hcv : vc = vd
    · rw [hcv] at hc hhc
      simp only [regMm_beq_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp; rw [emitClean_append]
      refine Program.wp.append hstageAB ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
      simp only [emitClean_cons, emitClean_nil]
      refine fma_finish_wp hP' hd2 hs2 hg2 (fun vr hvr => hv2 vr (not_mem_vecClob_scr hvr).2)
        ?_ hra2 hrb2
      rw [hv2 vd hdV]; have h2 : (s.zmms.get512 vd).setWidth 512 = _ := hhc.2
      rwa [BitVec.setWidth_eq] at h2
    · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      have hvcNotScr : vc ∉ x64VecScratch :=
        hpaV vc (pargVecs_sub_3_3 pa pb (.vec vc) vc (by simp [pargVecs]))
      apply vecFallsTo_of_wp
      simp only [hfst, hsnd]
      rw [List.append_assoc (la ++ lb), List.append_assoc (la ++ lb), emitClean_append]
      refine Program.wp.append hstageAB ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
      obtain ⟨hraNe, hrbNe, hsw⟩ := savePair_wp (s2 := s2) hneVd hne15 hrb14
      rw [emitClean_append]
      refine Program.wp.append hsw ?_
      rintro s4 ⟨hd4, hs4, hg4, hv4, hra4, hrb4⟩
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (vmovdqu32_512_reg_fallsTo vd vc s4)) ?_
      rintro s5 rfl
      refine fma_finish_wp hP' (hd4.trans hd2) (hs4.trans hs2)
        (fun r hr => (hg4 r).trans (hg2 r hr))
        (fun vr hvr => by
          have ⟨hvd, hns⟩ := not_mem_vecClob_scr hvr
          dsimp only; rw [RegZmms.get512_set_zmm_of_ne _ hvd.symm, hv4 vr hns, hv2 vr hns])
        ?_ (by rw [RegZmms.get512_set_zmm_of_ne _ hraNe.symm, hra4, hra2])
        (by rw [RegZmms.get512_set_zmm_of_ne _ hrbNe.symm, hrb4, hrb2])
      rw [RegZmms.get512_set_zmm_same, hv4 vc hvcNotScr, hv2 vc hvcNotScr]
      have h2 : (s.zmms.get512 vc).setWidth 512 = _ := hhc.2
      rwa [BitVec.setWidth_eq] at h2
  | imm cc =>
    peel1 hc => lc hlc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
    rcases hhc with rfl
    apply vecFallsTo_of_wp
    simp only [hfst, hsnd]
    rw [List.append_assoc (la ++ lb), List.append_assoc (la ++ lb), List.append_assoc (la ++ lb),
      emitClean_append]
    refine Program.wp.append hstageAB ?_
    rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
    obtain ⟨hraNe, hrbNe, hsw⟩ := savePair_wp (s2 := s2) hneVd hne15 hrb14
    rw [List.append_assoc (_ ++ _), emitClean_append]
    refine Program.wp.append hsw ?_
    rintro s4 ⟨hd4, hs4, hg4, hv4, hra4, hrb4⟩
    rw [emitClean_append]
    refine Program.wp.append (x64VmoviWith_w512_only_vd hlc s4) ?_
    rintro s5 ⟨hd5, hs5, hg5, hv5, hvd5⟩
    simp only [emitClean_cons, emitClean_nil]
    refine fma_finish_wp hP' (hd5.trans (hd4.trans hd2)) (hs5.trans (hs4.trans hs2))
      (fun r hr => (hg5 r hr).trans ((hg4 r).trans (hg2 r hr)))
      (fun vr hvr => by
        have ⟨hvd, hns⟩ := not_mem_vecClob_scr hvr
        rw [hv5 vr hvd, hv4 vr hns, hv2 vr hns])
      (by rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hvd5
          exact hvd5.trans (BitVec.setWidth_eq _))
      (by rw [hv5 _ hraNe, hra4, hra2]) (by rw [hv5 _ hrbNe, hrb4, hrb2])

private theorem bitUnary_finish_wp [Host] {vd ra : RegMm} {s s1 : MachineData}
    {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64} {P : Tup Val [Ty.vec 3 f64] → Prop}
    (shiftIns bitIns : Instr) (mask : BitVec 64)
    (bop512 : BitVec 512 → BitVec 512 → BitVec 512)
    (bop64 : BitVec 64 → BitVec 64 → BitVec 64)
    (hdist : ∀ (g h : Nat → BitVec 64),
      bop512 (LeanQbe.T.bvOfLanes 512 64 g) (LeanQbe.T.bvOfLanes 512 64 h) =
        LeanQbe.T.bvOfLanes 512 64 (fun j => bop64 (g j) (h j)))
    (hstep2 : Directive.FallsTo (.instr shiftIns)
      { s1 with zmms := s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512) }
      (fun s3 => s3 = { s1 with zmms := ((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set
        (.zmm .mm15) (x64Splat512 mask)) }))
    (hstep3 : Directive.FallsTo (.instr bitIns)
      { s1 with zmms := ((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set
        (.zmm .mm15) (x64Splat512 mask)) }
      (fun s' => s' = { s1 with zmms := (((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set
        (.zmm .mm15) (x64Splat512 mask)).set (.zmm vd)
        (bop512 (s1.zmms.get512 ra) (x64Splat512 mask))) }))
    (hP' : P ((((bop64 a0 mask, bop64 a1 mask), (bop64 a2 mask, bop64 a3 mask)),
               ((bop64 a4 mask, bop64 a5 mask), (bop64 a6 mask, bop64 a7 mask))), ()))
    (hd1 : s1.dmem = s.dmem) (hs1 : s1.status = s.status)
    (hg1 : ∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r)
    (hv1 : ∀ vr, vr ≠ .mm14 → s1.zmms.get512 vr = s.zmms.get512 vr)
    (hra1 : s1.zmms.get512 ra =
      toBits (Ty.vec 3 f64) (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7)))) :
    @Program.wp _ [.instr shiftIns, .instr bitIns]
      (fun s' => ((∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) ∧
        x64Mach.Frame x64CondReads s s' ([] ++ x64Scratch) ([vd] ++ x64VecScratch) maskNone)
      (fun _ _ => False) { s1 with zmms := s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512) } := by
  refine Program.wp.cons (Directive.FallsTo.wp hstep2) ?_
  rintro s3 rfl
  refine Program.wp.mono (Directive.FallsTo.wp hstep3) ?_
  rintro s' rfl
  refine ⟨⟨⟨_, hP', .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd1⟩,
    vecFrame_upd (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        have ⟨hvd, h14, h15⟩ := not_mem_vecClob hvr
        dsimp only
        rw [RegZmms.get512_set_zmm_of_ne _ hvd.symm, RegZmms.get512_set_zmm_of_ne _ h15.symm,
          RegZmms.get512_set_zmm_of_ne _ h15.symm, hv1 vr h14])
      (Or.inr hs1)⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hra1, x64Splat512_eq_toBits,
    toBits_v8f64_eq_ofLanes, toBits_v8f64_eq_ofLanes, toBits_v8f64_eq_ofLanes, hdist]
  exact ofLanes64_eq_of_lt (k := 8) (fin8_cases rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem ofLanes64_bitop (bop512 : BitVec 512 → BitVec 512 → BitVec 512)
    (bop64 : BitVec 64 → BitVec 64 → BitVec 64) (op : Bool → Bool → Bool)
    (h512 : ∀ (x y : BitVec 512) (i : Nat), i < 512 →
      (bop512 x y).getLsbD i = op (x.getLsbD i) (y.getLsbD i))
    (h64 : ∀ (x y : BitVec 64) (i : Nat), i < 64 →
      (bop64 x y).getLsbD i = op (x.getLsbD i) (y.getLsbD i))
    (g h : Nat → BitVec 64) :
    bop512 (LeanQbe.T.bvOfLanes 512 64 g) (LeanQbe.T.bvOfLanes 512 64 h) =
      LeanQbe.T.bvOfLanes 512 64 (fun j => bop64 (g j) (h j)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [h512 _ _ i hi, getLsbD_bvOfLanes_64_512 (k := 8) _ i hi,
    getLsbD_bvOfLanes_64_512 (k := 8) _ i hi,
    getLsbD_bvOfLanes_64_512 (k := 8) _ i hi, h64 _ _ _ (Nat.mod_lt i (by decide))]

private theorem vbitBin_512_fallsTo [Host] (isAnd : Bool) (d s1 s2 : RegMm) (st : MachineData) :
    Directive.FallsTo (x64Avx .w512 (cond isAnd (.vpandq (.zmm d) (.zmm s1) (.avx (.zmm s2)))
        (.vpxorq (.zmm d) (.zmm s1) (.avx (.zmm s2))))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
        (cond isAnd (st.zmms.get512 s1 &&& st.zmms.get512 s2)
          (st.zmms.get512 s1 ^^^ st.zmms.get512 s2))) }) := by
  cases isAnd <;> (
    intro _ p next jmp Q hk; simp only [t_step_simp]
    dsimp only [cond, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
    rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq]; exact hk _ rfl)

public theorem x64EmitV8F64BitUnary_spec {h : Host} {k : Nat} {vd : RegMm} (isAbs : Bool)
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {c : List Instr} {clob : FlagMask}
    {va : Val (Ty.vec 3 f64)} {P : Tup Val [Ty.vec 3 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitV8F64BitUnaryIns vd pa isAbs = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64]) (pa, ()) (va, ()))
    (hwp : (if isAbs then (OpCode.fabs (Ty.vec 3 f64)).wp (va, ()) P
            else (OpCode.fneg (Ty.vec 3 f64)).wp (va, ()) P)) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV8F64BitUnaryIns] at hc
  peel1 hc => pra hla; rcases pra with ⟨la, ra⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _⟩
  have ⟨hra, hwa⟩ := x64StageV8F64_wp .mm14 hla
    (fun vr hr => hpaV vr
      (by cases pa <;> simp [tupArgVecs, tupFlatMap, pargVecs] at hr ⊢ <;> exact hr)) hha
  have hne15 : ra ≠ .mm15 :=
    hra.elim (fun h => (ne_of_not_mem_x64VecScratch h).2) (fun h => h ▸ by decide)
  rcases va with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  apply vecFallsTo_of_wp; simp only [emitClean_append, emitClean_cons, emitClean_nil]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hstep1 : Directive.FallsTo
      (x64Avx .w512 (.vpternlog .W32 (.avx (.zmm .mm15)) (.avx (.zmm .mm15))
        (.avx (.zmm .mm15)) (.int64 0xFF))) s1
      (fun s2 => s2 = { s1 with zmms := (s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)) }) := by
    intro _ p next jmp Q hk; simp only [t_step_simp]
    dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg,
      ConstExpr.interp!]
    rw [show ((Int64.toBitVec 0xFF).take 8) = 0xFF#8 by decide, ternaryLogic_all1]; exact hk _ rfl
  refine Program.wp.cons (Directive.FallsTo.wp hstep1) ?_
  rintro s2 rfl
  cases isAbs
  · simp only [Bool.false_eq_true, ↓reduceIte] at hwp ⊢
    refine bitUnary_finish_wp _ _ 0x8000000000000000#64 (· ^^^ ·) (· ^^^ ·)
      (ofLanes64_bitop (· ^^^ ·) (· ^^^ ·) xor
        (fun _ _ _ _ => BitVec.getLsbD_xor) (fun _ _ _ _ => BitVec.getLsbD_xor))
      ?_ ?_ ?_ hd1 hs1 hg1 hv1 hra1
    · intro _ p next jmp Q hk; simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp,
        MachineData.setAvx, MachineData.setAvxReg, Width.toLaneWidth, Width.bits]
      rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq]
      have hmap : BitVec.mapLanes (simdW := .W512) .W64 (fun x =>
          if (((ConstExpr.int64 63).interp! p).toBitVec.take 8).toNat < 64 then
            x <<< (((ConstExpr.int64 63).interp! p).toBitVec.take 8).toNat else 0#64)
          (BitVec.allOnes 512) = x64Splat512 0x8000000000000000#64 := mapLanes64_allOnes_shl63_512
      erw [hmap]; exact hk _ rfl
    · intro _ p next jmp Q hk
      refine vbitBin_512_fallsTo false vd ra .mm15 _ p next jmp Q fun s' hs' => hk s' ?_
      rw [hs', RegZmms.get512_set_zmm_of_ne _ hne15.symm,
        RegZmms.get512_set_zmm_of_ne _ hne15.symm, RegZmms.get512_set_zmm_same]; rfl
    · dsimp only [OpCode.wp, liftFloatUnary, Fmt.width] at hwp
      simpa only [show (1#64 <<< (64 - 1)) = 0x8000000000000000#64 by decide] using hwp
  · simp only [↓reduceIte] at hwp ⊢
    refine bitUnary_finish_wp _ _ 0x7FFFFFFFFFFFFFFF#64 (· &&& ·) (· &&& ·)
      (ofLanes64_bitop (· &&& ·) (· &&& ·) and
        (fun _ _ _ _ => BitVec.getLsbD_and) (fun _ _ _ _ => BitVec.getLsbD_and))
      ?_ ?_ ?_ hd1 hs1 hg1 hv1 hra1
    · intro _ p next jmp Q hk; simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp,
        MachineData.setAvx, MachineData.setAvxReg, Width.toLaneWidth, Width.bits]
      rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq]
      have hmap : BitVec.mapLanes (simdW := .W512) .W64 (fun x =>
          if (((ConstExpr.int64 1).interp! p).toBitVec.take 8).toNat < 64 then
            x >>> (((ConstExpr.int64 1).interp! p).toBitVec.take 8).toNat else 0#64)
          (BitVec.allOnes 512) = x64Splat512 0x7FFFFFFFFFFFFFFF#64 := mapLanes64_allOnes_shr1_512
      erw [hmap]; exact hk _ rfl
    · intro _ p next jmp Q hk
      refine vbitBin_512_fallsTo true vd ra .mm15 _ p next jmp Q fun s' hs' => hk s' ?_
      rw [hs', RegZmms.get512_set_zmm_of_ne _ hne15.symm,
        RegZmms.get512_set_zmm_of_ne _ hne15.symm, RegZmms.get512_set_zmm_same]; rfl
    · dsimp only [OpCode.wp, liftFloatUnary, Fmt.width] at hwp
      simpa only [show ~~~(1#64 <<< (64 - 1)) = 0x7FFFFFFFFFFFFFFF#64 by decide] using hwp

/-! ## 4. Full `f64` / `v2f64` / `v4f64` / `v8f64` Bitwise `.and` / `.xor` -/

public theorem x64EmitF64VecBitBin512_spec {h : Host} {k : Nat} {t : Ty} (isAnd : Bool)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {c : List Instr} {clob : FlagMask}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64VecBitBinIns isAnd pas dsts = some (c, clob))
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (if isAnd then (OpCode.and t).wp vs P else (OpCode.xor t).wp vs P)) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) (tupDstGprs dsts ++ x64Scratch)
      (tupDstVecs dsts ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  by_cases ht3 : t = Ty.vec 3 f64
  · subst ht3
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
    rcases vs with ⟨⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩,
                    ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩, ⟨⟩⟩
    cases d with
    | gpr _ => dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc; cases hc
    | vec vd =>
      dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc
      cases isAnd
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc hwp
        refine x64EmitV8F64Bin_spec
          (fun d s1 s2 => x64AvxI .w512 (.vpxorq (.zmm d) (.zmm s1) (.avx (.zmm s2))))
          (· ^^^ ·) (fun d s1 s2 st _ p next jmp Q hk =>
            vbitBin_512_fallsTo false d s1 s2 st p next jmp Q fun s' hs' => hk s' (by
              rw [hs', packedBinOp64_bitop_eq (· ^^^ ·) (· ^^^ ·) xor
                (fun _ _ _ _ => BitVec.getLsbD_xor) (fun _ _ _ _ => BitVec.getLsbD_xor)]; rfl))
          hwp hc hpaV hhold
      · simp only [↓reduceIte] at hc hwp
        refine x64EmitV8F64Bin_spec
          (fun d s1 s2 => x64AvxI .w512 (.vpandq (.zmm d) (.zmm s1) (.avx (.zmm s2))))
          (· &&& ·) (fun d s1 s2 st _ p next jmp Q hk =>
            vbitBin_512_fallsTo true d s1 s2 st p next jmp Q fun s' hs' => hk s' (by
              rw [hs', packedBinOp64_bitop_eq (· &&& ·) (· &&& ·) and
                (fun _ _ _ _ => BitVec.getLsbD_and) (fun _ _ _ _ => BitVec.getLsbD_and)]; rfl))
          hwp hc hpaV hhold
  · exact x64EmitF64VecBitBin_spec isAnd hc hdV hpaV hhold hwp ht3

/-! ## 5. EVEX-512 `mkpair` / `unpair` Bridges (`v4f64 × v4f64 ↔ v8f64`) -/

public theorem x64EmitMkpairV4F64_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {c : List Instr} {clob : FlagMask}
    {va vb : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 3 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitMkpairIns (a := Ty.vec 2 f64) (b := Ty.vec 2 f64)
      (pa, pb, ()) (.vec vd, ()) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64, Ty.vec 2 f64])
      (pa, pb, ()) (va, vb, ()))
    (hwp : P ((va, vb), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64])
        (.vec vd, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  change Option.bind (x64StageV4F64Ins .mm14 pa) (fun (la, ra) =>
    Option.bind (x64StageV4F64Ins .mm15 pb) (fun (lb, rb) =>
      some (la ++ lb ++
        [x64AvxI .w512 (.vinsertf64x4 (.zmm vd) (.zmm ra) (.avx (.ymm rb)) (.int64 1))],
        maskNone))) = some (c, clob) at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra⟩; rcases prb with ⟨lb, rb⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have ⟨hra, hwa⟩ := x64StageV4F64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hhb1 : x64Mach.PArgHolds s1 (Ty.vec 2 f64) pb vb := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr (by simp [pargVecs])))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := x64StageV4F64_wp .mm15 hlb
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
  refine Program.wp.append hwb ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
  refine Program.wp.mono (Directive.FallsTo.wp (vinsertf64x4_1_fallsTo vd ra rb s2)) ?_
  rintro s' rfl
  have hne15 : ra ≠ .mm15 :=
    hra.elim (fun h => (ne_of_not_mem_x64VecScratch h).2) (fun h => h ▸ by decide)
  refine ⟨⟨⟨((va, vb), ()), hwp, .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd2.trans hd1⟩,
    vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
        (hg1 r (ne_of_not_mem_x64Scratch hr).1))
      (fun vr hvr => by
        have ⟨hvd, h14, h15⟩ := not_mem_vecClob hvr
        dsimp only; rw [RegZmms.get512_set_zmm_of_ne _ hvd.symm, hv2 vr h15, hv1 vr h14])
      (Or.inr (hs2.trans hs1))⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hv2 ra hne15, hra1, hrb2]
  exact (toBits_vec_eq_append (k := 2) va vb).symm

public theorem x64EmitUnpairV4F64_spec {h : Host} {k : Nat} {v0 v1 : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {c : List Instr} {clob : FlagMask}
    {va0 va1 : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 2 f64, Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitUnpairIns (a := Ty.vec 2 f64) (b := Ty.vec 2 f64)
      (pa, ()) (.vec v0, .vec v1, ()) = some (c, clob))
    (hdV : ∀ vr ∈ [v0, v1], vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64]) (pa, ()) ((va0, va1), ()))
    (hwp : P (va0, va1, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([v0, v1] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64, Ty.vec 2 f64])
        (.vec v0, .vec v1, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitUnpairIns, f64VecShape?] at hc
  by_cases h01 : v0 = v1
  · subst h01; simp [regMm_beq_self] at hc
  · simp only [regMm_beq_false h01, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hhold with _ | ⟨hha, _⟩
    have hv0 := ne_of_not_mem_x64VecScratch (hdV v0 (by simp))
    cases pa with
    | gpr _ => cases hc
    | vec vs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      have hvs := ne_of_not_mem_x64VecScratch (hpaV vs (by simp [tupArgVecs]))
      apply vecFallsTo_of_wp
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (vextractf64x4_1_fallsTo .mm14 vs s)) ?_
      rintro s1 rfl
      refine Program.wp.cons (Directive.FallsTo.wp (vmovups256_reg_fallsTo v0 vs _)) ?_
      rintro s2 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (vmovups256_reg_fallsTo v1 .mm14 _)) ?_
      rintro s' rfl
      have h512 : s.zmms.get512 vs = toBits (Ty.vec 3 f64) (va0, va1) := by
        have h2 : (s.zmms.get512 vs).setWidth 512 = toBits (Ty.vec 3 f64) (va0, va1) := hha.2
        rwa [BitVec.setWidth_eq] at h2
      have hlo : (s.zmms.get512 vs).setWidth 256 = toBits (Ty.vec 2 f64) va0 := by
        rw [h512, toBits_vec_eq_append (k := 2), setWidth_append_lo]
      have hhi : (s.zmms.get512 vs).extractLsb' 256 256 = toBits (Ty.vec 2 f64) va1 := by
        rw [h512, toBits_vec_eq_append (k := 2), extractLsb'_append_hi]
      refine ⟨⟨⟨(va0, va1, ()), hwp, .cons (vecHolds_v4f64_of_setWidth ?_)
        (.cons (vecHolds_v4f64_of_setWidth ?_) .nil)⟩, rfl⟩,
        vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.2.1),
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1),
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.2.2.1)]) (Or.inr rfl)⟩
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm h01), RegZmms.get512_set_ymm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
          RegZmms.get512_set_ymm_of_ne _ hvs.1.symm, hlo]
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_ymm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
          RegZmms.get512_set_ymm_of_ne _ hv0.1, RegZmms.get512_set_ymm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq, hhi]
    | imm ca =>
      peel1 hc => l0 hl0; peel1 hc => l1 hl1
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      rcases hha with rfl
      apply vecFallsTo_of_wp; rw [emitClean_append]
      refine Program.wp.append (x64VmoviWith_w256_only_vd hl0 s) ?_
      rintro s1 ⟨hd1, hs1, hg1, hv1', h0⟩
      refine Program.wp.mono (x64VmoviWith_w256_only_vd hl1 s1) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2', h1⟩
      refine ⟨⟨⟨(va0, va1, ()), hwp, .cons (vecHolds_v4f64_of_setWidth ?_)
        (.cons (vecHolds_v4f64_of_setWidth ?_) .nil)⟩, hd2.trans hd1⟩,
        vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
            (hg1 r (ne_of_not_mem_x64Scratch hr).1))
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hvr
            rw [hv2' vr hvr.2.1, hv1' vr hvr.1]) (Or.inr (hs2.trans hs1))⟩
      · dsimp only [x64Mach]
        rw [hv2' v0 h01, h0, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512)]
        exact BitVec.setWidth_eq (toBits (Ty.vec 2 f64) va0)
      · dsimp only [x64Mach]
        rw [h1, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512)]
        exact BitVec.setWidth_eq (toBits (Ty.vec 2 f64) va1)

end LeanQbe.T.Amd64
