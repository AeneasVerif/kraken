/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium Principal Logarithm (`CaTransLog`)

Proves FrameCalc weakest-precondition soundness for the final 2 Calcium functions:
- `ca_log_add_pos_int_wp` (Fn 49): exact prime-factorization log accumulator
- `ca_log_wp` (Fn 50): exact principal logarithm with rational prime splitting, `±i`,
  certified `log(exp(y)) = y + 2πik` reduction via `arb_get_unique_fmpz`, and fallback.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Math & Separation-Logic Mini-Kit -/

private theorem bigInt_denotes_pow_le_lt_tl {st : PoolState} {h : BitVec 64} {z : Int} {k : Nat}
    (hd : BigInt.Denotes st h z) (hpow : 2 ^ k ≤ z.natAbs) : k < 2 ^ 35 := by
  rcases hd with ⟨hInl, _⟩ | ⟨_, _, _, _, _, hnLt, _, _, hLimbs, _⟩
  · unfold isInlineInt at hInl
    have h63 : 2 ^ k < 2 ^ 63 := by omega
    have hk63 : k < 63 := Nat.lt_of_not_ge fun hge => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge; omega
    omega
  · rw [← hLimbs] at hpow
    have h1 : limbsVal ((st.limbs.drop ((h >>> 1).toNat - 1 + 1)).take (biLimbs z)) <
        2 ^ (64 * biLimbs z) :=
      LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.limbsVal_take_lt_pow _ _
    have hkLt : k < 64 * biLimbs z := Nat.lt_of_not_ge fun hge => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge; omega
    unfold biMaxLimbs at hnLt; omega

private theorem cmpInt64_gt_zero_iff_tl {a b : Int} :
    0 < (cmpInt64 a b).toInt ↔ b < a := by
  unfold cmpInt64; split
  · have : (-1#64 : BitVec 64).toInt = -1 := by decide
    rw [this]; omega
  · split
    · have : (1#64 : BitVec 64).toInt = 1 := by decide
      rw [this]; omega
    · have : (0#64 : BitVec 64).toInt = 0 := by decide
      rw [this]; omega

private theorem cLog_ne_zero_of_one_lt (hT : CaTransLaws) {x : Rat} (hx : 1 < x) :
    cLog (CReal.ofRat x) ≠ 0 := by
  intro h0
  have h1 := congrArg cExp h0
  have hx0 : (0 : CReal) < CReal.ofRat x := (cReal_ofRat_lt_iff 0 x).mpr (by grind)
  rw [hT.cExp_cLog _ hx0, hT.cExp_zero, ← CReal.ofRat_one] at h1
  have hEq := (CReal.ofRat_inj (p := x) (q := 1)).mp h1
  grind

theorem cmpInt64_eq_zero_iff_tl {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64; split
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · split
    · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem bigInt_denotes_eq_one_iff_zero {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq
    rcases hd with ⟨hInl, hEq⟩ | ⟨_, _, hEv, _⟩
    · have h1 := congrArg BitVec.toInt hEq
      have h2 : (1#64 : BitVec 64).toInt = 1 := by decide
      rw [h2] at h1; unfold encodeInline at h1; unfold isInlineInt at hInl
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
    · exact absurd hEv (by decide)
  · intro hz; subst hz
    rcases hd with ⟨_, hEq⟩ | ⟨hInl, _⟩
    · exact hEq
    · exact absurd (by unfold isInlineInt; omega : isInlineInt 0) hInl

theorem bigInt_denotes_eq_three_iff_one {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 3#64 ↔ z = 1 := by
  constructor
  · intro heq; subst heq
    rcases hd with ⟨hInl, hEq⟩ | ⟨_, _, hEv, _⟩
    · have h1 := congrArg BitVec.toInt hEq
      have h3 : (3#64 : BitVec 64).toInt = 3 := by decide
      rw [h3] at h1; unfold encodeInline at h1; unfold isInlineInt at hInl
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at h1; omega
    · exact absurd hEv (by decide)
  · intro hz; subst hz
    rcases hd with ⟨_, hEq⟩ | ⟨hInl, _⟩
    · exact hEq
    · exact absurd (by unfold isInlineInt; omega : isInlineInt 1) hInl

theorem bigInt_denotes_one_tl (st : PoolState) : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; omega, by decide⟩

private theorem int_one_le_pow {p : Int} (hp : 1 ≤ p) : ∀ k : Nat, 1 ≤ p ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    have ih := int_one_le_pow hp k
    have : 1 * 1 ≤ p ^ k * p := Int.mul_le_mul ih hp (by omega) (by omega)
    omega

private theorem int_pow_nonneg {p : Int} (hp : 0 ≤ p) : ∀ k : Nat, 0 ≤ p ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg hp k) hp

private theorem int_pow_le_pow_left {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul (int_pow_le_pow_left ha hab k) hab ha (int_pow_nonneg (by omega) k)

private theorem rat_mul_den_eq_num (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have hdnz : (q.den : Rat) ≠ 0 := by
    intro h; have hp : 0 < q.den := q.den_pos
    have : ((q.den : Nat) : Rat) = ((0 : Nat) : Rat) := h
    have := Rat.natCast_inj.mp this; omega
  have h2 : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  rw [h2]; grind

private theorem cLog_one_tl (hT : CaTransLaws) : cLog (CReal.ofRat 1) = 0 := by
  have h1 : (0 : CReal) < CReal.ofRat 1 := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
  have hm := hT.cLog_mul_pos h1 h1
  rw [← CReal.ofRat_mul, show (1 : Rat) * 1 = 1 by grind] at hm
  grind

private theorem cLog_ofRat_pos_mul (hT : CaTransLaws) {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    cLog (CReal.ofRat ((a * b : Int) : Rat)) =
      cLog (CReal.ofRat (a : Rat)) + cLog (CReal.ofRat (b : Rat)) := by
  have ha0 : (0 : CReal) < CReal.ofRat (a : Rat) :=
    (cReal_ofRat_lt_iff 0 (a : Rat)).mpr (by
      have : ((0 : Int) : Rat) < (a : Rat) := Rat.intCast_lt_intCast.mpr (by omega)
      simpa using this)
  have hb0 : (0 : CReal) < CReal.ofRat (b : Rat) :=
    (cReal_ofRat_lt_iff 0 (b : Rat)).mpr (by
      have : ((0 : Int) : Rat) < (b : Rat) := Rat.intCast_lt_intCast.mpr (by omega)
      simpa using this)
  have hcast : ((a * b : Int) : Rat) = (a : Rat) * (b : Rat) := Rat.intCast_mul a b
  rw [hcast, CReal.ofRat_mul, hT.cLog_mul_pos ha0 hb0]

private theorem cLog_ofRat_pos_pow (hT : CaTransLaws) {p : Int} (hp : 1 ≤ p) :
    ∀ k : Nat, cLog (CReal.ofRat ((p ^ k : Int) : Rat)) =
      CReal.ofRat (k : Rat) * cLog (CReal.ofRat (p : Rat))
  | 0 => by
    have h1 : ((p ^ (0 : Nat) : Int) : Rat) = 1 := by simp
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h1, h0, cLog_one_tl hT, CReal.ofRat_zero, CReal.zero_mul]
  | k + 1 => by
    have hpk : 1 ≤ p ^ k := int_one_le_pow hp k
    have hmul : p ^ (k + 1) = p ^ k * p := Int.pow_succ p k
    rw [hmul, cLog_ofRat_pos_mul hT hpk hp, cLog_ofRat_pos_pow hT hp k]
    have hkn : (((k + 1 : Nat) : Rat)) = (k : Rat) + 1 := Rat.natCast_add k 1
    rw [hkn, CReal.ofRat_add, CReal.ofRat_one]; grind

theorem cLog_rat_pos_eq (hT : CaTransLaws) {q : Rat} (hq : 0 < q) :
    caComplexLog (CReal.ofRat q, 0) =
      (cLog (CReal.ofRat (q.num : Rat)) - cLog (CReal.ofRat (q.den : Rat)), 0) := by
  have hq0 : (0 : CReal) < CReal.ofRat q := (cReal_ofRat_lt_iff 0 q).mpr hq
  rw [hT.caComplexLog_real_pos hq0]
  have hdPos : (0 : Rat) < (q.den : Rat) := by
    have : ((0 : Nat) : Rat) < (q.den : Rat) := Rat.natCast_lt_natCast.mpr q.den_pos
    simpa using this
  have hd0 : (0 : CReal) < CReal.ofRat (q.den : Rat) := (cReal_ofRat_lt_iff 0 _).mpr hdPos
  have hmul : q * (q.den : Rat) = (q.num : Rat) := rat_mul_den_eq_num q
  have hl := hT.cLog_mul_pos hq0 hd0
  rw [← CReal.ofRat_mul, hmul] at hl
  apply CComplex.ext <;> dsimp only <;> grind

theorem cLog_rat_neg_eq (hT : CaTransLaws) {q : Rat} (hq : q < 0) :
    caComplexLog (CReal.ofRat q, 0) =
      (cLog (CReal.ofRat ((-q.num : Int) : Rat)) - cLog (CReal.ofRat (q.den : Rat)), cPi) := by
  have hq0 : CReal.ofRat q < (0 : CReal) := (cReal_ofRat_lt_iff q 0).mpr hq
  rw [hT.caComplexLog_real_neg hq0]
  have hnq : 0 < -q := by grind
  have hnq0 : (0 : CReal) < CReal.ofRat (-q) := (cReal_ofRat_lt_iff 0 (-q)).mpr hnq
  have hdPos : (0 : Rat) < (q.den : Rat) := by
    have : ((0 : Nat) : Rat) < (q.den : Rat) := Rat.natCast_lt_natCast.mpr q.den_pos
    simpa using this
  have hd0 : (0 : CReal) < CReal.ofRat (q.den : Rat) := (cReal_ofRat_lt_iff 0 _).mpr hdPos
  have hmul : (-q) * (q.den : Rat) = ((-q.num : Int) : Rat) := by
    have h1 := rat_mul_den_eq_num q
    have hcast : ((-q.num : Int) : Rat) = -(q.num : Rat) := Rat.intCast_neg q.num
    rw [hcast, ← h1]; grind
  have hl := hT.cLog_mul_pos hnq0 hd0
  rw [← CReal.ofRat_mul, hmul] at hl
  have hnegEq : -CReal.ofRat q = CReal.ofRat (-q) := (CReal.ofRat_neg q).symm
  rw [hnegEq]
  apply CComplex.ext <;> dsimp only <;> grind

theorem caLog_exp_cert_k (hT : CaTransLaws) (zY : CComplex) {vIm : ArbVal} {k : Int}
    (hCont : vIm.contains (((caComplexLog (caComplexExp zY)).2 - zY.2) /
      (cPi * CReal.ofRat 2)))
    (hUniq : ∀ m : Int, vIm.contains (CReal.ofRat (m : Rat)) → m = k) :
    caComplexLog (caComplexExp zY) =
      CComplex.cAdd zY (0, CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) := by
  obtain ⟨k0, hk0⟩ := hT.caComplexLog_exp_exists_int zY
  have h2piPos : (0 : CReal) < cPi * CReal.ofRat 2 :=
    cReal_mul_pos hT.cPi_pos ((cReal_ofRat_lt_iff 0 2).mpr (by decide))
  have h2piNe : cPi * CReal.ofRat 2 ≠ 0 := h2piPos.2.symm
  have hImEq : (caComplexLog (caComplexExp zY)).2 - zY.2 =
      CReal.ofRat (k0 : Rat) * (cPi * CReal.ofRat 2) := by
    rw [hk0]; dsimp only [CComplex.cAdd]; grind
  have hDivEq : ((caComplexLog (caComplexExp zY)).2 - zY.2) / (cPi * CReal.ofRat 2) =
      CReal.ofRat (k0 : Rat) := by
    rw [hImEq, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel h2piNe, CReal.mul_one]
  rw [hDivEq] at hCont
  have hkEq := hUniq k0 hCont
  subst hkEq; exact hk0

theorem caLog_unaryPre_mono {L : CaCtxLayout} {st st' : PoolState} {cs cs' : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hP : st.Extends st') (hC : cs.Extends cs')
    (h : CaUnaryPre L st cs resPtr xPtr x R m) :
    CaUnaryPre L st' cs' resPtr xPtr x R m := by
  unfold CaUnaryPre at h ⊢
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at h ⊢
    obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, CaFullAt.mono hP hA, fun h0 => absurd rfl h0, hB⟩
  · simp only [heq, ↓reduceIte] at h ⊢
    obtain ⟨mA, mB, rfl, hd, hA, hRd, hB⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, fun h0 => CaReadable.mono hP hC (hRd h0), hB⟩

theorem caLog_unaryPre_to_caFullSlot {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (h : CaUnaryPre L st cs resPtr xPtr x R m) : (CaFullSlot resPtr ⋆ R) m := by
  unfold CaUnaryPre at h
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at h
    obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, caFullAt_to_caFullSlot hA, hB⟩
  · simp only [heq, ↓reduceIte] at h
    obtain ⟨mA, mB, rfl, hd, hA, _, hB⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩

theorem caLog_unaryPre_to_caReadable {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {resPtr xPtr : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CaUnaryPre L st cs resPtr xPtr x R m) : CaReadable L st cs m xPtr x := by
  unfold CaUnaryPre at hm
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm
    obtain ⟨mA, mB, rfl, hd, hA, _, _⟩ := sep_iff.mp hm
    exact Or.inl (caFullAt_to_caReads (R := fun m0 => m0 = mB)
      (sep_iff.mpr ⟨mA, mB, rfl, hd, hA, rfl⟩))
  · simp only [heq, ↓reduceIte] at hm
    obtain ⟨mA, mB, rfl, hd, _, hRd, _⟩ := sep_iff.mp hm
    exact CaReadable.mono_mem memSub_union_right (hRd heq)

theorem caLog_unaryPre_to_caReads_full {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {resPtr xPtr : BitVec 64}
    {x : CaElemRef} {R P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R ⋆ P) m) :
    CaReads st m xPtr x := by
  obtain ⟨mL, mP, rfl, hdP, hL, _⟩ := sep_iff.mp hm
  obtain ⟨mCtx, mU, rfl, hdCU, hCtx, hU⟩ := sep_iff.mp hL
  have hPair : (CaCtxFullAt L ctx st ar cs ⋆ CaReadPre L st cs xPtr x (fun m0 => m0 = mU))
      (mCtx.union mU) :=
    sep_iff.mpr ⟨mCtx, mU, rfl, hdCU, hCtx, ⟨caLog_unaryPre_to_caReadable hU, rfl⟩⟩
  exact CaReads.mono_mem (memSub_union_left hdP) (caReadable_to_caReads_full hPair)

theorem caLog_fullAt_to_unaryPre_self {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p x ⋆ R) m) : CaUnaryPre L st cs p p x R m := by
  unfold CaUnaryPre; simp only [↓reduceIte]
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, fun h => absurd rfl h, h2⟩

theorem caLog_initAt_to_special {st : PoolState} {p : BitVec 64} {tag : Nat} {m : Mem 64}
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆
      BigRat.AtRat st (p + 16#64) 0 ⋆ region (p + 32#64) 112) m) :
    CaFullAt st p (.special tag) m := by
  have hm1 := sep_mono (P' := region (p + 16#64) 16)
    (fun _ h => bigRatSlot_to_region16 (bigRatAtRat_to_slot h))
    (by framecalc using hm : (BigRat.AtRat st (p + 16#64) 0 ⋆ _) m)
  have hm2 := region_merge_step (p := p + 16#64) (a := 16) (b := 112) (by decide)
    (by framecalc using hm1 : (region (p + 16#64) 16 ⋆ region (p + 16#64 + 16#64) 112 ⋆ _) m)
  exact ⟨0#64, by framecalc using hm2⟩

theorem caLog_split_pool_unary_reads {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {resPtr xPtr : BitVec 64}
    {fi : Nat} {Nx Dx : FmpzMpoly} {R P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆
      CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P) m) :
    (BiPool.At L.poolPtr st ⋆
      (fun mR => FmpzMpolyReads st mR (xPtr + 104#64) Dx ∧ True)) m := by
  obtain ⟨mCtx, mO, hu1, hd1, hCtx, hO⟩ := sep_iff.mp (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆
      (CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P)) m)
  obtain ⟨_, hu0⟩ := hCtx
  obtain ⟨mQ, mT, huQT, hdQT, hQ, hT⟩ := sep_iff.mp
    (by framecalc using hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
        cell64 (ctx + 16#64) L.qctxPtr ⋆ cell64 (ctx + 24#64) L.extsPtr ⋆
        cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctx + 48#64) L.fieldsPtr ⋆
        cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctx + 72#64) L.argsPtr ⋆
        cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctx + 96#64) cs.precLim ⋆ cell64 (ctx + 104#64) cs.vietaLim ⋆
        cell64 (ctx + 112#64) cs.trigForm ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)))) mCtx)
  obtain ⟨_, _, _, hQm⟩ := hQ
  obtain ⟨mPool, mQRest, huP, hdP, hPool, _⟩ := sep_iff.mp
    (by framecalc using hQm : (BiPool.At L.poolPtr st ⋆ _) mQ)
  -- Express `m = mPool.union mComp` via `framecalc` directly!
  have hSplitAll : (BiPool.At L.poolPtr st ⋆
      (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆
        CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
        (cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
         cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
         FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆
         cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
         cell64 (ctx + 16#64) L.qctxPtr ⋆ cell64 (ctx + 24#64) L.extsPtr ⋆
         cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
         cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
         cell64 (ctx + 48#64) L.fieldsPtr ⋆
         cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
         cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
         cell64 (ctx + 72#64) L.argsPtr ⋆
         cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
         cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
         cell64 (ctx + 96#64) cs.precLim ⋆ cell64 (ctx + 104#64) cs.vietaLim ⋆
         cell64 (ctx + 112#64) cs.trigForm ⋆
         CaExtArrayAt st L.extsPtr cs.exts ⋆
         region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
           (224 * (L.extCap - cs.exts.length)) ⋆
         CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
         region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
           (96 * (L.fieldCap - cs.fields.length)) ⋆
         region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
           (144 * (L.argCap - cs.args.length)) ⋆ P))) m := by
    have h1 := sep_iff.mpr ⟨mQ, mT, huQT, hdQT, hQm, hT⟩
    have h2 := sep_iff.mpr ⟨mCtx, mO, hu1, hd1, h1, hO⟩
    framecalc using h2
  obtain ⟨mPool', mComp, huAll, hdAll, hPool', hComp⟩ := sep_iff.mp hSplitAll
  refine sep_iff.mpr ⟨mPool', mComp, huAll, hdAll, hPool', ?_, trivial⟩
  obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hComp :
    (CaUnaryPre L st cs resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mComp)
  have hSubU : memSub mU mComp := by rw [← huU]; exact memSub_union_left hdU
  have hRdU := caLog_unaryPre_to_caReadable hU
  rcases hRdU with hC | ⟨aidx, haLt, hxEq, hArg⟩ | hSh
  · have hMpD := (CaReads.mono_mem hSubU hC).2.2.2.2.2
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using hMpD
  · subst hxEq
    have hRdA := caArgArrayAt_getElem_reads haLt
      (by framecalc using hComp : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mComp)
    have hEqA : cs.args[aidx]'haLt = .mpolyQ fi Nx Dx := by
      rw [List.getElem?_eq_getElem haLt] at hArg; exact Option.some.inj hArg
    rw [hEqA] at hRdA
    have hMpD := hRdA.2.2.2.2.2
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using hMpD
  · obtain ⟨_, _, _, _, _, _, _, _, hEqX, _, _, _, _, hMpD, _⟩ := hSh
    cases hEqX
    exact FmpzMpolyReads.mono_mem hSubU hMpD

private theorem caLog_evalMonomialCAux_unit (env : Nat → CComplex) :
    ∀ (exps : List Nat) (off hit : Nat),
      (∀ j : Nat, (hj : j < exps.length) → exps[j]'hj = if off + j = hit then 1 else 0) →
      evalMonomialCAux env off exps =
        if off ≤ hit ∧ hit < off + exps.length then env hit else (1, 0)
  | [], off, hit, _ => by
    simp only [evalMonomialCAux, List.length_nil, Nat.add_zero]
    have hF : ¬ (off ≤ hit ∧ hit < off) := by omega
    simp [hF]
  | e :: rest, off, hit, hall => by
    simp only [evalMonomialCAux]
    have he := hall 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at he
    have ih := caLog_evalMonomialCAux_unit env rest (off + 1) hit
      (fun j hj => by
        have h := hall (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        rwa [show off + (j + 1) = off + 1 + j by omega] at h)
    rw [ih]
    by_cases hoh : off = hit
    · subst hoh
      simp only [↓reduceIte] at he; rw [he]
      have hNot : ¬ (off + 1 ≤ off ∧ off < off + 1 + rest.length) := by omega
      have hYes : off ≤ off ∧ off < off + (1 :: rest).length := by simp
      simp only [hNot, hYes, ↓reduceIte, caComplexPow]
      apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    · simp only [hoh, ↓reduceIte] at he; rw [he]
      simp only [caComplexPow]
      have hIff : (off + 1 ≤ hit ∧ hit < off + 1 + rest.length) ↔
          (off ≤ hit ∧ hit < off + (0 :: rest).length) := by simp; omega
      by_cases hc : off + 1 ≤ hit ∧ hit < off + 1 + rest.length
      · have hc2 := hIff.mp hc
        simp only [hc, hc2]
        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
      · have hc2 : ¬ (off ≤ hit ∧ hit < off + (0 :: rest).length) := mt hIff.mpr hc
        simp only [hc, hc2]
        apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind

theorem caLog_evalMpolyC_single_unit {nv hit : Nat} {exps : List Nat}
    {env : Nat → CComplex} (hhit : hit < nv) (hLen : exps.length = nv)
    (hall : ∀ j : Nat, (hj : j < nv) → exps[j]'(by omega) = if j = hit then 1 else 0) :
    evalMpolyC ⟨nv, [⟨1, exps⟩]⟩ env = env hit := by
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil]
  have hm := caLog_evalMonomialCAux_unit env exps 0 hit
    (fun j hj => by simpa using hall j (by omega))
  simp only [Nat.zero_le, Nat.zero_add, hLen, hhit, and_self, ↓reduceIte] at hm
  rw [hm]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;>
    simp only [show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one] <;> grind

theorem caLog_evalMpolyC_one {nv : Nat} {env : Nat → CComplex} :
    evalMpolyC ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ env = (1, 0) := by
  simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros]
  apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;>
    simp only [show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one] <;> grind

private theorem caLog_sign_mul_cnt_toInt {sign : BitVec 64} {cnt : Nat}
    (hSign : sign.toInt = 1 ∨ sign.toInt = -1) (hcnt : cnt < 2 ^ 35) :
    (sign * BitVec.ofNat 64 cnt).toInt = sign.toInt * (cnt : Int) := by
  have h1 : (BitVec.ofNat 64 cnt).toInt = (cnt : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64)]
    split <;> omega
  rcases hSign with hs | hs
  · have hEq : sign = 1#64 := BitVec.eq_of_toInt_eq (by rw [hs]; decide)
    rw [hs, hEq, BitVec.one_mul, h1, Int.one_mul]
  · have hEq : sign = -1#64 := BitVec.eq_of_toInt_eq (by rw [hs]; decide)
    rw [hs, hEq, BitVec.neg_mul, BitVec.one_mul, BitVec.toInt_neg, h1]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega

/-! ## 2. `ca_log_add_pos_int_wp` (Fn 49) -/

set_option maxHeartbeats 400000 in
private theorem caLogAddPosInt_inner_wp (Γ : Env) (hT : CaTransLaws)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hLog2 : Γ.Has "ca_log2_const" caLog2ConstFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hExtU : Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    {L : CaCtxLayout} {ctx accPtr remSlot eslot pc lg : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {acc0 accC : CaElemRef} {n curVal : Int} {p : Nat}
    {nH curH ph qH rH wE sign : BitVec 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {Jstep : Cont [i64, i64]}
    (hStep0 : CaStep st st0 ar ar0 cs cs0)
    (hwfAcc0 : CaElemWf cs0 accC)
    (hSign : sign.toInt = 1 ∨ sign.toInt = -1) (hremNz : remSlot ≠ 0#64)
    (hpGe2 : 2 ≤ p) (hpLe : p ≤ 10000)
    (hnPos : 1 ≤ n) (hDenN : BigInt.Denotes st0 nH n)
    (hCurPos : 1 < curVal) (hCurLe : curVal ≤ n)
    (hDenCur : BigInt.Denotes st0 curH curVal)
    (hDenP : BigInt.Denotes st0 ph (p : Int))
    (hDenQ : BigInt.Denotes st0 qH (curVal.ediv (p : Int)))
    (hDenR : BigInt.Denotes st0 rH (curVal.emod (p : Int)))
    (hScAcc0 : caFieldScale cs (caElemFieldIdx acc0) = 1 →
      caFieldScale cs0 (caElemFieldIdx accC) = 1)
    (hDenAcc0 : caFieldScale cs (caElemFieldIdx acc0) = 1 →
      ∀ za : CComplex, caDen cs.toRef acc0 = some za →
        caDen cs0.toRef accC = some (CComplex.cAdd za
          (CReal.ofRat (sign.toInt : Rat) *
            (cLog (CReal.ofRat (n : Rat)) - cLog (CReal.ofRat (curVal : Rat))), 0)))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaFullAt st0 accPtr accC ⋆
      cell64 remSlot rH ⋆ cell64 eslot wE ⋆ CaFullSlot pc ⋆ CaFullSlot lg ⋆ R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot accPtr ⋆ R) m' → Q (0#64, ()) m')
    (hJstep : ∀ (curH' qH' : BitVec 64) (curVal' : Int) (st' : PoolState) (ar' : ArenaState)
      (cs' : CaCtxState) (acc' : CaElemRef) (rH' wE' : BitVec 64) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' → CaElemWf cs' acc' →
      1 ≤ curVal' → curVal' ≤ n → BigInt.Denotes st' curH' curVal' →
      (caFieldScale cs (caElemFieldIdx acc0) = 1 →
        caFieldScale cs' (caElemFieldIdx acc') = 1) →
      (caFieldScale cs (caElemFieldIdx acc0) = 1 →
        ∀ za : CComplex, caDen cs.toRef acc0 = some za →
          caDen cs'.toRef acc' = some (CComplex.cAdd za
            (CReal.ofRat (sign.toInt : Rat) *
              (cLog (CReal.ofRat (n : Rat)) - cLog (CReal.ofRat (curVal' : Rat))), 0))) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' accPtr acc' ⋆
        cell64 remSlot rH' ⋆ cell64 eslot wE' ⋆ CaFullSlot pc ⋆ CaFullSlot lg ⋆ R) m' →
      Jstep (curH', qH', ()) m') :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64]]) (fun Js2 =>
         Blocks.cons (fun p21 =>
           .load i64 (Arg.var remSlot) fun ld4 =>
           .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var ld4, Arg.imm 1, ()) } fun p22 =>
           .jnz (Arg.var p22.1)
             (.let_ { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun c1 =>
              .let_ { code := .add i64, args := (Arg.var p21.2.2.1, Arg.var c1.1, ()) } fun cntN =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
                (Arg.var L.poolPtr, Arg.var p21.2.1, Arg.var ph, Arg.var remSlot, ()) fun qN =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var qN.1, Arg.imm 0, ()) } fun bq =>
              .jnz (Arg.var bq.1) (.ret (Arg.imm 0, ()))
                (.jump Js2.1 (Arg.var p21.2.1, Arg.var qN.1, Arg.var cntN.1, ())))
             (.group (sig := [[]]) (fun _Js3 =>
                Blocks.cons (fun _ =>
                  .let_
                    { code := .mul i64, args := (Arg.var sign, Arg.var p21.2.2.1, ()) } fun sc =>
                  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
                    (Arg.var ctx, Arg.var lg, Arg.var lg, Arg.var sc.1, ()) fun rM =>
                  .let_
                    { code := .cmp .eq i64 .bool rfl, args := (Arg.var rM.1, Arg.imm 0, ()) }
                      fun bM =>
                  .jnz (Arg.var bM.1) (.ret (Arg.imm 0, ()))
                    (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
                      (Arg.var ctx, Arg.var accPtr, Arg.var accPtr, Arg.var lg, ()) fun rA =>
                     .let_
                       { code := .cmp .eq i64 .bool rfl, args := (Arg.var rA.1, Arg.imm 0, ()) }
                         fun bA =>
                     .jnz (Arg.var bA.1) (.ret (Arg.imm 0, ()))
                       (.jump Jstep (Arg.var p21.1, Arg.var p21.2.1, ()))))
                Blocks.nil)
              (fun Js3 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args :=
                    (Arg.var (BitVec.ofNat 64 p), Arg.imm 2, ()) } fun bp2 =>
                .jnz (Arg.var bp2.1)
                  (.call (as := [i64, i64]) (bs := [i64]) "ca_log2_const"
                    (Arg.var ctx, Arg.var lg, ()) fun r2 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) }
                       fun b2 =>
                   .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ())) (.jump Js3.1 ()))
                  (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_fmpz"
                    (Arg.var ctx, Arg.var pc, Arg.var ph, ()) fun rS =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var rS.1, Arg.imm 0, ()) }
                       fun bS =>
                   .jnz (Arg.var bS.1) (.ret (Arg.imm 0, ()))
                     (.call (as := [i64, i64, i64, i64])
                       (bs := [i64]) "ca_ctx_ext_find_or_add_unary"
                       (Arg.var ctx, Arg.var eslot, Arg.imm 4, Arg.var pc, ()) fun rE =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args := (Arg.var rE.1, Arg.imm 0, ()) }
                          fun bE =>
                      .jnz (Arg.var bE.1) (.ret (Arg.imm 0, ()))
                        (.load i64 (Arg.var eslot) fun eIdx =>
                         .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_ext_gen"
                           (Arg.var ctx, Arg.var lg, Arg.var eIdx, ()) fun rG =>
                         .let_
                           { code := .cmp .eq i64 .bool rfl, args := (Arg.var rG.1, Arg.imm 0, ()) }
                             fun bG =>
                         .jnz (Arg.var bG.1) (.ret (Arg.imm 0, ())) (.jump Js3.1 ())))))))
         Blocks.nil)
       (fun Js2 => .jump Js2.1
         (Arg.var curH, Arg.var qH, Arg.var (BitVec.signExtend 64 (0 : BitVec 32)), ()))) m0 := by
  let InvW : BitVec 64 × BitVec 64 × Nat × Int × PoolState × BitVec 64 → Prop :=
    fun ⟨cH, qHi, cnt, cVal, stW, rHi⟩ =>
      stW.Wf ∧ st0.Extends stW ∧ 1 ≤ cVal ∧ curVal = cVal * (p : Int) ^ cnt ∧ cnt < 2 ^ 35 ∧
      BigInt.Denotes stW cH cVal ∧ BigInt.Denotes stW qHi (cVal.ediv (p : Int)) ∧
      BigInt.Denotes stW rHi (cVal.emod (p : Int))
  let MemW : BitVec 64 × BitVec 64 × Nat × Int × PoolState × BitVec 64 → Mem 64 → Prop :=
    fun ⟨_, _, _, _, stW, rHi⟩ =>
      CaCtxFullAt L ctx stW ar0 cs0 ⋆ CaFullAt stW accPtr accC ⋆
      cell64 remSlot rHi ⋆ cell64 eslot wE ⋆ CaFullSlot pc ⋆ CaFullSlot lg ⋆ R
  refine wp_while_record
    (α := BitVec 64 × BitVec 64 × Nat × Int × PoolState × BitVec 64)
    (proj := fun s => (s.1, s.2.1, BitVec.ofNat 64 s.2.2.1, ()))
    (μ := fun s => s.2.2.2.1.natAbs) InvW MemW emp
    (fun Jw hJw => by
      wp_unfold
      have hs0 : BitVec.signExtend 64 (0 : BitVec 32) = BitVec.ofNat 64 0 := by decide
      rw [hs0]
      exact hJw (curH, qH, 0, curVal, st0, rH) m0
        ⟨hStep0.1, PoolState.Extends.refl st0, by omega, by simp, by decide,
         hDenCur, hDenQ, hDenR⟩
        (by dsimp only [MemW]; framecalc using hm0))
    (fun Jw ⟨cH, qHi, cnt, cVal, stW, rHi⟩ mlW
      ⟨hstW, hExtW, hcVal1, hFact, hcntLt, hDenC, hDenQi, hDenRi⟩ hmlW ihW => ?_)
  simp only [Blocks.get]; wp_unfold; dsimp only [MemW] at hmlW
  have hStepW : CaStep st stW ar ar0 cs cs0 :=
    CaStep.trans hStep0 (CaStep.of_pool ⟨hstW, hExtW⟩ hStep0.2.2.1)
  refine ⟨rHi, loadVal_cell64 (by framecalc using hmlW), ?_⟩
  fbranch hr1 hrNe1
  · -- `*rem_slot == BI_ZERO`: divide `qHi` by `p` and increment `cnt`!
    have hrem0 : cVal.emod (p : Int) = 0 :=
      (bigInt_denotes_eq_one_iff_zero hDenRi).mp hr1
    have hMulEq : (p : Int) * cVal.ediv (p : Int) = cVal := by
      have h1 : cVal.emod (p : Int) + (p : Int) * cVal.ediv (p : Int) = cVal :=
        Int.emod_add_mul_ediv cVal (p : Int)
      rw [hrem0, Int.zero_add] at h1; exact h1
    have hqValPos : 1 ≤ cVal.ediv (p : Int) := by
      by_cases hle : cVal.ediv (p : Int) ≤ 0
      · have : (p : Int) * cVal.ediv (p : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
        omega
      · omega
    have hqValLt : cVal.ediv (p : Int) < cVal := by
      have : (2 : Int) * cVal.ediv (p : Int) ≤ (p : Int) * cVal.ediv (p : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hFactNext : curVal = cVal.ediv (p : Int) * (p : Int) ^ (cnt + 1) := by
      rw [hFact, Int.pow_succ]; calc
        cVal * (p : Int) ^ cnt = ((p : Int) * cVal.ediv (p : Int)) * (p : Int) ^ cnt := by
          rw [hMulEq]
        _ = cVal.ediv (p : Int) * ((p : Int) ^ cnt * (p : Int)) := by grind
    have hcntNextLt : cnt + 1 < 2 ^ 35 := by
      have h2pow : (2 : Int) ^ (cnt + 1) ≤ (p : Int) ^ (cnt + 1) :=
        int_pow_le_pow_left (by omega) (by omega) (cnt + 1)
      have hleCur : (p : Int) ^ (cnt + 1) ≤ curVal := by
        rw [hFactNext]
        have : (1 : Int) * (p : Int) ^ (cnt + 1) ≤ cVal.ediv (p : Int) * (p : Int) ^ (cnt + 1) :=
          Int.mul_le_mul_of_nonneg_right hqValPos (int_pow_nonneg (by omega) (cnt + 1))
        omega
      have h2nat : 2 ^ (cnt + 1) ≤ n.natAbs := by
        have hleN : (2 : Int) ^ (cnt + 1) ≤ n := by omega
        have hcast : ((2 ^ (cnt + 1) : Nat) : Int) = (2 : Int) ^ (cnt + 1) := by simp
        omega
      exact bigInt_denotes_pow_le_lt_tl (BigInt.Denotes.mono hExtW hDenN) h2nat
    obtain ⟨Fp, hSpP, hMoP, hReP⟩ := caCtxFullAt_split_pool (by framecalc using hmlW :
      (CaCtxFullAt L ctx stW ar0 cs0 ⋆ _) mlW)
    have hOptRem : (BiPool.At L.poolPtr stW ⋆ optCell64 remSlot rHi ⋆
        (Fp stW ⋆ CaFullAt stW accPtr accC ⋆ cell64 eslot wE ⋆
         CaFullSlot pc ⋆ CaFullSlot lg ⋆ R)) mlW := by
      have h1 := sep_mono (P' := optCell64 remSlot rHi)
        (fun _ h => by simp [optCell64, hremNz]; exact h)
        (by framecalc using hSpP : (cell64 remSlot rHi ⋆ _) mlW)
      framecalc using h1
    refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
    refine ⟨stW, cVal.ediv (p : Int), (p : Int), rHi, _, hstW, hDenQi,
      BigInt.Denotes.mono hExtW hDenP, hOptRem, fun qN rN stN mN hstN hExtN hResN hmN => ?_⟩
    have hExt0N := PoolState.Extends.trans hExtW hExtN
    have hStepN := CaStep.trans hStepW (CaStep.of_pool ⟨hstN, hExtN⟩ hStep0.2.2.1)
    have hmN1 := sep_mono (P' := cell64 remSlot rN)
      (fun _ h => by simp [optCell64, hremNz] at h; exact h)
      (by framecalc using hmN : (optCell64 remSlot rN ⋆ _) mN)
    have hmN2 := sep_mono (P' := Fp stN) (fun _ h => hMoP stW stN _ hExtN h)
      (by framecalc using hmN1 : (Fp stW ⋆ _) mN)
    have hmN3 := sep_mono (P' := CaFullAt stN accPtr accC) (fun _ h => CaFullAt.mono hExtN h)
      (by framecalc using hmN2 : (CaFullAt stW accPtr accC ⋆ _) mN)
    have hmNCtx := hReP stN _ mN (by framecalc using hmN3)
    dsimp only; fbranch hqN0 hqNNz
    · wp_unfold
      have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hmNCtx : (CaFullAt stN accPtr accC ⋆ _) mN)
      exact hFail stN ar0 cs0 _ mN hStepN (by framecalc using s1)
    · rcases hResN with h0 | ⟨_, hDenQN, hDenRN⟩
      · exact absurd h0 hqNNz
      · wp_unfold
        have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
        have hAdd1 : BitVec.ofNat 64 cnt + 1#64 = BitVec.ofNat 64 (cnt + 1) :=
          bv64_ofNat_add_one (by omega)
        rw [hs1, hAdd1]
        exact ihW (qHi, qN, cnt + 1, cVal.ediv (p : Int), stN, rN) mN
          (by dsimp only; omega)
          ⟨hstN, hExt0N, hqValPos, hFactNext, hcntNextLt,
           BigInt.Denotes.mono hExtN hDenQi, hDenQN, (hDenRN hremNz).2⟩
          (by dsimp only [MemW]; framecalc using hmNCtx)
  -- Loop exit (`*rem_slot ≠ BI_ZERO`): compute `lg = log(p)`, multiply by `sign * cnt`, add to
  -- `acc`!
  ·
    have hcs0Wf : cs0.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmlW : (CaCtxFullAt L ctx stW ar0 cs0 ⋆ _) mlW)).1
    let PostLg : PoolState × ArenaState × CaCtxState × CaElemRef → Mem 64 → Prop :=
      fun ⟨stL, arL, csL, lgE⟩ mL =>
        CaStep stW stL ar0 arL cs0 csL ∧ CaElemWf csL lgE ∧
        caFieldScale csL (caElemFieldIdx lgE) = 1 ∧
        caDen csL.toRef lgE = some (cLog (CReal.ofRat (p : Rat)), 0) ∧
        (CaCtxFullAt L ctx stL arL csL ⋆ CaFullAt stL accPtr accC ⋆
          cell64 remSlot rHi ⋆ cell64 eslot wE ⋆ CaFullSlot pc ⋆ CaFullAt stL lg lgE ⋆ R) mL
    -- Wait: `eslot` might be updated to `eIdx` in the `else` branch! Quantify `wE'`!
    refine wp_join0 (fun mL =>
      ∃ (stL : PoolState) (arL : ArenaState) (csL : CaCtxState) (lgE : CaElemRef) (wEL : BitVec 64),
        CaStep stW stL ar0 arL cs0 csL ∧ CaElemWf csL lgE ∧
        caFieldScale csL (caElemFieldIdx lgE) = 1 ∧
        caDen csL.toRef lgE = some (cLog (CReal.ofRat (p : Rat)), 0) ∧
        (CaCtxFullAt L ctx stL arL csL ⋆ CaFullAt stL accPtr accC ⋆
          cell64 remSlot rHi ⋆ cell64 eslot wEL ⋆ CaFullSlot pc ⋆ CaFullAt stL lg lgE ⋆ R) mL)
      (fun _ mL ⟨stL, arL, csL, lgE, wEL, hStepL, hwfLg, hscLg, hDenLg, hmL⟩ => ?_)
      (fun Jlg hJlg => ?_)
    · -- Inside `Jlg`: `ca_mul_si(ctx, lg, lg, sign * cnt)` then `ca_add(ctx, acc, acc, lg)`
      simp only [Blocks.get]; wp_unfold
      have hStep0L := CaStep.trans hStepW hStepL
      have hMulPre : (CaCtxFullAt L ctx stL arL csL ⋆
          CaUnaryPre L stL csL lg lg lgE
            (CaFullAt stL accPtr accC ⋆ cell64 remSlot rHi ⋆ cell64 eslot wEL ⋆
             CaFullSlot pc ⋆ R)) mL := by
        obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmL :
          (CaCtxFullAt L ctx stL arL csL ⋆ (CaFullAt stL lg lgE ⋆
            (CaFullAt stL accPtr accC ⋆ cell64 remSlot rHi ⋆ cell64 eslot wEL ⋆
             CaFullSlot pc ⋆ R))) mL)
        exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caLog_fullAt_to_unaryPre_self hO⟩
      refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stL, arL, csL, lgE, _, hStep0L.1, hStep0L.2.2.1, hwfLg, trivial, hMulPre,
        fun rcM stM arM csM lgM mM hrcM hStepM => ?_⟩
      have hStep0M := CaStep.trans hStep0L hStepM
      dsimp only; refine ⟨fun h1M hwfLgM hscLgM hDenLgM _ hmM => ?_, fun h0M hmM => ?_⟩
      · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
        have hscLgM1 := hscLgM hscLg
        have hDenLgM' : caDen csM.toRef lgM =
            some (CReal.ofRat ((sign.toInt * (cnt : Int) : Int) : Rat) *
              cLog (CReal.ofRat (p : Rat)), 0) := by
          have hpGt1 : (1 : Rat) < (p : Rat) := by
            have : ((1 : Nat) : Rat) < (p : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
            simpa using this
          have h1 := hDenLgM _ hDenLg (fun _ =>
            ⟨fun h => cLog_ne_zero_of_one_lt hT hpGt1 (congrArg Prod.fst h), hscLg⟩)
          rw [caLog_sign_mul_cnt_toInt hSign hcntLt] at h1
          rw [h1]; apply congrArg some; apply CComplex.ext <;>
            dsimp only [CComplex.cMul] <;> grind
        have hmMAcc := sep_mono (P' := CaFullAt stM accPtr accC)
          (fun _ h => CaFullAt.mono hStepM.2.1 h)
          (by framecalc using hmM : (CaFullAt stL accPtr accC ⋆ _) mM)
        have hAddPre : (CaCtxFullAt L ctx stM arM csM ⋆
            CaBinPre L stM csM accPtr accPtr lg accC lgM
              (CaFullAt stM lg lgM ⋆ cell64 remSlot rHi ⋆ cell64 eslot wEL ⋆
               CaFullSlot pc ⋆ R)) mM := by
          obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmMAcc :
            (CaCtxFullAt L ctx stM arM csM ⋆ (CaFullAt stM accPtr accC ⋆
              (CaFullAt stM lg lgM ⋆ cell64 remSlot rHi ⋆ cell64 eslot wEL ⋆
               CaFullSlot pc ⋆ R))) mM)
          exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
            caFullAt_caReads_to_binPre_self (L := L) (st := stM) (cs := csM) hO (fun _ hR =>
              caFullAt_to_caReads
                (R := cell64 remSlot rHi ⋆ cell64 eslot wEL ⋆ CaFullSlot pc ⋆ R)
                (by framecalc using hR))⟩
        have hExtLM := CaCtxState.Extends.trans hStepL.2.2.2.2.1 hStepM.2.2.2.2.1
        have hwfAccM := caElemWf_mono_ctx hExtLM hwfAcc0
        refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stM, arM, csM, accC, lgM, _, hStep0M.1, hStep0M.2.2.1, hwfAccM, hwfLgM,
          hAddPre, fun rcA stA arA csA accA mA hrcA hStepA => ?_⟩
        have hStep0A := CaStep.trans hStep0M hStepA
        dsimp only; refine ⟨fun h1A hwfA hscA hDenA _ hmA => ?_, fun h0A hmA => ?_⟩
        · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
          have hDenCA := BigInt.Denotes.mono
            (PoolState.Extends.trans hStepL.2.1 (PoolState.Extends.trans hStepM.2.1 hStepA.2.1))
            hDenC
          have hmASl := sep_mono (P' := CaFullSlot lg) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hmA : (CaFullAt stM lg lgM ⋆ _) mA)
          refine hJstep cH qHi cVal stA arA csA accA rHi wEL mA hStep0A hwfA hcVal1
            (by have hpk : 1 ≤ (p : Int) ^ cnt := int_one_le_pow (by omega) cnt
                have : cVal * 1 ≤ cVal * (p : Int) ^ cnt :=
                  Int.mul_le_mul_of_nonneg_left hpk (by omega)
                omega)
            hDenCA
            (fun hsc0 =>
              hscA
                (by rw [caFieldScale_elem_mono hcs0Wf hExtLM hwfAcc0]; exact hScAcc0 hsc0) hscLgM1)
            (fun hsc0 za hza => ?_)
            (by framecalc using hmASl)
          have hscAccM : caFieldScale csM (caElemFieldIdx accC) = 1 := by
            rw [caFieldScale_elem_mono hcs0Wf hExtLM hwfAcc0]; exact hScAcc0 hsc0
          have hAccDenM := caDen_mono_ctx hcs0Wf hExtLM (hDenAcc0 hsc0 za hza)
          have hA :=
            hDenA (caFieldCompatible_of_scale_one hscAccM hscLgM1) _ _ hAccDenM hDenLgM' trivial
          rw [hA]; apply congrArg some
          have hlogFact : cLog (CReal.ofRat (curVal : Rat)) =
              cLog (CReal.ofRat (cVal : Rat)) +
                CReal.ofRat (cnt : Rat) * cLog (CReal.ofRat (p : Rat)) := by
            rw [hFact, cLog_ofRat_pos_mul hT hcVal1 (int_one_le_pow (by omega) cnt),
              cLog_ofRat_pos_pow hT (by omega) cnt, Rat.intCast_natCast p]
          have hCastMul : ((sign.toInt * (cnt : Int) : Int) : Rat) =
              (sign.toInt : Rat) * (cnt : Rat) := by
            rw [Rat.intCast_mul, Rat.intCast_natCast]
          rw [hlogFact, hCastMul, CReal.ofRat_mul]
          apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
        · subst h0A; fbranch _hokA hbadA
          · wp_unfold; exact hFail stA arA csA _ mA hStep0A (by framecalc using hmA)
          · exact absurd rfl hbadA
      · subst h0M; fbranch _hokM hbadM
        · wp_unfold
          have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hmM : (CaFullAt stL accPtr accC ⋆ _) mM)
          exact hFail stM arM csM _ mM hStep0M (by framecalc using s1)
        · exact absurd rfl hbadM
    -- Compute `lg = log(p)` via `ca_log2_const` (if `p = 2`) or
    -- `ca_set_fmpz`+`ext_find_or_add`+`set_ext_gen`
    ·
      fbranch hp2 hpNe2
      · -- `p = 2`: `ca_log2_const(ctx, lg)`
        have hpEq2 : p = 2 := by
          have h1 := congrArg BitVec.toNat hp2
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (2 : BitVec 64).toNat = 2 from rfl] at h1
          exact h1
        refine wp_call_spec hLog2 ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stW, ar0, cs0, _, hstW, hStep0.2.2.1, by framecalc using hmlW,
          fun rc2 st2 ar2 cs2 lg2 m2 hrc2 hStep2 => ?_⟩
        dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 hm2 => ?_, fun h02 hm2 => ?_⟩
        · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
          have hm2Acc := sep_mono (P' := CaFullAt st2 accPtr accC)
            (fun _ h => CaFullAt.mono hStep2.2.1 h)
            (by framecalc using hm2 : (CaFullAt stW accPtr accC ⋆ _) m2)
          refine hJlg m2 ⟨st2, ar2, cs2, lg2, wE, hStep2, hwf2, hsc2, ?_, by framecalc using hm2Acc⟩
          rw [hDen2, hpEq2, show ((2 : Nat) : Rat) = 2 from rfl, hT.cLog_two]
        · subst h02; fbranch _hok2 hbad2
          · wp_unfold
            have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hm2 : (CaFullAt stW accPtr accC ⋆ _) m2)
            exact hFail st2 ar2 cs2 _ m2 (CaStep.trans hStepW hStep2) (by framecalc using s1)
          · exact absurd rfl hbad2
      · -- `p ≠ 2`: `ca_set_fmpz(ctx, pc, ph)`, `ca_ctx_ext_find_or_add_unary`, `ca_set_ext_gen`
        refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stW, ar0, cs0, (p : Int), _, hstW, hStep0.2.2.1,
          BigInt.Denotes.mono hExtW hDenP, by framecalc using hmlW, fun arS mS harS hExtS hmS => ?_⟩
        dsimp only; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
        have hStepS : CaStep stW stW ar0 arS cs0 cs0 := CaStep.of_arena hstW harS hExtS
        have hpRat : (((p : Int) : Rat)) = (p : Rat) := Rat.intCast_natCast p
        have hDenPc : caDen cs0.toRef (.rat ((p : Int) : Rat)) = some (CReal.ofRat (p : Rat), 0) :=
          by
          simp [caDen, hpRat]
        have hpNzC : (CReal.ofRat (p : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
          have h0 := (CReal.ofRat_inj (p := (p : Rat)) (q := 0)).mp (congrArg Prod.fst h)
          have h0' : ((p : Nat) : Rat) = ((0 : Nat) : Rat) := h0
          have := Rat.natCast_inj.mp h0'; omega
        have hExtPre : (CaCtxFullAt L ctx stW arS cs0 ⋆ cell64 eslot wE ⋆
            CaReadPre L stW cs0 pc (.rat ((p : Int) : Rat))
              (CaFullAt stW pc (.rat ((p : Int) : Rat)) ⋆ CaFullAt stW accPtr accC ⋆
               cell64 remSlot rHi ⋆ CaFullSlot lg ⋆ R)) mS := by
          obtain ⟨mCA, mO, hu, hd, hCA, hO⟩ := sep_iff.mp (by framecalc using hmS :
            ((CaCtxFullAt L ctx stW arS cs0 ⋆ cell64 eslot wE) ⋆
              (CaFullAt stW pc (.rat ((p : Int) : Rat)) ⋆ CaFullAt stW accPtr accC ⋆
               cell64 remSlot rHi ⋆ CaFullSlot lg ⋆ R)) mS)
          have hRead : CaReadPre L stW cs0 pc (.rat ((p : Int) : Rat))
              (CaFullAt stW pc (.rat ((p : Int) : Rat)) ⋆ CaFullAt stW accPtr accC ⋆
               cell64 remSlot rHi ⋆ CaFullSlot lg ⋆ R) mO :=
            ⟨Or.inl (caFullAt_to_caReads (R := CaFullAt stW accPtr accC ⋆
              cell64 remSlot rHi ⋆ CaFullSlot lg ⋆ R) (by framecalc using hO)), hO⟩
          have hSep := sep_iff.mpr ⟨mCA, mO, hu, hd, hCA, hRead⟩
          framecalc using hSep
        refine wp_call_spec hExtU ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stW, arS, cs0, wE, .rat ((p : Int) : Rat), (CReal.ofRat (p : Rat), 0), _,
          hstW, harS, Or.inr (Or.inl rfl), trivial, caFieldScale_zero hcs0Wf, hDenPc, hExtPre,
          fun rcE arE csE eIdx mE hrcE harE hExtAE hExtCE hCQE hLNE => ?_⟩
        have hStepE : CaStep stW stW ar0 arE cs0 csE :=
          CaStep.trans hStepS ⟨hstW, PoolState.Extends.refl stW, harE, hExtAE, hExtCE, hCQE,
            fun hLN => hLNE hLN (fun _ => hpNzC)⟩
        dsimp only; refine ⟨fun h1E ⟨eEnt, hGetE, hKindE⟩ hmE => ?_, fun h0E hmE => ?_⟩
        · subst h1E; fbranch hbadE _hokE; · exact absurd hbadE (by decide)
          wp_unfold
          refine ⟨BitVec.ofNat 64 eIdx, loadVal_cell64 (by framecalc using hmE), ?_⟩
          refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stW, arE, csE, _, hstW, harE, by framecalc using hmE,
            fun rcG stG arG csG lgG mG hrcG hStepG hExtsG => ?_⟩
          have hStepEG := CaStep.trans hStepE hStepG
          dsimp only; refine ⟨fun h1G hwfG hscG hDenG hmG => ?_, fun h0G hmG => ?_⟩
          · subst h1G; fbranch hbadG _hokG; · exact absurd hbadG (by decide)
            have hcsEWf : csE.Wf L :=
              (caCtxFullAt_unpack
                (by framecalc using hmE : (CaCtxFullAt L ctx stW arE csE ⋆ _) mE)).1
            have heIdxLt : eIdx < csE.exts.length := by
              cases hlt : decide (eIdx < csE.exts.length)
              · exfalso
                have hge : csE.exts.length ≤ eIdx := by simp at hlt; omega
                rw [List.getElem?_eq_none hge] at hGetE; cases hGetE
              · simpa using hlt
            have heIdxNat : (BitVec.ofNat 64 eIdx).toNat = eIdx := by
              have h1 := hcsEWf.1.2.2.2.2.1; have h2 := hcsEWf.2.1
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hGetEG : csG.exts[(BitVec.ofNat 64 eIdx).toNat]? = some eEnt := by
              rw [hExtsG, heIdxNat]; exact hGetE
            have hDenLgG : caDen csG.toRef lgG = some (cLog (CReal.ofRat (p : Rat)), 0) := by
              rw [hDenG eEnt hGetEG, hKindE]
              have heq44 : (4 : BitVec 64) = 4#64 := rfl
              have hne43 : ¬ ((4#64 : BitVec 64) = 3#64) := by decide
              simp only [heq44, hne43, ↓reduceIte, CaExtKind.denote]
              have hpPos : (0 : CReal) < CReal.ofRat (p : Rat) :=
                (cReal_ofRat_lt_iff 0 (p : Rat)).mpr (by
                  have : ((0 : Nat) : Rat) < (p : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
                  simpa using this)
              rw [hT.caComplexLog_real_pos hpPos]
            have hmG1 := sep_mono (P' := CaFullAt stG accPtr accC)
              (fun _ h => CaFullAt.mono hStepG.2.1 h)
              (by framecalc using hmG : (CaFullAt stW accPtr accC ⋆ _) mG)
            have hmG2 := sep_mono (P' := CaFullSlot pc) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hmG1 : (CaFullAt stW pc _ ⋆ _) mG)
            exact hJlg mG ⟨stG, arG, csG, lgG, BitVec.ofNat 64 eIdx, hStepEG, hwfG, hscG, hDenLgG,
              by framecalc using hmG2⟩
          · subst h0G; fbranch _hokG hbadG
            · wp_unfold
              have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
                (by framecalc using hmG : (CaFullAt stW accPtr accC ⋆ _) mG)
              exact hFail stG arG csG _ mG (CaStep.trans hStepW hStepEG) (by framecalc using s1)
            · exact absurd rfl hbadG
        · subst h0E; fbranch _hokE hbadE
          · wp_unfold
            have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hmE : (CaFullAt stW accPtr accC ⋆ _) mE)
            exact hFail stW arE csE _ mE (CaStep.trans hStepW hStepE) (by framecalc using s1)
          · exact absurd rfl hbadE

set_option maxHeartbeats 400000 in
theorem ca_log_add_pos_int_wp (Γ : Env) (hT : CaTransLaws)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hLog2 : Γ.Has "ca_log2_const" caLog2ConstFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hExtU : Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec) :
    ∀ xs m Q X, caLogAddPosIntFullSpec xs m Q X →
      Func.wp Γ ca_log_add_pos_int.body xs m Q X := by
  rintro ⟨ctx, accPtr, nH, sign, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, acc0, n, R, hst, har, hwfAcc0, hnPos, hDenN0, hSign, hm, hQ⟩
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot accPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  dsimp only [Func.wp, ca_log_add_pos_int, ca_log_add_pos_int_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm),
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 8) hAlloc har rfl 8#64 rfl (by decide) (by framecalc using hm)
    (fun remSlot ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 8) hAlloc har1 rfl 8#64 rfl (by decide)
    (by framecalc using hm1)
    (fun eslot ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2)
    (fun pc ar3 m3 har3 hE3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
    (by framecalc using hm3)
    (fun lg ar4 m4 har4 hE4 hm4 => ?_)
  have hE04 := ArenaState.Extends.trans hE1
    (ArenaState.Extends.trans hE2 (ArenaState.Extends.trans hE3 hE4))
  have hStep04 := CaStep.of_arena (cs := cs) hst har4 hE04
  have hFailA : Q (0#64, ()) m4 := by
    have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
      (by framecalc using hm4 : (CaFullAt st accPtr acc0 ⋆ _) m4)
    exact hFail st ar4 cs _ m4 hStep04 (by framecalc using s1)
  fbranch hrem0 hremNz; · exact hFailA
  fbranch hes0 hesNz; · exact hFailA
  fbranch hpc0 hpcNz; · exact hFailA
  fbranch hlg0 hlgNz; · exact hFailA
  simp only [show remSlot ≠ 0#64 from hremNz, show eslot ≠ 0#64 from hesNz,
    show pc ≠ 0#64 from hpcNz, show lg ≠ 0#64 from hlgNz, ↓reduceIte] at hm4
  obtain ⟨wRem0, hm4a⟩ : ∃ w : BitVec 64, (cell64 remSlot w ⋆
      CaCtxFullAt L ctx st ar4 cs ⋆ CaFullAt st accPtr acc0 ⋆
      region eslot 8 ⋆ region pc 144 ⋆ region lg 144 ⋆ R) m4 := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm4 :
      (region remSlot 8 ⋆ (CaCtxFullAt L ctx st ar4 cs ⋆ CaFullAt st accPtr acc0 ⋆
        region eslot 8 ⋆ region pc 144 ⋆ region lg 144 ⋆ R)) m4)
    obtain ⟨w, hw⟩ := region8_to_cell64 hA
    have ht := sep_iff.mpr ⟨mA, mB, hu, hd, hw, hB⟩
    exact ⟨w, by framecalc using ht⟩
  obtain ⟨wE0, hm4b⟩ : ∃ w : BitVec 64, (cell64 eslot w ⋆
      CaCtxFullAt L ctx st ar4 cs ⋆ CaFullAt st accPtr acc0 ⋆
      cell64 remSlot wRem0 ⋆ region pc 144 ⋆ region lg 144 ⋆ R) m4 := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm4a :
      (region eslot 8 ⋆ (CaCtxFullAt L ctx st ar4 cs ⋆ CaFullAt st accPtr acc0 ⋆
        cell64 remSlot wRem0 ⋆ region pc 144 ⋆ region lg 144 ⋆ R)) m4)
    obtain ⟨w, hw⟩ := region8_to_cell64 hA
    have ht := sep_iff.mpr ⟨mA, mB, hu, hd, hw, hB⟩
    exact ⟨w, by framecalc using ht⟩
  have hm4Sl : (CaCtxFullAt L ctx st ar4 cs ⋆ CaFullAt st accPtr acc0 ⋆
      cell64 remSlot wRem0 ⋆ cell64 eslot wE0 ⋆ CaFullSlot pc ⋆ CaFullSlot lg ⋆ R) m4 := by
    have s1 := sep_mono (P' := CaFullSlot pc) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm4b : (region pc 144 ⋆ _) m4)
    have s2 := sep_mono (P' := CaFullSlot lg) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s1 : (region lg 144 ⋆ _) m4)
    framecalc using s2
  -- Outer loop `while (p <= 10000 && bi_cmp(pool, cur, BI_ONE) > 0)`
  let InvO : BitVec 64 × Nat × Int × PoolState × ArenaState × CaCtxState ×
      CaElemRef × BitVec 64 × BitVec 64 → Prop :=
    fun ⟨cH, p, cVal, stO, arO, csO, accO, _, _⟩ =>
      2 ≤ p ∧ p ≤ 10002 ∧ 1 ≤ cVal ∧ cVal ≤ n ∧
      CaStep st stO ar arO cs csO ∧ CaElemWf csO accO ∧
      BigInt.Denotes stO cH cVal ∧
      (caFieldScale cs (caElemFieldIdx acc0) = 1 →
        caFieldScale csO (caElemFieldIdx accO) = 1) ∧
      (caFieldScale cs (caElemFieldIdx acc0) = 1 →
        ∀ za : CComplex, caDen cs.toRef acc0 = some za →
          caDen csO.toRef accO = some (CComplex.cAdd za
            (CReal.ofRat (sign.toInt : Rat) *
              (cLog (CReal.ofRat (n : Rat)) - cLog (CReal.ofRat (cVal : Rat))), 0)))
  let MemO : BitVec 64 × Nat × Int × PoolState × ArenaState × CaCtxState ×
      CaElemRef × BitVec 64 × BitVec 64 → Mem 64 → Prop :=
    fun ⟨_, _, _, stO, arO, csO, accO, rHO, wEO⟩ =>
      CaCtxFullAt L ctx stO arO csO ⋆ CaFullAt stO accPtr accO ⋆
      cell64 remSlot rHO ⋆ cell64 eslot wEO ⋆ CaFullSlot pc ⋆ CaFullSlot lg ⋆ R
  refine wp_while_record
    (α := BitVec 64 × Nat × Int × PoolState × ArenaState × CaCtxState ×
      CaElemRef × BitVec 64 × BitVec 64)
    (proj := fun s => (s.1, BitVec.ofNat 64 s.2.1, ()))
    (μ := fun s => 10002 - s.2.1) InvO MemO emp
    (fun Jo hJo => by
      wp_unfold
      refine hJo (nH, 2, n, st, ar4, cs, acc0, wRem0, wE0) m4
        ⟨by decide, by decide, hnPos, by omega, hStep04, hwfAcc0, hDenN0, fun h => h,
         fun _ za hza => ?_⟩
        (by dsimp only [MemO]; framecalc using hm4Sl)
      rw [hza]; apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind)
    (fun Jo ⟨cH, p, cVal, stO, arO, csO, accO, rHO, wEO⟩ mlO
      ⟨hp2, hpLe, hc1, hcLeN, hStepO, hwfO, hDenCO, hScO, hDenAccO⟩ hmlO ihO => ?_)
  wp_unfold; dsimp only [MemO] at hmlO
  -- Outer exit join `Jexit` (0-ary)
  refine wp_join0 (fun mX => mX = mlO)
    (fun _ mX hmX => ?_)
    (fun Jexit hJexit => ?_)
  · -- Inside `Jexit`: `if (bi_cmp(pool, cur, BI_ONE) > 0) { add sign * log(cur) }; return 1;`
    cases hmX; wp_unfold
    refine wp_join0 (fun mRet =>
      ∃ (stR : PoolState) (arR : ArenaState) (csR : CaCtxState) (accR : CaElemRef)
        (P : Mem 64 → Prop),
        CaStep st stR ar arR cs csR ∧ CaElemWf csR accR ∧
        (caFieldScale cs (caElemFieldIdx acc0) = 1 →
          caFieldScale csR (caElemFieldIdx accR) = 1) ∧
        (caFieldScale cs (caElemFieldIdx acc0) = 1 →
          ∀ za : CComplex, caDen cs.toRef acc0 = some za →
            caDen csR.toRef accR = some (CComplex.cAdd za
              (CReal.ofRat (sign.toInt : Rat) * cLog (CReal.ofRat (n : Rat)), 0))) ∧
        (CaCtxFullAt L ctx stR arR csR ⋆ P ⋆ CaFullAt stR accPtr accR ⋆ R) mRet)
      (fun _ mRet ⟨stR, arR, csR, accR, P, hStepR, hwfR, hScR, hDenR, hmRet⟩ => by
        simp only [Blocks.get]; wp_unfold
        obtain ⟨arF, harF, hExtF, hmF⟩ :=
          caCtxFullAt_retire_any (m := mRet) (P := P) hStepR.2.2.1 (by framecalc using hmRet)
        exact (hQ 1#64 stR arF csR accR mRet (Or.inr rfl)
          (CaStep.trans hStepR (CaStep.of_arena hStepR.1 harF hExtF))).1
          rfl hwfR hScR hDenR (by framecalc using hmF))
      (fun Jret hJret => ?_)
    obtain ⟨Fp, hSpP, _, hReP⟩ := caCtxFullAt_split_pool (by framecalc using hmlO :
      (CaCtxFullAt L ctx stO arO csO ⋆ _) mlO)
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stO, cVal, 1, _, hStepO.1, hDenCO, bigInt_denotes_one_tl stO,
      by framecalc using hSpP, ?_⟩
    wp_unfold
    fbranch hcGt hcLe1
    -- `cVal > 1`: `ca_set_fmpz`, `ca_ctx_ext_find_or_add_unary`, `ca_set_ext_gen`, `ca_mul_si`,
    -- `ca_add`
    ·
      have hcValGt1 : 1 < cVal := cmpInt64_gt_zero_iff_tl.mp hcGt
      have hmCtx := hReP stO _ mlO (by framecalc using hSpP)
      have hcsOWf : csO.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hmCtx : (CaCtxFullAt L ctx stO arO csO ⋆ _) mlO)).1
      refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stO, arO, csO, cVal, _, hStepO.1, hStepO.2.2.1, hDenCO,
        by framecalc using hmCtx, fun arS mS harS hExtS hmS => ?_⟩
      dsimp only; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
      have hStepS := CaStep.trans hStepO (CaStep.of_arena hStepO.1 harS hExtS)
      have hDenPc : caDen csO.toRef (.rat (cVal : Rat)) = some (CReal.ofRat (cVal : Rat), 0) := by
        simp [caDen]
      have hcNzC : (CReal.ofRat (cVal : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
        have h0 := (CReal.ofRat_inj (p := (cVal : Rat)) (q := 0)).mp (congrArg Prod.fst h)
        rw [← Rat.intCast_zero] at h0
        have := Rat.intCast_inj.mp h0; omega
      have hExtPre : (CaCtxFullAt L ctx stO arS csO ⋆ cell64 eslot wEO ⋆
          CaReadPre L stO csO pc (.rat (cVal : Rat))
            (CaFullAt stO pc (.rat (cVal : Rat)) ⋆ CaFullAt stO accPtr accO ⋆
             cell64 remSlot rHO ⋆ CaFullSlot lg ⋆ R)) mS := by
        obtain ⟨mCA, mO, hu, hd, hCA, hO⟩ := sep_iff.mp (by framecalc using hmS :
          ((CaCtxFullAt L ctx stO arS csO ⋆ cell64 eslot wEO) ⋆
            (CaFullAt stO pc (.rat (cVal : Rat)) ⋆ CaFullAt stO accPtr accO ⋆
             cell64 remSlot rHO ⋆ CaFullSlot lg ⋆ R)) mS)
        have hRead : CaReadPre L stO csO pc (.rat (cVal : Rat))
            (CaFullAt stO pc (.rat (cVal : Rat)) ⋆ CaFullAt stO accPtr accO ⋆
             cell64 remSlot rHO ⋆ CaFullSlot lg ⋆ R) mO :=
          ⟨Or.inl (caFullAt_to_caReads (R := CaFullAt stO accPtr accO ⋆
            cell64 remSlot rHO ⋆ CaFullSlot lg ⋆ R) (by framecalc using hO)), hO⟩
        have hSep := sep_iff.mpr ⟨mCA, mO, hu, hd, hCA, hRead⟩
        framecalc using hSep
      refine wp_call_spec hExtU ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stO, arS, csO, wEO, .rat (cVal : Rat), (CReal.ofRat (cVal : Rat), 0), _,
        hStepS.1, harS, Or.inr (Or.inl rfl), trivial, caFieldScale_zero hcsOWf, hDenPc, hExtPre,
        fun rcE arE csE eIdx mE hrcE harE hExtAE hExtCE hCQE hLNE => ?_⟩
      have hStepE := CaStep.trans hStepS ⟨hStepS.1, PoolState.Extends.refl stO, harE, hExtAE,
        hExtCE, hCQE, fun hLN => hLNE hLN (fun _ => hcNzC)⟩
      dsimp only; refine ⟨fun h1E ⟨eEnt, hGetE, hKindE⟩ hmE => ?_, fun h0E hmE => ?_⟩
      · subst h1E; fbranch hbadE _hokE; · exact absurd hbadE (by decide)
        wp_unfold
        refine ⟨BitVec.ofNat 64 eIdx, loadVal_cell64 (by framecalc using hmE), ?_⟩
        refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stO, arE, csE, _, hStepE.1, harE, by framecalc using hmE,
          fun rcG stG arG csG lgG mG hrcG hStepG hExtsG => ?_⟩
        have hStepEG := CaStep.trans hStepE hStepG
        dsimp only; refine ⟨fun h1G hwfG hscG hDenG hmG => ?_, fun h0G hmG => ?_⟩
        · subst h1G; fbranch hbadG _hokG; · exact absurd hbadG (by decide)
          have hcsEWf : csE.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hmE : (CaCtxFullAt L ctx stO arE csE ⋆ _) mE)).1
          have heIdxLt : eIdx < csE.exts.length := by
            cases hlt : decide (eIdx < csE.exts.length)
            · exfalso
              have hge : csE.exts.length ≤ eIdx := by simp at hlt; omega
              rw [List.getElem?_eq_none hge] at hGetE; cases hGetE
            · simpa using hlt
          have heIdxNat : (BitVec.ofNat 64 eIdx).toNat = eIdx := by
            have h1 := hcsEWf.1.2.2.2.2.1; have h2 := hcsEWf.2.1
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hDenLgG : caDen csG.toRef lgG = some (cLog (CReal.ofRat (cVal : Rat)), 0) := by
            rw [hDenG eEnt (by rw [hExtsG, heIdxNat]; exact hGetE), hKindE]
            have heq44 : (4 : BitVec 64) = 4#64 := rfl
            have hne43 : ¬ ((4#64 : BitVec 64) = 3#64) := by decide
            simp only [heq44, hne43, ↓reduceIte, CaExtKind.denote]
            have hcp : (0 : CReal) < CReal.ofRat (cVal : Rat) :=
              (cReal_ofRat_lt_iff 0 (cVal : Rat)).mpr (by
                have : ((0 : Int) : Rat) < (cVal : Rat) := Rat.intCast_lt_intCast.mpr (by omega)
                simpa using this)
            rw [hT.caComplexLog_real_pos hcp]
          have hMulPre : (CaCtxFullAt L ctx stG arG csG ⋆
              CaUnaryPre L stG csG lg lg lgG
                (CaFullAt stO pc (.rat (cVal : Rat)) ⋆ CaFullAt stO accPtr accO ⋆
                 cell64 remSlot rHO ⋆ cell64 eslot (BitVec.ofNat 64 eIdx) ⋆ R)) mG := by
            obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmG :
              (CaCtxFullAt L ctx stG arG csG ⋆ (CaFullAt stG lg lgG ⋆
                (CaFullAt stO pc (.rat (cVal : Rat)) ⋆ CaFullAt stO accPtr accO ⋆
                 cell64 remSlot rHO ⋆ cell64 eslot (BitVec.ofNat 64 eIdx) ⋆ R))) mG)
            exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caLog_fullAt_to_unaryPre_self hO⟩
          refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stG, arG, csG, lgG, _, hStepEG.1, hStepEG.2.2.1, hwfG, trivial, hMulPre,
            fun rcM stM arM csM lgM mM hrcM hStepM => ?_⟩
          have hStepEM := CaStep.trans hStepEG hStepM
          dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ hmM => ?_, fun h0M hmM => ?_⟩
          · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
            have hscM1 := hscM hscG
            have hDenM' : caDen csM.toRef lgM =
                some (CReal.ofRat (sign.toInt : Rat) * cLog (CReal.ofRat (cVal : Rat)), 0) := by
              have hcGt1 : (1 : Rat) < (cVal : Rat) := by
                have : ((1 : Int) : Rat) < (cVal : Rat) := Rat.intCast_lt_intCast.mpr hcValGt1
                simpa using this
              rw [hDenM _ hDenLgG (fun _ =>
                ⟨fun h => cLog_ne_zero_of_one_lt hT hcGt1 (congrArg Prod.fst h), hscG⟩)]
              apply congrArg some
              apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
            have hPoolOM := PoolState.Extends.trans hStepG.2.1 hStepM.2.1
            have hmMAcc := sep_mono (P' := CaFullAt stM accPtr accO)
              (fun _ h => CaFullAt.mono hPoolOM h)
              (by framecalc using hmM : (CaFullAt stO accPtr accO ⋆ _) mM)
            have hAddPre : (CaCtxFullAt L ctx stM arM csM ⋆
                CaBinPre L stM csM accPtr accPtr lg accO lgM
                  (CaFullAt stM lg lgM ⋆ CaFullAt stO pc (.rat (cVal : Rat)) ⋆
                   cell64 remSlot rHO ⋆ cell64 eslot (BitVec.ofNat 64 eIdx) ⋆ R)) mM := by
              obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmMAcc :
                (CaCtxFullAt L ctx stM arM csM ⋆ (CaFullAt stM accPtr accO ⋆
                  (CaFullAt stM lg lgM ⋆ CaFullAt stO pc (.rat (cVal : Rat)) ⋆
                   cell64 remSlot rHO ⋆ cell64 eslot (BitVec.ofNat 64 eIdx) ⋆ R))) mM)
              exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
                caFullAt_caReads_to_binPre_self (L := L) (st := stM) (cs := csM) hO (fun _ hR =>
                  caFullAt_to_caReads (R := CaFullAt stO pc (.rat (cVal : Rat)) ⋆
                    cell64 remSlot rHO ⋆ cell64 eslot (BitVec.ofNat 64 eIdx) ⋆ R)
                    (by framecalc using hR))⟩
            have hExtOM := CaCtxState.Extends.trans hExtCE
              (CaCtxState.Extends.trans hStepG.2.2.2.2.1 hStepM.2.2.2.2.1)
            have hwfAccM := caElemWf_mono_ctx hExtOM hwfO
            refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stM, arM, csM, accO, lgM, _, hStepEM.1, hStepEM.2.2.1, hwfAccM, hwfM,
              hAddPre, fun rcA stA arA csA accA mA hrcA hStepA => ?_⟩
            have hStepEA := CaStep.trans hStepEM hStepA
            dsimp only; refine ⟨fun h1A hwfA hscA hDenA _ hmA => ?_, fun h0A hmA => ?_⟩
            · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
              refine hJret mA ⟨stA, arA, csA, accA, _, hStepEA, hwfA,
                fun hsc0 =>
                  hscA (by rw [caFieldScale_elem_mono hcsOWf hExtOM hwfO]; exact hScO hsc0) hscM1,
                fun hsc0 za hza => ?_, by framecalc using hmA⟩
              have hscAccM : caFieldScale csM (caElemFieldIdx accO) = 1 := by
                rw [caFieldScale_elem_mono hcsOWf hExtOM hwfO]; exact hScO hsc0
              have hAccDenM := caDen_mono_ctx hcsOWf hExtOM (hDenAccO hsc0 za hza)
              rw [hDenA (caFieldCompatible_of_scale_one hscAccM hscM1) _ _ hAccDenM hDenM' trivial]
              apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
            · subst h0A; fbranch _hokA hbadA
              · wp_unfold; exact hFail stA arA csA _ mA hStepEA (by framecalc using hmA)
              · exact absurd rfl hbadA
          · subst h0M; fbranch _hokM hbadM
            · wp_unfold
              have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
                (by framecalc using hmM : (CaFullAt stO accPtr accO ⋆ _) mM)
              exact hFail stM arM csM _ mM hStepEM (by framecalc using s1)
            · exact absurd rfl hbadM
        · subst h0G; fbranch _hokG hbadG
          · wp_unfold
            have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hmG : (CaFullAt stO accPtr accO ⋆ _) mG)
            exact hFail stG arG csG _ mG hStepEG (by framecalc using s1)
          · exact absurd rfl hbadG
      · subst h0E; fbranch _hokE hbadE
        · wp_unfold
          have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hmE : (CaFullAt stO accPtr accO ⋆ _) mE)
          exact hFail stO arE csE _ mE hStepE (by framecalc using s1)
        · exact absurd rfl hbadE
    · -- `cVal ≤ 1` -> `cVal = 1`, `cLog 1 = 0`, jump directly to `Jret`!
      have hcEq1 : cVal = 1 := by
        have : ¬ (1 < cVal) := fun h => by
          have := cmpInt64_gt_zero_iff_tl.mpr h; omega
        omega
      have hmCtx := hReP stO _ mlO (by framecalc using hSpP)
      refine hJret mlO ⟨stO, arO, csO, accO, _, hStepO, hwfO, hScO, fun hsc0 za hza => ?_,
        by framecalc using hmCtx⟩
      rw [hDenAccO hsc0 za hza, hcEq1, show ((1 : Int) : Rat) = 1 from rfl, cLog_one_tl hT]
      apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
  · -- Loop guard: `p ≤ 10000` and `bi_cmp(pool, cur, BI_ONE) > 0`
    have hpNat : (BitVec.ofNat 64 p).toNat = p := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    fbranch hpLeB hpGtB
    rotate_left; · exact hJexit mlO rfl
    have hpLe10000 : p ≤ 10000 := by
      rw [hpNat, show (10000 : BitVec 64).toNat = 10000 from rfl] at hpLeB; exact hpLeB
    obtain ⟨Fp, hSpP, hMoP, hReP⟩ := caCtxFullAt_split_pool (by framecalc using hmlO :
      (CaCtxFullAt L ctx stO arO csO ⋆ _) mlO)
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stO, cVal, 1, _, hStepO.1, hDenCO, bigInt_denotes_one_tl stO,
      by framecalc using hSpP, ?_⟩
    wp_unfold
    fbranch hcGt hcLe1
    rotate_left; · exact hJexit mlO rfl
    have hcValGt1 : 1 < cVal := cmpInt64_gt_zero_iff_tl.mp hcGt
    -- `ph = bi_from_i64(pool, p)`
    refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
    refine ⟨stO, _, hStepO.1, by framecalc using hSpP, fun ph st1 m1 hst1 hExt1 hRes1 hm1 => ?_⟩
    have hStep1 := CaStep.trans hStepO (CaStep.of_pool ⟨hst1, hExt1⟩ hStepO.2.2.1)
    have hm1F := sep_mono (P' := Fp st1) (fun _ h => hMoP stO st1 _ hExt1 h)
      (by framecalc using hm1 : (Fp stO ⋆ _) m1)
    have hm1Acc := sep_mono (P' := CaFullAt st1 accPtr accO) (fun _ h => CaFullAt.mono hExt1 h)
      (by framecalc using hm1F : (CaFullAt stO accPtr accO ⋆ _) m1)
    dsimp only; fbranch hph0 hphNz
    · wp_unfold
      have hm1Ctx := hReP st1 _ m1 (by framecalc using hm1Acc)
      have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hm1Ctx : (CaFullAt st1 accPtr accO ⋆ _) m1)
      exact hFail st1 arO csO _ m1 hStep1 (by framecalc using s1)
    · rcases hRes1 with h0 | hDenPh
      · exact absurd h0 hphNz
      · have hpToInt : (BitVec.ofNat 64 p).toInt = (p : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]
          split <;> omega
        rw [hpToInt] at hDenPh
        -- `q = bi_divmod(pool, cur, ph, rem_slot)`
        have hremNz64 : remSlot ≠ 0#64 := hremNz
        have hOptRem1 : (BiPool.At L.poolPtr st1 ⋆ optCell64 remSlot rHO ⋆
            (Fp st1 ⋆ CaFullAt st1 accPtr accO ⋆ cell64 eslot wEO ⋆
             CaFullSlot pc ⋆ CaFullSlot lg ⋆ R)) m1 := by
          have s1 := sep_mono (P' := optCell64 remSlot rHO)
            (fun _ h => by simp [optCell64, hremNz64]; exact h)
            (by framecalc using hm1Acc : (cell64 remSlot rHO ⋆ _) m1)
          framecalc using s1
        refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, cVal, (p : Int), rHO, _, hst1, BigInt.Denotes.mono hExt1 hDenCO, hDenPh,
          hOptRem1, fun qH rH st2 m2 hst2 hExt2 hRes2 hm2 => ?_⟩
        have hStep2 := CaStep.trans hStep1 (CaStep.of_pool ⟨hst2, hExt2⟩ hStepO.2.2.1)
        have hm2Rem := sep_mono (P' := cell64 remSlot rH)
          (fun _ h => by simp [optCell64, hremNz64] at h; exact h)
          (by framecalc using hm2 : (optCell64 remSlot rH ⋆ _) m2)
        have hm2F := sep_mono (P' := Fp st2) (fun _ h => hMoP st1 st2 _ hExt2 h)
          (by framecalc using hm2Rem : (Fp st1 ⋆ _) m2)
        have hm2Acc := sep_mono (P' := CaFullAt st2 accPtr accO) (fun _ h => CaFullAt.mono hExt2 h)
          (by framecalc using hm2F : (CaFullAt st1 accPtr accO ⋆ _) m2)
        have hm2Ctx := hReP st2 _ m2 (by framecalc using hm2Acc)
        dsimp only; fbranch hq0 hqNz
        · wp_unfold
          have s1 := sep_mono (P' := CaFullSlot accPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hm2Ctx : (CaFullAt st2 accPtr accO ⋆ _) m2)
          exact hFail st2 arO csO _ m2 hStep2 (by framecalc using s1)
        · rcases hRes2 with h0 | ⟨_, hDenQ2, hDenR2⟩
          · exact absurd h0 hqNz
          · -- Join `Jstep` (`[i64, i64]` `(cur', q')`): advance `p` and jump back to `Jo`!
            refine wp_join_state (α := BitVec 64 × BitVec 64 × Int × PoolState × ArenaState ×
                CaCtxState × CaElemRef × BitVec 64 × BitVec 64)
              (fun s => (s.1, s.2.1, ()))
              (fun ⟨cH', _, cV', st', ar', cs', acc', rH', wE'⟩ mS =>
                CaStep st st' ar ar' cs cs' ∧ CaElemWf cs' acc' ∧
                1 ≤ cV' ∧ cV' ≤ n ∧ BigInt.Denotes st' cH' cV' ∧
                (caFieldScale cs (caElemFieldIdx acc0) = 1 →
                  caFieldScale cs' (caElemFieldIdx acc') = 1) ∧
                (caFieldScale cs (caElemFieldIdx acc0) = 1 →
                  ∀ za : CComplex, caDen cs.toRef acc0 = some za →
                    caDen cs'.toRef acc' = some (CComplex.cAdd za
                      (CReal.ofRat (sign.toInt : Rat) *
                        (cLog (CReal.ofRat (n : Rat)) - cLog (CReal.ofRat (cV' : Rat))), 0))) ∧
                (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' accPtr acc' ⋆
                  cell64 remSlot rH' ⋆ cell64 eslot wE' ⋆
                  CaFullSlot pc ⋆ CaFullSlot lg ⋆ R) mS)
              (fun _ ⟨cH', _, cV', st', ar', cs', acc', rH', wE'⟩ mS
                ⟨hSt', hwf', hc1', hcLe', hDen', hSc', hDenA', hmS⟩ => ?_)
              (fun Jstep hJstep => ?_)
            · -- Inside `Jstep`: `p_next = (p == 2) ? 3 : p + 2`, then `ihO`!
              wp_unfold
              refine wp_join_state1 (t := i64) (α := Nat) (fun pN => BitVec.ofNat 64 pN)
                (fun pN mP => mP = mS ∧ p < pN ∧ 2 ≤ pN ∧ pN ≤ 10002)
                (fun _ pN mP ⟨hmP, hpLtN, hp2N, hpLeN⟩ => by
                  cases hmP; wp_unfold
                  exact ihO (cH', pN, cV', st', ar', cs', acc', rH', wE') mS
                    (by dsimp only; omega)
                    ⟨hp2N, hpLeN, hc1', hcLe', hSt', hwf', hDen', hSc', hDenA'⟩
                    (by dsimp only [MemO]; framecalc using hmS))
                (fun Jp hJp => by
                  fbranch hp2' hpNe2'
                  · have hpEq2 : p = 2 := by
                      have h1 := congrArg BitVec.toNat hp2'
                      rw [hpNat, show (2 : BitVec 64).toNat = 2 from rfl] at h1; exact h1
                    exact hJp 3 mS ⟨rfl, by omega, by decide, by decide⟩
                  · wp_unfold
                    have hAdd2 : BitVec.ofNat 64 p + 2 = BitVec.ofNat 64 (p + 2) := by
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                        show (2 : BitVec 64).toNat = 2 from rfl,
                        Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : p + 2 < 2 ^ 64)]
                    rw [hAdd2]
                    exact hJp (p + 2) mS ⟨rfl, by omega, by omega, by omega⟩)
            · -- Check `*rem_slot == BI_ZERO`
              wp_unfold
              refine ⟨rH, loadVal_cell64 (by framecalc using hm2Ctx), ?_⟩
              fbranch hr1 hrNe1
              · refine caLogAddPosInt_inner_wp
                  (m0 := m2) Γ hT hDivMod hLog2 hSetZ hExtU hSetGen hMulSi hAdd
                  hStep2 hwfO hSign hremNz64 hp2 hpLe10000 hnPos
                  (BigInt.Denotes.mono hStep2.2.1 hDenN0) hcValGt1 hcLeN
                  (BigInt.Denotes.mono (PoolState.Extends.trans hExt1 hExt2) hDenCO)
                  (BigInt.Denotes.mono hExt2 hDenPh) hDenQ2 (hDenR2 hremNz64).2 hScO hDenAccO
                  (by framecalc using hm2Ctx) hFail
                  (fun cH' qH' cV' st' ar' cs' acc' rH' wE' m' hSt' hwf' hc1' hcLe' hDen'
                      hSc' hDenA' hm' =>
                    hJstep (cH', qH', cV', st', ar', cs', acc', rH', wE') m'
                      ⟨hSt', hwf', hc1', hcLe', hDen', hSc', hDenA', hm'⟩)
              · exact hJstep (cH, qH, cVal, st2, arO, csO, accO, rH, wEO) m2
                  ⟨hStep2, hwfO, hc1, hcLeN,
                   BigInt.Denotes.mono (PoolState.Extends.trans hExt1 hExt2) hDenCO,
                   hScO, hDenAccO, by framecalc using hm2Ctx⟩

#assert_std3 ca_log_add_pos_int_wp

end

end LeanQbe.T.Examples.Flint.Proofs
