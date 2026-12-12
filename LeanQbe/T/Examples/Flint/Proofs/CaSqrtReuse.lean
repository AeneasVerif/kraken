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
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for `ca_sqrt` & `ca_abs` (`Flint/Proofs/CaSqrtMain.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fns 42–43 of `Flint/Src/Ca.lean`.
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

/-! ## 1. Shared Helpers (`caSqrt_sden_readable`, `caFullAt_load_fields_sm`, etc.) -/

theorem mem_of_memSub_sm {m1 m2 : Mem 64} {a : BitVec 64}
    (h : memSub m1 m2) (ha : a ∈ m1) : a ∈ m2 := by
  have his := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha
  cases hv : m1[a]? with
  | none => simp [hv] at his
  | some v => exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h a v hv]; rfl)

private theorem memSub_union_both_sm {m1 m2 m : Mem 64}
    (h1 : memSub m1 m) (h2 : memSub m2 m) : memSub (m1.union m2) m := fun k v hkv => by
  rw [union_eq, getElem?_union] at hkv
  cases h2k : m2[k]? with
  | some v2 => simp [h2k] at hkv; exact h2 k v (by rw [h2k, hkv])
  | none => simp [h2k] at hkv; exact h1 k v hkv

private theorem bigInt_denotes_zero_iff_sm {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

private theorem bigInt_denotes_one_iff_sm {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 3#64 ↔ z = 1 := by
  constructor
  · intro heq; subst heq
    rcases hd with ⟨hInl, hEnc⟩ | ⟨_, _, hEv, _⟩
    · unfold isInlineInt at hInl; unfold encodeInline at hEnc
      have h1 := congrArg BitVec.toInt hEnc
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at h1
      have h3 : (3#64 : BitVec 64).toInt = 3 := by decide
      omega
    · exact absurd hEv (by decide)
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

private theorem cmpInt64_eq_zero_iff_sm {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64; split
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · split
    · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem mpolyIsCanonical_one_sm (nv : Nat) :
    mpolyIsCanonical ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ :=
  ⟨fun t ht => by simp at ht; subst ht; exact ⟨by simp, by simp⟩,
   by simp [mpolyTermsSorted]⟩

private theorem mpolyQIsCanonical_over_one_sm {P : FmpzMpoly} (hCan : mpolyIsCanonical P) :
    mpolyQIsCanonical ⟨P, ⟨P.nvars, [⟨1, List.replicate P.nvars 0⟩]⟩⟩ :=
  ⟨rfl, hCan, mpolyIsCanonical_one_sm P.nvars, by simp, fun _ => rfl, by simp⟩

theorem caFieldArrayAt_split_sm {st : PoolState} {p : BitVec 64} {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaFieldArrayAt] at h1
  exact ⟨_, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0⟩

theorem caExtArrayAt_split_sm {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ F) m := by
  have hsp : es = es.take i ++ (es[i]'hi) :: es.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaExtArrayAt] at h1
  exact ⟨_, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0⟩

theorem bv64_mul_96_sm (n : Nat) :
    BitVec.ofNat 64 n * 96 = BitVec.ofNat 64 (96 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96 : BitVec 64).toNat = 96 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_mul_224_sm (n : Nat) :
    BitVec.ofNat 64 n * 224 = BitVec.ofNat 64 (224 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (224 : BitVec 64).toNat = 224 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem caSqrt_fmpzMpolyAt_rehead {st : PoolState} {pSrc pDst cPtr ePtr : BitVec 64}
    {P : FmpzMpoly} {alloc : Nat} {mHdr mSrc : Mem 64}
    (hDisj : mHdr.inter mSrc = ∅) (hSrc : FmpzMpolyReads st mSrc pSrc P)
    (hLdC : loadVal mSrc i64 pSrc = some cPtr)
    (hLdE : loadVal mSrc i64 (pSrc + 8#64) = some ePtr)
    (hLdA : loadVal mSrc i64 (pSrc + 24#64) = some (BitVec.ofNat 64 alloc))
    (hHdr : (cell64 pDst cPtr ⋆ cell64 (pDst + 8#64) ePtr ⋆
             cell64 (pDst + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
             cell64 (pDst + 24#64) (BitVec.ofNat 64 alloc) ⋆
             cell64 (pDst + 32#64) (BitVec.ofNat 64 P.nvars)) mHdr) :
    FmpzMpolyReads st (mHdr.union mSrc) pDst P := by
  obtain ⟨mS, hSubS, cP, eP, hs, cTail, eTail, hCan, hU32, hLen, hAllocLt, hETLen, hDen, hCells⟩ :=
    hSrc
  have hC : cP = cPtr := Option.some.inj
    ((loadVal_of_memSub hSubS
      (loadVal_cell64 (by framecalc using hCells : (cell64 pSrc cP ⋆ _) mS))).symm.trans hLdC)
  have hE : eP = ePtr := Option.some.inj
    ((loadVal_of_memSub hSubS
      (loadVal_cell64 (by framecalc using hCells : (cell64 (pSrc + 8#64) eP ⋆ _) mS))).symm.trans
        hLdE)
  have hA : BitVec.ofNat 64 (hs.length + cTail.length) = BitVec.ofNat 64 alloc := Option.some.inj
    ((loadVal_of_memSub hSubS (loadVal_cell64 (by framecalc using hCells :
      (cell64 (pSrc + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆ _) mS))).symm.trans
        hLdA)
  subst hC; subst hE
  obtain ⟨mArr, mH0, huA, hdA, hArr, _⟩ := sep_iff.mp (by framecalc using hCells :
    ((array64 cP (hs ++ cTail) ⋆ array (t := i32) eP (mpolyEncodeExps P.terms ++ eTail)) ⋆ _) mS)
  have hSubArr : memSub mArr mSrc := memSub_trans (by rw [← huA]; exact memSub_union_left hdA) hSubS
  have hDisjHA : mHdr.inter mArr = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    exact (eq_empty_iff_forall_not_mem.mp hDisj a)
      (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, mem_of_memSub_sm hSubArr ha.2⟩)
  refine ⟨mHdr.union mArr, memSub_union_both_sm (memSub_union_left hDisj)
    (memSub_trans hSubArr memSub_union_right), cP, eP, hs, cTail, eTail,
    hCan, hU32, hLen, hAllocLt, hETLen, hDen, ?_⟩
  rw [← hA] at hHdr
  have ht := sep_iff.mpr ⟨mHdr, mArr, rfl, hDisjHA, hHdr, hArr⟩
  framecalc using ht

/-- Build `CaReadable` for shallow-aliased `scale` (`scale->mq.num = x->mq.den`, `scale->mq.den =
1`)
from `x : .mpolyQ fi Nx Dx` across ALL 3 `CaReadable` disjuncts! -/
private theorem caSqrt_sden_readable {L : CaCtxLayout} {ctxPtr xPtr scPtr cPtr ePtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {fi alloc : Nat} {Nx Dx : FmpzMpoly} {R FOut F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆
           cell64 scPtr (BitVec.ofNat 64 fi) ⋆ cell64 (scPtr + 8#64) 0#64 ⋆
           BigRat.AtRat st (scPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (scPtr + 32#64) ⋆
           cell64 (scPtr + 64#64) cPtr ⋆ cell64 (scPtr + 72#64) ePtr ⋆
           cell64 (scPtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
           cell64 (scPtr + 88#64) (BitVec.ofNat 64 alloc) ⋆
           cell64 (scPtr + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
           FmpzMpolyAt st (scPtr + 104#64) ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ ⋆
           CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R ⋆ F) m)
    (hCanD : mpolyIsCanonical Dx)
    (hLdC : loadVal m i64 (xPtr + 104#64) = some cPtr)
    (hLdE : loadVal m i64 (xPtr + 112#64) = some ePtr)
    (hLdA : loadVal m i64 (xPtr + 128#64) = some (BitVec.ofNat 64 alloc)) :
    ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆
      CaReadPre L st cs scPtr (.mpolyQ fi Dx ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩)
        (cell64 scPtr (BitVec.ofNat 64 fi) ⋆ cell64 (scPtr + 8#64) 0#64 ⋆
         BigRat.AtRat st (scPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (scPtr + 32#64) ⋆
         cell64 (scPtr + 64#64) cPtr ⋆ cell64 (scPtr + 72#64) ePtr ⋆
         cell64 (scPtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
         cell64 (scPtr + 88#64) (BitVec.ofNat 64 alloc) ⋆
         cell64 (scPtr + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
         FmpzMpolyAt st (scPtr + 104#64) ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ ⋆
         CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R ⋆ F)) m := by
  let P1 : FmpzMpoly := ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩
  let Rest : Mem 64 → Prop :=
    cell64 scPtr (BitVec.ofNat 64 fi) ⋆ cell64 (scPtr + 8#64) 0#64 ⋆
    BigRat.AtRat st (scPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (scPtr + 32#64) ⋆
    cell64 (scPtr + 64#64) cPtr ⋆ cell64 (scPtr + 72#64) ePtr ⋆
    cell64 (scPtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
    cell64 (scPtr + 88#64) (BitVec.ofNat 64 alloc) ⋆
    cell64 (scPtr + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
    FmpzMpolyAt st (scPtr + 104#64) P1 ⋆
    CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R ⋆ F
  obtain ⟨mCtx, mRest, huCR, hdCR, hCtx, hRest⟩ := sep_iff.mp
    (by dsimp only [Rest]; framecalc using hm : ((CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) ⋆ Rest) m)
  have hRest' : (cell64 scPtr (BitVec.ofNat 64 fi) ⋆ cell64 (scPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (scPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (scPtr + 32#64) ⋆
      cell64 (scPtr + 64#64) cPtr ⋆ cell64 (scPtr + 72#64) ePtr ⋆
      cell64 (scPtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
      cell64 (scPtr + 88#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (scPtr + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
      FmpzMpolyAt st (scPtr + 104#64) P1 ⋆
      CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R ⋆ F) mRest := hRest
  obtain ⟨mSN, mZF, huSZ, hdSZ, hSN, hZF⟩ := sep_iff.mp (by framecalc using hRest' :
    ((cell64 scPtr (BitVec.ofNat 64 fi) ⋆ cell64 (scPtr + 8#64) 0#64 ⋆
      BigRat.AtRat st (scPtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (scPtr + 32#64) ⋆
      cell64 (scPtr + 64#64) cPtr ⋆ cell64 (scPtr + 72#64) ePtr ⋆
      cell64 (scPtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
      cell64 (scPtr + 88#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (scPtr + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
      FmpzMpolyAt st (scPtr + 104#64) P1) ⋆
     (CaReadPre L st cs xPtr (.mpolyQ fi Nx Dx) R ⋆ F)) mRest)
  obtain ⟨mZ, mF, huZF, hdZF, ⟨hRdZ, _⟩, _⟩ := sep_iff.mp hZF
  have hldFi : loadVal mRest i64 scPtr = some (BitVec.ofNat 64 fi) :=
    loadVal_cell64 (by framecalc using hRest')
  have hldSp : loadVal mRest i64 (scPtr + 8#64) = some 0#64 :=
    loadVal_cell64 (by framecalc using hRest')
  have hldRat : ∃ qn qd, loadVal mRest i64 (scPtr + 16#64) = some qn ∧
      loadVal mRest i64 (scPtr + 24#64) = some qd := by
    obtain ⟨mRat, mOR, huR, hdR, ⟨qn, qd, hRC, _, _⟩, hOR⟩ := sep_iff.mp
      (by framecalc using hRest' : (BigRat.AtRat st (scPtr + 16#64) 0 ⋆ _) mRest)
    have hF1 := sep_iff.mpr ⟨mRat, mOR, huR, hdR, hRC, hOR⟩
    refine ⟨qn, qd, loadVal_cell64 (by framecalc using hF1), ?_⟩
    have h2 :=
      loadVal_cell64 (by framecalc using hF1 : (cell64 (scPtr + 16#64 + 8#64) qd ⋆ _) mRest)
    rwa [show scPtr + 16#64 + 8#64 = scPtr + 24#64 by rw [BitVec.add_assoc]; rfl] at h2
  have hDenR : FmpzMpolyReads st mRest (scPtr + 104#64) P1 := by
    obtain ⟨mP1, mO1, hu1, hd1, hP1, _⟩ := sep_iff.mp
      (by framecalc using hRest' : (FmpzMpolyAt st (scPtr + 104#64) P1 ⋆ _) mRest)
    exact ⟨mP1, by rw [← hu1]; exact memSub_union_left hd1, hP1⟩
  obtain ⟨mNH, mNO, huNH, hdNH, hNH, _⟩ := sep_iff.mp (by framecalc using hSN :
    ((cell64 (scPtr + 64#64) cPtr ⋆ cell64 (scPtr + 72#64) ePtr ⋆
      cell64 (scPtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
      cell64 (scPtr + 88#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (scPtr + 96#64) (BitVec.ofNat 64 Dx.nvars)) ⋆ _) mSN)
  have hNH' : (cell64 (scPtr + 64#64) cPtr ⋆ cell64 (scPtr + 64#64 + 8#64) ePtr ⋆
      cell64 (scPtr + 64#64 + 16#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
      cell64 (scPtr + 64#64 + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (scPtr + 64#64 + 32#64) (BitVec.ofNat 64 Dx.nvars)) mNH := by
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide,
      show (64#64 : BitVec 64) + 16#64 = 80#64 by decide,
                                                    show (64#64 : BitVec 64) + 24#64 =
                                                      88#64 by decide,
      show (64#64 : BitVec 64) + 32#64 = 96#64 by decide] using hNH
  have hSubNH_SN : memSub mNH mSN := by rw [← huNH]; exact memSub_union_left hdNH
  have hSubSN_Rest : memSub mSN mRest := by rw [← huSZ]; exact memSub_union_left hdSZ
  have hSubNH_Rest : memSub mNH mRest := memSub_trans hSubNH_SN hSubSN_Rest
  have hSubZ_ZF : memSub mZ mZF := by rw [← huZF]; exact memSub_union_left hdZF
  have hSubZF_Rest : memSub mZF mRest := by rw [← huSZ]; exact memSub_union_right
  have hSubZ_Rest : memSub mZ mRest := memSub_trans hSubZ_ZF hSubZF_Rest
  have hDisjNH_Z : mNH.inter mZ = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
    exact (eq_empty_iff_forall_not_mem.mp hdSZ a)
      (by rw [inter_eq, mem_inter_iff]; exact
        ⟨mem_of_memSub_sm hSubNH_SN ha.1, mem_of_memSub_sm hSubZ_ZF ha.2⟩)
  have hSubZ_m : memSub mZ m := memSub_trans hSubZ_Rest (by rw [← huCR]; exact memSub_union_right)
  have hAdd64_40 : xPtr + 64#64 + 40#64 = xPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
  have hRdSN : CaReadable L st cs mRest scPtr (.mpolyQ fi Dx P1) := by
    rcases hRdZ with hRd | ⟨aidx, haLt, hPtrEq, hArgGet⟩ | hSh
    · -- Case 1: `xPtr` was `CaReads` -> `scPtr` is `CaReads`!
      have hDxRd : FmpzMpolyReads st mZ (xPtr + 104#64) Dx := by
        simpa only [hAdd64_40] using hRd.2.2.2.2.2
      have hC0 : loadVal mZ i64 (xPtr + 104#64) = some cPtr := by
        obtain ⟨mS, hS, cP', _, _, _, _, _, _, _, _, _, _, hC⟩ := hDxRd
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (xPtr + 104#64) cP' ⋆ _) mS))
        rw [Option.some.inj ((loadVal_of_memSub hSubZ_m hv).symm.trans hLdC)] at hv; exact hv
      have hE0 : loadVal mZ i64 (xPtr + 104#64 + 8#64) = some ePtr := by
        obtain ⟨mS, hS, _, eP', _, _, _, _, _, _, _, _, _, hC⟩ := hDxRd
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (xPtr + 104#64 + 8#64) eP' ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubZ_m hv
        rw [show xPtr + 104#64 + 8#64 = xPtr + 112#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdE)] at hv; exact hv
      have hA0 : loadVal mZ i64 (xPtr + 104#64 + 24#64) = some (BitVec.ofNat 64 alloc) := by
        obtain ⟨mS, hS, _, _, hs, cT, _, _, _, _, _, _, _, hC⟩ := hDxRd
        have hv := loadVal_of_memSub hS (loadVal_cell64 (by framecalc using hC :
          (cell64 (xPtr + 104#64 + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubZ_m hv
        rw [show xPtr + 104#64 + 24#64 = xPtr + 128#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdA)] at hv; exact hv
      have hNumM := caSqrt_fmpzMpolyAt_rehead hDisjNH_Z hDxRd hC0 hE0 hA0 hNH'
      have hSubU : memSub (mNH.union mZ) mRest := memSub_union_both_sm hSubNH_Rest hSubZ_Rest
      obtain ⟨mS, hS, hAt⟩ := hNumM
      exact Or.inl ⟨hldFi, hldSp, hldRat, mpolyQIsCanonical_over_one_sm hCanD,
        ⟨mS, memSub_trans hS hSubU, hAt⟩,
        by
          simpa only
            [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using hDenR⟩
    -- Case 2: `xPtr` was `CaExtArgReads` at `aidx` -> `scPtr` is `CaShallowArgReads` with `P = Dx`!
    ·
      refine Or.inr (Or.inr ⟨fi, aidx, Nx, Dx, Dx, haLt, hArgGet, Or.inr rfl, rfl,
        hldFi, hldSp, hldRat, mpolyQIsCanonical_over_one_sm hCanD, hDenR, fun hDisjSnap => ?_⟩)
      obtain ⟨_, hUnpCtx⟩ :=
        caCtxFullAt_unpack (by framecalc using hCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ FOut) mCtx)
      obtain ⟨hSubSnapCtx, hArgFull⟩ := caArgArrayAt_extract_snap haLt
        (by framecalc using hUnpCtx : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
      have hArgEq : cs.args[aidx]'haLt = .mpolyQ fi Nx Dx :=
        Option.some.inj ((List.getElem?_eq_getElem haLt).symm.trans hArgGet)
      rw [hArgEq] at hArgFull
      have hArgRd : CaReads st (cs.argSnap aidx) (L.argsPtr + BitVec.ofNat 64 (144 * aidx))
        (.mpolyQ fi Nx Dx) :=
        caFullAt_to_caReads (R := emp) (by framecalc using hArgFull)
      rw [← hPtrEq] at hArgRd
      have hDxRd : FmpzMpolyReads st (cs.argSnap aidx) (xPtr + 104#64) Dx := by
        simpa only [hAdd64_40] using hArgRd.2.2.2.2.2
      have hSubSnapM : memSub (cs.argSnap aidx) m :=
        memSub_trans hSubSnapCtx (by rw [← huCR]; exact memSub_union_left hdCR)
      have hC0 : loadVal (cs.argSnap aidx) i64 (xPtr + 104#64) = some cPtr := by
        obtain ⟨mS, hS, cP', _, _, _, _, _, _, _, _, _, _, hC⟩ := hDxRd
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (xPtr + 104#64) cP' ⋆ _) mS))
        rw [Option.some.inj ((loadVal_of_memSub hSubSnapM hv).symm.trans hLdC)] at hv; exact hv
      have hE0 : loadVal (cs.argSnap aidx) i64 (xPtr + 104#64 + 8#64) = some ePtr := by
        obtain ⟨mS, hS, _, eP', _, _, _, _, _, _, _, _, _, hC⟩ := hDxRd
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (xPtr + 104#64 + 8#64) eP' ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubSnapM hv
        rw [show xPtr + 104#64 + 8#64 = xPtr + 112#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdE)] at hv; exact hv
      have hA0 : loadVal (cs.argSnap aidx) i64 (xPtr + 104#64 + 24#64) =
        some (BitVec.ofNat 64 alloc) := by
        obtain ⟨mS, hS, _, _, hs, cT, _, _, _, _, _, _, _, hC⟩ := hDxRd
        have hv := loadVal_of_memSub hS (loadVal_cell64 (by framecalc using hC :
          (cell64 (xPtr + 104#64 + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubSnapM hv
        rw [show xPtr + 104#64 + 24#64 = xPtr + 128#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdA)] at hv; exact hv
      have hDisjNHSnap : mNH.inter (cs.argSnap aidx) = ∅ := by
        rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
        exact (eq_empty_iff_forall_not_mem.mp hDisjSnap a)
          (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.2, mem_of_memSub_sm hSubNH_Rest ha.1⟩)
      have hNumM := caSqrt_fmpzMpolyAt_rehead hDisjNHSnap hDxRd hC0 hE0 hA0 hNH'
      have hSubU : memSub (mNH.union (cs.argSnap aidx)) ((cs.argSnap aidx).union mRest) :=
        memSub_union_both_sm (memSub_trans hSubNH_Rest memSub_union_right)
          (memSub_union_left hDisjSnap)
      obtain ⟨mS, hS, hAt⟩ := hNumM
      exact ⟨mS, memSub_trans hS hSubU, hAt⟩
    -- Case 3: `xPtr` was `CaShallowArgReads` -> `Dx` is ALREADY `1`, so `Dx` is stored in `mZ`
    -- directly!
    ·
      obtain ⟨_, _, _, _, _, _, _, _, hEqZ, _, _, _, _, hDenZ, _⟩ := hSh
      cases hEqZ
      have hC0 : loadVal mZ i64 (xPtr + 104#64) = some cPtr := by
        obtain ⟨mS, hS, cP', _, _, _, _, _, _, _, _, _, _, hC⟩ := hDenZ
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (xPtr + 104#64) cP' ⋆ _) mS))
        rw [Option.some.inj ((loadVal_of_memSub hSubZ_m hv).symm.trans hLdC)] at hv; exact hv
      have hE0 : loadVal mZ i64 (xPtr + 104#64 + 8#64) = some ePtr := by
        obtain ⟨mS, hS, _, eP', _, _, _, _, _, _, _, _, _, hC⟩ := hDenZ
        have hv :=
          loadVal_of_memSub hS
            (loadVal_cell64 (by framecalc using hC : (cell64 (xPtr + 104#64 + 8#64) eP' ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubZ_m hv
        rw [show xPtr + 104#64 + 8#64 = xPtr + 112#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdE)] at hv; exact hv
      have hA0 : loadVal mZ i64 (xPtr + 104#64 + 24#64) = some (BitVec.ofNat 64 alloc) := by
        obtain ⟨mS, hS, _, _, hs, cT, _, _, _, _, _, _, _, hC⟩ := hDenZ
        have hv := loadVal_of_memSub hS (loadVal_cell64 (by framecalc using hC :
          (cell64 (xPtr + 104#64 + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) mS))
        have hvM := loadVal_of_memSub hSubZ_m hv
        rw [show xPtr + 104#64 + 24#64 = xPtr + 128#64 by rw [BitVec.add_assoc]; rfl] at hvM
        rw [Option.some.inj (hvM.symm.trans hLdA)] at hv; exact hv
      have hNumM := caSqrt_fmpzMpolyAt_rehead hDisjNH_Z hDenZ hC0 hE0 hA0 hNH'
      have hSubU : memSub (mNH.union mZ) mRest := memSub_union_both_sm hSubNH_Rest hSubZ_Rest
      obtain ⟨mS, hS, hAt⟩ := hNumM
      exact Or.inl ⟨hldFi, hldSp, hldRat, mpolyQIsCanonical_over_one_sm hCanD,
        ⟨mS, memSub_trans hS hSubU, hAt⟩,
        by
          simpa only
            [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using hDenR⟩
  exact sep_iff.mpr ⟨mCtx, mRest, huCR, hdCR, hCtx, ⟨hRdSN, hRest⟩⟩

theorem caFullAt_load_fields_sm {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : cs.Wf L) (hx : CaElemWf cs x) (hm : (CaFullAt st p x ⋆ R) m) :
    ∃ sp fi qn qd : BitVec 64,
      loadVal m i64 (p + 8#64) = some sp ∧ loadVal m i64 p = some fi ∧
      loadVal m i64 (p + 16#64) = some qn ∧ loadVal m i64 (p + 24#64) = some qd ∧
      (sp = 0#64 → fi = 0#64 → ∃ q : Rat, x = .rat q ∧ (qn = 1#64 ↔ q = 0) ∧
        (qn = 3#64 ∧ qd = 3#64 → q = 1)) ∧
      (sp ≠ 0#64 → ∃ tag, x = .special tag) := by
  have hRd := caFullAt_to_caReads hm
  cases x with
  | rat q =>
    obtain ⟨mSub, hSub, hn, hd, hCells, hDenN, hDenD⟩ := hRd.2.2
    have hldN : loadVal m i64 (p + 16#64) = some hn :=
      loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hCells))
    have hldD : loadVal m i64 (p + 24#64) = some hd := by
      have hv :=
        loadVal_of_memSub hSub
          (loadVal_cell64 (by framecalc using hCells : (cell64 (p + 16#64 + 8#64) hd ⋆ _) mSub))
      rwa [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hv
    refine
      ⟨0#64, 0#64, hn, hd, hRd.2.1, hRd.1, hldN, hldD, fun _ _ => ⟨q, rfl, ?_, ?_⟩, fun h =>
        absurd rfl h⟩
    · constructor
      · intro h1; have h0 : q.num = 0 := (bigInt_denotes_zero_iff_sm hDenN).mp h1
        have hd1 : q.den = 1 := by have hr := q.reduced; rw [h0] at hr; simpa using hr
        exact Rat.ext h0 hd1
      · intro h0; subst h0; exact (bigInt_denotes_zero_iff_sm hDenN).mpr rfl
    · rintro ⟨h3n, h3d⟩
      have h1n : q.num = 1 := (bigInt_denotes_one_iff_sm hDenN).mp h3n
      have h1d : (q.den : Int) = 1 := (bigInt_denotes_one_iff_sm hDenD).mp h3d
      exact Rat.ext h1n (by change q.den = 1; omega)
  | nf fi poly =>
    obtain ⟨qn, qd, hqn, hqd⟩ := hRd.2.2.1
    have hfiNz : BitVec.ofNat 64 fi ≠ 0#64 := by
      intro h0
      have hfi0 : fi = 0 := by
        have hfiLt : fi < L.fieldCap := Nat.lt_of_lt_of_le hx.1 hwf.2.2.1
        have : L.fieldCap < 2 ^ 24 := hwf.1.2.2.2.2.2.2.1
        have h1 := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
        exact h1
      subst hfi0; obtain ⟨_, _, hG⟩ := hx.2.1; rw [hwf.2.2.2.2.1] at hG; cases hG
    exact ⟨0#64, BitVec.ofNat 64 fi, qn, qd, hRd.2.1, hRd.1, hqn, hqd,
      fun _ h0 => absurd h0 hfiNz, fun h => absurd rfl h⟩
  | mpolyQ fi Nx Dx =>
    obtain ⟨qn, qd, hqn, hqd⟩ := hRd.2.2.1
    have hfiNz : BitVec.ofNat 64 fi ≠ 0#64 := by
      intro h0
      obtain ⟨_, _, _, _, _, hG, _⟩ := hx
      have hfiLt : fi < L.fieldCap :=
        Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hG).1 hwf.2.2.1
      have : L.fieldCap < 2 ^ 24 := hwf.1.2.2.2.2.2.2.1
      have hfi0 : fi = 0 := by
        have h1 := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
        exact h1
      subst hfi0; rw [hwf.2.2.2.2.1] at hG; cases hG
    exact ⟨0#64, BitVec.ofNat 64 fi, qn, qd, hRd.2.1, hRd.1, hqn, hqd,
      fun _ h0 => absurd h0 hfiNz, fun h => absurd rfl h⟩
  | special tag =>
    obtain ⟨fi, hfi⟩ := hRd.1
    obtain ⟨qn, qd, hqn, hqd⟩ := hRd.2.2
    have htagNz : BitVec.ofNat 64 tag ≠ 0#64 := by
      intro h0; have h1 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.2, show (0#64 : BitVec 64).toNat = 0 from rfl]
        at h1
      have hpos := hx.1; omega
    exact ⟨BitVec.ofNat 64 tag, fi, qn, qd, hRd.2.1, hfi, hqn, hqd,
      fun h0 _ => absurd h0 htagNz, fun _ => ⟨tag, rfl⟩⟩

theorem caFullSlot_ne_caFullAt_sm {st : PoolState} {p1 p2 : BitVec 64} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaFullSlot p1 ⋆ CaFullAt st p2 x ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullSlot p1 ⋆ (CaFullAt st p1 x ⋆ R)) m)
  obtain ⟨w0, hld1⟩ : ∃ w0 : BitVec 64, loadVal m1 i64 p1 = some w0 := by
    obtain ⟨D, h1'⟩ := h1
    obtain ⟨mA, mB, rfl, hdA, hA, _⟩ := sep_iff.mp h1'
    unfold CaHdrSlot at hA
    rw [show (144 : Nat) = 8 + 136 by decide, region_split (by decide)] at hA
    obtain ⟨m8, _, rfl, hd8, h8, _⟩ := sep_iff.mp hA
    obtain ⟨w0, hw0⟩ := region8_to_cell64 h8
    exact ⟨w0, loadVal_of_memSub (memSub_trans (memSub_union_left hd8) (memSub_union_left hdA))
      (loadVal_cell64 (by framecalc using hw0))⟩
  have hm1 : p1 ∈ m1 := by
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hld1
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hld1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  have hRd2 := caFullAt_to_caReads h2
  obtain ⟨w2, hld2⟩ : ∃ w2 : BitVec 64, loadVal m2 i64 p1 = some w2 := by
    cases x with
    | rat _ => exact ⟨0#64, hRd2.1⟩
    | nf fi _ => exact ⟨BitVec.ofNat 64 fi, hRd2.1⟩
    | mpolyQ fi _ _ => exact ⟨BitVec.ofNat 64 fi, hRd2.1⟩
    | special _ => exact hRd2.1
  have hm2 : p1 ∈ m2 := by
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hld2
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hld2
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  exact (eq_empty_iff_forall_not_mem.mp hd p1) (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hm2⟩)

theorem caFullSlot_ne_caFullSlot_sm {p1 p2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullSlot p1 ⋆ CaFullSlot p2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullSlot p1 ⋆ (CaFullSlot p1 ⋆ R)) m)
  have hMem : ∀ {m0 : Mem 64}, CaFullSlot p1 m0 → p1 ∈ m0 := fun h => by
    obtain ⟨D, h'⟩ := h
    obtain ⟨mA, mB, rfl, hdA, hA, _⟩ := sep_iff.mp h'
    unfold CaHdrSlot at hA
    rw [show (144 : Nat) = 8 + 136 by decide, region_split (by decide)] at hA
    obtain ⟨m8, _, rfl, hd8, h8, _⟩ := sep_iff.mp hA
    obtain ⟨w0, hw0⟩ := region8_to_cell64 h8
    have hv := loadVal_of_memSub (memSub_trans (memSub_union_left hd8) (memSub_union_left hdA))
      (loadVal_cell64 (by framecalc using hw0))
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  obtain ⟨m2a, m2b, rfl, hd2, h2a, _⟩ := sep_iff.mp h2
  exact (eq_empty_iff_forall_not_mem.mp hd p1)
    (by rw [inter_eq, mem_inter_iff]; exact
      ⟨hMem h1, mem_of_memSub_sm (memSub_union_left hd2) (hMem h2a)⟩)

/-! ## 2. `ca_sqrt_wp` Helpers & Main Proof (Fn 42) -/

theorem caSqrt_jrad_body (Γ : Env)
    (hFindUnary : Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hCaDiv : Γ.Has "ca_div" caDivFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candPtr radPtr scalePtr eslot wEs : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {x radE scaleE : CaElemRef} {zx dVal : CComplex}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs0) (hcs0Wf : cs0.Wf L) (hCandNeSc : candPtr ≠ scalePtr)
    (hwfX : CaElemWf cs x) (hwfRad : CaElemWf cs0 radE) (hwfSc : CaElemWf cs0 scaleE)
    (hscRad : caFieldScale cs0 (caElemFieldIdx radE) = 1)
    (hscSc : caFieldScale cs0 (caElemFieldIdx scaleE) = 1)
    (hdNe0 : dVal ≠ (0, 0))
    (hDenRad : caDen cs0.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal))
    (hDenSc : caDen cs0.toRef scaleE = some dVal)
    (hScOne : ∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
            cell64 eslot wEs ⋆ CaFullAt st0 radPtr radE ⋆
            CaReadPre L st0 cs0 scalePtr scaleE (CaReadPre L st0 cs0 xPtr x R ⋆ PExtra)) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      ((∃ w : CComplex, caDen cs'.toRef xr = some w ∧ CComplex.cMul w w = zx) ∨
        ∃ tag, xr = .special tag) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
        CaReadPre L st' cs' xPtr x R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_ctx_ext_find_or_add_unary"
         (Arg.var ctx, Arg.var eslot, Arg.imm 5, Arg.var radPtr, ()) fun p31 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p31.1, Arg.imm 0, ()) } fun p32 =>
       .jnz (Arg.var p32.1) (.ret (Arg.imm 0, ()))
         (.load i64 (Arg.var eslot) fun ldE =>
          .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_ext_gen"
            (Arg.var ctx, Arg.var candPtr, Arg.var ldE, ()) fun p33 =>
          .let_
            { code := .cmp .eq i64 .bool rfl, args := (Arg.var p33.1, Arg.imm 0, ()) } fun p34 =>
          .jnz (Arg.var p34.1) (.ret (Arg.imm 0, ()))
            (.group (sig := [[]]) (fun _Jc =>
              Blocks.cons (fun _ =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "ca_certify_sqrt_sign"
                  (Arg.var ctx, Arg.var candPtr, Arg.var xPtr, ()) fun pC =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var pC.1, Arg.imm 0, ()) }
                    fun bC =>
                .jnz (Arg.var bC.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
                     (Arg.var ctx, Arg.var resPtr, Arg.var candPtr, ()) fun pCp =>
                   .ret (Arg.var pCp.1, ()))) Blocks.nil)
             fun Jcert =>
             .group (sig := [[]]) (fun _Jd =>
               Blocks.cons (fun _ =>
                 .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
                   (Arg.var ctx, Arg.var candPtr, Arg.var candPtr, Arg.var scalePtr, ()) fun pD =>
                 .let_
                   { code := .cmp .eq i64 .bool rfl, args := (Arg.var pD.1, Arg.imm 0, ()) }
                     fun bD =>
                 .jnz (Arg.var bD.1) (.ret (Arg.imm 0, ())) (.jump Jcert.1 ())) Blocks.nil)
              fun Jdiv =>
              .load i64 (Arg.var scalePtr) fun scFi =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var scFi, Arg.imm 0, ()) } fun bF =>
              .jnz (Arg.var bF.1)
                (.let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 16, ()) } fun pN =>
                 .load i64 (Arg.var pN.1) fun scN =>
                 .let_
                   { code := .cmp .eq i64 .bool rfl, args := (Arg.var scN, Arg.imm 3, ()) }
                     fun bN =>
                 .jnz (Arg.var bN.1)
                   (.let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 24, ()) } fun pD =>
                    .load i64 (Arg.var pD.1) fun scD =>
                    .let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var scD, Arg.imm 3, ()) }
                        fun bD =>
                    .jnz (Arg.var bD.1) (.jump Jcert.1 ()) (.jump Jdiv.1 ()))
                   (.jump Jdiv.1 ()))
                (.jump Jdiv.1 ())))) m0 := by
  let RSc := CaReadPre L st0 cs0 scalePtr scaleE (CaReadPre L st0 cs0 xPtr x R ⋆ PExtra)
  have hFindPre : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ cell64 eslot wEs ⋆
      CaReadPre L st0 cs0 radPtr radE
        (CaFullAt st0 radPtr radE ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ RSc)) m0 := by
    obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by dsimp only [RSc]; framecalc using hm0 :
      ((CaCtxFullAt L ctx st0 ar0 cs0 ⋆ cell64 eslot wEs) ⋆
       (CaFullAt st0 radPtr radE ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ RSc)) m0)
    have ht : ((CaCtxFullAt L ctx st0 ar0 cs0 ⋆ cell64 eslot wEs) ⋆
        CaReadPre L st0 cs0 radPtr radE
          (CaFullAt st0 radPtr radE ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ RSc)) m0 :=
      sep_iff.mpr ⟨mL, mO, hu, hd, hL,
        ⟨Or.inl
          (caFullAt_to_caReads (R := CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ RSc)
            (by framecalc using hO)), hO⟩⟩
    framecalc using ht
  refine wp_call_spec hFindUnary ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st0, ar0, cs0, wEs, radE, CComplex.cMul (CComplex.cMul zx dVal) dVal, _,
    hStep0.1, hStep0.2.2.1, Or.inr (Or.inr rfl), hwfRad, hscRad, hDenRad, hFindPre,
    fun rc1 ar1 cs1 eidx m1 hrc1 har1 hExt1 hcs1 hCQ1 hLN1 => ?_⟩
  have hStep01 : CaStep st st0 ar ar1 cs cs1 :=
    CaStep.trans hStep0 ⟨hStep0.1, PoolState.Extends.refl st0, har1, hExt1, hcs1, hCQ1,
      fun hln => hLN1 hln (fun h => absurd h (by decide))⟩
  dsimp only; refine ⟨fun h11 hExtE hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    wp_unfold
    obtain ⟨ent, hGetE, hKindE⟩ := hExtE
    simp only
      [show (5 : BitVec 64) ≠ 3#64 by decide, show (5 : BitVec 64) ≠ 4#64 by decide, ↓reduceIte]
        at hKindE
    refine ⟨BitVec.ofNat 64 eidx, loadVal_cell64 (by framecalc using hm1), ?_⟩
    refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
    have heIdxLt : eidx < cs1.exts.length := (List.getElem?_eq_some_iff.mp hGetE).1
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st0 ar1 cs1 ⋆ _) m1)).1
    have heIdxBv : (BitVec.ofNat 64 eidx).toNat = eidx := by
      have : cs1.exts.length ≤ L.extCap := hcs1Wf.2.1
      have : L.extCap < 2 ^ 24 := hcs1Wf.1.2.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨L, st0, ar1, cs1, _, hStep0.1, har1, by framecalc using hm1,
      fun rc2 st2 ar2 cs2 candE m2 hrc2 hStep2 hExts2 => ?_⟩
    dsimp only; refine ⟨fun h12 hwfC hscC hDenC hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hStep02 := CaStep.trans hStep01 hStep2
      have hcs02 : cs0.Extends cs2 := CaCtxState.Extends.trans hcs1 hStep2.2.2.2.2.1
      have hDenCand : caDen cs2.toRef candE =
        some (caComplexSqrt (CComplex.cMul (CComplex.cMul zx dVal) dVal)) := by
        rw [hDenC ent (by rw [hExts2, heIdxBv]; exact hGetE), hKindE]; rfl
      have hCandSq : CComplex.cMul (caComplexSqrt (CComplex.cMul (CComplex.cMul zx dVal) dVal))
          (caComplexSqrt (CComplex.cMul (CComplex.cMul zx dVal) dVal)) =
          CComplex.cMul (CComplex.cMul zx dVal) dVal :=
        sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)
      -- Lift `RSc` from `(st0, cs0)` to `(st2, cs2)`
      have hm2Sc : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullAt st2 candPtr candE ⋆
          CaFullSlot resPtr ⋆ cell64 eslot (BitVec.ofNat 64 eidx) ⋆ CaFullAt st0 radPtr radE ⋆
          CaReadPre L st2 cs2 scalePtr scaleE (CaReadPre L st2 cs2 xPtr x R ⋆ PExtra)) m2 := by
        have s1 :=
          sep_mono
            (P' := CaReadPre L st2 cs2 scalePtr scaleE (CaReadPre L st2 cs2 xPtr x R ⋆ PExtra))
          (fun mR ⟨hRdS, hRest⟩ => ⟨CaReadable.mono hStep2.2.1 hcs02 hRdS, by
            have s2 := sep_mono (P' := CaReadPre L st2 cs2 xPtr x R)
              (fun _ ⟨hRdX, hR⟩ => ⟨CaReadable.mono hStep2.2.1 hcs02 hRdX, hR⟩) hRest
            exact s2⟩)
          (by framecalc using hm2 :
            (CaReadPre L st0 cs0 scalePtr scaleE (CaReadPre L st0 cs0 xPtr x R ⋆ PExtra) ⋆ _) m2)
        framecalc using s1
      -- Join `Jcert`: `ca_certify_sqrt_sign(ctx, cand, x)` -> `ca_copy_struct(ctx, res, cand)`
      refine wp_join0 (fun mC => ∃ stC arC csC candC P',
          CaStep st stC ar arC cs csC ∧ CaElemWf csC candC ∧
          caFieldScale csC (caElemFieldIdx candC) = 1 ∧
          ((∃ w, caDen csC.toRef candC = some w ∧ CComplex.cMul w w = zx) ∨ ∃ tag,
            candC = .special tag) ∧
          (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candPtr candC ⋆ CaFullSlot resPtr ⋆
           CaReadPre L stC csC xPtr x R ⋆ P') mC)
        (fun _ mC ⟨stC, arC, csC, candC, P', hStepC, hwfCC, hscCC, hSqCC, hmC⟩ => by
          simp only [Blocks.get]
          have hCertPre : (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candPtr candC ⋆
              CaReadPre L stC csC xPtr x
                (CaReadPre L stC csC xPtr x R ⋆ CaFullSlot resPtr ⋆ P')) mC := by
            obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hmC :
              ((CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candPtr candC) ⋆
               (CaReadPre L stC csC xPtr x R ⋆ CaFullSlot resPtr ⋆ P')) mC)
            obtain ⟨mX, _, huX, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp (by framecalc using hO :
              (CaReadPre L stC csC xPtr x R ⋆ _) mO)
            exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
              ⟨CaReadable.mono_mem (by rw [← huX]; exact memSub_union_left hdX) hRdX, hO⟩⟩
          refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stC, arC, csC, candC, x, _, hStepC.1, hStepC.2.2.1, hwfCC,
            caElemWf_mono_ctx hStepC.2.2.2.2.1 hwfX, hCertPre,
            fun rcC stC' arC' csC' candC' mC' hrcC hStepC' => ?_⟩
          dsimp only; refine ⟨fun h1C hwfCC' hscCC' hPmCC _ hSpCC hmC' => ?_, fun h0C hmC' => ?_⟩
          · subst h1C; fbranch hbadC _hokC; · exact absurd hbadC (by decide)
            have hStepCC' := CaStep.trans hStepC hStepC'
            have hmC'1 := sep_mono (P' := CaReadPre L stC' csC' xPtr x R)
              (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepC'.2.1 hStepC'.2.2.2.2.1 hr, hR⟩)
              (by framecalc using hmC' : (CaReadPre L stC csC xPtr x R ⋆ _) mC')
            have hCpPre : (CaCtxFullAt L ctx stC' arC' csC' ⋆
                CaUnaryPre L stC' csC' resPtr candPtr candC'
                  (CaFullAt stC' candPtr candC' ⋆ CaReadPre L stC' csC' xPtr x R ⋆ P')) mC' :=
              caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmC'1)
                (fun _ hR =>
                  Or.inl
                    (caFullAt_to_caReads (R := CaReadPre L stC' csC' xPtr x R ⋆ P')
                      (by framecalc using hR)))
            refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
            refine Or.inl
              ⟨L, stC', arC', csC', candC', _, hStepCC'.1, hStepCC'.2.2.1, hwfCC', hCpPre,
              fun rcCp arCp mCp hrcCp harCp hExtCp => ?_⟩
            dsimp only; refine ⟨fun h1Cp hmCp => ?_, fun h0Cp hmCp => ?_⟩
            · subst h1Cp; wp_unfold
              refine hSucc stC' arCp csC' candC' _ mCp
                (CaStep.trans hStepCC' (CaStep.of_arena hStepCC'.1 harCp hExtCp)) hwfCC'
                  (hscCC' hscCC) ?_
                (by framecalc using hmCp)
              rcases hSqCC with ⟨w, hw, hwSq⟩ | hSp
              · left
                rcases hPmCC w hw with hPos | hNeg
                · exact ⟨w, hPos, hwSq⟩
                · refine ⟨caCNeg w, hNeg, ?_⟩
                  rw [← hwSq]; apply CComplex.ext <;> dsimp only [caCNeg, CComplex.cMul] <;> grind
              · exact Or.inr (hSpCC hSp)
            · subst h0Cp; wp_unfold
              exact hFail stC' arCp csC' _ mCp
                (CaStep.trans hStepCC' (CaStep.of_arena hStepCC'.1 harCp hExtCp))
                  (by framecalc using hmCp)
          · subst h0C; fbranch _hokC hbadC
            · wp_unfold
              have s1 := sep_mono (P' := CaReadPre L stC' csC' xPtr x R)
                (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepC'.2.1 hStepC'.2.2.2.2.1 hr, hR⟩)
                (by framecalc using hmC' : (CaReadPre L stC csC xPtr x R ⋆ _) mC')
              exact hFail stC' arC' csC' _ mC' (CaStep.trans hStepC hStepC') (by framecalc using s1)
            · exact absurd rfl hbadC)
        (fun Jcert hJcert => ?_)
      -- Join `Jdiv`: `ca_div(ctx, cand, cand, scale)` -> `Jcert`
      refine wp_join0 (fun mD => mD = m2) (fun _ mD hmD => by
        subst mD; simp only [Blocks.get]
        have hscSc2 : caFieldScale cs2 (caElemFieldIdx scaleE) = 1 := by
          rw [caFieldScale_elem_mono hcs0Wf hcs02 hwfSc]; exact hscSc
        have hDivPre : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaBinPre L st2 cs2 candPtr candPtr scalePtr candE scaleE
              (CaFullSlot resPtr ⋆ cell64 eslot (BitVec.ofNat 64 eidx) ⋆ CaFullAt st0 radPtr radE ⋆
               CaReadPre L st2 cs2 xPtr x R ⋆ PExtra)) m2 := by
          obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (by framecalc using hm2Sc :
            (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ (CaFullAt st2 candPtr candE ⋆
              (CaFullSlot resPtr ⋆ cell64 eslot (BitVec.ofNat 64 eidx) ⋆ CaFullAt st0 radPtr radE ⋆
               CaReadPre L st2 cs2 scalePtr scaleE (CaReadPre L st2 cs2 xPtr x R ⋆ PExtra)))) m2)
          obtain ⟨mC, mRest, rfl, hdCR, hC, hRest⟩ := sep_iff.mp hO
          obtain ⟨mSc, mOth, huSO, hdSO, ⟨hRdSc, hInner⟩, hOth⟩ :=
            sep_iff.mp (by framecalc using hRest :
            (CaReadPre L st2 cs2 scalePtr scaleE (CaReadPre L st2 cs2 xPtr x R ⋆ PExtra) ⋆ _) mRest)
          have hRestClean : (CaFullSlot resPtr ⋆ cell64 eslot (BitVec.ofNat 64 eidx) ⋆
              CaFullAt st0 radPtr radE ⋆ CaReadPre L st2 cs2 xPtr x R ⋆ PExtra) mRest := by
            have ht := sep_iff.mpr ⟨mSc, mOth, huSO, hdSO, hInner, hOth⟩; framecalc using ht
          refine sep_iff.mpr ⟨mCtx, mC.union mRest, hu, hd, hCtx, ?_⟩
          unfold CaBinPre; simp only [hCandNeSc, ↓reduceIte]
          exact sep_iff.mpr ⟨mC, mRest, rfl, hdCR, hC, fun h => absurd rfl h,
            fun _ =>
              CaReadable.mono_mem (by rw [← huSO]; exact memSub_union_left hdSO) hRdSc, hRestClean⟩
        refine wp_call_spec hCaDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st2, ar2, cs2, candE, scaleE, _, hStep02.1, hStep02.2.2.1, hwfC,
          caElemWf_mono_ctx hcs02 hwfSc, hDivPre, fun rcD stD arD csD candD mD hrcD hStepD => ?_⟩
        dsimp only; refine ⟨fun h1D hwfD hscD hDenD _ hmD => ?_, fun h0D hmD => ?_⟩
        · subst h1D; fbranch hbadD _hokD; · exact absurd hbadD (by decide)
          have hmD1 := sep_mono (P' := CaReadPre L stD csD xPtr x R)
            (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepD.2.1 hStepD.2.2.2.2.1 hr, hR⟩)
            (by framecalc using hmD : (CaReadPre L st2 cs2 xPtr x R ⋆ _) mD)
          refine hJcert mD ⟨stD, arD, csD, candD, _, CaStep.trans hStep02 hStepD, hwfD,
            hscD hscC hscSc2, ?_, by framecalc using hmD1⟩
          rcases (hDenD (caFieldCompatible_of_scale_one hscC hscSc2) hscSc2).2.1 _ dVal hDenCand
            (caDen_mono_ctx hcs0Wf hcs02 hDenSc) hdNe0 with hDivEq | hSp
          · left; refine
                    ⟨caComplexDiv (caComplexSqrt (CComplex.cMul (CComplex.cMul zx dVal) dVal)) dVal,
                      hDivEq, ?_⟩
            have h1 := cComplex_cDiv_mul_cancel hdNe0
              (z := caComplexSqrt (CComplex.cMul (CComplex.cMul zx dVal) dVal))
            let q := caComplexDiv (caComplexSqrt (CComplex.cMul (CComplex.cMul zx dVal) dVal)) dVal
            have h2 : CComplex.cMul (CComplex.cMul q q) (CComplex.cMul dVal dVal) =
                CComplex.cMul zx (CComplex.cMul dVal dVal) := by
              have ha : CComplex.cMul (CComplex.cMul q q) (CComplex.cMul dVal dVal) =
                  CComplex.cMul (CComplex.cMul q dVal) (CComplex.cMul q dVal) := by
                apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
              rw [ha, h1, hCandSq]
              apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
            have hd2Ne : CComplex.cMul dVal dVal ≠ (0, 0) := fun h0 =>
              (CComplex.cMul_eq_zero_iff.mp h0).elim hdNe0 hdNe0
            have hsub : CComplex.cMul (CComplex.cSub (CComplex.cMul q q) zx)
              (CComplex.cMul dVal dVal) = (0, 0) := by
              have : CComplex.cMul (CComplex.cSub (CComplex.cMul q q) zx)
                (CComplex.cMul dVal dVal) =
                  CComplex.cSub (CComplex.cMul (CComplex.cMul q q) (CComplex.cMul dVal dVal))
                    (CComplex.cMul zx (CComplex.cMul dVal dVal)) := by
                apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cSub] <;> grind
              rw [this, h2]; apply CComplex.ext <;> dsimp only [CComplex.cSub] <;> grind
            rcases CComplex.cMul_eq_zero_iff.mp hsub with h0 | h0
            · apply CComplex.ext
              · have := congrArg Prod.fst h0; dsimp only [CComplex.cSub] at this; grind
              · have := congrArg Prod.snd h0; dsimp only [CComplex.cSub] at this; grind
            · exact absurd h0 hd2Ne
          · exact Or.inr hSp
        · subst h0D; fbranch _hokD hbadD
          · wp_unfold
            have s1 := sep_mono (P' := CaReadPre L stD csD xPtr x R)
              (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepD.2.1 hStepD.2.2.2.2.1 hr, hR⟩)
              (by framecalc using hmD : (CaReadPre L st2 cs2 xPtr x R ⋆ _) mD)
            exact hFail stD arD csD _ mD (CaStep.trans hStep02 hStepD) (by framecalc using s1)
          · exact absurd rfl hbadD)
        (fun Jdiv hJdiv => ?_)
      -- Read `scale->field_idx`, `scale->q.num`, `scale->q.den` from `CaReadable` on `m2`!
      wp_unfold
      have hRdSc2 : CaReads st2 m2 scalePtr scaleE := by
        obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm2Sc :
          ((CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaReadPre L st2 cs2 scalePtr scaleE
            (CaReadPre L st2 cs2 xPtr x R ⋆ PExtra)) ⋆ _) m2)
        exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
      have hLdSc2 : ∃ fi qn qd : BitVec 64,
          loadVal m2 i64 scalePtr = some fi ∧ loadVal m2 i64 (scalePtr + 16#64) = some qn ∧
          loadVal m2 i64 (scalePtr + 24#64) = some qd ∧
          (fi = 0#64 → qn = 3#64 → qd = 3#64 → dVal = (1, 0)) := by
        cases scaleE with
        | rat q =>
          obtain ⟨mSub, hSub, hn, hd, hCells, hDenN, hDenD⟩ := hRdSc2.2.2
          have hldN : loadVal m2 i64 (scalePtr + 16#64) = some hn :=
            loadVal_of_memSub hSub (loadVal_cell64 (by framecalc using hCells))
          have hldD : loadVal m2 i64 (scalePtr + 24#64) = some hd := by
            have hv :=
              loadVal_of_memSub hSub
                (loadVal_cell64
                  (by framecalc using hCells : (cell64 (scalePtr + 16#64 + 8#64) hd ⋆ _) mSub))
            rwa [show scalePtr + 16#64 + 8#64 = scalePtr + 24#64 by rw [BitVec.add_assoc]; rfl]
              at hv
          refine ⟨0#64, hn, hd, hRdSc2.1, hldN, hldD, fun _ h3n h3d => ?_⟩
          have hq1 : q = 1 := Rat.ext ((bigInt_denotes_one_iff_sm hDenN).mp h3n)
            (by have hd1 := (bigInt_denotes_one_iff_sm hDenD).mp h3d; exact Int.ofNat.inj hd1)
          exact hScOne q rfl hq1
        | nf fi _ =>
          obtain ⟨qn, qd, hqn, hqd⟩ := hRdSc2.2.2.1
          have hfiNz : BitVec.ofNat 64 fi ≠ 0#64 := by
            intro h0; have hfiLt : fi < L.fieldCap := Nat.lt_of_lt_of_le hwfSc.1 hcs0Wf.2.2.1
            have : L.fieldCap < 2 ^ 24 := hcs0Wf.1.2.2.2.2.2.2.1
            have h1 := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
            subst h1; obtain ⟨_, _, hG⟩ := hwfSc.2.1; rw [hcs0Wf.2.2.2.2.1] at hG; cases hG
          exact ⟨BitVec.ofNat 64 fi, qn, qd, hRdSc2.1, hqn, hqd, fun h0 _ _ => absurd h0 hfiNz⟩
        | mpolyQ fi _ _ =>
          obtain ⟨qn, qd, hqn, hqd⟩ := hRdSc2.2.2.1
          have hfiNz : BitVec.ofNat 64 fi ≠ 0#64 := by
            intro h0; obtain ⟨_, _, _, _, _, hG, _⟩ := hwfSc
            have hfiLt : fi < L.fieldCap :=
              Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hG).1 hcs0Wf.2.2.1
            have : L.fieldCap < 2 ^ 24 := hcs0Wf.1.2.2.2.2.2.2.1
            have h1 := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
            subst h1; rw [hcs0Wf.2.2.2.2.1] at hG; cases hG
          exact ⟨BitVec.ofNat 64 fi, qn, qd, hRdSc2.1, hqn, hqd, fun h0 _ _ => absurd h0 hfiNz⟩
        | special _ => simp [caDen] at hDenSc
      obtain ⟨scFi, scN, scD, hldF, hldN, hldD, hIsOne⟩ := hLdSc2
      refine ⟨scFi, hldF, ?_⟩
      fbranch hFi0 hFiNz
      · refine ⟨scN, hldN, ?_⟩
        fbranch hN3 hNNe3
        · refine ⟨scD, hldD, ?_⟩
          fbranch hD3 hDNe3
          · have hd1 : dVal = (1, 0) := hIsOne hFi0 hN3 hD3
            have hm2Clean : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullAt st2 candPtr candE ⋆
                CaFullSlot resPtr ⋆ CaReadPre L st2 cs2 xPtr x R ⋆
                (cell64 eslot (BitVec.ofNat 64 eidx) ⋆ CaFullAt st0 radPtr radE ⋆ PExtra)) m2 := by
              have s1 := sep_mono (P' := CaReadPre L st2 cs2 xPtr x R ⋆ PExtra) (fun _ h => h.2)
                (by framecalc using hm2Sc : (CaReadPre L st2 cs2 scalePtr scaleE _ ⋆ _) m2)
              framecalc using s1
            refine hJcert m2
              ⟨st2, ar2, cs2, candE, _, hStep02, hwfC, hscC, Or.inl ⟨_, hDenCand, ?_⟩, hm2Clean⟩
            rw [hCandSq, hd1]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
          · exact hJdiv m2 rfl
        · exact hJdiv m2 rfl
      · exact hJdiv m2 rfl
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        have s1 := sep_mono (P' := CaReadPre L st2 cs2 xPtr x R ⋆ PExtra)
          (fun _ ⟨_, hInner⟩ => by
            exact sep_mono (P' := CaReadPre L st2 cs2 xPtr x R)
              (fun _ ⟨hr, hR⟩ =>
                ⟨CaReadable.mono hStep2.2.1 (CaCtxState.Extends.trans hcs1 hStep2.2.2.2.2.1) hr,
                  hR⟩) hInner)
          (by framecalc using hm2 :
            (CaReadPre L st0 cs0 scalePtr scaleE (CaReadPre L st0 cs0 xPtr x R ⋆ PExtra) ⋆ _) m2)
        exact hFail st2 ar2 cs2 _ m2 (CaStep.trans hStep01 hStep2) (by framecalc using s1)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have s1 := sep_mono (P' := CaReadPre L st0 cs1 xPtr x R ⋆ PExtra)
        (fun _ ⟨_, hInner⟩ => by
          exact sep_mono (P' := CaReadPre L st0 cs1 xPtr x R)
            (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono (PoolState.Extends.refl st0) hcs1 hr, hR⟩) hInner)
        (by framecalc using hm1 : (RSc ⋆ _) m1)
      exact hFail st0 ar1 cs1 _ m1 hStep01 (by framecalc using s1)
    · exact absurd rfl hbad1

private def CaSqrtKeepX (P : Mem 64 → Prop) (xPtr cPtr ePtr : BitVec 64)
    (fi len alloc nv : Nat) (m0 : Mem 64) : Prop :=
  P m0 ∧
  loadVal m0 i64 xPtr = some (BitVec.ofNat 64 fi) ∧
  loadVal m0 i64 (xPtr + 104#64) = some cPtr ∧
  loadVal m0 i64 (xPtr + 112#64) = some ePtr ∧
  loadVal m0 i64 (xPtr + 120#64) = some (BitVec.ofNat 64 len) ∧
  loadVal m0 i64 (xPtr + 128#64) = some (BitVec.ofNat 64 alloc) ∧
  loadVal m0 i64 (xPtr + 136#64) = some (BitVec.ofNat 64 nv)

private theorem caSqrt_scale_keep_pack {L : CaCtxLayout} {ctx xPtr : BitVec 64}
    {st0 : PoolState} {ar0 : ArenaState} {cs0 : CaCtxState} {fi : Nat} {Nx Dx : FmpzMpoly}
    {R F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R ⋆ F) m) :
    ∃ (CtxNoAr : Mem 64 → Prop) (cPtr ePtr : BitVec 64) (alloc : Nat),
      (FlintArenaAt L.arenaPtr ar0 ⋆
        CaSqrtKeepX (CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R) xPtr cPtr ePtr
          fi Dx.terms.length alloc Dx.nvars ⋆ F) m ∧
      (∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ CtxNoAr ⋆ R') m' →
        (CaCtxFullAt L ctx st0 ar' cs0 ⋆ R') m') := by
  have hRdIn : CaReads st0 m xPtr (.mpolyQ fi Nx Dx) := by
    obtain ⟨mL, _, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm :
      ((CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R) ⋆ _) m)
    exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
  have hDxRdIn : FmpzMpolyReads st0 m (xPtr + 104#64) Dx := by
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using
      hRdIn.2.2.2.2.2
  obtain ⟨mSubIn, hSubIn, cPtrIn, ePtrIn, hsIn, cTailIn, _, _, _, _, _, _, _, hCellsIn⟩ := hDxRdIn
  let allocIn := hsIn.length + cTailIn.length
  have hldCIn : loadVal m i64 (xPtr + 104#64) = some cPtrIn :=
    loadVal_of_memSub hSubIn
      (loadVal_cell64 (by framecalc using hCellsIn : (cell64 (xPtr + 104#64) cPtrIn ⋆ _) mSubIn))
  have hldEIn : loadVal m i64 (xPtr + 112#64) = some ePtrIn := by
    have hv := loadVal_of_memSub hSubIn (loadVal_cell64
      (by framecalc using hCellsIn : (cell64 (xPtr + 104#64 + 8#64) ePtrIn ⋆ _) mSubIn))
    rwa [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide] at hv
  have hldAIn : loadVal m i64 (xPtr + 128#64) = some (BitVec.ofNat 64 allocIn) := by
    have hv := loadVal_of_memSub hSubIn (loadVal_cell64 (by framecalc using hCellsIn :
      (cell64 (xPtr + 104#64 + 24#64) (BitVec.ofNat 64 allocIn) ⋆ _) mSubIn))
    rwa [BitVec.add_assoc, show (104#64 : BitVec 64) + 24#64 = 128#64 by decide] at hv
  obtain ⟨hcs0Wf, hUIn⟩ :=
    caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ _) m)
  obtain ⟨hq1, hq2, hq3, hQIn⟩ := caQqbarCtxPtrs_unpack
    (by framecalc using hUIn :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st0 ar0 ⋆
        _) m)
  let CtxNoAr : Mem 64 → Prop :=
    cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆ cell64 (ctx + 16#64) L.qctxPtr ⋆
    cell64 (ctx + 24#64) L.extsPtr ⋆ cell64 (ctx + 32#64) (BitVec.ofNat 64 cs0.exts.length) ⋆
    cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctx + 48#64) L.fieldsPtr ⋆
    cell64 (ctx + 56#64) (BitVec.ofNat 64 cs0.fields.length) ⋆
    cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctx + 72#64) L.argsPtr ⋆
    cell64 (ctx + 80#64) (BitVec.ofNat 64 cs0.args.length) ⋆
    cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctx + 96#64) cs0.precLim ⋆
    cell64 (ctx + 104#64) cs0.vietaLim ⋆ cell64 (ctx + 112#64) cs0.trigForm ⋆
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ BiPool.At L.poolPtr st0 ⋆
    region L.scrPtr L.scrCap ⋆ CaExtArrayAt st0 L.extsPtr cs0.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs0.exts.length))
      (224 * (L.extCap - cs0.exts.length)) ⋆
    CaFieldArrayAt st0 L.fieldsPtr cs0.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs0.fields.length))
      (96 * (L.fieldCap - cs0.fields.length)) ⋆
    CaArgArrayAt st0 L.argsPtr cs0.args cs0.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs0.args.length))
      (144 * (L.argCap - cs0.args.length))
  refine ⟨CtxNoAr, cPtrIn, ePtrIn, allocIn, ?_, fun ar' R' m' hm' => by
    dsimp only [CtxNoAr] at hm'
    have hq := caQqbarCtxPtrs_pack hq1 hq2 hq3 (by framecalc using hm' :
      (cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
       cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
       cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
       cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
       BiPool.At L.poolPtr st0 ⋆ FlintArenaAt L.arenaPtr ar' ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxFullAt_pack hcs0Wf (by framecalc using hq)⟩
  obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by dsimp only [CtxNoAr]; framecalc using hQIn :
    ((CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R) ⋆
     (FlintArenaAt L.arenaPtr ar0 ⋆ F)) m)
  have hSubL : memSub mL m := by rw [← hu]; exact memSub_union_left hd
  have hRdML : CaReads st0 mL xPtr (.mpolyQ fi Nx Dx) := by
    obtain ⟨mCtx, mXR, rfl, hdCX, hCtx, ⟨hRdX, _⟩⟩ := sep_iff.mp hL
    rcases hRdX with h1 | ⟨aidx, haLt, rfl, hAG⟩ | hSh
    · exact CaReads.mono_mem memSub_union_right h1
    · dsimp only [CtxNoAr] at hCtx
      obtain ⟨hSubSnap, hArgAt⟩ := caArgArrayAt_extract_snap haLt
        (by framecalc using hCtx : (CaArgArrayAt st0 L.argsPtr cs0.args cs0.argSnap 0 ⋆ _) mCtx)
      have hEqA : cs0.args[aidx]'haLt = .mpolyQ fi Nx Dx :=
        Option.some.inj ((List.getElem?_eq_getElem haLt).symm.trans hAG)
      rw [hEqA] at hArgAt
      exact CaReads.mono_mem (memSub_trans hSubSnap (memSub_union_left hdCX))
        (caFullAt_to_caReads (R := emp) (by framecalc using hArgAt))
    · obtain ⟨_, aidx, _, _, _, haLt, _, _, hEqZ, hF0, hS0, hR0, hC0, hD0, hNFn⟩ := hSh
      cases hEqZ; dsimp only [CtxNoAr] at hCtx
      obtain ⟨hSubSnap, _⟩ := caArgArrayAt_extract_snap haLt
        (by framecalc using hCtx : (CaArgArrayAt st0 L.argsPtr cs0.args cs0.argSnap 0 ⋆ _) mCtx)
      have hDisj : (cs0.argSnap aidx).inter mXR = ∅ := by
        rw [eq_empty_iff_forall_not_mem]; intro a ha; rw [inter_eq, mem_inter_iff] at ha
        exact (eq_empty_iff_forall_not_mem.mp hdCX a)
          (by rw [inter_eq, mem_inter_iff]; exact ⟨mem_of_memSub_sm hSubSnap ha.1, ha.2⟩)
      have hSubU : memSub ((cs0.argSnap aidx).union mXR) (mCtx.union mXR) :=
        memSub_union_both_sm (memSub_trans hSubSnap (memSub_union_left hdCX)) memSub_union_right
      refine ⟨loadVal_of_memSub memSub_union_right hF0, loadVal_of_memSub memSub_union_right hS0,
        by obtain ⟨qn, qd, hqn, hqd⟩ := hR0; exact
          ⟨qn, qd, loadVal_of_memSub memSub_union_right hqn,
            loadVal_of_memSub memSub_union_right hqd⟩, hC0, ?_, ?_⟩
      · obtain ⟨mS, hS, hAt⟩ := hNFn hDisj; exact ⟨mS, memSub_trans hS hSubU, hAt⟩
      · obtain ⟨mS, hS, hAt⟩ := hD0
        rw [show xPtr + 64#64 + 40#64 = xPtr + 104#64 by rw [BitVec.add_assoc]; rfl]
        exact ⟨mS, memSub_trans hS memSub_union_right, hAt⟩
  have hDxL : FmpzMpolyReads st0 mL (xPtr + 104#64) Dx := by
    simpa only [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] using
      hRdML.2.2.2.2.2
  obtain ⟨mSL, hSL, cPL, ePL, hsL, cTL, _, _, _, _, _, _, _, hCL⟩ := hDxL
  have hC0L : loadVal mL i64 (xPtr + 104#64) = some cPtrIn := by
    have hv := loadVal_of_memSub hSL
      (loadVal_cell64 (by framecalc using hCL : (cell64 (xPtr + 104#64) cPL ⋆ _) mSL))
    rw [Option.some.inj ((loadVal_of_memSub hSubL hv).symm.trans hldCIn)] at hv; exact hv
  have hE0L : loadVal mL i64 (xPtr + 112#64) = some ePtrIn := by
    have hv := loadVal_of_memSub hSL
      (loadVal_cell64 (by framecalc using hCL : (cell64 (xPtr + 104#64 + 8#64) ePL ⋆ _) mSL))
    rw [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide] at hv
    rw [Option.some.inj ((loadVal_of_memSub hSubL hv).symm.trans hldEIn)] at hv; exact hv
  have hL0L : loadVal mL i64 (xPtr + 120#64) = some (BitVec.ofNat 64 Dx.terms.length) := by
    have hv := loadVal_of_memSub hSL (loadVal_cell64 (by framecalc using hCL :
      (cell64 (xPtr + 104#64 + 16#64) (BitVec.ofNat 64 Dx.terms.length) ⋆ _) mSL))
    rwa [BitVec.add_assoc, show (104#64 : BitVec 64) + 16#64 = 120#64 by decide] at hv
  have hA0L : loadVal mL i64 (xPtr + 128#64) = some (BitVec.ofNat 64 allocIn) := by
    have hv := loadVal_of_memSub hSL (loadVal_cell64 (by framecalc using hCL :
      (cell64 (xPtr + 104#64 + 24#64) (BitVec.ofNat 64 (hsL.length + cTL.length)) ⋆ _) mSL))
    rw [BitVec.add_assoc, show (104#64 : BitVec 64) + 24#64 = 128#64 by decide] at hv
    rw [Option.some.inj ((loadVal_of_memSub hSubL hv).symm.trans hldAIn)] at hv; exact hv
  have hN0L : loadVal mL i64 (xPtr + 136#64) = some (BitVec.ofNat 64 Dx.nvars) := by
    have hv := loadVal_of_memSub hSL (loadVal_cell64 (by framecalc using hCL :
      (cell64 (xPtr + 104#64 + 32#64) (BitVec.ofNat 64 Dx.nvars) ⋆ _) mSL))
    rwa [BitVec.add_assoc, show (104#64 : BitVec 64) + 32#64 = 136#64 by decide] at hv
  have hK : CaSqrtKeepX (CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R) xPtr cPtrIn
      ePtrIn fi Dx.terms.length allocIn Dx.nvars mL := ⟨hL, hRdML.1, hC0L, hE0L, hL0L, hA0L, hN0L⟩
  have ht := sep_iff.mpr ⟨mL, mO, hu, hd, hK, hO⟩; framecalc using ht

private theorem caSqrt_prod_cand_sq {q : Rat} {zx arg : CComplex}
    (hqNe0 : q ≠ 0) (hMulEqQ : CComplex.cMul zx arg = (CReal.ofRat q, 0)) :
    let u := caComplexDiv (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) zx) (CReal.ofRat q, 0)
    CComplex.cMul (CComplex.cMul u (caComplexSqrt arg)) (CComplex.cMul u (caComplexSqrt arg)) =
      zx := by
  intro u
  have hqCNe : (CReal.ofRat q, (0 : CReal)) ≠ (0, 0) := fun h0 =>
    hqNe0 ((CReal.ofRat_inj (p := q) (q := 0)).mp (congrArg Prod.fst h0))
  have huMul : CComplex.cMul u (CReal.ofRat q, 0) =
    CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) zx := cComplex_cDiv_mul_cancel hqCNe
  have hq2Ne : CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat q, 0) ≠ (0, 0) := fun h0 =>
    (CComplex.cMul_eq_zero_iff.mp h0).elim hqCNe hqCNe
  have h1 : CComplex.cMul
      (CComplex.cMul (CComplex.cMul u (caComplexSqrt arg)) (CComplex.cMul u (caComplexSqrt arg)))
      (CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat q, 0)) =
      CComplex.cMul zx (CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat q, 0)) := by
    have ha : CComplex.cMul
        (CComplex.cMul (CComplex.cMul u (caComplexSqrt arg)) (CComplex.cMul u (caComplexSqrt arg)))
        (CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat q, 0)) =
        CComplex.cMul
          (CComplex.cMul (CComplex.cMul u (CReal.ofRat q, 0)) (CComplex.cMul u (CReal.ofRat q, 0)))
          (CComplex.cMul (caComplexSqrt arg) (caComplexSqrt arg)) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    have hSqQ : CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0))
        (caComplexSqrt (CReal.ofRat q, 0)) = (CReal.ofRat q, 0) :=
      sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)
    have hSqA : CComplex.cMul (caComplexSqrt arg) (caComplexSqrt arg) = arg :=
      sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)
    rw [ha, huMul, hSqA]
    have hb : CComplex.cMul
        (CComplex.cMul (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) zx)
          (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) zx)) arg =
        CComplex.cMul
          (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) (caComplexSqrt (CReal.ofRat q, 0)))
          (CComplex.cMul zx (CComplex.cMul zx arg)) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    rw [hb, hSqQ, hMulEqQ]
    apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  have hsub : CComplex.cMul (CComplex.cSub
      (CComplex.cMul (CComplex.cMul u (caComplexSqrt arg)) (CComplex.cMul u (caComplexSqrt arg)))
      zx) (CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat q, 0)) = (0, 0) := by
    have hd : CComplex.cMul (CComplex.cSub
        (CComplex.cMul (CComplex.cMul u (caComplexSqrt arg)) (CComplex.cMul u (caComplexSqrt arg)))
        zx) (CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat q, 0)) =
        CComplex.cSub
          (CComplex.cMul (CComplex.cMul (CComplex.cMul u (caComplexSqrt arg))
            (CComplex.cMul u (caComplexSqrt arg)))
            (CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat q, 0)))
          (CComplex.cMul zx (CComplex.cMul (CReal.ofRat q, 0) (CReal.ofRat q, 0))) := by
      apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cSub] <;> grind
    rw [hd, h1]; apply CComplex.ext <;> dsimp only [CComplex.cSub] <;> grind
  rcases CComplex.cMul_eq_zero_iff.mp hsub with h0 | h0
  · apply CComplex.ext
    · have := congrArg Prod.fst h0; dsimp only [CComplex.cSub] at this; grind
    · have := congrArg Prod.snd h0; dsimp only [CComplex.cSub] at this; grind
  · exact absurd h0 hq2Ne

set_option maxHeartbeats 400000 in
theorem caSqrt_scale_mpoly (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candPtr radPtr scalePtr eslot wEs : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {fi : Nat} {Nx Dx : FmpzMpoly} {es : List Nat} {ideal : List FmpzMpoly}
    {isVieta : Bool} {sc : Int} {vp : FmpzPoly} {zx : CComplex}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {Jrad : Cont []}
    (hStep0 : CaStep st st0 ar ar0 cs cs0) (hcs0Wf : cs0.Wf L) (hRadNeSc : radPtr ≠ scalePtr)
    (hGetF : cs0.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hSc1 : caFieldScale cs0 fi = 1)
    (hwfX : CaElemWf cs0 (.mpolyQ fi Nx Dx))
    (hDenX : caDen cs0.toRef (.mpolyQ fi Nx Dx) = some zx)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
            cell64 eslot wEs ⋆ CaFullSlot radPtr ⋆ CaFullSlot scalePtr ⋆
            CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st' cs' xPtr (.mpolyQ fi Nx Dx) R) m' → Q (0#64, ()) m')
    (hJrad : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (radE scaleE : CaElemRef)
      (dVal : CComplex) (P' : Mem 64 → Prop) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' → CaElemWf cs' radE → CaElemWf cs' scaleE →
      caFieldScale cs' (caElemFieldIdx radE) = 1 → caFieldScale cs' (caElemFieldIdx scaleE) = 1 →
      dVal ≠ (0, 0) →
      caDen cs'.toRef radE = some (CComplex.cMul (CComplex.cMul zx dVal) dVal) →
      caDen cs'.toRef scaleE = some dVal →
      (∀ q : Rat, scaleE = .rat q → q = 1 → dVal = (1, 0)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆
       cell64 eslot wEs ⋆ CaFullAt st' radPtr radE ⋆
       CaReadPre L st' cs' scalePtr scaleE
         (CaReadPre L st' cs' xPtr (.mpolyQ fi Nx Dx) R ⋆ P')) m' →
      Jrad () m') :
    wp Γ Q X
      (.call (as := [i64]) (bs := []) "ca_init" (Arg.var scalePtr, ()) fun _ =>
       .load i64 (Arg.var xPtr) fun ldFi =>
       .store (t := i64) (Arg.var ldFi) (Arg.var scalePtr)
       (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 104, ()) } fun p1 =>
        .load i64 (Arg.var p1.1) fun ldC =>
        .let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 64, ()) } fun p2 =>
        .store (t := i64) (Arg.var ldC) (Arg.var p2.1)
        (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 112, ()) } fun p3 =>
         .load i64 (Arg.var p3.1) fun ldE =>
         .let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 72, ()) } fun p4 =>
         .store (t := i64) (Arg.var ldE) (Arg.var p4.1)
         (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 120, ()) } fun p5 =>
          .load i64 (Arg.var p5.1) fun ldL =>
          .let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 80, ()) } fun p6 =>
          .store (t := i64) (Arg.var ldL) (Arg.var p6.1)
          (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 128, ()) } fun p7 =>
           .load i64 (Arg.var p7.1) fun ldA =>
           .let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 88, ()) } fun p8 =>
           .store (t := i64) (Arg.var ldA) (Arg.var p8.1)
           (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 136, ()) } fun p9 =>
            .load i64 (Arg.var p9.1) fun ldN1 =>
            .let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 96, ()) } fun p10 =>
            .store (t := i64) (Arg.var ldN1) (Arg.var p10.1)
            (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 136, ()) } fun p11 =>
             .load i64 (Arg.var p11.1) fun ldN2 =>
             .let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 136, ()) } fun p12 =>
             .store (t := i64) (Arg.var ldN2) (Arg.var p12.1)
             (.let_ { code := .add i64, args := (Arg.var scalePtr, Arg.imm 104, ()) } fun p13 =>
              .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_one"
                (Arg.var L.arenaPtr, Arg.var p13.1, ()) fun pOne =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var pOne.1, Arg.imm 0, ()) }
                  fun bOne =>
              .jnz (Arg.var bOne.1) (.ret (Arg.imm 0, ()))
                (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                   (Arg.var ctx, Arg.var radPtr, Arg.var xPtr, Arg.var scalePtr, ()) fun pM1 =>
                 .let_
                   { code := .cmp .eq i64 .bool rfl, args := (Arg.var pM1.1, Arg.imm 0, ()) }
                     fun bM1 =>
                 .jnz (Arg.var bM1.1) (.ret (Arg.imm 0, ()))
                   (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                      (Arg.var ctx, Arg.var radPtr, Arg.var radPtr, Arg.var scalePtr, ()) fun pM2 =>
                    .let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var pM2.1, Arg.imm 0, ()) }
                        fun bM2 =>
                    .jnz (Arg.var bM2.1) (.ret (Arg.imm 0, ())) (.jump Jrad ()))))))))))) m0 := by
  have ⟨es', ideal', isV', sc', vp', hGetF', hnvN, hnvD, hCanQ, _, hU32D⟩ := hwfX
  have hFEq : CaFieldEntry.mpoly es' ideal' isV' sc' vp' = .mpoly es ideal isVieta sc vp :=
    Option.some.inj (hGetF'.symm.trans hGetF)
  cases hFEq
  have hFWf := hcs0Wf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
  have hnvLt : Dx.nvars < 2 ^ 24 := by rw [hnvD]; exact hFWf.2.2.1
  have hCanD : mpolyIsCanonical Dx := hCanQ.2.2.1
  obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DSc, hS0⟩, hOS0⟩ := sep_iff.mp
    (by framecalc using hm0 : (CaFullSlot scalePtr ⋆ _) m0)
  have hm0Hdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, _, hStep0.1, by framecalc using hm0Hdr, fun mIn hmIn => ?_⟩
  dsimp only; wp_unfold
  obtain ⟨CtxNoAr, cPtrIn, ePtrIn, allocIn, hKeep0, hRepackAr⟩ := caSqrt_scale_keep_pack (m := mIn)
    (F := CaInitAt st0 scalePtr ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs ⋆
      CaFullSlot radPtr ⋆ MemDom DSc ⋆ PExtra) (by framecalc using hmIn)
  have hLdK : ∀ {m1 : Mem 64} {F1 : Mem 64 → Prop},
      (CaSqrtKeepX (CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R) xPtr cPtrIn ePtrIn
        fi Dx.terms.length allocIn Dx.nvars ⋆ F1) m1 →
      loadVal m1 i64 xPtr = some (BitVec.ofNat 64 fi) ∧
      loadVal m1 i64 (xPtr + 104#64) = some cPtrIn ∧
      loadVal m1 i64 (xPtr + 112#64) = some ePtrIn ∧
      loadVal m1 i64 (xPtr + 120#64) = some (BitVec.ofNat 64 Dx.terms.length) ∧
      loadVal m1 i64 (xPtr + 128#64) = some (BitVec.ofNat 64 allocIn) ∧
      loadVal m1 i64 (xPtr + 136#64) = some (BitVec.ofNat 64 Dx.nvars) := fun h => by
    obtain ⟨_, _, rfl, hd, ⟨_, h1, h2, h3, h4, h5, h6⟩, _⟩ := sep_iff.mp h
    exact ⟨loadVal_of_memSub (memSub_union_left hd) h1, loadVal_of_memSub (memSub_union_left hd) h2,
      loadVal_of_memSub (memSub_union_left hd) h3, loadVal_of_memSub (memSub_union_left hd) h4,
      loadVal_of_memSub (memSub_union_left hd) h5, loadVal_of_memSub (memSub_union_left hd) h6⟩
  unfold CaInitAt at hKeep0
  -- 7 shallow stores into `scalePtr`
  refine ⟨BitVec.ofNat 64 fi, (hLdK (by framecalc using hKeep0)).1, ?_⟩
  obtain ⟨hs1, hm1⟩ :=
    store_cell64 (BitVec.ofNat 64 fi) (by framecalc using hKeep0 : (cell64 scalePtr 0#64 ⋆ _) mIn)
  refine ⟨hs1, ?_⟩; generalize storeMem mIn i64 scalePtr (BitVec.ofNat 64 fi) = ms1 at hm1 ⊢
  refine ⟨cPtrIn, (hLdK (by framecalc using hm1)).2.1, ?_⟩
  obtain ⟨hs2, hm2⟩ :=
    store_cell64 cPtrIn (by framecalc using hm1 : (cell64 (scalePtr + 64#64) 0#64 ⋆ _) ms1)
  refine ⟨hs2, ?_⟩; generalize storeMem ms1 i64 (scalePtr + 64#64) cPtrIn = ms2 at hm2 ⊢
  refine ⟨ePtrIn, (hLdK (by framecalc using hm2)).2.2.1, ?_⟩
  obtain ⟨hs3, hm3⟩ :=
    store_cell64 ePtrIn (by framecalc using hm2 : (cell64 (scalePtr + 72#64) 0#64 ⋆ _) ms2)
  refine ⟨hs3, ?_⟩; generalize storeMem ms2 i64 (scalePtr + 72#64) ePtrIn = ms3 at hm3 ⊢
  refine ⟨BitVec.ofNat 64 Dx.terms.length, (hLdK (by framecalc using hm3)).2.2.2.1, ?_⟩
  obtain ⟨hs4, hm4⟩ :=
    store_cell64 (BitVec.ofNat 64 Dx.terms.length)
      (by framecalc using hm3 : (cell64 (scalePtr + 80#64) 0#64 ⋆ _) ms3)
  refine ⟨hs4, ?_⟩
  generalize storeMem ms3 i64 (scalePtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) = ms4 at hm4 ⊢
  refine ⟨BitVec.ofNat 64 allocIn, (hLdK (by framecalc using hm4)).2.2.2.2.1, ?_⟩
  obtain ⟨hs5, hm5⟩ :=
    store_cell64 (BitVec.ofNat 64 allocIn)
      (by framecalc using hm4 : (cell64 (scalePtr + 88#64) 0#64 ⋆ _) ms4)
  refine ⟨hs5, ?_⟩
  generalize storeMem ms4 i64 (scalePtr + 88#64) (BitVec.ofNat 64 allocIn) = ms5 at hm5 ⊢
  refine ⟨BitVec.ofNat 64 Dx.nvars, (hLdK (by framecalc using hm5)).2.2.2.2.2, ?_⟩
  obtain ⟨hs6, hm6⟩ :=
    store_cell64 (BitVec.ofNat 64 Dx.nvars)
      (by framecalc using hm5 : (cell64 (scalePtr + 96#64) 0#64 ⋆ _) ms5)
  refine ⟨hs6, ?_⟩
  generalize storeMem ms5 i64 (scalePtr + 96#64) (BitVec.ofNat 64 Dx.nvars) = ms6 at hm6 ⊢
  refine ⟨BitVec.ofNat 64 Dx.nvars, (hLdK (by framecalc using hm6)).2.2.2.2.2, ?_⟩
  obtain ⟨hs7, hm7⟩ :=
    store_cell64 (BitVec.ofNat 64 Dx.nvars)
      (by framecalc using hm6 : (cell64 (scalePtr + 136#64) 0#64 ⋆ _) ms6)
  refine ⟨hs7, ?_⟩
  generalize storeMem ms6 i64 (scalePtr + 136#64) (BitVec.ofNat 64 Dx.nvars) = ms7 at hm7 ⊢
  -- `fmpz_mpoly_one(arena, scalePtr + 104)`
  obtain ⟨mL0, mOD0, huD0, hdD0, hL0, hOD0⟩ := sep_iff.mp (by framecalc using hm7 :
    ((FlintArenaAt L.arenaPtr ar0 ⋆
      (cell64 (scalePtr + 104#64) 0#64 ⋆ cell64 (scalePtr + 112#64) 0#64 ⋆
       cell64 (scalePtr + 120#64) 0#64 ⋆ cell64 (scalePtr + 128#64) 0#64 ⋆
       cell64 (scalePtr + 136#64) (BitVec.ofNat 64 Dx.nvars))) ⋆ _) ms7)
  obtain ⟨mAr0, mDen0, huA0, hdA0, hAr0, hDen0⟩ := sep_iff.mp hL0
  have hDen0' : (fun m0 => ∃ c e : BitVec 64,
      (cell64 (scalePtr + 104#64) c ⋆ cell64 (scalePtr + 104#64 + 8#64) e ⋆
        cell64 (scalePtr + 104#64 + 16#64) 0#64 ⋆
       cell64 (scalePtr + 104#64 + 24#64) 0#64 ⋆
         cell64 (scalePtr + 104#64 + 32#64) (BitVec.ofNat 64 Dx.nvars)) m0) mDen0 :=
    ⟨0#64, 0#64, by
      simpa only [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide,
        show (104#64 : BitVec 64) + 16#64 = 120#64 by decide,
                                                        show (104#64 : BitVec 64) + 24#64 =
                                                          128#64 by decide,
        show (104#64 : BitVec 64) + 32#64 = 136#64 by decide] using hDen0⟩
  have hMpPre : ((FlintArenaAt L.arenaPtr ar0 ⋆ fun m0 => ∃ c e : BitVec 64,
      (cell64 (scalePtr + 104#64) c ⋆ cell64 (scalePtr + 104#64 + 8#64) e ⋆
        cell64 (scalePtr + 104#64 + 16#64) 0#64 ⋆
       cell64 (scalePtr + 104#64 + 24#64) 0#64 ⋆
         cell64 (scalePtr + 104#64 + 32#64) (BitVec.ofNat 64 Dx.nvars)) m0) ⋆ _) ms7 :=
    sep_iff.mpr ⟨mL0, mOD0, huD0, hdD0, sep_iff.mpr ⟨mAr0, mDen0, huA0, hdA0, hAr0, hDen0'⟩, hOD0⟩
  refine wp_call_spec hMpOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, ar0, Dx.nvars, _, hStep0.1, hStep0.2.2.1, hnvLt, hMpPre,
    fun rc1 ar1 m1 hrc1 har1 hExt1 => ?_⟩
  dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hLd1 := hLdK (by framecalc using hm1 :
      (CaSqrtKeepX (CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R) xPtr cPtrIn ePtrIn
        fi Dx.terms.length allocIn Dx.nvars ⋆ _) m1)
    have hm1U := sep_mono (P' := CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R)
      (fun _ h => h.1) (by framecalc using hm1 :
        (CaSqrtKeepX (CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R) xPtr cPtrIn ePtrIn
          fi Dx.terms.length allocIn Dx.nvars ⋆ _) m1)
    have hm1Ctx := hRepackAr ar1 _ m1 (by framecalc using hm1U)
    have hStep1 := CaStep.trans hStep0 (CaStep.of_arena hStep0.1 har1 hExt1)
    let scaleE : CaElemRef := .mpolyQ fi Dx ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩
    have hwfSc : CaElemWf cs0 scaleE := by
      refine
        ⟨es, ideal, isVieta, sc, vp, hGetF, hnvD, hnvD, mpolyQIsCanonical_over_one_sm hCanD, hU32D,
          ?_⟩
      intro t ht e he; simp at ht; subst ht; simp at he; rcases he with ⟨_, rfl⟩; decide
    let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs0.exts).env
    have hdNe0 : evalMpolyC Dx env ≠ (0, 0) := by
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some] at hDenX
      intro h0; simp only [env] at h0; simp only [h0, ↓reduceIte] at hDenX; cases hDenX
    have hDenSc : caDen cs0.toRef scaleE = some (evalMpolyC Dx env) := by
      simp only [caDen, scaleE, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some]
      have hOneV : evalMpolyC ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ env = (1, 0) := by
        simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros]
        rw [Rat.intCast_one, CReal.ofRat_one]
        apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
      have h1Ne : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := fun h => by
        have hlt := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
        rw [CReal.ofRat_zero, CReal.ofRat_one] at hlt
        exact hlt.2 (congrArg Prod.fst h).symm
      rw [hOneV]; simp only [h1Ne, ↓reduceIte]; congr 1
      rw [cComplex_cDiv_eq_iff h1Ne]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    let ScCells : Mem 64 → Prop :=
      cell64 scalePtr (BitVec.ofNat 64 fi) ⋆ cell64 (scalePtr + 8#64) 0#64 ⋆
      BigRat.AtRat st0 (scalePtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (scalePtr + 32#64) ⋆
      cell64 (scalePtr + 64#64) cPtrIn ⋆ cell64 (scalePtr + 72#64) ePtrIn ⋆
      cell64 (scalePtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
      cell64 (scalePtr + 88#64) (BitVec.ofNat 64 allocIn) ⋆
      cell64 (scalePtr + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
      FmpzMpolyAt st0 (scalePtr + 104#64) ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩
    have hRdSc1 := caSqrt_sden_readable
      (FOut := CaFullSlot radPtr ⋆ CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs)
      (F := MemDom DSc ⋆ PExtra)
        (by framecalc using hm1Ctx) hCanD hLd1.2.1 hLd1.2.2.1 hLd1.2.2.2.2.1
    -- `ca_mul(rad, x, scale)`
    have hMul1Pre : (CaCtxFullAt L ctx st0 ar1 cs0 ⋆
        CaBinPre L st0 cs0 radPtr xPtr scalePtr (.mpolyQ fi Nx Dx) scaleE
          (CaReadPre L st0 cs0 scalePtr scaleE
            (CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)) ⋆
           CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs)) m1 := by
      have hSwap : (CaCtxFullAt L ctx st0 ar1 cs0 ⋆ CaFullSlot radPtr ⋆
          (CaReadPre L st0 cs0 scalePtr scaleE
            (CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)) ⋆
           CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs)) m1 := by
        have s1 := sep_mono (P' := CaReadPre L st0 cs0 scalePtr scaleE
            (CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)))
          (fun _ ⟨hr, hInner⟩ => ⟨hr, by dsimp only [ScCells]; framecalc using hInner⟩)
          (by framecalc using hRdSc1 : (CaReadPre L st0 cs0 scalePtr scaleE
            (cell64 scalePtr (BitVec.ofNat 64 fi) ⋆ cell64 (scalePtr + 8#64) 0#64 ⋆
             BigRat.AtRat st0 (scalePtr + 16#64) 0 ⋆ FmpqPolyEmptySlot (scalePtr + 32#64) ⋆
             cell64 (scalePtr + 64#64) cPtrIn ⋆ cell64 (scalePtr + 72#64) ePtrIn ⋆
             cell64 (scalePtr + 80#64) (BitVec.ofNat 64 Dx.terms.length) ⋆
             cell64 (scalePtr + 88#64) (BitVec.ofNat 64 allocIn) ⋆
             cell64 (scalePtr + 96#64) (BitVec.ofNat 64 Dx.nvars) ⋆
             FmpzMpolyAt st0 (scalePtr + 104#64) ⟨Dx.nvars, [⟨1, List.replicate Dx.nvars 0⟩]⟩ ⋆
             CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R ⋆ (MemDom DSc ⋆ PExtra)) ⋆ _) m1)
        framecalc using s1
      exact caFullSlot_readable_to_binPre_ctx hSwap
        (fun mR hR => by
          obtain ⟨mSc, _, rfl, hdSc, ⟨_, hInner⟩, _⟩ := sep_iff.mp
            (by framecalc using hR : (CaReadPre L st0 cs0 scalePtr scaleE _ ⋆ _) mR)
          obtain ⟨mX, _, rfl, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp hInner
          exact CaReadable.mono_mem
            (memSub_trans (memSub_union_left hdX) (memSub_union_left hdSc)) hRdX)
        (fun mR hR => by
          obtain ⟨mSc, _, rfl, hdSc, ⟨hRdS, _⟩, _⟩ := sep_iff.mp
            (by framecalc using hR : (CaReadPre L st0 cs0 scalePtr scaleE _ ⋆ _) mR)
          exact CaReadable.mono_mem (memSub_union_left hdSc) hRdS)
    refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st0, ar1, cs0, .mpolyQ fi Nx Dx, scaleE, _, hStep1.1, har1,
      hwfX, hwfSc, hMul1Pre,
      fun rcM1 stM1 arM1 csM1 rad1 mM1 hrcM1 hStepM1 => ?_⟩
    dsimp only; refine ⟨fun h1M1 hwfR1 hscR1 hDenR1 _ hmM1 => ?_, fun h0M1 hmM1 => ?_⟩
    · subst h1M1; fbranch hbadM1 _hokM1; · exact absurd hbadM1 (by decide)
      have hStep0M1 := CaStep.trans hStep1 hStepM1
      have hcsM1Wf : csM1.Wf L :=
        (caCtxFullAt_unpack
          (by framecalc using hmM1 : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ _) mM1)).1
      have hmM1Lift := sep_mono
          (P := CaReadPre L st0 cs0 scalePtr scaleE
            (CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)))
          (P' := CaReadPre L stM1 csM1 scalePtr scaleE
            (CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)))
        (by
          rintro _ ⟨hRdS, hInner⟩
          exact ⟨CaReadable.mono hStepM1.2.1 hStepM1.2.2.2.2.1 hRdS,
            sep_mono (P := CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R)
              (P' := CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R)
              (by rintro _ ⟨hRdX, hR⟩; exact
                ⟨CaReadable.mono hStepM1.2.1 hStepM1.2.2.2.2.1 hRdX, hR⟩) hInner⟩)
        (by framecalc using hmM1 : (CaReadPre L st0 cs0 scalePtr scaleE _ ⋆ _) mM1)
      -- `ca_mul(rad, rad, scale)`
      have hMul2Pre : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆
          CaBinPre L stM1 csM1 radPtr radPtr scalePtr rad1 scaleE
            (CaReadPre L stM1 csM1 scalePtr scaleE
              (CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)) ⋆
             CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs)) mM1 := by
        obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (by framecalc using hmM1Lift :
          (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ (CaFullAt stM1 radPtr rad1 ⋆
            (CaReadPre L stM1 csM1 scalePtr scaleE
              (CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)) ⋆
             CaFullSlot resPtr ⋆ CaFullSlot candPtr ⋆ cell64 eslot wEs))) mM1)
        obtain ⟨mR1, mRest, rfl, hdRR, hR1, hRest⟩ := sep_iff.mp hO
        refine sep_iff.mpr ⟨mCtx, mR1.union mRest, hu, hd, hCtx, ?_⟩
        unfold CaBinPre; simp only [hRadNeSc, ↓reduceIte]
        exact sep_iff.mpr ⟨mR1, mRest, rfl, hdRR, hR1, fun h => absurd rfl h, fun _ => by
          obtain ⟨mSc, _, rfl, hdSc, ⟨hRdS, _⟩, _⟩ := sep_iff.mp (by framecalc using hRest :
            (CaReadPre L stM1 csM1 scalePtr scaleE _ ⋆ _) mRest)
          exact CaReadable.mono_mem (memSub_union_left hdSc) hRdS, hRest⟩
      have hscScM1 : caFieldScale csM1 (caElemFieldIdx scaleE) = 1 := by
        rw [caFieldScale_elem_mono hcs0Wf hStepM1.2.2.2.2.1 hwfSc]; exact hSc1
      refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stM1, arM1, csM1, rad1, scaleE, _, hStep0M1.1, hStep0M1.2.2.1, hwfR1,
        caElemWf_mono_ctx hStepM1.2.2.2.2.1 hwfSc, hMul2Pre,
        fun rcM2 stM2 arM2 csM2 rad2 mM2 hrcM2 hStepM2 => ?_⟩
      dsimp only; refine ⟨fun h1M2 hwfR2 hscR2 hDenR2 _ hmM2 => ?_, fun h0M2 hmM2 => ?_⟩
      · subst h1M2; fbranch hbadM2 _hokM2; · exact absurd hbadM2 (by decide)
        wp_unfold
        have hStep0M2 := CaStep.trans hStep0M1 hStepM2
        have hcs0M2 : cs0.Extends csM2 :=
          CaCtxState.Extends.trans hStepM1.2.2.2.2.1 hStepM2.2.2.2.2.1
        have hmM2Lift := sep_mono
            (P := CaReadPre L stM1 csM1 scalePtr scaleE
              (CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)))
            (P' := CaReadPre L stM2 csM2 scalePtr scaleE
              (CaReadPre L stM2 csM2 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)))
          (by
            rintro _ ⟨hRdS, hInner⟩
            exact ⟨CaReadable.mono hStepM2.2.1 hStepM2.2.2.2.2.1 hRdS,
              sep_mono (P := CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R)
                (P' := CaReadPre L stM2 csM2 xPtr (.mpolyQ fi Nx Dx) R)
                (by rintro _ ⟨hRdX, hR⟩; exact
                  ⟨CaReadable.mono hStepM2.2.1 hStepM2.2.2.2.2.1 hRdX, hR⟩) hInner⟩)
          (by framecalc using hmM2 : (CaReadPre L stM1 csM1 scalePtr scaleE _ ⋆ _) mM2)
        have hDenR1' : caDen csM1.toRef rad1 = some (CComplex.cMul zx (evalMpolyC Dx env)) :=
          (hDenR1 (caFieldCompatible_of_scale_one hSc1 hSc1)).1 _ _ hDenX hDenSc
        have hDenR2' : caDen csM2.toRef rad2 =
          some (CComplex.cMul (CComplex.cMul zx (evalMpolyC Dx env)) (evalMpolyC Dx env)) :=
          (hDenR2 (caFieldCompatible_of_scale_one (hscR1 hSc1 hSc1) hscScM1)).1 _ _ hDenR1'
            (caDen_mono_ctx hcs0Wf hStepM1.2.2.2.2.1 hDenSc)
        exact hJrad stM2 arM2 csM2 rad2 scaleE (evalMpolyC Dx env)
          (ScCells ⋆ MemDom DSc ⋆ PExtra) mM2
          hStep0M2 hwfR2 (caElemWf_mono_ctx hcs0M2 hwfSc) (hscR2 (hscR1 hSc1 hSc1) hscScM1)
          (by rw [caFieldScale_elem_mono hcs0Wf hcs0M2 hwfSc]; exact hSc1) hdNe0 hDenR2'
          (caDen_mono_ctx hcs0Wf hcs0M2 hDenSc) (fun _ h _ => by dsimp only [scaleE] at h; cases h)
          (by framecalc using hmM2Lift)
      · subst h0M2; fbranch _hokM2 hbadM2
        · wp_unfold
          have s1 := sep_mono
              (P := CaReadPre L stM1 csM1 scalePtr scaleE
                (CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)))
              (P' :=
                CaReadPre L stM2 csM2 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra))
            (by
              rintro _ ⟨_, hInner⟩
              exact sep_mono (P := CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R)
                (P' := CaReadPre L stM2 csM2 xPtr (.mpolyQ fi Nx Dx) R)
                (by rintro _ ⟨hr, hR⟩; exact ⟨CaReadable.mono hStepM2.2.1 hStepM2.2.2.2.2.1 hr, hR⟩)
                  hInner)
            (by framecalc using hmM2 : (CaReadPre L stM1 csM1 scalePtr scaleE _ ⋆ _) mM2)
          exact hFail stM2 arM2 csM2 _ mM2 (CaStep.trans hStep0M1 hStepM2) (by framecalc using s1)
        · exact absurd rfl hbadM2
    · subst h0M1; fbranch _hokM1 hbadM1
      · wp_unfold
        have s1 := sep_mono
            (P := CaReadPre L st0 cs0 scalePtr scaleE
              (CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra)))
            (P' :=
              CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R ⋆ (ScCells ⋆ MemDom DSc ⋆ PExtra))
          (by
            rintro _ ⟨_, hInner⟩
            exact sep_mono (P := CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R)
              (P' := CaReadPre L stM1 csM1 xPtr (.mpolyQ fi Nx Dx) R)
              (by rintro _ ⟨hr, hR⟩; exact ⟨CaReadable.mono hStepM1.2.1 hStepM1.2.2.2.2.1 hr, hR⟩)
                hInner)
          (by framecalc using hmM1 : (CaReadPre L st0 cs0 scalePtr scaleE _ ⋆ _) mM1)
        exact hFail stM1 arM1 csM1 _ mM1 (CaStep.trans hStep1 hStepM1) (by framecalc using s1)
      · exact absurd rfl hbadM1
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have hm1U := sep_mono (P' := CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R)
        (fun _ h => h.1) (by framecalc using hm1 :
          (CaSqrtKeepX (CtxNoAr ⋆ CaReadPre L st0 cs0 xPtr (.mpolyQ fi Nx Dx) R) xPtr cPtrIn ePtrIn
            fi Dx.terms.length allocIn Dx.nvars ⋆ _) m1)
      have hm1Ctx := hRepackAr ar1 _ m1 (by framecalc using hm1U)
      exact hFail st0 ar1 cs0 _ m1 (CaStep.trans hStep0 (CaStep.of_arena hStep0.1 har1 hExt1))
        (by framecalc using hm1Ctx)
    · exact absurd rfl hbad1

/-! ### Helper 3: Conjugate-product & rational-ratio reuse (`caSqrt_ratio_try` + `caSqrt_prod_try`)
-/

theorem caSqrt_ratio_try (Γ : Env)
    (hCaDiv : Γ.Has "ca_div" caDivFullSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr prodPtr ratPtr wPtr gPtr candPtr : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {x rkE : CaElemRef} {k aidx : Nat} {zx arg : CComplex} {ek : CaExtEntry}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {Jnext : Cont []}
    (hStep0 : CaStep st st0 ar ar0 cs cs0) (hcsWf : cs.Wf L) (hcs0Wf : cs0.Wf L)
    (hwfX : CaElemWf cs x) (hscX : caFieldScale cs (caElemFieldIdx x) = 1)
    (hDenX : caDen cs.toRef x = some zx)
    (hGetE : cs0.exts[k]? = some ek) (hKindE : ek.kind = .sqrtOf arg)
    (haidxLt : aidx < cs0.args.length) (hGetArg : cs0.args[aidx]? = some rkE)
    (hwfRk : CaElemWf cs0 rkE) (hscRk : caFieldScale cs0 (caElemFieldIdx rkE) = 1)
    (hDenRk : caDen cs0.toRef rkE = some arg)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
            CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
            CaReadPre L st0 cs0 xPtr x R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      ((∃ w : CComplex, caDen cs'.toRef xr = some w ∧ CComplex.cMul w w = zx) ∨
        ∃ tag, xr = .special tag) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
        CaReadPre L st' cs' xPtr x R) m' → Q (1#64, ()) m')
    (hJnext : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
       CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
       CaReadPre L st' cs' xPtr x R) m' → Jnext () m') :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Jb => Blocks.cons (fun _ => .jump Jnext ()) Blocks.nil)
       fun Jb =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
         (Arg.var ctx, Arg.var ratPtr, Arg.var xPtr,
          Arg.var (L.argsPtr + BitVec.ofNat 64 (144 * aidx)), ()) fun pD =>
       .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var pD.1, Arg.imm 0, ()) } fun bD =>
       .jnz (Arg.var bD.1)
         (.let_ { code := .add i64, args := (Arg.var ratPtr, Arg.imm 8, ()) } fun pSp =>
          .load i64 (Arg.var pSp.1) fun sp =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var sp, Arg.imm 0, ()) } fun bSp =>
          .jnz (Arg.var bSp.1)
            (.load i64 (Arg.var ratPtr) fun fi =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var fi, Arg.imm 0, ()) } fun bFi =>
             .jnz (Arg.var bFi.1)
               (.let_ { code := .add i64, args := (Arg.var ratPtr, Arg.imm 16, ()) } fun pN =>
                .load i64 (Arg.var pN.1) fun qn =>
                .let_
                  { code := .cmp .ne i64 .bool rfl, args := (Arg.var qn, Arg.imm 1, ()) } fun bN =>
                .jnz (Arg.var bN.1)
                  (.let_ { code := .add i64, args := (Arg.var ratPtr, Arg.imm 16, ()) } fun pQ =>
                   .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
                     (Arg.var ctx, Arg.var wPtr, Arg.var pQ.1, ()) fun pW =>
                   .let_
                     { code := .cmp .ne i64 .bool rfl, args := (Arg.var pW.1, Arg.imm 0, ()) }
                       fun bW =>
                   .jnz (Arg.var bW.1)
                     (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_ext_gen"
                        (Arg.var ctx, Arg.var gPtr, Arg.var (BitVec.ofNat 64 k), ()) fun pG =>
                      .let_
                        { code := .cmp .ne i64 .bool rfl, args := (Arg.var pG.1, Arg.imm 0, ()) }
                          fun bG =>
                      .jnz (Arg.var bG.1)
                        (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                           (Arg.var ctx, Arg.var candPtr, Arg.var wPtr, Arg.var gPtr, ()) fun pM =>
                         .let_
                           { code := .cmp .ne i64 .bool rfl, args := (Arg.var pM.1, Arg.imm 0, ()) }
                             fun bM =>
                         .jnz (Arg.var bM.1)
                           (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_certify_sqrt_sign"
                              (Arg.var ctx, Arg.var candPtr, Arg.var xPtr, ()) fun pC =>
                            .let_
                              { code := .cmp .ne i64 .bool rfl, args :=
                                (Arg.var pC.1, Arg.imm 0, ()) } fun bC =>
                            .jnz (Arg.var bC.1)
                              (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
                                 (Arg.var ctx, Arg.var resPtr, Arg.var candPtr, ()) fun pCp =>
                               .ret (Arg.var pCp.1, ()))
                              (.jump Jb.1 ()))
                           (.jump Jb.1 ()))
                        (.jump Jb.1 ()))
                     (.jump Jb.1 ()))
                  (.jump Jb.1 ()))
               (.jump Jb.1 ()))
            (.jump Jb.1 ()))
         (.jump Jb.1 ())) m0 := by
  have hscX0 : caFieldScale cs0 (caElemFieldIdx x) = 1 := by
    rw [caFieldScale_elem_mono hcsWf hStep0.2.2.2.2.1 hwfX]; exact hscX
  have hDenX0 : caDen cs0.toRef x = some zx := caDen_mono_ctx hcsWf hStep0.2.2.2.2.1 hDenX
  have hkLt0 : k < cs0.exts.length := (List.getElem?_eq_some_iff.mp hGetE).1
  have hkToNat : (BitVec.ofNat 64 k).toNat = k := by
    have : cs0.exts.length ≤ L.extCap := hcs0Wf.2.1
    have : L.extCap < 2 ^ 24 := hcs0Wf.1.2.2.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wp_join0 (fun mN => ∃ stN arN csN, CaStep st stN ar arN cs csN ∧
      (CaCtxFullAt L ctx stN arN csN ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
       CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
       CaReadPre L stN csN xPtr x R) mN)
    (fun _ mN ⟨stN, arN, csN, hStN, hmN⟩ => by
        simp only [Blocks.get]; wp_unfold; exact hJnext stN arN csN mN hStN hmN)
    (fun Jb hJb => ?_)
  have hDivPre : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆
      CaBinPre L st0 cs0 ratPtr xPtr (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) x rkE
        (CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆
         CaFullSlot candPtr ⋆ CaReadPre L st0 cs0 xPtr x R)) m0 :=
    caFullSlot_readable_to_binPre_ctx (by framecalc using hm0)
      (fun mR hR => by
        obtain ⟨mX, _, rfl, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp
          (by framecalc using hR : (CaReadPre L st0 cs0 xPtr x R ⋆ _) mR)
        exact CaReadable.mono_mem (memSub_union_left hdX) hRdX)
      (fun _ _ => Or.inr (Or.inl ⟨aidx, haidxLt, rfl, hGetArg⟩))
  refine wp_call_spec hCaDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st0, ar0, cs0, x, rkE, _, hStep0.1, hStep0.2.2.1,
    caElemWf_mono_ctx hStep0.2.2.2.2.1 hwfX, hwfRk, hDivPre,
    fun rc1 st1 ar1 cs1 ratE m1 hrc1 hStep1 => ?_⟩
  have hStep01 := CaStep.trans hStep0 hStep1
  dsimp only; refine ⟨fun h11 hwfR1 _ hDenR1 _ hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch _hok1 hbad1; rotate_left; · exact absurd hbad1 (by decide)
    wp_unfold
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)).1
    have hm1L := sep_mono (P' := CaReadPre L st1 cs1 xPtr x R)
      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep1.2.1 hStep1.2.2.2.2.1 hr, hR⟩)
      (by framecalc using hm1 : (CaReadPre L st0 cs0 xPtr x R ⋆ _) m1)
    have hToJb1 : Jb () m1 := by
      have s1 := sep_mono (P' := CaFullSlot ratPtr) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hm1L : (CaFullAt st1 ratPtr ratE ⋆ _) m1)
      exact hJb m1 ⟨st1, ar1, cs1, hStep01, by framecalc using s1⟩
    obtain ⟨sp1, fi1, qn1, _, hldSp1, hldFi1, hldQn1, _, hRat1, _⟩ :=
      caFullAt_load_fields_sm hcs1Wf hwfR1
        (by framecalc using hm1L : (CaFullAt st1 ratPtr ratE ⋆ _) m1)
    refine ⟨sp1, hldSp1, ?_⟩; fbranch hSp0 hSpNz; rotate_left; · exact hToJb1
    refine ⟨fi1, hldFi1, ?_⟩; fbranch hFi0 hFiNz; rotate_left; · exact hToJb1
    refine ⟨qn1, hldQn1, ?_⟩; fbranch hQnNz hQnZ; rotate_left; · exact hToJb1
    obtain ⟨q, hRatEq, hQnIff, _⟩ := hRat1 hSp0 hFi0
    have hqNe0 : q ≠ 0 := fun h0 => hQnNz (hQnIff.mpr h0)
    subst hRatEq
    -- `ca_sqrt_rat(ctx, w, &rat->q)`
    have hPreW : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot wPtr ⋆
        (fun mR => BigRatReads st1 mR (ratPtr + 16#64) q ∧
          (CaFullAt st1 ratPtr (.rat q) ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
           CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆ CaReadPre L st1 cs1 xPtr x R) mR)) m1 := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm1L :
        ((CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot wPtr) ⋆
         (CaFullAt st1 ratPtr (.rat q) ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
          CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆ CaReadPre L st1 cs1 xPtr x R)) m1)
      have hRdRat : CaReads st1 mO ratPtr (.rat q) :=
        caFullAt_to_caReads (by framecalc using hO : (CaFullAt st1 ratPtr (.rat q) ⋆ _) mO)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨hRdRat.2.2, hO⟩⟩
    refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar1, cs1, q, _, hStep01.1, hStep01.2.2.1, hPreW,
      fun rc2 st2 ar2 cs2 wE m2 hrc2 hStep2 => ?_⟩
    have hStep02 := CaStep.trans hStep01 hStep2
    dsimp only; refine ⟨fun h12 hwfW hscW hDenW hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch _hok2 hbad2; rotate_left; · exact absurd hbad2 (by decide)
      have hcs2Wf : cs2.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hm2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ _) m2)).1
      have hcs02 : cs0.Extends cs2 := CaCtxState.Extends.trans hStep1.2.2.2.2.1 hStep2.2.2.2.2.1
      obtain ⟨e0, e2, h0E, h2E, hke2, _, _, _⟩ := hcs02.2.2.2.1 k hkLt0
      have he0Eq : e0 = ek := Option.some.inj (h0E.symm.trans hGetE)
      have hKindE2 : e2.kind = .sqrtOf arg := by rw [hke2, he0Eq, hKindE]
      -- `ca_set_ext_gen(ctx, g, k)`
      refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar2, cs2, _, hStep02.1, hStep02.2.2.1,
        by framecalc using hm2, fun rc3 st3 ar3 cs3 gE m3 hrc3 hStep3 hExts3 => ?_⟩
      have hStep03 := CaStep.trans hStep02 hStep3
      dsimp only; refine ⟨fun h13 hwfG hscG hDenG hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch _hok3 hbad3; rotate_left; · exact absurd hbad3 (by decide)
        have hStep13 := CaStep.trans hStep2 hStep3
        have hm3L : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullSlot candPtr ⋆ CaFullAt st3 wPtr wE ⋆
            CaFullAt st3 gPtr gE ⋆ CaFullSlot ratPtr ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
            CaReadPre L st3 cs3 xPtr x R) m3 := by
          have s1 := sep_mono (P' := CaFullAt st3 wPtr wE) (fun _ h => CaFullAt.mono hStep3.2.1 h)
            (by framecalc using hm3 : (CaFullAt st2 wPtr wE ⋆ _) m3)
          have s2 := sep_mono (P' := CaFullSlot ratPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using s1 : (CaFullAt st1 ratPtr (.rat q) ⋆ _) m3)
          have s3 := sep_mono (P' := CaReadPre L st3 cs3 xPtr x R)
            (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep13.2.1 hStep13.2.2.2.2.1 hr, hR⟩)
            (by framecalc using s2 : (CaReadPre L st1 cs1 xPtr x R ⋆ _) m3)
          framecalc using s3
        -- `ca_mul(ctx, cand, w, g)`
        have hMulPre : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆
            CaBinPre L st3 cs3 candPtr wPtr gPtr wE gE
              (CaFullAt st3 wPtr wE ⋆ CaFullAt st3 gPtr gE ⋆ CaFullSlot ratPtr ⋆
               CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆ CaReadPre L st3 cs3 xPtr x R)) m3 :=
          caFullSlot_readable_to_binPre_ctx (by framecalc using hm3L)
            (fun _ hR =>
              Or.inl (caFullAt_to_caReads (R := CaFullAt st3 gPtr gE ⋆ CaFullSlot ratPtr ⋆
              CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
                CaReadPre L st3 cs3 xPtr x R) (by framecalc using hR)))
            (fun _ hR =>
              Or.inl (caFullAt_to_caReads (R := CaFullAt st3 wPtr wE ⋆ CaFullSlot ratPtr ⋆
              CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
                CaReadPre L st3 cs3 xPtr x R) (by framecalc using hR)))
        have hscW3 : caFieldScale cs3 (caElemFieldIdx wE) = 1 := by
          rw [caFieldScale_elem_mono hcs2Wf hStep3.2.2.2.2.1 hwfW]; exact hscW
        refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar3, cs3, wE, gE, _, hStep03.1, hStep03.2.2.1,
          caElemWf_mono_ctx hStep3.2.2.2.2.1 hwfW, hwfG, hMulPre,
          fun rc4 st4 ar4 cs4 candE m4 hrc4 hStep4 => ?_⟩
        have hStep04 := CaStep.trans hStep03 hStep4
        dsimp only; refine ⟨fun h14 hwfC hscC hDenC _ hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch _hok4 hbad4; rotate_left; · exact absurd hbad4 (by decide)
          have hm4L : (CaCtxFullAt L ctx st4 ar4 cs4 ⋆ CaFullAt st4 candPtr candE ⋆
              CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot ratPtr ⋆ CaFullSlot resPtr ⋆
              CaFullSlot prodPtr ⋆ CaReadPre L st4 cs4 xPtr x R) m4 := by
            have s1 := sep_mono (P' := CaFullSlot wPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hm4 : (CaFullAt st3 wPtr wE ⋆ _) m4)
            have s2 := sep_mono (P' := CaFullSlot gPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using s1 : (CaFullAt st3 gPtr gE ⋆ _) m4)
            have s3 := sep_mono (P' := CaReadPre L st4 cs4 xPtr x R)
              (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep4.2.1 hStep4.2.2.2.2.1 hr, hR⟩)
              (by framecalc using s2 : (CaReadPre L st3 cs3 xPtr x R ⋆ _) m4)
            framecalc using s3
          -- `ca_certify_sqrt_sign(ctx, cand, x)`
          have hCertPre : (CaCtxFullAt L ctx st4 ar4 cs4 ⋆ CaFullAt st4 candPtr candE ⋆
              CaReadPre L st4 cs4 xPtr x (CaReadPre L st4 cs4 xPtr x R ⋆ CaFullSlot wPtr ⋆
                CaFullSlot gPtr ⋆ CaFullSlot ratPtr ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr)) m4 :=
                  by
            obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm4L :
              ((CaCtxFullAt L ctx st4 ar4 cs4 ⋆ CaFullAt st4 candPtr candE) ⋆
               (CaReadPre L st4 cs4 xPtr x R ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆
                CaFullSlot ratPtr ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr)) m4)
            obtain ⟨mX, _, huX, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp (by framecalc using hO :
              (CaReadPre L st4 cs4 xPtr x R ⋆ _) mO)
            exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
              ⟨CaReadable.mono_mem (by rw [← huX]; exact memSub_union_left hdX) hRdX, hO⟩⟩
          refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar4, cs4, candE, x, _, hStep04.1, hStep04.2.2.1, hwfC,
            caElemWf_mono_ctx hStep04.2.2.2.2.1 hwfX, hCertPre,
            fun rc5 st5 ar5 cs5 cand5 m5 hrc5 hStep5 => ?_⟩
          have hStep05 := CaStep.trans hStep04 hStep5
          dsimp only; refine ⟨fun h15 hwfC5 hscC5 hPmC5 _ _ hm5 => ?_, fun h05 hm5 => ?_⟩
          · subst h15; fbranch _hok5 hbad5; rotate_left; · exact absurd hbad5 (by decide)
            have hm5L := sep_mono (P' := CaReadPre L st5 cs5 xPtr x R)
              (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep5.2.1 hStep5.2.2.2.2.1 hr, hR⟩)
              (by framecalc using hm5 : (CaReadPre L st4 cs4 xPtr x R ⋆ _) m5)
            have hCpPre : (CaCtxFullAt L ctx st5 ar5 cs5 ⋆
                CaUnaryPre L st5 cs5 resPtr candPtr cand5
                  (CaFullAt st5 candPtr cand5 ⋆ CaReadPre L st5 cs5 xPtr x R ⋆
                   CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot ratPtr ⋆
                     CaFullSlot prodPtr)) m5 :=
              caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm5L)
                (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaReadPre L st5 cs5 xPtr x R ⋆
                  CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot ratPtr ⋆
                    CaFullSlot prodPtr) (by framecalc using hR)))
            refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
            refine Or.inl ⟨L, st5, ar5, cs5, cand5, _, hStep05.1, hStep05.2.2.1, hwfC5, hCpPre,
              fun rc6 ar6 m6 hrc6 har6 hExt6 => ?_⟩
            dsimp only; refine ⟨fun h16 hm6 => ?_, fun h06 hm6 => ?_⟩
            · subst h16; wp_unfold
              have hCandDen4 : caDen cs4.toRef candE =
                  some (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) (caComplexSqrt arg)) := by
                rw [(hDenC (caFieldCompatible_of_scale_one hscW3 hscG)).1 _ _
                  (caDen_mono_ctx hcs2Wf hStep3.2.2.2.2.1 hDenW)
                  (by rw [hDenG e2 (by rw [hExts3, hkToNat]; exact h2E), hKindE2])]
                rfl
              have hCandSq : CComplex.cMul
                (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) (caComplexSqrt arg))
                  (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) (caComplexSqrt arg)) = zx := by
                have h1 : CComplex.cMul
                  (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) (caComplexSqrt arg))
                    (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) (caComplexSqrt arg)) =
                    CComplex.cMul
                      (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0))
                        (caComplexSqrt (CReal.ofRat q, 0)))
                      (CComplex.cMul (caComplexSqrt arg) (caComplexSqrt arg)) := by
                  apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
                have hSqQ : CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0))
                  (caComplexSqrt (CReal.ofRat q, 0)) =
                    (CReal.ofRat q, 0) := sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)
                have hSqA : CComplex.cMul (caComplexSqrt arg) (caComplexSqrt arg) = arg :=
                  sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)
                rw [h1, hSqQ, hSqA]
                by_cases hArg0 : arg = (0, 0)
                · by_cases hzx0 : zx = (0, 0)
                  · rw [hArg0, hzx0]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
                  · exfalso
                    have hNone := (hDenR1 (caFieldCompatible_of_scale_one hscX0 hscRk) hscRk).2.2
                      zx hDenX0 hzx0 (hArg0 ▸ hDenRk)
                    simp [caDen] at hNone
                · rcases (hDenR1 (caFieldCompatible_of_scale_one hscX0 hscRk) hscRk).2.1
                    zx arg hDenX0 hDenRk hArg0 with hDiv | ⟨_, hSp⟩
                  · simp only [caDen] at hDiv
                    have hEq := Option.some.inj hDiv
                    rw [hEq, cComplex_cDiv_mul_cancel hArg0]
                  · cases hSp
              refine hSucc st5 ar6 cs5 cand5 _ m6
                (CaStep.trans hStep05 (CaStep.of_arena hStep05.1 har6 hExt6)) hwfC5
                (hscC5 (hscC hscW3 hscG)) ?_ (by framecalc using hm6)
              left
              rcases hPmC5 _ hCandDen4 with hPos | hNeg
              · exact ⟨_, hPos, hCandSq⟩
              · refine ⟨caCNeg _, hNeg, ?_⟩
                rw [← hCandSq]; apply CComplex.ext <;> dsimp only [caCNeg, CComplex.cMul] <;> grind
            · subst h06; wp_unfold
              exact hFail st5 ar6 cs5 _ m6
                (CaStep.trans hStep05 (CaStep.of_arena hStep05.1 har6 hExt6))
                  (by framecalc using hm6)
          · subst h05; fbranch hbad5 _hok5; · exact absurd rfl hbad5
            have s1 := sep_mono (P' := CaReadPre L st5 cs5 xPtr x R)
              (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep5.2.1 hStep5.2.2.2.2.1 hr, hR⟩)
              (by framecalc using hm5 : (CaReadPre L st4 cs4 xPtr x R ⋆ _) m5)
            exact hJb m5 ⟨st5, ar5, cs5, hStep05, by framecalc using s1⟩
        · subst h04; fbranch hbad4 _hok4; · exact absurd rfl hbad4
          have s1 := sep_mono (P' := CaFullSlot wPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hm4 : (CaFullAt st3 wPtr wE ⋆ _) m4)
          have s2 := sep_mono (P' := CaFullSlot gPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using s1 : (CaFullAt st3 gPtr gE ⋆ _) m4)
          have s3 := sep_mono (P' := CaReadPre L st4 cs4 xPtr x R)
            (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep4.2.1 hStep4.2.2.2.2.1 hr, hR⟩)
            (by framecalc using s2 : (CaReadPre L st3 cs3 xPtr x R ⋆ _) m4)
          exact hJb m4 ⟨st4, ar4, cs4, hStep04, by framecalc using s3⟩
      · subst h03; fbranch hbad3 _hok3; · exact absurd rfl hbad3
        have hStep13 := CaStep.trans hStep2 hStep3
        have s1 := sep_mono (P' := CaFullSlot wPtr) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hm3 : (CaFullAt st2 wPtr wE ⋆ _) m3)
        have s2 := sep_mono (P' := CaFullSlot ratPtr) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using s1 : (CaFullAt st1 ratPtr (.rat q) ⋆ _) m3)
        have s3 := sep_mono (P' := CaReadPre L st3 cs3 xPtr x R)
          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep13.2.1 hStep13.2.2.2.2.1 hr, hR⟩)
          (by framecalc using s2 : (CaReadPre L st1 cs1 xPtr x R ⋆ _) m3)
        exact hJb m3 ⟨st3, ar3, cs3, hStep03, by framecalc using s3⟩
    · subst h02; fbranch hbad2 _hok2; · exact absurd rfl hbad2
      have s1 := sep_mono (P' := CaFullSlot ratPtr) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hm2 : (CaFullAt st1 ratPtr (.rat q) ⋆ _) m2)
      have s2 := sep_mono (P' := CaReadPre L st2 cs2 xPtr x R)
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep2.2.1 hStep2.2.2.2.2.1 hr, hR⟩)
        (by framecalc using s1 : (CaReadPre L st1 cs1 xPtr x R ⋆ _) m2)
      exact hJb m2 ⟨st2, ar2, cs2, hStep02, by framecalc using s2⟩
  · subst h01; fbranch hbad1 _hok1; · exact absurd rfl hbad1
    have s1 := sep_mono (P' := CaReadPre L st1 cs1 xPtr x R)
      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep1.2.1 hStep1.2.2.2.2.1 hr, hR⟩)
      (by framecalc using hm1 : (CaReadPre L st0 cs0 xPtr x R ⋆ _) m1)
    exact hJb m1 ⟨st1, ar1, cs1, hStep01, by framecalc using s1⟩

theorem caSqrt_prod_try (Γ : Env)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    (hCaDiv : Γ.Has "ca_div" caDivFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr prodPtr ratPtr wPtr gPtr candPtr : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {x rkE : CaElemRef} {k aidx : Nat} {zx arg : CComplex} {ek : CaExtEntry}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {Jratio : Cont []}
    (hStep0 : CaStep st st0 ar ar0 cs cs0) (hcsWf : cs.Wf L) (hcs0Wf : cs0.Wf L)
    (hwfX : CaElemWf cs x) (hscX : caFieldScale cs (caElemFieldIdx x) = 1)
    (hDenX : caDen cs.toRef x = some zx)
    (hGetE : cs0.exts[k]? = some ek) (hKindE : ek.kind = .sqrtOf arg)
    (haidxLt : aidx < cs0.args.length) (hGetArg : cs0.args[aidx]? = some rkE)
    (hwfRk : CaElemWf cs0 rkE) (hscRk : caFieldScale cs0 (caElemFieldIdx rkE) = 1)
    (hDenRk : caDen cs0.toRef rkE = some arg)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
            CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
            CaReadPre L st0 cs0 xPtr x R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      ((∃ w : CComplex, caDen cs'.toRef xr = some w ∧ CComplex.cMul w w = zx) ∨
        ∃ tag, xr = .special tag) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
        CaReadPre L st' cs' xPtr x R) m' → Q (1#64, ()) m')
    (hJratio : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' → cs0.Extends cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ CaFullSlot prodPtr ⋆
       CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆
       CaReadPre L st' cs' xPtr x R) m' → Jratio () m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
         (Arg.var ctx, Arg.var prodPtr, Arg.var xPtr,
          Arg.var (L.argsPtr + BitVec.ofNat 64 (144 * aidx)), ()) fun pM0 =>
       .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var pM0.1, Arg.imm 0, ()) } fun bM0 =>
       .jnz (Arg.var bM0.1)
         (.let_ { code := .add i64, args := (Arg.var prodPtr, Arg.imm 8, ()) } fun pSp =>
          .load i64 (Arg.var pSp.1) fun sp =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var sp, Arg.imm 0, ()) } fun bSp =>
          .jnz (Arg.var bSp.1)
            (.load i64 (Arg.var prodPtr) fun fi =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var fi, Arg.imm 0, ()) } fun bFi =>
             .jnz (Arg.var bFi.1)
               (.let_ { code := .add i64, args := (Arg.var prodPtr, Arg.imm 16, ()) } fun pN =>
                .load i64 (Arg.var pN.1) fun qn =>
                .let_
                  { code := .cmp .ne i64 .bool rfl, args := (Arg.var qn, Arg.imm 1, ()) } fun bN =>
                .jnz (Arg.var bN.1)
                  (.let_ { code := .add i64, args := (Arg.var prodPtr, Arg.imm 16, ()) } fun pQ =>
                   .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
                     (Arg.var ctx, Arg.var wPtr, Arg.var pQ.1, ()) fun pW =>
                   .let_
                     { code := .cmp .ne i64 .bool rfl, args := (Arg.var pW.1, Arg.imm 0, ()) }
                       fun bW =>
                   .jnz (Arg.var bW.1)
                     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                        (Arg.var ctx, Arg.var candPtr, Arg.var wPtr, Arg.var xPtr, ()) fun pM1 =>
                      .let_
                        { code := .cmp .ne i64 .bool rfl, args := (Arg.var pM1.1, Arg.imm 0, ()) }
                          fun bM1 =>
                      .jnz (Arg.var bM1.1)
                        (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
                           (Arg.var ctx, Arg.var candPtr, Arg.var candPtr, Arg.var prodPtr, ())
                             fun pD =>
                         .let_
                           { code := .cmp .ne i64 .bool rfl, args := (Arg.var pD.1, Arg.imm 0, ()) }
                             fun bD =>
                         .jnz (Arg.var bD.1)
                           (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_ext_gen"
                              (Arg.var ctx, Arg.var gPtr, Arg.var (BitVec.ofNat 64 k), ()) fun pG =>
                            .let_
                              { code := .cmp .ne i64 .bool rfl, args :=
                                (Arg.var pG.1, Arg.imm 0, ()) } fun bG =>
                            .jnz (Arg.var bG.1)
                              (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                                 (Arg.var ctx, Arg.var candPtr, Arg.var candPtr, Arg.var gPtr, ())
                                   fun pM2 =>
                               .let_
                                 { code := .cmp .ne i64 .bool rfl, args :=
                                   (Arg.var pM2.1, Arg.imm 0, ()) } fun bM2 =>
                               .jnz (Arg.var bM2.1)
                                 (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_certify_sqrt_sign"
                                    (Arg.var ctx, Arg.var candPtr, Arg.var xPtr, ()) fun pC =>
                                  .let_
                                    { code := .cmp .ne i64 .bool rfl, args :=
                                      (Arg.var pC.1, Arg.imm 0, ()) } fun bC =>
                                  .jnz (Arg.var bC.1)
                                    (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
                                       (Arg.var ctx, Arg.var resPtr, Arg.var candPtr, ()) fun pCp =>
                                     .ret (Arg.var pCp.1, ()))
                                    (.jump Jratio ()))
                                 (.jump Jratio ()))
                              (.jump Jratio ()))
                           (.jump Jratio ()))
                        (.jump Jratio ()))
                     (.jump Jratio ()))
                  (.jump Jratio ()))
               (.jump Jratio ()))
            (.jump Jratio ()))
         (.jump Jratio ())) m0 := by
  have hscX0 : caFieldScale cs0 (caElemFieldIdx x) = 1 := by
    rw [caFieldScale_elem_mono hcsWf hStep0.2.2.2.2.1 hwfX]; exact hscX
  have hDenX0 : caDen cs0.toRef x = some zx := caDen_mono_ctx hcsWf hStep0.2.2.2.2.1 hDenX
  have hkLt0 : k < cs0.exts.length := (List.getElem?_eq_some_iff.mp hGetE).1
  have hkToNat : (BitVec.ofNat 64 k).toNat = k := by
    have : cs0.exts.length ≤ L.extCap := hcs0Wf.2.1
    have : L.extCap < 2 ^ 24 := hcs0Wf.1.2.2.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMul0Pre : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆
      CaBinPre L st0 cs0 prodPtr xPtr (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) x rkE
        (CaFullSlot resPtr ⋆ CaFullSlot ratPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot gPtr ⋆
         CaFullSlot candPtr ⋆ CaReadPre L st0 cs0 xPtr x R)) m0 :=
    caFullSlot_readable_to_binPre_ctx (by framecalc using hm0)
      (fun mR hR => by
        obtain ⟨mX, _, rfl, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp
          (by framecalc using hR : (CaReadPre L st0 cs0 xPtr x R ⋆ _) mR)
        exact CaReadable.mono_mem (memSub_union_left hdX) hRdX)
      (fun _ _ => Or.inr (Or.inl ⟨aidx, haidxLt, rfl, hGetArg⟩))
  refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st0, ar0, cs0, x, rkE, _, hStep0.1, hStep0.2.2.1,
    caElemWf_mono_ctx hStep0.2.2.2.2.1 hwfX, hwfRk, hMul0Pre,
    fun rc1 st1 ar1 cs1 prodE m1 hrc1 hStep1 => ?_⟩
  have hStep01 := CaStep.trans hStep0 hStep1
  dsimp only; refine ⟨fun h11 hwfP1 _ hDenP1 _ hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch _hok1 hbad1; rotate_left; · exact absurd hbad1 (by decide)
    wp_unfold
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)).1
    have hm1L := sep_mono (P' := CaReadPre L st1 cs1 xPtr x R)
      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep1.2.1 hStep1.2.2.2.2.1 hr, hR⟩)
      (by framecalc using hm1 : (CaReadPre L st0 cs0 xPtr x R ⋆ _) m1)
    have hToJr1 : Jratio () m1 := by
      have s1 := sep_mono (P' := CaFullSlot prodPtr) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hm1L : (CaFullAt st1 prodPtr prodE ⋆ _) m1)
      exact hJratio st1 ar1 cs1 m1 hStep01 hStep1.2.2.2.2.1 (by framecalc using s1)
    obtain ⟨sp1, fi1, qn1, _, hldSp1, hldFi1, hldQn1, _, hRat1, _⟩ :=
      caFullAt_load_fields_sm hcs1Wf hwfP1
        (by framecalc using hm1L : (CaFullAt st1 prodPtr prodE ⋆ _) m1)
    refine ⟨sp1, hldSp1, ?_⟩; fbranch hSp0 hSpNz; rotate_left; · exact hToJr1
    refine ⟨fi1, hldFi1, ?_⟩; fbranch hFi0 hFiNz; rotate_left; · exact hToJr1
    refine ⟨qn1, hldQn1, ?_⟩; fbranch hQnNz hQnZ; rotate_left; · exact hToJr1
    obtain ⟨q, hRatEq, hQnIff, _⟩ := hRat1 hSp0 hFi0
    have hqNe0 : q ≠ 0 := fun h0 => hQnNz (hQnIff.mpr h0)
    subst hRatEq
    have hMulEqQ : CComplex.cMul zx arg = (CReal.ofRat q, 0) := by
      have h1 := (hDenP1 (caFieldCompatible_of_scale_one hscX0 hscRk)).1 zx arg hDenX0 hDenRk
      simp only [caDen] at h1; exact (Option.some.inj h1).symm
    -- `ca_sqrt_rat(ctx, w, &prod->q)`
    have hPreW : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot wPtr ⋆
        (fun mR => BigRatReads st1 mR (prodPtr + 16#64) q ∧
          (CaFullAt st1 prodPtr (.rat q) ⋆ CaFullSlot resPtr ⋆ CaFullSlot ratPtr ⋆
           CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆ CaReadPre L st1 cs1 xPtr x R) mR)) m1 := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm1L :
        ((CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot wPtr) ⋆
         (CaFullAt st1 prodPtr (.rat q) ⋆ CaFullSlot resPtr ⋆ CaFullSlot ratPtr ⋆
          CaFullSlot gPtr ⋆ CaFullSlot candPtr ⋆ CaReadPre L st1 cs1 xPtr x R)) m1)
      have hRdProd : CaReads st1 mO prodPtr (.rat q) :=
        caFullAt_to_caReads (by framecalc using hO : (CaFullAt st1 prodPtr (.rat q) ⋆ _) mO)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨hRdProd.2.2, hO⟩⟩
    refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar1, cs1, q, _, hStep01.1, hStep01.2.2.1, hPreW,
      fun rc2 st2 ar2 cs2 wE m2 hrc2 hStep2 => ?_⟩
    have hStep02 := CaStep.trans hStep01 hStep2
    have hcs02 : cs0.Extends cs2 := CaCtxState.Extends.trans hStep1.2.2.2.2.1 hStep2.2.2.2.2.1
    dsimp only; refine ⟨fun h12 hwfW hscW hDenW hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch _hok2 hbad2; rotate_left; · exact absurd hbad2 (by decide)
      have hm2L := sep_mono (P' := CaReadPre L st2 cs2 xPtr x R)
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep2.2.1 hStep2.2.2.2.2.1 hr, hR⟩)
        (by framecalc using hm2 : (CaReadPre L st1 cs1 xPtr x R ⋆ _) m2)
      -- `ca_mul(ctx, cand, w, x)`
      have hMul1Pre : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
          CaBinPre L st2 cs2 candPtr wPtr xPtr wE x
            (CaFullAt st2 wPtr wE ⋆ CaFullAt st1 prodPtr (.rat q) ⋆ CaFullSlot resPtr ⋆
             CaFullSlot ratPtr ⋆ CaFullSlot gPtr ⋆ CaReadPre L st2 cs2 xPtr x R)) m2 :=
        caFullSlot_readable_to_binPre_ctx (by framecalc using hm2L)
          (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st1 prodPtr (.rat q) ⋆
            CaFullSlot resPtr ⋆ CaFullSlot ratPtr ⋆ CaFullSlot gPtr ⋆ CaReadPre L st2 cs2 xPtr x R)
            (by framecalc using hR)))
          (fun mR hR => by
            obtain ⟨mX, _, rfl, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp
              (by framecalc using hR : (CaReadPre L st2 cs2 xPtr x R ⋆ _) mR)
            exact CaReadable.mono_mem (memSub_union_left hdX) hRdX)
      have hscX2 : caFieldScale cs2 (caElemFieldIdx x) = 1 := by
        rw [caFieldScale_elem_mono hcsWf hStep02.2.2.2.2.1 hwfX]; exact hscX
      refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar2, cs2, wE, x, _, hStep02.1, hStep02.2.2.1, hwfW,
        caElemWf_mono_ctx hStep02.2.2.2.2.1 hwfX, hMul1Pre,
        fun rc3 st3 ar3 cs3 c1E m3 hrc3 hStep3 => ?_⟩
      have hStep03 := CaStep.trans hStep02 hStep3
      have hcs03 : cs0.Extends cs3 := CaCtxState.Extends.trans hcs02 hStep3.2.2.2.2.1
      dsimp only; refine ⟨fun h13 hwfC1 hscC1 hDenC1 _ hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch _hok3 hbad3; rotate_left; · exact absurd hbad3 (by decide)
        have hcs3Wf : cs3.Wf L :=
          (caCtxFullAt_unpack (by framecalc using hm3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ _) m3)).1
        have hStep13 := CaStep.trans hStep2 hStep3
        have hm3L : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullAt st3 candPtr c1E ⋆
            CaFullAt st3 prodPtr (.rat q) ⋆ CaFullSlot wPtr ⋆ CaFullSlot resPtr ⋆
            CaFullSlot ratPtr ⋆ CaFullSlot gPtr ⋆ CaReadPre L st3 cs3 xPtr x R) m3 := by
          have s1 :=
            sep_mono (P' := CaFullAt st3 prodPtr (.rat q)) (fun _ h => CaFullAt.mono hStep13.2.1 h)
            (by framecalc using hm3 : (CaFullAt st1 prodPtr (.rat q) ⋆ _) m3)
          have s2 := sep_mono (P' := CaFullSlot wPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using s1 : (CaFullAt st2 wPtr wE ⋆ _) m3)
          have s3 := sep_mono (P' := CaReadPre L st3 cs3 xPtr x R)
            (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep3.2.1 hStep3.2.2.2.2.1 hr, hR⟩)
            (by framecalc using s2 : (CaReadPre L st2 cs2 xPtr x R ⋆ _) m3)
          framecalc using s3
        -- `ca_div(ctx, cand, cand, prod)`
        have hDivPre : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆
            CaBinPre L st3 cs3 candPtr candPtr prodPtr c1E (.rat q)
              (CaFullAt st3 prodPtr (.rat q) ⋆ CaFullSlot wPtr ⋆ CaFullSlot resPtr ⋆
               CaFullSlot ratPtr ⋆ CaFullSlot gPtr ⋆ CaReadPre L st3 cs3 xPtr x R)) m3 := by
          obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (by framecalc using hm3L :
            (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ (CaFullAt st3 candPtr c1E ⋆ _)) m3)
          exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
            caFullAt_caReads_to_binPre_self (L := L) (st := st3) (cs := cs3) (by framecalc using hO)
              (fun _ hR => caFullAt_to_caReads (R := CaFullSlot wPtr ⋆ CaFullSlot resPtr ⋆
                CaFullSlot ratPtr ⋆ CaFullSlot gPtr ⋆
                  CaReadPre L st3 cs3 xPtr x R) (by framecalc using hR))⟩
        refine wp_call_spec hCaDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar3, cs3, c1E, .rat q, _, hStep03.1, hStep03.2.2.1, hwfC1, trivial,
          hDivPre, fun rc4 st4 ar4 cs4 c2E m4 hrc4 hStep4 => ?_⟩
        have hStep04 := CaStep.trans hStep03 hStep4
        have hcs04 : cs0.Extends cs4 := CaCtxState.Extends.trans hcs03 hStep4.2.2.2.2.1
        dsimp only; refine ⟨fun h14 hwfC2 hscC2 hDenC2 _ hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch _hok4 hbad4; rotate_left; · exact absurd hbad4 (by decide)
          have hcs4Wf : cs4.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hm4 : (CaCtxFullAt L ctx st4 ar4 cs4 ⋆ _) m4)).1
          obtain ⟨e0, e4, h0E, h4E, hke4, _, _, _⟩ := hcs04.2.2.2.1 k hkLt0
          have he0Eq : e0 = ek := Option.some.inj (h0E.symm.trans hGetE)
          have hKindE4 : e4.kind = .sqrtOf arg := by rw [hke4, he0Eq, hKindE]
          -- `ca_set_ext_gen(ctx, g, k)`
          refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar4, cs4, _, hStep04.1, hStep04.2.2.1,
            by framecalc using hm4, fun rc5 st5 ar5 cs5 gE m5 hrc5 hStep5 hExts5 => ?_⟩
          have hStep05 := CaStep.trans hStep04 hStep5
          have hcs05 : cs0.Extends cs5 := CaCtxState.Extends.trans hcs04 hStep5.2.2.2.2.1
          dsimp only; refine ⟨fun h15 hwfG hscG hDenG hm5 => ?_, fun h05 hm5 => ?_⟩
          · subst h15; fbranch _hok5 hbad5; rotate_left; · exact absurd hbad5 (by decide)
            have hStep35 := CaStep.trans hStep4 hStep5
            have hm5L : (CaCtxFullAt L ctx st5 ar5 cs5 ⋆ CaFullAt st5 candPtr c2E ⋆
                CaFullAt st5 gPtr gE ⋆ CaFullSlot prodPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot resPtr ⋆
                CaFullSlot ratPtr ⋆ CaReadPre L st5 cs5 xPtr x R) m5 := by
              have s1 :=
                sep_mono (P' := CaFullAt st5 candPtr c2E) (fun _ h => CaFullAt.mono hStep5.2.1 h)
                (by framecalc using hm5 : (CaFullAt st4 candPtr c2E ⋆ _) m5)
              have s2 := sep_mono (P' := CaFullSlot prodPtr) (fun _ h => caFullAt_to_caFullSlot h)
                (by framecalc using s1 : (CaFullAt st3 prodPtr (.rat q) ⋆ _) m5)
              have s3 := sep_mono (P' := CaReadPre L st5 cs5 xPtr x R)
                (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep35.2.1 hStep35.2.2.2.2.1 hr, hR⟩)
                (by framecalc using s2 : (CaReadPre L st3 cs3 xPtr x R ⋆ _) m5)
              framecalc using s3
            -- `ca_mul(ctx, cand, cand, g)`
            have hMul2Pre : (CaCtxFullAt L ctx st5 ar5 cs5 ⋆
                CaBinPre L st5 cs5 candPtr candPtr gPtr c2E gE
                  (CaFullAt st5 gPtr gE ⋆ CaFullSlot prodPtr ⋆ CaFullSlot wPtr ⋆
                   CaFullSlot resPtr ⋆ CaFullSlot ratPtr ⋆ CaReadPre L st5 cs5 xPtr x R)) m5 := by
              obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp (by framecalc using hm5L :
                (CaCtxFullAt L ctx st5 ar5 cs5 ⋆ (CaFullAt st5 candPtr c2E ⋆ _)) m5)
              exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
                caFullAt_caReads_to_binPre_self (L := L) (st := st5) (cs := cs5)
                  (by framecalc using hO)
                  (fun _ hR => caFullAt_to_caReads (R := CaFullSlot prodPtr ⋆ CaFullSlot wPtr ⋆
                    CaFullSlot resPtr ⋆ CaFullSlot ratPtr ⋆
                      CaReadPre L st5 cs5 xPtr x R) (by framecalc using hR))⟩
            have hscC2_4 : caFieldScale cs4 (caElemFieldIdx c2E) = 1 :=
              hscC2 (hscC1 hscW hscX2) (caFieldScale_zero hcs3Wf)
            have hscC2_5 : caFieldScale cs5 (caElemFieldIdx c2E) = 1 := by
              rw [caFieldScale_elem_mono hcs4Wf hStep5.2.2.2.2.1 hwfC2]; exact hscC2_4
            refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st5, ar5, cs5, c2E, gE, _, hStep05.1, hStep05.2.2.1,
              caElemWf_mono_ctx hStep5.2.2.2.2.1 hwfC2, hwfG, hMul2Pre,
              fun rc6 st6 ar6 cs6 c3E m6 hrc6 hStep6 => ?_⟩
            have hStep06 := CaStep.trans hStep05 hStep6
            have hcs06 : cs0.Extends cs6 := CaCtxState.Extends.trans hcs05 hStep6.2.2.2.2.1
            dsimp only; refine ⟨fun h16 hwfC3 hscC3 hDenC3 _ hm6 => ?_, fun h06 hm6 => ?_⟩
            · subst h16; fbranch _hok6 hbad6; rotate_left; · exact absurd hbad6 (by decide)
              have hm6L : (CaCtxFullAt L ctx st6 ar6 cs6 ⋆ CaFullAt st6 candPtr c3E ⋆
                  CaFullSlot gPtr ⋆ CaFullSlot prodPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot resPtr ⋆
                  CaFullSlot ratPtr ⋆ CaReadPre L st6 cs6 xPtr x R) m6 := by
                have s1 := sep_mono (P' := CaFullSlot gPtr) (fun _ h => caFullAt_to_caFullSlot h)
                  (by framecalc using hm6 : (CaFullAt st5 gPtr gE ⋆ _) m6)
                have s2 := sep_mono (P' := CaReadPre L st6 cs6 xPtr x R)
                  (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep6.2.1 hStep6.2.2.2.2.1 hr, hR⟩)
                  (by framecalc using s1 : (CaReadPre L st5 cs5 xPtr x R ⋆ _) m6)
                framecalc using s2
              have hCertPre : (CaCtxFullAt L ctx st6 ar6 cs6 ⋆ CaFullAt st6 candPtr c3E ⋆
                  CaReadPre L st6 cs6 xPtr x (CaReadPre L st6 cs6 xPtr x R ⋆ CaFullSlot gPtr ⋆
                    CaFullSlot prodPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot resPtr ⋆
                      CaFullSlot ratPtr)) m6 := by
                obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm6L :
                  ((CaCtxFullAt L ctx st6 ar6 cs6 ⋆ CaFullAt st6 candPtr c3E) ⋆
                   (CaReadPre L st6 cs6 xPtr x R ⋆ CaFullSlot gPtr ⋆ CaFullSlot prodPtr ⋆
                    CaFullSlot wPtr ⋆ CaFullSlot resPtr ⋆ CaFullSlot ratPtr)) m6)
                obtain ⟨mX, _, huX, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp (by framecalc using hO :
                  (CaReadPre L st6 cs6 xPtr x R ⋆ _) mO)
                exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
                  ⟨CaReadable.mono_mem (by rw [← huX]; exact memSub_union_left hdX) hRdX, hO⟩⟩
              refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st6, ar6, cs6, c3E, x, _, hStep06.1, hStep06.2.2.1, hwfC3,
                caElemWf_mono_ctx hStep06.2.2.2.2.1 hwfX, hCertPre,
                fun rc7 st7 ar7 cs7 c4E m7 hrc7 hStep7 => ?_⟩
              have hStep07 := CaStep.trans hStep06 hStep7
              have hcs07 : cs0.Extends cs7 := CaCtxState.Extends.trans hcs06 hStep7.2.2.2.2.1
              dsimp only; refine ⟨fun h17 hwfC4 hscC4 hPmC4 _ _ hm7 => ?_, fun h07 hm7 => ?_⟩
              · subst h17; fbranch _hok7 hbad7; rotate_left; · exact absurd hbad7 (by decide)
                have hm7L := sep_mono (P' := CaReadPre L st7 cs7 xPtr x R)
                  (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep7.2.1 hStep7.2.2.2.2.1 hr, hR⟩)
                  (by framecalc using hm7 : (CaReadPre L st6 cs6 xPtr x R ⋆ _) m7)
                have hCpPre : (CaCtxFullAt L ctx st7 ar7 cs7 ⋆
                    CaUnaryPre L st7 cs7 resPtr candPtr c4E
                      (CaFullAt st7 candPtr c4E ⋆ CaReadPre L st7 cs7 xPtr x R ⋆ CaFullSlot gPtr ⋆
                       CaFullSlot prodPtr ⋆ CaFullSlot wPtr ⋆ CaFullSlot ratPtr)) m7 :=
                  caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm7L)
                    (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaReadPre L st7 cs7 xPtr x R ⋆
                      CaFullSlot gPtr ⋆ CaFullSlot prodPtr ⋆ CaFullSlot wPtr ⋆
                        CaFullSlot ratPtr) (by framecalc using hR)))
                refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                refine Or.inl ⟨L, st7, ar7, cs7, c4E, _, hStep07.1, hStep07.2.2.1, hwfC4, hCpPre,
                  fun rc8 ar8 m8 hrc8 har8 hExt8 => ?_⟩
                dsimp only; refine ⟨fun h18 hm8 => ?_, fun h08 hm8 => ?_⟩
                · subst h18; wp_unfold
                  have hDenC1' : caDen cs3.toRef c1E =
                    some (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) zx) :=
                    (hDenC1 (caFieldCompatible_of_scale_one hscW hscX2)).1 _ _ hDenW
                      (caDen_mono_ctx hcsWf hStep02.2.2.2.2.1 hDenX)
                  have hDenC2' : caDen cs4.toRef c2E =
                      some
                        (caComplexDiv (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) zx)
                          (CReal.ofRat q, 0)) :=
                    (hDenC2
                      (caFieldCompatible_of_scale_one (hscC1 hscW hscX2) (caFieldScale_zero hcs3Wf))
                      (caFieldScale_zero hcs3Wf)).1 _ q hDenC1' rfl hqNe0
                  have hDenC3' : caDen cs6.toRef c3E =
                      some
                        (CComplex.cMul
                          (caComplexDiv (CComplex.cMul (caComplexSqrt (CReal.ofRat q, 0)) zx)
                            (CReal.ofRat q, 0))
                        (caComplexSqrt arg)) :=
                    (hDenC3 (caFieldCompatible_of_scale_one hscC2_5 hscG)).1 _ _
                      (caDen_mono_ctx hcs4Wf hStep5.2.2.2.2.1 hDenC2')
                      (by rw [hDenG e4 (by rw [hExts5, hkToNat]; exact h4E), hKindE4]; rfl)
                  have hCandSq := caSqrt_prod_cand_sq hqNe0 hMulEqQ
                  refine hSucc st7 ar8 cs7 c4E _ m8
                    (CaStep.trans hStep07 (CaStep.of_arena hStep07.1 har8 hExt8)) hwfC4
                    (hscC4 (hscC3 hscC2_5 hscG)) ?_ (by framecalc using hm8)
                  left
                  rcases hPmC4 _ hDenC3' with hPos | hNeg
                  · exact ⟨_, hPos, hCandSq⟩
                  · refine ⟨caCNeg _, hNeg, ?_⟩
                    have hNegSq : ∀ w : CComplex,
                      CComplex.cMul (caCNeg w) (caCNeg w) = CComplex.cMul w w := fun w => by
                      apply CComplex.ext <;> dsimp only [caCNeg, CComplex.cMul] <;> grind
                    rw [hNegSq, hCandSq]
                · subst h08; wp_unfold
                  exact hFail st7 ar8 cs7 _ m8
                    (CaStep.trans hStep07 (CaStep.of_arena hStep07.1 har8 hExt8))
                      (by framecalc using hm8)
              · subst h07; fbranch hbad7 _hok7; · exact absurd rfl hbad7
                have s1 := sep_mono (P' := CaReadPre L st7 cs7 xPtr x R)
                  (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep7.2.1 hStep7.2.2.2.2.1 hr, hR⟩)
                  (by framecalc using hm7 : (CaReadPre L st6 cs6 xPtr x R ⋆ _) m7)
                exact hJratio st7 ar7 cs7 m7 hStep07 hcs07 (by framecalc using s1)
            · subst h06; fbranch hbad6 _hok6; · exact absurd rfl hbad6
              have s1 := sep_mono (P' := CaFullSlot gPtr) (fun _ h => caFullAt_to_caFullSlot h)
                (by framecalc using hm6 : (CaFullAt st5 gPtr gE ⋆ _) m6)
              have s2 := sep_mono (P' := CaReadPre L st6 cs6 xPtr x R)
                (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep6.2.1 hStep6.2.2.2.2.1 hr, hR⟩)
                (by framecalc using s1 : (CaReadPre L st5 cs5 xPtr x R ⋆ _) m6)
              exact hJratio st6 ar6 cs6 m6 hStep06 hcs06 (by framecalc using s2)
          · subst h05; fbranch hbad5 _hok5; · exact absurd rfl hbad5
            have hStep35 := CaStep.trans hStep4 hStep5
            have s1 := sep_mono (P' := CaFullSlot candPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hm5 : (CaFullAt st4 candPtr c2E ⋆ _) m5)
            have s2 := sep_mono (P' := CaFullSlot prodPtr) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using s1 : (CaFullAt st3 prodPtr (.rat q) ⋆ _) m5)
            have s3 := sep_mono (P' := CaReadPre L st5 cs5 xPtr x R)
              (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep35.2.1 hStep35.2.2.2.2.1 hr, hR⟩)
              (by framecalc using s2 : (CaReadPre L st3 cs3 xPtr x R ⋆ _) m5)
            exact hJratio st5 ar5 cs5 m5 hStep05 hcs05 (by framecalc using s3)
        · subst h04; fbranch hbad4 _hok4; · exact absurd rfl hbad4
          have s1 := sep_mono (P' := CaFullSlot prodPtr) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hm4 : (CaFullAt st3 prodPtr (.rat q) ⋆ _) m4)
          have s2 := sep_mono (P' := CaReadPre L st4 cs4 xPtr x R)
            (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep4.2.1 hStep4.2.2.2.2.1 hr, hR⟩)
            (by framecalc using s1 : (CaReadPre L st3 cs3 xPtr x R ⋆ _) m4)
          exact hJratio st4 ar4 cs4 m4 hStep04 hcs04 (by framecalc using s2)
      · subst h03; fbranch hbad3 _hok3; · exact absurd rfl hbad3
        have s1 := sep_mono (P' := CaFullSlot prodPtr) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hm3 : (CaFullAt st1 prodPtr (.rat q) ⋆ _) m3)
        have s2 := sep_mono (P' := CaFullSlot wPtr) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using s1 : (CaFullAt st2 wPtr wE ⋆ _) m3)
        have s3 := sep_mono (P' := CaReadPre L st3 cs3 xPtr x R)
          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep3.2.1 hStep3.2.2.2.2.1 hr, hR⟩)
          (by framecalc using s2 : (CaReadPre L st2 cs2 xPtr x R ⋆ _) m3)
        exact hJratio st3 ar3 cs3 m3 hStep03 hcs03 (by framecalc using s3)
    · subst h02; fbranch hbad2 _hok2; · exact absurd rfl hbad2
      have s1 := sep_mono (P' := CaFullSlot prodPtr) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hm2 : (CaFullAt st1 prodPtr (.rat q) ⋆ _) m2)
      have s2 := sep_mono (P' := CaReadPre L st2 cs2 xPtr x R)
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep2.2.1 hStep2.2.2.2.2.1 hr, hR⟩)
        (by framecalc using s1 : (CaReadPre L st1 cs1 xPtr x R ⋆ _) m2)
      exact hJratio st2 ar2 cs2 m2 hStep02 hcs02 (by framecalc using s2)
  · subst h01; fbranch hbad1 _hok1; · exact absurd rfl hbad1
    have s1 := sep_mono (P' := CaReadPre L st1 cs1 xPtr x R)
      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStep1.2.1 hStep1.2.2.2.2.1 hr, hR⟩)
      (by framecalc using hm1 : (CaReadPre L st0 cs0 xPtr x R ⋆ _) m1)
    exact hJratio st1 ar1 cs1 m1 hStep01 hStep1.2.2.2.2.1 (by framecalc using s1)

/-! ### Main Theorem: `ca_sqrt_wp` (Fn 42) -/

end

end LeanQbe.T.Examples.Flint.Proofs
