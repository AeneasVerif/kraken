/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Examples.Flint.Proofs.CaFieldOps
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldVietaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldVietaBody

/-!
# Vieta Loop WPs (`Flint/Proofs/CaFieldVietaLoops.lean`)

`{kExit}`-parametric loop WP helpers for Loops 1, 2, 3, 4a, 4b, 4c of
`ca_field_build_ideal_vieta`, factored out of `CaFieldVieta.lean`.
-/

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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps

public section



theorem vieta_loop1_wp {Γ : Env} {L : CaCtxLayout}
    {ctx fidxOut extsPtr nBv eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp wOld : BitVec 64}
    {st : PoolState} {ar8 : ArenaState} {cs : CaCtxState}
    {eXs e0 q0 : List (BitVec 64)} {u0 z0 : List (BitVec 32)}
    {Rcp : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {E : XPost}
    {kExit : Expr Val Cont [i64]}
    (hnLt : nBv.toNat < 2 ^ 24) (heLen : eXs.length = nBv.toNat)
    (he0Len : e0.length = nBv.toNat) (hz0Len : z0.length = nBv.toNat)
    (hLoadEx : ∀ (i : Nat) (hi : i < eXs.length) (FR' : Mem 64 → Prop) (m' : Mem 64),
      (Rcp ⋆ FR') m' → loadVal m' i64 (extsPtr + BitVec.ofNat 64 (8 * i)) = some (eXs[i]'hi))
    (hm0 : (CaCtxFullAt L ctx st ar8 cs ⋆ array64 eidxs e0 ⋆ region gens (40 * nBv.toNat) ⋆
      array64 qCoeffs q0 ⋆ region hArr (40 * (nBv.toNat + 1)) ⋆ region tmpPtr 40 ⋆
      array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp z0 ⋆
      cell64 fidxOut wOld ⋆ Rcp) m0)
    (hAfter : ∀ mL,
      (CaCtxFullAt L ctx st ar8 cs ⋆ array64 eidxs eXs ⋆ region gens (40 * nBv.toNat) ⋆
       array64 qCoeffs q0 ⋆ region hArr (40 * (nBv.toNat + 1)) ⋆ region tmpPtr 40 ⋆
       array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) mL → wp Γ Q E kExit mL) :
    wp Γ Q E
      (Expr.group (fun Js => Blocks.cons (fun (iv : Tup Val [i64]) =>
        Expr.let_ { code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    args := (Arg.var iv.1, Arg.var nBv, ()) } fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.let_ { code := OpCode.mul i64, args := (Arg.var iv.1, Arg.imm 8, ()) } fun o1 =>
           Expr.let_ { code := OpCode.add i64, args := (Arg.var eidxs, Arg.var o1.1, ()) } fun a1 =>
           Expr.let_ { code := OpCode.mul i64, args := (Arg.var iv.1, Arg.imm 8, ()) } fun o2 =>
           Expr.let_
             { code := OpCode.add i64, args := (Arg.var extsPtr, Arg.var o2.1, ()) } fun a2 =>
           Expr.load i64 (Arg.var a2.1) fun ld =>
           Expr.store (t := i64) (Arg.var ld) (Arg.var a1.1)
             (Expr.let_ { code := OpCode.mul i64, args := (Arg.var iv.1, Arg.imm 4, ()) } fun o3 =>
              Expr.let_
                { code := OpCode.add i64, args := (Arg.var zeroExp, Arg.var o3.1, ()) } fun a3 =>
              Expr.store (t := i32) (Arg.imm 0) (Arg.var a3.1)
                (Expr.let_
                  { code := OpCode.add i64, args := (Arg.var iv.1, Arg.imm 1, ()) } fun iv1 =>
                 Expr.jump Js.1 (Arg.var iv1.1, ()))))
          kExit) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.imm 0, ()))) m0 := by
  let n : Nat := nBv.toNat
  refine wp_loop_vars1 (t1 := i64) (Inv := fun iv mL =>
    ∃ (esL : List (BitVec 64)) (zsL : List (BitVec 32)),
      iv.toNat ≤ n ∧ esL.length = n ∧ zsL.length = n ∧
      (∀ k, k < iv.toNat → esL.getD k 0#64 = eXs.getD k 0#64 ∧ zsL.getD k 0#32 = 0#32) ∧
      (CaCtxFullAt L ctx st ar8 cs ⋆ array64 eidxs esL ⋆ region gens (40 * n) ⋆ array64 qCoeffs q0 ⋆
       region hArr (40 * (n + 1)) ⋆ region tmpPtr 40 ⋆
       array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp zsL ⋆
       cell64 fidxOut wOld ⋆ Rcp) mL)
    (μ := fun iv => n - iv.toNat) ?_ ?_
  · intro _J iv mL hBack ⟨esL, zsL, hivLe, hesLen, hzsLen, hPref, hmL⟩
    wp_unfold; fbranch hLt hGe
    · have hivLt : iv.toNat < n := by simpa [BitVec.ult_iff_lt] using hLt
      have hivLt25 : iv.toNat < 2 ^ 25 :=
        Nat.lt_trans (Nat.lt_trans hivLt hnLt)
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 24 < 25))
      have hMul8 : iv * 8 = BitVec.ofNat 64 (8 * iv.toNat) := vieta_mul_bv iv 8 (by decide) hivLt25
      have hMul4 : iv * 4 = BitVec.ofNat 64 (i32.bytes * iv.toNat) := by
        have hb4 : i32.bytes = 4 := by decide
        rw [hb4]; exact vieta_mul_bv iv 4 (by decide) hivLt25
      have hivEx : iv.toNat < eXs.length := heLen.symm ▸ hivLt
      have hivEs : iv.toNat < esL.length := hesLen.symm ▸ hivLt
      have hivZs : iv.toNat < zsL.length := hzsLen.symm ▸ hivLt
      have hLdEx : loadVal mL i64 (extsPtr + iv * 8) = some (eXs[iv.toNat]'hivEx) := by
        rw [hMul8]; exact hLoadEx iv.toNat hivEx _ mL (by framecalc using hmL)
      obtain ⟨okE, hmL1⟩ := store_array64 (m := mL) (eXs[iv.toNat]'hivEx) hivEs
        (by framecalc using hmL)
      obtain ⟨okZ, hmL2⟩ := store_array (t := i32)
        (m := storeMem mL i64 (eidxs + BitVec.ofNat 64 (8 * iv.toNat)) (eXs[iv.toNat]'hivEx))
        0#32 vieta_i32_bytes_le hivZs (by framecalc using hmL1)
      refine
        ⟨eXs[iv.toNat]'hivEx, hLdEx, by rw [hMul8]; exact okE, by rw [hMul8, hMul4]; exact okZ, ?_⟩
      have hiv1 : (iv + 1#64).toNat = iv.toNat + 1 := by
        have hlt64 : iv.toNat + 1 < 2 ^ 64 :=
          Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hivLt hnLt)) (by omega)
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt64]
      refine hBack (iv + 1#64) _
        (by rw [hiv1]; exact Nat.sub_lt_sub_left hivLt (Nat.lt_succ_self _))
        ⟨esL.set iv.toNat (eXs[iv.toNat]'hivEx), zsL.set iv.toNat 0#32, by rw [hiv1]; exact hivLt,
         by simp [hesLen], by simp [hzsLen], ?_, by rw [hMul8, hMul4]; framecalc using hmL2⟩
      intro k hk
      rw [hiv1] at hk
      by_cases hki : k = iv.toNat
      · subst hki
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hivEs,
          List.getElem?_set_self hivZs, List.getElem?_eq_getElem hivEx]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hki)]
        exact hPref k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
    · clear hBack
      have hivEq : iv.toNat = n := by
        have : ¬(iv.toNat < n) := by simpa [BitVec.ult_iff_lt] using hGe
        omega
      have hesEq : esL = eXs := List.ext_getElem (by omega) fun k hk1 hk2 => by
        have h := (hPref k (by omega)).1
        simpa
          [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
            using h
      have hzsEq : zsL = List.replicate n 0#32 := List.ext_getElem (by simp [hzsLen]) fun k hk1 _ =>
        by
        have h := (hPref k (by omega)).2
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1] using h
      rw [hesEq, hzsEq] at hmL
      exact hAfter mL hmL
  · intro _J hJ; rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ 0#64 m0 ⟨e0, z0, Nat.zero_le _, he0Len, hz0Len,
      fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩



theorem vieta_loop2_wp {Γ : Env} {L : CaCtxLayout}
    {ctx fidxOut cpPtr extsPtr nBv eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp wOld cPtr dH :
      BitVec 64}
    {st : PoolState} {ar8 : ArenaState} {cs : CaCtxState}
    {P : FmpqPoly} {cpZ : FmpzPoly} {den : Nat}
    {eXs q0 cpHs cpTail : List (BitVec 64)} {u0 : List (BitVec 32)}
    {R Rcp : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {E : XPost}
    {kExit : Expr Val Cont [i64]}
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hst : st.Wf) (har8 : ar8.Wf) (hnLt : nBv.toNat < 2 ^ 24)
    (hCpLen : cpZ.length = nBv.toNat + 1) (hCpHsLen : cpHs.length = cpZ.length)
    (hCpCoeffEq : ∀ i, i < nBv.toNat + 1 → (cpZ.getD i 0 : Rat) = (den : Rat) * P.getD i 0)
    (hCpDenAt : ∀ i, i < nBv.toNat + 1 → BigInt.Denotes st (cpHs.getD i 0#64) (cpZ.getD i 0))
    (hDenDen : BigInt.Denotes st dH (den : Int))
    (hPn1 : P.getD nBv.toNat 0 = 1)
    (hRcpDef : Rcp =
      vieta_rcp cpPtr cPtr dH extsPtr nBv.toNat (cpHs.length + cpTail.length)
        (cpHs ++ cpTail) eXs R)
    (hLoadCp : ∀ (i : Nat) (hi : i < (cpHs ++ cpTail).length) (FR' : Mem 64 → Prop) (m' : Mem 64),
      (Rcp ⋆ FR') m' → loadVal m' i64 (cPtr + BitVec.ofNat 64 (8 * i)) =
        some ((cpHs ++ cpTail)[i]'hi))
    (hq0Len : q0.length = nBv.toNat + 1)
    (hRetirePre : ∀ (st' : PoolState) (ar' : ArenaState) (qhs' : List (BitVec 64)) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar8.Extends ar' → qhs'.length = nBv.toNat + 1 →
      (CaCtxFullAt L ctx st' ar' cs ⋆ (array64 eidxs eXs ⋆ region gens (40 * nBv.toNat) ⋆
       array64 qCoeffs qhs' ⋆ region hArr (40 * (nBv.toNat + 1)) ⋆ region tmpPtr 40 ⋆
       array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp)) m' → Q (0#64, ()) m')
    (hm0 : (CaCtxFullAt L ctx st ar8 cs ⋆ array64 eidxs eXs ⋆ region gens (40 * nBv.toNat) ⋆
      array64 qCoeffs (q0.set nBv.toNat 3#64) ⋆ region hArr (40 * (nBv.toNat + 1)) ⋆
      region tmpPtr 40 ⋆ array (t := i32) unitExp u0 ⋆
      array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆ cell64 fidxOut wOld ⋆ Rcp) m0)
    (hAfter : ∀ (stL : PoolState) (qhsL : List (BitVec 64)) (qsL : FmpzPoly) (mL : Mem 64),
      stL.Wf → st.Extends stL → qhsL.length = nBv.toNat + 1 → qsL.length = nBv.toNat + 1 →
      (∀ k, k ≤ nBv.toNat → BigInt.Denotes stL (qhsL.getD k 0#64) (qsL.getD k 0) ∧
        CComplex.ofRat (qsL.getD k 0 : Rat) =
          CComplex.ofRat ((((den : Int) ^ (nBv.toNat - k) : Int) : Rat) * P.getD k 0)) →
      (CaCtxFullAt L ctx stL ar8 cs ⋆ array64 eidxs eXs ⋆ region gens (40 * nBv.toNat) ⋆
       array64 qCoeffs qhsL ⋆ region hArr (40 * (nBv.toNat + 1)) ⋆ region tmpPtr 40 ⋆
       array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) mL → wp Γ Q E kExit mL) :
    wp Γ Q E
      (Expr.group (fun Js => Blocks.cons (fun (p41 : Tup Val [i64, i64]) =>
        Expr.let_ { code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                    args := (Arg.var p41.1, Arg.imm 0, ()) } fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.let_ { code := OpCode.sub i64, args := (Arg.var p41.1, Arg.imm 1, ()) } fun i1 =>
           Expr.load i64 (Arg.var cpPtr) fun cPtrV =>
           Expr.let_ { code := OpCode.mul i64, args := (Arg.var i1.1, Arg.imm 8, ()) } fun o1 =>
           Expr.let_ { code := OpCode.add i64, args := (Arg.var cPtrV, Arg.var o1.1, ()) } fun a1 =>
           Expr.load i64 (Arg.var a1.1) fun cVal =>
           Expr.call "bi_mul" (as := [i64, i64, i64]) (bs := [i64])
             (Arg.var L.poolPtr, Arg.var cVal, Arg.var p41.2.1, ()) fun qv =>
           Expr.let_ { code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var qv.1, Arg.imm 0, ()) } fun cOom =>
           Expr.jnz (Arg.var cOom.1) (Expr.ret (Arg.imm (t := i64) 0, ()))
             (Expr.let_ { code := OpCode.mul i64, args := (Arg.var i1.1, Arg.imm 8, ()) } fun o2 =>
              Expr.let_
                { code := OpCode.add i64, args := (Arg.var qCoeffs, Arg.var o2.1, ()) } fun a2 =>
              Expr.store (t := i64) (Arg.var qv.1) (Arg.var a2.1)
                (Expr.group (fun _Js1 => Blocks.cons (fun (dp : Tup Val [i64]) =>
                  Expr.jump Js.1 (Arg.var i1.1, Arg.var dp.1, ())) Blocks.nil)
                  (fun Js1 =>
                    Expr.let_ { code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                                args := (Arg.var i1.1, Arg.imm 0, ()) } fun cPos =>
                    Expr.jnz (Arg.var cPos.1)
                      (Expr.call "bi_mul" (as := [i64, i64, i64]) (bs := [i64])
                        (Arg.var L.poolPtr, Arg.var p41.2.1, Arg.var dH, ()) fun dpN =>
                       Expr.let_ { code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                   args := (Arg.var dpN.1, Arg.imm 0, ()) } fun cDpOom =>
                       Expr.jnz (Arg.var cDpOom.1) (Expr.ret (Arg.imm (t := i64) 0, ()))
                         (Expr.jump Js1.1 (Arg.var dpN.1, ())))
                      (Expr.jump Js1.1 (Arg.var p41.2.1, ()))))))
          kExit) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.var nBv, Arg.imm 3, ()))) m0 := by
  let n : Nat := nBv.toNat
  refine wp_loop_vars2 (t1 := i64) (t2 := i64) (Inv := fun iv dpv mL =>
    ∃ (stL : PoolState) (qhsL : List (BitVec 64)) (qsL : FmpzPoly),
      stL.Wf ∧ st.Extends stL ∧ iv.toNat ≤ n ∧ qhsL.length = n + 1 ∧ qsL.length = n + 1 ∧
      (0 < iv.toNat → BigInt.Denotes stL dpv ((den : Int) ^ (n - iv.toNat))) ∧
      (∀ k, iv.toNat ≤ k → k ≤ n →
        BigInt.Denotes stL (qhsL.getD k 0#64) (qsL.getD k 0) ∧
        CComplex.ofRat (qsL.getD k 0 : Rat) =
          CComplex.ofRat ((((den : Int) ^ (n - k) : Int) : Rat) * P.getD k 0)) ∧
      (CaCtxFullAt L ctx stL ar8 cs ⋆ array64 eidxs eXs ⋆ region gens (40 * n) ⋆
       array64 qCoeffs qhsL ⋆ region hArr (40 * (n + 1)) ⋆ region tmpPtr 40 ⋆
       array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) mL)
    (μ := fun iv _ => iv.toNat) ?_ ?_
  · intro _J iv dpv mL hBack
      ⟨stL, qhsL, qsL, hstL, hstExtL, hivLe, hqhsLen, hqsLen, hdpDen, hqInv, hmL⟩
    wp_unfold; fbranch hGt0 hEq0
    · have hivPos : 0 < iv.toNat := by
        have : (0#64 : BitVec 64).toNat < iv.toNat := by simpa [BitVec.ult_iff_lt] using hGt0
        simpa using this
      have hi1ToNat : (iv - 1#64).toNat = iv.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
      have hMul8i : (iv - 1) * 8 = BitVec.ofNat 64 (8 * (iv.toNat - 1)) := by
        rw [show (1 : BitVec 64) = 1#64 from rfl, ← hi1ToNat]
        exact vieta_mul_bv (iv - 1#64) 8 (by decide)
          (Nat.lt_trans
            (Nat.lt_of_le_of_lt (by rw [hi1ToNat]; exact Nat.le_trans (Nat.sub_le _ _) hivLe) hnLt)
            (by omega))
      have hCpPtrL : loadVal mL i64 cpPtr = some cPtr := by
        rw [hRcpDef] at hmL; exact vieta_load_rcp_ptr (by framecalc using hmL)
      have hCpILoad : loadVal mL i64 (cPtr + (iv - 1) * 8) = some (cpHs.getD (iv.toNat - 1) 0#64) :=
        by
        rw [hMul8i]
        have hIdx1 : iv.toNat - 1 < cpHs.length := by rw [hCpHsLen, hCpLen]; omega
        have hIdx2 : iv.toNat - 1 < (cpHs ++ cpTail).length := by rw [List.length_append]; omega
        have hld := hLoadCp (iv.toNat - 1) hIdx2
          (CaCtxFullAt L ctx stL ar8 cs ⋆ array64 eidxs eXs ⋆ region gens (40 * n) ⋆
           array64 qCoeffs qhsL ⋆ region hArr (40 * (n + 1)) ⋆ region tmpPtr 40 ⋆
           array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
           cell64 fidxOut wOld) mL (by framecalc using hmL)
        rw [List.getElem_append_left hIdx1] at hld
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx1] using hld
      refine ⟨cPtr, hCpPtrL, cpHs.getD (iv.toNat - 1) 0#64, hCpILoad, ?_⟩
      refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
      have hCpIDen : BigInt.Denotes stL (cpHs.getD (iv.toNat - 1) 0#64)
        (cpZ.getD (iv.toNat - 1) 0) :=
        BigInt.Denotes.mono hstExtL (hCpDenAt (iv.toNat - 1) (by omega))
      apply vieta_bi_mul_step hstL hCpIDen (hdpDen hivPos) (by framecalc using hmL)
      intro qv stL1 mL1 hstL1 hExtL1 hqvRes hmL1'
      have hstExt1 : st.Extends stL1 := PoolState.Extends.trans hstExtL hExtL1
      wp_unfold; fbranch hQvOom hQvOk
      · exact hRetirePre stL1 ar8 qhsL mL1 hstL1 hstExt1 har8 (ArenaState.Extends.refl ar8) hqhsLen
          (by framecalc using hmL1')
      · have hQvDen : BigInt.Denotes stL1 qv
          (cpZ.getD (iv.toNat - 1) 0 * (den : Int) ^ (n - iv.toNat)) :=
          hqvRes.resolve_left hQvOk
        obtain ⟨okQi, hmL2⟩ := store_array64 (m := mL1) qv (by omega : iv.toNat - 1 < qhsL.length)
          (by framecalc using hmL1')
        refine ⟨by rw [hMul8i]; exact okQi, ?_⟩
        let qvVal : Int := cpZ.getD (iv.toNat - 1) 0 * (den : Int) ^ (n - iv.toNat)
        let qhsL' := qhsL.set (iv.toNat - 1) qv
        let qsL' := qsL.set (iv.toNat - 1) qvVal
        have hqInv' : ∀ k, iv.toNat - 1 ≤ k → k ≤ n →
            BigInt.Denotes stL1 (qhsL'.getD k 0#64) (qsL'.getD k 0) ∧
            CComplex.ofRat (qsL'.getD k 0 : Rat) =
              CComplex.ofRat ((((den : Int) ^ (n - k) : Int) : Rat) * P.getD k 0) := by
          intro k hk1 hk2
          by_cases hkeq : k = iv.toNat - 1
          · subst hkeq
            have hqhsK : qhsL'.getD (iv.toNat - 1) 0#64 = qv := by
              simp [qhsL', List.getD_eq_getElem?_getD,
                List.getElem?_set_self (by omega : iv.toNat - 1 < qhsL.length)]
            have hqsK : qsL'.getD (iv.toNat - 1) 0 = qvVal := by
              simp [qsL', List.getD_eq_getElem?_getD,
                List.getElem?_set_self (by omega : iv.toNat - 1 < qsL.length)]
            rw [hqhsK, hqsK]; refine ⟨hQvDen, ?_⟩
            have hcoeff := hCpCoeffEq (iv.toNat - 1) (by omega)
            have hpow : (den : Int) ^ (n - (iv.toNat - 1)) = (den : Int) *
              (den : Int) ^ (n - iv.toNat) := by
              rw [show n - (iv.toNat - 1) = (n - iv.toNat) + 1 by omega, Int.pow_succ, Int.mul_comm]
            dsimp only [qvVal]
            congr 1
            have hdc : ((den : Int) : Rat) = (den : Rat) := by exact_mod_cast rfl
            rw [hpow, Rat.intCast_mul, Rat.intCast_mul, hcoeff, hdc]
            exact vieta_rat_mul_comm_assoc (den : Rat) (P.getD (iv.toNat - 1) 0)
              (((den : Int) ^ (n - iv.toNat) : Int) : Rat)
          · have hprev := hqInv k (by omega) hk2
            have hqhsK : qhsL'.getD k 0#64 = qhsL.getD k 0#64 := by
              simp [qhsL', List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkeq)]
            have hqsK : qsL'.getD k 0 = qsL.getD k 0 := by
              simp [qsL', List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkeq)]
            rw [hqhsK, hqsK]; exact ⟨BigInt.Denotes.mono hExtL1 hprev.1, hprev.2⟩
        refine wp_join_state1 (t := i64) (proj := id)
          (Inv := fun dpOut mOut => _J (iv - 1, dpOut, ()) mOut)
          (fun _ dpOut mOut h => by
            change wp Γ Q E (Expr.jump _J (Arg.var (iv - 1), Arg.var dpOut, ())) mOut
            rw [wp_jump]; exact h) (fun Jdp hJdp => ?_)
        wp_unfold; fbranch hI1Pos hI1Zero
        · refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
          apply vieta_bi_mul_step hstL1 (BigInt.Denotes.mono hExtL1 (hdpDen hivPos))
            (BigInt.Denotes.mono hstExt1 hDenDen)
            (by framecalc using hmL2 : (CaCtxFullAt L ctx stL1 ar8 cs ⋆ _) _)
          intro dpNew stL2 mL3 hstL2 hExtL2 hdpRes hmL3'
          have hstExt2 : st.Extends stL2 := PoolState.Extends.trans hstExt1 hExtL2
          wp_unfold; fbranch hDpOom hDpOk
          · exact hRetirePre stL2 ar8 qhsL' mL3 hstL2 hstExt2 har8 (ArenaState.Extends.refl ar8)
              (by simp [qhsL', hqhsLen, n]) (by framecalc using hmL3')
          · have hdpNew : 0 < (iv - 1#64).toNat →
                BigInt.Denotes stL2 dpNew ((den : Int) ^ (n - (iv - 1#64).toNat)) := fun _ => by
              have h0 := hdpRes.resolve_left hDpOk
              rw [hi1ToNat, show n - (iv.toNat - 1) = (n - iv.toNat) + 1 by omega, Int.pow_succ]
              exact h0
            refine hJdp dpNew mL3
              (hBack (iv - 1#64) dpNew mL3 (by rw [hi1ToNat]; exact Nat.sub_lt hivPos Nat.one_pos)
              ⟨stL2, qhsL', qsL', hstL2, hstExt2, by
                  rw [hi1ToNat]; exact Nat.le_trans (Nat.sub_le _ _) hivLe,
               by simp [qhsL', hqhsLen], by simp [qsL', hqsLen], hdpNew,
               fun k hk1 hk2 =>
                 ⟨BigInt.Denotes.mono hExtL2 (hqInv' k (by rw [hi1ToNat] at hk1; exact hk1) hk2).1,
                 (hqInv' k (by rw [hi1ToNat] at hk1; exact hk1) hk2).2⟩, by framecalc using hmL3'⟩)
        · have hi1Zero : (iv - 1#64).toNat = 0 := by
            have h0 : ¬(0 < (iv - 1#64).toNat) := by simpa [BitVec.ult_iff_lt] using hI1Zero
            omega
          refine hJdp dpv _
            (hBack (iv - 1#64) dpv _ (by rw [hi1ToNat]; exact Nat.sub_lt hivPos Nat.one_pos)
            ⟨stL1, qhsL', qsL', hstL1, hstExt1, by
                rw [hi1ToNat]; exact Nat.le_trans (Nat.sub_le _ _) hivLe,
             by
               simp [qhsL', hqhsLen], by simp [qsL', hqsLen], fun h =>
                                           absurd h (by rw [hi1Zero]; exact Nat.lt_irrefl 0),
             fun k hk1 hk2 =>
               hqInv' k (by rw [hi1ToNat] at hk1; exact hk1) hk2,
                 by rw [hMul8i]; framecalc using hmL2⟩)
    · -- Loop 2 exited: iv == 0, qhsL/qsL are complete!
      clear hBack hdpDen
      have hiv0 : iv.toNat = 0 := by
        have h0 : ¬(0 < iv.toNat) := by simpa [BitVec.ult_iff_lt] using hEq0
        omega
      exact hAfter stL qhsL qsL mL hstL hstExtL hqhsLen hqsLen
        (fun k hk => hqInv k (by omega) hk) hmL
  · intro _J hJ; rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJ nBv 3#64 m0 ⟨st, q0.set n 3#64, (List.replicate n 0) ++ [1], hst,
      PoolState.Extends.refl st, Nat.le_refl n, by simp [hq0Len, n], by simp,
      fun _ => by
        rw [show n - nBv.toNat = 0 by omega, Int.pow_zero]; exact BigInt.Denotes.one st, ?_, hm0⟩
    intro k hk1 hk2
    have hkn : k = n := Nat.le_antisymm hk2 hk1
    subst hkn
    have hqhsN : (q0.set n 3#64).getD n 0#64 = 3#64 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : n < q0.length)]
    have hqsN : (List.replicate n (0 : Int) ++ [1]).getD n 0 = 1 := by
      simp [List.getD_eq_getElem?_getD]
    rw [hqhsN, hqsN, Nat.sub_self, Int.pow_zero, hPn1]
    exact ⟨BigInt.Denotes.one st, by simp⟩



theorem vieta_loop3_wp {Γ : Env} {nBv hArr : BitVec 64} {stL : PoolState}
    {FR : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {E : XPost}
    {kExit : Tup Val [i64] → Expr Val Cont [i64]}
    (hnLt : nBv.toNat < 2 ^ 24)
    (hm0 : (region hArr (40 * (nBv.toNat + 1)) ⋆ FR) m0)
    (hAfter : ∀ (iv3 : BitVec 64) (m3 : Mem 64), iv3.toNat = nBv.toNat + 1 →
      (cell64 hArr 0#64 ⋆ cell64 (hArr + 8#64) 0#64 ⋆ cell64 (hArr + 16#64) 0#64 ⋆
       cell64 (hArr + 24#64) 0#64 ⋆ cell64 (hArr + 32#64) nBv ⋆
       FmpzMpolyArrayAt stL (hArr + 40#64) (List.replicate nBv.toNat ⟨nBv.toNat, []⟩) ⋆ FR) m3 →
      wp Γ Q E (kExit (iv3, ())) m3) :
    wp Γ Q E
      (Expr.group (fun Js => Blocks.cons (fun (iv3 : Tup Val [i64]) =>
        Expr.let_ { code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                    args := (Arg.var iv3.1, Arg.var nBv, ()) } fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.let_ { code := OpCode.mul i64, args := (Arg.var iv3.1, Arg.imm 40, ()) } fun o0 =>
           Expr.let_ { code := OpCode.add i64, args := (Arg.var hArr, Arg.var o0.1, ()) } fun a0 =>
           Expr.store (t := i64) (Arg.imm 0) (Arg.var a0.1)
             (Expr.let_
               { code := OpCode.mul i64, args := (Arg.var iv3.1, Arg.imm 40, ()) } fun o1 =>
              Expr.let_
                { code := OpCode.add i64, args := (Arg.var hArr, Arg.var o1.1, ()) } fun a1 =>
              Expr.let_ { code := OpCode.add i64, args := (Arg.var a1.1, Arg.imm 8, ()) } fun b1 =>
              Expr.store (t := i64) (Arg.imm 0) (Arg.var b1.1)
                (Expr.let_
                  { code := OpCode.mul i64, args := (Arg.var iv3.1, Arg.imm 40, ()) } fun o2 =>
                 Expr.let_
                   { code := OpCode.add i64, args := (Arg.var hArr, Arg.var o2.1, ()) } fun a2 =>
                 Expr.let_
                   { code := OpCode.add i64, args := (Arg.var a2.1, Arg.imm 16, ()) } fun b2 =>
                 Expr.store (t := i64) (Arg.imm 0) (Arg.var b2.1)
                   (Expr.let_
                     { code := OpCode.mul i64, args := (Arg.var iv3.1, Arg.imm 40, ()) } fun o3 =>
                    Expr.let_
                      { code := OpCode.add i64, args := (Arg.var hArr, Arg.var o3.1, ()) } fun a3 =>
                    Expr.let_
                      { code := OpCode.add i64, args := (Arg.var a3.1, Arg.imm 24, ()) } fun b3 =>
                    Expr.store (t := i64) (Arg.imm 0) (Arg.var b3.1)
                      (Expr.let_
                        { code := OpCode.mul i64, args := (Arg.var iv3.1, Arg.imm 40, ()) }
                          fun o4 =>
                       Expr.let_
                         { code := OpCode.add i64, args := (Arg.var hArr, Arg.var o4.1, ()) }
                           fun a4 =>
                       Expr.let_
                         { code := OpCode.add i64, args := (Arg.var a4.1, Arg.imm 32, ()) }
                           fun b4 =>
                       Expr.store (t := i64) (Arg.var nBv) (Arg.var b4.1)
                         (Expr.let_
                           { code := OpCode.add i64, args := (Arg.var iv3.1, Arg.imm 1, ()) }
                             fun nxt =>
                          Expr.jump Js.1 (Arg.var nxt.1, ())))))))
          (kExit iv3)) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.imm 0, ()))) m0 := by
  let n : Nat := nBv.toNat
  refine wp_loop_vars1 (t1 := i64) (Inv := fun iv3 m3 =>
    iv3.toNat ≤ n + 1 ∧
    ((if iv3.toNat = 0 then region hArr (40 * (n + 1))
      else cell64 hArr 0#64 ⋆ cell64 (hArr + 8#64) 0#64 ⋆ cell64 (hArr + 16#64) 0#64 ⋆
           cell64 (hArr + 24#64) 0#64 ⋆ cell64 (hArr + 32#64) nBv ⋆
           FmpzMpolyArrayAt stL (hArr + 40#64) (List.replicate (iv3.toNat - 1) ⟨n, []⟩) ⋆
           region (hArr + BitVec.ofNat 64 (40 * iv3.toNat)) (40 * (n + 1 - iv3.toNat))) ⋆ FR) m3)
    (μ := fun iv3 => n + 1 - iv3.toNat) ?_ ?_
  · intro _J3 iv3 m3 hBack3 ⟨hiv3Le, hm3⟩
    wp_unfold; fbranch hLeN hGtN
    · have hiv3Lt : iv3.toNat ≤ n := by simpa [BitVec.ule_iff_le] using hLeN
      have hMul40 : iv3 * 40 = BitVec.ofNat 64 (40 * iv3.toNat) :=
        vieta_mul_bv iv3 40 (by decide) (by omega)
      have hiv31 : (iv3 + 1#64).toNat = iv3.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      by_cases hz : iv3.toNat = 0
      · simp only [hz, ↓reduceIte] at hm3
        have hSpH := vieta_region_split (a := hArr) (n1 := 40) (n2 := 40 * n) (m := m3) (by omega)
          (by rw [show 40 + 40 * n = 40 * (n + 1) by omega]; framecalc using hm3)
        obtain ⟨c0, c1, c2, c3, c4, h5⟩ :=
          vieta_region40_to_5cells (by framecalc using hSpH : (region hArr 40 ⋆ _) m3)
        obtain ⟨ok1, hm1⟩ := store_cell64 0#64 (by framecalc using h5 : (cell64 hArr c0 ⋆ _) m3)
        obtain ⟨ok2, hm2⟩ :=
          store_cell64 0#64
            (by framecalc using hm1 : (cell64 (hArr + 8#64) c1 ⋆ _) (storeMem m3 i64 hArr 0#64))
        obtain ⟨ok3, hm3a⟩ :=
          store_cell64 0#64
            (by framecalc using hm2 : (cell64 (hArr + 16#64) c2 ⋆ _)
              (storeMem (storeMem m3 i64 hArr 0#64) i64 (hArr + 8#64) 0#64))
        obtain ⟨ok4, hm4⟩ :=
          store_cell64 0#64
            (by framecalc using hm3a : (cell64 (hArr + 24#64) c3 ⋆ _)
              (storeMem (storeMem (storeMem m3 i64 hArr 0#64) i64 (hArr + 8#64) 0#64) i64
                (hArr + 16#64) 0#64))
        obtain ⟨ok5, hm5⟩ :=
          store_cell64 nBv
            (by framecalc using hm4 : (cell64 (hArr + 32#64) c4 ⋆ _)
              (storeMem
                (storeMem (storeMem (storeMem m3 i64 hArr 0#64) i64 (hArr + 8#64) 0#64) i64
                  (hArr + 16#64) 0#64) i64 (hArr + 24#64) 0#64))
        have hA0 : hArr + iv3 * 40 = hArr := by rw [hMul40, hz]; simp
        refine ⟨by rw [hA0]; exact ok1, by rw [hA0]; exact ok2, by rw [hA0]; exact ok3,
          by rw [hA0]; exact ok4, by rw [hA0]; exact ok5, ?_⟩
        refine hBack3 (iv3 + 1#64) _ (by rw [hiv31]; omega) ⟨by omega, ?_⟩
        simp only [hiv31, hz, Nat.zero_add, show (1 : Nat) ≠ 0 by omega, ↓reduceIte,
          Nat.sub_self, List.replicate_zero, FmpzMpolyArrayAt, Nat.mul_one, Nat.add_sub_cancel]
        rw [hA0]; framecalc using hm5
      · simp only [hz, ↓reduceIte] at hm3
        have hSpH := vieta_region_split (a := hArr + BitVec.ofNat 64 (40 * iv3.toNat))
          (n1 := 40) (n2 := 40 * (n - iv3.toNat)) (m := m3) (by omega)
          (by rw [show 40 + 40 * (n - iv3.toNat) = 40 * (n + 1 - iv3.toNat) by
              omega]; framecalc using hm3)
        have h5 := vieta_store_zero_mpoly5 (st := stL) (nv := n)
          (by framecalc using hSpH : (region (hArr + BitVec.ofNat 64 (40 * iv3.toNat)) 40 ⋆ _) m3)
        dsimp only at h5
        have hNvEq : BitVec.ofNat 64 n = nBv := BitVec.eq_of_toNat_eq (by simp [n])
        rw [hNvEq] at h5
        refine ⟨by rw [hMul40]; exact h5.1, by rw [hMul40]; exact h5.2.1,
          by rw [hMul40]; exact h5.2.2.1, by rw [hMul40]; exact h5.2.2.2.1,
          by rw [hMul40]; exact h5.2.2.2.2.1, ?_⟩
        refine hBack3 (iv3 + 1#64) _
          (by rw [hiv31]; exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hiv3Lt) (Nat.lt_succ_self _))
          ⟨by rw [hiv31]; exact Nat.succ_le_succ hiv3Lt, ?_⟩
        simp only [hiv31, show iv3.toNat + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
        have hAddrNext : hArr + BitVec.ofNat 64 (40 * iv3.toNat) + 40#64 =
            hArr + BitVec.ofNat 64 (40 * (iv3.toNat + 1)) := by
          rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
              ← BitVec.ofNat_add, show 40 * iv3.toNat + 40 = 40 * (iv3.toNat + 1) by omega]
        have h5m := h5.2.2.2.2.2
        have h5m' : (FmpzMpolyAt stL (hArr + BitVec.ofNat 64 (40 * ((iv3.toNat - 1) + 1))) ⟨n, []⟩ ⋆
            FmpzMpolyArrayAt stL (hArr + 40#64) (List.replicate (iv3.toNat - 1) ⟨n, []⟩) ⋆
            (cell64 hArr 0#64 ⋆ cell64 (hArr + 8#64) 0#64 ⋆ cell64 (hArr + 16#64) 0#64 ⋆
             cell64 (hArr + 24#64) 0#64 ⋆ cell64 (hArr + 32#64) nBv ⋆
             region (hArr + BitVec.ofNat 64 (40 * iv3.toNat) + 40#64) (40 * (n - iv3.toNat)) ⋆ FR))
            (storeMem (storeMem (storeMem (storeMem (storeMem m3 i64
              (hArr + BitVec.ofNat 64 (40 * iv3.toNat)) 0#64) i64
              (hArr + BitVec.ofNat 64 (40 * iv3.toNat) + 8#64) 0#64) i64
              (hArr + BitVec.ofNat 64 (40 * iv3.toNat) + 16#64) 0#64) i64
              (hArr + BitVec.ofNat 64 (40 * iv3.toNat) + 24#64) 0#64) i64
              (hArr + BitVec.ofNat 64 (40 * iv3.toNat) + 32#64) nBv) := by
          rw [show iv3.toNat - 1 + 1 = iv3.toNat by omega]; framecalc using h5m
        have hStep := vieta_harr_step h5m'
        rw [show iv3.toNat - 1 + 1 = iv3.toNat by omega, hAddrNext] at hStep
        rw [hMul40, show n + 1 - (iv3.toNat + 1) = n - iv3.toNat by omega]
        framecalc using hStep
    · clear hBack3
      have hiv3Eq : iv3.toNat = n + 1 :=
        Nat.le_antisymm hiv3Le (Nat.not_le.mp (by simpa [BitVec.ule_iff_le] using hGtN))
      simp only [hiv3Eq, show n + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
        Nat.mul_zero] at hm3
      have hNoR0 : (cell64 hArr 0#64 ⋆ cell64 (hArr + 8#64) 0#64 ⋆ cell64 (hArr + 16#64) 0#64 ⋆
          cell64 (hArr + 24#64) 0#64 ⋆ cell64 (hArr + 32#64) nBv ⋆
          FmpzMpolyArrayAt stL (hArr + 40#64) (List.replicate n ⟨n, []⟩) ⋆ FR) m3 := by
        have h0 := sep_mono (P := region (hArr + BitVec.ofNat 64 (40 * (n + 1))) 0) (P' := emp)
          (fun _ ⟨bs, hbs, hAt⟩ => by
            cases bs with
            | nil => have he :=
              eq_nil_At (hArr + BitVec.ofNat 64 (40 * (n + 1))); rw [he]; exact hAt.symm
            | cons _ _ => simp at hbs)
          (by framecalc using hm3 : (region (hArr + BitVec.ofNat 64 (40 * (n + 1))) 0 ⋆ _) m3)
        framecalc using h0
      exact hAfter iv3 m3 hiv3Eq hNoR0
  · intro _J3 hJ3; rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ3 0#64 m0
      ⟨Nat.zero_le _, by
          simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, ↓reduceIte]; exact hm0⟩



theorem vieta_loop4a_wp {Γ : Env} {nBv unitExp kBv : BitVec 64}
    {usK : List (BitVec 32)} {FR : Mem 64 → Prop} {mK : Mem 64}
    {Q : Post [i64]} {E : XPost} {kExit : Tup Val [i64] → Expr Val Cont [i64]}
    (hnLt : nBv.toNat < 2 ^ 24) (hkLt : kBv.toNat < nBv.toNat) (husLen : usK.length = nBv.toNat)
    (hmK : (array (t := i32) unitExp usK ⋆ FR) mK)
    (hAfter : ∀ (ivA : BitVec 64) (usA : List (BitVec 32)) (mA : Mem 64),
      usA.length = nBv.toNat →
      (∀ v, evalMonomialCAux v 0 (usA.map BitVec.toNat) = v kBv.toNat) →
      (array (t := i32) unitExp usA ⋆ FR) mA → wp Γ Q E (kExit (ivA, ())) mA) :
    wp Γ Q E
      (Expr.group (fun Js1 => Blocks.cons (fun (ivA : Tup Val [i64]) =>
        Expr.let_ { code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    args := (Arg.var ivA.1, Arg.var nBv, ()) } fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.let_ { code := OpCode.mul i64, args := (Arg.var ivA.1, Arg.imm 4, ()) } fun o =>
           Expr.let_ { code := OpCode.add i64, args := (Arg.var unitExp, Arg.var o.1, ()) } fun a =>
           Expr.group (fun _Js => Blocks.cons (fun (v32 : Tup Val [i32]) =>
             Expr.store (t := i32) (Arg.var v32.1) (Arg.var a.1)
               (Expr.let_
                 { code := OpCode.add i64, args := (Arg.var ivA.1, Arg.imm 1, ()) } fun nxt =>
                Expr.jump Js1.1 (Arg.var nxt.1, ()))) Blocks.nil)
             (fun Js =>
               Expr.let_ { code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                           args := (Arg.var ivA.1, Arg.var kBv, ()) } fun ceq =>
               Expr.jnz (Arg.var ceq.1) (Expr.jump Js.1 (Arg.imm (t := i32) 1, ()))
                 (Expr.jump Js.1 (Arg.imm (t := i32) 0, ()))))
          (kExit ivA)) Blocks.nil)
        (fun Js1 => Expr.jump Js1.1 (Arg.imm 0, ()))) mK := by
  let n : Nat := nBv.toNat
  let k' : Nat := kBv.toNat
  refine wp_loop_vars1 (t1 := i64) (Inv := fun ivA mA =>
    ∃ (usA : List (BitVec 32)), ivA.toNat ≤ n ∧ usA.length = n ∧
      (∀ idx, idx < ivA.toNat → usA.getD idx 0#32 = if idx = k' then 1#32 else 0#32) ∧
      (array (t := i32) unitExp usA ⋆ FR) mA)
    (μ := fun ivA => n - ivA.toNat) ?_ ?_
  · intro _JA ivA mA hBackA ⟨usA, hivALe, husALen, husAInv, hmA⟩
    wp_unfold; fbranch hALt hAGe
    · have hivALt : ivA.toNat < n := by simpa [BitVec.ult_iff_lt] using hALt
      have hMul4A : ivA * 4 = BitVec.ofNat 64 (i32.bytes * ivA.toNat) := by
        have hb4 : i32.bytes = 4 := by decide
        rw [hb4]; exact vieta_mul_bv ivA 4 (by decide) (by omega)
      have hivALtU : ivA.toNat < usA.length := husALen.symm ▸ hivALt
      have hivA1 : (ivA + 1#64).toNat = ivA.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine wp_join_state1 (t := i32) (proj := id)
        (Inv := fun v32 mS => mS = mA ∧ v32 = if ivA.toNat = k' then 1#32 else 0#32)
        (fun _ v32 mS ⟨hmEq, hvEq⟩ => by
          subst hmEq; wp_unfold; dsimp only [id]
          obtain ⟨okU, hmA1⟩ := store_array (t := i32) (m := mS) v32 vieta_i32_bytes_le hivALtU
            (by framecalc using hmA)
          refine ⟨by rw [hMul4A]; exact okU, ?_⟩
          refine hBackA (ivA + 1#64) _
            (by rw [hivA1]; exact Nat.sub_lt_sub_left hivALt (Nat.lt_succ_self _))
            ⟨usA.set ivA.toNat v32, by rw [hivA1]; exact hivALt, by simp [husALen], ?_,
             by rw [hMul4A]; framecalc using hmA1⟩
          intro idx hidx; rw [hivA1] at hidx
          by_cases heq : idx = ivA.toNat
          · subst heq; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hivALtU, hvEq]
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq)]
            exact husAInv idx (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hidx) heq))
        (fun Jv hJv => by
          wp_unfold; fbranch hEqK hNeK
          · have h1 : ivA.toNat = k' := by rw [hEqK]
            exact hJv 1#32 mA ⟨rfl, by simp [h1]⟩
          · have h1 : ivA.toNat ≠ k' := fun h => hNeK (BitVec.eq_of_toNat_eq h)
            exact hJv 0#32 mA ⟨rfl, by simp [h1]⟩)
    · clear hBackA
      have hivAEq : ivA.toNat = n := by
        have : ¬(ivA.toNat < n) := by simpa [BitVec.ult_iff_lt] using hAGe
        omega
      have hUnitEv : ∀ v : Nat → CComplex, evalMonomialCAux v 0 (usA.map BitVec.toNat) = v k' := by
        intro v
        have hMapEq : usA.map BitVec.toNat =
          (List.range n).map (fun idx => if idx = k' then 1 else 0) := by
          apply List.ext_getElem (by simp [husALen])
          intro idx h1 _
          simp only [List.getElem_map, List.getElem_range]
          have h0 := husAInv idx (by simp [husALen] at h1; omega)
          have hgd : usA[idx]'(by simp [husALen] at h1; omega) = usA.getD idx 0#32 := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [husALen] at h1; omega)]
            rfl
          rw [hgd, h0]; split <;> rfl
        rw [hMapEq]; exact vieta_evalMonomial_unit v n k' (by omega)
      exact hAfter ivA usA mA husALen hUnitEv hmA
  · intro _JA hJA; rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJA 0#64 mK ⟨usK, Nat.zero_le _, husLen, fun _ h => absurd h (Nat.not_lt_zero _), hmK⟩



theorem vieta_loop4b_wp {Γ : Env} {L : CaCtxLayout}
    {ctx fidxOut nBv eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp wOld kv : BitVec 64}
    {stK : PoolState} {arK : ArenaState} {cs : CaCtxState}
    {eXs qhsL : List (BitVec 64)} {hsK gsK : List FmpzMpoly} {usA : List (BitVec 32)}
    {Rcp : Mem 64 → Prop} {mA : Mem 64} {Q : Post [i64]} {E : XPost}
    {kExit : Expr Val Cont [i64]}
    (hMMulT : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hMAdd : Γ.Has "fmpz_mpoly_add" CaDeps.fmpzMpolyAddSpec)
    (hnLt : nBv.toNat < 2 ^ 24) (hstK : stK.Wf) (harK : arK.Wf)
    (hkvPos : 0 < kv.toNat) (hkvLe : kv.toNat ≤ nBv.toNat)
    (hhsLen : hsK.length = nBv.toNat + 1) (husALen : usA.length = nBv.toNat)
    (hUnitEv : ∀ v : Nat → CComplex, evalMonomialCAux v 0 (usA.map BitVec.toNat) = v (kv.toNat - 1))
    (hhsInv : ∀ j, j ≤ nBv.toNat → (hsK.getD j ⟨nBv.toNat, []⟩).nvars = nBv.toNat ∧
      (j ≤ kv.toNat → ∀ v, evalMpolyC (hsK.getD j ⟨nBv.toNat, []⟩) v =
        completeHomogEval v nBv.toNat (nBv.toNat - kv.toNat) j))
    (hRetireL4 : ∀ (st' : PoolState) (ar' : ArenaState) (k : Nat) (gs' hs' : List FmpzMpoly)
      (us' : List (BitVec 32)) (m' : Mem 64),
      st'.Wf → stK.Extends st' → ar'.Wf → arK.Extends ar' → k ≤ nBv.toNat → us'.length = nBv.toNat →
      (CaCtxFullAt L ctx st' ar' cs ⋆ array64 eidxs eXs ⋆ region gens (40 * k) ⋆
       FmpzMpolyArrayAt st' (gens + BitVec.ofNat 64 (40 * k)) gs' ⋆ array64 qCoeffs qhsL ⋆
       FmpzMpolyArrayAt st' hArr hs' ⋆ FmpzMpolySlot tmpPtr ⋆
       array (t := i32) unitExp us' ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) m' → Q (0#64, ()) m')
    (hmA : (CaCtxFullAt L ctx stK arK cs ⋆ array64 eidxs eXs ⋆ region gens (40 * kv.toNat) ⋆
      FmpzMpolyArrayAt stK (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆
      array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stK hArr hsK ⋆ FmpzMpolySlot tmpPtr ⋆
      array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
      cell64 fidxOut wOld ⋆ Rcp) mA)
    (hAfter : ∀ (stB : PoolState) (arB : ArenaState) (hsB : List FmpzMpoly) (mB : Mem 64),
      stB.Wf → stK.Extends stB → arB.Wf → arK.Extends arB → hsB.length = nBv.toNat + 1 →
      (∀ idx, idx ≤ nBv.toNat → (hsB.getD idx ⟨nBv.toNat, []⟩).nvars = nBv.toNat ∧
        (idx < kv.toNat - 1 + 2 → ∀ v, evalMpolyC (hsB.getD idx ⟨nBv.toNat, []⟩) v =
          completeHomogEval v nBv.toNat (nBv.toNat - (kv.toNat - 1)) idx)) →
      (CaCtxFullAt L ctx stB arB cs ⋆ array64 eidxs eXs ⋆ region gens (40 * kv.toNat) ⋆
       FmpzMpolyArrayAt stB (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆
       array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stB hArr hsB ⋆ FmpzMpolySlot tmpPtr ⋆
       array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) mB → wp Γ Q E kExit mB) :
    wp Γ Q E
      (Expr.group (fun Js2 => Blocks.cons (fun (jv : Tup Val [i64]) =>
        Expr.let_ { code := OpCode.add i64, args := (Arg.var (kv - 1), Arg.imm 1, ()) } fun lim =>
        Expr.let_ { code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                    args := (Arg.var jv.1, Arg.var lim.1, ()) } fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.load i64 (Arg.var ctx) fun pCtx =>
           Expr.let_ { code := OpCode.sub i64, args := (Arg.var jv.1, Arg.imm 1, ()) } fun j1 =>
           Expr.let_ { code := OpCode.mul i64, args := (Arg.var j1.1, Arg.imm 40, ()) } fun o1 =>
           Expr.let_ { code := OpCode.add i64, args := (Arg.var hArr, Arg.var o1.1, ()) } fun a1 =>
           Expr.call "fmpz_mpoly_mul_term" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
             (Arg.var pCtx, Arg.var tmpPtr, Arg.var a1.1, Arg.imm 3, Arg.var unitExp, ()) fun rcM =>
           Expr.let_ { code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var rcM.1, Arg.imm 0, ()) } fun cM =>
           Expr.jnz (Arg.var cM.1) (Expr.ret (Arg.imm (t := i64) 0, ()))
             (Expr.load i64 (Arg.var ctx) fun pCtx2 =>
              Expr.let_ { code := OpCode.mul i64, args := (Arg.var jv.1, Arg.imm 40, ()) } fun o2 =>
              Expr.let_
                { code := OpCode.add i64, args := (Arg.var hArr, Arg.var o2.1, ()) } fun a2 =>
              Expr.let_ { code := OpCode.mul i64, args := (Arg.var jv.1, Arg.imm 40, ()) } fun o3 =>
              Expr.let_
                { code := OpCode.add i64, args := (Arg.var hArr, Arg.var o3.1, ()) } fun a3 =>
              Expr.call "fmpz_mpoly_add" (as := [i64, i64, i64, i64]) (bs := [i64])
                (Arg.var pCtx2, Arg.var a2.1, Arg.var a3.1, Arg.var tmpPtr, ()) fun rcA =>
              Expr.let_ { code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var rcA.1, Arg.imm 0, ()) } fun cA =>
              Expr.jnz (Arg.var cA.1) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_
                  { code := OpCode.add i64, args := (Arg.var jv.1, Arg.imm 1, ()) } fun nxt =>
                 Expr.jump Js2.1 (Arg.var nxt.1, ()))))
          kExit) Blocks.nil)
        (fun Js2 => Expr.jump Js2.1 (Arg.imm 1, ()))) mA := by
  let n : Nat := nBv.toNat
  let k' : Nat := kv.toNat - 1
  have hstExtK : stK.Extends stK := PoolState.Extends.refl stK
  have harExtK : arK.Extends arK := ArenaState.Extends.refl arK
  refine wp_loop_vars1 (t1 := i64) (Inv := fun jv mB =>
    ∃ (stB : PoolState) (arB : ArenaState) (hsB : List FmpzMpoly),
      stB.Wf ∧ stK.Extends stB ∧ arB.Wf ∧ arK.Extends arB ∧
      1 ≤ jv.toNat ∧ jv.toNat ≤ k' + 2 ∧ hsB.length = n + 1 ∧
      (∀ idx, idx ≤ n → (hsB.getD idx ⟨n, []⟩).nvars = n ∧
        (idx < jv.toNat → ∀ v, evalMpolyC (hsB.getD idx ⟨n, []⟩) v =
          completeHomogEval v n (n - k') idx) ∧
        (jv.toNat ≤ idx → idx ≤ k' + 1 → ∀ v, evalMpolyC (hsB.getD idx ⟨n, []⟩) v =
          completeHomogEval v n (n - kv.toNat) idx)) ∧
      (CaCtxFullAt L ctx stB arB cs ⋆ array64 eidxs eXs ⋆
       region gens (40 * kv.toNat) ⋆
       FmpzMpolyArrayAt stB (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆
       array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stB hArr hsB ⋆ FmpzMpolySlot tmpPtr ⋆
       array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) mB)
    (μ := fun jv => k' + 2 - jv.toNat) ?_ ?_
  · intro _JB jv mB hBackB ⟨stB, arB, hsB, hstB, hstExtB, harB, harExtB,
      hjv1, hjvLe, hhsBLen, hhsBInv, hmB⟩
    wp_unfold; fbranch hJLe hJGt
    · have hjvLeK : jv.toNat ≤ k' + 1 := by
        clear hBackB
        have h1 : (kv - 1 + 1 : BitVec 64) = kv := by rw [BitVec.sub_add_cancel]
        rw [h1] at hJLe
        have : jv.toNat ≤ kv.toNat := by simpa [BitVec.ule_iff_le] using hJLe
        omega
      have hBArith := vieta_loop4b_arith n kv.toNat hsB.length jv.toNat
        hnLt hkvPos hkvLe hhsBLen hjv1 hjvLeK
      -- Load ctx->poly for mul_term
      have hPolyLdB : loadVal mB i64 ctx = some L.polyPtr :=
        vieta_ctx_load_poly (by framecalc using hmB : (CaCtxFullAt L ctx stB arB cs ⋆ _) mB)
      refine ⟨L.polyPtr, hPolyLdB, ?_⟩
      -- Split hsB[j - 1] from FmpzMpolyArrayAt stB hArr hsB
      have hj1Lt : jv.toNat - 1 < hsB.length := hBArith.1
      obtain ⟨FH1, hSpH1, hMonoH1, hReH1⟩ := vieta_mpolyArray_split_idx hj1Lt
        (by framecalc using hmB : (FmpzMpolyArrayAt stB hArr hsB ⋆ _) mB)
      have hAddrJ1 : hArr + (jv - 1) * 40 = hArr + BitVec.ofNat 64 (40 * (jv.toNat - 1)) := by
        have hsub : (jv - 1).toNat = jv.toNat - 1 := vieta_bv_sub1_toNat jv hjv1
        rw [← hsub, show (40 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
            vieta_mul_bv (jv - 1) 40 (by decide) (by rw [hsub]; exact hBArith.2.2.2.2.2.1)]
      refine wp_call_spec hMMulT ?_; dsimp only [vals, Arg.val]
      rw [hAddrJ1]
      have hNvJ1 : (hsB[jv.toNat - 1]'hj1Lt).nvars = n := by
        have h0 := (hhsBInv (jv.toNat - 1) hBArith.2.2.1).1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1Lt] using h0
      apply vieta_mpoly_mul_term_step (A := hsB[jv.toNat - 1]'hj1Lt) (zc := 1)
        hstB harB (BigInt.Denotes.one stB) (by rw [husALen, hNvJ1]) (by framecalc using hSpH1)
      intro rcM stB1 arB1 tmpP mB1 hRcM hStepM
      refine ⟨fun h1M hNvM hEvM hmB1 => ?_, fun h0M hmB1 => ?_⟩
      · have hHRe1 := hReH1 stB1 (hsB[jv.toNat - 1]'hj1Lt) _ mB1
          (by have hM := sep_mono (P := FH1 stB) (P' := FH1 stB1)
                (fun _ => hMonoH1 stB stB1 _ hStepM.2.1)
                  (by framecalc using hmB1 : (FH1 stB ⋆ _) mB1)
              framecalc using hM)
        rw [List.set_getElem_self] at hHRe1
        have hGsMono1 := sep_mono
          (P := FmpzMpolyArrayAt stB (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
          (P' := FmpzMpolyArrayAt stB1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
          (fun _ => FmpzMpolyArrayAt.monoC hStepM.2.1)
          (by framecalc using hHRe1 :
            (FmpzMpolyArrayAt stB (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆ _) mB1)
        wp_unfold; fbranch hBadM _hOkM; · exact absurd hBadM vieta_one_ne_zero
        -- Call fmpz_mpoly_add(ctx->poly, &h_arr[j], &h_arr[j], tmp)
        have hPolyLdB1 : loadVal mB1 i64 ctx = some L.polyPtr :=
          vieta_ctx_load_poly (by framecalc using hGsMono1 :
            (CaCtxFullAt L ctx stB1 arB1 cs ⋆ _) mB1)
        refine ⟨L.polyPtr, hPolyLdB1, ?_⟩
        have hjLt : jv.toNat < hsB.length := hBArith.2.1
        obtain ⟨FH2, hSpH2, hMonoH2, hReH2⟩ := vieta_mpolyArray_split_idx hjLt
          (by framecalc using hGsMono1 : (FmpzMpolyArrayAt stB1 hArr hsB ⋆ _) mB1)
        have hAddrJ : hArr + jv * 40 = hArr + BitVec.ofNat 64 (40 * jv.toNat) := by
          rw [show (40 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
              vieta_mul_bv jv 40 (by decide) hBArith.2.2.2.2.1]
        refine wp_call_spec hMAdd ?_; dsimp only [vals, Arg.val]; rw [hAddrJ]
        have hNvJ : (hsB[jv.toNat]'hjLt).nvars = n := by
          have h0 := (hhsBInv jv.toNat hBArith.2.2.2.1).1
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt] using h0
        apply vieta_mpoly_add_inplace_step (A := hsB[jv.toNat]'hjLt) (B := tmpP)
          hStepM.1 hStepM.2.2.1 (by rw [hNvJ]; omega) (by rw [hNvJ, hNvM, hNvJ1])
          (by framecalc using hSpH2)
        intro rcA stB2 arB2 hNew mB2 hRcA hStepA
        refine ⟨fun h1A hNvA hEvA hmB2 => ?_, fun h0A hmB2 => ?_⟩
        · have hHRe2 := hReH2 stB2 hNew _ mB2
            (by have hM := sep_mono (P := FH2 stB1) (P' := FH2 stB2)
                  (fun _ => hMonoH2 stB1 stB2 _ hStepA.2.1)
                    (by framecalc using hmB2 : (FH2 stB1 ⋆ _) mB2)
                framecalc using hM)
          have hGsMono2 := sep_mono
            (P := FmpzMpolyArrayAt stB1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
            (P' := FmpzMpolyArrayAt stB2 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
            (fun _ => FmpzMpolyArrayAt.monoC hStepA.2.1)
            (by framecalc using hHRe2 :
              (FmpzMpolyArrayAt stB1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆ _) mB2)
          have hTmpSl := vieta_mpolyAt_to_slot (m := mB2)
            (by rw [hNvM, hNvJ1]; exact hBArith.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
            (by framecalc using hGsMono2 : (FmpzMpolyAt stB2 tmpPtr tmpP ⋆ _) mB2)
          wp_unfold; fbranch hBadA _hOkA; · exact absurd hBadA vieta_one_ne_zero
          have hjv1' : (jv + 1#64).toNat = jv.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt hBArith.2.2.2.2.2.2.1]
          refine hBackB (jv + 1#64) mB2
            (by
              rw [hjv1']
              exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hjvLeK) (Nat.lt_succ_self _))
            ⟨stB2, arB2, hsB.set jv.toNat hNew, hStepA.1,
             PoolState.Extends.trans hstExtB (PoolState.Extends.trans hStepM.2.1 hStepA.2.1),
             hStepA.2.2.1,
             ArenaState.Extends.trans harExtB (ArenaState.Extends.trans hStepM.2.2.2 hStepA.2.2.2),
             by rw [hjv1']; exact hBArith.2.2.2.2.2.2.2.1,
             by rw [hjv1']; exact hBArith.2.2.2.2.2.2.2.2.1,
             by simp [hhsBLen], ?_, by framecalc using hTmpSl⟩
          intro idx hidx
          by_cases hij : idx = jv.toNat
          · subst hij
            have hgd : (hsB.set jv.toNat hNew).getD jv.toNat ⟨n, []⟩ = hNew := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hjLt]
            rw [hgd]
            refine
              ⟨by rw [hNvA, hNvJ], fun _ v => ?_, fun h => absurd h (by
                  rw [hjv1']; exact Nat.not_le.mpr (Nat.lt_succ_self _))⟩
            rw [hEvA v, hEvM v, hUnitEv v]
            have hPrevJ : evalMpolyC (hsB[jv.toNat]'hjLt) v =
                completeHomogEval v n (n - kv.toNat) jv.toNat := by
              have h0 := (hhsBInv jv.toNat hBArith.2.2.2.1).2.2 (Nat.le_refl _) hjvLeK v
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt] using h0
            have hPrevJ1 : evalMpolyC (hsB[jv.toNat - 1]'hj1Lt) v =
                completeHomogEval v n (n - k') (jv.toNat - 1) := by
              have h0 :=
                (hhsBInv (jv.toNat - 1) hBArith.2.2.1).2.1 hBArith.2.2.2.2.2.2.2.2.2.2.2.2.1 v
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1Lt] using h0
            rw [hPrevJ, hPrevJ1]
            have hnk : n - k' = (n - kv.toNat) + 1 := hBArith.2.2.2.2.2.2.2.2.2.1
            have hjSplit : jv.toNat = (jv.toNat - 1) + 1 := hBArith.2.2.2.2.2.2.2.2.2.2.1
            have hIdxK : n - 1 - (n - kv.toNat) = k' := hBArith.2.2.2.2.2.2.2.2.2.2.2.1
            have hRec : completeHomogEval v n (n - k') jv.toNat =
                completeHomogEval v n (n - kv.toNat) jv.toNat +
                v k' * completeHomogEval v n (n - k') (jv.toNat - 1) := by
              have h1 : completeHomogEval v n ((n - kv.toNat) + 1) ((jv.toNat - 1) + 1) =
                  completeHomogEval v n (n - kv.toNat) ((jv.toNat - 1) + 1) +
                  v (n - 1 - (n - kv.toNat)) *
                    completeHomogEval v n ((n - kv.toNat) + 1) (jv.toNat - 1) := by
                simp only [completeHomogEval]
              rw [← hnk, ← hjSplit, hIdxK] at h1; exact h1
            rw [hRec]
            exact vieta_c_add_mul1 (completeHomogEval v n (n - kv.toNat) jv.toNat)
              (completeHomogEval v n (n - k') (jv.toNat - 1)) (v k')
          · have hgd : (hsB.set jv.toNat hNew).getD idx ⟨n, []⟩ = hsB.getD idx ⟨n, []⟩ := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij)]
            rw [hgd]
            have h0 := hhsBInv idx hidx
            exact
              ⟨h0.1, fun h =>
                h0.2.1 (by rw [hjv1'] at h; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hij),
              fun h1 h2 => h0.2.2 (by rw [hjv1'] at h1; exact Nat.le_of_succ_le h1) h2⟩
        · -- fmpz_mpoly_add returned 0 (OOM): retire everything and return 0
          wp_unfold; fbranch _h0 hbad0
          · have hTmpSl := vieta_mpolyAt_to_slot (m := mB2)
              (by rw [hNvM, hNvJ1]; exact hBArith.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
              (by framecalc using hmB2 : (FmpzMpolyAt stB2 tmpPtr tmpP ⋆ _) mB2)
            obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena (by framecalc using hTmpSl :
              (CaCtxFullAt L ctx stB2 arB2 cs ⋆ _) mB2)
            obtain ⟨aS1, haS1, hES1, mS1⟩ := vieta_retire_slot (m := mB2)
              (p := hArr + BitVec.ofNat 64 (40 * jv.toNat)) hStepA.2.2.1
              (by framecalc using hSp)
            obtain ⟨aS2, haS2, hES2, hAbsFH⟩ := vieta_retire_opaque (m := mB2) (P := FH2 stB1)
              haS1 (by framecalc using mS1)
            have hC0 := hRe aS2 _ mB2 (by framecalc using hAbsFH)
            have hGsM := sep_mono
              (P := FmpzMpolyArrayAt stB1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
              (P' := FmpzMpolyArrayAt stB2 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
              (fun _ => FmpzMpolyArrayAt.monoC hStepA.2.1)
              (by framecalc using hC0 :
                (FmpzMpolyArrayAt stB1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆ _) mB2)
            exact hRetireL4 stB2 aS2 kv.toNat gsK [] usA mB2
              hStepA.1
              (PoolState.Extends.trans hstExtK (PoolState.Extends.trans hstExtB
                (PoolState.Extends.trans hStepM.2.1 hStepA.2.1)))
              haS2
              (ArenaState.Extends.trans harExtK (ArenaState.Extends.trans harExtB
                (ArenaState.Extends.trans hStepM.2.2.2
                  (ArenaState.Extends.trans hStepA.2.2.2 (ArenaState.Extends.trans hES1 hES2)))))
              hkvLe husALen (by dsimp only [FmpzMpolyArrayAt]; framecalc using hGsM)
          · exact absurd rfl hbad0
      · -- fmpz_mpoly_mul_term returned 0 (OOM)
        wp_unfold; fbranch _h0 hbad0
        · have hHRe1 := hReH1 stB1 (hsB[jv.toNat - 1]'hj1Lt) _ mB1
            (by have hM := sep_mono (P := FH1 stB) (P' := FH1 stB1)
                  (fun _ => hMonoH1 stB stB1 _ hStepM.2.1)
                    (by framecalc using hmB1 : (FH1 stB ⋆ _) mB1)
                framecalc using hM)
          rw [List.set_getElem_self] at hHRe1
          have hGsMono1 := sep_mono
            (P := FmpzMpolyArrayAt stB (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
            (P' := FmpzMpolyArrayAt stB1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
            (fun _ => FmpzMpolyArrayAt.monoC hStepM.2.1)
            (by framecalc using hHRe1 :
              (FmpzMpolyArrayAt stB (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆ _) mB1)
          exact hRetireL4 stB1 arB1 kv.toNat gsK hsB usA mB1 hStepM.1
            (PoolState.Extends.trans hstExtK (PoolState.Extends.trans hstExtB hStepM.2.1))
            hStepM.2.2.1
              (ArenaState.Extends.trans harExtK (ArenaState.Extends.trans harExtB hStepM.2.2.2))
            hkvLe husALen (by framecalc using hGsMono1)
        · exact absurd rfl hbad0
    · clear hBackB
      have hjvEq : jv.toNat = k' + 2 := by
        have h1 : (kv - 1 + 1 : BitVec 64) = kv := by rw [BitVec.sub_add_cancel]
        rw [h1] at hJGt
        have : ¬(jv.toNat ≤ kv.toNat) := by simpa [BitVec.ule_iff_le] using hJGt
        omega
      exact hAfter stB arB hsB mB hstB hstExtB harB harExtB hhsBLen
        (fun idx hidx => ⟨(hhsBInv idx hidx).1, fun hlt => (hhsBInv idx hidx).2.1 (by omega)⟩) hmB
  · intro _JB hJB; rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJB 1#64 mA ⟨stK, arK, hsK, hstK, PoolState.Extends.refl stK, harK,
      ArenaState.Extends.refl arK, Nat.le_refl 1, Nat.le_add_left 1 _, hhsLen, ?_, hmA⟩
    intro idx hidx
    refine ⟨(hhsInv idx hidx).1, fun hlt0 v => ?_,
      fun _ hle v => (hhsInv idx hidx).2 (by omega) v⟩
    have hidx0 : idx = 0 := Nat.lt_one_iff.mp hlt0
    subst hidx0
    rw [(hhsInv 0 (Nat.zero_le _)).2 (Nat.zero_le _) v]
    have h1 : completeHomogEval v n (n - kv.toNat) 0 = (1, 0) := by
      cases n - kv.toNat <;> simp [completeHomogEval]
    have h2 : completeHomogEval v n (n - k') 0 = (1, 0) := by
      cases n - k' <;> simp [completeHomogEval]
    rw [h1, h2]



theorem vieta_loop4c_wp {Γ : Env} {L : CaCtxLayout}
    {ctx fidxOut nBv eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp wOld kv : BitVec 64}
    {stL stB : PoolState} {arB : ArenaState} {cs : CaCtxState}
    {eXs qhsL : List (BitVec 64)} {qsL : FmpzPoly} {hsB gsK : List FmpzMpoly}
    {usA : List (BitVec 32)} {Rcp : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {E : XPost} {kExit : Expr Val Cont [i64]}
    (hMMulT : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hMAdd : Γ.Has "fmpz_mpoly_add" CaDeps.fmpzMpolyAddSpec)
    (hnLt : nBv.toNat < 2 ^ 24) (hstB : stB.Wf) (hstLtoB : stL.Extends stB) (harB : arB.Wf)
    (hkvPos : 0 < kv.toNat) (hkvLe : kv.toNat ≤ nBv.toNat)
    (hqhsLen : qhsL.length = nBv.toNat + 1) (hhsBLen : hsB.length = nBv.toNat + 1)
    (hAddrGk : gens + (kv - 1) * 40 = gens + BitVec.ofNat 64 (40 * (kv.toNat - 1)))
    (hqInv0 : ∀ k, k ≤ nBv.toNat → BigInt.Denotes stL (qhsL.getD k 0#64) (qsL.getD k 0))
    (hhsBInv : ∀ idx, idx ≤ nBv.toNat → (hsB.getD idx ⟨nBv.toNat, []⟩).nvars = nBv.toNat ∧
      (idx < kv.toNat - 1 + 2 → ∀ v, evalMpolyC (hsB.getD idx ⟨nBv.toNat, []⟩) v =
        completeHomogEval v nBv.toNat (nBv.toNat - (kv.toNat - 1)) idx))
    (hOomAdd : ∀ (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      st'.Wf → stB.Extends st' → ar'.Wf → arB.Extends ar' →
      (CaCtxFullAt L ctx st' ar' cs ⋆ array64 eidxs eXs ⋆
       region gens (40 * (kv.toNat - 1)) ⋆
         FmpzMpolySlot (gens + BitVec.ofNat 64 (40 * (kv.toNat - 1))) ⋆
       FmpzMpolyArrayAt st' (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆
       array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt st' hArr hsB ⋆ FmpzMpolySlot tmpPtr ⋆
       array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) m' → Q (0#64, ()) m')
    (hOomMul : ∀ (st' : PoolState) (ar' : ArenaState) (gCur : FmpzMpoly) (m' : Mem 64),
      st'.Wf → stB.Extends st' → ar'.Wf → arB.Extends ar' →
      (CaCtxFullAt L ctx st' ar' cs ⋆ array64 eidxs eXs ⋆
       region gens (40 * (kv.toNat - 1)) ⋆
       FmpzMpolyArrayAt st' (gens + BitVec.ofNat 64 (40 * (kv.toNat - 1))) (gCur :: gsK) ⋆
       array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt st' hArr hsB ⋆ FmpzMpolySlot tmpPtr ⋆
       array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) m' → Q (0#64, ()) m')
    (hm0 : (CaCtxFullAt L ctx stB arB cs ⋆ array64 eidxs eXs ⋆
      region gens (40 * (kv.toNat - 1)) ⋆
      FmpzMpolyAt stB (gens + BitVec.ofNat 64 (40 * (kv.toNat - 1))) ⟨nBv.toNat, []⟩ ⋆
      FmpzMpolyArrayAt stB (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆
      array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stB hArr hsB ⋆ FmpzMpolySlot tmpPtr ⋆
      array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
      cell64 fidxOut wOld ⋆ Rcp) m0)
    (hAfter : ∀ (stC : PoolState) (arC : ArenaState) (gCur : FmpzMpoly) (mC : Mem 64),
      stC.Wf → stB.Extends stC → arC.Wf → arB.Extends arC → gCur.nvars = nBv.toNat →
      (∀ v, evalMpolyC gCur v =
        cSum (fun j => CComplex.ofRat (qsL.getD (nBv.toNat - kv.toNat + j) 0 : Rat) *
          completeHomogEval v nBv.toNat (nBv.toNat - (kv.toNat - 1)) j) (kv.toNat - 1 + 2)) →
      (CaCtxFullAt L ctx stC arC cs ⋆ array64 eidxs eXs ⋆
       region gens (40 * (kv.toNat - 1)) ⋆
       FmpzMpolyAt stC (gens + BitVec.ofNat 64 (40 * (kv.toNat - 1))) gCur ⋆
       FmpzMpolyArrayAt stC (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆
       array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stC hArr hsB ⋆ FmpzMpolySlot tmpPtr ⋆
       array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) mC → wp Γ Q E kExit mC) :
    wp Γ Q E
      (Expr.group (fun Js3 => Blocks.cons (fun (jvC : Tup Val [i64]) =>
        Expr.let_ { code := OpCode.add i64, args := (Arg.var (kv - 1), Arg.imm 1, ()) } fun lim =>
        Expr.let_ { code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                    args := (Arg.var jvC.1, Arg.var lim.1, ()) } fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.let_ { code := OpCode.add i64, args := (Arg.var (kv - 1), Arg.imm 1, ()) } fun k1 =>
           Expr.let_ { code := OpCode.sub i64, args := (Arg.var nBv, Arg.var k1.1, ()) } fun d1 =>
           Expr.let_ { code := OpCode.add i64, args := (Arg.var d1.1, Arg.var jvC.1, ()) } fun qi =>
           Expr.let_ { code := OpCode.mul i64, args := (Arg.var qi.1, Arg.imm 8, ()) } fun oq =>
           Expr.let_
             { code := OpCode.add i64, args := (Arg.var qCoeffs, Arg.var oq.1, ()) } fun aq =>
           Expr.load i64 (Arg.var aq.1) fun qc =>
           Expr.group (fun _Js => Blocks.cons (fun (_ : Tup Val []) =>
             Expr.let_ { code := OpCode.add i64, args := (Arg.var jvC.1, Arg.imm 1, ()) } fun nxt =>
             Expr.jump Js3.1 (Arg.var nxt.1, ())) Blocks.nil)
             (fun Js =>
               Expr.let_ { code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                           args := (Arg.var qc, Arg.imm 1, ()) } fun cNz =>
               Expr.jnz (Arg.var cNz.1)
                 (Expr.load i64 (Arg.var ctx) fun pCtx =>
                  Expr.let_
                    { code := OpCode.mul i64, args := (Arg.var jvC.1, Arg.imm 40, ()) } fun oh =>
                  Expr.let_
                    { code := OpCode.add i64, args := (Arg.var hArr, Arg.var oh.1, ()) } fun ah =>
                  Expr.call "fmpz_mpoly_mul_term" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                    (Arg.var pCtx, Arg.var tmpPtr, Arg.var ah.1, Arg.var qc, Arg.var zeroExp, ())
                      fun rcM =>
                  Expr.let_ { code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                              args := (Arg.var rcM.1, Arg.imm 0, ()) } fun cM =>
                  Expr.jnz (Arg.var cM.1) (Expr.ret (Arg.imm (t := i64) 0, ()))
                    (Expr.load i64 (Arg.var ctx) fun pCtx2 =>
                     Expr.let_
                       { code := OpCode.mul i64, args := (Arg.var (kv - 1), Arg.imm 40, ()) }
                         fun og1 =>
                     Expr.let_
                       { code := OpCode.add i64, args := (Arg.var gens, Arg.var og1.1, ()) }
                         fun ag1 =>
                     Expr.let_
                       { code := OpCode.mul i64, args := (Arg.var (kv - 1), Arg.imm 40, ()) }
                         fun og2 =>
                     Expr.let_
                       { code := OpCode.add i64, args := (Arg.var gens, Arg.var og2.1, ()) }
                         fun ag2 =>
                     Expr.call "fmpz_mpoly_add" (as := [i64, i64, i64, i64]) (bs := [i64])
                       (Arg.var pCtx2, Arg.var ag1.1, Arg.var ag2.1, Arg.var tmpPtr, ()) fun rcA =>
                     Expr.let_ { code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                 args := (Arg.var rcA.1, Arg.imm 0, ()) } fun cA =>
                     Expr.jnz (Arg.var cA.1) (Expr.ret (Arg.imm (t := i64) 0, ()))
                       (Expr.jump Js.1 ())))
                 (Expr.jump Js.1 ())))
          kExit) Blocks.nil)
        (fun Js3 => Expr.jump Js3.1 (Arg.imm 0, ()))) m0 := by
  let n : Nat := nBv.toNat
  let k' : Nat := kv.toNat - 1
  have hjvEq : k' + 2 = k' + 2 := rfl
  refine wp_loop_vars1 (t1 := i64) (Inv := fun jvC mC =>
    ∃ (stC : PoolState) (arC : ArenaState) (gCur : FmpzMpoly),
      stC.Wf ∧ stB.Extends stC ∧ arC.Wf ∧ arB.Extends arC ∧
      jvC.toNat ≤ k' + 2 ∧ gCur.nvars = n ∧
      (∀ v, evalMpolyC gCur v =
        cSum (fun j => CComplex.ofRat (qsL.getD (n - (k' + 1) + j) 0 : Rat) *
          completeHomogEval v n (n - k') j) jvC.toNat) ∧
      (CaCtxFullAt L ctx stC arC cs ⋆ array64 eidxs eXs ⋆
       region gens (40 * k') ⋆
       FmpzMpolyAt stC (gens + BitVec.ofNat 64 (40 * k')) gCur ⋆
       FmpzMpolyArrayAt stC (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆
       array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stC hArr hsB ⋆ FmpzMpolySlot tmpPtr ⋆
       array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp) mC)
    (μ := fun jvC => k' + 2 - jvC.toNat) ?_ ?_
  · intro _JC jvC mC hBackC ⟨stC, arC, gCur, hstC, hstExtC, harC, harExtC,
      hjvCLe, hgNv, hgEv, hmC⟩
    wp_unfold; fbranch hCLe hCGt
    · have hjvCLeK : jvC.toNat ≤ k' + 1 := by
        clear hBackC
        have h1 : (kv - 1 + 1 : BitVec 64) = kv := by rw [BitVec.sub_add_cancel]
        rw [h1] at hCLe
        have : jvC.toNat ≤ kv.toNat := by simpa [BitVec.ule_iff_le] using hCLe
        omega
      let qIdx : Nat := n - (k' + 1) + jvC.toNat
      have hCArith := vieta_loop4c_arith n kv.toNat qhsL.length hsB.length (k' + 2) jvC.toNat
        hnLt hkvPos hkvLe hqhsLen hhsBLen rfl hjvCLeK
      dsimp only at hCArith
      have hqIdxEq : (nBv - (kv - 1 + 1) + jvC) * 8 = BitVec.ofNat 64 (8 * qIdx) := by
        have h1 : (kv - 1 + 1 : BitVec 64) = kv := by rw [BitVec.sub_add_cancel]
        rw [h1]
        have hsub : (nBv - kv).toNat = n - kv.toNat := vieta_bv_sub_toNat nBv kv hkvLe
        have hadd : (nBv - kv + jvC).toNat = qIdx := by
          rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt hCArith.2.2.1]
          exact hCArith.2.2.2.2.2.2.2.2.2.2.2.2
        rw [← hadd]
        exact vieta_mul_bv (nBv - kv + jvC) 8 (by decide) (by rw [hadd]; exact hCArith.2.2.2.1)
      have hQcLd : loadVal mC i64 (qCoeffs + (nBv - (kv - 1 + 1) + jvC) * 8) =
          some (qhsL.getD qIdx 0#64) := by
        rw [hqIdxEq]
        have hld := loadVal_array64 (m := mC) hCArith.1
          (by framecalc using hmC : (array64 qCoeffs qhsL ⋆ _) mC)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCArith.1]; exact hld
      refine ⟨qhsL.getD qIdx 0#64, hQcLd, ?_⟩
      have hQcDen : BigInt.Denotes stC (qhsL.getD qIdx 0#64) (qsL.getD qIdx 0) :=
        BigInt.Denotes.mono (PoolState.Extends.trans hstLtoB hstExtC) (hqInv0 qIdx hCArith.2.1)
      have hjvC1 : (jvC + 1#64).toNat = jvC.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt hCArith.2.2.2.2.2.2.2.1]
      refine wp_join_state0 (Inv := fun () mOut => _JC (jvC + 1, ()) mOut)
        (fun _ () mOut h => by wp_unfold; exact h) (fun J0 hJ0 => ?_)
      wp_unfold; fbranch hQcNz hQcZero
      · have hPolyLdC : loadVal mC i64 ctx = some L.polyPtr :=
          vieta_ctx_load_poly (by framecalc using hmC : (CaCtxFullAt L ctx stC arC cs ⋆ _) mC)
        refine ⟨L.polyPtr, hPolyLdC, ?_⟩
        have hjCLt : jvC.toNat < hsB.length := hCArith.2.2.2.2.1
        obtain ⟨FHC, hSpHC, hMonoHC, hReHC⟩ := vieta_mpolyArray_split_idx hjCLt
          (by framecalc using hmC : (FmpzMpolyArrayAt stC hArr hsB ⋆ _) mC)
        have hAddrJC : hArr + jvC * 40 = hArr + BitVec.ofNat 64 (40 * jvC.toNat) := by
          rw [show (40 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
              vieta_mul_bv jvC 40 (by decide) hCArith.2.2.2.2.2.2.1]
        refine wp_call_spec hMMulT ?_; dsimp only [vals, Arg.val]; rw [hAddrJC]
        have hNvJC : (hsB[jvC.toNat]'hjCLt).nvars = n := by
          have h0 := (hhsBInv jvC.toNat hCArith.2.2.2.2.2.1).1
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjCLt] using h0
        apply vieta_mpoly_mul_term_step (A := hsB[jvC.toNat]'hjCLt) (zc := qsL.getD qIdx 0)
          (es := List.replicate n 0#32) hstC harC hQcDen (by simp [hNvJC])
            (by framecalc using hSpHC)
        intro rcMC stC1 arC1 tmpPC mC1 hRcMC hStepMC
        refine ⟨fun h1MC hNvMC hEvMC hmC1 => ?_, fun h0MC hmC1 => ?_⟩
        · have hHReC := hReHC stC1 (hsB[jvC.toNat]'hjCLt) _ mC1
            (by have hM := sep_mono (P := FHC stC) (P' := FHC stC1)
                  (fun _ => hMonoHC stC stC1 _ hStepMC.2.1)
                    (by framecalc using hmC1 : (FHC stC ⋆ _) mC1)
                framecalc using hM)
          rw [List.set_getElem_self] at hHReC
          have hM1 := sep_mono (P := FmpzMpolyAt stC (gens + BitVec.ofNat 64 (40 * k')) gCur)
            (P' := FmpzMpolyAt stC1 (gens + BitVec.ofNat 64 (40 * k')) gCur)
            (fun _ => FmpzMpolyAt.mono hStepMC.2.1)
            (by framecalc using hHReC :
              (FmpzMpolyAt stC (gens + BitVec.ofNat 64 (40 * k')) gCur ⋆ _) mC1)
          have hM2 := sep_mono
            (P := FmpzMpolyArrayAt stC (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
            (P' := FmpzMpolyArrayAt stC1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
            (fun _ => FmpzMpolyArrayAt.monoC hStepMC.2.1)
            (by framecalc using hM1 :
              (FmpzMpolyArrayAt stC (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆ _) mC1)
          wp_unfold; fbranch hBadMC _hOkMC; · exact absurd hBadMC vieta_one_ne_zero
          have hPolyLdC1 : loadVal mC1 i64 ctx = some L.polyPtr :=
            vieta_ctx_load_poly (by framecalc using hM2 : (CaCtxFullAt L ctx stC1 arC1 cs ⋆ _) mC1)
          refine ⟨L.polyPtr, hPolyLdC1, ?_⟩
          refine wp_call_spec hMAdd ?_; dsimp only [vals, Arg.val]; rw [hAddrGk]
          apply vieta_mpoly_add_inplace_step (A := gCur) (B := tmpPC)
            hStepMC.1 hStepMC.2.2.1 (by rw [hgNv]; omega) (by rw [hgNv, hNvMC, hNvJC])
            (by framecalc using hM2)
          intro rcAC stC2 arC2 gNew mC2 hRcAC hStepAC
          refine ⟨fun h1AC hNvAC hEvAC hmC2 => ?_, fun h0AC hmC2 => ?_⟩
          · have hA1 := sep_mono (P := FmpzMpolyArrayAt stC1 hArr hsB)
              (P' := FmpzMpolyArrayAt stC2 hArr hsB)
              (fun _ => FmpzMpolyArrayAt.monoC hStepAC.2.1)
              (by framecalc using hmC2 : (FmpzMpolyArrayAt stC1 hArr hsB ⋆ _) mC2)
            have hA2 := sep_mono
              (P := FmpzMpolyArrayAt stC1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
              (P' := FmpzMpolyArrayAt stC2 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
              (fun _ => FmpzMpolyArrayAt.monoC hStepAC.2.1)
              (by framecalc using hA1 :
                (FmpzMpolyArrayAt stC1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆ _) mC2)
            have hTmpSlC := vieta_mpolyAt_to_slot (m := mC2)
              (by rw [hNvMC, hNvJC]; exact hCArith.2.2.2.2.2.2.2.2.2.2.2.1)
              (by framecalc using hA2 : (FmpzMpolyAt stC2 tmpPtr tmpPC ⋆ _) mC2)
            wp_unfold; fbranch hBadAC _hOkAC; · exact absurd hBadAC vieta_one_ne_zero
            refine hJ0 () mC2 (hBackC (jvC + 1#64) mC2
              (by
                rw [hjvC1]
                exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hjvCLeK) (Nat.lt_succ_self _))
              ⟨stC2, arC2, gNew, hStepAC.1,
               PoolState.Extends.trans hstExtC (PoolState.Extends.trans hStepMC.2.1 hStepAC.2.1),
               hStepAC.2.2.1,
               ArenaState.Extends.trans harExtC
                 (ArenaState.Extends.trans hStepMC.2.2.2 hStepAC.2.2.2),
               by rw [hjvC1]; exact hCArith.2.2.2.2.2.2.2.2.1,
               by rw [hNvAC, hgNv], ?_, by framecalc using hTmpSlC⟩)
            intro v
            rw [hjvC1]; simp only [cSum]; rw [← hgEv v, hEvAC v, hEvMC v]
            have hZ0 : (List.replicate n (0#32 : BitVec 32)).map BitVec.toNat =
                List.replicate n 0 := by simp
            rw [hZ0, vieta_evalMonomial_zero]
            have hHj : evalMpolyC (hsB[jvC.toNat]'hjCLt) v =
                completeHomogEval v n (n - k') jvC.toNat := by
              have h0 := (hhsBInv jvC.toNat hCArith.2.2.2.2.2.1).2 hCArith.2.2.2.2.2.2.2.2.2.1 v
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjCLt] using h0
            rw [hHj]
            exact vieta_c_add_mul_one (evalMpolyC gCur v)
              (completeHomogEval v n (n - k') jvC.toNat)
              (CComplex.ofRat (qsL.getD qIdx 0 : Rat))
          · wp_unfold; fbranch _h0 hbad0
            · have hA1 := sep_mono (P := FmpzMpolyArrayAt stC1 hArr hsB)
                (P' := FmpzMpolyArrayAt stC2 hArr hsB)
                (fun _ => FmpzMpolyArrayAt.monoC hStepAC.2.1)
                (by framecalc using hmC2 : (FmpzMpolyArrayAt stC1 hArr hsB ⋆ _) mC2)
              have hA2 := sep_mono
                (P := FmpzMpolyArrayAt stC1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
                (P' := FmpzMpolyArrayAt stC2 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
                (fun _ => FmpzMpolyArrayAt.monoC hStepAC.2.1)
                (by framecalc using hA1 :
                  (FmpzMpolyArrayAt stC1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆ _) mC2)
              have hTmpSlC := vieta_mpolyAt_to_slot (m := mC2)
                (by rw [hNvMC, hNvJC]; exact hCArith.2.2.2.2.2.2.2.2.2.2.2.1)
                (by framecalc using hA2 : (FmpzMpolyAt stC2 tmpPtr tmpPC ⋆ _) mC2)
              exact hOomAdd stC2 arC2 mC2 hStepAC.1
                (PoolState.Extends.trans hstExtC (PoolState.Extends.trans hStepMC.2.1 hStepAC.2.1))
                hStepAC.2.2.1
                (ArenaState.Extends.trans harExtC
                  (ArenaState.Extends.trans hStepMC.2.2.2 hStepAC.2.2.2))
                (by framecalc using hTmpSlC)
            · exact absurd rfl hbad0
        · wp_unfold; fbranch _h0 hbad0
          · have hHReC := hReHC stC1 (hsB[jvC.toNat]'hjCLt) _ mC1
              (by have hM := sep_mono (P := FHC stC) (P' := FHC stC1)
                    (fun _ => hMonoHC stC stC1 _ hStepMC.2.1)
                      (by framecalc using hmC1 : (FHC stC ⋆ _) mC1)
                  framecalc using hM)
            rw [List.set_getElem_self] at hHReC
            have hM1 := sep_mono (P := FmpzMpolyAt stC (gens + BitVec.ofNat 64 (40 * k')) gCur)
              (P' := FmpzMpolyAt stC1 (gens + BitVec.ofNat 64 (40 * k')) gCur)
              (fun _ => FmpzMpolyAt.mono hStepMC.2.1)
              (by framecalc using hHReC :
                (FmpzMpolyAt stC (gens + BitVec.ofNat 64 (40 * k')) gCur ⋆ _) mC1)
            have hM2 := sep_mono
              (P := FmpzMpolyArrayAt stC (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
              (P' := FmpzMpolyArrayAt stC1 (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK)
              (fun _ => FmpzMpolyArrayAt.monoC hStepMC.2.1)
              (by framecalc using hM1 :
                (FmpzMpolyArrayAt stC (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆ _) mC1)
            have hAddrStep : gens + BitVec.ofNat 64 (40 * k') + 40#64 =
                gens + BitVec.ofNat 64 (40 * kv.toNat) := by
              rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
                  ← BitVec.ofNat_add, vieta_mul40_step kv.toNat hkvPos]
            exact hOomMul stC1 arC1 gCur mC1 hStepMC.1 (PoolState.Extends.trans hstExtC hStepMC.2.1)
              hStepMC.2.2.1 (ArenaState.Extends.trans harExtC hStepMC.2.2.2)
              (by dsimp only [FmpzMpolyArrayAt]; rw [hAddrStep]; framecalc using hM2)
          · exact absurd rfl hbad0
      · have hqZero : qsL.getD qIdx 0 = 0 := (BigInt.Denotes.eq_one_iff hQcDen).mp hQcZero
        refine hJ0 () mC (hBackC (jvC + 1#64) mC
          (by
            rw [hjvC1]
            exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hjvCLeK) (Nat.lt_succ_self _))
          ⟨stC, arC, gCur, hstC, hstExtC, harC, harExtC,
           by rw [hjvC1]; exact hCArith.2.2.2.2.2.2.2.2.1, hgNv, ?_, hmC⟩)
        intro v
        rw [hjvC1]; simp only [cSum]; rw [← hgEv v, hqZero]
        exact vieta_c_add_zero_mul (evalMpolyC gCur v) (completeHomogEval v n (n - k') jvC.toNat)
    · clear hBackC
      have hjvCEq : jvC.toNat = k' + 2 := by
        have h1 : (kv - 1 + 1 : BitVec 64) = kv := by rw [BitVec.sub_add_cancel]
        rw [h1] at hCGt
        have hnot : ¬(jvC.toNat ≤ kv.toNat) := by simpa [BitVec.ule_iff_le] using hCGt
        exact vieta_eq_k2 kv.toNat jvC.toNat hkvPos hjvCLe hnot
      exact hAfter stC arC gCur mC hstC hstExtC harC harExtC hgNv
        (fun v => by
          have h := hgEv v; rw [hjvCEq] at h
          have hk1 : k' + 1 = kv.toNat := by omega
          simpa [hk1] using h) hmC
  · intro _JC hJC; rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJC 0#64 m0 ⟨stB, arB, ⟨n, []⟩, hstB, PoolState.Extends.refl stB, harB,
      ArenaState.Extends.refl arB, Nat.zero_le _, rfl, fun _ => rfl, hm0⟩


end

end LeanQbe.T.Examples.Flint.Proofs
