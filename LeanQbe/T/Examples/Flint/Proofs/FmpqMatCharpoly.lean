/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatPolyKit
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatDet
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatCharpolyBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Exact Faddeev-LeVerrier Characteristic Polynomial WP Proof (`Flint/Proofs/FmpqMatCharpoly.lean`)

`Γ`-parametric FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for
`fmpq_mat_charpoly` (`fmpqMatCharpolySpec`): computes `charpoly M` (`= det(xI - M)` by
`MatrixCharpolyMath.charpoly_isCharpoly`) via branch-free Faddeev-LeVerrier over `BigRat`, clears
denominators by exact LCM, canonicalizes via `fmpq_mat_poly_canonicalise`, and releases all `7`
scratch arena regions back to `saved_top`.
-/

set_option autoImplicit false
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
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

open FmpqMatCharpolyBase hiding wp_ld wp_st wp_st_imm wp_ret_store_off

public section

/-! ## 6. Modular Scaling + `canonicalise` + Release Tail WP Helper -/

private noncomputable abbrev charpolyScaleTailExpr
    (pool arena savedTop cp cArr : BitVec 64) (n : Nat)
    (lcmD : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p_58 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ule i64 Ty.bool rfl)
      (Arg.var p_58.fst, Arg.var (BitVec.ofNat 64 n), ())) fun p_59 =>
    Expr.jnz (Arg.var p_59.fst)
      (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_58.fst, Arg.imm 16, ())) fun p_60 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cArr, Arg.var p_60.fst, ())) fun p_61 =>
      Expr.load i64 (Arg.var p_61.fst) fun ld =>
      Expr.group (sig := [[]]) (fun _Js_1 => Blocks.cons (fun _ =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_58.fst, Arg.imm 1, ())) fun p =>
        Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var ld, Arg.imm 1, ())) fun p_62 =>
      Expr.jnz (Arg.var p_62.fst)
        (Expr.load i64 (Arg.var cp) fun ld_c =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_58.fst, Arg.imm 8, ())) fun p =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_c, Arg.var p.fst, ())) fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.jump Js_1.fst ()))
        (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_58.fst, Arg.imm 16, ())) fun p_63 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cArr, Arg.var p_63.fst, ())) fun p_64 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_64.fst, Arg.imm 8, ())) fun p_65 =>
        Expr.load i64 (Arg.var p_65.fst) fun ld_7 =>
        Expr.group (sig := [[i64]]) (fun _Js_2 => Blocks.cons (fun p_66 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_66.fst, Arg.imm 0, ())) fun p_67 =>
          Expr.jnz (Arg.var p_67.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
             Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
               (Expr.ret (Arg.imm 0, ())))
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
              (Arg.var pool, Arg.var ld, Arg.var p_66.fst, ()) fun p_68 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p_68.fst, Arg.imm 0, ())) fun p_69 =>
            Expr.jnz (Arg.var p_69.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
               Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
                 (Expr.ret (Arg.imm 0, ())))
              (Expr.load i64 (Arg.var cp) fun ld_c =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_58.fst, Arg.imm 8, ())) fun p =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_c, Arg.var p.fst, ())) fun p =>
              Expr.store (t := i64) (Arg.var p_68.fst) (Arg.var p.fst)
                (Expr.jump Js_1.fst ())))) Blocks.nil) fun Js_2 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var ld_7, Arg.var lcmD, ())) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js_2.fst (Arg.imm 3, ()))
          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
            (Arg.var pool, Arg.var lcmD, Arg.var ld_7, Arg.imm 0, ()) fun p =>
          Expr.jump Js_2.fst (Arg.var p.fst, ()))))
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cp, Arg.imm 8, ())) fun p_60 =>
      Expr.store (t := i64) (Arg.var lcmD) (Arg.var p_60.fst)
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (BitVec.ofNat 64 n), Arg.imm 1, ())) fun p_61 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cp, Arg.imm 16, ())) fun p_62 =>
        Expr.store (t := i64) (Arg.var p_61.fst) (Arg.var p_62.fst)
          (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_mat_poly_canonicalise"
            (Arg.var pool, Arg.var cp, ()) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p_63 =>
          Expr.store (t := i64) (Arg.var savedTop) (Arg.var p_63.fst)
            (Expr.ret (Arg.var p.fst, ())))))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())

private theorem fmpq_mat_charpoly_scale_tail_wp {Γ : Env}
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    {pool arena savedTop cp cArr lcmD : BitVec 64}
    {st : PoolState} {n d oldLen : Nat} {oldHd : BitVec 64}
    {ws : List (BitVec 64)} {cs : List Rat}
    {dCp1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hnLe : n ≤ 0x00FFFFFF) (hcsLen : cs.length = n + 1)
    (hdPos : 0 < d) (hdlcm : BigInt.Denotes st lcmD (d : Int))
    (hdvd : ∀ j, j < n + 1 → (cs.getD j 0).den ∣ d)
    (hAllocGe : n + 1 ≤ ws.length)
    (hOom : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (BiPool.At pool stF ⋆ WithDom (FmpqPolySlotCap cp ws.length) dCp1 ⋆
       BigRatSlotsAt cArr (n + 1) ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF)
    (hFin : ∀ (ok : BitVec 64) (stF : PoolState) (mF : Mem 64),
      (ok = 0#64 ∨ ok = 1#64) → stF.Wf → st.Extends stF →
      (ok = 1#64 →
        (BiPool.At pool stF ⋆ WithDom (FmpqPolyAtCap stF cp (qPolyNormalise cs) ws.length) dCp1 ⋆
         BigRatSlotsAt cArr (n + 1) ⋆ R) mF →
        wp Γ Q X
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
           Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
             (Expr.ret (Arg.var 1#64, ()))) mF) ∧
      (ok = 0#64 →
        (BiPool.At pool stF ⋆ WithDom (FmpqPolySlotCap cp ws.length) dCp1 ⋆
         BigRatSlotsAt cArr (n + 1) ⋆ R) mF →
        wp Γ Q X
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
           Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
             (Expr.ret (Arg.var 0#64, ()))) mF))
    (hm0 : (BiPool.At pool st ⋆ WithDom (FmpqPolyBufAt cp oldLen oldHd ws) dCp1 ⋆
      BigRatArrayAt st cArr cs ⋆ R) m0) :
    wp Γ Q X (charpolyScaleTailExpr pool arena savedTop cp cArr n lcmD) m0 := by
  obtain ⟨cPtr, holdLe, hwsLt, hDCp, hmBuf⟩ := fm_fmpqPolyBufAt_withDom_unpack
    (fperm% hm0 : (WithDom (FmpqPolyBufAt cp oldLen oldHd ws) dCp1 ⋆ _) m0)
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPackOom : ∀ (stF : PoolState) (mF : Mem 64) (wsF : List (BitVec 64)),
      stF.Wf → st.Extends stF → wsF.length = ws.length →
      (BiPool.At pool stF ⋆ cell64 cp cPtr ⋆ cell64 (cp + 8#64) oldHd ⋆
       cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆
       cell64 (cp + 24#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr wsF ⋆
       BigRatArrayAt stF cArr cs ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF := by
    intro stF mF wsF hwfF hExtF hlenF hmF
    have h1 := fm_fmpqPolySlotCap_withDom_pack (p := cp) (cPtr := cPtr) (hd := oldHd)
      (n := oldLen) (alloc := ws.length) (ws := wsF) (D := dCp1) (m := mF)
      holdLe hlenF hwsLt hDCp (fperm% hmF)
    have h2 := bigRatArrayAt_to_slotsAt_sep (fperm% h1 : (BigRatArrayAt stF cArr cs ⋆ _) mF)
    rw [hcsLen] at h2
    exact hOom stF mF hwfF hExtF (fperm% h2)
  fwhile_vars (μ := fun i => n + 1 - i.toNat)
    (inv := fun i mi =>
      ∃ (stI : PoolState) (hs : List (BitVec 64)) (zs : List Int),
        stI.Wf ∧ st.Extends stI ∧ i.toNat ≤ n + 1 ∧
        hs.length = i.toNat ∧ zs.length = i.toNat ∧ BigIntListDenotes stI hs zs ∧
        (∀ j, j < i.toNat → ((zs.getD j 0 : Rat) / (d : Rat)) = cs.getD j 0) ∧
        (BiPool.At pool stI ⋆ cell64 cp cPtr ⋆ cell64 (cp + 8#64) oldHd ⋆
         cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆
         cell64 (cp + 24#64) (BitVec.ofNat 64 ws.length) ⋆
         array64 cPtr (hs ++ ws.drop i.toNat) ⋆ BigRatArrayAt stI cArr cs ⋆ R) mi)
  · rintro ⟨stI, hs, zs, hwfI, hExtI, hile, hhsLen, hzsLen, hdenI, hratI, hmi⟩
    fbranch hiLeN hiGtN
    · rw [hnNat] at hiLeN
      have hiLen : i.toNat < cs.length := by omega
      have hwsLenCur : (hs ++ ws.drop i.toNat).length = ws.length := by simp [hhsLen]; omega
      have hiWsLt : i.toNat < (hs ++ ws.drop i.toNat).length := by omega
      have hFoc := bigRatArrayAt_focus (i := i.toNat) hiLen
        (fperm% hmi : (BigRatArrayAt stI cArr cs ⋆ _) mi)
      obtain ⟨ni, di, hdni, hddi, hmCD⟩ := bigRat_atRat_unpack hFoc
      have hldNi : loadVal mi i64 (cArr + i * (16 : BitVec 64)) = some ni := by
        change loadVal mi i64 (cArr + i * 16#64) = some ni
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCD)
      let qi := cs[i.toNat]'hiLen
      have hqiGet : cs.getD i.toNat 0 = qi := list_getD_lt hiLen
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hSetApp : ∀ v : BitVec 64,
          (hs ++ ws.drop i.toNat).set i.toNat v = (hs ++ [v]) ++ ws.drop (i.toNat + 1) := by
        intro v
        apply List.ext_getElem (by simp [hhsLen]; omega)
        intro idx h1 h2
        by_cases hlt : idx < i.toNat
        · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by simp [hhsLen]; omega), List.getElem_append_left (by omega)]
        · by_cases heq : idx = i.toNat
          · subst heq
            rw [List.getElem_set_self, List.getElem_append_left (by simp [hhsLen]),
              List.getElem_append_right (by omega)]
            simp [hhsLen]
          · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega),
              List.getElem_append_right (by simp [hhsLen]; omega),
              List.getElem_drop, List.getElem_drop]
            congr 1; simp [hhsLen]; omega
      fsteps_straight; refine wp_ld hldNi ?_; fsteps_straight
      refine wp_join_state0 (α := Unit) (fun _ mN =>
        ∃ (stN : PoolState) (hV : BitVec 64) (zV : Int),
          stN.Wf ∧ st.Extends stN ∧ stI.Extends stN ∧ BigInt.Denotes stN hV zV ∧
          ((zV : Rat) / (d : Rat)) = qi ∧
          (BiPool.At pool stN ⋆ cell64 cp cPtr ⋆ cell64 (cp + 8#64) oldHd ⋆
           cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆
           cell64 (cp + 24#64) (BitVec.ofNat 64 ws.length) ⋆
           array64 cPtr ((hs ++ [hV]) ++ ws.drop (i.toNat + 1)) ⋆
           BigRatArrayAt stN cArr cs ⋆ R) mN)
        (fun _ _ mN ⟨stN, hV, zV, hwfN, hExt0N, hExtIN, hdhV, hratV, hmN⟩ => by
          fsteps_straight
          refine hBack (i + 1#64) mN (by omega)
            ⟨stN, hs ++ [hV], zs ++ [zV], hwfN, hExt0N, by omega, by simp [hi1, hhsLen],
             by simp [hi1, hzsLen],
             BigIntListDenotes.append (BigIntListDenotes.mono hExtIN hdenI) ⟨hdhV, trivial⟩,
             fun j hj => ?_, by rw [hi1]; exact hmN⟩
          rw [hi1] at hj
          by_cases hji : j = i.toNat
          · subst hji; rw [hqiGet]
            have hget : (zs ++ [zV]).getD i.toNat 0 = zV := by
              rw [list_getD_lt (by simp [hzsLen]), List.getElem_append_right (by omega)]
              simp [hzsLen]
            rw [hget]; exact hratV
          · have hget : (zs ++ [zV]).getD j 0 = zs.getD j 0 := by
              rw [list_getD_lt (by simp [hzsLen]; omega), list_getD_lt (by omega),
                List.getElem_append_left (by omega)]
            rw [hget]; exact hratI j (by omega))
        (fun Jnext hJnext => ?_)
      fbranch hni0 hniNz
      · have hqi0 : qi = 0 := (bigRat_ofRat_num_eq_zero_iff qi).mp
          ((BigInt.Denotes.eq_one_iff hdni).mp hni0)
        have hldCp : loadVal mi i64 cp = some cPtr := loadVal_cell64 (fperm% hmi)
        obtain ⟨hokSt, hmSt⟩ := fm_array64_store_idx (v := 1#64) hiWsLt
          (fperm% hmi : (array64 cPtr (hs ++ ws.drop i.toNat) ⋆ _) mi)
        rw [hSetApp 1#64] at hmSt
        fsteps_straight; refine wp_ld hldCp ?_; fsteps_straight
        refine wp_st_imm hokSt ?_; fsteps_straight
        exact hJnext () _ ⟨stI, 1#64, 0, hwfI, hExtI, PoolState.Extends.refl stI,
          BigInt.Denotes.zero stI, by rw [hqi0]; grind, fperm% hmSt⟩
      · have hldDi : loadVal mi i64 (cArr + i * (16 : BitVec 64) + 8#64) = some di := by
          change loadVal mi i64 (cArr + i * 16#64 + 8#64) = some di
          rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCD)
        have hdiDvd : qi.den ∣ d := by rw [← hqiGet]; exact hdvd i.toNat (by omega)
        have hdlcmI := BigInt.Denotes.mono hExtI hdlcm
        fsteps_straight; refine wp_ld hldDi ?_; fsteps_straight
        fjoin_vars (inv := fun sc mS =>
          ∃ stS : PoolState, stS.Wf ∧ st.Extends stS ∧ stI.Extends stS ∧
          (sc = 0#64 ∨ BigInt.Denotes stS sc ((d / qi.den : Nat) : Int)) ∧
          (BiPool.At pool stS ⋆ cell64 cp cPtr ⋆ cell64 (cp + 8#64) oldHd ⋆
           cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆
           cell64 (cp + 24#64) (BitVec.ofNat 64 ws.length) ⋆
           array64 cPtr (hs ++ ws.drop i.toNat) ⋆ BigRatArrayAt stS cArr cs ⋆ R) mS)
        · rintro ⟨stS, hwfS, hExt0S, hExtIS, hscRes, hmS⟩
          fbranch hsc0 hscNz
          · exact hPackOom stS mS (hs ++ ws.drop i.toNat) hwfS hExt0S hwsLenCur hmS
          · rcases hscRes with h0 | hscDen
            · exact absurd h0 hscNz
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨stS, qi.num, ((d / qi.den : Nat) : Int), _, hwfS,
              BigInt.Denotes.mono hExtIS hdni, hscDen, fperm% hmS, ?_⟩
            dsimp only; intro scaled stM mM hwfM hExtSM hscM hmM
            have hExt0M := PoolState.Extends.trans hExt0S hExtSM
            have hExtIM := PoolState.Extends.trans hExtIS hExtSM
            have hmMArr := sep_mono (P' := BigRatArrayAt stM cArr cs)
              (fun _ h => BigRatArrayAt.mono hExtSM h)
              (fperm% hmM : (BigRatArrayAt stS cArr cs ⋆ _) mM)
            fbranch hsm0 hsmNz
            · exact hPackOom stM mM (hs ++ ws.drop i.toNat) hwfM hExt0M hwsLenCur (fperm% hmMArr)
            · rcases hscM with h0 | hsmDen
              · exact absurd h0 hsmNz
              have hldCp : loadVal mM i64 cp = some cPtr := loadVal_cell64 (fperm% hmMArr)
              obtain ⟨hokSt, hmSt⟩ := fm_array64_store_idx (v := scaled) hiWsLt
                (fperm% hmMArr : (array64 cPtr (hs ++ ws.drop i.toNat) ⋆ _) mM)
              rw [hSetApp scaled] at hmSt
              fsteps_straight; refine wp_ld hldCp ?_; fsteps_straight
              refine wp_st hokSt ?_; fsteps_straight
              exact hJnext () _ ⟨stM, scaled, qi.num * ((d / qi.den : Nat) : Int), hwfM, hExt0M,
                hExtIM, hsmDen, rat_clear_den_eq hdPos hdiDvd, fperm% hmSt⟩
        · fsteps_straight; fbranch hdiEqL hdiNeL
          · subst hdiEqL
            have hEqD : (qi.den : Int) = (d : Int) := BigInt.Denotes.eq_unique hddi hdlcmI
            have hEqNat : qi.den = d := by omega
            fsteps_straight
            refine hJ 3#64 mi ⟨stI, hwfI, hExtI, PoolState.Extends.refl stI, Or.inr ?_, hmi⟩
            rw [hEqNat, Nat.div_self hdPos]; exact BigInt.Denotes.one stI
          · refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
            refine ⟨stI, (d : Int), (qi.den : Int), 0#64, _, hwfI, hdlcmI, hddi,
              by simp only [optCell64, show ((0 : BitVec 64) = 0#64) ↔ True from iff_true_intro rfl,
                   ↓reduceIte, sep_emp]
                 fperm hmi, ?_⟩
            dsimp only; intro sc _ stS mS hwfS hExtIS hscRes hmS
            simp only [optCell64, show ((0 : BitVec 64) = 0#64) ↔ True from iff_true_intro rfl,
              ↓reduceIte, sep_emp] at hmS
            have hExt0S := PoolState.Extends.trans hExtI hExtIS
            have hmSArr := sep_mono (P' := BigRatArrayAt stS cArr cs)
              (fun _ h => BigRatArrayAt.mono hExtIS h)
              (fperm% hmS : (BigRatArrayAt stI cArr cs ⋆ _) mS)
            refine hJ sc mS ⟨stS, hwfS, hExt0S, hExtIS, ?_, fperm% hmSArr⟩
            rcases hscRes with rfl | ⟨_, hsd, _⟩
            · exact Or.inl rfl
            · exact Or.inr hsd
    · rw [hnNat] at hiGtN
      have hiEnd : i.toNat = n + 1 := by omega
      rw [hiEnd] at hhsLen hzsLen hratI hmi
      obtain ⟨hokDen, hm1⟩ := store_cell64 lcmD
        (fperm% hmi : (cell64 (cp + 8#64) oldHd ⋆ _) mi)
      obtain ⟨hokLen, hm2⟩ := store_cell64 (BitVec.ofNat 64 n + 1#64)
        (m := storeMem mi i64 (cp + 8#64) lcmD)
        (fperm% hm1 : (cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆ _) _)
      have hn1Eq : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 zs.length := by
        rw [hzsLen, ← BitVec.ofNat_add]
      rw [hn1Eq] at hm2
      have hRaw := fm_fmpqPolyRawAtCap_withDom_pack (st := stI) (p := cp) (cPtr := cPtr)
        (hd := lcmD) (cs := zs) (den := (d : Int)) (hs := hs) (tail := ws.drop (n + 1))
        (alloc := ws.length) (D := dCp1)
        (m := storeMem (storeMem mi i64 (cp + 8#64) lcmD) i64 (cp + 16#64)
          (BitVec.ofNat 64 zs.length))
        (by omega) (by omega) (by simp [hhsLen]; omega) hwsLt
        hdenI (BigInt.Denotes.mono hExtI hdlcm) hDCp (fperm% hm2)
      fsteps_straight; refine wp_st hokDen ?_; fsteps_straight
      refine wp_st hokLen ?_; fsteps_straight; dsimp only
      rw [show (1 : BitVec 64) = 1#64 from rfl, hn1Eq]
      refine wp_call_spec hCanon ?_; dsimp only [vals, Arg.val]
      refine ⟨stI, zs, (d : Int), ws.length, dCp1, _, hwfI, fperm% hRaw, ?_⟩
      dsimp only; intro ok stC mC hok hwfC hExtIC
      have hExt0C := PoolState.Extends.trans hExtI hExtIC
      have hMapEq : zs.map (fun (c : Int) => (c : Rat) / ((d : Int) : Rat)) = cs :=
        list_map_clear_den_eq (by omega) (fun j hj => by rw [hcsLen] at hj; exact hratI j hj)
      constructor
      · intro hok1 hmC; subst hok1
        rw [hMapEq] at hmC
        have hSlots := bigRatArrayAt_to_slotsAt_sep
          (fperm% hmC : (BigRatArrayAt stI cArr cs ⋆ _) mC)
        rw [hcsLen] at hSlots
        exact (hFin 1#64 stC mC (Or.inr rfl) hwfC hExt0C).1 rfl (fperm% hSlots)
      · intro hok0 hmC; subst hok0
        have hSlots := bigRatArrayAt_to_slotsAt_sep
          (fperm% hmC : (BigRatArrayAt stI cArr cs ⋆ _) mC)
        rw [hcsLen] at hSlots
        exact (hFin 0#64 stC mC (Or.inl rfl) hwfC hExt0C).2 rfl (fperm% hSlots)
  · fsteps_straight
    refine hJ 0#64 m0 ⟨st, [], [], hwf, PoolState.Extends.refl st, Nat.zero_le _, rfl, rfl,
      trivial, fun j hj => by simp at hj, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.nil_append, List.drop_zero]; fperm hmBuf

/-! ## 7. Pure Memory Helpers & Full `fmpq_mat_charpoly_wp` (`fmpqMatCharpolySpec`) -/

private theorem fmpq_mat_charpoly_n0_mem {st : PoolState} {cp oldHd : BitVec 64}
    {oldLen : Nat} {ws1 : List (BitVec 64)} {dCp1 : BitVec 64 → Prop} {P : Mem 64 → Prop}
    {mF : Mem 64} (hge : 1 ≤ ws1.length)
    (hm : (WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆ P) mF) :
    ∃ cPtr : BitVec 64,
      loadVal mF i64 cp = some cPtr ∧
      storeOk mF i64 (cPtr + (0 : BitVec 64) * 8#64) ∧
      storeOk (storeMem mF i64 (cPtr + (0 : BitVec 64) * 8#64) 3#64) i64 (cp + 8#64) ∧
      storeOk (storeMem (storeMem mF i64 (cPtr + (0 : BitVec 64) * 8#64) 3#64) i64 (cp + 8#64) 3#64)
        i64 (cp + 16#64) ∧
      (WithDom (FmpqPolyAt st cp [1]) dCp1 ⋆ P)
        (storeMem (storeMem (storeMem mF i64 (cPtr + (0 : BitVec 64) * 8#64) 3#64)
          i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64) := by
  obtain ⟨cPtr, _, hws1Lt, hDCp1, hmU⟩ := fm_fmpqPolyBufAt_withDom_unpack hm
  have hldC0 : loadVal mF i64 cp = some cPtr := loadVal_cell64 (fperm% hmU)
  obtain ⟨hok0, hmS0⟩ := fm_array64_store_idx (i := 0#64) (v := 3#64)
    (by simp; omega : (0#64 : BitVec 64).toNat < ws1.length)
    (fperm% hmU : (array64 cPtr ws1 ⋆ _) mF)
  obtain ⟨hokD, hmS1⟩ := store_cell64 3#64 (m := storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64)
    (fperm% hmS0 : (cell64 (cp + 8#64) oldHd ⋆ _) _)
  obtain ⟨hokL, hmS2⟩ := store_cell64 1#64
    (m := storeMem (storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64) i64 (cp + 8#64) 3#64)
    (fperm% hmS1 : (cell64 (cp + 16#64) (BitVec.ofNat 64 oldLen) ⋆ _) _)
  rcases ws1 with _ | ⟨w0, wsTail⟩
  · simp at hge
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.set_cons_zero] at hmS2
  have hArr1 : (array64 cPtr ([3#64] ++ wsTail) ⋆
      (cell64 cp cPtr ⋆ cell64 (cp + 8#64) 3#64 ⋆ cell64 (cp + 16#64) 1#64 ⋆
       cell64 (cp + 24#64) (BitVec.ofNat 64 (wsTail.length + 1)) ⋆ P))
      (storeMem (storeMem (storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64)
        i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64) := by
    change ((cell64 cPtr 3#64 ⋆ array64 (cPtr + 8#64) wsTail) ⋆ _) _
    simp only [array64] at hmS2; fperm! hmS2
  have hRaw1 := fm_fmpqPolyRawAtCap_withDom_pack (st := st) (p := cp) (cPtr := cPtr)
    (hd := 3#64) (cs := [1]) (den := (1 : Int)) (hs := [3#64]) (tail := wsTail)
    (alloc := wsTail.length + 1) (D := dCp1)
    (m := storeMem (storeMem (storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64)
      i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64)
    (by decide) rfl (by simp; omega) hws1Lt
    ⟨BigInt.Denotes.one st, trivial⟩ (BigInt.Denotes.one st) hDCp1 (fperm% hArr1)
  have hAt1 : (WithDom (FmpqPolyAt st cp [1]) dCp1 ⋆ P)
      (storeMem (storeMem (storeMem mF i64 (cPtr + 0#64 * 8#64) 3#64)
        i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64) :=
    withDom_mono_pred (fun _ h => fm_fmpqPolyAtCap_to_at
      ⟨[1], 1, Nat.zero_lt_one, by unfold zPolyIsNormal zPolyNormalise; decide,
       by decide, by decide,
       by unfold qPolyOfZPoly; simp only [List.map_cons, List.map_nil, qPolyNormalise]; grind,
         h⟩) hRaw1
  exact ⟨cPtr, hldC0, hok0, hokD, hokL, hAt1⟩

private theorem fmpq_mat_charpoly_init_mats_mem
    {mCur0 mNxt0 eCur0 eNxt0 cArr tr negInvK : BitVec 64} {n : Nat}
    {P : Mem 64 → Prop} {m7 : Mem 64}
    (hnnLt : n * n < 2 ^ 48) (hnLe : n ≤ 0x00FFFFFF)
    (hm : (region mCur0 24 ⋆ region mNxt0 24 ⋆ region eCur0 (16 * (n * n)) ⋆
           region eNxt0 (16 * (n * n)) ⋆ region cArr (16 * (n + 1)) ⋆
           region tr 16 ⋆ region negInvK 16 ⋆ P) m7) :
    let mA := storeMem m7 i64 mCur0 eCur0
    let mB := storeMem mA i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)
    let mC := storeMem mB i64 (mCur0 + 16#64) (BitVec.ofNat 64 n)
    let mD := storeMem mC i64 mNxt0 eNxt0
    let mE := storeMem mD i64 (mNxt0 + 8#64) (BitVec.ofNat 64 n)
    let mF := storeMem mE i64 (mNxt0 + 16#64) (BitVec.ofNat 64 n)
    storeOk m7 i64 mCur0 ∧ storeOk mA i64 (mCur0 + 8#64) ∧ storeOk mB i64 (mCur0 + 16#64) ∧
    storeOk mC i64 mNxt0 ∧ storeOk mD i64 (mNxt0 + 8#64) ∧ storeOk mE i64 (mNxt0 + 16#64) ∧
    (WithDom (FmpqMatSlot mCur0 n n)
      (fun k => inRange mCur0 24 k ∨ inRange eCur0 (16 * (n * n)) k) ⋆
     WithDom (FmpqMatSlot mNxt0 n n)
       (fun k => inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (n * n)) k) ⋆
     BigRatSlotsAt cArr (n + 1) ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆ P) mF := by
  obtain ⟨c0, c1, c2, hR1⟩ :=
    fm_region_to_hdr24_sep (fperm% hm : (region mCur0 24 ⋆ _) m7)
  obtain ⟨n0, n1, n2, hR2⟩ :=
    fm_region_to_hdr24_sep (fperm% hR1 : (region mNxt0 24 ⋆ _) m7)
  have hR3 := region_to_bigRatSlotsAt_sep (n := n * n) (by omega)
    (fperm% hR2 : (region eCur0 (16 * (n * n)) ⋆ _) m7)
  have hR4 := region_to_bigRatSlotsAt_sep (n := n * n) (by omega)
    (fperm% hR3 : (region eNxt0 (16 * (n * n)) ⋆ _) m7)
  have hR5 := region_to_bigRatSlotsAt_sep (n := n + 1) (by omega)
    (fperm% hR4 : (region cArr (16 * (n + 1)) ⋆ _) m7)
  have hR6 := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (fperm% hR5 : (region tr 16 ⋆ _) m7)
  rw [show BigRatSlotsAt tr 1 = (BigRat.Slot tr ⋆ emp) from rfl, sep_emp] at hR6
  have hR7 := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (fperm% hR6 : (region negInvK 16 ⋆ _) m7)
  rw [show BigRatSlotsAt negInvK 1 = (BigRat.Slot negInvK ⋆ emp) from rfl, sep_emp] at hR7
  obtain ⟨okC0, hmC0⟩ := store_cell64 eCur0 (fperm% hR7 : (cell64 mCur0 c0 ⋆ _) m7)
  obtain ⟨okC1, hmC1⟩ := store_cell64 (BitVec.ofNat 64 n) (m := storeMem m7 i64 mCur0 eCur0)
    (fperm% hmC0 : (cell64 (mCur0 + 8#64) c1 ⋆ _) _)
  obtain ⟨okC2, hmC2⟩ := store_cell64 (BitVec.ofNat 64 n)
    (m := storeMem (storeMem m7 i64 mCur0 eCur0) i64 (mCur0 + 8#64) (BitVec.ofNat 64 n))
    (fperm% hmC1 : (cell64 (mCur0 + 16#64) c2 ⋆ _) _)
  obtain ⟨okN0, hmN0⟩ := store_cell64 eNxt0
    (m := storeMem (storeMem (storeMem m7 i64 mCur0 eCur0) i64 (mCur0 + 8#64) (BitVec.ofNat 64 n))
      i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
    (fperm% hmC2 : (cell64 mNxt0 n0 ⋆ _) _)
  obtain ⟨okN1, hmN1⟩ := store_cell64 (BitVec.ofNat 64 n)
    (m := storeMem (storeMem (storeMem (storeMem m7 i64 mCur0 eCur0)
      i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)) i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
      i64 mNxt0 eNxt0)
    (fperm% hmN0 : (cell64 (mNxt0 + 8#64) n1 ⋆ _) _)
  obtain ⟨okN2, hmN2⟩ := store_cell64 (BitVec.ofNat 64 n)
    (m := storeMem (storeMem (storeMem (storeMem (storeMem m7 i64 mCur0 eCur0)
      i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)) i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
      i64 mNxt0 eNxt0) i64 (mNxt0 + 8#64) (BitVec.ofNat 64 n))
    (fperm% hmN1 : (cell64 (mNxt0 + 16#64) n2 ⋆ _) _)
  have hMatCur := fm_fmpqMatSlot_withDom_pack (p := mCur0) (ePtr := eCur0) (r := n) (c := n)
    (D := fun k => inRange mCur0 24 k ∨ inRange eCur0 (16 * (n * n)) k)
    (m := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m7 i64 mCur0 eCur0)
      i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)) i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
      i64 mNxt0 eNxt0) i64 (mNxt0 + 8#64) (BitVec.ofNat 64 n))
      i64 (mNxt0 + 16#64) (BitVec.ofNat 64 n))
    (by omega) (fun _ => Iff.rfl) (fperm% hmN2)
  have hMatNxt := fm_fmpqMatSlot_withDom_pack (p := mNxt0) (ePtr := eNxt0) (r := n) (c := n)
    (D := fun k => inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (n * n)) k)
    (m := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m7 i64 mCur0 eCur0)
      i64 (mCur0 + 8#64) (BitVec.ofNat 64 n)) i64 (mCur0 + 16#64) (BitVec.ofNat 64 n))
      i64 mNxt0 eNxt0) i64 (mNxt0 + 8#64) (BitVec.ofNat 64 n))
      i64 (mNxt0 + 16#64) (BitVec.ofNat 64 n))
    (by omega) (fun _ => Iff.rfl) (fperm% hMatCur)
  dsimp only
  exact ⟨okC0, okC1, okC2, okN0, okN1, okN2, fperm% hMatNxt⟩

private theorem fmpq_mat_charpoly_neg_tr_mem {st stTr stNeg : PoolState}
    {cArr tr tn td negTr : BitVec 64} {n : Nat} {qTr : Rat}
    {P : Mem 64 → Prop} {mNeg : Mem 64}
    (hnPos : 0 < n) (hExt0N : st.Extends stNeg) (hExtTN : stTr.Extends stNeg)
    (hdtn : BigInt.Denotes stTr tn (BigRat.ofRat qTr).num)
    (hdtd : BigInt.Denotes stTr td ((BigRat.ofRat qTr).den : Int))
    (hNegDen : BigInt.Denotes stNeg negTr (-(BigRat.ofRat qTr).num))
    (hm : (BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n - 1))) ⋆
           BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * n)) 1 ⋆
           cell64 tr tn ⋆ cell64 (tr + 8#64) td ⋆ P) mNeg) :
    storeOk mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) ∧
    loadVal (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
      i64 (tr + 8#64) = some td ∧
    storeOk (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
      i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) ∧
    (BigRatArrayAt stNeg (cArr + BitVec.ofNat 64 (16 * (n - 1))) [-qTr, 1] ⋆
     BigRat.Slot tr ⋆ P)
      (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
        i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td) := by
  have hmS0 : (BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (n - 1))) ⋆
      (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * n)) 1 ⋆
       cell64 tr tn ⋆ cell64 (tr + 8#64) td ⋆ P)) mNeg := fperm% hm
  rcases sep_iff.mp hmS0 with ⟨ma, mb, hu, hdisj, ⟨w0, w1, hma⟩, hmb⟩
  have hx0 : (cell64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) w0 ⋆
      (cell64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) w1 ⋆
        (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * n)) 1 ⋆
         cell64 tr tn ⋆ cell64 (tr + 8#64) td ⋆ P))) mNeg := by
    have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) mNeg := sep_iff.mpr ⟨ma, mb, hu, hdisj, hma, hmb⟩
    fperm hy
  obtain ⟨hokN1, hmN1'⟩ := store_cell64 negTr hx0
  have hldTd1 : loadVal (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
      i64 (tr + 8#64) = some td := loadVal_cell64 (fperm% hmN1')
  obtain ⟨hokN2, hmN2'⟩ := store_cell64 td
    (m := storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
    (fperm% hmN1' : (cell64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) w1 ⋆ _) _)
  have hBrNeg := bigRat_atRat_pack (st := stNeg)
    (out := cArr + BitVec.ofNat 64 (16 * (n - 1))) (q := -qTr)
    (m := storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
      i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td)
    (by rw [bigRat_ofRat_neg qTr]; exact hNegDen)
    (by rw [bigRat_ofRat_neg qTr]; exact BigInt.Denotes.mono hExtTN hdtd) (fperm% hmN2')
  have hTrSlot : (BigRat.Slot tr ⋆ _)
      (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
        i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td) :=
    bigRat_atRat_to_slot_sep (bigRat_atRat_pack (st := stTr) (q := qTr)
      (m := storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
        i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td) hdtn hdtd
      (fperm% hBrNeg))
  have hCnN := sep_mono (P' := BigRat.AtRat stNeg (cArr + BitVec.ofNat 64 (16 * n)) 1)
    (fun _ h => BigRat.AtRat.mono hExt0N h)
    (fperm% hTrSlot : (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * n)) 1 ⋆ _)
        (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (n - 1))) negTr)
          i64 (cArr + BitVec.ofNat 64 (16 * (n - 1)) + 8#64) td))
  have hEq2 : BigRatArrayAt stNeg (cArr + BitVec.ofNat 64 (16 * (n - 1))) [-qTr, 1] =
      (BigRat.AtRat stNeg (cArr + BitVec.ofNat 64 (16 * (n - 1))) (-qTr) ⋆
       BigRat.AtRat stNeg (cArr + BitVec.ofNat 64 (16 * n)) 1) := by
    simp only [BigRatArrayAt, sep_emp]
    congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine ⟨hokN1, hldTd1, hokN2, ?_⟩
  rw [hEq2]; fperm hCnN

private theorem fmpq_mat_charpoly_oom7_mem {ctx pool arena cp oldHd : BitVec 64}
    {mCur0 mNxt0 eCur0 eNxt0 cArr tr negInvK : BitVec 64}
    {st : PoolState} {ar1 ar2 ar3 ar4 ar5 ar6 ar7 ar8 : ArenaState}
    {oldLen d1 d2 d3 d4 d5 d6 d7 : Nat} {ws1 : List (BitVec 64)}
    {dCp1 : BitVec 64 → Prop} {P : Mem 64 → Prop} {m7 : Mem 64}
    (hwf8 : ar8.Wf)
    (h1 : ar2 = ar1.clearRetired.bump d1) (h2 : ar3 = ar2.bump d2) (h3 : ar4 = ar3.bump d3)
    (h4 : ar5 = ar4.bump d4) (h5 : ar6 = ar5.bump d5) (h6 : ar7 = ar6.bump d6)
    (h7 : ar8 = ar7.bump d7)
    (hd1Z : mCur0 = 0#64 → d1 = 0)
    (hd1Nz : mCur0 ≠ 0#64 → d1 = 24 ∧ mCur0 =
      ar1.clearRetired.bufPtr + BitVec.ofNat 64 ar1.clearRetired.top)
    (hd2Z : mNxt0 = 0#64 → d2 = 0)
    (hd2Nz : mNxt0 ≠ 0#64 → d2 = 24 ∧ mNxt0 = ar2.bufPtr + BitVec.ofNat 64 ar2.top)
    (hd3Z : eCur0 = 0#64 → d3 = 0)
    (hd3Nz : eCur0 ≠ 0#64 → d3 = d3 ∧ eCur0 = ar3.bufPtr + BitVec.ofNat 64 ar3.top)
    (hd4Z : eNxt0 = 0#64 → d4 = 0)
    (hd4Nz : eNxt0 ≠ 0#64 → d4 = d4 ∧ eNxt0 = ar4.bufPtr + BitVec.ofNat 64 ar4.top)
    (hd5Z : cArr = 0#64 → d5 = 0)
    (hd5Nz : cArr ≠ 0#64 → d5 = d5 ∧ cArr = ar5.bufPtr + BitVec.ofNat 64 ar5.top)
    (hd6Z : tr = 0#64 → d6 = 0)
    (hd6Nz : tr ≠ 0#64 → d6 = 16 ∧ tr = ar6.bufPtr + BitVec.ofNat 64 ar6.top)
    (hd7Z : negInvK = 0#64 → d7 = 0)
    (hd7Nz : negInvK ≠ 0#64 → d7 = 16 ∧ negInvK = ar7.bufPtr + BitVec.ofNat 64 ar7.top)
    (hm : (FlintArenaAt arena ar8 ⋆ region mCur0 d1 ⋆ region mNxt0 d2 ⋆ region eCur0 d3 ⋆
      region eNxt0 d4 ⋆ region cArr d5 ⋆ region tr d6 ⋆ region negInvK d7 ⋆
      MemDom ar1.retired ⋆ WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ P) m7) :
    storeOk m7 i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆ WithDom (FmpqPolySlot cp) dCp1 ⋆ P)
      (storeMem m7 i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
  have htop8 : ar1.top + d1 + d2 + d3 + d4 + d5 + d6 + d7 < 2 ^ 58 := by
    have := hwf8.1; have := hwf8.2.1; rw [h7, h6, h5, h4, h3, h2, h1] at *
    simp [ArenaState.bump, ArenaState.clearRetired] at *; omega
  rw [region_eq_memDom (by omega : d1 ≤ 2 ^ 64), region_eq_memDom (by omega : d2 ≤ 2 ^ 64),
    region_eq_memDom (by omega : d3 ≤ 2 ^ 64), region_eq_memDom (by omega : d4 ≤ 2 ^ 64),
    region_eq_memDom (by omega : d5 ≤ 2 ^ 64), region_eq_memDom (by omega : d6 ≤ 2 ^ 64),
    region_eq_memDom (by omega : d7 ≤ 2 ^ 64)] at hm
  obtain ⟨hokRel, hmRel⟩ := fmpq_mat_charpoly_release7
    (p1 := mCur0) (p2 := mNxt0) (p3 := eCur0) (p4 := eNxt0) (p5 := cArr) (p6 := tr)
    (p7 := negInvK) (m := m7) hwf8 h1 h2 h3 h4 h5 h6 h7
    (fun h => if h0 : mCur0 = 0#64 then absurd (hd1Z h0) (by omega) else (hd1Nz h0).2)
    (fun h => if h0 : mNxt0 =
      0#64 then absurd (hd2Z h0) (by omega) else by rw [(hd2Nz h0).2, h1]; rfl)
    (fun h => if h0 : eCur0 = 0#64 then absurd (hd3Z h0) (by omega) else by
      rw [(hd3Nz h0).2, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : eNxt0 = 0#64 then absurd (hd4Z h0) (by omega) else by
      rw [(hd4Nz h0).2, h3, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : cArr = 0#64 then absurd (hd5Z h0) (by omega) else by
      rw [(hd5Nz h0).2, h4, h3, h2, h1];
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : tr = 0#64 then absurd (hd6Z h0) (by omega) else by
      rw [(hd6Nz h0).2, h5, h4, h3, h2, h1];
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
    (fun h => if h0 : negInvK = 0#64 then absurd (hd7Z h0) (by omega) else by
      rw [(hd7Nz h0).2, h6, h5, h4, h3, h2, h1];
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]) (fperm% hm)
  have hSlot := withDom_mono_pred
    (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
    (fperm% hmRel : (WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆ _)
        (storeMem m7 i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
  have hCtx := fm_ctxPtrs_pack
    (m := storeMem m7 i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) (fperm% hSlot)
  exact ⟨hokRel, fperm% hCtx⟩

/-- Combined post-Faddeev-LeVerrier tail: LCM loop → denominator clearing → `canonicalise` →
7-region arena release back to `ar1.top`. -/
private theorem fmpq_mat_charpoly_post_fl_wp {Γ : Env}
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    {ctx pool arena cp mat mCur0 mNxt0 eCur0 eNxt0 cArr tr negInvK oldHd : BitVec 64}
    {st stFL : PoolState} {ar ar1 ar2 ar3 ar4 ar5 ar6 ar7 ar8 : ArenaState}
    {M : FmpqMat} {cs : List Rat} {oldLen : Nat} {ws1 : List (BitVec 64)}
    {dCp dCp1 dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {mFL : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwfFL : stFL.Wf) (hExt0FL : st.Extends stFL)
    (har1Wf : ar1.Wf) (hExtAr1 : ar.Extends ar1) (hCons1 : ar.Conserves ar1 dCp dCp1)
    (hwf8 : ar8.Wf) (hnPos : 0 < M.rows) (hnLe : M.rows ≤ 0x00FFFFFF)
    (hcsLen : cs.length = M.rows + 1)
    (hcsEq : cs = charpolyLoop M M.rows (M.rows - 1) M [-qMatTrace M, 1])
    (hws1Ge : M.rows + 1 ≤ ws1.length)
    (h1 : ar2 = ar1.clearRetired.bump 24) (h2 : ar3 = ar2.bump 24)
    (h3 : ar4 = ar3.bump (16 * (M.rows * M.rows))) (h4 : ar5 = ar4.bump (16 * (M.rows * M.rows)))
    (h5 : ar6 = ar5.bump (16 * (M.rows + 1))) (h6 : ar7 = ar6.bump 16) (h7 : ar8 = ar7.bump 16)
    (hp1 : mCur0 = ar1.bufPtr + BitVec.ofNat 64 ar1.top)
    (hp2 : mNxt0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24))
    (hp3 : eCur0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24))
    (hp4 : eNxt0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24 + 16 * (M.rows * M.rows)))
    (hp5 : cArr = ar1.bufPtr + BitVec.ofNat 64
      (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows)))
    (hp6 : tr = ar1.bufPtr + BitVec.ofNat 64
      (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows) + 16 * (M.rows + 1)))
    (hp7 : negInvK = ar1.bufPtr + BitVec.ofNat 64
      (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows) +
        16 * (M.rows + 1) + 16))
    (hSw :
      ((∀ k, dA k ↔ inRange mCur0 24 k ∨ inRange eCur0 (16 * (M.rows * M.rows)) k) ∧
       (∀ k, dB k ↔ inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (M.rows * M.rows)) k)) ∨
      ((∀ k, dA k ↔ inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (M.rows * M.rows)) k) ∧
       (∀ k, dB k ↔ inRange mCur0 24 k ∨ inRange eCur0 (16 * (M.rows * M.rows)) k)))
    (hOomMats : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ MemDom dA ⋆ MemDom dB ⋆
       BigRatSlotsAt cArr (M.rows + 1) ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
       WithDom (FmpqPolySlot cp) dCp1 ⋆ FmpqMatAt stF mat M ⋆ MemDom ar1.retired ⋆ R) mF →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar1.top)) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) mF)
    (hmFL : (FlintPolyCtxPtrs ctx pool arena stFL ar8 ⋆ MemDom dA ⋆ MemDom dB ⋆
      BigRatArrayAt stFL cArr cs ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
      FmpqMatAt stFL mat M ⋆ WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆
      MemDom ar1.retired ⋆ R) mFL)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dCp' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dCp dCp' →
      (rc = 1#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpqPolyAt st' cp (charpoly M)) dCp' ⋆ FmpqMatAt st' mat M ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpqPolySlot cp) dCp' ⋆ FmpqMatAt st' mat M ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X
      (charpolyLcmExpr pool arena (BitVec.ofNat 64 ar1.top) cArr M.rows
        (charpolyScaleTailExpr pool arena (BitVec.ofNat 64 ar1.top) cp cArr M.rows)) mFL := by
  have hmFLCtx := fm_ctxPtrs_unpack
    (fperm% hmFL : (FlintPolyCtxPtrs ctx pool arena stFL ar8 ⋆ _) mFL)
  refine fmpq_mat_charpoly_lcm_loop_wp hGcd hDivMod hMul
    (pool := pool) (arena := arena) (savedTop := BitVec.ofNat 64 ar1.top) (cArr := cArr)
    (st := stFL) (n := M.rows) (cs := cs) (m0 := mFL)
    (eAfter := charpolyScaleTailExpr pool arena (BitVec.ofNat 64 ar1.top) cp cArr M.rows)
    (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar8 ⋆
      MemDom dA ⋆ MemDom dB ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
      WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆
      FmpqMatAt stFL mat M ⋆ MemDom ar1.retired ⋆ R)
    (Q := Q) (X := X) hwfFL hnLe hcsLen
    (fun stF mF hwfF hExtFF hmF => by
      have hExt0F := PoolState.Extends.trans hExt0FL hExtFF
      have h1 := bigRatArrayAt_to_slotsAt_sep (fperm% hmF : (BigRatArrayAt stF cArr cs ⋆ _) mF)
      rw [hcsLen] at h1
      have h2 := sep_mono (P' := FmpqMatAt stF mat M) (fun _ h => FmpqMatAt.mono hExtFF h)
        (fperm% h1 : (FmpqMatAt stFL mat M ⋆ _) mF)
      have h3 := withDom_mono_pred
        (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
        (fperm% h2 : (WithDom (FmpqPolyBufAt cp oldLen oldHd ws1) dCp1 ⋆ _) mF)
      have h4 := fm_ctxPtrs_pack (m := mF) (fperm% h3)
      exact hOomMats stF mF hwfF hExt0F (fperm% h4))
    ?_ (fperm% hmFLCtx)
  intro stL lcmD d mL hwfL hExtFLL hdPos hdlcm hdvdL hmL
  have hExt0L := PoolState.Extends.trans hExt0FL hExtFLL
  have hMatL := sep_mono (P' := FmpqMatAt stL mat M) (fun _ h => FmpqMatAt.mono hExtFLL h)
    (fperm% hmL : (FmpqMatAt stFL mat M ⋆ _) mL)
  refine fmpq_mat_charpoly_scale_tail_wp hDivMod hMul hCanon
    (pool := pool) (arena := arena) (savedTop := BitVec.ofNat 64 ar1.top)
    (cp := cp) (cArr := cArr) (lcmD := lcmD) (st := stL) (n := M.rows) (d := d) (m0 := mL)
    (oldLen := oldLen) (oldHd := oldHd) (ws := ws1) (cs := cs) (dCp1 := dCp1)
    (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar8 ⋆
      MemDom dA ⋆ MemDom dB ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
      FmpqMatAt stL mat M ⋆ MemDom ar1.retired ⋆ R)
    (Q := Q) (X := X) hwfL hnLe hcsLen hdPos hdlcm hdvdL hws1Ge
    (fun stF mF hwfF hExtLF hmF => by
      have hExt0F := PoolState.Extends.trans hExt0L hExtLF
      have h1 := sep_mono (P' := FmpqMatAt stF mat M) (fun _ h => FmpqMatAt.mono hExtLF h)
        (fperm% hmF : (FmpqMatAt stL mat M ⋆ _) mF)
      have h2 := withDom_mono_pred (fun _ h => fm_fmpqPolySlotCap_to_slot h)
        (fperm% h1 : (WithDom (FmpqPolySlotCap cp ws1.length) dCp1 ⋆ _) mF)
      have h3 := fm_ctxPtrs_pack (m := mF) (fperm% h2)
      exact hOomMats stF mF hwfF hExt0F (fperm% h3))
    (fun ok stC mC hok hwfC hExtLC => by
      have hExt0C := PoolState.Extends.trans hExt0L hExtLC
      constructor
      · intro hok1 hmC; subst hok1
        have hMatC := sep_mono (P' := FmpqMatAt stC mat M) (fun _ h => FmpqMatAt.mono hExtLC h)
          (fperm% hmC : (FmpqMatAt stL mat M ⋆ _) mC)
        have hAtC := withDom_mono_pred (fun _ h => fm_fmpqPolyAtCap_to_at h)
          (fperm% hMatC :
            (WithDom (FmpqPolyAtCap stC cp (qPolyNormalise cs) ws1.length) dCp1 ⋆ _) mC)
        have hCpEq : qPolyNormalise cs = charpoly M := by rw [hcsEq, ← charpoly_pos_rows hnPos]
        rw [hCpEq] at hAtC
        have hD5 := bigRatSlotsAt_to_memDom_sep (by omega : 16 * (M.rows + 1) ≤ 2 ^ 64)
          (fperm% hAtC : (BigRatSlotsAt cArr (M.rows + 1) ⋆ _) mC)
        have hD6 := bigRatSlot_to_memDom_sep (fperm% hD5 : (BigRat.Slot tr ⋆ _) mC)
        have hD7 := bigRatSlot_to_memDom_sep (fperm% hD6 : (BigRat.Slot negInvK ⋆ _) mC)
        obtain ⟨hokRel, hmRel⟩ := fmpq_mat_charpoly_release7_mats
          (arena := arena) (dCur := dA) (dNxt := dB) (m := mC) hwf8
          h1 h2 h3 h4 h5 h6 h7 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hSw (fperm% hD7)
        have hCtxC := fm_ctxPtrs_pack
          (m := storeMem mC i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) (fperm% hmRel)
        exact wp_ret_store_off hokRel
          ((hQ 1#64 stC ar1 dCp1 _ (Or.inr rfl) hwfC hExt0C har1Wf hExtAr1 hCons1).1 rfl
            (fperm% hCtxC))
      · intro hok0 hmC; subst hok0
        have h1 := sep_mono (P' := FmpqMatAt stC mat M) (fun _ h => FmpqMatAt.mono hExtLC h)
          (fperm% hmC : (FmpqMatAt stL mat M ⋆ _) mC)
        have h2 := withDom_mono_pred (fun _ h => fm_fmpqPolySlotCap_to_slot h)
          (fperm% h1 : (WithDom (FmpqPolySlotCap cp ws1.length) dCp1 ⋆ _) mC)
        have h3 := fm_ctxPtrs_pack (m := mC) (fperm% h2)
        exact hOomMats stC mC hwfC hExt0C (fperm% h3)) (fperm% hMatL)

private theorem fmpq_mat_charpoly_ptrs_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hFit : Γ.Has "fmpq_mat_poly_fit_length" fmpqMatPolyFitLengthSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    (hMatSet : Γ.Has "fmpq_mat_set" fmpqMatSetSpec)
    (hMatMul : Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec)
    (hMatTrace : Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec) (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {ctx cp mat pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {M : FmpqMat} {dCp : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hwf : st.Wf) (harWf : ar.Wf) (hsq : M.rows = M.cols)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlot cp) dCp ⋆
      FmpqMatAt st mat M ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dCp' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dCp dCp' →
      (rc = 1#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpqPolyAt st' cp (charpoly M)) dCp' ⋆ FmpqMatAt st' mat M ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpqPolySlot cp) dCp' ⋆ FmpqMatAt st' mat M ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ fmpq_mat_charpoly.body (ctx, cp, mat, ()) m Q X := by
  have hmCtx0 := fm_ctxPtrs_unpack (fperm% hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨oldLen0, oldHd0, oldWs0, hmBuf0⟩ := fm_fmpqPolySlot_withDom_to_buf
    (fperm% hmCtx0 : (WithDom (FmpqPolySlot cp) dCp ⋆ _) m)
  obtain ⟨eMat, hMwf, hltM, hmM⟩ := fmpqMatAt_unpack
    (fperm% hmBuf0 : (FmpqMatAt st mat M ⋆ _) m)
  have hnLt : M.rows < 2 ^ 28 := fm_qMat_rows_lt_of_sq hsq hltM
  have hnNat : (BitVec.ofNat 64 M.rows).toNat = M.rows := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn1Nat : (BitVec.ofNat 64 M.rows + (1 : BitVec 64)).toNat = M.rows + 1 := by
    change (BitVec.ofNat 64 M.rows + 1#64).toNat = M.rows + 1
    rw [BitVec.toNat_add, hnNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hldR : loadVal m i64 (mat + 8#64) = some (BitVec.ofNat 64 M.rows) :=
    loadVal_cell64 (fperm% hmM)
  have hldC : loadVal m i64 (mat + 16#64) = some (BitVec.ofNat 64 M.cols) :=
    loadVal_cell64 (fperm% hmM)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hmM)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hmM)
  dsimp only [Func.wp, fmpq_mat_charpoly, fmpq_mat_charpoly_body]
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
  fbranch hneRC heqRC; · exact absurd (by rw [hsq]) hneRC
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight; refine wp_ld hldArena ?_
  fsteps_straight; refine wp_ld hldPool ?_; fsteps_straight
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, oldLen0, oldHd0, oldWs0, dCp, _, harWf, fperm% hmBuf0, ?_⟩
  dsimp only; intro rcF ar1 ws1 dCp1 mF hrcF har1Wf hExtAr1 hCons1 _
  constructor
  · intro hrcF1 _ hws1Ge _ hmF; subst hrcF1
    rw [hn1Nat] at hws1Ge
    fbranch h0f hne0f; · exact absurd h0f (by decide)
    fbranch hn0 hnNz
    · -- `n == 0`: `cp = [1] / 1`
      have h0 : M.rows = 0 := by have := bv64_eq_zero_toNat hn0; rwa [hnNat] at this
      obtain ⟨cPtr, hldC0, hok0, hokD, hokL, hAt1⟩ := fmpq_mat_charpoly_n0_mem (st := st)
        (by omega : 1 ≤ ws1.length)
        (fperm% hmF : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ _) mF)
      rw [← charpoly_zero_rows h0] at hAt1
      have hCtx1 := fm_ctxPtrs_pack
        (m := storeMem (storeMem (storeMem mF i64 (cPtr + (0 : BitVec 64) * 8#64) 3#64)
          i64 (cp + 8#64) 3#64) i64 (cp + 16#64) 1#64) (fperm% hAt1)
      fsteps_straight; refine wp_ld hldC0 ?_; fsteps_straight; refine wp_st_imm hok0 ?_
      fsteps_straight; refine wp_st_imm hokD ?_; fsteps_straight; refine wp_st_imm hokL ?_
      fsteps_straight
      exact (hQ 1#64 st ar1 dCp1 _ (Or.inr rfl) hwf (PoolState.Extends.refl st) har1Wf
        hExtAr1 hCons1).1 rfl (fperm% hCtx1)
    fsteps_straight; fbranch hnBig hnSmall
    · have hSlot := withDom_mono_pred
        (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
        (fperm% hmF : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ _) mF)
      have hCtx1 := fm_ctxPtrs_pack (m := mF) (fperm% hSlot)
      fsteps_straight
      exact (hQ 0#64 st ar1 dCp1 mF (Or.inl rfl) hwf (PoolState.Extends.refl st) har1Wf
        hExtAr1 hCons1).2 rfl (fperm% hCtx1)
    have hnLe : M.rows ≤ 0x00FFFFFF := by rw [hnNat] at hnSmall; exact hnSmall
    have hnPos : 0 < M.rows :=
      Classical.byContradiction fun h => hnNz (by rw [show M.rows = 0 by omega]; rfl)
    have hnnPos : 0 < M.rows * M.rows := Nat.mul_pos hnPos hnPos
    have hnnLt : M.rows * M.rows < 2 ^ 48 := by
      have h1 := Nat.mul_le_mul hnLe hnLe
      have h2 : 0x00FFFFFF * 0x00FFFFFF < 2 ^ 48 := by decide
      omega
    have hcntEq : BitVec.ofNat 64 M.rows * BitVec.ofNat 64 M.rows =
        BitVec.ofNat 64 (M.rows * M.rows) := (BitVec.ofNat_mul ..).symm
    have hldTop : loadVal mF i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
      loadVal_cell64 (by unfold FlintArenaAt at hmF; fperm hmF)
    fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight; rw [hcntEq]
    have hal24 : (((if (24 : BitVec 64).toNat =
      0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
        24 := by decide
    have hal16 : (((if (16 : BitVec 64).toNat =
      0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 =
        16 := by decide
    have halNN : (((if (BitVec.ofNat 64 (M.rows * M.rows) * (16 : BitVec 64)).toNat = 0 then 8
        else (BitVec.ofNat 64 (M.rows * M.rows) * (16 : BitVec 64)).toNat) + 7) / 8) * 8 =
        16 * (M.rows * M.rows) := by
      have hb : (BitVec.ofNat 64 (M.rows * M.rows) * (16 : BitVec 64)).toNat =
          16 * (M.rows * M.rows) := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16 : BitVec 64).toNat = 16 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hb]; split <;> omega
    have halN1 : (((if ((BitVec.ofNat 64 M.rows + 1#64) * (16 : BitVec 64)).toNat = 0 then 8
        else ((BitVec.ofNat 64 M.rows + 1#64) * (16 : BitVec 64)).toNat) + 7) / 8) * 8 =
        16 * (M.rows + 1) := by
      have hb : ((BitVec.ofNat 64 M.rows + 1#64) * (16 : BitVec 64)).toNat = 16 * (M.rows + 1) := by
        change ((BitVec.ofNat 64 M.rows + (1 : BitVec 64)) * (16 : BitVec 64)).toNat =
          16 * (M.rows + 1)
        rw [BitVec.toNat_mul, hn1Nat, show (16 : BitVec 64).toNat = 16 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [hb]; split <;> omega
    have hmFrame := arena_enter_frame (fperm% hmF : (FlintArenaAt arena ar1 ⋆ _) mF)
    -- 7 bump allocations (`mCur0`, `mNxt0`, `eCur0`, `eNxt0`, `cArr`, `tr`, `negInvK`)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar1.clearRetired, _, ArenaState.Wf.clearRetired har1Wf, fperm% hmFrame, ?_⟩
    dsimp only; intro mCur0 m1 hRes1
    obtain ⟨ar2, d1, hwf2, har2Eq, hd1Z, hd1Nz, hmS1⟩ :=
      fmpq_mat_arena_alloc_step (ArenaState.Wf.clearRetired har1Wf) hal24 hRes1
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar2, _, hwf2, fperm% hmS1, ?_⟩
    dsimp only; intro mNxt0 m2 hRes2
    obtain ⟨ar3, d2, hwf3, har3Eq, hd2Z, hd2Nz, hmS2⟩ := fmpq_mat_arena_alloc_step hwf2 hal24 hRes2
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar3, _, hwf3, fperm% hmS2, ?_⟩
    dsimp only; intro eCur0 m3 hRes3
    obtain ⟨ar4, d3, hwf4, har4Eq, hd3Z, hd3Nz, hmS3⟩ := fmpq_mat_arena_alloc_step hwf3 halNN hRes3
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar4, _, hwf4, fperm% hmS3, ?_⟩
    dsimp only; intro eNxt0 m4 hRes4
    obtain ⟨ar5, d4, hwf5, har5Eq, hd4Z, hd4Nz, hmS4⟩ := fmpq_mat_arena_alloc_step hwf4 halNN hRes4
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar5, _, hwf5, fperm% hmS4, ?_⟩
    dsimp only; intro cArr m5 hRes5
    obtain ⟨ar6, d5, hwf6, har6Eq, hd5Z, hd5Nz, hmS5⟩ := fmpq_mat_arena_alloc_step hwf5 halN1 hRes5
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar6, _, hwf6, fperm% hmS5, ?_⟩
    dsimp only; intro tr m6 hRes6
    obtain ⟨ar7, d6, hwf7, har7Eq, hd6Z, hd6Nz, hmS6⟩ := fmpq_mat_arena_alloc_step hwf6 hal16 hRes6
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar7, _, hwf7, fperm% hmS6, ?_⟩
    dsimp only; intro negInvK m7 hRes7
    obtain ⟨ar8, d7, hwf8, har8Eq, hd7Z, hd7Nz, hmS7⟩ := fmpq_mat_arena_alloc_step hwf7 hal16 hRes7
    have hOom7 : wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar1.top)) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) m7 := by
      obtain ⟨hokRel, hCtx⟩ := fmpq_mat_charpoly_oom7_mem
        (ctx := ctx) (pool := pool) (arena := arena) (cp := cp) (oldHd := oldHd0)
        (st := st) (oldLen := oldLen0) (ws1 := ws1) (dCp1 := dCp1)
        (P := FmpqMatAt st mat M ⋆ R) (m7 := m7) hwf8
        har2Eq har3Eq har4Eq har5Eq har6Eq har7Eq har8Eq
        hd1Z hd1Nz hd2Z hd2Nz hd3Z (fun h => ⟨rfl, (hd3Nz h).2⟩)
        hd4Z (fun h => ⟨rfl, (hd4Nz h).2⟩) hd5Z (fun h => ⟨rfl, (hd5Nz h).2⟩)
        hd6Z hd6Nz hd7Z hd7Nz (fperm% hmS7)
      exact wp_ret_store_off hokRel
        ((hQ 0#64 st ar1 dCp1 _ (Or.inl rfl) hwf (PoolState.Extends.refl st) har1Wf
          hExtAr1 hCons1).2 rfl (fperm% hCtx))
    refine wp_join_group (ts := []) (fun _ m' => m' = m7)
      (fun _ _ m' hm' => by subst hm'; dsimp only [Blocks.get_here]; exact hOom7)
      (fun Joom hJoom => ?_)
    fbranch h1n h1nn; · exact hJoom () m7 rfl
    fbranch h2n h2nn; · exact hJoom () m7 rfl
    fbranch h3n h3nn; · exact hJoom () m7 rfl
    fbranch h4n h4nn; · exact hJoom () m7 rfl
    fbranch h5n h5nn; · exact hJoom () m7 rfl
    fbranch h6n h6nn; · exact hJoom () m7 rfl
    fbranch h7n h7nn; · exact hJoom () m7 rfl
    obtain ⟨rfl, hmCurEq⟩ := hd1Nz h1nn; obtain ⟨rfl, hmNxtEq0⟩ := hd2Nz h2nn
    obtain ⟨rfl, heCurEq0⟩ := hd3Nz h3nn; obtain ⟨rfl, heNxtEq0⟩ := hd4Nz h4nn
    obtain ⟨rfl, hcArrEq0⟩ := hd5Nz h5nn; obtain ⟨rfl, htrEq0⟩ := hd6Nz h6nn
    obtain ⟨rfl, hnegEq0⟩ := hd7Nz h7nn
    have hmNxtEq : mNxt0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24) := by
      rw [hmNxtEq0, har2Eq]; rfl
    have heCurEq : eCur0 = ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24) := by
      rw [heCurEq0, har3Eq, har2Eq]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    have heNxtEq : eNxt0 =
      ar1.bufPtr + BitVec.ofNat 64 (ar1.top + 24 + 24 + 16 * (M.rows * M.rows)) := by
      rw [heNxtEq0, har4Eq, har3Eq, har2Eq]
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    have hcArrEq : cArr = ar1.bufPtr + BitVec.ofNat 64
        (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows)) := by
      rw [hcArrEq0, har5Eq, har4Eq, har3Eq, har2Eq]
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    have htrEq : tr = ar1.bufPtr + BitVec.ofNat 64
        (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows) +
          16 * (M.rows + 1)) := by
      rw [htrEq0, har6Eq, har5Eq, har4Eq, har3Eq, har2Eq]
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    have hnegEq : negInvK = ar1.bufPtr + BitVec.ofNat 64
        (ar1.top + 24 + 24 + 16 * (M.rows * M.rows) + 16 * (M.rows * M.rows) +
          16 * (M.rows + 1) + 16) := by
      rw [hnegEq0, har7Eq, har6Eq, har5Eq, har4Eq, har3Eq, har2Eq]
      simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
    -- Convert 7 regions and initialize `m_cur`, `m_nxt` headers
    let dM0 := fun k => inRange mCur0 24 k ∨ inRange eCur0 (16 * (M.rows * M.rows)) k
    let dN0 := fun k => inRange mNxt0 24 k ∨ inRange eNxt0 (16 * (M.rows * M.rows)) k
    obtain ⟨okC0, okC1, okC2, okN0, okN1, okN2, hMatNxt⟩ := fmpq_mat_charpoly_init_mats_mem
      (mCur0 := mCur0) (mNxt0 := mNxt0) (eCur0 := eCur0) (eNxt0 := eNxt0)
      (cArr := cArr) (tr := tr) (negInvK := negInvK) (n := M.rows) (m7 := m7)
      hnnLt hnLe (fperm% hmS7)
    have hOomMats : ∀ (stF : PoolState) (dA dB : BitVec 64 → Prop) (mF : Mem 64),
        stF.Wf → st.Extends stF → ((dA = dM0 ∧ dB = dN0) ∨ (dA = dN0 ∧ dB = dM0)) →
        (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ MemDom dA ⋆ MemDom dB ⋆
         BigRatSlotsAt cArr (M.rows + 1) ⋆ BigRat.Slot tr ⋆ BigRat.Slot negInvK ⋆
         WithDom (FmpqPolySlot cp) dCp1 ⋆ FmpqMatAt stF mat M ⋆ MemDom ar1.retired ⋆ R) mF →
        wp Γ Q X
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
           Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar1.top)) (Arg.var p.fst)
             (Expr.ret (Arg.imm 0, ()))) mF := by
      intro stF dA dB mF hwfF hExtF hSw hmF
      have hcF := fm_ctxPtrs_unpack (fperm% hmF : (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆
          _) mF)
      have hD5 := bigRatSlotsAt_to_memDom_sep (by omega : 16 * (M.rows + 1) ≤ 2 ^ 64)
        (fperm% hcF : (BigRatSlotsAt cArr (M.rows + 1) ⋆ _) mF)
      have hD6 := bigRatSlot_to_memDom_sep (fperm% hD5 : (BigRat.Slot tr ⋆ _) mF)
      have hD7 := bigRatSlot_to_memDom_sep (fperm% hD6 : (BigRat.Slot negInvK ⋆ _) mF)
      obtain ⟨hokRel, hmRel⟩ := fmpq_mat_charpoly_release7_mats
        (arena := arena) (dCur := dA) (dNxt := dB) (m := mF) hwf8
        har2Eq har3Eq har4Eq har5Eq har6Eq har7Eq har8Eq
        hmCurEq hmNxtEq heCurEq heNxtEq hcArrEq htrEq hnegEq
        (by rcases hSw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
            · exact Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩) (fperm% hD7)
      have hCtxF := fm_ctxPtrs_pack
        (m := storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) (fperm% hmRel)
      exact wp_ret_store_off hokRel
        ((hQ 0#64 stF ar1 dCp1 _ (Or.inl rfl) hwfF hExtF har1Wf hExtAr1 hCons1).2 rfl
          (fperm% hCtxF))
    fsteps_straight; refine wp_st okC0 ?_; fsteps_straight; refine wp_st okC1 ?_; fsteps_straight
    refine wp_st okC2 ?_; fsteps_straight; refine wp_st okN0 ?_; fsteps_straight
    refine wp_st okN1 ?_; fsteps_straight; refine wp_st okN2 ?_; fsteps_straight
    -- `fmpq_mat_set(m_cur, mat)`
    refine wp_call_spec hMatSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, M, M.rows, M.rows, dM0, _, hwf, by omega, by omega, by omega, by rw [← hsq]; omega,
      fperm% hMatNxt, ?_⟩
    dsimp only; intro rcSet mSet hrcSet
    have hrcSet1 : rcSet = 1#64 := by simpa [hsq] using hrcSet
    constructor
    · intro hrc1 hmSet; subst hrc1
      fbranch h0s hne0s; · exact absurd h0s (by decide)
      -- Split `c_arr[0..n]` into `c_arr[0..n-2]`, `c_arr[n-1]`, `c_arr[n]`
      have hcSplit : BigRatSlotsAt cArr (M.rows + 1) =
          (BigRatSlotsAt cArr (M.rows - 1) ⋆
           BigRat.Slot (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) ⋆
           BigRat.Slot (cArr + BitVec.ofNat 64 (16 * M.rows))) := by
        have hsum : M.rows + 1 = (M.rows - 1) + (1 + 1) := by omega
        conv =>
          lhs; rw [hsum, bigRatSlotsAt_add]
          arg 2; rw [bigRatSlotsAt_add]
          simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
        simp only [sep_assoc]
        have hptrS : cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + 16#64 =
            cArr + BitVec.ofNat 64 (16 * M.rows) := by
          change cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + BitVec.ofNat 64 16 = _
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        rw [hptrS]
      rw [hcSplit] at hmSet
      obtain ⟨hokCn1, hokCn2, hmCn⟩ := bigRat_slot_store (hn := 3#64) (hd := 3#64)
        (fperm% hmSet : (BigRat.Slot (cArr + BitVec.ofNat 64 (16 * M.rows)) ⋆ _) mSet)
      have hCnAt := bigRat_atRat_pack (st := st) (q := (1 : Rat))
        (m := storeMem (storeMem mSet i64 (cArr + BitVec.ofNat 64 (16 * M.rows)) 3#64)
          i64 (cArr + BitVec.ofNat 64 (16 * M.rows) + 8#64) 3#64)
        (BigInt.Denotes.one st) (BigInt.Denotes.one st) hmCn
      have hptrCn : cArr + BitVec.ofNat 64 M.rows * (16 : BitVec 64) =
          cArr + BitVec.ofNat 64 (16 * M.rows) := by
        change cArr + BitVec.ofNat 64 M.rows * 16#64 = _
        rw [bv64_ptr_add_mul16, hnNat]
      have hctxTr := fm_ctxPtrs_pack
        (m := storeMem (storeMem mSet i64 (cArr + BitVec.ofNat 64 (16 * M.rows)) 3#64)
          i64 (cArr + BitVec.ofNat 64 (16 * M.rows) + 8#64) 3#64) (fperm% hCnAt)
      fsteps_straight; rw [hptrCn]; refine wp_st_imm hokCn1 ?_; fsteps_straight; rw [hptrCn]
      refine wp_st_imm hokCn2 ?_; fsteps_straight
      -- `fmpq_mat_trace(ctx, tr, m_cur)`
      refine wp_call_spec hMatTrace ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar8, M, dM0, _, hwf, hwf8, hsq, fperm% hctxTr, ?_⟩
      dsimp only; intro rcTr stTr mTr hrcTr hwfTr hExtTr
      constructor
      · intro hrcTr1 hmTr; subst hrcTr1
        fbranch h0t hne0t; · exact absurd h0t (by decide)
        obtain ⟨tn, td, hdtn, hdtd, hmTrU⟩ := bigRat_atRat_unpack
          (fperm% hmTr : (BigRat.AtRat stTr tr (qMatTrace M) ⋆ _) mTr)
        have hldTn : loadVal mTr i64 tr = some tn := loadVal_cell64 (fperm% hmTrU)
        have hmTrCtx := fm_ctxPtrs_unpack
          (fperm% hmTrU : (FlintPolyCtxPtrs ctx pool arena stTr ar8 ⋆ _) mTr)
        fsteps_straight; refine wp_ld hldTn ?_; fsteps_straight
        -- `bi_neg(pool, tr->num)`
        refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨stTr, (BigRat.ofRat (qMatTrace M)).num, _, hwfTr, hdtn,
          fperm% hmTrCtx, ?_⟩
        dsimp only; intro negTr stNeg mNeg hwfNeg hExtTN hNegRes hmNeg
        have hExt0N := PoolState.Extends.trans hExtTr hExtTN
        fbranch hneg0 hnegNz
        · have h3 := hmNeg
          fsep_apply [fm_withDom_to_memDom_sep (D := dM0), fm_withDom_to_memDom_sep (D := dN0),
            bigRat_atRat_to_slot_sep (p := cArr + BitVec.ofNat 64 (16 * M.rows))] at h3
          have h4 : (BigRat.Slot tr ⋆ _) mNeg :=
            bigRat_atRat_to_slot_sep (bigRat_atRat_pack (st := stTr) (q := qMatTrace M) hdtn hdtd
              (fperm% h3 : (cell64 tr tn ⋆ cell64 (tr + 8#64) td ⋆ _) mNeg))
          have h5 : (BigRatSlotsAt cArr (M.rows + 1) ⋆
              (BigRat.Slot tr ⋆ BiPool.At pool stNeg ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               FlintArenaAt arena ar8 ⋆ MemDom dM0 ⋆ MemDom dN0 ⋆ BigRat.Slot negInvK ⋆
               WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ FmpqMatAt st mat M ⋆
               MemDom ar1.retired ⋆ R)) mNeg := by rw [hcSplit]; fperm h4
          have h6 := sep_mono (P' := FmpqMatAt stNeg mat M)
            (fun _ h => FmpqMatAt.mono hExt0N h)
            (fperm% h5 : (FmpqMatAt st mat M ⋆ _) mNeg)
          have h7 := withDom_mono_pred
            (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
            (fperm% h6 : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ _) mNeg)
          have h8 := fm_ctxPtrs_pack (m := mNeg) (fperm% h7)
          exact hOomMats stNeg dM0 dN0 mNeg hwfNeg hExt0N (Or.inl ⟨rfl, rfl⟩) (fperm% h8)
        · rcases hNegRes with h0 | hNegDen
          · exact absurd h0 hnegNz
          obtain ⟨hokN1, hldTd1, hokN2, hArrNeg⟩ := fmpq_mat_charpoly_neg_tr_mem
            (cArr := cArr) (tr := tr) (n := M.rows) (qTr := qMatTrace M) (mNeg := mNeg)
            hnPos hExt0N hExtTN hdtn hdtd hNegDen (fperm% hmNeg)
          have hCurN := sep_mono (P' := WithDom (FmpqMatAt stNeg mCur0 M) dM0)
            (fun _ h => fm_fmpqMatAt_withDom_mono hExtTN h)
            (fperm% hArrNeg : (WithDom (FmpqMatAt stTr mCur0 M) dM0 ⋆ _)
                (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) negTr)
                  i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + 8#64) td))
          have hMatN := sep_mono (P' := FmpqMatAt stNeg mat M)
            (fun _ h => FmpqMatAt.mono hExt0N h)
            (fperm% hCurN : (FmpqMatAt st mat M ⋆ _)
                (storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) negTr)
                  i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + 8#64) td))
          have hArr2 := fm_ctxPtrs_pack
            (m := storeMem (storeMem mNeg i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1))) negTr)
              i64 (cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) + 8#64) td) (fperm% hMatN)
          have hptrNm1 : cArr + (BitVec.ofNat 64 M.rows - (1 : BitVec 64)) * (16 : BitVec 64) =
              cArr + BitVec.ofNat 64 (16 * (M.rows - 1)) := by
            change cArr + (BitVec.ofNat 64 M.rows - 1#64) * 16#64 = _
            rw [bv64_ptr_add_mul16,
              BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnNat]; exact hnPos), hnNat]; rfl
          fsteps_straight; rw [hptrNm1]; refine wp_st hokN1 ?_; fsteps_straight
          refine wp_ld hldTd1 ?_; fsteps_straight; rw [hptrNm1]; refine wp_st hokN2 ?_
          fsteps_straight
          -- Chain: Faddeev-LeVerrier loop → LCM loop → Scaling + Canonicalise + Release7!
          refine fmpq_mat_charpoly_fl_loop_wp hBrAdd hBrMul hFromI64 hMatMul hMatTrace
            (ctx := ctx) (pool := pool) (arena := arena) (savedTop := BitVec.ofNat 64 ar1.top)
            (mat := mat) (mCur0 := mCur0) (mNxt0 := mNxt0) (cArr := cArr) (tr := tr)
            (negInvK := negInvK) (st := stNeg) (ar8 := ar8) (M := M) (dM0 := dM0) (dN0 := dN0)
            (R := WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ MemDom ar1.retired ⋆ R)
            (Q := Q) (X := X)
            hwfNeg hwf8 hMwf hsq hnPos hnLe
            (fun stF dA dB mF hwfF hExtNF hSw hmF => by
              have hSlot := withDom_mono_pred
                (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
                (fperm% hmF : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆
                  _) mF)
              exact hOomMats stF dA dB mF hwfF (PoolState.Extends.trans hExt0N hExtNF) hSw
                (fperm% hSlot))
            ?_ (fperm% hArr2)
          intro stFL cs dA dB mFL hwfFL hExtNFL hcsLen hcsEq hSw hmFL
          exact fmpq_mat_charpoly_post_fl_wp hGcd hDivMod hMul hCanon
            (ctx := ctx) (pool := pool) (arena := arena) (cp := cp) (mat := mat)
            (oldHd := oldHd0) (oldLen := oldLen0) (dA := dA) (dB := dB) (R := R) (mFL := mFL)
            hwfFL (PoolState.Extends.trans hExt0N hExtNFL) har1Wf hExtAr1 hCons1 hwf8
            hnPos hnLe hcsLen hcsEq hws1Ge
            har2Eq har3Eq har4Eq har5Eq har6Eq har7Eq har8Eq
            hmCurEq hmNxtEq heCurEq heNxtEq hcArrEq htrEq hnegEq
            (by rcases hSw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
                · exact Or.inr ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩)
            (fun stF mF hwfF hExtF hmF => hOomMats stF dA dB mF hwfF hExtF hSw hmF)
            (fperm% hmFL) hQ
      · intro hrcTr0 hmTr; subst hrcTr0
        have h1 := fm_withDom_to_memDom_sep
          (fperm% hmTr : (WithDom (FmpqMatAt stTr mCur0 M) dM0 ⋆ _) mTr)
        have h2 := fm_withDom_to_memDom_sep
          (fperm% h1 : (WithDom (FmpqMatSlot mNxt0 M.rows M.rows) dN0 ⋆ _) mTr)
        have h3 := bigRat_atRat_to_slot_sep
          (fperm% h2 : (BigRat.AtRat st (cArr + BitVec.ofNat 64 (16 * M.rows)) 1 ⋆
            _) mTr)
        have h4 : (BigRatSlotsAt cArr (M.rows + 1) ⋆
            (FlintPolyCtxPtrs ctx pool arena stTr ar8 ⋆ BigRat.Slot tr ⋆ MemDom dM0 ⋆ MemDom dN0 ⋆
             BigRat.Slot negInvK ⋆ WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆
             FmpqMatAt st mat M ⋆ MemDom ar1.retired ⋆ R)) mTr := by
               rw [hcSplit]; fperm h3
        have h5 := sep_mono (P' := FmpqMatAt stTr mat M)
          (fun _ h => FmpqMatAt.mono hExtTr h)
          (fperm% h4 : (FmpqMatAt st mat M ⋆ _) mTr)
        have h6 := withDom_mono_pred
          (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
          (fperm% h5 : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 ws1) dCp1 ⋆ _) mTr)
        fbranch h0t hne0t
        · exact hOomMats stTr dM0 dN0 mTr hwfTr hExtTr (Or.inl ⟨rfl, rfl⟩) (fperm% h6)
        · exact absurd rfl hne0t
    · intro hrc0 _; exact absurd (hrc0.symm.trans hrcSet1) (by decide)
  · intro hrcF0 _ _ hmF; subst hrcF0
    fbranch h0f hne0f
    · have hSlot := withDom_mono_pred
        (fun _ h => fm_fmpqPolySlotCap_to_slot (fm_fmpqPolyBufAt_to_slotCap h))
        (fperm% hmF : (WithDom (FmpqPolyBufAt cp oldLen0 oldHd0 oldWs0) dCp ⋆ _) mF)
      have hCtx := fm_ctxPtrs_pack (m := mF) (fperm% hSlot)
      exact (hQ 0#64 st ar dCp mF (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dCp)).2 rfl (fperm% hCtx)
    · exact absurd rfl hne0f

/-- Exact Faddeev-LeVerrier characteristic polynomial WP soundness (`fmpq_mat_charpoly`). -/
theorem fmpq_mat_charpoly_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hFit : Γ.Has "fmpq_mat_poly_fit_length" fmpqMatPolyFitLengthSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    (hMatSet : Γ.Has "fmpq_mat_set" fmpqMatSetSpec)
    (hMatMul : Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec)
    (hMatTrace : Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec) (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec) :
    ∀ xs m Q X, fmpqMatCharpolySpec xs m Q X → Func.wp Γ fmpq_mat_charpoly.body xs m Q X := by
  rintro ⟨ctx, cp, mat, ⟨⟩⟩ m Q X ⟨st, ar, M, dCp, R, hwf, harWf, hsq, hm, hQ⟩
  obtain ⟨pool, arena, hmP⟩ := fm_ctxAt_to_ptrs
    (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  refine fmpq_mat_charpoly_ptrs_wp Γ hAlloc hFit hCanon hMatSet hMatMul hMatTrace hFromI64 hNeg
    hMul hDivMod hGcd hBrAdd hBrMul (pool := pool) (arena := arena) (dCp := dCp) (R := R)
    hwf harWf hsq (fperm% hmP) ?_
  intro rc st' ar' dCp' m' hrc hwf' hExt har' hExtAr hCons
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · have h := fm_ctxPtrs_to_at (fperm% hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
      (WithDom (FmpqPolyAt st' cp (charpoly M)) dCp' ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    exact (hQ rc st' ar' dCp' m' hrc hwf' hExt har' hExtAr hCons).1 h1 (fperm% h)
  · have h := fm_ctxPtrs_to_at (fperm% hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
      (WithDom (FmpqPolySlot cp) dCp' ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    exact (hQ rc st' ar' dCp' m' hrc hwf' hExt har' hExtAr hCons).2 h0 (fperm% h)

/-- Calcium-dependency `CaPolyCtxPtrs`-preserving WP soundness for `fmpq_mat_charpoly`. -/
theorem fmpq_mat_charpoly_ca_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hFit : Γ.Has "fmpq_mat_poly_fit_length" fmpqMatPolyFitLengthSpec)
    (hCanon : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec)
    (hMatSet : Γ.Has "fmpq_mat_set" fmpqMatSetSpec)
    (hMatMul : Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec)
    (hMatTrace : Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) (hNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec) (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec) :
    ∀ xs m Q X, CaDeps.fmpqMatCharpolyCtxSpec xs m Q X →
      Func.wp Γ fmpq_mat_charpoly.body xs m Q X := by
  rintro ⟨ctx, cp, mat, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, M, R, hwf, harWf, hMwf, hsq, hm, hQ⟩
  have hCp := charpoly_isCharpoly hMwf hsq
  change (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyEmptySlot cp ⋆
    FmpqMatAt st mat M ⋆ R) m at hm
  have hmSlot : (FmpqPolySlot cp ⋆ (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      FmpqMatAt st mat M ⋆ R)) m :=
    sep_mono (P := FmpqPolyEmptySlot cp) (P' := FmpqPolySlot cp)
      (fun _ ⟨cPtr, hd, hC⟩ => ⟨0, cPtr, hd, 0, [], Nat.le_refl _, rfl, by omega,
        by simp only [array64]; fperm! hC⟩) (fperm% hm)
  obtain ⟨dCp, hmDom⟩ := withDom_intro hmSlot
  refine fmpq_mat_charpoly_ptrs_wp Γ hAlloc hFit hCanon hMatSet hMatMul hMatTrace hFromI64 hNeg
    hMul hDivMod hGcd hBrAdd hBrMul (pool := pool) (arena := arena) (dCp := dCp) (R := R)
    hwf harWf hsq (fperm% hmDom) ?_
  intro rc st' ar' dCp' m' hrc hwf' hExt har' hExtAr _
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · have h := withDom_elim
      (fperm% hm' : (WithDom (FmpqPolyAt st' cp (charpoly M)) dCp' ⋆
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    refine (hQ rc st' ar' (charpoly M) m' hrc ⟨hwf', hExt, har', hExtAr⟩).1 h1 rfl
      hCp.2.2.1 hCp.2.2.2.1 ?_
    change (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' cp (charpoly M) ⋆
      FmpqMatAt st' mat M ⋆ R) m'; fperm h
  · have h := withDom_elim (fperm% hm' : (WithDom (FmpqPolySlot cp) dCp' ⋆
      (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqMatAt st' mat M ⋆ R)) m')
    refine (hQ rc st' ar' [] m' hrc ⟨hwf', hExt, har', hExtAr⟩).2 h0 ?_
    change (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot cp ⋆
      FmpqMatAt st' mat M ⋆ R) m'; fperm h

#assert_std3 fmpq_mat_charpoly_wp
#assert_std3 fmpq_mat_charpoly_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
