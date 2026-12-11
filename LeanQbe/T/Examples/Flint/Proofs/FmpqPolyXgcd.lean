/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyXgcdBase
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `fmpq_poly_xgcd`

Verifies `fmpq_poly_xgcd` (`21` in `Flint/Src/FmpqPoly.lean`) against `fmpqPolyXgcdCapSpec`
(optional outputs `g, s, t`, exact zero-realloc bounds via `FmpqPolyMath.qPolyXgcd_step`, and
exact Bézout + monic GCD postcondition via `qPolyXgcd_finish`).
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
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem qp_xgcd_set_den_to_lc {st : PoolState} {p : BitVec 64} {R0 : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hR0ne : R0 ≠ []) (hm : (WithDom (FmpqPolyAtCap st p R0 alloc) dP ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr lcNumH lcDenH : BitVec 64),
      0 < den ∧ zPolyIsNormal cs ∧ cs ≠ [] ∧ R0 = qPolyOfZPoly cs den ∧
      cs.getD (cs.length - 1) 0 ≠ 0 ∧
      BigInt.Denotes st lcNumH (cs.getD (cs.length - 1) 0) ∧
      BigInt.Denotes st lcDenH (den : Int) ∧
      ((den : Int) : Rat) / (cs.getD (cs.length - 1) 0 : Rat) = (1 : Rat) / qPolyLead R0 ∧
      qPolyNormalise (cs.map fun c : Int => (c : Rat) / (cs.getD (cs.length - 1) 0 : Rat)) =
        qPolyMakeMonic R0 ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) ∧
      loadVal m i64 (cPtr + (BitVec.ofNat 64 cs.length - 1) * 8#64) = some lcNumH ∧
      loadVal m i64 (p + 8#64) = some lcDenH ∧
      storeOk m i64 (p + 8#64) ∧
      (WithDom (FmpqPolyRawAtCap st p cs (cs.getD (cs.length - 1) 0) alloc) dP ⋆ R)
        (storeMem m i64 (p + 8#64) lcNumH) := by
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, _, _, hP, hPl, hlen, hal, hlt, hdenL, hdd,
    hdP, hflat⟩ := fmpqPolyAtCap_withDom_unpack hm
  have hcsNe : cs ≠ [] := fun h => hR0ne (by rw [hP, h]; rfl)
  have hcsPos : 1 ≤ cs.length := by cases cs with | nil => exact absurd rfl hcsNe | cons _ _ => simp
  have hlenNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm1Nat : (BitVec.ofNat 64 cs.length - 1).toNat = cs.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlenNat]; change 1 ≤ cs.length; omega),
      hlenNat]; rfl
  have hm1Lt : (BitVec.ofNat 64 cs.length - 1).toNat < (hs ++ tail).length := by
    rw [hm1Nat, List.length_append, hlen]; omega
  let lcNumH := (hs ++ tail)[(BitVec.ofNat 64 cs.length - 1).toNat]'hm1Lt
  have hlcDen : BigInt.Denotes st lcNumH (cs.getD (cs.length - 1) 0) := by
    dsimp only [lcNumH]; rw [List.getElem_append_left (by omega), list_getD_lt (by omega)]
    have h1 := BigIntListDenotes.getElem hdenL (cs.length - 1) (by omega) (by omega)
    have h2 : hs[(BitVec.ofNat 64 cs.length - 1).toNat]'(by omega) =
        hs[cs.length - 1]'(by omega) := by
      congr 1
    rw [h2]; exact h1
  have hlcNz : cs.getD (cs.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hn hcsNe
  have hinvEq : ((den : Int) : Rat) / (cs.getD (cs.length - 1) 0 : Rat) =
      (1 : Rat) / qPolyLead R0 := by
    have hR0n : qPolyIsNormal R0 := by rw [hP]; exact qPolyOfZPoly_isNormal cs den
    have hlast : qPolyLead R0 = R0.getD (R0.length - 1) 0 := by
      unfold qPolyLead; rw [← hR0n]; exact polyLastD_eq_getD R0 0 hR0ne
    rw [hlast, hP, qPolyOfZPoly_length hn hdp, qPolyOfZPoly_getD]
    have hdaR : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hlcR : (cs.getD (cs.length - 1) 0 : Rat) ≠ 0 := rat_intCast_ne_zero hlcNz
    rw [rat_intCast_natCast]; grind
  have hmonic :
      qPolyNormalise (cs.map fun c : Int => (c : Rat) / (cs.getD (cs.length - 1) 0 : Rat)) =
      qPolyMakeMonic R0 := by
    rw [hP]; exact (fmpq_poly_make_monic_raw hdp hn hcsNe).2
  obtain ⟨hstD, hm1⟩ := store_cell64 lcNumH
    (by framecalc using hflat : (cell64 (p + 8#64) hd ⋆ _) m)
  have hraw := fmpqPolyRawAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := lcNumH)
    (cs := cs) (den := cs.getD (cs.length - 1) 0) (hs := hs) (tail := tail) (alloc := alloc)
    (D := dP) (R := R) (m := storeMem m i64 (p + 8#64) lcNumH)
    hlcNz hlen hal hlt hdenL hlcDen hdP (by framecalc using hm1)
  exact ⟨cs, den, cPtr, lcNumH, hd, hdp, hn, hcsNe, hP, hlcNz, hlcDen, hdd, hinvEq, hmonic,
    loadVal_cell64 (by framecalc using hflat), loadVal_cell64 (by framecalc using hflat),
    qp_array64_load_idx hm1Lt (by framecalc using hflat),
    loadVal_cell64 (by framecalc using hflat), hstD, hraw⟩

private theorem qp_alloc_temp_chain_step {arena p : BitVec 64} {ar0 arK arN : ArenaState}
    {cap : Nat} {Pacc : Mem 64 → Prop} {dAcc : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (_har0Wf : ar0.Wf) (harNWf : arN.Wf)
    (hExt0K : ar0.clearRetired.Extends arK) (hExtKN : arK.Extends arN)
    (hcov : ∀ k, (dAcc k ∨ arK.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k)
    (hToDom : ∀ {R' : Mem 64 → Prop} {m' : Mem 64}, (Pacc ⋆ R') m' → (MemDom dAcc ⋆ R') m')
    (hRes : (p = 0#64 ∧ arK.Conserves arN (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arena arN ⋆ (Pacc ⋆ R)) m) ∨
      (p = arK.bufPtr + BitVec.ofNat 64 arK.top ∧ p ≠ 0#64 ∧
        arN = arK.bump (32 + 8 * cap) ∧
        (FlintArenaAt arena arN ⋆
         WithDom (FmpqPolySlotCap p cap) (inRange p (32 + 8 * cap)) ⋆ (Pacc ⋆ R)) m)) :
    ∃ (dP : BitVec 64 → Prop),
      ar0.clearRetired.Extends arN ∧
      (∀ k, ((dAcc k ∨ dP k) ∨ arN.retired k) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k) ∧
      (∀ {R' : Mem 64 → Prop} {m' : Mem 64},
        (((if p = 0#64 then emp else WithDom (FmpqPolySlotCap p cap) dP) ⋆ Pacc) ⋆ R') m' →
        (MemDom (fun k => dAcc k ∨ dP k) ⋆ R') m') ∧
      (p ≠ 0#64 → dP = inRange p (32 + 8 * cap)) ∧
      (FlintArenaAt arena arN ⋆
       (((if p = 0#64 then emp else WithDom (FmpqPolySlotCap p cap) dP) ⋆ Pacc) ⋆ R)) m := by
  have hExt0N := ArenaState.Extends.trans hExt0K hExtKN
  rcases hRes with ⟨rfl, hConsN, hmN⟩ | ⟨hpEq, hpNe, hEqN, hmN⟩
  · refine ⟨fun _ => False, hExt0N, fun k => ?_, fun {R'} {m'} hm' => ?_,
      fun h => absurd rfl h, by simp only [↓reduceIte]; framecalc using hmN⟩
    · have h1 := hcov k
      have h2 : (arN.retired k ↔ arK.retired k ∨ arK.Delta arN k) := by
        simpa [ArenaState.Conserves] using hConsN k
      have hd := ArenaState.Delta.trans hExt0K hExtKN harNWf k
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k ∨ arK.Delta arN k at hd
      grind
    · simp only [↓reduceIte] at hm'
      rw [memDom_congr (fun k => Iff.of_eq (or_false (dAcc k)))]
      exact hToDom (by framecalc using hm')
  · refine ⟨inRange p (32 + 8 * cap), hExt0N, fun k => ?_, fun {R'} {m'} hm' => ?_,
      fun _ => rfl, by simp only [hpNe, ↓reduceIte]; framecalc using hmN⟩
    · have h1 := hcov k
      have hd := ArenaState.Delta.trans hExt0K hExtKN harNWf k
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k ∨ arK.Delta arN k at hd
      have hret : arN.retired k ↔ arK.retired k := by rw [hEqN]; rfl
      have hdk : arK.Delta arN k ↔ inRange p (32 + 8 * cap) k := by
        rw [hEqN, hpEq]; simp [ArenaState.Delta, ArenaState.bump]
      grind
    · simp only [hpNe, ↓reduceIte] at hm'
      have h1 := withDom_toMemDom (by
        framecalc using hm' : (WithDom (FmpqPolySlotCap p cap) (inRange p (32 + 8 * cap)) ⋆ _) m')
      have h2 := hToDom (by framecalc using h1 : (Pacc ⋆ _) m')
      have h3 := memDom_merge
        (by framecalc using h2 : (MemDom dAcc ⋆ MemDom (inRange p (32 + 8 * cap)) ⋆ _) m')
      framecalc using h3

/-! ## 2. Modular `xgcd` Post-Loop & Main Loop WP Theorems -/

private abbrev xgcdPostLoopExpr (pool arena savedTop g s t r0 s0 t0 : Val i64) :
    Expr Val Cont [i64] :=
  Expr.load i64 (Arg.var r0) fun cR0 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r0, Arg.imm 16, ())) fun pl =>
  Expr.load i64 (Arg.var pl.fst) fun lenR0 =>
  Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var lenR0, Arg.imm 1, ())) fun pm1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pm1.fst, Arg.imm 8, ())) fun po =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cR0, Arg.var po.fst, ())) fun pa =>
  Expr.load i64 (Arg.var pa.fst) fun lcNum =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r0, Arg.imm 8, ())) fun pd1 =>
  Expr.load i64 (Arg.var pd1.fst) fun lcDen =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r0, Arg.imm 8, ())) fun pd2 =>
  Expr.store (Arg.var lcNum) (Arg.var pd2.fst)
    (Expr.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
        Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
      fun Jf =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_canonicalise"
        (Arg.var pool, Arg.var r0, ()) fun pr1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr1.fst, Arg.imm 0, ()))
        fun pz1 =>
      Expr.jnz (Arg.var pz1.fst) (Expr.jump Jf.fst ())
        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_scale_frac"
          (Arg.var pool, Arg.var s0, Arg.var lcDen, Arg.var lcNum, ()) fun pr2 =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr2.fst, Arg.imm 0, ()))
           fun pz2 =>
         Expr.jnz (Arg.var pz2.fst) (Expr.jump Jf.fst ())
           (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_scale_frac"
             (Arg.var pool, Arg.var t0, Arg.var lcDen, Arg.var lcNum, ()) fun pr3 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr3.fst, Arg.imm 0, ()))
              fun pz3 =>
            Expr.jnz (Arg.var pz3.fst) (Expr.jump Jf.fst ())
              (Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun pk1 =>
                  Expr.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun pk2 =>
                      Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun pk3 =>
                          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ()))
                            fun pt =>
                          Expr.store (Arg.var savedTop) (Arg.var pt.fst)
                            (Expr.ret (Arg.var pk3.fst, ())))
                          Blocks.nil)
                        fun J3 =>
                        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                            (Arg.var pk2.fst, Arg.imm 0, ()))
                          fun pok2 =>
                        Expr.jnz (Arg.var pok2.fst)
                          (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                              (Arg.var t, Arg.imm 0, ()))
                            fun pt0 =>
                           Expr.jnz (Arg.var pt0.fst)
                             (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                               (Arg.var arena, Arg.var t, Arg.var t0, ()) fun pst =>
                              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                (Arg.var pst.fst, Arg.imm 0, ())) fun pzt =>
                              Expr.jnz (Arg.var pzt.fst) (Expr.jump J3.fst (Arg.imm 0, ()))
                                (Expr.jump J3.fst (Arg.var pk2.fst, ())))
                             (Expr.jump J3.fst (Arg.var pk2.fst, ())))
                          (Expr.jump J3.fst (Arg.var pk2.fst, ()))) Blocks.nil)
                    fun J2 =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                        (Arg.var pk1.fst, Arg.imm 0, ()))
                      fun pok1 =>
                    Expr.jnz (Arg.var pok1.fst)
                      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                          (Arg.var s, Arg.imm 0, ()))
                        fun ps0 =>
                       Expr.jnz (Arg.var ps0.fst)
                         (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                           (Arg.var arena, Arg.var s, Arg.var s0, ()) fun pss =>
                          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                            (Arg.var pss.fst, Arg.imm 0, ())) fun pzs =>
                          Expr.jnz (Arg.var pzs.fst) (Expr.jump J2.fst (Arg.imm 0, ()))
                            (Expr.jump J2.fst (Arg.var pk1.fst, ())))
                         (Expr.jump J2.fst (Arg.var pk1.fst, ())))
                      (Expr.jump J2.fst (Arg.var pk1.fst, ()))) Blocks.nil)
                fun J1 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var g, Arg.imm 0, ()))
                  fun pg0 =>
                Expr.jnz (Arg.var pg0.fst)
                  (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                    (Arg.var arena, Arg.var g, Arg.var r0, ()) fun psg =>
                   Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                     (Arg.var psg.fst, Arg.imm 0, ())) fun pzg =>
                   Expr.jnz (Arg.var pzg.fst) (Expr.jump J1.fst (Arg.imm 0, ()))
                     (Expr.jump J1.fst (Arg.imm 1, ())))
                  (Expr.jump J1.fst (Arg.imm 1, ()))))))

private theorem xgcd_post_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {ctx pool arena g s t a b r0 s0 t0 : Val i64}
    {st stL : PoolState} {arFit arT : ArenaState} {A B R0 S0 T0 : FmpqPoly}
    {allocG allocS allocT allocA allocB cap : Nat}
    {dG dS dT dA dB dR0 dS0 dT0 dRest : BitVec 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64}
    (hwfL : stL.Wf) (hExt0L : st.Extends stL) (_harFit : arFit.Wf) (harT : arT.Wf)
    (hExtFT : arFit.clearRetired.Extends arT)
    (hcov : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) ∨ arT.retired k) ↔
      inRange (arFit.bufPtr + BitVec.ofNat 64 arFit.top) (arT.top - arFit.top) k)
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hR0 : qPolyIsNormal R0) (hR0ne : R0 ≠ [])
    (hS0 : qPolyIsNormal S0) (hT0 : qPolyIsNormal T0)
    (hbez : qPolyAdd (qPolyMul S0 A) (qPolyMul T0 B) = R0)
    (hcd : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ qPolyDivides d R0)
    (hS0le : S0.length ≤ B.length + 1) (hT0le : T0.length ≤ A.length + 1)
    (hFitG : g ≠ 0#64 → min A.length B.length ≤ allocG)
    (hFitS : s ≠ 0#64 → B.length + 1 ≤ allocS)
    (hFitT : t ≠ 0#64 → A.length + 1 ≤ allocT)
    (hml : (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ MemDom arFit.retired ⋆ MemDom dRest ⋆
      FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
      FmpqPolyOptSlotCap t allocT dT ⋆
      WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆
      WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆
      WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) ml)
    (hDone : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (FlintPolyCtxPtrs ctx pool arena st' arFit ⋆ FmpqPolyOptAtCap st' g G allocG dG ⋆
         FmpqPolyOptAtCap st' s S allocS dS ⋆ FmpqPolyOptAtCap st' t T allocT dT ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' arFit ⋆ FmpqPolyOptSlotCap g allocG dG ⋆
         FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdPostLoopExpr pool arena (BitVec.ofNat 64 arFit.top) g s t r0 s0 t0) ml := by
  have hReleaseFail : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arT ⋆ MemDom arFit.retired ⋆ MemDom dRest ⋆
       FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
       FmpqPolyOptSlotCap t allocT dT ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)) := by
    intro stF mF hwfF hExtF hmF
    have hU :=
      qp_ctxPtrs_unpack (by framecalc using hmF : (FlintPolyCtxPtrs ctx pool arena stF arT ⋆ _) mF)
    have h0 :=
      withDom_toMemDom (by framecalc using hU : (WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ _) mF)
    have h1 :=
      withDom_toMemDom (by framecalc using h0 : (WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ _) mF)
    have h2 :=
      withDom_toMemDom (by framecalc using h1 : (WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ _) mF)
    have hm1 := memDom_merge (by framecalc using h2 : (MemDom dT0 ⋆ MemDom dRest ⋆ _) mF)
    have hm2 := memDom_merge
      (by framecalc using hm1 : (MemDom dS0 ⋆ MemDom (fun k => dT0 k ∨ dRest k) ⋆ _) mF)
    have hm3 := memDom_merge
      (by framecalc using hm2 : (MemDom dR0 ⋆ MemDom (fun k => dS0 k ∨ dT0 k ∨ dRest k) ⋆ _) mF)
    obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := arFit) (arF := arT)
      (dDead := fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) (m := mF) harT
      hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (by framecalc using hm3)
    have hA' := qp_xgcd_atCap_mono hExtF (by framecalc using hmRel :
      (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
    have hB' := qp_xgcd_atCap_mono hExtF (by framecalc using hA' :
      (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
    have hC := qp_ctxPtrs_pack (by framecalc using hB' :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       FlintArenaAt arena arFit ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
    exact ⟨hstT, (hDone 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl (by framecalc using hC)⟩
  obtain ⟨cs0, den0, cR0, lcNumH, lcDenH, hdp0, _, _, _, hlcNz, hlcDen, hdd0, hinvEq, hmonic,
    hldC, hldL, hldLc, hldD, hstD, hraw0⟩ :=
    qp_xgcd_set_den_to_lc hR0ne
      (by framecalc using hml : (WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆ _) ml)
  obtain ⟨hxgcdSpec, hGlenLe⟩ := qPolyXgcd_finish hA hB hAne hBne hR0 hR0ne hbez hcd
  let G := qPolyMakeMonic R0
  let S := qPolyScale ((1 : Rat) / qPolyLead R0) S0
  let T := qPolyScale ((1 : Rat) / qPolyLead R0) T0
  have hSlen : S.length ≤ B.length + 1 := by
    have hinvNz : (1 : Rat) / qPolyLead R0 ≠ 0 := by have := qPolyLead_ne_zero hR0 hR0ne; grind
    rw [show S.length = S0.length from qp_xgcd_scale_len hS0 hinvNz]; exact hS0le
  have hTlen : T.length ≤ A.length + 1 := by
    have hinvNz : (1 : Rat) / qPolyLead R0 ≠ 0 := by have := qPolyLead_ne_zero hR0 hR0ne; grind
    rw [show T.length = T0.length from qp_xgcd_scale_len hT0 hinvNz]; exact hT0le
  dsimp only [xgcdPostLoopExpr]
  wp_unfold
  refine ⟨cR0, hldC, BitVec.ofNat 64 cs0.length, hldL, lcNumH, hldLc, lcDenH, hldD, hstD, ?_⟩
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (FlintPolyCtxPtrs ctx pool arena stF arT ⋆ MemDom arFit.retired ⋆ MemDom dRest ⋆
       FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
       FmpqPolyOptSlotCap t allocT dT ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf)
    (fun _ _ mf ⟨stF, hwfF, hExtF, hmf⟩ => by
      obtain ⟨hstT, hret⟩ := hReleaseFail hwfF hExtF hmf; wp_unfold; exact ⟨hstT, hret⟩)
    (fun Jf hJf => ?_)
  have hrawU := qp_ctxPtrs_unpack (by framecalc using hraw0 :
    (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ _) (storeMem ml i64 (r0 + 8#64) lcNumH))
  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, cs0, cs0.getD (cs0.length - 1) 0, cap, dR0, _, hwfL, by framecalc using hrawU, ?_⟩
  dsimp only; intro rc1 st1 m1 hrc1 hwf1 hExtL1
  have hExt01 := PoolState.Extends.trans hExt0L hExtL1
  constructor
  · intro _ hm1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [hmonic] at hm1
    have hm1S := qp_xgcd_atCap_mono hExtL1
      (by framecalc using hm1 : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) m1)
    refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, S0, (den0 : Int), cs0.getD (cs0.length - 1) 0, cap, dS0, _, hwf1,
      BigInt.Denotes.mono hExtL1 hdd0, BigInt.Denotes.mono hExtL1 hlcDen,
      by framecalc using hm1S, ?_⟩
    dsimp only; intro rc2 st2 m2 hrc2 hwf2 hExt12
    have hExt02 := PoolState.Extends.trans hExt01 hExt12
    have hExtL2 := PoolState.Extends.trans hExtL1 hExt12
    constructor
    · intro _ _ hm2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      rw [hinvEq] at hm2
      have hm2T := qp_xgcd_atCap_mono hExtL2
        (by framecalc using hm2 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) m2)
      refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, T0, (den0 : Int), cs0.getD (cs0.length - 1) 0, cap, dT0, _, hwf2,
        BigInt.Denotes.mono hExtL2 hdd0, BigInt.Denotes.mono hExtL2 hlcDen,
        by framecalc using hm2T, ?_⟩
      dsimp only; intro rc3 st3 m3 hrc3 hwf3 hExt23
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      constructor
      · intro _ _ hm3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [hinvEq] at hm3
        have hm3R0 := qp_xgcd_atCap_mono (PoolState.Extends.trans hExt12 hExt23)
          (by framecalc using hm3 : (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ _) m3)
        have hm3S0 := qp_xgcd_atCap_mono hExt23
          (by framecalc using hm3R0 : (WithDom (FmpqPolyAtCap st2 s0 S cap) dS0 ⋆ _) m3)
        -- Optional commits g := r0, s := s0, t := t0 with ok flag
        refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun ok1 mG =>
          (ok1 = 0#64 ∨ ok1 = 1#64) ∧
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
           FlintArenaAt arena arT ⋆ MemDom arFit.retired ⋆ MemDom dRest ⋆
           (if ok1 = 1#64 then FmpqPolyOptAtCap st3 g G allocG dG
            else FmpqPolyOptSlotCap g allocG dG) ⋆
           FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
           WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆ WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
           WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆
           WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mG)
          (fun _ ok1 mG ⟨hok1, hmG⟩ => ?_) (fun J1 hJ1 => ?_)
        · wp_unfold
          refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun ok2 mS =>
            (ok2 = 0#64 ∨ ok2 = 1#64) ∧
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
             FlintArenaAt arena arT ⋆ MemDom arFit.retired ⋆ MemDom dRest ⋆
             (if ok2 = 1#64 then FmpqPolyOptAtCap st3 g G allocG dG
              else FmpqPolyOptSlotCap g allocG dG) ⋆
             (if ok2 = 1#64 then FmpqPolyOptAtCap st3 s S allocS dS
              else FmpqPolyOptSlotCap s allocS dS) ⋆
             FmpqPolyOptSlotCap t allocT dT ⋆
             WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆
             WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
             WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆
             WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mS)
            (fun _ ok2 mS ⟨hok2, hmS⟩ => ?_) (fun J2 hJ2 => ?_)
          · wp_unfold
            refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun ok3 mT =>
              (ok3 = 0#64 ∨ ok3 = 1#64) ∧
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
               FlintArenaAt arena arT ⋆ MemDom arFit.retired ⋆ MemDom dRest ⋆
               (if ok3 = 1#64 then FmpqPolyOptAtCap st3 g G allocG dG
                else FmpqPolyOptSlotCap g allocG dG) ⋆
               (if ok3 = 1#64 then FmpqPolyOptAtCap st3 s S allocS dS
                else FmpqPolyOptSlotCap s allocS dS) ⋆
               (if ok3 = 1#64 then FmpqPolyOptAtCap st3 t T allocT dT
                else FmpqPolyOptSlotCap t allocT dT) ⋆
               WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆
               WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆
               WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mT)
              (fun _ ok3 mT ⟨hok3, hmT⟩ => ?_) (fun J3 hJ3 => ?_)
            · -- Release all 11 temps and return ok3
              have h0 := withDom_toMemDom
                (by framecalc using hmT : (WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆ _) mT)
              have h1 := withDom_toMemDom
                (by framecalc using h0 : (WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆ _) mT)
              have h2 := withDom_toMemDom
                (by framecalc using h1 : (WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆ _) mT)
              have hm1 := memDom_merge (by framecalc using h2 : (MemDom dT0 ⋆ MemDom dRest ⋆ _) mT)
              have hm2 := memDom_merge
                (by framecalc using hm1 : (MemDom dS0 ⋆ MemDom (fun k => dT0 k ∨ dRest k) ⋆ _) mT)
              have hm3 := memDom_merge (by framecalc using hm2 :
                (MemDom dR0 ⋆ MemDom (fun k => dS0 k ∨ dT0 k ∨ dRest k) ⋆ _) mT)
              obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := arFit) (arF := arT)
                (dDead := fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) (m := mT) harT
                hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (by framecalc using hm3)
              have hA' := qp_xgcd_atCap_mono hExt03 (by framecalc using hmRel :
                (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _)
                (storeMem mT i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
              have hB' := qp_xgcd_atCap_mono hExt03 (by framecalc using hA' :
                (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _)
                (storeMem mT i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
              have hC := qp_ctxPtrs_pack (by framecalc using hB' :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
                 FlintArenaAt arena arFit ⋆ _)
                (storeMem mT i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
              wp_unfold; refine ⟨hstT, ?_⟩
              rcases hok3 with rfl | rfl
              · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hC
                exact (hDone 0#64 st3 _ (Or.inl rfl) hwf3 hExt03).2 rfl (by framecalc using hC)
              · simp only [↓reduceIte] at hC
                exact (hDone 1#64 st3 _ (Or.inr rfl) hwf3 hExt03).1 rfl G S T hxgcdSpec
                  (by framecalc using hC)
            · fbranch hok2Nz hok2Z
              · have hok2Eq : ok2 = 1#64 := hok2.resolve_left hok2Nz
                subst hok2Eq; simp only [↓reduceIte] at hmS
                fbranch htNz ht0
                · have htNe : t ≠ 0#64 := htNz
                  rw [qp_xgcd_optSlot_some htNe] at hmS
                  have hneTT0 : t ≠ t0 := qp_xgcd_slot_at_ne (m := mS) (by framecalc using hmS)
                  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                  refine ⟨st3, arT, T, allocT, cap, dT, dT0,
                    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
                     MemDom arFit.retired ⋆ MemDom dRest ⋆
                     FmpqPolyOptAtCap st3 g G allocG dG ⋆ FmpqPolyOptAtCap st3 s S allocS dS ⋆
                     WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆
                     WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
                     WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                     WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R),
                    hwf3, harT, ?_, ?_⟩
                  · unfold FmpqPolyUnaryCapPre; simp only [hneTT0, ↓reduceIte]; framecalc using hmS
                  dsimp only; intro rcSt arSt alSt dSt mSt hrcSt harSt _ _ hNoRSt
                  obtain ⟨h1, h2, h3⟩ := hNoRSt (by have := hFitT htNe; omega)
                  rw [h1, h2, h3]
                  constructor
                  · intro _ hmSt; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmSt
                    simp only [hneTT0, ↓reduceIte] at hmSt
                    refine hJ3 1#64 mSt ⟨Or.inr rfl, ?_⟩
                    simp only [↓reduceIte]; rw [qp_xgcd_optAt_some htNe]
                    framecalc using hmSt
                  · intro _ hmSt; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmSt
                    simp only [hneTT0, ↓reduceIte] at hmSt
                    have hgs := qp_xgcd_optAt_to_slot
                      (by framecalc using hmSt : (FmpqPolyOptAtCap st3 g G allocG dG ⋆ _) mSt)
                    have hss := qp_xgcd_optAt_to_slot
                      (by framecalc using hgs : (FmpqPolyOptAtCap st3 s S allocS dS ⋆ _) mSt)
                    refine hJ3 0#64 mSt ⟨Or.inl rfl, ?_⟩
                    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                    rw [qp_xgcd_optSlot_some htNe]; framecalc using hss
                · subst ht0; refine hJ3 1#64 mS ⟨Or.inr rfl, ?_⟩
                  simp only [↓reduceIte]
                  rw [← qp_xgcd_opt_null (p := 0) (st := st3) (P := T) rfl]
                  framecalc using hmS
              · subst hok2Z; simp only [show (0 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmS
                exact hJ3 0#64 mS ⟨Or.inl rfl,
                  by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmS⟩
          · fbranch hok1Nz hok1Z
            · have hok1Eq : ok1 = 1#64 := hok1.resolve_left hok1Nz
              subst hok1Eq; simp only [↓reduceIte] at hmG
              fbranch hsNz hs0
              · have hsNe : s ≠ 0#64 := hsNz
                rw [qp_xgcd_optSlot_some hsNe] at hmG
                have hneSS0 : s ≠ s0 := qp_xgcd_slot_at_ne (m := mG) (by framecalc using hmG)
                refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, arT, S, allocS, cap, dS, dS0,
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
                   MemDom arFit.retired ⋆ MemDom dRest ⋆
                   FmpqPolyOptAtCap st3 g G allocG dG ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
                   WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆
                   WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆
                   WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                   WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R),
                  hwf3, harT, ?_, ?_⟩
                · unfold FmpqPolyUnaryCapPre; simp only [hneSS0, ↓reduceIte]; framecalc using hmG
                dsimp only; intro rcSs arSs alSs dSs mSs hrcSs harSs _ _ hNoRSs
                obtain ⟨h1, h2, h3⟩ := hNoRSs (by have := hFitS hsNe; omega)
                rw [h1, h2, h3]
                constructor
                · intro _ hmSs; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                  unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmSs
                  simp only [hneSS0, ↓reduceIte] at hmSs
                  refine hJ2 1#64 mSs ⟨Or.inr rfl, ?_⟩
                  simp only [↓reduceIte]; rw [qp_xgcd_optAt_some hsNe]
                  framecalc using hmSs
                · intro _ hmSs; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                  unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmSs
                  simp only [hneSS0, ↓reduceIte] at hmSs
                  have hgs := qp_xgcd_optAt_to_slot
                    (by framecalc using hmSs : (FmpqPolyOptAtCap st3 g G allocG dG ⋆ _) mSs)
                  refine hJ2 0#64 mSs ⟨Or.inl rfl, ?_⟩
                  simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                  rw [qp_xgcd_optSlot_some hsNe]; framecalc using hgs
              · subst hs0; refine hJ2 1#64 mG ⟨Or.inr rfl, ?_⟩
                simp only [↓reduceIte]
                rw [← qp_xgcd_opt_null (p := 0) (st := st3) (P := S) rfl]; framecalc using hmG
            · subst hok1Z; simp only [show (0 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmG
              exact hJ2 0#64 mG ⟨Or.inl rfl,
                by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmG⟩
        · fbranch hgNz hg0
          · have hgNe : g ≠ 0#64 := hgNz
            rw [qp_xgcd_optSlot_some hgNe] at hm3S0
            have hneGR0 : g ≠ r0 := qp_xgcd_slot_at_ne (m := m3) (by framecalc using hm3S0)
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            refine ⟨st3, arT, G, allocG, cap, dG, dR0,
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
               MemDom arFit.retired ⋆ MemDom dRest ⋆
               FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
               WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆
               WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R),
              hwf3, harT, ?_, ?_⟩
            · unfold FmpqPolyUnaryCapPre; simp only [hneGR0, ↓reduceIte]; framecalc using hm3S0
            dsimp only; intro rcSg arSg alSg dSg mSg hrcSg harSg _ _ hNoRSg
            obtain ⟨h1, h2, h3⟩ := hNoRSg (by have := hFitG hgNe; dsimp only [G]; omega)
            rw [h1, h2, h3]
            constructor
            · intro _ hmSg; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmSg
              simp only [hneGR0, ↓reduceIte] at hmSg
              refine hJ1 1#64 mSg ⟨Or.inr rfl, ?_⟩
              simp only [↓reduceIte]; rw [qp_xgcd_optAt_some hgNe]
              framecalc using hmSg
            · intro _ hmSg; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmSg
              simp only [hneGR0, ↓reduceIte] at hmSg
              refine hJ1 0#64 mSg ⟨Or.inl rfl, ?_⟩
              simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
              rw [qp_xgcd_optSlot_some hgNe]; framecalc using hmSg
          · subst hg0; refine hJ1 1#64 m3 ⟨Or.inr rfl, ?_⟩
            simp only [↓reduceIte]
            rw [← qp_xgcd_opt_null (p := 0) (st := st3) (P := G) rfl]; framecalc using hm3S0
      · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have h0 := qp_xgcd_atCap_to_slot
          (by framecalc using hm3 : (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ _) m3)
        have h1 := qp_xgcd_atCap_to_slot
          (by framecalc using h0 : (WithDom (FmpqPolyAtCap st2 s0 S cap) dS0 ⋆ _) m3)
        have hC := qp_ctxPtrs_pack (by framecalc using h1 :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
           FlintArenaAt arena arT ⋆ _) m3)
        exact hJf () m3 ⟨st3, hwf3, hExt03, by framecalc using hC⟩
    · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have h0 := qp_xgcd_atCap_to_slot
        (by framecalc using hm2 : (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ _) m2)
      have h2 := qp_xgcd_atCap_to_slot
        (by framecalc using h0 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) m2)
      have hC := qp_ctxPtrs_pack (by framecalc using h2 :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
         FlintArenaAt arena arT ⋆ _) m2)
      exact hJf () m2 ⟨st2, hwf2, hExt02, by framecalc using hC⟩
  · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have h1 := qp_xgcd_atCap_to_slot
      (by framecalc using hm1 : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) m1)
    have h2 := qp_xgcd_atCap_to_slot
      (by framecalc using h1 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) m1)
    have hC := qp_ctxPtrs_pack (by framecalc using h2 :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
       FlintArenaAt arena arT ⋆ _) m1)
    exact hJf () m1 ⟨st1, hwf1, hExt01, by framecalc using hC⟩

private abbrev xgcdShiftExpr (arena savedTop loopTop r0 r1 r2 s0 s1 s2 t0 t1 t2 : Val i64)
    (Jnext : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
      Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
    fun Jf2 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
      (Arg.var arena, Arg.var r0, Arg.var r1, ()) fun pa1 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa1.fst, Arg.imm 0, ()))
      fun pza1 =>
    Expr.jnz (Arg.var pza1.fst) (Expr.jump Jf2.fst ())
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
        (Arg.var arena, Arg.var r1, Arg.var r2, ()) fun pa2 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa2.fst, Arg.imm 0, ()))
         fun pza2 =>
       Expr.jnz (Arg.var pza2.fst) (Expr.jump Jf2.fst ())
         (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
           (Arg.var arena, Arg.var s0, Arg.var s1, ()) fun pa3 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pa3.fst, Arg.imm 0, ()))
            fun pza3 =>
          Expr.jnz (Arg.var pza3.fst) (Expr.jump Jf2.fst ())
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
              (Arg.var arena, Arg.var s1, Arg.var s2, ()) fun pa4 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                 (Arg.var pa4.fst, Arg.imm 0, ())) fun pza4 =>
             Expr.jnz (Arg.var pza4.fst) (Expr.jump Jf2.fst ())
               (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                 (Arg.var arena, Arg.var t0, Arg.var t1, ()) fun pa5 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var pa5.fst, Arg.imm 0, ())) fun pza5 =>
                Expr.jnz (Arg.var pza5.fst) (Expr.jump Jf2.fst ())
                  (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                    (Arg.var arena, Arg.var t1, Arg.var t2, ()) fun pa6 =>
                   Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                       (Arg.var pa6.fst, Arg.imm 0, ())) fun pza6 =>
                   Expr.jnz (Arg.var pza6.fst) (Expr.jump Jf2.fst ())
                     (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
                      Expr.store (Arg.var loopTop) (Arg.var pt.fst) (Expr.jump Jnext ())))))))

private theorem xgcd_shift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena savedTop r0 r1 r2 s0 s1 s2 t0 t1 t2 : Val i64} {Jnext : Cont []}
    {st4 : PoolState} {arT : ArenaState} {R1 R2 S1 S2 T1 T2 : FmpqPoly} {cap : Nat}
    {dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 : BitVec 64 → Prop} {Rbg : Mem 64 → Prop} {m4 : Mem 64}
    (hwf4 : st4.Wf) (harT : arT.Wf)
    (hR1le : R1.length ≤ cap) (hR2le : R2.length ≤ cap)
    (hS1le : S1.length ≤ cap) (hS2le : S2.length ≤ cap)
    (hT1le : T1.length ≤ cap) (hT2le : T2.length ≤ cap)
    (hm4 : (FlintArenaAt arena arT ⋆
      WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆
      WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
      WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆
      WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
      WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg) m4)
    (hNext : ∀ {m' : Mem 64},
      (FlintArenaAt arena arT ⋆
       WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
       WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
       WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
       WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T2 cap) dT1 ⋆
       WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) m' → Jnext () m')
    (hFail : ∀ {mf : Mem 64},
      (FlintArenaAt arena arT ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
       WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
       WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
       WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) mf →
      storeOk mf i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mf i64 (arena + 8#64) savedTop)) :
    wp Γ Q X
      (xgcdShiftExpr arena savedTop (BitVec.ofNat 64 arT.top)
        r0 r1 r2 s0 s1 s2 t0 t1 t2 Jnext) m4 := by
  have hneR01 : r0 ≠ r1 := qp_xgcd_slot_at_ne (m := m4) (by framecalc using hm4)
  have hneR12 : r1 ≠ r2 := qp_xgcd_sep_ne (m := m4) (by framecalc using hm4)
  have hneS01 : s0 ≠ s1 := qp_xgcd_slot_at_ne (m := m4) (by framecalc using hm4)
  have hneS12 : s1 ≠ s2 := qp_xgcd_sep_ne (m := m4) (by framecalc using hm4)
  have hneT01 : t0 ≠ t1 := qp_xgcd_slot_at_ne (m := m4) (by framecalc using hm4)
  have hneT12 : t1 ≠ t2 := qp_xgcd_sep_ne (m := m4) (by framecalc using hm4)
  dsimp only [xgcdShiftExpr]
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    (FlintArenaAt arena arT ⋆
     WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
     WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
     WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
     WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
     WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) mf)
    (fun _ _ mf hmf => by wp_unfold; exact hFail hmf)
    (fun Jf2 hJf2 => ?_)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, arT, R1, cap, cap, dR0, dR1,
    (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
     WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆
     WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
     WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg), hwf4, harT, ?_, ?_⟩
  · unfold FmpqPolyUnaryCapPre; simp only [hneR01, ↓reduceIte]; framecalc using hm4
  dsimp only; intro _ _ _ _ m5 _ _ _ _ hN1; obtain ⟨h1, h2, h3⟩ := hN1 hR1le; rw [h1, h2, h3]
  constructor
  · intro _ hm5; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm5; simp only [hneR01, ↓reduceIte] at hm5
    have hm5s := qp_xgcd_atCap_to_slot
      (by framecalc using hm5 : (WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆ _) m5)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, arT, R2, cap, cap, dR1, dR2,
      (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆
       WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
       WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg), hwf4, harT, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hneR12, ↓reduceIte]; framecalc using hm5s
    dsimp only; intro _ _ _ _ m6 _ _ _ _ hN2; obtain ⟨h1, h2, h3⟩ := hN2 hR2le; rw [h1, h2, h3]
    constructor
    · intro _ hm6; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm6; simp only [hneR12, ↓reduceIte] at hm6
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st4, arT, S1, cap, cap, dS0, dS1,
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
         WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆
         WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
         WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg), hwf4, harT, ?_, ?_⟩
      · unfold FmpqPolyUnaryCapPre; simp only [hneS01, ↓reduceIte]; framecalc using hm6
      dsimp only; intro _ _ _ _ m7 _ _ _ _ hN3; obtain ⟨h1, h2, h3⟩ := hN3 hS1le; rw [h1, h2, h3]
      constructor
      · intro _ hm7; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm7
        simp only [hneS01, ↓reduceIte] at hm7
        have hm7s := qp_xgcd_atCap_to_slot
          (by framecalc using hm7 : (WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m7)
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨st4, arT, S2, cap, cap, dS1, dS2,
          (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
           WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
           WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
           WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg), hwf4, harT, ?_, ?_⟩
        · unfold FmpqPolyUnaryCapPre; simp only [hneS12, ↓reduceIte]; framecalc using hm7s
        dsimp only; intro _ _ _ _ m8 _ _ _ _ hN4; obtain ⟨h1, h2, h3⟩ := hN4 hS2le; rw [h1, h2, h3]
        constructor
        · intro _ hm8; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm8
          simp only [hneS12, ↓reduceIte] at hm8
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨st4, arT, T1, cap, cap, dT0, dT1,
            (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
             WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
             WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆
             WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg), hwf4, harT, ?_, ?_⟩
          · unfold FmpqPolyUnaryCapPre; simp only [hneT01, ↓reduceIte]; framecalc using hm8
          dsimp only; intro _ _ _ _ m9 _ _ _ _ hN5
          obtain ⟨h1, h2, h3⟩ := hN5 hT1le; rw [h1, h2, h3]
          constructor
          · intro _ hm9; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm9
            simp only [hneT01, ↓reduceIte] at hm9
            have hm9s := qp_xgcd_atCap_to_slot
              (by framecalc using hm9 : (WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆ _) m9)
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            refine ⟨st4, arT, T2, cap, cap, dT1, dT2,
              (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆
               WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
               WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆
               WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆
               WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆
               WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆ Rbg), hwf4, harT, ?_, ?_⟩
            · unfold FmpqPolyUnaryCapPre; simp only [hneT12, ↓reduceIte]; framecalc using hm9s
            dsimp only; intro _ _ _ _ m10 _ _ _ _ hN6
            obtain ⟨h1, h2, h3⟩ := hN6 hT2le; rw [h1, h2, h3]
            constructor
            · intro _ hm10; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm10
              simp only [hneT12, ↓reduceIte] at hm10
              obtain ⟨hstL, hm11⟩ := store_cell64 (BitVec.ofNat 64 arT.top)
                (by unfold FlintArenaAt at hm10; framecalc using hm10 :
                  (cell64 (arena + 8#64) (BitVec.ofNat 64 arT.top) ⋆ _) m10)
              have hm11Ar : (FlintArenaAt arena arT ⋆
                  (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆
                   WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                   WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆
                   WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
                   WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆
                   WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆
                   WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆
                   WithDom (FmpqPolyAtCap st4 t1 T2 cap) dT1 ⋆
                   WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg))
                  (storeMem m10 i64 (arena + 8#64) (BitVec.ofNat 64 arT.top)) := by
                unfold FlintArenaAt; framecalc using hm11
              have h1 := qp_xgcd_atCap_to_slot (by
                framecalc using hm11Ar : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _)
                  (storeMem m10 i64 (arena + 8#64) (BitVec.ofNat 64 arT.top)))
              have h2 := qp_xgcd_atCap_to_slot (by
                framecalc using h1 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _)
                  (storeMem m10 i64 (arena + 8#64) (BitVec.ofNat 64 arT.top)))
              have h3 := qp_xgcd_atCap_to_slot (by
                framecalc using h2 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _)
                  (storeMem m10 i64 (arena + 8#64) (BitVec.ofNat 64 arT.top)))
              exact ⟨hstL, hNext (by framecalc using h3)⟩
            · intro _ hm10; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm10
              simp only [hneT12, ↓reduceIte] at hm10
              have h1 := qp_xgcd_atCap_to_slot
                (by framecalc using hm10 : (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ _) m10)
              have h2 := qp_xgcd_atCap_to_slot
                (by framecalc using h1 : (WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆ _) m10)
              have h3 := qp_xgcd_atCap_to_slot
                (by framecalc using h2 : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _) m10)
              have h4 := qp_xgcd_atCap_to_slot
                (by framecalc using h3 : (WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m10)
              have h5 := qp_xgcd_atCap_to_slot
                (by framecalc using h4 : (WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ _) m10)
              have h6 := qp_xgcd_atCap_to_slot
                (by framecalc using h5 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _) m10)
              have h7 := qp_xgcd_atCap_to_slot
                (by framecalc using h6 : (WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆ _) m10)
              have h8 := qp_xgcd_atCap_to_slot
                (by framecalc using h7 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m10)
              exact hJf2 () m10 (by framecalc using h8)
          · intro _ hm9; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm9
            simp only [hneT01, ↓reduceIte] at hm9
            have h1 := qp_xgcd_atCap_to_slot
              (by framecalc using hm9 : (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ _) m9)
            have h2 := qp_xgcd_atCap_to_slot
              (by framecalc using h1 : (WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆ _) m9)
            have h3 := qp_xgcd_atCap_to_slot
              (by framecalc using h2 : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _) m9)
            have h4 := qp_xgcd_atCap_to_slot
              (by framecalc using h3 : (WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m9)
            have h5 := qp_xgcd_atCap_to_slot
              (by framecalc using h4 : (WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ _) m9)
            have h6 := qp_xgcd_atCap_to_slot
              (by framecalc using h5 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _) m9)
            have h7 := qp_xgcd_atCap_to_slot
              (by framecalc using h6 : (WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆ _) m9)
            have h8 := qp_xgcd_atCap_to_slot
              (by framecalc using h7 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m9)
            exact hJf2 () m9 (by framecalc using h8)
        · intro _ hm8; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm8
          simp only [hneS12, ↓reduceIte] at hm8
          have h1 := qp_xgcd_atCap_to_slot
            (by framecalc using hm8 : (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ _) m8)
          have h2 := qp_xgcd_atCap_to_slot
            (by framecalc using h1 : (WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆ _) m8)
          have h3 := qp_xgcd_atCap_to_slot
            (by framecalc using h2 : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _) m8)
          have h4 := qp_xgcd_atCap_to_slot
            (by framecalc using h3 : (WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m8)
          have h5 := qp_xgcd_atCap_to_slot
            (by framecalc using h4 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _) m8)
          have h6 := qp_xgcd_atCap_to_slot
            (by framecalc using h5 : (WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆ _) m8)
          have h7 := qp_xgcd_atCap_to_slot
            (by framecalc using h6 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m8)
          exact hJf2 () m8 (by framecalc using h7)
      · intro _ hm7; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm7
        simp only [hneS01, ↓reduceIte] at hm7
        have h1 := qp_xgcd_atCap_to_slot
          (by framecalc using hm7 : (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ _) m7)
        have h2 := qp_xgcd_atCap_to_slot
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆ _) m7)
        have h3 := qp_xgcd_atCap_to_slot
          (by framecalc using h2 : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _) m7)
        have h4 := qp_xgcd_atCap_to_slot
          (by framecalc using h3 : (WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m7)
        have h5 := qp_xgcd_atCap_to_slot
          (by framecalc using h4 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _) m7)
        have h6 := qp_xgcd_atCap_to_slot
          (by framecalc using h5 : (WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆ _) m7)
        have h7 := qp_xgcd_atCap_to_slot
          (by framecalc using h6 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m7)
        exact hJf2 () m7 (by framecalc using h7)
    · intro _ hm6; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm6; simp only [hneR12, ↓reduceIte] at hm6
      have h1 := qp_xgcd_atCap_to_slot
        (by framecalc using hm6 : (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ _) m6)
      have h2 := qp_xgcd_atCap_to_slot
        (by framecalc using h1 : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _) m6)
      have h3 := qp_xgcd_atCap_to_slot
        (by framecalc using h2 : (WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m6)
      have h4 := qp_xgcd_atCap_to_slot
        (by framecalc using h3 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _) m6)
      have h5 := qp_xgcd_atCap_to_slot
        (by framecalc using h4 : (WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆ _) m6)
      have h6 := qp_xgcd_atCap_to_slot
        (by framecalc using h5 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m6)
      exact hJf2 () m6 (by framecalc using h6)
  · intro _ hm5; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm5; simp only [hneR01, ↓reduceIte] at hm5
    have h1 := qp_xgcd_atCap_to_slot
      (by framecalc using hm5 : (WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆ _) m5)
    have h2 := qp_xgcd_atCap_to_slot
      (by framecalc using h1 : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _) m5)
    have h3 := qp_xgcd_atCap_to_slot
      (by framecalc using h2 : (WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m5)
    have h4 := qp_xgcd_atCap_to_slot
      (by framecalc using h3 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _) m5)
    have h5 := qp_xgcd_atCap_to_slot
      (by framecalc using h4 : (WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆ _) m5)
    have h6 := qp_xgcd_atCap_to_slot
      (by framecalc using h5 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m5)
    exact hJf2 () m5 (by framecalc using h6)

private abbrev xgcdLoopExpr (ctx pool arena savedTop loopTop g s t
    r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun Js => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r1, Arg.imm 16, ())) fun pl =>
      Expr.load i64 (Arg.var pl.fst) fun len1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var len1, Arg.imm 0, ()))
        fun pg =>
      Expr.jnz (Arg.var pg.fst)
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_divrem"
          (Arg.var ctx, Arg.var q, Arg.var r2, Arg.var r0, Arg.var r1, ()) fun pd =>
         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pd.fst, Arg.imm 0, ()))
           fun pzd =>
         Expr.jnz (Arg.var pzd.fst)
           (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
            Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ())))
           (Expr.group (sig := [[]])
             (fun _ => Blocks.cons (fun _ =>
               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
               Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ())))
               Blocks.nil)
             fun Jf1 =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_mul"
               (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var s1, ()) fun pm1 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                 (Arg.var pm1.fst, Arg.imm 0, ())) fun pz1 =>
             Expr.jnz (Arg.var pz1.fst) (Expr.jump Jf1.fst ())
               (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_sub"
                 (Arg.var ctx, Arg.var s2, Arg.var s0, Arg.var tmp, ()) fun ps1 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var ps1.fst, Arg.imm 0, ())) fun pz2 =>
                Expr.jnz (Arg.var pz2.fst) (Expr.jump Jf1.fst ())
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_mul"
                    (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var t1, ()) fun pm2 =>
                   Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                       (Arg.var pm2.fst, Arg.imm 0, ())) fun pz3 =>
                   Expr.jnz (Arg.var pz3.fst) (Expr.jump Jf1.fst ())
                     (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_sub"
                       (Arg.var ctx, Arg.var t2, Arg.var t0, Arg.var tmp, ()) fun ps2 =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                          (Arg.var ps2.fst, Arg.imm 0, ())) fun pz4 =>
                      Expr.jnz (Arg.var pz4.fst) (Expr.jump Jf1.fst ())
                        (xgcdShiftExpr arena savedTop loopTop
                          r0 r1 r2 s0 s1 s2 t0 t1 t2 Js.fst))))))
        (xgcdPostLoopExpr pool arena savedTop g s t r0 s0 t0)) Blocks.nil)
    fun Js => Expr.jump Js.fst ()

private def XgcdLoopInv (ctx pool arena g s t a b
    r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64)
    (st0 : PoolState) (arFit arT : ArenaState) (A B : FmpqPoly)
    (allocG allocS allocT allocA allocB cap : Nat)
    (dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (mu : Nat) (m : Mem 64) : Prop :=
  ∃ (stL : PoolState) (R0 R1 S0 S1 T0 T1 : FmpqPoly),
    stL.Wf ∧ st0.Extends stL ∧ R1.length = mu ∧
    qPolyIsNormal R0 ∧ qPolyIsNormal R1 ∧ R0 ≠ [] ∧
    qPolyIsNormal S0 ∧ qPolyIsNormal S1 ∧ qPolyIsNormal T0 ∧ qPolyIsNormal T1 ∧
    R0.length ≤ cap ∧ R1.length ≤ cap ∧
    (S0 = [] ∨ S0.length + R1.length ≤ B.length + 1) ∧
    (S1 = [] ∨ S1.length + R0.length ≤ B.length + 1) ∧
    (T0 = [] ∨ T0.length + R1.length ≤ A.length + 1) ∧
    (T1 = [] ∨ T1.length + R0.length ≤ A.length + 1) ∧
    qPolyAdd (qPolyMul S0 A) (qPolyMul T0 B) = R0 ∧
    qPolyAdd (qPolyMul S1 A) (qPolyMul T1 B) = R1 ∧
    (∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ (qPolyDivides d R0 ∧ qPolyDivides d R1)) ∧
    (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ MemDom arFit.retired ⋆
     FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
     FmpqPolyOptSlotCap t allocT dT ⋆
     WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆ WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆
     WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
     WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆
     WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
     WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆
     WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
     WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
     WithDom (FmpqPolyAtCap st0 a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st0 b B allocB) dB ⋆ R) m

private theorem xgcd_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s t a b r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64}
    {st : PoolState} {arFit arT : ArenaState} {A B : FmpqPoly}
    {allocG allocS allocT allocA allocB cap : Nat}
    {dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m0 : Mem 64} {mu0 : Nat}
    (harFit : arFit.Wf) (harT : arT.Wf) (hExtFT : arFit.clearRetired.Extends arT)
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcapDef : cap = A.length + B.length + 2)
    (hqNe : q ≠ 0#64) (hr2Ne : r2 ≠ 0#64)
    (hFitG : g ≠ 0#64 → min A.length B.length ≤ allocG)
    (hFitS : s ≠ 0#64 → B.length + 1 ≤ allocS)
    (hFitT : t ≠ 0#64 → A.length + 1 ≤ allocT)
    (hcov : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
        (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ arT.retired k) ↔
      inRange (arFit.bufPtr + BitVec.ofNat 64 arFit.top) (arT.top - arFit.top) k)
    (hm0 : XgcdLoopInv ctx pool arena g s t a b r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp
      st arFit arT A B allocG allocS allocT allocA allocB cap
      dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp R mu0 m0)
    (hDone : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (FlintPolyCtxPtrs ctx pool arena st' arFit ⋆ FmpqPolyOptAtCap st' g G allocG dG ⋆
         FmpqPolyOptAtCap st' s S allocS dS ⋆ FmpqPolyOptAtCap st' t T allocT dT ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' arFit ⋆ FmpqPolyOptSlotCap g allocG dG ⋆
         FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdLoopExpr ctx pool arena (BitVec.ofNat 64 arFit.top) (BitVec.ofNat 64 arT.top)
      g s t r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp) m0 := by
  let dRest : BitVec 64 → Prop := fun k =>
    dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k
  have hPackRest : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
       WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
       WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
       WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆ R') m' →
      (MemDom dRest ⋆ R') m' := by
    intro R' m' hm'
    have h1 := withDom_toMemDom
      (by framecalc using hm' : (WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ _) m')
    have h2 := withDom_toMemDom
      (by framecalc using h1 : (WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ _) m')
    have h3 := withDom_toMemDom
      (by framecalc using h2 : (WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ _) m')
    have h4 := withDom_toMemDom
      (by framecalc using h3 : (WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆ _) m')
    have h5 := withDom_toMemDom
      (by framecalc using h4 : (WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ _) m')
    have h6 := withDom_toMemDom
      (by framecalc using h5 : (WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ _) m')
    have h7 := withDom_toMemDom
      (by framecalc using h6 : (WithDom (FmpqPolySlotCap q cap) dQ ⋆ _) m')
    have h8 := withDom_toMemDom
      (by framecalc using h7 : (WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆ _) m')
    have m1 := memDom_merge (by framecalc using h8 : (MemDom dQ ⋆ MemDom dTmp ⋆ _) m')
    have m2 := memDom_merge
      (by framecalc using m1 : (MemDom dT2 ⋆ MemDom (fun k => dQ k ∨ dTmp k) ⋆ _) m')
    have m3 := memDom_merge
      (by framecalc using m2 : (MemDom dT1 ⋆ MemDom (fun k => dT2 k ∨ dQ k ∨ dTmp k) ⋆ _) m')
    have m4 := memDom_merge (by framecalc using m3 :
      (MemDom dS2 ⋆ MemDom (fun k => dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k) ⋆ _) m')
    have m5 := memDom_merge (by framecalc using m4 :
      (MemDom dS1 ⋆ MemDom (fun k => dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k) ⋆ _) m')
    have m6 := memDom_merge (by framecalc using m5 :
      (MemDom dR2 ⋆ MemDom (fun k => dS1 k ∨ dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k) ⋆ _) m')
    have m7 := memDom_merge (by framecalc using m6 :
      (MemDom dR1 ⋆ MemDom (fun k => dR2 k ∨ dS1 k ∨ dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k) ⋆ _) m')
    framecalc using m7
  have hFail11 : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arT ⋆ MemDom arFit.retired ⋆
       FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
       FmpqPolyOptSlotCap t allocT dT ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
       WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
       WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
       WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap q cap) dQ ⋆
       WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)) := by
    intro stF mF hwfF hExtF hmF
    have hR := hPackRest (m' := mF) (by framecalc using hmF)
    have hU :=
      qp_ctxPtrs_unpack (by framecalc using hR : (FlintPolyCtxPtrs ctx pool arena stF arT ⋆ _) mF)
    have h0 :=
      withDom_toMemDom (by framecalc using hU : (WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ _) mF)
    have h1 :=
      withDom_toMemDom (by framecalc using h0 : (WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ _) mF)
    have h2 :=
      withDom_toMemDom (by framecalc using h1 : (WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ _) mF)
    have m1 := memDom_merge (by framecalc using h2 : (MemDom dT0 ⋆ MemDom dRest ⋆ _) mF)
    have m2 := memDom_merge
      (by framecalc using m1 : (MemDom dS0 ⋆ MemDom (fun k => dT0 k ∨ dRest k) ⋆ _) mF)
    have m3 := memDom_merge
      (by framecalc using m2 : (MemDom dR0 ⋆ MemDom (fun k => dS0 k ∨ dT0 k ∨ dRest k) ⋆ _) mF)
    obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := arFit) (arF := arT)
      (dDead := fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) (m := mF) harT
      hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (by framecalc using m3)
    have hA' := qp_xgcd_atCap_mono hExtF (by framecalc using hmRel :
      (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
    have hB' := qp_xgcd_atCap_mono hExtF (by framecalc using hA' :
      (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
    have hC := qp_ctxPtrs_pack (by framecalc using hB' :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       FlintArenaAt arena arFit ⋆ _)
      (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 arFit.top)))
    exact ⟨hstT, (hDone 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl (by framecalc using hC)⟩
  dsimp only [xgcdLoopExpr]
  refine wp_loop_group (ts := []) (Inv := fun mu _ ml =>
    XgcdLoopInv ctx pool arena g s t a b r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp
      st arFit arT A B allocG allocS allocT allocA allocB cap
      dG dS dT dA dB dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp R mu ml) ?_ ?_
  · intro _J mu _ ml ih ⟨stL, R0, R1, S0, S1, T0, T1, hwfL, hExt0L, hmu, hR0n, hR1n, hR0ne,
      hS0n, hS1n, hT0n, hT1n, hR0le, hR1le, hS0d, hS1d, hT0d, hT1d, hbez0, hbez1, hcdL, hml⟩
    obtain ⟨cs1, _, _, _, _, _, _, _, _, _, _, hPl1, _, _, hlt1, _, _, _, hflat1⟩ :=
      fmpqPolyAtCap_withDom_unpack
        (by framecalc using hml : (WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆ _) ml)
    have hldL1 : loadVal ml i64 (r1 + 16#64) = some (BitVec.ofNat 64 cs1.length) :=
      loadVal_cell64 (by framecalc using hflat1)
    have hl1Nat : (BitVec.ofNat 64 cs1.length).toNat = R1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hPl1]
    wp_unfold; refine ⟨BitVec.ofNat 64 cs1.length, hldL1, ?_⟩
    fbranch hr1Pos hr1Zero
    · -- R1 ≠ []: one Euclidean Bézout step
      have hR1pos : 0 < R1.length := by rw [← hl1Nat]; exact hr1Pos
      have hR1ne : R1 ≠ [] := fun h => by rw [h] at hR1pos; simp at hR1pos
      -- 1. divrem(ctx, q, r2, r0, r1)
      refine wp_call_spec hDivrem ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, stL, arT, R0, R1, cap, cap, cap, cap, dQ, dR2, dR0, dR1,
        (MemDom arFit.retired ⋆ FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
         FmpqPolyOptSlotCap t allocT dT ⋆ WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆
         WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
         WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆
         WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R),
        hwfL, harT, ?_, ?_⟩
      · rw [qp_xgcd_optSlot_some hqNe, qp_xgcd_optSlot_some hr2Ne]; framecalc using hml
      dsimp only; intro rcD stD arD alQ alR2 dQ' dR2' mD hrcD hwfD hExtLD harD _ _ hNoRD
      have hExt0D := PoolState.Extends.trans hExt0L hExtLD
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        hNoRD (Or.inr (by split <;> omega)) (Or.inr (by split <;> omega))
      rw [h1, h2, h3, h4, h5]
      constructor
      · intro _ Qp R2 hdiv hmD; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [qp_xgcd_optAt_some hqNe, qp_xgcd_optAt_some hr2Ne] at hmD
        have hstep := qPolyXgcd_step hA hB hAne hBne hR0n hR1n hR1ne hS0n hS1n hT0n hT1n
          hdiv hbez0 hbez1 hcdL hS0d hS1d hT0d hT1d
        rcases hstep with ⟨hbez2, hcd2, hS1N, hS2N, hT1N, hT2N, hqs1Le, hqt1Le⟩
        have hR2n : qPolyIsNormal R2 := hdiv.2.2.1
        have hR2lt : R2.length < R1.length := by
          rcases hdiv.2.2.2.1 with rfl | h
          · simp; omega
          · rw [← hR1n] at h; exact h
        have hS2n : qPolyIsNormal (qPolySub S0 (qPolyMul Qp S1)) := qPolyIsNormal_sub _ _
        have hT2n : qPolyIsNormal (qPolySub T0 (qPolyMul Qp T1)) := qPolyIsNormal_sub _ _
        have hS0le : S0.length ≤ B.length + 1 := by rcases hS0d with h | h; rw [h]; simp; omega
        have hS1le : S1.length ≤ B.length + 1 := by rcases hS1d with h | h; rw [h]; simp; omega
        have hT0le : T0.length ≤ A.length + 1 := by rcases hT0d with h | h; rw [h]; simp; omega
        have hT1le : T1.length ≤ A.length + 1 := by rcases hT1d with h | h; rw [h]; simp; omega
        have hS2le : (qPolySub S0 (qPolyMul Qp S1)).length ≤ B.length + 1 := by
          rcases hS2N with h | h; rw [h]; simp; omega
        have hT2le : (qPolySub T0 (qPolyMul Qp T1)).length ≤ A.length + 1 := by
          rcases hT2N with h | h; rw [h]; simp; omega
        have hqLenLe : Qp.length ≤ R0.length := by
          have ⟨_, hqc⟩ := qPolyDivrem_q_length hR0n hR1n hdiv
          rcases hqc with rfl | ⟨_, hql⟩; simp; omega
        -- Fail join for the 4 mul/sub ops
        refine wp_join_state0 (α := Unit) (fun _ mf =>
          ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
            (FlintPolyCtxPtrs ctx pool arena stF arT ⋆ MemDom arFit.retired ⋆
             FmpqPolyOptSlotCap g allocG dG ⋆ FmpqPolyOptSlotCap s allocS dS ⋆
             FmpqPolyOptSlotCap t allocT dT ⋆
             WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
             WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
             WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
             WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
             WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap q cap) dQ ⋆
             WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
             WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf)
          (fun _ _ mf ⟨stF, hwfF, hExtF, hmf⟩ => by
            obtain ⟨hstT, hret⟩ := hFail11 hwfF hExtF hmf; wp_unfold; exact ⟨hstT, hret⟩)
          (fun Jf1 hJf1 => ?_)
        have hmDS0 := qp_xgcd_atCap_mono hExtLD
          (by framecalc using hmD : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) mD)
        have hmDS1 := qp_xgcd_atCap_mono hExtLD
          (by framecalc using hmDS0 : (WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ _) mD)
        have hmDT0 := qp_xgcd_atCap_mono hExtLD
          (by framecalc using hmDS1 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) mD)
        have hmDT1 := qp_xgcd_atCap_mono hExtLD
          (by framecalc using hmDT0 : (WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) mD)
        -- 2. mul(tmp, q, s1)
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, stD, arT, Qp, S1, cap, cap, cap, dTmp, dQ, dS1, _, hwfD, harT,
          by framecalc using hmDT1, ?_⟩
        dsimp only; intro rc1 st1 ar1 al1 dTmp' m1 hrc1 hwf1 hExtD1 har1 _ _ hNoR1
        have hExt01 := PoolState.Extends.trans hExt0D hExtD1
        obtain ⟨h1, h2, h3⟩ := hNoR1 (by
          by_cases h0 : Qp = [] ∨ S1 = []
          · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
          · simp only [h0, ↓reduceIte]
            have hml := qPolyMul_length_eq hdiv.2.1 hS1n
              (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr h))
            omega)
        rw [h1, h2, h3]
        constructor
        · intro _ hm1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hm1S0 := qp_xgcd_atCap_mono hExtD1
            (by framecalc using hm1 : (WithDom (FmpqPolyAtCap stD s0 S0 cap) dS0 ⋆ _) m1)
          -- 3. sub(s2, s0, tmp)
          refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st1, arT, S0, qPolyMul Qp S1, cap, cap, cap, dS2, dS0, dTmp, _,
            hwf1, harT, by framecalc using hm1S0, ?_⟩
          dsimp only; intro rc2 st2 ar2 al2 dS2' m2 hrc2 hwf2 hExt12 har2 _ _ hNoR2
          have hExt02 := PoolState.Extends.trans hExt01 hExt12
          have hExtD2 := PoolState.Extends.trans hExtD1 hExt12
          obtain ⟨h1, h2, h3⟩ := hNoR2 (by omega)
          rw [h1, h2, h3]
          constructor
          · intro _ hm2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hm2Q := qp_xgcd_atCap_mono hExt12
              (by framecalc using hm2 : (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ _) m2)
            have hm2T1 := qp_xgcd_atCap_mono hExtD2
              (by framecalc using hm2Q : (WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ _) m2)
            have hm2Tmp := qp_xgcd_atCap_to_slot (by
              framecalc using hm2T1 :
                (WithDom (FmpqPolyAtCap st2 tmp (qPolyMul Qp S1) cap) dTmp ⋆ _) m2)
            -- 4. mul(tmp, q, t1)
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st2, arT, Qp, T1, cap, cap, cap, dTmp, dQ, dT1, _,
              hwf2, harT, by framecalc using hm2Tmp, ?_⟩
            dsimp only; intro rc3 st3 ar3 al3 dTmp'' m3 hrc3 hwf3 hExt23 har3 _ _ hNoR3
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            have hExtD3 := PoolState.Extends.trans hExtD2 hExt23
            obtain ⟨h1, h2, h3⟩ := hNoR3 (by
              by_cases h0 : Qp = [] ∨ T1 = []
              · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
              · simp only [h0, ↓reduceIte]
                have hml := qPolyMul_length_eq hdiv.2.1 hT1n
                  (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr h))
                omega)
            rw [h1, h2, h3]
            constructor
            · intro _ hm3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              have hm3T0 := qp_xgcd_atCap_mono hExtD3
                (by framecalc using hm3 : (WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆ _) m3)
              -- 5. sub(t2, t0, tmp)
              refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, st3, arT, T0, qPolyMul Qp T1, cap, cap, cap, dT2, dT0, dTmp, _,
                hwf3, harT, by framecalc using hm3T0, ?_⟩
              dsimp only; intro rc4 st4 ar4 al4 dT2' m4 hrc4 hwf4 hExt34 har4 _ _ hNoR4
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              have hExtD4 := PoolState.Extends.trans hExtD3 hExt34
              obtain ⟨h1, h2, h3⟩ := hNoR4 (by omega)
              rw [h1, h2, h3]
              constructor
              · intro _ hm4; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                -- 6. Six fmpq_poly_set shifts + arena->top = loop_top + ih (via xgcd_shift_wp)
                have h4R0 := qp_xgcd_atCap_to_slot
                  (by framecalc using hm4 : (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ _) m4)
                have h4R1 := qp_xgcd_atCap_mono hExtD4
                  (by framecalc using h4R0 : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) m4)
                have h4R2 := qp_xgcd_atCap_mono hExtD4
                  (by framecalc using h4R1 : (WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m4)
                have h4S0 := qp_xgcd_atCap_to_slot
                  (by framecalc using h4R2 : (WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆ _) m4)
                have h4S1 := qp_xgcd_atCap_mono
                  (PoolState.Extends.trans hExt12 (PoolState.Extends.trans hExt23 hExt34))
                  (by framecalc using h4S0 : (WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆ _) m4)
                have h4S2 := qp_xgcd_atCap_mono (PoolState.Extends.trans hExt23 hExt34) (by
                  framecalc using h4S1 :
                    (WithDom (FmpqPolyAtCap st2 s2 (qPolySub S0 (qPolyMul Qp S1)) cap) dS2 ⋆ _) m4)
                have h4T0 := qp_xgcd_atCap_to_slot
                  (by framecalc using h4S2 : (WithDom (FmpqPolyAtCap st4 t0 T0 cap) dT0 ⋆ _) m4)
                have h4T1 := qp_xgcd_atCap_mono hExt34
                  (by framecalc using h4T0 : (WithDom (FmpqPolyAtCap st3 t1 T1 cap) dT1 ⋆ _) m4)
                have h4Q := qp_xgcd_atCap_to_slot
                  (by framecalc using h4T1 : (WithDom (FmpqPolyAtCap st3 q Qp cap) dQ ⋆ _) m4)
                have h4Tmp := qp_xgcd_atCap_to_slot (by
                  framecalc using h4Q :
                    (WithDom (FmpqPolyAtCap st4 tmp (qPolyMul Qp T1) cap) dTmp ⋆ _) m4)
                have h4U := qp_ctxPtrs_unpack
                  (by framecalc using h4Tmp : (FlintPolyCtxPtrs ctx pool arena st4 arT ⋆ _) m4)
                exact xgcd_shift_wp hSet (m4 := m4)
                  (R1 := R1) (R2 := R2) (S1 := S1) (S2 := qPolySub S0 (qPolyMul Qp S1))
                  (T1 := T1) (T2 := qPolySub T0 (qPolyMul Qp T1))
                  (dR0 := dR0) (dR1 := dR1) (dR2 := dR2) (dS0 := dS0) (dS1 := dS1) (dS2 := dS2)
                  (dT0 := dT0) (dT1 := dT1) (dT2 := dT2)
                  (Rbg := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                    MemDom arFit.retired ⋆ FmpqPolyOptSlotCap g allocG dG ⋆
                    FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
                    WithDom (FmpqPolySlotCap q cap) dQ ⋆
                    WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
                    WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                    WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)
                  hwf4 harT hR1le (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by framecalc using h4U)
                  (fun {m'} hm' => by
                    have hC := qp_ctxPtrs_pack (by framecalc using hm' :
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                       FlintArenaAt arena arT ⋆ _) m')
                    exact ih R2.length () m' (by omega) ⟨st4, R1, R2, S1,
                      qPolySub S0 (qPolyMul Qp S1), T1, qPolySub T0 (qPolyMul Qp T1),
                      hwf4, hExt04, rfl, hR1n, hR2n, hR1ne, hS1n, hS2n, hT1n, hT2n,
                      hR1le, by omega, hS1N, hS2N, hT1N, hT2N, hbez1, hbez2, hcd2,
                      by framecalc using hC⟩)
                  (fun {mf} hmf => by
                    have hC := qp_ctxPtrs_pack (by framecalc using hmf :
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                       FlintArenaAt arena arT ⋆ _) mf)
                    exact hFail11 (mF := mf) hwf4 hExt04 (by framecalc using hC))
              · intro _ hm4; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have h1 := qp_xgcd_atCap_to_slot
                  (by framecalc using hm4 : (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ _) m4)
                have h2 := qp_xgcd_atCap_to_slot
                  (by framecalc using h1 : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) m4)
                have h3 := qp_xgcd_atCap_to_slot
                  (by framecalc using h2 : (WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m4)
                have h4 := qp_xgcd_atCap_to_slot
                  (by framecalc using h3 : (WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆ _) m4)
                have h5 := qp_xgcd_atCap_to_slot
                  (by framecalc using h4 : (WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆ _) m4)
                have h6 := qp_xgcd_atCap_to_slot
                  (by framecalc using h5 : (WithDom (FmpqPolyAtCap st2 s2 _ cap) dS2 ⋆ _) m4)
                have h7 := qp_xgcd_atCap_to_slot
                  (by framecalc using h6 : (WithDom (FmpqPolyAtCap st4 t0 T0 cap) dT0 ⋆ _) m4)
                have h8 := qp_xgcd_atCap_to_slot
                  (by framecalc using h7 : (WithDom (FmpqPolyAtCap st3 t1 T1 cap) dT1 ⋆ _) m4)
                have h9 := qp_xgcd_atCap_to_slot
                  (by framecalc using h8 : (WithDom (FmpqPolyAtCap st3 q Qp cap) dQ ⋆ _) m4)
                have h10 := qp_xgcd_atCap_to_slot
                  (by framecalc using h9 : (WithDom (FmpqPolyAtCap st4 tmp _ cap) dTmp ⋆ _) m4)
                exact hJf1 () m4 ⟨st4, hwf4, hExt04, by framecalc using h10⟩
            · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have h1 := qp_xgcd_atCap_to_slot
                (by framecalc using hm3 : (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ _) m3)
              have h2 := qp_xgcd_atCap_to_slot
                (by framecalc using h1 : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) m3)
              have h3 := qp_xgcd_atCap_to_slot
                (by framecalc using h2 : (WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m3)
              have h4 := qp_xgcd_atCap_to_slot
                (by framecalc using h3 : (WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆ _) m3)
              have h5 := qp_xgcd_atCap_to_slot
                (by framecalc using h4 : (WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆ _) m3)
              have h6 := qp_xgcd_atCap_to_slot
                (by framecalc using h5 : (WithDom (FmpqPolyAtCap st2 s2 _ cap) dS2 ⋆ _) m3)
              have h7 := qp_xgcd_atCap_to_slot
                (by framecalc using h6 : (WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆ _) m3)
              have h8 := qp_xgcd_atCap_to_slot
                (by framecalc using h7 : (WithDom (FmpqPolyAtCap st3 t1 T1 cap) dT1 ⋆ _) m3)
              have h9 := qp_xgcd_atCap_to_slot
                (by framecalc using h8 : (WithDom (FmpqPolyAtCap st3 q Qp cap) dQ ⋆ _) m3)
              exact hJf1 () m3 ⟨st3, hwf3, hExt03, by framecalc using h9⟩
          · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have h1 := qp_xgcd_atCap_to_slot
              (by framecalc using hm2 : (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ _) m2)
            have h2 := qp_xgcd_atCap_to_slot
              (by framecalc using h1 : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) m2)
            have h3 := qp_xgcd_atCap_to_slot
              (by framecalc using h2 : (WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m2)
            have h4 := qp_xgcd_atCap_to_slot
              (by framecalc using h3 : (WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆ _) m2)
            have h5 := qp_xgcd_atCap_to_slot
              (by framecalc using h4 : (WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆ _) m2)
            have h6 := qp_xgcd_atCap_to_slot
              (by framecalc using h5 : (WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆ _) m2)
            have h7 := qp_xgcd_atCap_to_slot
              (by framecalc using h6 : (WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ _) m2)
            have h8 := qp_xgcd_atCap_to_slot
              (by framecalc using h7 : (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ _) m2)
            have h9 := qp_xgcd_atCap_to_slot
              (by framecalc using h8 : (WithDom (FmpqPolyAtCap st2 tmp _ cap) dTmp ⋆ _) m2)
            exact hJf1 () m2 ⟨st2, hwf2, hExt02, by framecalc using h9⟩
        · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have h1 := qp_xgcd_atCap_to_slot
            (by framecalc using hm1 : (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ _) m1)
          have h2 := qp_xgcd_atCap_to_slot
            (by framecalc using h1 : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) m1)
          have h3 := qp_xgcd_atCap_to_slot
            (by framecalc using h2 : (WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m1)
          have h4 := qp_xgcd_atCap_to_slot
            (by framecalc using h3 : (WithDom (FmpqPolyAtCap stD s0 S0 cap) dS0 ⋆ _) m1)
          have h5 := qp_xgcd_atCap_to_slot
            (by framecalc using h4 : (WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆ _) m1)
          have h6 := qp_xgcd_atCap_to_slot
            (by framecalc using h5 : (WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆ _) m1)
          have h7 := qp_xgcd_atCap_to_slot
            (by framecalc using h6 : (WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ _) m1)
          have h8 := qp_xgcd_atCap_to_slot
            (by framecalc using h7 : (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ _) m1)
          exact hJf1 () m1 ⟨st1, hwf1, hExt01, by framecalc using h8⟩
      · intro _ hmD; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        rw [qp_xgcd_optSlot_some hqNe, qp_xgcd_optSlot_some hr2Ne] at hmD
        have h1 := qp_xgcd_atCap_to_slot
          (by framecalc using hmD : (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ _) mD)
        have h2 := qp_xgcd_atCap_to_slot
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) mD)
        have h3 := qp_xgcd_atCap_to_slot
          (by framecalc using h2 : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) mD)
        have h4 := qp_xgcd_atCap_to_slot
          (by framecalc using h3 : (WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ _) mD)
        have h5 := qp_xgcd_atCap_to_slot
          (by framecalc using h4 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) mD)
        have h6 := qp_xgcd_atCap_to_slot
          (by framecalc using h5 : (WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) mD)
        obtain ⟨hstT, hret⟩ := hFail11 (mF := mD) hwfD hExt0D (by framecalc using h6)
        exact ⟨hstT, hret⟩
    · -- R1 == []: call xgcd_post_loop_wp!
      have hR10 : R1 = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hl1Nat]; exact Nat.le_zero.mp hr1Zero)
      have h1 := qp_xgcd_atCap_to_slot
        (by framecalc using hml : (WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆ _) ml)
      have h2 := qp_xgcd_atCap_to_slot
        (by framecalc using h1 : (WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ _) ml)
      have h3 := qp_xgcd_atCap_to_slot
        (by framecalc using h2 : (WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) ml)
      have hR := hPackRest (m' := ml) (by framecalc using h3)
      have hS0le : S0.length ≤ B.length + 1 := by rcases hS0d with h | h; rw [h]; simp; omega
      have hT0le : T0.length ≤ A.length + 1 := by rcases hT0d with h | h; rw [h]; simp; omega
      exact xgcd_post_loop_wp hCan hScale hSet (ml := ml) hwfL hExt0L harFit harT hExtFT hcov
        hA hB hAne hBne hR0n hR0ne hS0n hT0n hbez0
        (fun d => (hcdL d).trans
          (by rw [hR10]; exact ⟨fun h => h.1, fun h => ⟨h, qPolyDivides_zero d⟩⟩))
        hS0le hT0le hFitG hFitS hFitT (by framecalc using hR) hDone
  · intro Jw hJw; wp_unfold; exact hJw mu0 () m0 hm0

private abbrev xgcdInitLoopExpr (ctx pool arena savedTop g s t a b
    r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
      Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
    fun Jif =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
      (Arg.var arena, Arg.var r0, Arg.var a, ()) fun pi1 =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pi1.fst, Arg.imm 0, ()))
      fun pzi1 =>
    Expr.jnz (Arg.var pzi1.fst) (Expr.jump Jif.fst ())
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
        (Arg.var arena, Arg.var r1, Arg.var b, ()) fun pi2 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pi2.fst, Arg.imm 0, ()))
         fun pzi2 =>
       Expr.jnz (Arg.var pzi2.fst) (Expr.jump Jif.fst ())
         (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_one"
           (Arg.var arena, Arg.var s0, ()) fun pi3 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pi3.fst, Arg.imm 0, ()))
            fun pzi3 =>
          Expr.jnz (Arg.var pzi3.fst) (Expr.jump Jif.fst ())
            (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_one"
              (Arg.var arena, Arg.var t1, ()) fun pi4 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                 (Arg.var pi4.fst, Arg.imm 0, ())) fun pzi4 =>
             Expr.jnz (Arg.var pzi4.fst) (Expr.jump Jif.fst ())
               (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero"
                 (Arg.var s1, ()) fun _ =>
                Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero"
                  (Arg.var t0, ()) fun _ =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun plt =>
                Expr.load i64 (Arg.var plt.fst) fun loopTop =>
                xgcdLoopExpr ctx pool arena savedTop loopTop g s t
                  r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP))))

private theorem xgcd_init_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s t a b r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64}
    {st : PoolState} {ar3 a11 : ArenaState} {A B : FmpqPoly}
    {allocG1 allocS2 allocT3 allocA allocB cap : Nat}
    {dG1 dS2 dT3 dA dB dR0 dR1 dR2 dS0 dS1 dS2t dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m11 : Mem 64}
    (hwf : st.Wf) (har3 : ar3.Wf) (ha11 : a11.Wf) (hE11 : ar3.clearRetired.Extends a11)
    (hAnorm : qPolyIsNormal A) (hBnorm : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcap : cap = A.length + B.length + 2) (hqn' : qP ≠ 0#64) (hr2n' : r2 ≠ 0#64)
    (hFitG1 : g ≠ 0#64 → min A.length B.length ≤ allocG1)
    (hFitS2 : s ≠ 0#64 → B.length + 1 ≤ allocS2)
    (hFitT3 : t ≠ 0#64 → A.length + 1 ≤ allocT3)
    (hcovAll : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
      (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2t k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
      inRange (ar3.bufPtr + BitVec.ofNat 64 ar3.top) (a11.top - ar3.top) k)
    (hm11 : (FlintArenaAt arena a11 ⋆ MemDom ar3.retired ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
      FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
      WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
      WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
      WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
      WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap qP cap) dQ ⋆
      WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m11)
    (hQBridge : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (FlintPolyCtxPtrs ctx pool arena st' ar3 ⋆ FmpqPolyOptAtCap st' g G allocG1 dG1 ⋆
         FmpqPolyOptAtCap st' s S allocS2 dS2 ⋆ FmpqPolyOptAtCap st' t T allocT3 dT3 ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar3 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
         FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m'))
    (hFailInit : ∀ {mf : Mem 64},
      (FlintArenaAt arena a11 ⋆ MemDom ar3.retired ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
       FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
       WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
       WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
       WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap qP cap) dQ ⋆
       WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf →
      storeOk mf i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar3.top))) :
    wp Γ Q X (xgcdInitLoopExpr ctx pool arena (BitVec.ofNat 64 ar3.top) g s t a b
      r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP) m11 := by
  have hneR0A : r0 ≠ a := qp_xgcd_slot_at_ne (m := m11) (by framecalc using hm11)
  have hneR1B : r1 ≠ b := qp_xgcd_slot_at_ne (m := m11) (by framecalc using hm11)
  dsimp only [xgcdInitLoopExpr]
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    (FlintArenaAt arena a11 ⋆ MemDom ar3.retired ⋆ cell64 ctx pool ⋆
     cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
     FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
     WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
     WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
     WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
     WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
     WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap qP cap) dQ ⋆
     WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆
     WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf)
    (fun _ _ mf hmf => by wp_unfold; exact hFailInit hmf)
    (fun Jif hJif => ?_)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, a11, A, cap, allocA, dR0, dA,
    (MemDom ar3.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FmpqPolyOptSlotCap g allocG1 dG1 ⋆ FmpqPolyOptSlotCap s allocS2 dS2 ⋆
     FmpqPolyOptSlotCap t allocT3 dT3 ⋆
     WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
     WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
     WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆ WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
     WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
     WithDom (FmpqPolySlotCap qP cap) dQ ⋆ WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆
     WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R), hwf, ha11, ?_, ?_⟩
  · unfold FmpqPolyUnaryCapPre; simp only [hneR0A, ↓reduceIte]; framecalc using hm11
  dsimp only; intro _ _ _ _ mI1 _ _ _ _ hNI1
  obtain ⟨h1, h2, h3⟩ := hNI1 (by omega); rw [h1, h2, h3]
  constructor
  · intro _ hmI1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmI1; simp only [hneR0A, ↓reduceIte] at hmI1
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, a11, B, cap, allocB, dR1, dB,
      (MemDom ar3.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FmpqPolyOptSlotCap g allocG1 dG1 ⋆ FmpqPolyOptSlotCap s allocS2 dS2 ⋆
       FmpqPolyOptSlotCap t allocT3 dT3 ⋆
       WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
       WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
       WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆ WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
       WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
       WithDom (FmpqPolySlotCap qP cap) dQ ⋆ WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆
       WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R), hwf, ha11, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hneR1B, ↓reduceIte]; framecalc using hmI1
    dsimp only; intro _ _ _ _ mI2 _ _ _ _ hNI2
    obtain ⟨h1, h2, h3⟩ := hNI2 (by omega); rw [h1, h2, h3]
    constructor
    · intro _ hmI2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmI2
      simp only [hneR1B, ↓reduceIte] at hmI2
      refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
      refine ⟨st, a11, cap, dS0, _, hwf, ha11, by framecalc using hmI2, ?_⟩
      dsimp only; intro _ _ _ _ mI3 _ _ _ _ hNI3
      obtain ⟨h1, h2, h3⟩ := hNI3 (by omega); rw [h1, h2, h3]
      constructor
      · intro _ hmI3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
        refine ⟨st, a11, cap, dT1, _, hwf, ha11, by framecalc using hmI3, ?_⟩
        dsimp only; intro _ _ _ _ mI4 _ _ _ _ hNI4
        obtain ⟨h1, h2, h3⟩ := hNI4 (by omega); rw [h1, h2, h3]
        constructor
        · intro _ hmI4; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st, cap, dS1, _, hwf, by framecalc using hmI4, ?_⟩
          dsimp only; intro mI5 hmI5
          refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st, cap, dT0, _, hwf, by framecalc using hmI5, ?_⟩
          dsimp only; intro mI6 hmI6
          have hldLtop : loadVal mI6 i64 (arena + 8#64) = some (BitVec.ofNat 64 a11.top) :=
            loadVal_cell64 (by unfold FlintArenaAt at hmI6; framecalc using hmI6)
          have hC6 := qp_ctxPtrs_pack (by framecalc using hmI6 :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena a11 ⋆ _) mI6)
          unfold qPolyZero at hC6
          obtain ⟨hI1, hI2, hI3, hI4⟩ := qp_xgcd_init_inv hAnorm hBnorm
          wp_unfold; refine ⟨BitVec.ofNat 64 a11.top, hldLtop, ?_⟩
          exact xgcd_loop_wp hDivrem hMul hSub hSet hCan hScale
            (cap := cap) (m0 := mI6) (mu0 := B.length)
            har3 ha11 hE11 hAnorm hBnorm hAne hBne hcap hqn' hr2n'
            hFitG1 hFitS2 hFitT3 hcovAll
            ⟨st, A, B, qPolyOne, [], [], qPolyOne, hwf, PoolState.Extends.refl st, rfl,
             hAnorm, hBnorm, hAne, rfl, qPolyIsNormal_nil, qPolyIsNormal_nil, rfl,
             by omega, by omega, hI3, Or.inl rfl, Or.inl rfl, hI4, hI1, hI2,
             fun _ => Iff.rfl, by framecalc using hC6⟩ hQBridge
        · intro _ hmI4; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have h1 := qp_xgcd_atCap_to_slot
            (by framecalc using hmI4 : (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ _) mI4)
          have h2 := qp_xgcd_atCap_to_slot
            (by framecalc using h1 : (WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆ _) mI4)
          have h3 := qp_xgcd_atCap_to_slot
            (by framecalc using h2 : (WithDom (FmpqPolyAtCap st s0 qPolyOne cap) dS0 ⋆ _) mI4)
          exact hJif () mI4 (by framecalc using h3)
      · intro _ hmI3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have h1 := qp_xgcd_atCap_to_slot
          (by framecalc using hmI3 : (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ _) mI3)
        have h2 := qp_xgcd_atCap_to_slot
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆ _) mI3)
        exact hJif () mI3 (by framecalc using h2)
    · intro _ hmI2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmI2
      simp only [hneR1B, ↓reduceIte] at hmI2
      have h1 := qp_xgcd_atCap_to_slot
        (by framecalc using hmI2 : (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ _) mI2)
      exact hJif () mI2 (by framecalc using h1)
  · intro _ hmI1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmI1; simp only [hneR0A, ↓reduceIte] at hmI1
    exact hJif () mI1 (by framecalc using hmI1)

private abbrev xgcdTempsAndLoopExpr (ctx pool arena g s t a b la lb : Val i64) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var la, Arg.var lb, ())) fun p11 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p11.fst, Arg.imm 2, ())) fun p12 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p13 =>
  Expr.load i64 (Arg.var p13.fst) fun savedTop =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun r0 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun r1 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun r2 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun s0 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun s1 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun s2 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun t0 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun t1 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun t2 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun qP =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_alloc_temp"
    (Arg.var arena, Arg.var p12.fst, ()) fun tmpP =>
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
      Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
    fun Jaf =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r0.fst, Arg.imm 0, ()))
      fun c0 =>
    Expr.jnz (Arg.var c0.fst) (Expr.jump Jaf.fst ())
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.fst, Arg.imm 0, ()))
         fun c1 =>
       Expr.jnz (Arg.var c1.fst) (Expr.jump Jaf.fst ())
         (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r2.fst, Arg.imm 0, ()))
            fun c2 =>
          Expr.jnz (Arg.var c2.fst) (Expr.jump Jaf.fst ())
            (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var s0.fst, Arg.imm 0, ())) fun c3 =>
             Expr.jnz (Arg.var c3.fst) (Expr.jump Jaf.fst ())
               (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                   (Arg.var s1.fst, Arg.imm 0, ())) fun c4 =>
                Expr.jnz (Arg.var c4.fst) (Expr.jump Jaf.fst ())
                  (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                      (Arg.var s2.fst, Arg.imm 0, ())) fun c5 =>
                   Expr.jnz (Arg.var c5.fst) (Expr.jump Jaf.fst ())
                     (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                         (Arg.var t0.fst, Arg.imm 0, ())) fun c6 =>
                      Expr.jnz (Arg.var c6.fst) (Expr.jump Jaf.fst ())
                        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                            (Arg.var t1.fst, Arg.imm 0, ())) fun c7 =>
                         Expr.jnz (Arg.var c7.fst) (Expr.jump Jaf.fst ())
                           (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                               (Arg.var t2.fst, Arg.imm 0, ())) fun c8 =>
                            Expr.jnz (Arg.var c8.fst) (Expr.jump Jaf.fst ())
                              (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                  (Arg.var qP.fst, Arg.imm 0, ())) fun c9 =>
                               Expr.jnz (Arg.var c9.fst) (Expr.jump Jaf.fst ())
                                 (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                     (Arg.var tmpP.fst, Arg.imm 0, ())) fun c10 =>
                                  Expr.jnz (Arg.var c10.fst) (Expr.jump Jaf.fst ())
                                    (xgcdInitLoopExpr ctx pool arena savedTop g s t a b
                                      r0.fst r1.fst r2.fst s0.fst s1.fst s2.fst
                                      t0.fst t1.fst t2.fst qP.fst tmpP.fst)))))))))))

private theorem xgcd_temps_and_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s t a b : Val i64} {st : PoolState} {ar3 : ArenaState}
    {A B : FmpqPoly} {allocG1 allocS2 allocT3 allocA allocB : Nat}
    {dG1 dS2 dT3 dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {mf3 : Mem 64}
    (hwf : st.Wf) (har3 : ar3.Wf)
    (hAnorm : qPolyIsNormal A) (hBnorm : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hltA : A.length < 2 ^ 58) (hltB : B.length < 2 ^ 58)
    (hFitG1 : g ≠ 0#64 → min A.length B.length ≤ allocG1)
    (hFitS2 : s ≠ 0#64 → B.length + 1 ≤ allocS2)
    (hFitT3 : t ≠ 0#64 → A.length + 1 ≤ allocT3)
    (hmf3 : (FlintPolyCtxPtrs ctx pool arena st ar3 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
      FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf3)
    (hQBridge : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (FlintPolyCtxPtrs ctx pool arena st' ar3 ⋆ FmpqPolyOptAtCap st' g G allocG1 dG1 ⋆
         FmpqPolyOptAtCap st' s S allocS2 dS2 ⋆ FmpqPolyOptAtCap st' t T allocT3 dT3 ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar3 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
         FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdTempsAndLoopExpr ctx pool arena g s t a b
      (BitVec.ofNat 64 A.length) (BitVec.ofNat 64 B.length)) mf3 := by
  have hlaNat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcapNat : (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat =
      A.length + B.length + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hlaNat, hlbNat,
      show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let cap := A.length + B.length + 2
  have hcapPos : 1 ≤ (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat := by
    rw [hcapNat]; omega
  have hcapLt60 : (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat < 2 ^ 60 := by
    rw [hcapNat]; omega
  have hmf3U := qp_ctxPtrs_unpack
    (by framecalc using hmf3 : (FlintPolyCtxPtrs ctx pool arena st ar3 ⋆ _) mf3)
  have hldTop : loadVal mf3 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar3.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hmf3U; framecalc using hmf3U)
  dsimp only [xgcdTempsAndLoopExpr]
  wp_unfold; refine ⟨BitVec.ofNat 64 ar3.top, hldTop, ?_⟩
  have hEnter := arena_enter_frame (by framecalc using hmf3U : (FlintArenaAt arena ar3 ⋆ _) mf3)
  let Rf := MemDom ar3.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
    BiPool.At pool st ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
    FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
    WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R
  have hE0 : (FlintArenaAt arena ar3.clearRetired ⋆ (emp ⋆ Rf)) mf3 := by
    dsimp only [Rf]; framecalc using hEnter
  have hT0 : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (emp ⋆ R') m' → (MemDom (fun _ => False) ⋆ R') m' := by
    intro R' m' h; rw [memDom_empty]; exact h
  have hC0 : ∀ k, ((False : Prop) ∨ ar3.clearRetired.retired k) ↔
      inRange (ar3.bufPtr + BitVec.ofNat 64 ar3.top) (ar3.clearRetired.top - ar3.top) k := by
    intro k; simp [ArenaState.clearRetired, inRange]
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar3.clearRetired, emp ⋆ Rf, ArenaState.Wf.clearRetired har3, hcapPos, hcapLt60, hE0, ?_⟩
  dsimp only; intro r0 a1 m1 ha1 he1 hr1
  obtain ⟨dR0, hE1, hC1, hT1, hdR0, hm1⟩ :=
    qp_alloc_temp_chain_step (m := m1) har3 ha1 (ArenaState.Extends.refl _) he1 hC0 hT0 hr1
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a1, _, ha1, hcapPos, hcapLt60, hm1, ?_⟩
  dsimp only; intro r1 a2 m2 ha2 he2 hr2
  obtain ⟨dR1, hE2, hC2, hT2, hdR1, hm2⟩ :=
    qp_alloc_temp_chain_step (m := m2) har3 ha2 hE1 he2 hC1 hT1 hr2
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a2, _, ha2, hcapPos, hcapLt60, hm2, ?_⟩
  dsimp only; intro r2 a3 m3 ha3 he3 hr3
  obtain ⟨dR2, hE3, hC3, hT3, hdR2, hm3⟩ :=
    qp_alloc_temp_chain_step (m := m3) har3 ha3 hE2 he3 hC2 hT2 hr3
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a3, _, ha3, hcapPos, hcapLt60, hm3, ?_⟩
  dsimp only; intro s0 a4 m4 ha4 he4 hr4
  obtain ⟨dS0, hE4, hC4, hT4, hdS0, hm4⟩ :=
    qp_alloc_temp_chain_step (m := m4) har3 ha4 hE3 he4 hC3 hT3 hr4
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a4, _, ha4, hcapPos, hcapLt60, hm4, ?_⟩
  dsimp only; intro s1 a5 m5 ha5 he5 hr5
  obtain ⟨dS1, hE5, hC5, hT5, hdS1, hm5⟩ :=
    qp_alloc_temp_chain_step (m := m5) har3 ha5 hE4 he5 hC4 hT4 hr5
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a5, _, ha5, hcapPos, hcapLt60, hm5, ?_⟩
  dsimp only; intro s2 a6 m6 ha6 he6 hr6
  obtain ⟨dS2t, hE6, hC6, hT6, hdS2t, hm6⟩ :=
    qp_alloc_temp_chain_step (m := m6) har3 ha6 hE5 he6 hC5 hT5 hr6
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a6, _, ha6, hcapPos, hcapLt60, hm6, ?_⟩
  dsimp only; intro t0 a7 m7 ha7 he7 hr7
  obtain ⟨dT0, hE7, hC7, hT7, hdT0, hm7⟩ :=
    qp_alloc_temp_chain_step (m := m7) har3 ha7 hE6 he7 hC6 hT6 hr7
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a7, _, ha7, hcapPos, hcapLt60, hm7, ?_⟩
  dsimp only; intro t1 a8 m8 ha8 he8 hr8
  obtain ⟨dT1, hE8, hC8, hT8, hdT1, hm8⟩ :=
    qp_alloc_temp_chain_step (m := m8) har3 ha8 hE7 he8 hC7 hT7 hr8
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a8, _, ha8, hcapPos, hcapLt60, hm8, ?_⟩
  dsimp only; intro t2 a9 m9 ha9 he9 hr9
  obtain ⟨dT2, hE9, hC9, hT9, hdT2, hm9⟩ :=
    qp_alloc_temp_chain_step (m := m9) har3 ha9 hE8 he9 hC8 hT8 hr9
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a9, _, ha9, hcapPos, hcapLt60, hm9, ?_⟩
  dsimp only; intro qP a10 m10 ha10 he10 hr10
  obtain ⟨dQ, hE10, hC10, hT10, hdQ, hm10⟩ :=
    qp_alloc_temp_chain_step (m := m10) har3 ha10 hE9 he10 hC9 hT9 hr10
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a10, _, ha10, hcapPos, hcapLt60, hm10, ?_⟩
  dsimp only; intro tmpP a11 m11 ha11 he11 hr11
  obtain ⟨dTmp, hE11, hC11, hT11, hdTmp, hm11⟩ :=
    qp_alloc_temp_chain_step (m := m11) har3 ha11 hE10 he11 hC10 hT10 hr11
  refine wp_join_state0 (α := Unit) (fun _ mf => mf = m11)
    (fun _ _ mf hmf => by
      subst hmf
      have hmD := hT11 (m' := mf) (by framecalc using hm11)
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar3) (arF := a11) (m := mf)
        (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
          FmpqPolyOptSlotCap g allocG1 dG1 ⋆ FmpqPolyOptSlotCap s allocS2 dS2 ⋆
          FmpqPolyOptSlotCap t allocT3 dT3 ⋆
          WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)
        ha11 hE11.1 hE11.2.1 hE11.2.2.1 hC11 (by framecalc using hmD)
      have hC := qp_ctxPtrs_pack (by framecalc using hmRel :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar3 ⋆ _)
          (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar3.top)))
      wp_unfold
      exact ⟨hstT, (hQBridge 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
        (by framecalc using hC)⟩)
    (fun Jaf hJaf => ?_)
  wp_unfold
  fbranch hr0z hr0n; · exact hJaf () m11 rfl
  fbranch hr1z hr1n; · exact hJaf () m11 rfl
  fbranch hr2z hr2n; · exact hJaf () m11 rfl
  fbranch hs0z hs0n; · exact hJaf () m11 rfl
  fbranch hs1z hs1n; · exact hJaf () m11 rfl
  fbranch hs2z hs2n; · exact hJaf () m11 rfl
  fbranch ht0z ht0n; · exact hJaf () m11 rfl
  fbranch ht1z ht1n; · exact hJaf () m11 rfl
  fbranch ht2z ht2n; · exact hJaf () m11 rfl
  fbranch hqz hqn; · exact hJaf () m11 rfl
  fbranch htmpz htmpn; · exact hJaf () m11 rfl
  have hr0n' : r0 ≠ 0#64 := hr0n; have hr1n' : r1 ≠ 0#64 := hr1n; have hr2n' : r2 ≠ 0#64 := hr2n
  have hs0n' : s0 ≠ 0#64 := hs0n; have hs1n' : s1 ≠ 0#64 := hs1n; have hs2n' : s2 ≠ 0#64 := hs2n
  have ht0n' : t0 ≠ 0#64 := ht0n; have ht1n' : t1 ≠ 0#64 := ht1n; have ht2n' : t2 ≠ 0#64 := ht2n
  have hqn' : qP ≠ 0#64 := hqn; have htmpn' : tmpP ≠ 0#64 := htmpn
  simp only [hr0n', hr1n', hr2n', hs0n', hs1n', hs2n', ht0n', ht1n', ht2n', hqn', htmpn',
    ↓reduceIte, hcapNat] at hm11
  have hcovAll : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
      (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2t k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
      inRange (ar3.bufPtr + BitVec.ofNat 64 ar3.top) (a11.top - ar3.top) k := by
    intro k; have hc := hC11 k; grind
  exact xgcd_init_loop_wp hZero hOne hSet hCan hDivrem hMul hSub hScale (cap := cap) (m11 := m11)
    hwf har3 ha11 hE11 hAnorm hBnorm hAne hBne rfl hqn' hr2n'
    hFitG1 hFitS2 hFitT3 hcovAll (by dsimp only [Rf] at hm11; framecalc using hm11) hQBridge
    (fun {mf} hmf => by
      have hmf' : (FlintArenaAt arena a11 ⋆
          ((if tmpP = 0#64 then emp else WithDom (FmpqPolySlotCap tmpP
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dTmp) ⋆
           ((if qP = 0#64 then emp else WithDom (FmpqPolySlotCap qP
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dQ) ⋆
           ((if t2 = 0#64 then emp else WithDom (FmpqPolySlotCap t2
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dT2) ⋆
           ((if t1 = 0#64 then emp else WithDom (FmpqPolySlotCap t1
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dT1) ⋆
           ((if t0 = 0#64 then emp else WithDom (FmpqPolySlotCap t0
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dT0) ⋆
           ((if s2 = 0#64 then emp else WithDom (FmpqPolySlotCap s2
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dS2t) ⋆
           ((if s1 = 0#64 then emp else WithDom (FmpqPolySlotCap s1
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dS1) ⋆
           ((if s0 = 0#64 then emp else WithDom (FmpqPolySlotCap s0
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dS0) ⋆
           ((if r2 = 0#64 then emp else WithDom (FmpqPolySlotCap r2
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dR2) ⋆
           ((if r1 = 0#64 then emp else WithDom (FmpqPolySlotCap r1
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dR1) ⋆
           ((if r0 = 0#64 then emp else WithDom (FmpqPolySlotCap r0
              (BitVec.ofNat 64 A.length + BitVec.ofNat 64 B.length + 2).toNat) dR0) ⋆ emp)
           )))))))))) ⋆ Rf) mf := by
        simp only [hr0n', hr1n', hr2n', hs0n', hs1n', hs2n', ht0n', ht1n', ht2n', hqn', htmpn',
          ↓reduceIte, hcapNat]; dsimp only [Rf]; framecalc using hmf
      have hmD := hT11 (m' := mf) (by framecalc using hmf')
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar3) (arF := a11) (m := mf)
        (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
          FmpqPolyOptSlotCap g allocG1 dG1 ⋆ FmpqPolyOptSlotCap s allocS2 dS2 ⋆
          FmpqPolyOptSlotCap t allocT3 dT3 ⋆
          WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
          WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)
        ha11 hE11.1 hE11.2.1 hE11.2.2.1 hC11 (by framecalc using hmD)
      have hC := qp_ctxPtrs_pack (by framecalc using hmRel :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar3 ⋆ _)
          (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar3.top)))
      exact ⟨hstT, (hQBridge 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
        (by framecalc using hC)⟩)

public section

/-- `fmpq_poly_xgcd(ctx, g, s, t, a, b) -> {0, 1}` (`fmpqPolyXgcdCapSpec`). -/
theorem fmpq_poly_xgcd_cap_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hMonic : Γ.Has "fmpq_poly_make_monic" fmpqPolyMakeMonicSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec) :
    ∀ xs m Q X, fmpqPolyXgcdCapSpec xs m Q X → Func.wp Γ fmpq_poly_xgcd.body xs m Q X := by
  rintro ⟨ctx, g, s, t, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocG, allocS, allocT, allocA, allocB, dG, dS, dT, dA, dB, R,
     hwf, harWf, hm, hQ⟩
  obtain ⟨csA, da, _, _, _, _, _, _, _, _, hPA, hPlA, _, _, hltA, _, _, _, hflatA⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  obtain ⟨csB, db, _, _, _, _, _, _, _, _, hPB, hPlB, _, _, hltB, _, _, _, hflatB⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hctxFlat :=
    qp_ctxPtrs_unpack (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hAnorm : qPolyIsNormal A := by rw [hPA]; exact qPolyOfZPoly_isNormal _ _
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_xgcd, fmpq_poly_xgcd_body]
  wp_unfold; refine ⟨arena, loadVal_cell64 (by framecalc using hctxFlat),
    pool, loadVal_cell64 (by framecalc using hctxFlat),
    BitVec.ofNat 64 csA.length, loadVal_cell64 (by framecalc using hflatA),
    BitVec.ofNat 64 csB.length, loadVal_cell64 (by framecalc using hflatB), ?_⟩
  refine wp_join_state0 (α := Unit) (fun _ m0 => m0 = m ∧ (A ≠ [] ∨ B ≠ []))
    (fun _ _ m0 ⟨hm0, hneAB⟩ => ?_) (fun J0 hJ0 => ?_)
  · subst hm0; wp_unfold
    fbranch hlb0 hlbNz
    · have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat hlb0; rw [hlbNat] at this; omega)
      subst hB0
      have hAne : A ≠ [] := hneAB.resolve_right (fun h => h rfl)
      rw [← hPlA]
      exact xgcd_base_b0_wp hZero hMonic hFit hCan (m := m0) hwf harWf hAne hm
        (fun rc st' ar' aG' aS' aT' dG' dS' dT' m' hrc hwf' hExt har' hAExt hCons hNoR =>
          hQ rc st' ar' aG' aS' aT' dG' dS' dT' m' hrc hwf' hExt har' hAExt hCons
            (fun hg hs ht => by
              simp only [hAne, ↓reduceIte] at hg hs ht
              exact hNoR hg hs ht))
    have hBne : B ≠ [] := fun h => hlbNz (by rw [h] at hPlB; simp at hPlB; rw [← hPlB]; rfl)
    fbranch hla0 hlaNz
    · have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat hla0; rw [hlaNat] at this; omega)
      subst hA0
      rw [← hPlB]
      exact xgcd_base_a0_wp hZero hMonic hFit hCan (m := m0) hwf harWf hBne hm
        (fun rc st' ar' aG' aS' aT' dG' dS' dT' m' hrc hwf' hExt har' hAExt hCons hNoR =>
          hQ rc st' ar' aG' aS' aT' dG' dS' dT' m' hrc hwf' hExt har' hAExt hCons
            (fun hg hs ht => by
              simp only [hBne, ↓reduceIte] at hg hs ht
              exact hNoR hg hs ht))
    have hAne : A ≠ [] := fun h => hlaNz (by rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl)
    -- General case: la > 0 ∧ lb > 0
    obtain ⟨minl, hminDef⟩ : ∃ x : Nat, x = min csA.length csB.length := ⟨_, rfl⟩
    refine wp_join_state1 (α := BitVec 64) (fun x => x)
      (fun minBv m1 => m1 = m0 ∧ minBv.toNat = minl)
      (fun _ minBv m1 ⟨hm1, hminEq⟩ => ?_) (fun Jmn hJmn => ?_)
    · subst hm1; wp_unfold
      -- Optional fit_length on g (minl), s (lb + 1), t (la + 1)
      refine wp_join_state0 (α := Unit) (fun _ mf1 =>
        ∃ (ar1 : ArenaState) (allocG1 : Nat) (dG1 : BitVec 64 → Prop),
          ar1.Wf ∧ ar.Extends ar1 ∧
          ar.Conserves ar1 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                           (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT k) ∧
          (g ≠ 0#64 → minl ≤ allocG1) ∧
          ((g = 0#64 ∨ minl ≤ allocG) → ar1 = ar ∧ dG1 = dG ∧ allocG1 = allocG) ∧
          (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
           FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
           WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf1)
        (fun _ _ mf1 ⟨ar1, allocG1, dG1, har1, hExt1, hCons1, hFitG1, hNoR1, hmf1⟩ => ?_)
        (fun Jfg hJfg => ?_)
      · wp_unfold
        refine wp_join_state0 (α := Unit) (fun _ mf2 =>
          ∃ (ar2 : ArenaState) (allocS2 : Nat) (dS2 : BitVec 64 → Prop),
            ar2.Wf ∧ ar.Extends ar2 ∧
            ar.Conserves ar2 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                             (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT k) ∧
            (s ≠ 0#64 → csB.length + 1 ≤ allocS2) ∧
            ((g = 0#64 ∨ minl ≤ allocG) → (s = 0#64 ∨ csB.length + 1 ≤ allocS) →
              ar2 = ar ∧ dG1 = dG ∧ dS2 = dS ∧ allocG1 = allocG ∧ allocS2 = allocS) ∧
            (FlintPolyCtxPtrs ctx pool arena st ar2 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
             FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
             WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf2)
          (fun _ _ mf2 ⟨ar2, allocS2, dS2, har2, hExt2, hCons2, hFitS2, hNoR2, hmf2⟩ => ?_)
          (fun Jfs hJfs => ?_)
        · wp_unfold
          refine wp_join_state0 (α := Unit) (fun _ mf3 =>
            ∃ (ar3 : ArenaState) (allocT3 : Nat) (dT3 : BitVec 64 → Prop),
              ar3.Wf ∧ ar.Extends ar3 ∧
              ar.Conserves ar3 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                               (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT3 k) ∧
              (t ≠ 0#64 → csA.length + 1 ≤ allocT3) ∧
              ((g = 0#64 ∨ minl ≤ allocG) → (s = 0#64 ∨ csB.length + 1 ≤ allocS) →
               (t = 0#64 ∨ csA.length + 1 ≤ allocT) →
                ar3 = ar ∧ dG1 = dG ∧ dS2 = dS ∧ dT3 = dT ∧
                allocG1 = allocG ∧ allocS2 = allocS ∧ allocT3 = allocT) ∧
              (FlintPolyCtxPtrs ctx pool arena st ar3 ⋆ FmpqPolyOptSlotCap g allocG1 dG1 ⋆
               FmpqPolyOptSlotCap s allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT3 dT3 ⋆
               WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf3)
            (fun _ _ mf3 ⟨ar3, allocT3, dT3, har3, hExt3, hCons3, hFitT3, hNoR3, hmf3⟩ => ?_)
            (fun Jft hJft => ?_)
          · -- All 3 optional fits succeeded! Delegate 11 temp allocs + init + Euclidean loop
            rw [← hPlA, ← hPlB]
            exact xgcd_temps_and_loop_wp hZero hOne hSet hCan hTemp hDivrem hMul hSub hScale
              (mf3 := mf3) hwf har3 hAnorm hBnorm hAne hBne (by omega) (by omega)
              (fun hg => by have := hFitG1 hg; omega) (fun hs => by have := hFitS2 hs; omega)
              (fun ht => by have := hFitT3 ht; omega) hmf3
              (fun rc st' m' hrc hwf' hExt' =>
                hQ rc st' ar3 allocG1 allocS2 allocT3 dG1 dS2 dT3 m'
                  hrc hwf' hExt' har3 hExt3 hCons3
                  (fun hg hs ht => by
                    simp only [hAne, hBne, ↓reduceIte] at hg hs ht
                    exact hNoR3 (by rw [hminDef, ← hPlA, ← hPlB]; exact hg)
                      (by rw [← hPlB]; exact hs) (by rw [← hPlA]; exact ht)))
          · -- Optional fit_length(arena, t, la + 1)
            fbranch htNz ht0
            · have htNe : t ≠ 0#64 := htNz
              rw [qp_xgcd_optSlot_some htNe] at hmf2
              have hU := qp_ctxPtrs_unpack
                (by framecalc using hmf2 : (FlintPolyCtxPtrs ctx pool arena st ar2 ⋆ _) mf2)
              obtain ⟨cT0, hdT0, nT0, wsT0, hnT0, hwsT0L, hltT0, hdT0', hflatT⟩ :=
                fmpqPolySlotCap_withDom_unpack
                  (by framecalc using hU : (WithDom (FmpqPolySlotCap t allocT) dT ⋆ _) mf2)
              have hbufT := fmpqPolyBufAt_withDom_pack (p := t) (cPtr := cT0) (hd := hdT0)
                (n := nT0) (ws := wsT0) (D := dT) (by omega) (by omega)
                (by simpa [hwsT0L] using hdT0') (by simpa [hwsT0L] using hflatT)
              have hla1N : (BitVec.ofNat 64 csA.length + 1).toNat = csA.length + 1 := by
                rw [BitVec.toNat_add, hlaNat, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              wp_unfold; refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
              refine ⟨ar2, nT0, hdT0, wsT0, dT, _, har2, by framecalc using hbufT, ?_⟩
              dsimp only; intro _ ar3 wsT3 dT3 mf3 _ har3 hExt23 hCons23 hNoR23
              have hExt3 := ArenaState.Extends.trans hExt2 hExt23
              have hCons3 := qp_xgcd_conserves_3 htNe hExt2 hExt23 har3 hCons2 hCons23
              constructor
              · intro _ _ hge _ hmf3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                rw [hla1N] at hge
                have hslotT := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
                  (by framecalc using hmf3 : (WithDom (FmpqPolyBufAt t nT0 hdT0 wsT3) dT3 ⋆ _) mf3)
                have hC := qp_ctxPtrs_pack (by framecalc using hslotT :
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                   FlintArenaAt arena ar3 ⋆ _) mf3)
                refine hJft () mf3 ⟨ar3, wsT3.length, dT3, har3, hExt3, hCons3, fun _ => hge,
                  fun hg hs ht => by
                    obtain ⟨h1, h2, h3, h4, h5⟩ := hNoR2 hg hs
                    obtain ⟨h6, h7, h8⟩ := hNoR23
                      (by rw [hla1N]; have := ht.resolve_left htNe; rw [hwsT0L]; exact this)
                    exact ⟨h6.trans h1, h2, h3, h7, h4, h5, h8 ▸ hwsT0L⟩, ?_⟩
                rw [qp_xgcd_optSlot_some htNe]; framecalc using hC
              · intro _ _ _ hmf3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have hslotT := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
                  (by framecalc using hmf3 : (WithDom (FmpqPolyBufAt t nT0 hdT0 wsT0) dT ⋆ _) mf3)
                have hC := qp_ctxPtrs_pack (by framecalc using hslotT :
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                   FlintArenaAt arena ar2 ⋆ _) mf3)
                refine (hQ 0#64 st ar2 allocG1 allocS2 allocT dG1 dS2 dT mf3 (Or.inl rfl) hwf
                  (PoolState.Extends.refl st) har2 hExt2 hCons2 (fun hg hs _ => by
                    simp only [hAne, hBne, ↓reduceIte] at hg hs
                    obtain ⟨h1, h2, h3, h4, h5⟩ := hNoR2 (by rw [hminDef, ← hPlA, ← hPlB]; exact hg)
                      (by rw [← hPlB]; exact hs)
                    exact ⟨h1, h2, h3, rfl, h4, h5, rfl⟩)).2 rfl ?_
                rw [qp_xgcd_optSlot_some htNe, ← hwsT0L]; framecalc using hC
            · subst ht0
              exact hJft () mf2 ⟨ar2, allocT, dT, har2, hExt2, hCons2, fun h => absurd rfl h,
                fun hg hs _ =>
                  let ⟨h1, h2, h3, h4, h5⟩ := hNoR2 hg hs
                  ⟨h1, h2, h3, rfl, h4, h5, rfl⟩,
                hmf2⟩
        · -- Optional fit_length(arena, s, lb + 1)
          fbranch hsNz hs0
          · have hsNe : s ≠ 0#64 := hsNz
            rw [qp_xgcd_optSlot_some hsNe] at hmf1
            have hU := qp_ctxPtrs_unpack
              (by framecalc using hmf1 : (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆ _) mf1)
            obtain ⟨cS0, hdS0, nS0, wsS0, hnS0, hwsS0L, hltS0, hdS0', hflatS⟩ :=
              fmpqPolySlotCap_withDom_unpack
                (by framecalc using hU : (WithDom (FmpqPolySlotCap s allocS) dS ⋆ _) mf1)
            have hbufS := fmpqPolyBufAt_withDom_pack (p := s) (cPtr := cS0) (hd := hdS0)
              (n := nS0) (ws := wsS0) (D := dS) (by omega) (by omega)
              (by simpa [hwsS0L] using hdS0') (by simpa [hwsS0L] using hflatS)
            have hlb1N : (BitVec.ofNat 64 csB.length + 1).toNat = csB.length + 1 := by
              rw [BitVec.toNat_add, hlbNat, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            wp_unfold; refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
            refine ⟨ar1, nS0, hdS0, wsS0, dS, _, har1, by framecalc using hbufS, ?_⟩
            dsimp only; intro _ ar2 wsS2 dS2 mf2 _ har2 hExt12 hCons12 hNoR12
            have hExt2 := ArenaState.Extends.trans hExt1 hExt12
            have hCons2 := qp_xgcd_conserves_2 hsNe hExt1 hExt12 har2 hCons1 hCons12
            constructor
            · intro _ _ hge _ hmf2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              rw [hlb1N] at hge
              have hslotS := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
                (by framecalc using hmf2 : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS2) dS2 ⋆ _) mf2)
              have hC := qp_ctxPtrs_pack (by framecalc using hslotS :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                 FlintArenaAt arena ar2 ⋆ _) mf2)
              refine hJfs () mf2 ⟨ar2, wsS2.length, dS2, har2, hExt2, hCons2, fun _ => hge,
                fun hg hs => by
                  obtain ⟨h1, h2, h3⟩ := hNoR1 hg
                  obtain ⟨h4, h5, h6⟩ := hNoR12
                    (by rw [hlb1N]; have := hs.resolve_left hsNe; rw [hwsS0L]; exact this)
                  exact ⟨h4.trans h1, h2, h5, h3, h6 ▸ hwsS0L⟩, ?_⟩
              rw [qp_xgcd_optSlot_some hsNe]; framecalc using hC
            · intro _ _ _ hmf2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have hslotS := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
                (by framecalc using hmf2 : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS0) dS ⋆ _) mf2)
              have hC := qp_ctxPtrs_pack (by framecalc using hslotS :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                 FlintArenaAt arena ar1 ⋆ _) mf2)
              refine (hQ 0#64 st ar1 allocG1 allocS allocT dG1 dS dT mf2 (Or.inl rfl) hwf
                (PoolState.Extends.refl st) har1 hExt1 hCons1 (fun hg _ _ => by
                  simp only [hAne, hBne, ↓reduceIte] at hg
                  obtain ⟨h1, h2, h3⟩ := hNoR1 (by rw [hminDef, ← hPlA, ← hPlB]; exact hg)
                  exact ⟨h1, h2, rfl, rfl, h3, rfl, rfl⟩)).2 rfl ?_
              rw [qp_xgcd_optSlot_some hsNe, ← hwsS0L]; framecalc using hC
          · subst hs0
            exact hJfs () mf1 ⟨ar1, allocS, dS, har1, hExt1, hCons1, fun h => absurd rfl h,
              fun hg _ => let ⟨h1, h2, h3⟩ := hNoR1 hg; ⟨h1, h2, rfl, h3, rfl⟩, hmf1⟩
      · -- Optional fit_length(arena, g, minl)
        fbranch hgNz hg0
        · have hgNe : g ≠ 0#64 := hgNz
          rw [qp_xgcd_optSlot_some hgNe] at hm
          have hU := qp_ctxPtrs_unpack
            (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m1)
          obtain ⟨cG0, hdG0, nG0, wsG0, hnG0, hwsG0L, hltG0, hdG0', hflatG⟩ :=
            fmpqPolySlotCap_withDom_unpack
              (by framecalc using hU : (WithDom (FmpqPolySlotCap g allocG) dG ⋆ _) m1)
          have hbufG := fmpqPolyBufAt_withDom_pack (p := g) (cPtr := cG0) (hd := hdG0) (n := nG0)
            (ws := wsG0) (D := dG) (by omega) (by omega) (by simpa [hwsG0L] using hdG0')
            (by simpa [hwsG0L] using hflatG)
          refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
          refine ⟨ar, nG0, hdG0, wsG0, dG, _, harWf, by framecalc using hbufG, ?_⟩
          dsimp only; intro _ ar1 wsG1 dG1 mf1 _ har1 hExt1 hCons1 hNoR1
          have hC1 := qp_xgcd_conserves_1 (s := s) (t := t) (dS := dS) (dT := dT) hgNe hCons1
          constructor
          · intro _ _ hge _ hmf1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            rw [hminEq] at hge
            have hslotG := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
              (by framecalc using hmf1 : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG1) dG1 ⋆ _) mf1)
            have hC := qp_ctxPtrs_pack (by framecalc using hslotG :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FlintArenaAt arena ar1 ⋆ _) mf1)
            refine hJfg () mf1 ⟨ar1, wsG1.length, dG1, har1, hExt1, hC1, fun _ => hge,
              fun hg => by
                obtain ⟨h1, h2, h3⟩ :=
                  hNoR1 (by rw [hminEq]; have := hg.resolve_left hgNe; rw [hwsG0L]; exact this)
                exact ⟨h1, h2, h3 ▸ hwsG0L⟩, ?_⟩
            rw [qp_xgcd_optSlot_some hgNe]; framecalc using hC
          · intro _ _ _ hmf1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hslotG := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
              (by framecalc using hmf1 : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG0) dG ⋆ _) mf1)
            have hC := qp_ctxPtrs_pack (by framecalc using hslotG :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FlintArenaAt arena ar ⋆ _) mf1)
            refine (hQ 0#64 st ar allocG allocS allocT dG dS dT mf1 (Or.inl rfl) hwf
              (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar _)
              (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)).2 rfl ?_
            rw [qp_xgcd_optSlot_some hgNe, ← hwsG0L]; framecalc using hC
        · subst hg0
          exact hJfg () m1 ⟨ar, allocG, dG, harWf, ArenaState.Extends.refl ar,
            ArenaState.Conserves.refl ar _, fun h => absurd rfl h, fun _ => ⟨rfl, rfl, rfl⟩, hm⟩
    · fbranch hlt hge
      · rw [hlaNat, hlbNat] at hlt
        exact hJmn _ m0 ⟨rfl, by dsimp only [Arg.val]; rw [hlaNat]; omega⟩
      · rw [hlaNat, hlbNat] at hge
        exact hJmn _ m0 ⟨rfl, by dsimp only [Arg.val]; rw [hlbNat]; omega⟩
  · -- la == 0 && lb == 0 check
    fbranch hla0 hlaNz
    · fbranch hlb0 hlbNz
      · have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by
          have := bv64_eq_zero_toNat hla0; rw [hlaNat] at this; omega)
        have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
          have := bv64_eq_zero_toNat hlb0; rw [hlbNat] at this; omega)
        subst hA0; subst hB0
        refine wp_join_state0 (α := Unit) (fun _ m1 =>
          (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptAtCap st g [] allocG dG ⋆
           FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
           WithDom (FmpqPolyAtCap st a [] allocA) dA ⋆
           WithDom (FmpqPolyAtCap st b [] allocB) dB ⋆ R) m1)
          (fun _ _ m1 hm1 => ?_) (fun Jg hJg => ?_)
        · wp_unfold
          refine wp_join_state0 (α := Unit) (fun _ m2 =>
            (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptAtCap st g [] allocG dG ⋆
             FmpqPolyOptAtCap st s [] allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
             WithDom (FmpqPolyAtCap st a [] allocA) dA ⋆
             WithDom (FmpqPolyAtCap st b [] allocB) dB ⋆ R) m2)
            (fun _ _ m2 hm2 => ?_) (fun Js hJs => ?_)
          · wp_unfold
            refine wp_join_state0 (α := Unit) (fun _ m3 =>
              (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptAtCap st g [] allocG dG ⋆
               FmpqPolyOptAtCap st s [] allocS dS ⋆ FmpqPolyOptAtCap st t [] allocT dT ⋆
               WithDom (FmpqPolyAtCap st a [] allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b [] allocB) dB ⋆ R) m3)
              (fun _ _ m3 hm3 => by
                wp_unfold
                exact (hQ 1#64 st ar allocG allocS allocT dG dS dT m3 (Or.inr rfl) hwf
                  (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
                  (ArenaState.Conserves.refl ar _)
                  (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)).1
                  rfl [] [] [] qp_xgcd_base_zz hm3)
              (fun Jt hJt => ?_)
            fbranch htNz ht0
            · have htNe : t ≠ 0#64 := htNz
              rw [qp_xgcd_optSlot_some htNe] at hm2
              refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
              refine ⟨st, allocT, dT, _, hwf, by framecalc using hm2, ?_⟩
              dsimp only; intro m3 hm3
              change (WithDom (FmpqPolyAtCap st t [] allocT) dT ⋆ _) m3 at hm3
              refine hJt () m3 ?_; rw [qp_xgcd_optAt_some htNe]; framecalc using hm3
            · subst ht0
              exact hJt () m2 (by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm2)
          · fbranch hsNz hs0
            · have hsNe : s ≠ 0#64 := hsNz
              rw [qp_xgcd_optSlot_some hsNe] at hm1
              refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
              refine ⟨st, allocS, dS, _, hwf, by framecalc using hm1, ?_⟩
              dsimp only; intro m2 hm2
              change (WithDom (FmpqPolyAtCap st s [] allocS) dS ⋆ _) m2 at hm2
              refine hJs () m2 ?_; rw [qp_xgcd_optAt_some hsNe]; framecalc using hm2
            · subst hs0
              exact hJs () m1 (by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm1)
        · fbranch hgNz hg0
          · have hgNe : g ≠ 0#64 := hgNz
            rw [qp_xgcd_optSlot_some hgNe] at hm
            refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
            refine ⟨st, allocG, dG, _, hwf, by framecalc using hm, ?_⟩
            dsimp only; intro m1 hm1
            change (WithDom (FmpqPolyAtCap st g [] allocG) dG ⋆ _) m1 at hm1
            refine hJg () m1 ?_; rw [qp_xgcd_optAt_some hgNe]; framecalc using hm1
          · subst hg0
            exact hJg () m (by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm)
      · exact hJ0 () m
          ⟨rfl, Or.inr (fun h => hlbNz (by rw [h] at hPlB; simp at hPlB; rw [← hPlB]; rfl))⟩
    · exact hJ0 () m
        ⟨rfl, Or.inl (fun h => hlaNz (by rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl))⟩

end

end LeanQbe.T.Examples.Flint.Proofs
